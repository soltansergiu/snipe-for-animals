-- christmas_snipe.lua
-- JJSploit script for Roblox "Snipe For Animals" -- Winter Christmas edition.
--
-- What runs anywhere (stable Roblox APIs, no game-specific knowledge needed):
--   - Christmas UI panel (red/green/gold), draggable, RightShift to toggle
--   - GUI snow drifting over the screen
--   - Player WalkSpeed / JumpPower sliders
--   - Fly (F), Noclip (N), with clean toggles
--   - Animal ESP: highlights Workspace instances whose name matches a keyword
--   - Auto-aim: snaps the camera to the nearest highlighted animal (E to toggle)
--   - Remote discovery: prints EVERY RemoteEvent/RemoteFunction path to the
--     console (F9) on load, so you can identify the game's "shoot" remote
--
-- What needs YOUR one-time input:
--   SHOOT_REMOTE_PATH below. Leave nil and auto-shoot is a guided no-op;
--   set it to the path the console dump shows and auto-shoot fires it.
--
-- Idempotent: re-running the file unloads the previous version first.
-- Close: TERMINATE button on the panel = permanent (blocks re-load this session);
--       getgenv().UnloadChristmasSnipe() or _G.UnloadChristmasSnipe() = temporary unload.

----------------------------------------------------------------------------
-- CONFIG -- edit after the first run, then re-execute
----------------------------------------------------------------------------
local SHOOT_REMOTE_PATH = nil   -- e.g. "ReplicatedStorage.Remotes.ShootAnimal"
local ANIMAL_KEYWORDS = {
  "animal", "deer", "fox", "wolf", "bear", "rabbit", "bunny", "bird", "boar",
  "duck", "tiger", "lion", "penguin", "squirrel", "raccoon", "skunk", "moose",
  "owl", "cow", "pig", "sheep", "goat", "horse", "chicken", "turkey", "cat",
  "dog", "panda", "koala", "zebra", "giraffe", "elephant", "hippo", "rhino",
  "crocodile", "alligator", "snake", "frog", "turtle", "fish", "shark",
  "dragon", "phoenix", "unicorn", "reindeer", "elf", "snowman", "penguin",
}
local AUTO_AIM_KEY      = Enum.KeyCode.E
local FLY_KEY           = Enum.KeyCode.F
local NOCLIP_KEY        = Enum.KeyCode.N
local TOGGLE_UI_KEY     = Enum.KeyCode.RightShift
local ESP_REFRESH_SEC   = 1.5
local MAX_ESP_TARGETS   = 60

----------------------------------------------------------------------------
-- THEME
----------------------------------------------------------------------------
local C_RED   = Color3.fromRGB(200, 16, 46)
local C_GREEN = Color3.fromRGB(0, 135, 76)
local C_GOLD  = Color3.fromRGB(255, 215, 0)
local C_SNOW  = Color3.fromRGB(240, 248, 255)
local C_DARK  = Color3.fromRGB(20, 28, 22)
local C_PANEL = Color3.fromRGB(28, 38, 32)

----------------------------------------------------------------------------
-- BOOTSTRAP / idempotence
----------------------------------------------------------------------------
if getgenv and getgenv().ChristmasSnipeTerminated then
  print("[christmas_snipe] this script was TERMINATED earlier in this session -- not starting.")
  print("[christmas_snipe] to re-enable, run in the console:  getgenv().ChristmasSnipeTerminated = false")
  print("[christmas_snipe] then re-execute this script.")
  return
end

if getgenv and getgenv().UnloadChristmasSnipe then
  pcall(getgenv().UnloadChristmasSnipe)
elseif _G and _G.UnloadChristmasSnipe then
  pcall(_G.UnloadChristmasSnipe)
end

local Players           = game:GetService("Players")
local RunService        = game:GetService("RunService")
local UserInputService  = game:GetService("UserInputService")
local TweenService      = game:GetService("TweenService")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local Workspace         = game:GetService("Workspace")
local Lighting          = game:GetService("Lighting")
local CoreGui           = game:GetService("CoreGui")

local LocalPlayer = Players.LocalPlayer
local Camera      = Workspace.CurrentCamera

-- state
local gui, panel, statusLabel
local conns   = {}
local snow    = {}
local espObjs = {}     -- instance -> Highlight
local flags   = { esp = true, fly = false, noclip = false, autoaim = false, autoshoot = false }
local speeds  = { walk = 32, jump = 50 }
local lastEspScan = 0
local shootRemote = nil
local unload        -- forward declaration: buildGui's terminate button closes over this

local function trackConn(c) table.insert(conns, c); return c end
local function notify(msg)
  if statusLabel then statusLabel.Text = msg end
  print("[christmas_snipe] " .. msg)
end

----------------------------------------------------------------------------
-- REMOTE DISCOVERY  -- prints candidates so you can fill in SHOOT_REMOTE_PATH
----------------------------------------------------------------------------
local function dumpRemotes(parent, label)
  local n = 0
  for _, v in ipairs(parent:GetDescendants()) do
    if v:IsA("RemoteEvent") or v:IsA("RemoteFunction") then
      print("[remote:" .. label .. "] " .. v:GetFullName() .. "  (" .. v.ClassName .. ")")
      n = n + 1
    end
  end
  print("[remote:" .. label .. "] " .. n .. " remote(s) found -- scan the list for the shoot/buy/hit remote")
end

local function resolveShootRemote()
  if not SHOOT_REMOTE_PATH or SHOOT_REMOTE_PATH == "" then
    return nil
  end
  local obj = game
  for part in string.gmatch(SHOOT_REMOTE_PATH, "[^.]+") do
    if obj then obj = obj:FindFirstChild(part, false) end
  end
  if obj and (obj:IsA("RemoteEvent") or obj:IsA("RemoteFunction")) then
    return obj
  end
  return nil
end

----------------------------------------------------------------------------
-- GUI  -- Christmas panel + snow
----------------------------------------------------------------------------
local function safeGuiParent()
  local ok, h = pcall(function() return gethui and gethui() end)
  if ok and h and typeof(h) == "Instance" then return h end
  return CoreGui
end

local function makeSnow()
  for i = 1, 32 do
    local f = Instance.new("Frame")
    f.Size = UDim2.new(0, math.random(3, 8), 0, math.random(3, 8))
    f.Position = UDim2.new(0, math.random(0, 1280), 0, math.random(-200, 720))
    f.BackgroundColor3 = C_SNOW
    f.BackgroundTransparency = math.random(20, 60) / 100
    f.BorderSizePixel = 0
    local c = Instance.new("UICorner")
    c.CornerRadius = UDim.new(1, 0)
    c.Parent = f
    f.Parent = gui
    table.insert(snow, {frame = f, vy = math.random(20, 60), vx = math.random(-15, 15)})
  end
end

local function makeButton(text, y, getter, setter)
  local b = Instance.new("TextButton")
  b.Size = UDim2.new(0, 130, 0, 28)
  b.Position = UDim2.new(0, 12, 0, y)
  b.BackgroundColor3 = C_DARK
  b.Text = text
  b.Font = Enum.Font.GothamBold
  b.TextSize = 13
  b.TextColor3 = C_SNOW
  b.AutoButtonColor = true
  b.BorderSizePixel = 0
  local corner = Instance.new("UICorner")
  corner.CornerRadius = UDim.new(0, 6)
  corner.Parent = b
  b.Parent = panel

  local function paint() b.TextColor3 = getter() and C_GOLD or C_SNOW end
  paint()
  trackConn(b.MouseButton1Click:Connect(function()
    setter(not getter())
    paint()
    notify(text .. " = " .. tostring(getter()))
  end))
  return b
end

local function makeSlider(label, y, minv, maxv, default, onSet)
  local lbl = Instance.new("TextLabel")
  lbl.Size = UDim2.new(0, 60, 0, 24)
  lbl.Position = UDim2.new(0, 12, 0, y)
  lbl.BackgroundTransparency = 1
  lbl.Text = label .. " " .. tostring(default)
  lbl.Font = Enum.Font.Gotham
  lbl.TextSize = 12
  lbl.TextColor3 = C_SNOW
  lbl.TextXAlignment = Enum.TextXAlignment.Left
  lbl.Parent = panel

  local bar = Instance.new("Frame")
  bar.Size = UDim2.new(0, 140, 0, 8)
  bar.Position = UDim2.new(0, 70, 0, y + 8)
  bar.BackgroundColor3 = C_DARK
  bar.BorderSizePixel = 0
  local bc = Instance.new("UICorner"); bc.CornerRadius = UDim.new(1, 0); bc.Parent = bar
  bar.Parent = panel

  local fill = Instance.new("Frame")
  fill.Size = UDim2.new((default - minv) / (maxv - minv), 0, 1, 0)
  fill.BackgroundColor3 = C_GOLD
  fill.BorderSizePixel = 0
  local fc = Instance.new("UICorner"); fc.CornerRadius = UDim.new(1, 0); fc.Parent = fill
  fill.Parent = bar

  local dragging = false
  local function setFromX(x)
    local rel = math.clamp((x - bar.AbsolutePosition.X) / bar.AbsoluteSize.X, 0, 1)
    local val = math.floor(minv + rel * (maxv - minv))
    fill.Size = UDim2.new(rel, 0, 1, 0)
    lbl.Text = label .. " " .. tostring(val)
    onSet(val)
  end
  trackConn(bar.InputBegan:Connect(function(i)
    if i.UserInputType == Enum.UserInputType.MouseButton1 then dragging = true; setFromX(i.Position.X) end
  end))
  trackConn(UserInputService.InputEnded:Connect(function(i)
    if i.UserInputType == Enum.UserInputType.MouseButton1 then dragging = false end
  end))
  trackConn(UserInputService.InputChanged:Connect(function(i)
    if dragging and i.UserInputType == Enum.UserInputType.MouseMovement then setFromX(i.Position.X) end
  end))
end

local function buildGui()
  gui = Instance.new("ScreenGui")
  gui.Name = "ChristmasSnipe"
  gui.ResetOnSpawn = false
  gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
  pcall(function() gui.Parent = safeGuiParent() end)

  panel = Instance.new("Frame")
  panel.Size = UDim2.new(0, 280, 0, 384)
  panel.Position = UDim2.new(0, 40, 0, 120)
  panel.BackgroundColor3 = C_PANEL
  panel.BorderSizePixel = 0
  panel.Active = true
  panel.Draggable = true
  local pc = Instance.new("UICorner"); pc.CornerRadius = UDim.new(0, 10); pc.Parent = panel
  local stroke = Instance.new("UIStroke")
  stroke.Color = C_RED; stroke.Thickness = 2; stroke.Parent = panel
  panel.Parent = gui

  local title = Instance.new("TextLabel")
  title.Size = UDim2.new(1, -30, 0, 36)
  title.Position = UDim2.new(0, 12, 0, 8)
  title.BackgroundTransparency = 1
  title.Text = "CHRISTMAS SNIPE  -  Snipe For Animals"
  title.Font = Enum.Font.GothamBlack
  title.TextSize = 14
  title.TextColor3 = C_GOLD
  title.TextXAlignment = Enum.TextXAlignment.Left
  title.Parent = panel

  local minimize = Instance.new("TextButton")
  minimize.Size = UDim2.new(0, 24, 0, 24)
  minimize.Position = UDim2.new(1, -30, 0, 10)
  minimize.BackgroundColor3 = C_DARK
  minimize.Text = "--"
  minimize.Font = Enum.Font.GothamBold
  minimize.TextSize = 13
  minimize.TextColor3 = C_SNOW
  minimize.BorderSizePixel = 0
  local cc = Instance.new("UICorner"); cc.CornerRadius = UDim.new(0, 6); cc.Parent = minimize
  minimize.Parent = panel
  trackConn(minimize.MouseButton1Click:Connect(function()
    panel.Visible = false
    print("[christmas_snipe] panel hidden -- RightShift reopens it")
  end))

  local function makeSection(text, y)
    local s = Instance.new("TextLabel")
    s.Size = UDim2.new(1, -24, 0, 14)
    s.Position = UDim2.new(0, 12, 0, y)
    s.BackgroundTransparency = 1
    s.Text = text
    s.Font = Enum.Font.GothamBlack
    s.TextSize = 11
    s.TextColor3 = C_RED
    s.TextXAlignment = Enum.TextXAlignment.Left
    s.Parent = panel
  end

  makeSection("COMBAT", 48)
  makeButton("Animal ESP",   66,  function() return flags.esp end,       function(v) flags.esp = v end)
  makeButton("Auto-Aim (E)", 98,  function() return flags.autoaim end,  function(v) flags.autoaim = v end)
  makeButton("Auto-Shoot",   130, function() return flags.autoshoot end,function(v) flags.autoshoot = v end)

  makeSection("MOVEMENT", 166)
  makeButton("Fly (F)",      184, function() return flags.fly end,      function(v) flags.fly = v end)
  makeButton("Noclip (N)",   216, function() return flags.noclip end,   function(v) flags.noclip = v end)

  makeSlider("Walk", 248, 16, 200, speeds.walk, function(v) speeds.walk = v end)
  makeSlider("Jump", 280, 30, 250, speeds.jump, function(v) speeds.jump = v end)

  statusLabel = Instance.new("TextLabel")
  statusLabel.Size = UDim2.new(1, -24, 0, 18)
  statusLabel.Position = UDim2.new(0, 12, 0, 312)
  statusLabel.BackgroundTransparency = 1
  statusLabel.Text = "loaded -- RightShift toggles this panel"
  statusLabel.Font = Enum.Font.Gotham
  statusLabel.TextSize = 11
  statusLabel.TextColor3 = C_GREEN
  statusLabel.TextXAlignment = Enum.TextXAlignment.Left
  statusLabel.Parent = panel

  local term = Instance.new("TextButton")
  term.Size = UDim2.new(1, -24, 0, 34)
  term.Position = UDim2.new(0, 12, 0, 336)
  term.BackgroundColor3 = C_RED
  term.Text = "TERMINATE  (closes permanently)"
  term.Font = Enum.Font.GothamBlack
  term.TextSize = 13
  term.TextColor3 = Color3.fromRGB(255, 255, 255)
  term.BorderSizePixel = 0
  term.AutoButtonColor = true
  local tc = Instance.new("UICorner"); tc.CornerRadius = UDim.new(0, 8); tc.Parent = term
  term.Parent = panel
  trackConn(term.MouseButton1Click:Connect(function()
    if unload then unload(true) end
  end))

  makeSnow()
end

----------------------------------------------------------------------------
-- ESP
----------------------------------------------------------------------------
local function looksLikeAnimal(inst)
  if not inst.Name or inst.Name == "" then return false end
  local low = string.lower(inst.Name)
  for _, kw in ipairs(ANIMAL_KEYWORDS) do
    if string.find(low, kw, 1, true) then return true end
  end
  return false
end

local function clearEsp()
  for inst, hl in pairs(espObjs) do
    if hl and hl.Parent then pcall(function() hl:Destroy() end) end
  end
  espObjs = {}
end

local function refreshEsp()
  clearEsp()
  if not flags.esp then return end
  local count = 0
  for _, v in ipairs(Workspace:GetDescendants()) do
    if count >= MAX_ESP_TARGETS then break end
    if (v:IsA("Model") or v:IsA("BasePart") or v:IsA("MeshPart")) and looksLikeAnimal(v) then
      -- skip the local player's own character
      if not (LocalPlayer.Character and v:IsDescendantOf(LocalPlayer.Character)) then
        local hl = Instance.new("Highlight")
        hl.FillColor = C_GREEN
        hl.FillTransparency = 0.55
        hl.OutlineColor = C_GOLD
        hl.OutlineTransparency = 0
        hl.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
        pcall(function() hl.Parent = v end)
        if hl.Parent then
          espObjs[v] = hl
          count = count + 1
        else
          hl:Destroy()
        end
      end
    end
  end
  notify("ESP: " .. count .. " animal(s) highlighted")
end

local function nearestAnimal()
  local char = LocalPlayer.Character
  local hrp = char and char:FindFirstChild("HumanoidRootPart")
  if not hrp then return nil end
  local best, bestD = nil, math.huge
  for inst, _ in pairs(espObjs) do
    local part = inst:IsA("BasePart") and inst or inst:FindFirstChildWhichIsA("BasePart")
    if part then
      local d = (part.Position - hrp.Position).Magnitude
      if d < bestD then bestD = d; best = part end
    end
  end
  return best, bestD
end

----------------------------------------------------------------------------
-- MOVEMENT: fly, noclip, walkspeed
----------------------------------------------------------------------------
local flyBV = nil
local function setFly(on)
  local char = LocalPlayer.Character
  if not char then return end
  local hrp = char:FindFirstChild("HumanoidRootPart")
  if not hrp then return end
  if on then
    if not flyBV then
      flyBV = Instance.new("BodyVelocity")
      flyBV.MaxForce = Vector3.new(1, 1, 1) * 9e15
      flyBV.Velocity = Vector3.zero
      flyBV.Parent = hrp
    end
  else
    if flyBV then flyBV:Destroy(); flyBV = nil end
  end
end

local function applyMovement(dt)
  local char = LocalPlayer.Character
  if not char then return end
  local hum = char:FindFirstChildOfClass("Humanoid")
  local hrp = char:FindFirstChild("HumanoidRootPart")
  if hum then
    if hum.WalkSpeed ~= speeds.walk then hum.WalkSpeed = speeds.walk end
    if hum:GetState() ~= Enum.HumanoidStateType.Physics then
      pcall(function() hum.JumpPower = speeds.jump end)
    end
  end
  if flags.noclip then
    for _, p in ipairs(char:GetDescendants()) do
      if p:IsA("BasePart") and p.CanCollide then p.CanCollide = false end
    end
  end
  if flags.fly and hrp and flyBV then
    local dir = Vector3.zero
    local camCF = Camera.CFrame
    if UserInputService:IsKeyDown(Enum.KeyCode.W) then dir = dir + camCF.LookVector end
    if UserInputService:IsKeyDown(Enum.KeyCode.S) then dir = dir - camCF.LookVector end
    if UserInputService:IsKeyDown(Enum.KeyCode.A) then dir = dir - camCF.RightVector end
    if UserInputService:IsKeyDown(Enum.KeyCode.D) then dir = dir + camCF.RightVector end
    if UserInputService:IsKeyDown(Enum.KeyCode.Space) then dir = dir + Vector3.new(0, 1, 0) end
    if UserInputService:IsKeyDown(Enum.KeyCode.LeftShift) then dir = dir - Vector3.new(0, 1, 0) end
    if dir.Magnitude > 0 then dir = dir.Unit * 80 end
    flyBV.Velocity = dir
  elseif flyBV then
    flyBV.Velocity = Vector3.zero
  end
end

local function autoaimStep()
  if not flags.autoaim then return end
  local target = nearestAnimal()
  if not target then return end
  local camPos = Camera.CFrame.Position
  Camera.CFrame = CFrame.new(camPos, target.Position)
  if flags.autoshoot and shootRemote then
    pcall(function()
      if shootRemote:IsA("RemoteEvent") then shootRemote:FireServer(target)
      else shootRemote:InvokeServer(target) end
    end)
  elseif flags.autoshoot and not shootRemote then
    -- fallback: simulate a click at screen center if the executor supports it
    if mouse1click then pcall(mouse1click) end
  end
end

----------------------------------------------------------------------------
-- INPUT
----------------------------------------------------------------------------
local function onInputBegan(io, gpe)
  if gpe then return end
  if io.KeyCode == TOGGLE_UI_KEY then
    panel.Visible = not panel.Visible
  elseif io.KeyCode == FLY_KEY then
    flags.fly = not flags.fly; setFly(flags.fly)
    notify("fly = " .. tostring(flags.fly))
  elseif io.KeyCode == NOCLIP_KEY then
    flags.noclip = not flags.noclip
    notify("noclip = " .. tostring(flags.noclip))
  elseif io.KeyCode == AUTO_AIM_KEY then
    flags.autoaim = not flags.autoaim
    notify("auto-aim = " .. tostring(flags.autoaim))
  end
end

----------------------------------------------------------------------------
-- SNOW ANIMATION
----------------------------------------------------------------------------
local function snowStep(dt)
  for _, s in ipairs(snow) do
    local p = s.frame.Position
    local ny = p.Y.Offset + s.vy * dt
    local nx = p.X.Offset + s.vx * dt
    if ny > 740 then ny = -20; nx = math.random(0, 1280) end
    if nx < -20 then nx = 1280 elseif nx > 1300 then nx = 0 end
    s.frame.Position = UDim2.new(0, nx, 0, ny)
  end
end

----------------------------------------------------------------------------
-- MAIN LOOP
----------------------------------------------------------------------------
local function onRender(dt)
  snowStep(dt)
  applyMovement(dt)
  autoaimStep()
  if not flags.esp and next(espObjs) then clearEsp() end
  if flags.esp and (tick() - lastEspScan) > ESP_REFRESH_SEC then
    lastEspScan = tick()
    refreshEsp()
  end
end

----------------------------------------------------------------------------
-- UNLOAD
----------------------------------------------------------------------------
unload = function(permanent)
  for _, c in ipairs(conns) do pcall(function() c:Disconnect() end) end
  conns = {}
  clearEsp()
  if flyBV then flyBV:Destroy(); flyBV = nil end
  local char = LocalPlayer.Character
  if char then
    local hum = char:FindFirstChildOfClass("Humanoid")
    if hum then pcall(function() hum.WalkSpeed = 16; hum.JumpPower = 50 end) end
    for _, p in ipairs(char:GetDescendants()) do
      if p:IsA("BasePart") then pcall(function() p.CanCollide = true end) end
    end
  end
  for _, s in ipairs(snow) do if s.frame and s.frame.Parent then pcall(function() s.frame:Destroy() end) end end
  snow = {}
  if gui and gui.Parent then pcall(function() gui:Destroy() end) end
  if getgenv then
    getgenv().ChristmasSnipeLoaded = false
    if permanent then
      getgenv().ChristmasSnipeTerminated = true
      print("[christmas_snipe] TERMINATED -- GUI destroyed, all connections cut, player state reset.")
      print("[christmas_snipe] re-executing this script will NOT restart it for the rest of this session.")
      print("[christmas_snipe] to re-enable:  getgenv().ChristmasSnipeTerminated = false   (then re-execute)")
    end
  end
  if permanent then
    print("[christmas_snipe] terminated")
  else
    print("[christmas_snipe] unloaded")
  end
end

----------------------------------------------------------------------------
-- INIT
----------------------------------------------------------------------------
buildGui()
trackConn(UserInputService.InputBegan:Connect(onInputBegan))
trackConn(RunService.RenderStepped:Connect(onRender))

shootRemote = resolveShootRemote()
if SHOOT_REMOTE_PATH and not shootRemote then
  notify("SHOOT_REMOTE_PATH set but not found: " .. SHOOT_REMOTE_PATH)
elseif shootRemote then
  notify("shoot remote bound: " .. shootRemote:GetFullName())
else
  notify("auto-shoot needs SHOOT_REMOTE_PATH (see console dump)")
end

print("[christmas_snipe] remote dump starting -- open F9 console")
dumpRemotes(ReplicatedStorage, "RS")
dumpRemotes(Workspace, "WS")
print("[christmas_snipe] ready -- RightShift toggles UI, E auto-aim, F fly, N noclip")

if getgenv then
  getgenv().UnloadChristmasSnipe = function() unload(false) end
  getgenv().TerminateChristmasSnipe = function() unload(true) end
  getgenv().ChristmasSnipeLoaded = true
else
  _G.UnloadChristmasSnipe = function() unload(false) end
  _G.TerminateChristmasSnipe = function() unload(true) end
end
