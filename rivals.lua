-- rivals.lua
-- JJSploit script for Roblox "RIVALS" (by Nosniy Games) -- silent aim + player ESP.
--
-- Silent aim method (grounded on the current public open-source RIVALS method):
--   RIVALS' gun code calls ReplicatedStorage.Modules.Utility.Raycast(...) with
--   argument 4 == 999 for the shot raycast; argument 3 is the ray endpoint.
--   The gun code holds Raycast in a captured local, so a plain table-field
--   patch is NOT enough: the wrapper is installed with hookfunction() on the
--   function object itself (falls back to the table patch, then to a
--   __namecall remote hook). Only call sites whose debug.traceback matches
--   ClientFighter/StartShooting/Gun (and NOT Tracers/ReplicatedController)
--   are rewritten -- tracers keep drawing straight, the hit redirects.
--   A Cam Lock toggle is included as a guaranteed client-side fallback.
--
-- ESP: chams (Highlight, visible through walls) + nameplates with
--   name / health bar / distance / current weapon.
--
-- UI: winter panel -- RightShift toggles it, TERMINATE button closes the script
--   permanently for this session (re-executing refuses to start until
--   getgenv().RivalsTerminated = false is run in the console).
--
-- Idempotent: re-running the file unloads the previous version first.
-- Close: TERMINATE button on the panel = permanent;
--        getgenv().UnloadRivals() or _G.UnloadRivals() = temporary unload.

----------------------------------------------------------------------------
-- CONFIG -- edit, then re-execute
----------------------------------------------------------------------------
local HIT_PART_NAME     = "Head"   -- aimed-at part; fallbacks: HitboxHead, Head
local FOV_DEFAULT       = 60       -- px radius around the crosshair (screen center)
local ESP_REFRESH_SEC   = 0.25
local MAX_ESP_TARGETS   = 40
local ESP_MAX_DISTANCE  = 1000     -- studs; nameplates beyond this auto-hide
-- Rivals shot-raycast signature inside Modules.Utility (public knowledge):
local SHOOT_ARG_INDEX   = 4        -- this argument must equal SHOOT_MAGIC
local SHOOT_MAGIC       = 999
local ENDPOINT_INDEX    = 3        -- this argument is rewritten to the target head
-- generic remote fallback only used if the Utility module hook fails:
local REMOTE_NAME_PATTERNS = { "shoot", "fire", "gun", "shot", "bullet", "hit" }
-- call-site filter for the shot raycast (values from the public method):
local TRACEBACK_REQUIRE = { "ClientFighter", "StartShooting", "Gun" }
local TRACEBACK_EXCLUDE = { "ReplicatedController", "Tracers" }
local TOGGLE_UI_KEY     = Enum.KeyCode.RightShift

----------------------------------------------------------------------------
-- THEME  (same winter palette as christmas_snipe)
----------------------------------------------------------------------------
local C_RED   = Color3.fromRGB(200, 16, 46)
local C_GREEN = Color3.fromRGB(0, 135, 76)
local C_GOLD  = Color3.fromRGB(255, 215, 0)
local C_SNOW  = Color3.fromRGB(240, 248, 255)
local C_DARK  = Color3.fromRGB(20, 28, 22)
local C_PANEL = Color3.fromRGB(28, 38, 32)
local C_WHITE = Color3.fromRGB(255, 255, 255)

----------------------------------------------------------------------------
-- BOOTSTRAP / idempotence
----------------------------------------------------------------------------
if getgenv and getgenv().RivalsTerminated then
  print("[rivals] this script was TERMINATED earlier in this session -- not starting.")
  print("[rivals] to re-enable, run in the console:  getgenv().RivalsTerminated = false")
  print("[rivals] then re-execute this script.")
  return
end

if getgenv and getgenv().UnloadRivals then
  pcall(getgenv().UnloadRivals)
elseif _G and _G.UnloadRivals then
  pcall(_G.UnloadRivals)
end

local Players           = game:GetService("Players")
local RunService        = game:GetService("RunService")
local UserInputService  = game:GetService("UserInputService")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local Workspace         = game:GetService("Workspace")
local CoreGui           = game:GetService("CoreGui")

local LocalPlayer = Players.LocalPlayer

-- state
local gui, panel, statusLabel
local conns      = {}
local snow       = {}
local espObjs    = {}   -- player -> esp record
local flags      = { silent = true, wallcheck = true, teamcheck = true, camlock = false, esp = true, chams = true }
local fovPx      = FOV_DEFAULT
local lastEspScan = 0
local aimStats   = { seen = 0, hit = 0, blockedSample = nil }  -- F9/panel telemetry
local unload     -- forward declaration

local function trackConn(c) table.insert(conns, c); return c end
local function notify(msg)
  if statusLabel then statusLabel.Text = msg end
  print("[rivals] " .. msg)
end

----------------------------------------------------------------------------
-- SMALL HELPERS
----------------------------------------------------------------------------
local unpack = unpack or table.unpack
local function pack(...) return { n = select("#", ...), ... } end

local function safeGuiParent()
  local ok, h = pcall(function() return gethui and gethui() end)
  if ok and h and typeof(h) == "Instance" then return h end
  return CoreGui
end

local function pickHitPart(char)
  if not char then return nil end
  return char:FindFirstChild(HIT_PART_NAME)
      or char:FindFirstChild("HitboxHead")   -- Rivals' custom hitbox
      or char:FindFirstChild("Head")
end

local rayParams = RaycastParams.new()
rayParams.FilterType = Enum.RaycastFilterType.Exclude
rayParams.IgnoreWater = true

local function isVisible(head, targetChar)
  local cam = Workspace.CurrentCamera
  if not cam then return false end
  local f = {}
  if LocalPlayer.Character then f[#f + 1] = LocalPlayer.Character end
  if targetChar then f[#f + 1] = targetChar end
  rayParams.FilterDescendantsInstances = f
  local hit = Workspace:Raycast(cam.CFrame.Position, head.Position - cam.CFrame.Position, rayParams)
  if not hit then return true end
  return hit.Instance ~= nil and targetChar ~= nil and hit.Instance:IsDescendantOf(targetChar)
end

----------------------------------------------------------------------------
-- TARGET SELECTION  -- enemy closest to the crosshair, inside the FOV
----------------------------------------------------------------------------
local function isEnemy(pl)
  if pl == LocalPlayer then return false end
  if flags.teamcheck and pl.Team ~= nil and pl.Team == LocalPlayer.Team then return false end
  return true
end

local function currentTarget()
  local cam = Workspace.CurrentCamera
  if not cam then return nil end
  local center = Vector2.new(cam.ViewportSize.X / 2, cam.ViewportSize.Y / 2)
  local best, bestD = nil, math.huge
  for _, pl in ipairs(Players:GetPlayers()) do
    if isEnemy(pl) then
      local c = pl.Character
      local hum = c and c:FindFirstChildOfClass("Humanoid")
      local root = c and c:FindFirstChild("HumanoidRootPart")
      if c and hum and root and hum.Health > 0 then
        local sp, onScreen = cam:WorldToViewportPoint(root.Position)
        if onScreen then
          local d = (center - Vector2.new(sp.X, sp.Y)).Magnitude
          if d <= fovPx and d < bestD then
            local head = pickHitPart(c)
            if head and (not flags.wallcheck or isVisible(head, c)) then
              best, bestD = pl, d
            end
          end
        end
      end
    end
  end
  return best
end

----------------------------------------------------------------------------
-- SILENT AIM #1 -- hook Utility.Raycast (hookfunction > table patch)
----------------------------------------------------------------------------
local raycastHook = { utility = nil, original = nil, targetFn = nil, viaHookFn = false }

local function traceMatches(tb)
  for _, s in ipairs(TRACEBACK_REQUIRE) do
    if not string.find(tb, s, 1, true) then return false end
  end
  for _, s in ipairs(TRACEBACK_EXCLUDE) do
    if string.find(tb, s, 1, true) then return false end
  end
  return true
end

local function raycastWrapper(...)
  local args = pack(...)
  if flags.silent and args.n >= SHOOT_ARG_INDEX and args[SHOOT_ARG_INDEX] == SHOOT_MAGIC then
    aimStats.seen = aimStats.seen + 1
    local allow = true
    if type(debug) == "table" and type(debug.traceback) == "function" then
      local okTB, tb = pcall(debug.traceback)
      if okTB and type(tb) == "string" then
        allow = traceMatches(tb)
        if not allow and not aimStats.blockedSample then
          aimStats.blockedSample = string.sub(tb, 1, 240)
          print("[rivals] shot blocked by traceback filter -- sample:\n" .. aimStats.blockedSample)
        end
      end
    end
    if allow then
      local target = currentTarget()
      if target then
        local head = pickHitPart(target.Character)
        if head then
          args[ENDPOINT_INDEX] = head.Position  -- grounded: arg 3 = shot ray endpoint
          aimStats.hit = aimStats.hit + 1
          if aimStats.hit % 10 == 1 then
            local cam = Workspace.CurrentCamera
            local d = cam and math.floor((head.Position - cam.CFrame.Position).Magnitude + 0.5) or 0
            print("[rivals] shot #" .. aimStats.hit .. " -> " .. target.Name .. " (" .. d .. " studs)")
          end
        end
      end
    end
  end
  return raycastHook.original(unpack(args, 1, args.n))
end

local function installRaycastHook()
  local utilModule = ReplicatedStorage:FindFirstChild("Modules")
  utilModule = utilModule and utilModule:FindFirstChild("Utility")
  if not utilModule then return false, "ReplicatedStorage.Modules.Utility not found" end
  local ok, mod = pcall(require, utilModule)
  if not ok then return false, "require(Utility) failed: " .. tostring(mod) end
  if type(mod) ~= "table" or type(mod.Raycast) ~= "function" then
    return false, "Utility.Raycast is not a function"
  end
  raycastHook.utility = mod
  -- path 1: hookfunction on the function object -- survives the captured local
  if type(hookfunction) == "function" then
    raycastHook.targetFn = mod.Raycast
    local okH, old = pcall(hookfunction, mod.Raycast, raycastWrapper)
    if okH and type(old) == "function" then
      raycastHook.original = old
      raycastHook.viaHookFn = true
      return true, "hookfunction"
    end
  end
  -- path 2: plain table-field patch (the old method; gun may bypass it)
  raycastHook.original = mod.Raycast
  local okW = pcall(function() mod.Raycast = raycastWrapper end)
  if okW then return true, "table field (gun may bypass this)" end
  return false, "Utility table is read-only"
end

----------------------------------------------------------------------------
-- SILENT AIM #2 -- __namecall hook on shoot-named remotes  (fallback)
----------------------------------------------------------------------------
local namecallHook = { ok = false, manual = false, mt = nil, original = nil }

local function matchesShootName(low)
  for _, pat in ipairs(REMOTE_NAME_PATTERNS) do
    if string.find(low, pat, 1, true) then return true end
  end
  return false
end

-- Heuristic rewrite: any Vector3/CFrame becomes the hit position, Humanoid
-- arguments become the target's Humanoid, character parts become the target's
-- hit part. Only active when the primary Utility hook is unavailable.
local function rewriteHitArgs(args, hitPos, target)
  local char = target.Character
  local hum = char and char:FindFirstChildOfClass("Humanoid")
  for i = 1, args.n do
    local v = args[i]
    local t = typeof(v)
    if t == "Vector3" then
      args[i] = hitPos
    elseif t == "CFrame" then
      args[i] = CFrame.new(hitPos)
    elseif t == "Instance" then
      if hum and v:IsA("Humanoid") then
        args[i] = hum
      elseif char and v:IsA("BasePart") and v:IsDescendantOf(char) then
        args[i] = pickHitPart(char) or v
      end
    elseif t == "table" then
      for k, val in pairs(v) do
        local vt = typeof(val)
        if vt == "Vector3" then
          v[k] = hitPos
        elseif vt == "Instance" and hum and val:IsA("Humanoid") then
          v[k] = hum
        elseif vt == "Instance" and char and val:IsA("BasePart") and val:IsDescendantOf(char) then
          v[k] = pickHitPart(char) or val
        end
      end
    end
  end
end

local function namecallBody(self, ...)
  local m = getnamecallmethod()
  if flags.silent and (m == "FireServer" or m == "InvokeServer") then
    local okC, isRemote = pcall(function()
      return self:IsA("RemoteEvent") or self:IsA("RemoteFunction") or self:IsA("UnreliableRemoteEvent")
    end)
    if okC and isRemote and matchesShootName(string.lower(self.Name)) then
      local target = currentTarget()
      if target then
        local head = pickHitPart(target.Character)
        if head then
          local args = pack(...)
          rewriteHitArgs(args, head.Position, target)
          return namecallHook.original(self, unpack(args, 1, args.n))
        end
      end
    end
  end
  return namecallHook.original(self, ...)
end

local function installNamecallHook()
  if type(getnamecallmethod) ~= "function" then return false, "executor has no getnamecallmethod" end
  if type(hookmetamethod) == "function" and type(newcclosure) == "function" then
    local ok, res = pcall(hookmetamethod, game, "__namecall", newcclosure(namecallBody))
    if ok then
      namecallHook.ok, namecallHook.original, namecallHook.manual = true, res, false
      return true, "hookmetamethod"
    end
  end
  local okM, mt = pcall(getrawmetatable, game)
  if okM and type(mt) == "table" and type(setreadonly) == "function" then
    local okS = pcall(function()
      namecallHook.original = mt.__namecall
      setreadonly(mt, false)
      mt.__namecall = namecallBody
      setreadonly(mt, true)
    end)
    if okS then
      namecallHook.ok, namecallHook.manual, namecallHook.mt = true, true, mt
      return true, "raw metatable"
    end
  end
  return false, "no hook path available"
end

----------------------------------------------------------------------------
-- GUI  -- winter panel + snow
----------------------------------------------------------------------------
local function makeSnow()
  local cam = Workspace.CurrentCamera
  local w = (cam and cam.ViewportSize.X) or 1280
  local h = (cam and cam.ViewportSize.Y) or 720
  for i = 1, 32 do
    local f = Instance.new("Frame")
    f.Size = UDim2.new(0, math.random(3, 8), 0, math.random(3, 8))
    f.Position = UDim2.new(0, math.random(0, w), 0, math.random(-200, h))
    f.BackgroundColor3 = C_SNOW
    f.BackgroundTransparency = math.random(20, 60) / 100
    f.BorderSizePixel = 0
    local c = Instance.new("UICorner")
    c.CornerRadius = UDim.new(1, 0)
    c.Parent = f
    f.Parent = gui
    table.insert(snow, {frame = f, vy = math.random(20, 60), vx = math.random(-15, 15), w = w, h = h})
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
    local val = math.floor(minv + rel * (maxv - minv) + 0.5)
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

-- FOV ring: Drawing circle when the executor has it, Frame ring otherwise.
local fovDrawing = nil
local fovFrame = nil

local function buildFovRing()
  local okD = pcall(function()
    if Drawing and Drawing.new then
      fovDrawing = Drawing.new("Circle")
      fovDrawing.Color = C_GOLD
      fovDrawing.Thickness = 1.5
      fovDrawing.NumSides = 64
      fovDrawing.Filled = false
      fovDrawing.Visible = true
    end
  end)
  if not okD or not fovDrawing then
    fovFrame = Instance.new("Frame")
    fovFrame.BackgroundTransparency = 1
    fovFrame.BorderSizePixel = 0
    local stroke = Instance.new("UIStroke")
    stroke.Color = C_GOLD
    stroke.Thickness = 2
    stroke.Parent = fovFrame
    local corner = Instance.new("UICorner")
    corner.CornerRadius = UDim.new(1, 0)
    corner.Parent = fovFrame
    fovFrame.Parent = gui
  end
end

local function updateFovRing()
  local cam = Workspace.CurrentCamera
  if not cam then return end
  local cx = cam.ViewportSize.X / 2
  local cy = cam.ViewportSize.Y / 2
  if fovDrawing then
    fovDrawing.Position = Vector2.new(cx, cy)
    fovDrawing.Radius = fovPx
    fovDrawing.Visible = flags.silent
  elseif fovFrame then
    fovFrame.Position = UDim2.new(0, cx - fovPx, 0, cy - fovPx)
    fovFrame.Size = UDim2.new(0, fovPx * 2, 0, fovPx * 2)
    fovFrame.Visible = flags.silent
  end
end

local function buildGui()
  gui = Instance.new("ScreenGui")
  gui.Name = "RivalsSnipe"
  gui.ResetOnSpawn = false
  gui.IgnoreGuiInset = true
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
  title.Text = "RIVALS  -  SILENT AIM + ESP"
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
    print("[rivals] panel hidden -- RightShift reopens it")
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
  makeButton("Silent Aim",  66,  function() return flags.silent end,    function(v) flags.silent = v end)
  makeButton("Wall Check",  98,  function() return flags.wallcheck end, function(v) flags.wallcheck = v end)
  makeButton("Team Check", 130,  function() return flags.teamcheck end, function(v) flags.teamcheck = v end)
  makeButton("Cam Lock",   162,  function() return flags.camlock end,   function(v) flags.camlock = v end)
  makeSlider("FOV", 198, 30, 300, fovPx, function(v) fovPx = v end)

  makeSection("ESP", 228)
  makeButton("Player ESP",  246, function() return flags.esp end,   function(v) flags.esp = v end)
  makeButton("Chams",       278, function() return flags.chams end, function(v) flags.chams = v end)

  statusLabel = Instance.new("TextLabel")
  statusLabel.Size = UDim2.new(1, -24, 0, 18)
  statusLabel.Position = UDim2.new(0, 12, 0, 316)
  statusLabel.BackgroundTransparency = 1
  statusLabel.Text = "loaded -- RightShift toggles this panel"
  statusLabel.Font = Enum.Font.Gotham
  statusLabel.TextSize = 11
  statusLabel.TextColor3 = C_GREEN
  statusLabel.TextXAlignment = Enum.TextXAlignment.Left
  statusLabel.Parent = panel

  local term = Instance.new("TextButton")
  term.Size = UDim2.new(1, -24, 0, 34)
  term.Position = UDim2.new(0, 12, 0, 338)
  term.BackgroundColor3 = C_RED
  term.Text = "TERMINATE  (closes permanently)"
  term.Font = Enum.Font.GothamBlack
  term.TextSize = 13
  term.TextColor3 = C_WHITE
  term.BorderSizePixel = 0
  term.AutoButtonColor = true
  local tc = Instance.new("UICorner"); tc.CornerRadius = UDim.new(0, 8); tc.Parent = term
  term.Parent = panel
  trackConn(term.MouseButton1Click:Connect(function()
    if unload then unload(true) end
  end))

  buildFovRing()
  makeSnow()
end

----------------------------------------------------------------------------
-- ESP  -- chams + nameplates (name / health / distance / weapon)
----------------------------------------------------------------------------
local function destroyEsp(pl)
  local obj = espObjs[pl]
  if obj then
    if obj.hl and obj.hl.Parent then pcall(function() obj.hl:Destroy() end) end
    if obj.bb and obj.bb.Parent then pcall(function() obj.bb:Destroy() end) end
    espObjs[pl] = nil
  end
end

local function createEsp(pl, head)
  local obj = { hlChar = nil }

  local bb = Instance.new("BillboardGui")
  bb.Name = "RivalsESP"
  bb.Size = UDim2.new(0, 190, 0, 62)
  bb.StudsOffset = Vector3.new(0, 3.0, 0)
  bb.AlwaysOnTop = true
  bb.MaxDistance = ESP_MAX_DISTANCE
  bb.Adornee = head

  local main = Instance.new("Frame")
  main.Size = UDim2.new(1, 0, 1, 0)
  main.BackgroundTransparency = 1
  main.Parent = bb

  local name = Instance.new("TextLabel")
  name.Size = UDim2.new(1, 0, 0, 18)
  name.Position = UDim2.new(0, 0, 0, 0)
  name.BackgroundTransparency = 1
  name.Text = pl.Name
  name.Font = Enum.Font.GothamBold
  name.TextSize = 13
  name.TextColor3 = C_WHITE
  name.TextStrokeTransparency = 0.4
  name.Parent = main

  local hbarBG = Instance.new("Frame")
  hbarBG.Size = UDim2.new(1, 0, 0, 8)
  hbarBG.Position = UDim2.new(0, 0, 0, 22)
  hbarBG.BackgroundColor3 = C_DARK
  hbarBG.BorderSizePixel = 0
  local hbc = Instance.new("UICorner"); hbc.CornerRadius = UDim.new(1, 0); hbc.Parent = hbarBG
  hbarBG.Parent = main

  local hbar = Instance.new("Frame")
  hbar.Size = UDim2.new(1, 0, 1, 0)
  hbar.BackgroundColor3 = C_GREEN
  hbar.BorderSizePixel = 0
  local hfc = Instance.new("UICorner"); hfc.CornerRadius = UDim.new(1, 0); hfc.Parent = hbar
  hbar.Parent = hbarBG

  local sub = Instance.new("TextLabel")
  sub.Size = UDim2.new(1, 0, 0, 16)
  sub.Position = UDim2.new(0, 0, 0, 34)
  sub.BackgroundTransparency = 1
  sub.Text = ""
  sub.Font = Enum.Font.Gotham
  sub.TextSize = 11
  sub.TextColor3 = C_SNOW
  sub.TextStrokeTransparency = 0.5
  sub.Parent = main

  bb.Parent = head
  obj.bb = bb
  obj.name = name
  obj.hbar = hbar
  obj.sub = sub
  return obj
end

local function refreshEsp()
  for pl in pairs(espObjs) do
    local c = pl.Character
    if not pl.Parent or not c or not c.Parent then destroyEsp(pl) end
  end
  if not flags.esp then
    for pl in pairs(espObjs) do destroyEsp(pl) end
    return
  end
  local cam = Workspace.CurrentCamera
  if not cam then return end
  local count = 0
  for _, pl in ipairs(Players:GetPlayers()) do
    if espObjs[pl] and (not isEnemy(pl) or count >= MAX_ESP_TARGETS) then
      destroyEsp(pl)
    end
    if isEnemy(pl) and count < MAX_ESP_TARGETS then
      local c = pl.Character
      local hum = c and c:FindFirstChildOfClass("Humanoid")
      local head = c and c:FindFirstChild("Head")
      if c and hum and head and hum.Health > 0 then
        count = count + 1
        local obj = espObjs[pl]
        if not obj then obj = createEsp(pl, head); espObjs[pl] = obj end
        -- chams
        if flags.chams then
          if not obj.hl or obj.hlChar ~= c then
            if obj.hl then pcall(function() obj.hl:Destroy() end); obj.hl = nil end
            local hl = Instance.new("Highlight")
            hl.Name = "RivalsChams"
            hl.FillColor = C_RED
            hl.FillTransparency = 0.6
            hl.OutlineColor = C_GOLD
            hl.OutlineTransparency = 0
            hl.DepthMode = Enum.HighlightDepthMode.AlwaysOnTop
            pcall(function() hl.Parent = c end)
            if hl.Parent then
              obj.hl = hl
              obj.hlChar = c
            else
              hl:Destroy()
            end
          end
        elseif obj.hl then
          pcall(function() obj.hl:Destroy() end)
          obj.hl = nil
          obj.hlChar = nil
        end
        -- labels
        if obj.name then obj.name.Text = pl.Name end
        local frac = math.clamp(hum.Health / math.max(hum.MaxHealth, 1), 0, 1)
        if obj.hbar then
          obj.hbar.Size = UDim2.new(frac, 0, 1, 0)
          obj.hbar.BackgroundColor3 = frac > 0.5 and C_GREEN or (frac > 0.25 and C_GOLD or C_RED)
        end
        if obj.sub then
          local dist = math.floor((head.Position - cam.CFrame.Position).Magnitude + 0.5)
          local tool = c:FindFirstChildOfClass("Tool")
          obj.sub.Text = tostring(dist) .. "m" .. (tool and ("  " .. tool.Name) or "")
        end
      else
        destroyEsp(pl)
      end
    end
  end
  -- status line
  if statusLabel then
    local tgt = currentTarget()
    local who = tgt and tgt.Name or "no target"
    statusLabel.Text = string.format("aim %d/%d  --  %s", aimStats.hit, aimStats.seen, who)
  end
end

----------------------------------------------------------------------------
-- INPUT / RENDER LOOP
----------------------------------------------------------------------------
local function onInputBegan(io, gpe)
  if gpe then return end
  if io.KeyCode == TOGGLE_UI_KEY then
    panel.Visible = not panel.Visible
  end
end

local function snowStep(dt)
  for _, s in ipairs(snow) do
    local p = s.frame.Position
    local ny = p.Y.Offset + s.vy * dt
    local nx = p.X.Offset + s.vx * dt
    if ny > (s.h + 20) then ny = -20; nx = math.random(0, s.w) end
    if nx < -20 then nx = s.w elseif nx > (s.w + 20) then nx = 0 end
    s.frame.Position = UDim2.new(0, nx, 0, ny)
  end
end

local function camlockStep()
  if not flags.camlock then return end
  local cam = Workspace.CurrentCamera
  if not cam then return end
  local tgt = currentTarget()
  if not tgt then return end
  local head = pickHitPart(tgt.Character)
  if head then
    cam.CFrame = CFrame.new(cam.CFrame.Position, head.Position)
  end
end

local function onRender(dt)
  snowStep(dt)
  camlockStep()
  updateFovRing()
  local now = tick()
  if (now - lastEspScan) > ESP_REFRESH_SEC then
    lastEspScan = now
    refreshEsp()
  end
end

----------------------------------------------------------------------------
-- REMOTE DUMP  -- F9 reference if the fallback hook ever needs retargeting
----------------------------------------------------------------------------
local function dumpRemotes(parent, label)
  local n = 0
  for _, v in ipairs(parent:GetDescendants()) do
    if v:IsA("RemoteEvent") or v:IsA("RemoteFunction") or v:IsA("UnreliableRemoteEvent") then
      print("[remote:" .. label .. "] " .. v:GetFullName() .. "  (" .. v.ClassName .. ")")
      n = n + 1
    end
  end
  print("[remote:" .. label .. "] " .. n .. " remote(s) found")
end

----------------------------------------------------------------------------
-- UNLOAD
----------------------------------------------------------------------------
unload = function(permanent)
  for _, c in ipairs(conns) do pcall(function() c:Disconnect() end) end
  conns = {}
  for pl in pairs(espObjs) do destroyEsp(pl) end
  if fovDrawing then pcall(function() fovDrawing:Remove() end); fovDrawing = nil end
  for _, s in ipairs(snow) do if s.frame and s.frame.Parent then pcall(function() s.frame:Destroy() end) end end
  snow = {}
  if gui and gui.Parent then pcall(function() gui:Destroy() end) end
  -- restore silent-aim hooks
  flags.silent = false
  flags.camlock = false
  if raycastHook.viaHookFn and raycastHook.targetFn and raycastHook.original and type(hookfunction) == "function" then
    pcall(hookfunction, raycastHook.targetFn, raycastHook.original)
  elseif raycastHook.utility and raycastHook.original then
    pcall(function() raycastHook.utility.Raycast = raycastHook.original end)
  end
  if namecallHook.ok then
    if namecallHook.manual and namecallHook.mt then
      pcall(function()
        setreadonly(namecallHook.mt, false)
        namecallHook.mt.__namecall = namecallHook.original
        setreadonly(namecallHook.mt, true)
      end)
    elseif type(hookmetamethod) == "function" and namecallHook.original then
      pcall(hookmetamethod, game, "__namecall", namecallHook.original)
    end
    namecallHook.ok = false
  end
  if getgenv then
    getgenv().RivalsLoaded = false
    if permanent then
      getgenv().RivalsTerminated = true
      print("[rivals] TERMINATED -- hooks restored, GUI destroyed, ESP cleared.")
      print("[rivals] re-executing this script will NOT restart it for the rest of this session.")
      print("[rivals] to re-enable:  getgenv().RivalsTerminated = false   (then re-execute)")
    end
  end
  if permanent then
    print("[rivals] terminated")
  else
    print("[rivals] unloaded")
  end
end

----------------------------------------------------------------------------
-- INIT
----------------------------------------------------------------------------
buildGui()
trackConn(UserInputService.InputBegan:Connect(onInputBegan))
trackConn(RunService.RenderStepped:Connect(onRender))

local hookOk, hookMsg = installRaycastHook()
if hookOk then
  notify("silent aim: Utility.Raycast hook via " .. tostring(hookMsg))
else
  notify("raycast hook failed: " .. tostring(hookMsg))
  local ok2, msg2 = installNamecallHook()
  if ok2 then
    notify("silent aim fallback via __namecall (" .. tostring(msg2) .. ")")
  else
    notify("silent aim unavailable: " .. tostring(msg2) .. " -- ESP still active")
  end
end

print("[rivals] remote dump starting -- open F9 console")
dumpRemotes(ReplicatedStorage, "RS")
print("[rivals] ready -- RightShift toggles UI, silent aim hits heads inside the FOV ring")

if getgenv then
  getgenv().UnloadRivals = function() unload(false) end
  getgenv().TerminateRivals = function() unload(true) end
  getgenv().RivalsLoaded = true
else
  _G.UnloadRivals = function() unload(false) end
  _G.TerminateRivals = function() unload(true) end
end
