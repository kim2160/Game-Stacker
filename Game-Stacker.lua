-- EdgeTX Lua Tool Script: low-load Game-stacker for monochrome and color displays.

local BOARD_W = 10
local BOARD_H = 15

local UPDATE_STEP_CS = 8
local DRAW_STEP_CS = 8
local MAX_CATCHUP_STEPS = 5

local STICK_THRESHOLD = 350
local HARD_DROP_THRESHOLD = 900

local DAS_TICKS = 3
local ARR_TICKS = 1

local abs = math.abs
local floor = math.floor
local max = math.max
local min = math.min

local PIECES = {
  { -- I
    { 0,1, 1,1, 2,1, 3,1 },
    { 2,0, 2,1, 2,2, 2,3 },
    { 0,2, 1,2, 2,2, 3,2 },
    { 1,0, 1,1, 1,2, 1,3 }
  },
  { -- O
    { 1,0, 2,0, 1,1, 2,1 },
    { 1,0, 2,0, 1,1, 2,1 },
    { 1,0, 2,0, 1,1, 2,1 },
    { 1,0, 2,0, 1,1, 2,1 }
  },
  { -- T
    { 1,0, 0,1, 1,1, 2,1 },
    { 1,0, 1,1, 2,1, 1,2 },
    { 0,1, 1,1, 2,1, 1,2 },
    { 1,0, 0,1, 1,1, 1,2 }
  },
  { -- S
    { 1,0, 2,0, 0,1, 1,1 },
    { 1,0, 1,1, 2,1, 2,2 },
    { 1,1, 2,1, 0,2, 1,2 },
    { 0,0, 0,1, 1,1, 1,2 }
  },
  { -- Z
    { 0,0, 1,0, 1,1, 2,1 },
    { 2,0, 1,1, 2,1, 1,2 },
    { 0,1, 1,1, 1,2, 2,2 },
    { 1,0, 0,1, 1,1, 0,2 }
  },
  { -- J
    { 0,0, 0,1, 1,1, 2,1 },
    { 1,0, 2,0, 1,1, 1,2 },
    { 0,1, 1,1, 2,1, 2,2 },
    { 1,0, 1,1, 0,2, 1,2 }
  },
  { -- L
    { 2,0, 0,1, 1,1, 2,1 },
    { 1,0, 1,1, 1,2, 2,2 },
    { 0,1, 1,1, 2,1, 0,2 },
    { 0,0, 1,0, 1,1, 1,2 }
  }
}

local board = {}
local bag = { 1,2,3,4,5,6,7 }
local bagIndex = 8

local currentPiece = 1
local currentRot = 1
local pieceX = 3
local pieceY = -1
local nextPiece = 1

local score = 0
local lines = 0
local level = 1
local gameOver = false

local lastTickCs = 0
local lastDrawCs = 0
local dropAccumulatorCs = 0

local moveHoldDir = 0
local moveHoldTicks = 0
local prevRightX = 0
local prevHardDrop = false

local screenW = 128
local screenH = 64
local cellSize = 3
local boardX = 2
local boardY = 2
local boardPxW = 30
local boardPxH = 45
local panelX = 36
local panelY = 2
local panelW = 64
local panelH = 45
local hudMode = 1
local lastLayoutW = 0
local lastLayoutH = 0

local textFlags = SMLSIZE or 0
local canColor = type(lcd) == "table" and type(lcd.RGB) == "function" and type(lcd.setColor) == "function" and type(CUSTOM_COLOR) == "number"

local uiColors = {
  bg = nil,
  boardBg = nil,
  panelBg = nil,
  frame = nil,
  grid = nil,
  text = nil,
  piece = { nil, nil, nil, nil, nil, nil, nil }
}

local function rgb(r, g, b)
  if canColor then
    return lcd.RGB(r, g, b)
  end
  return nil
end

local function initColors()
  if not canColor then
    return
  end

  uiColors.bg = rgb(244, 246, 249)
  uiColors.boardBg = rgb(230, 234, 240)
  uiColors.panelBg = rgb(235, 239, 243)
  uiColors.frame = rgb(86, 102, 122)
  uiColors.grid = rgb(170, 182, 194)
  uiColors.text = rgb(36, 47, 60)

  uiColors.piece[1] = rgb(76, 176, 196)  -- I
  uiColors.piece[2] = rgb(230, 190, 88)  -- O
  uiColors.piece[3] = rgb(166, 130, 210) -- T
  uiColors.piece[4] = rgb(108, 184, 120) -- S
  uiColors.piece[5] = rgb(214, 108, 108) -- Z
  uiColors.piece[6] = rgb(96, 132, 196)  -- J
  uiColors.piece[7] = rgb(220, 154, 90)  -- L
end

local function drawFilledRect(x, y, w, h, color)
  if w <= 0 or h <= 0 then
    return
  end

  if canColor and color then
    lcd.setColor(CUSTOM_COLOR, color)
    lcd.drawFilledRectangle(x, y, w, h, CUSTOM_COLOR)
    return
  end

  lcd.drawFilledRectangle(x, y, w, h)
end

local function drawRect(x, y, w, h, color)
  if w <= 0 or h <= 0 then
    return
  end

  if canColor and color then
    lcd.setColor(CUSTOM_COLOR, color)
    lcd.drawRectangle(x, y, w, h, CUSTOM_COLOR)
    return
  end

  lcd.drawRectangle(x, y, w, h)
end

local function drawUiText(x, y, text)
  if canColor and uiColors.text then
    lcd.setColor(CUSTOM_COLOR, uiColors.text)
    lcd.drawText(x, y, text, textFlags + CUSTOM_COLOR)
    return
  end

  lcd.drawText(x, y, text, textFlags)
end

local function axis(source)
  local v = getValue(source)
  if type(v) == "number" then
    return v
  end
  return 0
end

local function isBackEvent(event)
  if type(event) ~= "number" or event == 0 then
    return false
  end

  if type(EVT_VIRTUAL_EXIT) == "number" and event == EVT_VIRTUAL_EXIT then
    return true
  end
  if type(EVT_EXIT_BREAK) == "number" and event == EVT_EXIT_BREAK then
    return true
  end
  if type(EVT_EXIT_FIRST) == "number" and event == EVT_EXIT_FIRST then
    return true
  end
  if type(EVT_EXIT_LONG) == "number" and event == EVT_EXIT_LONG then
    return true
  end

  if type(EVT_KEY_BREAK) == "function" and type(KEY_EXIT) == "number" and event == EVT_KEY_BREAK(KEY_EXIT) then
    return true
  end
  if type(EVT_KEY_FIRST) == "function" and type(KEY_EXIT) == "number" and event == EVT_KEY_FIRST(KEY_EXIT) then
    return true
  end

  return false
end

local function boardIndex(x, y)
  return y * BOARD_W + x + 1
end

local function shuffleBag()
  local n = #bag
  for i = n, 2, -1 do
    local j = math.random(i)
    bag[i], bag[j] = bag[j], bag[i]
  end
  bagIndex = 1
end

local function nextPieceFromBag()
  if bagIndex > #bag then
    shuffleBag()
  end
  local id = bag[bagIndex]
  bagIndex = bagIndex + 1
  return id
end

local function clearBoard()
  for i = 1, BOARD_W * BOARD_H do
    board[i] = 0
  end
end

local function collides(pieceId, rot, x, y)
  local shape = PIECES[pieceId][rot]
  for i = 1, 8, 2 do
    local px = x + shape[i]
    local py = y + shape[i + 1]
    if px < 0 or px >= BOARD_W or py >= BOARD_H then
      return true
    end
    if py >= 0 and board[boardIndex(px, py)] ~= 0 then
      return true
    end
  end
  return false
end

local function tryMove(dx, dy)
  local nx = pieceX + dx
  local ny = pieceY + dy
  if not collides(currentPiece, currentRot, nx, ny) then
    pieceX = nx
    pieceY = ny
    return true
  end
  return false
end

local function spawnPiece()
  currentPiece = nextPiece
  nextPiece = nextPieceFromBag()
  currentRot = 1
  pieceX = 3
  pieceY = -1
  if collides(currentPiece, currentRot, pieceX, pieceY) then
    gameOver = true
  end
end

local function clearLines()
  local cleared = 0
  local y = BOARD_H - 1

  while y >= 0 do
    local full = true
    for x = 0, BOARD_W - 1 do
      if board[boardIndex(x, y)] == 0 then
        full = false
        break
      end
    end

    if full then
      cleared = cleared + 1
      for pullY = y, 1, -1 do
        for x = 0, BOARD_W - 1 do
          board[boardIndex(x, pullY)] = board[boardIndex(x, pullY - 1)]
        end
      end
      for x = 0, BOARD_W - 1 do
        board[boardIndex(x, 0)] = 0
      end
    else
      y = y - 1
    end
  end

  return cleared
end

local function applyLineScore(cleared)
  if cleared <= 0 then
    return
  end

  local rewards = { 0, 100, 300, 500, 800 }
  score = score + (rewards[cleared + 1] or 0) * level
  lines = lines + cleared
  level = 1 + floor(lines / 10)
end

local function lockPiece()
  local shape = PIECES[currentPiece][currentRot]
  for i = 1, 8, 2 do
    local px = pieceX + shape[i]
    local py = pieceY + shape[i + 1]
    if py >= 0 and px >= 0 and px < BOARD_W and py < BOARD_H then
      board[boardIndex(px, py)] = currentPiece
    end
  end

  applyLineScore(clearLines())
  spawnPiece()
end

local function rotate(dir)
  local newRot = currentRot + dir
  if newRot > 4 then
    newRot = 1
  elseif newRot < 1 then
    newRot = 4
  end

  local kicks = { 0, 1, -1, 2, -2 }
  for i = 1, #kicks do
    local nx = pieceX + kicks[i]
    if not collides(currentPiece, newRot, nx, pieceY) then
      pieceX = nx
      currentRot = newRot
      return
    end
  end
end

local function hardDrop()
  local dropped = 0
  while tryMove(0, 1) do
    dropped = dropped + 1
  end
  score = score + dropped * 2
  lockPiece()
end

local function baseDropIntervalCs()
  -- Slightly faster level scaling than before.
  local v = 60 - (level - 1) * 5
  if v < 6 then
    v = 6
  end
  return v
end

local function newGame()
  clearBoard()
  score = 0
  lines = 0
  level = 1
  gameOver = false

  moveHoldDir = 0
  moveHoldTicks = 0
  prevRightX = 0
  prevHardDrop = false
  dropAccumulatorCs = 0

  bagIndex = #bag + 1
  shuffleBag()
  nextPiece = nextPieceFromBag()
  spawnPiece()
end

local function updateHorizontal(leftX)
  if abs(leftX) < STICK_THRESHOLD then
    moveHoldDir = 0
    moveHoldTicks = 0
    return
  end

  local dir = leftX > 0 and 1 or -1
  if dir ~= moveHoldDir then
    tryMove(dir, 0)
    moveHoldDir = dir
    moveHoldTicks = 0
    return
  end

  moveHoldTicks = moveHoldTicks + 1
  if moveHoldTicks > DAS_TICKS and ((moveHoldTicks - DAS_TICKS) % ARR_TICKS == 0) then
    tryMove(dir, 0)
  end
end

local function updateTick()
  local leftX = axis("rud")
  local leftY = axis("thr")
  local rightX = axis("ail")
  local rightY = axis("ele")

  if gameOver then
    if abs(leftX) > STICK_THRESHOLD and abs(rightX) > STICK_THRESHOLD then
      newGame()
    end
    return
  end

  updateHorizontal(leftX)

  if rightX > STICK_THRESHOLD and prevRightX <= STICK_THRESHOLD then
    rotate(1)
  elseif rightX < -STICK_THRESHOLD and prevRightX >= -STICK_THRESHOLD then
    rotate(-1)
  end
  prevRightX = rightX

  local hardDropActive = abs(leftY) > HARD_DROP_THRESHOLD
  if hardDropActive and not prevHardDrop then
    prevHardDrop = true
    hardDrop()
    return
  end
  prevHardDrop = hardDropActive

  local softDrop = abs(rightY) > STICK_THRESHOLD
  local interval = baseDropIntervalCs()
  if softDrop then
    interval = max(4, floor(interval / 6))
  end

  dropAccumulatorCs = dropAccumulatorCs + UPDATE_STEP_CS
  while dropAccumulatorCs >= interval do
    dropAccumulatorCs = dropAccumulatorCs - interval
    if not tryMove(0, 1) then
      lockPiece()
      break
    end
    if softDrop then
      score = score + 1
    end
  end
end

local function drawMino(px, py, pieceId, unitSize)
  local totalSize = unitSize or cellSize
  if totalSize < 1 then
    return
  end

  -- Keep monochrome look as a single chunk without tile split accents.
  if not canColor then
    drawFilledRect(px, py, totalSize, totalSize)
    return
  end

  local gap = 0
  if totalSize >= 2 then
    gap = 1
  end

  local x = px + gap
  local y = py + gap
  local size = totalSize - gap
  if size < 1 then
    x = px
    y = py
    size = 1
  end

  local fill = uiColors.piece[pieceId] or uiColors.text
  drawFilledRect(x, y, size, size, fill)
  if size >= 3 then
    drawRect(x, y, size, size, uiColors.frame)
  end

  if size >= 7 then
    -- Split each mino into 2x2 inner squares for a crisp tiled look.
    local midX = x + floor(size / 2)
    local midY = y + floor(size / 2)
    drawFilledRect(midX, y + 1, 1, size - 2, uiColors.grid)
    drawFilledRect(x + 1, midY, size - 2, 1, uiColors.grid)
  elseif size >= 5 then
    drawRect(x + 1, y + 1, size - 2, size - 2, uiColors.grid)
  end
end

local function drawNextPreview(x, y, w, h)
  if w < 4 or h < 4 then
    return
  end

  local shape = PIECES[nextPiece][1]
  if not shape then
    return
  end

  local minX, minY = 99, 99
  local maxX, maxY = -99, -99
  for i = 1, 8, 2 do
    local sx = shape[i]
    local sy = shape[i + 1]
    if sx < minX then minX = sx end
    if sx > maxX then maxX = sx end
    if sy < minY then minY = sy end
    if sy > maxY then maxY = sy end
  end

  local shapeW = maxX - minX + 1
  local shapeH = maxY - minY + 1
  local cell = cellSize
  local previewW = shapeW * cell
  local previewH = shapeH * cell
  if previewW > w or previewH > h then
    return
  end

  local px0 = x + floor((w - previewW) / 2)
  local py0 = y + floor((h - previewH) / 2)

  for i = 1, 8, 2 do
    local sx = shape[i] - minX
    local sy = shape[i + 1] - minY
    drawMino(px0 + sx * cell, py0 + sy * cell, nextPiece, cell)
  end
end

local function drawBoardCells()
  if canColor then
    drawFilledRect(boardX, boardY, boardPxW, boardPxH, uiColors.boardBg)
    drawRect(boardX - 1, boardY - 1, boardPxW + 2, boardPxH + 2, uiColors.frame)
  else
    drawRect(boardX - 1, boardY - 1, boardPxW + 2, boardPxH + 2)
  end

  for y = 0, BOARD_H - 1 do
    for x = 0, BOARD_W - 1 do
      local pieceId = board[boardIndex(x, y)]
      if pieceId ~= 0 then
        local px = boardX + x * cellSize
        local py = boardY + y * cellSize
        drawMino(px, py, pieceId)
      end
    end
  end

  if not gameOver then
    local shape = PIECES[currentPiece][currentRot]
    for i = 1, 8, 2 do
      local x = pieceX + shape[i]
      local y = pieceY + shape[i + 1]
      if y >= 0 then
        local px = boardX + x * cellSize
        local py = boardY + y * cellSize
        drawMino(px, py, currentPiece)
      end
    end
  end
end

local function drawHud()
  if canColor then
    drawFilledRect(panelX - 1, panelY - 1, panelW + 2, panelH + 2, uiColors.panelBg)
    drawRect(panelX - 1, panelY - 1, panelW + 2, panelH + 2, uiColors.frame)
  end

  if hudMode == 1 then
    drawUiText(panelX, panelY + 1, "Game-stacker")
    drawUiText(panelX, panelY + 11, "Score " .. score)
    drawUiText(panelX, panelY + 20, "Line " .. lines)
    drawUiText(panelX, panelY + 29, "Level " .. level)

    local nextLabelY = panelY + 38
    local boxY = nextLabelY + 9
    local boxW = panelW - 4
    local boxH = panelH - (boxY - panelY) - 3
    if boxW > 8 and boxH > 8 then
      drawUiText(panelX, nextLabelY, "Next")
      drawRect(panelX, boxY, boxW, boxH, uiColors.frame)
      drawNextPreview(panelX + 1, boxY + 1, boxW - 2, boxH - 2)
    end
    return
  end

  if hudMode == 2 then
    drawUiText(panelX + 1, panelY + 1, "Score " .. score)
    drawUiText(panelX + 1, panelY + 9, "Line " .. lines .. " Level " .. level)
    return
  end

  drawUiText(panelX, panelY, "Level " .. level .. " Score " .. score)
end

local function drawOverlay()
  if not gameOver then
    return
  end

  local x = boardX + 2
  local y = boardY + floor(boardPxH / 2) - 6
  if canColor then
    drawFilledRect(x - 1, y - 1, boardPxW - 2, 14, uiColors.panelBg)
    drawRect(x - 1, y - 1, boardPxW - 2, 14, uiColors.frame)
  else
    drawRect(x - 1, y - 1, boardPxW - 2, 14)
  end
  drawUiText(x + 2, y + 2, "GAME OVER")
end

local function render()
  if canColor then
    drawFilledRect(0, 0, screenW, screenH, uiColors.bg)
  else
    lcd.clear()
  end
  drawBoardCells()
  drawHud()
  drawOverlay()
end

local function updateLayout()
  screenW = LCD_W or 128
  screenH = LCD_H or 64

  local margin = 1
  local sidePanelWidth = 64
  local bottomPanelHeight = 14

  local sideCell = min(
    floor((screenW - sidePanelWidth - margin * 3) / BOARD_W),
    floor((screenH - margin * 2) / BOARD_H)
  )

  if sideCell >= 2 then
    hudMode = 1
    cellSize = sideCell
    boardPxW = cellSize * BOARD_W
    boardPxH = cellSize * BOARD_H
    panelW = sidePanelWidth
    panelH = boardPxH

    local totalWidth = boardPxW + margin + panelW
    boardX = max(1, floor((screenW - totalWidth) / 2))
    boardY = max(1, floor((screenH - boardPxH) / 2))
    panelX = boardX + boardPxW + margin
    panelY = boardY + 1
  else
    local bottomCell = min(
      floor((screenW - margin * 2) / BOARD_W),
      floor((screenH - bottomPanelHeight - margin * 3) / BOARD_H)
    )

    if bottomCell >= 2 then
      hudMode = 2
      cellSize = bottomCell
      boardPxW = cellSize * BOARD_W
      boardPxH = cellSize * BOARD_H
      panelW = screenW - margin * 2
      panelH = bottomPanelHeight

      local totalHeight = boardPxH + margin + panelH
      boardX = max(1, floor((screenW - boardPxW) / 2))
      boardY = max(1, floor((screenH - totalHeight) / 2))
      panelX = margin
      panelY = boardY + boardPxH + margin
    else
      hudMode = 3
      cellSize = min(
        floor((screenW - margin * 2) / BOARD_W),
        floor((screenH - margin * 2) / BOARD_H)
      )
      if cellSize < 1 then
        cellSize = 1
      end

      boardPxW = cellSize * BOARD_W
      boardPxH = cellSize * BOARD_H
      boardX = max(1, floor((screenW - boardPxW) / 2))
      boardY = max(1, floor((screenH - boardPxH) / 2))
      panelW = boardPxW
      panelH = 8
      panelX = boardX
      panelY = max(0, boardY - 9)
    end
  end

  lastLayoutW = screenW
  lastLayoutH = screenH
end

local function init()
  math.randomseed((getTime() or 0) + 1337)
  initColors()
  updateLayout()
  newGame()
  lastTickCs = getTime() or 0
  lastDrawCs = lastTickCs
end

local function run(_event)
  if isBackEvent(_event) then
    newGame()
  end

  local nowCs = getTime() or 0

  local currentW = LCD_W or 128
  local currentH = LCD_H or 64
  if currentW ~= lastLayoutW or currentH ~= lastLayoutH then
    updateLayout()
  end

  if lastTickCs == 0 then
    lastTickCs = nowCs
  end

  local steps = 0
  while (nowCs - lastTickCs) >= UPDATE_STEP_CS and steps < MAX_CATCHUP_STEPS do
    updateTick()
    lastTickCs = lastTickCs + UPDATE_STEP_CS
    steps = steps + 1
  end

  if (nowCs - lastDrawCs) >= DRAW_STEP_CS then
    render()
    lastDrawCs = nowCs
  end

  return 0
end

return {
  init = init,
  run = run
}
