-- getting all the services we need from roblox so we can use them throughout the script
local MarketplaceService = game:GetService("MarketplaceService")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local ServerStorage = game:GetService("ServerStorage")
local HttpService = game:GetService("HttpService")
local RunService = game:GetService("RunService")

-- loading in all the custom modules that handle different parts of the game logic
local VariableModule = require(ServerStorage.MainModules.VariableModule)
local ProductsModule = require(VariableModule.ProductsModule)
local PassModule = require(VariableModule.PassModule)
local BaseModule = require(VariableModule.BaseModule)
local CharacterModels = ReplicatedStorage.Characters
local FormatModule = require(VariableModule.FormatModule)
local SpawnModule = require(VariableModule.SpawnModule)
local Mutations = require(VariableModule.MutationsModule)
local RebirthModule = require(VariableModule.RebirthModule)
local CharacterModule = require(VariableModule.CharacterModule)

-- setting up all the tables and constants we use to track purchases and prevent exploits
local ProductFunctions = {}
local ReceiptCache = {}
local PassCache = {}
local PurchaseLocks = {}
local DragonQuantityLocks = {}
local PurchaseHistory = {}
local RECEIPT_CACHE_EXPIRY = 300
local MAX_RETRY_ATTEMPTS = 3
local RETRY_DELAY = 1
local PURCHASE_COOLDOWN = 0.5

-- generates a unique identifier for every transaction so we can trace purchases through the system
local function GenerateTransactionId()
	return HttpService:GenerateGUID(false) .. "-" .. tostring(os.clock())
end

-- returns the current server time as a unix timestamp for logging and cache expiry calculations
local function GetTimestamp()
	return os.time()
end

-- recursively copies a table and all its nested tables so we dont accidentally mutate shared data
local function DeepCopy(Original)
	local Copy = {}
	for Key, Value in pairs(Original) do
		if type(Value) == "table" then
			Copy[Key] = DeepCopy(Value)
		else
			Copy[Key] = Value
		end
	end
	return Copy
end

-- wraps any function call in a pcall so errors get caught and logged instead of crashing the server
local function SafeCall(Callback, ...)
	local Success, Result = pcall(Callback, ...)
	if not Success then
		warn("[ProductHandler] Error: " .. tostring(Result))
		return nil, Result
	end
	return Result, nil
end

-- tries to acquire a mutex style lock on a key so only one operation can happen at a time per key
local function AcquireLock(LockTable, Key)
	if LockTable[Key] then
		return false
	end
	LockTable[Key] = true
	return true
end

-- releases a previously acquired lock so other operations waiting on that key can proceed
local function ReleaseLock(LockTable, Key)
	LockTable[Key] = nil
end

-- checks whether a player reference is still valid and they havent disconnected from the server yet
local function ValidatePlayer(Player)
	if not Player then return false end
	if not Player.Parent then return false end
	if not Player:IsDescendantOf(game.Players) then return false end
	return true
end

-- checks if this player has purchased this same product too recently to prevent rapid fire abuse
local function IsOnCooldown(Player, ProductId)
	local Key = Player.UserId .. "_" .. ProductId
	local History = PurchaseHistory[Key]
	if History and (os.clock() - History) < PURCHASE_COOLDOWN then
		return true
	end
	PurchaseHistory[Key] = os.clock()
	return false
end

-- goes through the receipt cache and removes any entries that have been sitting there too long
local function CleanExpiredReceipts()
	local Now = GetTimestamp()
	for ReceiptId, Data in pairs(ReceiptCache) do
		if (Now - Data.Timestamp) > RECEIPT_CACHE_EXPIRY then
			ReceiptCache[ReceiptId] = nil
		end
	end
end

-- searches through all the text labels in the workspace to find the one showing dragon stock count
local function GetDragonQuantityLabel(ProductData)
	local TargetPattern = "/" .. tostring(ProductData.TotalQuantity) .. " LEFT"
	local Candidates = {}

	-- iterating every descendant in the workspace looking for text labels that match our pattern
	for _, Descendant in ipairs(game.Workspace:GetDescendants()) do
		if Descendant:IsA("TextLabel") then
			if Descendant.Text:find(TargetPattern, 1, true) then
				table.insert(Candidates, Descendant)
			end
		end
	end

	-- if we found no matching labels then there is nothing to update so return nil
	if #Candidates == 0 then return nil end

	-- if there is exactly one match then we know for sure it is the right label
	if #Candidates == 1 then return Candidates[1] end

	-- if multiple labels matched we prefer the one that lives inside the dragon shop gui hierarchy
	for _, Candidate in ipairs(Candidates) do
		if Candidate:FindFirstAncestor("DragonShop") then
			return Candidate
		end
	end

	return Candidates[1]
end

-- reads the current quantity from the label in the workspace and syncs it back into our product data
local function SyncDragonQuantity(ProductData)
	local QuantityLabel = GetDragonQuantityLabel(ProductData)
	if not QuantityLabel then return false end

	-- extracting the number before the slash using a pattern match on the label text content
	local Pattern = "(%d+)/" .. tostring(ProductData.TotalQuantity)
	local Quantity = tonumber(string.match(QuantityLabel.Text, Pattern))

	-- making sure the parsed quantity is a valid number within the expected range before applying it
	if Quantity and Quantity >= 0 and Quantity <= ProductData.TotalQuantity then
		ProductData.QuantityAvailable = Quantity
		return true
	end

	return false
end

-- updates the text label in the workspace to reflect the current remaining stock of the dragon item
local function UpdateDragonQuantityLabel(ProductData)
	local QuantityLabel = GetDragonQuantityLabel(ProductData)
	if not QuantityLabel then return end

	local NewText = "ONLY " .. tostring(ProductData.QuantityAvailable) .. "/" .. tostring(ProductData.TotalQuantity) .. " LEFT"
	QuantityLabel.Text = NewText

	-- changing the label color to red when stock is critically low so players feel the urgency
	if ProductData.QuantityAvailable <= 3 then
		QuantityLabel.TextColor3 = Color3.fromRGB(255, 50, 50)
	-- changing to orange when stock drops below twenty five percent of total available quantity
	elseif ProductData.QuantityAvailable <= math.floor(ProductData.TotalQuantity * 0.25) then
		QuantityLabel.TextColor3 = Color3.fromRGB(255, 170, 0)
	-- keeping it white when there is still plenty of stock remaining for purchase
	else
		QuantityLabel.TextColor3 = Color3.fromRGB(255, 255, 255)
	end

	-- doing a small pop animation on the label so players notice the quantity just changed visually
	local OriginalSize = QuantityLabel.Size
	task.spawn(function()
		QuantityLabel.Size = OriginalSize + UDim2.new(0.02, 0, 0.02, 0)
		task.wait(0.15)
		if QuantityLabel and QuantityLabel.Parent then
			QuantityLabel.Size = OriginalSize
		end
	end)
end

-- atomically decrements dragon stock by one using a lock to prevent race conditions between buyers
local function TakeDragonQuantity(ProductData)
	local LockKey = "dragon_" .. tostring(ProductData.ID)

	-- trying to acquire the lock and bailing out immediately if another purchase is already in progress
	if not AcquireLock(DragonQuantityLocks, LockKey) then
		return false
	end

	local Success = false

	-- syncing from the label first in case another server or process changed the quantity externally
	SyncDragonQuantity(ProductData)

	-- only allowing the purchase to go through if there is at least one unit still available
	if ProductData.QuantityAvailable > 0 then
		ProductData.QuantityAvailable -= 1
		UpdateDragonQuantityLabel(ProductData)
		Success = true
	end

	-- always releasing the lock even if the purchase failed so we dont permanently block future buys
	ReleaseLock(DragonQuantityLocks, LockKey)
	return Success
end

-- creates a standardized data table from a tool instance for saving into the players inventory data
local function CreateToolData(Tool)
	local ToolData = {}
	ToolData.CharacterTool = true
	ToolData.CharacterName = Tool:GetAttribute("Character")
	ToolData.Mutation = Tool:GetAttribute("Mutation")
	ToolData.Level = Tool:GetAttribute("Level") or 1
	ToolData.AcquiredAt = GetTimestamp()
	ToolData.TransactionId = GenerateTransactionId()
	return ToolData
end

-- handles the full flow of creating a character tool and placing it into the players backpack safely
local function GrantCharacterTool(Player, CharacterModel, Mutation, Level)
	local ClonedModel = CharacterModel:Clone()
	local Tool = BaseModule.CreateTool(ClonedModel, Mutation or "Normal", Level or 1)

	-- if tool creation failed for some reason we warn and return nil so the caller can handle it
	if not Tool then
		warn("[ProductHandler] tool creation failed for player " .. Player.Name)
		return nil, nil
	end

	Tool.Parent = Player.Backpack
	local ToolData = CreateToolData(Tool)
	return Tool, ToolData
end

-- applies mutation visual effects like highlights and color tinting to a character model before granting
local function ApplyMutationVisuals(CharacterModel, MutationName)
	-- skipping all visual changes if the mutation is normal since normal characters have no special effects
	if MutationName == "Normal" then return end

	-- checking that the mutation actually exists in our mutations table before trying to use its data
	if not Mutations[MutationName] then return end

	local MutationData = Mutations[MutationName]
	local MutationColor

	-- color sequences store multiple keypoints so we grab the first one as the representative color
	if typeof(MutationData.Color) == "ColorSequence" then
		MutationColor = MutationData.Color.Keypoints[1].Value
	else
		MutationColor = MutationData.Color
	end

	-- creating a highlight instance that gives the character a glowing outline and fill color overlay
	local Highlight = Instance.new("Highlight")
	Highlight.DepthMode = Enum.HighlightDepthMode.Occluded
	Highlight.Enabled = true
	Highlight.FillTransparency = 0.7
	Highlight.FillColor = MutationColor
	Highlight.OutlineColor = MutationColor
	Highlight.Name = "MutationHighlight"
	Highlight.Parent = CharacterModel

	-- multiplying each parts original color by the mutation color and clamping to valid color range
	for _, Descendant in ipairs(CharacterModel:GetDescendants()) do
		if Descendant:IsA("BasePart") then
			local Original = Descendant.Color
			Descendant.Color = Color3.new(
				math.clamp(Original.R * MutationColor.R, 0, 1),
				math.clamp(Original.G * MutationColor.G, 0, 1),
				math.clamp(Original.B * MutationColor.B, 0, 1)
			)
		end
	end
end

-- fires a popup notification to the player with a message and optional type and color parameters
local function NotifyPlayer(Player, Message, NotificationType, NotificationColor)
	-- making sure the player is still connected before trying to fire a remote event to their client
	if not ValidatePlayer(Player) then return end
	VariableModule.Events.Popup:FireClient(Player, Message, NotificationType or false, NotificationColor or Color3.fromRGB(85, 255, 0))
end

-- sends updated leaderboard values to the client so the players ui reflects their current stats accurately
local function UpdateLeaderboardDisplays(Player, PlayerData)
	if not ValidatePlayer(Player) then return end
	VariableModule.Events.UpdateSpeed:FireClient(Player, PlayerData.Leaderstats["Jump Power"], PlayerData.Rebirths)
	VariableModule.Events.UpdateRebirth:FireClient(Player, PlayerData.Leaderstats["Jump Power"], PlayerData.Rebirths, PlayerData.Multiplier)
	VariableModule.Events.UpdateCash:FireClient(Player, FormatModule.Abbreviate(PlayerData.Leaderstats.Cash))
end

-- creates the pass folder for a new player and checks which game passes they already own on join
local function InitializePlayerPasses(Player)
	local PassFolder = Instance.new("Folder")
	PassFolder.Name = "PassFolder"
	PassFolder.Parent = Player

	local Promises = {}

	-- looping through every pass defined in the pass module and creating a bool value for each one
	for PassName, PassId in pairs(PassModule) do
		local PassValue = Instance.new("BoolValue")
		PassValue.Name = PassName
		PassValue.Parent = PassFolder

		-- spawning each ownership check on its own thread so one slow api call doesnt block the rest
		table.insert(Promises, task.spawn(function()
			local Owned, Error = SafeCall(function()
				return MarketplaceService:UserOwnsGamePassAsync(Player.UserId, PassId)
			end)

			if Owned then
				PassValue.Value = true
				PassCache[Player.UserId .. "_" .. PassId] = true
			end
		end))
	end
end

-- handles the moment a player finishes buying a game pass by updating their pass folder and cache
local function HandlePassPurchase(Player, PassId)
	-- searching through all known passes to find which one matches the id that was just purchased
	for PassName, Id in pairs(PassModule) do
		if Id == PassId then
			local PassFolder = Player:WaitForChild("PassFolder", 10)
			if PassFolder then
				local PassValue = PassFolder:WaitForChild(PassName, 5)
				if PassValue then
					PassValue.Value = true
					PassCache[Player.UserId .. "_" .. PassId] = true
				end
			end
			break
		end
	end
end

-- when a player joins the server we initialize all their game pass values and check ownership
game.Players.PlayerAdded:Connect(function(Player)
	InitializePlayerPasses(Player)
end)

-- when a player leaves we clean up all their cached data so we dont leak memory over time
game.Players.PlayerRemoving:Connect(function(Player)
	-- removing all pass cache entries that belong to this specific player who just disconnected
	for Key, _ in pairs(PassCache) do
		if Key:find(tostring(Player.UserId)) then
			PassCache[Key] = nil
		end
	end
	-- removing all purchase cooldown history for this player since they are no longer on the server
	for Key, _ in pairs(PurchaseHistory) do
		if Key:find(tostring(Player.UserId)) then
			PurchaseHistory[Key] = nil
		end
	end
	PurchaseLocks[Player.UserId] = nil
end)

-- listening for when a player finishes the game pass purchase prompt so we can grant it immediately
MarketplaceService.PromptGamePassPurchaseFinished:Connect(function(Player, ID, WasPurchased)
	if WasPurchased then
		HandlePassPurchase(Player, ID)
	end
end)

-- defining all the individual product handler functions organized by product name for clean dispatch
local ProductHandlers = {
	-- gives the player a completely random character from the available character models collection
	RandomCharacter = function(Player, PlayerData, ProductData)
		local ValidCharacters = {}

		-- building a filtered list of only the characters that actually exist in the character module
		for _, CharModel in ipairs(CharacterModels:GetChildren()) do
			if CharacterModule[CharModel.Name] then
				table.insert(ValidCharacters, CharModel.Name)
			end
		end

		-- if somehow there are no valid characters at all we bail out and log a warning for debugging
		if #ValidCharacters == 0 then
			warn("[ProductHandler] no valid characters found in character models folder")
			return false
		end

		-- using fisher yates shuffle algorithm to randomize the list fairly before picking from it
		for i = #ValidCharacters, 2, -1 do
			local j = math.random(1, i)
			ValidCharacters[i], ValidCharacters[j] = ValidCharacters[j], ValidCharacters[i]
		end

		-- picking one random character from the shuffled list and granting it as a tool to the player
		local ChosenIndex = math.random(1, #ValidCharacters)
		local ChosenChar = ValidCharacters[ChosenIndex]

		local Tool, ToolData = GrantCharacterTool(Player, CharacterModels[ChosenChar], "Normal", 1)
		if not Tool then return false end

		table.insert(PlayerData.Tools, ToolData)
		NotifyPlayer(Player, "Obtained: " .. ChosenChar, false, Color3.fromRGB(85, 255, 0))
		return true
	end,

	-- adds ten jump power to the players stats and updates all their leaderboard displays accordingly
	Jump10 = function(Player, PlayerData, ProductData)
		local PreviousPower = PlayerData.Leaderstats["Jump Power"]
		PlayerData.Leaderstats["Jump Power"] += 10

		-- capping jump power at five hundred so players cant break the physics by jumping too high
		local MaxJump = 500
		if PlayerData.Leaderstats["Jump Power"] > MaxJump then
			PlayerData.Leaderstats["Jump Power"] = MaxJump
		end

		-- calculating how much they actually gained in case the cap reduced the effective boost amount
		local ActualGain = PlayerData.Leaderstats["Jump Power"] - PreviousPower

		UpdateLeaderboardDisplays(Player, PlayerData)
		NotifyPlayer(Player, "+" .. ActualGain .. " Jump Power", false, Color3.fromRGB(85, 255, 0))
		return true
	end,

	-- adds the specified cash amount to the players balance with optional double cash pass multiplier
	Cash = function(Player, PlayerData, ProductData)
		local Multiplier = 1

		-- checking if the player owns the double cash game pass to give them a bonus on their purchase
		local PassFolder = Player:FindFirstChild("PassFolder")
		if PassFolder then
			local DoubleCashPass = PassFolder:FindFirstChild("DoubleCash")
			if DoubleCashPass and DoubleCashPass.Value then
				Multiplier = 2
			end
		end

		local FinalCash = ProductData.Cash * Multiplier
		PlayerData.Leaderstats.Cash += FinalCash

		-- preventing cash from exceeding the maximum safe number to avoid floating point weirdness
		local MAX_CASH = 1e18
		if PlayerData.Leaderstats.Cash > MAX_CASH then
			PlayerData.Leaderstats.Cash = MAX_CASH
		end

		-- building the notification string with a bonus suffix if the double cash multiplier was applied
		local DisplayAmount = FormatModule.Abbreviate(FinalCash)
		local SuffixText = Multiplier > 1 and " (x" .. Multiplier .. " BONUS!)" or ""

		NotifyPlayer(Player, "+$" .. DisplayAmount .. SuffixText, false, Color3.fromRGB(85, 255, 0))
		VariableModule.Events.UpdateCash:FireClient(Player, FormatModule.Abbreviate(PlayerData.Leaderstats.Cash))
		return true
	end,

	-- grants the player two specific characters plus bonus cash as a bundled starter pack deal
	StarterPack = function(Player, PlayerData, ProductData)
		local ToolsGranted = 0

		-- creating and granting the first character from the starter pack bundle to the players backpack
		local Tool1, ToolData1 = GrantCharacterTool(Player, CharacterModels[ProductData.Character], "Normal", 1)
		if Tool1 then
			table.insert(PlayerData.Tools, ToolData1)
			BaseModule.IndexCharacter(Player, ProductData.Character, "Normal")
			ToolsGranted += 1
		end

		-- creating and granting the second character from the starter pack bundle to the players backpack
		local Tool2, ToolData2 = GrantCharacterTool(Player, CharacterModels[ProductData.Character2], "Normal", 1)
		if Tool2 then
			table.insert(PlayerData.Tools, ToolData2)
			BaseModule.IndexCharacter(Player, ProductData.Character2, "Normal")
			ToolsGranted += 1
		end

		-- adding the bonus cash that comes with the starter pack on top of the two character tools
		PlayerData.Leaderstats.Cash += ProductData.Cash

		NotifyPlayer(Player, "+$" .. FormatModule.Abbreviate(ProductData.Cash), false, Color3.fromRGB(85, 255, 0))
		VariableModule.Events.UpdateCash:FireClient(Player, FormatModule.Abbreviate(PlayerData.Leaderstats.Cash))
		VariableModule.Events.IndexCharacter:FireClient(Player, PlayerData.CharactersIndexed)

		-- logging a warning if not all tools were successfully granted so we can investigate data issues
		if ToolsGranted < 2 then
			warn("[ProductHandler] starter pack only granted " .. ToolsGranted .. " out of 2 tools")
		end

		return true
	end,

	-- handles the limited edition dragon purchase with quantity tracking and atomic stock decrement
	DragonCannelloni = function(Player, PlayerData, ProductData)
		-- trying to take one from the limited stock and showing sold out if none remain available
		if not TakeDragonQuantity(ProductData) then
			NotifyPlayer(Player, "Sold out", false, Color3.fromRGB(255, 0, 0))
			return false
		end

		local Tool, ToolData = GrantCharacterTool(Player, CharacterModels[ProductData.Character], ProductData.Mutation, 1)

		-- if tool creation failed after we already decremented stock we need to roll back the quantity
		if not Tool then
			ProductData.QuantityAvailable += 1
			UpdateDragonQuantityLabel(ProductData)
			return false
		end

		table.insert(PlayerData.Tools, ToolData)
		BaseModule.IndexCharacter(Player, ProductData.Character, ProductData.Mutation)
		VariableModule.Events.IndexCharacter:FireClient(Player, PlayerData.CharactersIndexed)

		-- showing a gold colored notification because this is a rare exclusive limited edition character
		NotifyPlayer(Player, "Exclusive: " .. ProductData.Character, false, Color3.fromRGB(255, 215, 0))
		return true
	end,

	-- lets the player steal a copy of another players character using attributes set on the player object
	Steal = function(Player, PlayerData, ProductData)
		local StealName = Player:GetAttribute("StealName")
		local StealMutation = Player:GetAttribute("StealMutation")

		-- both the steal name and mutation attributes must be set before we can process this purchase
		if not StealName or not StealMutation then
			warn("[ProductHandler] missing steal attributes on player " .. Player.Name)
			return false
		end

		-- verifying that the character they are trying to steal actually exists in the models folder
		local SourceModel = CharacterModels:FindFirstChild(StealName)
		if not SourceModel then
			warn("[ProductHandler] invalid steal target character: " .. tostring(StealName))
			return false
		end

		local CharacterModel = SourceModel:Clone()

		-- applying all the mutation visual effects like highlights and color tinting to the cloned model
		ApplyMutationVisuals(CharacterModel, StealMutation)

		-- if the mutation is normal we still add a disabled highlight placeholder for consistency
		if StealMutation == "Normal" then
			local DefaultHighlight = Instance.new("Highlight")
			DefaultHighlight.DepthMode = Enum.HighlightDepthMode.Occluded
			DefaultHighlight.Enabled = false
			DefaultHighlight.FillTransparency = 0.5
			DefaultHighlight.Name = "MutationHighlight"
			DefaultHighlight.Parent = CharacterModel
		end

		-- creating the final tool from the prepared model and bailing out if something went wrong
		local Tool = BaseModule.CreateTool(CharacterModel, StealMutation)
		if not Tool then return false end

		Tool.Parent = Player.Backpack
		local ToolData = CreateToolData(Tool)
		table.insert(PlayerData.Tools, ToolData)

		-- clearing the steal attributes now that we have processed them so they cant be reused accidentally
		Player:SetAttribute("StealName", nil)
		Player:SetAttribute("StealMutation", nil)

		-- using a purple notification color to match the sneaky thematic vibe of stealing a character
		NotifyPlayer(Player, "Stolen: " .. StealName, false, Color3.fromRGB(170, 0, 255))
		return true
	end,
}

-- registering each product from the products module by mapping its id to the correct handler function
for ProductName, ProductData in pairs(ProductsModule) do
	local HandlerName = ProductName

	-- all four cash tier products share the same handler since they only differ in the cash amount
	if ProductName == "Cash1" or ProductName == "Cash2" or ProductName == "Cash3" or ProductName == "Cash4" then
		HandlerName = "Cash"
	end

	local Handler = ProductHandlers[HandlerName]

	-- wrapping each handler in a function that gets the character and player data before calling it
	if Handler then
		ProductFunctions[ProductData.ID] = function(Receipt, Player)
			local Character = Player.Character or Player.CharacterAdded:Wait()
			local PlayerData = require(Player:WaitForChild("PlayerData"))
			return Handler(Player, PlayerData, ProductData)
		end
	else
		warn("[ProductHandler] no handler registered for product: " .. ProductName)
	end
end

-- the main receipt processing callback that roblox calls whenever a developer product purchase happens
local function ProcessReceipt(ReceiptInfo)
	local TransactionId = GenerateTransactionId()
	local UserId = ReceiptInfo.PlayerId
	local ProductId = ReceiptInfo.ProductId
	local PurchaseId = ReceiptInfo.PurchaseId

	-- checking if we already successfully processed this exact receipt to avoid granting items twice
	if ReceiptCache[PurchaseId] then
		local CachedResult = ReceiptCache[PurchaseId]
		if CachedResult.Granted then
			return Enum.ProductPurchaseDecision.PurchaseGranted
		end
	end

	-- periodically cleaning out old receipt cache entries so the table doesnt grow forever in memory
	CleanExpiredReceipts()

	-- making sure the player is still in the server before we try to grant them anything at all
	local Player = game.Players:GetPlayerByUserId(UserId)
	if not ValidatePlayer(Player) then
		return Enum.ProductPurchaseDecision.NotProcessedYet
	end

	-- rejecting purchases that come in too fast in a row which usually indicates some kind of exploit
	if IsOnCooldown(Player, ProductId) then
		return Enum.ProductPurchaseDecision.NotProcessedYet
	end

	-- acquiring a per player lock so we process only one purchase at a time to prevent race conditions
	if not AcquireLock(PurchaseLocks, UserId) then
		return Enum.ProductPurchaseDecision.NotProcessedYet
	end

	local FinalDecision = Enum.ProductPurchaseDecision.NotProcessedYet

	-- looking up the handler function for this specific product id in our registered handlers table
	local Handler = ProductFunctions[ProductId]
	if Handler then
		-- attempting the purchase up to three times with increasing delays between each retry attempt
		for Attempt = 1, MAX_RETRY_ATTEMPTS do
			local Result, Error = SafeCall(Handler, ReceiptInfo, Player)

			-- if an error occurred we log it and wait before retrying with an increasing backoff delay
			if Error then
				warn("[ProductHandler] attempt " .. Attempt .. " failed: " .. tostring(Error))
				if Attempt < MAX_RETRY_ATTEMPTS then
					task.wait(RETRY_DELAY * Attempt)
				end
			elseif Result then
				-- the handler returned true so we cache this receipt and confirm the purchase with roblox
				ReceiptCache[PurchaseId] = {
					Granted = true,
					Timestamp = GetTimestamp(),
					TransactionId = TransactionId,
					ProductId = ProductId,
					UserId = UserId,
				}

				NotifyPlayer(Player, "Purchase successful", "Purchase")
				FinalDecision = Enum.ProductPurchaseDecision.PurchaseGranted
				break
			else
				-- the handler returned false meaning it intentionally declined so we stop retrying
				break
			end
		end
	else
		warn("[ProductHandler] no handler found for product id: " .. tostring(ProductId))
	end

	-- always releasing the purchase lock for this player regardless of whether the purchase succeeded
	ReleaseLock(PurchaseLocks, UserId)
	return FinalDecision
end

-- assigning our receipt processor to the marketplace service so roblox calls it for every purchase
MarketplaceService.ProcessReceipt = ProcessReceipt

-- running a background loop that cleans up expired receipt cache entries every sixty seconds forever
task.spawn(function()
	while true do
		task.wait(60)
		CleanExpiredReceipts()
	end
end)