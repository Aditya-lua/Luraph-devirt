-- ts a file that came from discord.gg/tbjBPTRnp
-- Decode every reachable VM path after the observed application has finished.
-- The generated walkers retain VM decoding but omit guest calls and mutations.
local prototypes, prototypeIds, prototypeSites = {}, {}, {}
-- Every branch is walked from the start of its function, so long functions repeat many steps.
local walkLimit = __WALK_LIMIT__
local active
local unknown, nilValue = {}, {}
local buffers = buffer or env.buffer
local shared = {[env]=true,[_G]=true}
for _,name in ipairs({'string','table','math','coroutine','bit','bit32','buffer','debug','utf8'}) do
    if env[name] then shared[env[name]] = true end
end
-- Constant columns decode an entry on its first read and drop the encoded form. Restoring a
-- column must therefore put back the decoded, still unpatched value, not an empty slot.
local pristine, hooked = setmetatable({}, {__mode='k'}), {}
local function watch(column, copy)
    local meta = getmetatable(column)
    if type(meta) ~= 'table' or type(raw(meta,'__index')) ~= 'function' then return end
    local copies = pristine[column]
    if not copies then copies = {} pristine[column] = copies end
    copies[#copies+1] = copy
    if hooked[meta] then return end
    hooked[meta] = true
    local decode = meta.__index
    meta.__index = function(target, key)
        local value = decode(target, key)
        if value ~= nil and pristine[target] then
            for _,saved in ipairs(pristine[target]) do
                if saved[key] == nil then saved[key] = value end
            end
        end
        return value
    end
end
local function snapshot(root)
    local saved = {}
    local function visit(value)
        if saved[value] or shared[value] or value == unknown or value == nilValue then return end
        if type(value)=='buffer' and buffers then
            local size = buffers.len(value)
            local copy = buffers.create(size)
            buffers.copy(copy,0,value,0,size)
            saved[value] = copy
        elseif type(value)=='table' then
            local copy = {}
            saved[value] = copy
            watch(value, copy)
            for key,item in next,value do
                copy[key] = item
                visit(key)
                visit(item)
            end
        end
    end
    visit(root)
    return saved
end
local function restore(saved)
    for original,copy in next,saved do
        if type(original)=='buffer' then
            buffers.copy(original,0,copy,0,buffers.len(copy))
        else
            for key,item in next,original do
                if copy[key] == nil then rawset(original,key,nil) end
            end
            for key,item in next,copy do
                if not rawequal(rawget(original,key),item) then rawset(original,key,item) end
            end
        end
    end
end
-- While a path is repeated up to its new turn, every instruction on it was already reported.
local function record(line)
    if active.quiet then return end
    active.bytes = active.bytes + #line + 1
    if active.bytes > byteLimit then error('decode byte limit', 0) end
    active.events[#active.events+1] = line
end
local tableValue, functionValue = {}, {}
local functions, prototypeOf = {}, {}  -- values that stand for one known guest function, and back
env.__unknown152, env.__nil152 = unknown, nilValue
env.__table152, env.__function152 = tableValue, functionValue
env.__registers152 = function() return setmetatable({}, {__index=function() return unknown end}) end
local function invalidate(registers, base, count, sources)
    if count < 0 or count > 4096 then error('invalid decode register range', 0) end
    for slot=base,base+count-1 do
        if sources then active.define(slot,unpackValues(sources)) sources = nil
        else active.define(slot) end
        registers[slot] = unknown
    end
end
env.__invalidate152 = invalidate
env.__clear152 = function(registers, first, last)
    invalidate(registers, first, math.max(0,last-first+1))
    for slot=first,last do registers[slot] = nilValue end
end
local operators = {
    ['+']=function(a,b) return a+b end, ['-']=function(a,b) return a-b end,
    ['*']=function(a,b) return a*b end, ['/']=function(a,b) return a/b end,
    ['//']=function(a,b) return math.floor(a/b) end,
    ['%']=function(a,b) return a%b end, ['^']=function(a,b) return a^b end,
    ['..']=function(a,b) return a..b end, ['<']=function(a,b) return a<b end,
    ['<=']=function(a,b) return a<=b end, ['>']=function(a,b) return a>b end,
    ['>=']=function(a,b) return a>=b end, ['==']=function(a,b) return a==b end,
    ['~=']=function(a,b) return a~=b end,
}
-- A number known only to lie between two bounds. The obfuscator hides constants in sums over
-- math.random whose spread is divided away, so such sums still have a single value.
local ranges, bounds = {}, {}
local function range(low, high)
    if low == high then return low end
    if low ~= low or high ~= high or low > high then return unknown end
    local name = 'range:' .. scalar(low) .. ':' .. scalar(high)
    if not ranges[name] then
        ranges[name] = {}
        bounds[ranges[name]], names[ranges[name]] = {low,high}, name
    end
    return ranges[name]
end
local anyNumber = range(-math.huge,math.huge)
-- Some value that is neither nil nor false.
local truthy = {}
names[truthy] = 'truthy'
-- nil or false, not known which.
local falsy = {}
names[falsy] = 'falsy'
local truthTest = {}
env.__truth152 = truthTest
local function numeric(value)
    return type(value) == 'number' or bounds[value] ~= nil
end
local function isTruthy(value)
    return value ~= unknown and value ~= falsy and value ~= nilValue and value ~= false and value ~= nil
end
local function isFalsy(value)
    return value == falsy or value == nilValue or value == false
end
local lostKey
-- What is still certain when two paths bring different values.
local function join(a, b)
    if numeric(a) and numeric(b) then return (a == lostKey or b == lostKey) and lostKey or anyNumber end
    if isTruthy(a) and isTruthy(b) then return truthy end
    if isFalsy(a) and isFalsy(b) then return falsy end
    return unknown
end
-- nil: never seen; false: two different constants. An unknown value adds no information.
local function agree(list, index, value)
    if not value or list[index] == false then return end
    if list[index] ~= nil and list[index] ~= value then value = false end
    list[index] = value
end
local function isKey(value)
    return type(value)=='number' and value%1==0 and (value>=65536 or value<=-65536)
end
-- A child was created with the captures noted since the last instruction. A shared variable can
-- still be assigned after that (the obfuscator plants a decoy first), so its value counts when
-- the variable is closed; a copied one never changes and any value of it is reliable.
local links, written, volatile, relied = {}, {}, {}, {}
local function mark(list, id, index)
    list[id] = list[id] or {}
    if list[id][index] then return false end
    list[id][index] = true
    return true
end
-- Functions that share a variable can assign it, so a call may change a captured register.
env.__wrote152 = function(index) mark(written, active.id, index) end
env.__called152 = function(registers)
    for slot in pairs(active.open) do
        if volatile[active.id] and volatile[active.id][slot] then registers[slot] = unknown
        elseif numeric(registers[slot]) then mark(relied, active.id, slot) end
    end
end
-- Which registers turned out to be assigned by the functions that captured them. True when the
-- walk relied on one of them staying the same and has to be repeated.
local function shareWrites()
    local changed, wrong = true, false
    while changed do
        changed = false
        for _,link in ipairs(links) do
            if link.native or written[link.child] and written[link.child][link.index] then
                if link.mode == 'outer' then
                    if mark(written, link.parent, link.slot) then changed = true end
                elseif mark(volatile, link.parent, link.slot) then
                    if relied[link.parent] and relied[link.parent][link.slot] then wrong = true end
                end
            end
        end
    end
    return wrong
end
local function give(child)
    local count = 0
    for index in pairs(active.captured) do count = math.max(count,index) end
    prototypes[child].captures = math.max(prototypes[child].captures or 0,count)
    local gives = active.gives[child] or {copies={},cells={},first={}}
    active.gives[child] = gives
    for index,captured in pairs(active.captured) do
        local value = captured.value
        local name = child .. ':' .. index
        if not active.linked[name] then
            active.linked[name] = true
            links[#links+1] = {child=child,index=index,parent=active.id,mode=captured.mode,slot=captured.slot}
        end
        if captured.mode == 'value' then
            if gives.copies[index] == nil then gives.copies[index] = value
            elseif gives.copies[index] ~= value then gives.copies[index] = join(gives.copies[index],value) end
        else
            local shared = volatile[active.id] and volatile[active.id][captured.slot] and captured.mode == 'ref'
            if (isKey(value) or prototypeOf[value]) and not shared then
                agree(gives.first,index,value)
                if captured.mode == 'ref' then mark(relied, active.id, captured.slot) end
            end
            if captured.mode == 'ref' then
                local open = active.open[captured.slot] or {}
                active.open[captured.slot] = open
                open[#open+1] = {gives=gives,index=index}
            end
        end
    end
    active.captured = {}
end
local function closing(registers, slot)
    for _,item in ipairs(active.open[slot] or {}) do
        if (isKey(registers[slot]) or prototypeOf[registers[slot]]) and not (volatile[active.id] and volatile[active.id][slot]) then agree(item.gives.cells,item.index,registers[slot]) end
    end
    active.open[slot] = nil
end
-- Functions of the script hand keys to each other, as arguments and as results. A pass collects
-- what every call it can follow agrees on; the next pass uses it (see "learn" below).
local function functionOf(id)
    if not functions[id] then
        local value = {}
        functions[id],prototypeOf[value],names[value] = value,id,'function:' .. id
    end
    return functions[id]
end
local facts = {arguments={},results={},wrong={}}
local modest = {}  -- functions that are read without the keys other functions hand over
-- list[index]: the one constant seen there, or false.
local function note(list, index, value)
    if not isKey(value) or value < 0 or value >= 4294967296 then value = false end
    if list[index] == nil then list[index] = value elseif list[index] ~= value then list[index] = false end
end
local function escape(...)
    for index=1,choose('#',...) do
        local id = prototypeOf[(choose(index,...))]
        if id then active.escaped[id] = true end
    end
end
env.__escape152 = escape
-- A call with these arguments; "open" when more follow that are not known one by one.
local function site(open, fn, ...)
    escape(...)
    local id,count = prototypeOf[fn],choose('#',...)
    if not id then return end
    active.asked[id] = true
    local calls = active.calls[id]
    if not calls then calls = {count=count,values={}} active.calls[id] = calls end
    for index=1,math.max(count,calls.count) do
        local value = false
        if index <= count then value = choose(index,...) end
        if index > calls.count then calls.values[index] = false end
        note(calls.values,index,value)
    end
    calls.count = math.max(count,calls.count)
    if open then calls.open = math.min(calls.open or count,count) end
    if modest[active.id] then return nil end
    return facts.results[id]
end
env.__site152 = function(open, ...) site(open, ...) end
local function results(count, held)
    if count == 0 then return end
    return held and held[1] or unknown, results(count-1, held and {unpackValues(held,2,count)})
end
env.__calls152 = function(count, ...)
    local held = site(false, ...)
    if held then record('RUSED\t' .. active.id .. '\t' .. active.current .. '\tresult') end
    return results(count, held)
end
local function siteRange(registers, base, count, open)
    if type(base) == 'number' and type(count) == 'number' and count >= 0 and count < 256 then
        return site(open, unpackValues(registers,base,base+count))
    end
end
env.__siterange152 = siteRange
local function returned(open, ...)
    escape(...)
    local count = choose('#',...)
    local held = active.returned
    if not held then held = {count=count,values={}} active.returned = held end
    for index=1,math.max(count,held.count) do
        local value = false
        if index <= count then value = choose(index,...) end
        if index > held.count then held.values[index] = false end
        note(held.values,index,value)
    end
    held.count = math.max(count,held.count)
    if open then held.open = math.min(held.open or count,count) end
end
env.__returned152 = returned
-- "return f(...)" hands on whatever f does.
local function passOn(held)
    if held then returned(true, unpackValues(held,1,8)) else returned(true) end
end
env.__tail152 = function(open, ...) passOn(site(open, ...)) end
env.__tailrange152 = function(...) passOn(siteRange(...)) end
env.__escaperange152 = function(registers, base, count)
    if type(base) == 'number' and type(count) == 'number' and count >= 0 and count < 256 then
        escape(unpackValues(registers,base+1,base+count))
    end
end
env.__returnedrange152 = function(registers, base, count)
    if type(base) == 'number' and type(count) == 'number' and count >= 0 and count < 256 then
        returned(false, unpackValues(registers,base,base+count-1))
    else returned(true) end
end
env.__close152 = function(registers, ...)
    for index=1,choose('#',...) do closing(registers,(choose(index,...))) end
end
-- A key whose exact value was given up (see __visit152). What an instruction found out about it
-- with the exact value still holds.
lostKey = {}
bounds[lostKey],names[lostKey] = {-math.huge,math.huge},'lost key'
local function rangeStep(operator, value, constant)
    local low,high = bounds[value][1],bounds[value][2]
    if operator == '+' then return range(low+constant,high+constant) end
    if operator == '-' then return range(low-constant,high-constant) end
    if operator == '//' and constant > 0 then return range(math.floor(low/constant),math.floor(high/constant)) end
    if operator == '*' and constant >= 0 then return range(low*constant,high*constant) end
    if operator == '%' and constant > 0 and math.floor(low/constant) == math.floor(high/constant) then
        return range(low%constant,high%constant)
    end
    if operator == '%' and constant > 0 then return range(0,constant) end
    if (operator == '==' or operator == '~=') and (constant < low or constant > high) then return operator == '~=' end
    if operator == '==' or operator == '~=' or operator == '<' or operator == '>' or operator == '<=' or operator == '>=' then
        return unknown
    end
    if operator ~= '..' then return anyNumber end
    return unknown
end
local arithmetic = {['+']=true,['-']=true,['*']=true,['/']=true,['//']=true,['%']=true,['^']=true}
local libraryValue, randomValue = {}, {}
env.__field152 = function(object, key)
    if object == libraryValue and key == 'random' then return randomValue end
    return unknown
end
local function call(fn, ...)
    local count,low,high = choose('#',...),...
    if fn ~= randomValue or type(low) ~= 'number' then return unknown end
    if count == 1 then low,high = 1,low end
    if count > 2 or type(high) ~= 'number' or low%1 ~= 0 or high%1 ~= 0 then return unknown end
    return range(low,high)
end
env.__one152 = function(fn, ...)
    local held = site(false, fn, ...)
    if held then
        record('RUSED\t' .. active.id .. '\t' .. active.current .. '\tresult')
        return held[1] or unknown
    end
    return call(fn, ...)
end
local bitFunctions = {}
for _,library in ipairs({env.bit or {},env.bit32 or {}}) do
    for name,fn in pairs(library) do
        if type(fn)=='function' then bitFunctions[fn] = true end
    end
end
local bandFunction = (env.bit32 or env.bit or {}).band
local bxor = (env.bit32 or env.bit or {}).bxor
env.__bit152 = function(fn,a,b)
    if (a == lostKey or b == lostKey) and bitFunctions[fn] and numeric(a) and (b == nil or numeric(b)) then return lostKey end
    if fn == bandFunction and b ~= nil then
        if bounds[b] then a,b = b,a end
        -- Masking with 2^n-1 changes nothing below 2^n.
        if bounds[a] and type(b)=='number' and bounds[a][1] >= 0 and bounds[a][2] <= b and
           math.frexp(b+1) == 0.5 then return a end
    end
    if not bitFunctions[fn] or type(a)~='number' or (b~=nil and type(b)~='number') then return unknown end
    local ok,value
    if b==nil then ok,value = pcall(fn,a) else ok,value = pcall(fn,a,b) end
    return ok and value or unknown
end
local function uint32(value)
    if type(value) ~= 'number' then return unknown end
    local reduced = value % 4294967296
    return reduced == reduced and reduced-reduced%1 or 0
end
env.__uint32152 = function(value) if value == lostKey then return value end return uint32(value) end
-- The low 32 bits of a product. a*b alone loses them above 2^53.
env.__multiply152 = function(a,b)
    if (a == lostKey or b == lostKey) and numeric(a) and numeric(b) then return lostKey end
    if type(a)~='number' or type(b)~='number' then return unknown end
    a,b = uint32(a),uint32(b)
    local low = b%65536
    return (a*low + (a*((b-low)/65536))%65536*65536)%4294967296
end
env.__abstract152 = function(operator, a, b)
    if operator == '#' then return type(a)=='string' and #a or anyNumber end
    if a == unknown or b == unknown then return unknown end
    if operator == '' then return a end
    if operator == 'not' then return isFalsy(a) end
    if a == lostKey or b == lostKey then
        if (operator == '==' or operator == '~=') and numeric(a) and numeric(b) then
            local known = active.model.shared[active.point]
            if known == nil then active.model.lost[active.point] = true return unknown end
            if known == 'both' then return unknown end
            record('RUSED\t' .. active.id .. '\t' .. active.current .. '\tshared')
            return known == 'yes'
        end
        if arithmetic[operator] and numeric(a) and (b == nil or numeric(b)) then return lostKey end
    elseif (operator == '==' or operator == '~=') and type(a) == 'number' and type(b) == 'number' then
        local result = ((a == b) == (operator == '==')) and 'yes' or 'no'
        local solved = active.model.solved
        if solved[active.point] and solved[active.point] ~= result then result = 'both' end
        solved[active.point] = result
    end
    if bounds[a] and type(b) == 'number' then return rangeStep(operator,a,b) end
    if bounds[b] and type(a) == 'number' and (operator == '+' or operator == '*' or operator == '==' or operator == '~=') then
        return rangeStep(operator,b,a)
    end
    if arithmetic[operator] and numeric(a) and (numeric(b) or b == nil) and (bounds[a] or bounds[b]) then return anyNumber end
    if operator == '==' or operator == '~=' then
        if (b == nilValue or b == false) and isTruthy(a) or (a == nilValue or a == false) and isTruthy(b) then
            return operator == '~='
        end
    end
    if a == falsy or b == falsy then
        local other = a == falsy and b or a
        if (operator == '==' or operator == '~=') and isTruthy(other) then return operator == '~=' end
        return unknown
    end
    if a == nilValue then a = nil end
    if b == nilValue then b = nil end
    if operator == '-' and b == nil then return type(a)=='number' and -a or unknown end
    if (type(a)=='table' or type(a)=='function' or type(a)=='userdata') or
       (type(b)=='table' or type(b)=='function' or type(b)=='userdata') then return unknown end
    local fn = operators[operator]
    if not fn then return unknown end
    local ok, value = pcall(fn,a,b)
    if ok then return value == nil and nilValue or value end
    return unknown
end
local closures, generation, latest = {}, 1, nil
local starts, startAt = 0, __START_AT__
env.__prototype152 = function(identity, runner, arguments, upvalues, object, name)
    -- Made by a closure instruction of a guest function, or by Luraph's loader.
    -- A function's code may be unpacked by one of the loader's functions when it is first needed.
    local by = currentFrame
    if maker and not maker.made and not (by and closures[by.point]) then by = maker end
    local made = by and closures[by.point] and not by.made and by.proto
    if made then by.made = true end
    if (depth > 100 or starts ~= startAt) and not active and prototypeIds[identity] then
        local handle = {id=prototypeIds[identity],generation=generation,identity=identity}
        if not made and depth <= 100 then latest = handle end
        return handle
    end
    local site
    if active then
        site = active.id .. '/' .. active.current:match('^([^:]+:[^:]+:[^:]+)')
    elseif made then
        site = by.proto .. '/' .. by.location
    else
        site = 'root ' .. #prototypes
    end
    local id = prototypeSites[site] or prototypeIds[identity]
    if not id then
        id = #prototypes + 1
        if id > 2048 then stop('prototype limit: 2048') end
        prototypeIds[identity] = id
        prototypes[id] = {run=runner, arguments=arguments, saved=active and snapshot(arguments), observed={}, passed={}, given={}, copies={}, seen={},
                          upvalues=not active and upvalues or nil, traced=not active, object=object, name=name}
    end
    prototypeSites[site], prototypeIds[identity] = id,id
    if active then active.made = id give(id) record('RCHILD\t' .. active.id .. '\t' .. active.current .. '\t' .. id) end
    local handle = {id=id,generation=generation,identity=identity}
    if not active and not made then latest = handle end
    return handle
end
env.__making152 = function(registers)
    maker = skipped[registers] or frames[registers]
    currentFrame = maker
end
-- One of the obfuscator's functions outside the VM was created instead of a guest function.
local nativeOf = setmetatable({}, {__mode='k'})
env.__native152 = function(ordinal, fn)
    nativeOf[fn] = ordinal
    return fn
end
-- What a closure instruction really made. The VM keeps one copy of a function without captures.
env.__made152 = function(value)
    local ordinal = nativeOf[value]
    if not ordinal then return active.made and functionOf(active.made) or functionValue end
    for index,captured in pairs(active.captured) do
        local name = 'native' .. ordinal .. ':' .. index
        if captured.mode ~= 'value' and not active.linked[name] then
            active.linked[name] = true
            links[#links+1] = {native=true,parent=active.id,mode=captured.mode,slot=captured.slot}
        end
        if captured.mode == 'ref' then active.open[captured.slot] = active.open[captured.slot] or {} end
    end
    active.captured = {}
    record('RNATIVE\t' .. active.id .. '\t' .. active.current .. '\t' .. ordinal)
    return functionValue
end
-- What the running program had in the register of a key or jump instruction.
local watchedPoints = {}
env.__watched152 = function(points, makers)
    if depth > 100 then return end
    for _,point in ipairs(makers) do closures[point] = true end
    for point,name in pairs(points) do watchedPoints[point] = name end
end
env.__read152 = function(registers, name, value)
    if skipped[registers] then return value end
    local frame = frames[registers]
    local loop,pc,opcode = frame.location:match('^(%d+):(%-?%d+):(%d+)$')
    if watchedPoints[loop .. ':' .. opcode] == name then
        local proto,held = prototypes[frame.proto],registers[value]
        if proto and type(held)=='number' then
            local point = loop .. ':' .. pc .. ':' .. opcode
            local seen = proto.observed[point]
            if seen == nil then proto.observed[point] = held
            elseif seen ~= held then proto.observed[point] = false end
        end
    end
    return readOperand(registers, name, value)
end
env.__arguments152 = function(registers, base, count)
    invalidate(registers,base,count)
    local used
    local passed = prototypes[active.id].passed
    for index=1,count do
        local value = passed[index]
        if value then registers[base+index-1],used = value,true end
    end
    if used then record('RUSED\t' .. active.id .. '\t' .. active.current .. '\targument') end
end
env.__callrange152 = function(registers, base, count, results)
    local value,sources = unknown,{base}
    local held = siteRange(registers,base,count)
    if held then
        record('RUSED\t' .. active.id .. '\t' .. active.current .. '\tresult')
        invalidate(registers,base,results,sources)
        for index=1,results do registers[base+index-1] = held[index] or unknown end
        return
    end
    if count >= 0 and count <= 2 and results >= 1 then
        for slot=base+1,base+count do sources[#sources+1] = slot end
        value = call(registers[base],unpackValues(registers,base+1,base+count))
    end
    invalidate(registers,base,results,sources)
    if results >= 1 then registers[base] = value end
end
local function known(registers, slot, reason)
    local seeds = active.model.seeds[active.point]
    if not seeds then seeds = {} active.model.seeds[active.point] = seeds end
    seeds[slot] = true
    local value = registers[slot]
    if type(value) == 'number' then return value end
    value = prototypes[active.id].observed[active.point]
    if value then
        record('RUSED\t' .. active.id .. '\t' .. active.current .. '\tobserved')
        return value
    end
    active.wanted = slot
    error(reason, 0)
end
-- Captured key constants. Ordinary captured variables stay unknown: the program may change them.
env.__captured152 = function(index)
    if index == 'math' then return libraryValue end
    local count = prototypes[active.id].captures
    if type(index) == 'number' and count and (index < 1 or index > count) then error('no instruction decoded here', 0) end
    local copy = prototypes[active.id].copies[index]
    if copy ~= nil and copy ~= unknown then return copy end
    return prototypes[active.id].given[index] or unknown
end
-- What a captured variable holds: the value itself, or a slot of some table.
local function cellValue(proto, cell)
    if type(cell) ~= 'table' or not proto.object then return cell end
    local object = rawget(cell,proto.object)
    if type(object) ~= 'table' or rawget(cell,proto.name) == nil then return nil end
    return rawget(object,rawget(cell,proto.name))
end
env.__link152 = function(registers, handle)
    local proto = handle.id
    if skipped[registers] then skipped[registers].proto = proto return end
    if handle == latest then
        -- The function that the loader makes last is the script itself. Which one that is only
        -- shows afterwards, so a first run counts them (0) and a second one starts there.
        starts = starts + 1
        if starts ~= startAt then
            out('START\t' .. entries)
            latest = nil
            skipped[registers], frames[registers] = {args={},proto=proto}, nil
            return
        end
        latest, generation = nil, generation + 1
        prototypes, prototypeSites = {prototypes[proto]}, {['root 0']=1}
        prototypeIds = {[handle.identity]=1}
        handle.id, handle.generation, proto = 1, generation, 1
        forget(registers)
        guestStart()
    elseif handle.generation ~= generation or starts ~= startAt then
        skipped[registers], frames[registers] = {args={},proto=proto}, nil
        return
    end
    -- Taken before the first run. A function that never runs is still as it was made.
    if not prototypes[proto].saved then prototypes[proto].saved = snapshot(prototypes[proto].arguments) end
    entered(frames[registers])
    flushStep()
    if serial == 1 then
        -- Luraph's loader hands the script a few plain values of its own.
        for index,cell in next,prototypes[1].upvalues or {} do
            local value = cellValue(prototypes[1],cell)
            local t = kind(value)
            if t == 'number' or t == 'boolean' or t == 'string' and #value < 4096 then
                emit('RCELL\t' .. index .. '\t' .. scalar(value))
            end
        end
    end
    frames[registers].proto = proto
    -- Key constants are also passed as arguments: note those every call so far agreed on.
    local held,passed = prototypes[proto].passed,frames[registers].args
    frames[registers].args = nil
    for index=1,math.max(#held,#passed) do
        local value = passed[index]
        if type(value)~='number' or value%1~=0 or value<65536 or value>=4294967296 then value = false end
        if held[index]==nil and not prototypes[proto].called then held[index] = value
        elseif held[index]~=value then held[index] = false end
    end
    prototypes[proto].called = true
    emit('RFRAME\t' .. frames[registers].id .. '\t' .. proto)
end
env.__capture152 = function(index, mode, slot)
    if active then
        record('RCAPTURE\t' .. active.id .. '\t' .. active.current .. '\t' .. index .. '\t' .. mode .. '\t' .. slot)
        local value
        if mode == 'outer' then
            value = prototypes[active.id].copies[slot]
            if value ~= nil then mode = 'value' else value = prototypes[active.id].given[slot] end
        else value = active.registers[slot] end
        active.captured[index] = {value=value,mode=mode,slot=slot}
    else
        capture(index, mode, slot)
    end
end
local function edge(target)
    if active.current then
        local known = active.edges[active.current]
        if not known then known = {} active.edges[active.current] = known end
        local outcome = active.outcome or '-'
        if known[outcome] ~= target then
            local quiet = active.quiet
            known[outcome],active.quiet = target,false
            record('REDGE\t' .. active.id .. '\t' .. active.current .. '\t' .. outcome .. '\t' .. target)
            active.quiet = quiet
        end
    end
end
-- Repeats one visit of an earlier path. Everything a path does follows from its decisions and
-- from what is known at the places it passes, so the noted effects hold while the latter stands.
local function repeated(loop, pc, opcode, registers)
    local position = #active.history + 1
    local link = active.repeating and position <= #active.forced and active.links[position]
    local index = active.passed + 1
    local visit = link and link.visits[index]
    if visit and visit.pc == pc and visit.loop == loop and visit.opcode == opcode
       and active.versions[visit.key] == visit.version then
        active.passed = index
        active.registers, active.point, active.definitionIndex = registers,visit.point,0
        for _,note in ipairs(visit.trail or {}) do
            local trail = active.trail[note.place]
            if not trail then trail = {count=0} active.trail[note.place] = trail end
            if not trail[note.value] then trail[note.value],trail.count = true,trail.count+1 end
        end
        for slot,value in pairs(visit.replaced or {}) do registers[slot] = value end
        active.current, active.outcome, active.quiet = visit.key,nil,true
        return true
    end
    if active.repeating then
        -- Something is known less well by now: from here on this path is a new one.
        active.repeating = false
        if link then
            for later=position,#active.forced do active.links[later] = nil end
            active.visits[position] = {}
            for earlier=1,active.passed do active.visits[position][earlier] = link.visits[earlier] end
        end
    end
end
env.__visit152 = function(loop, pc, opcode, registers)
    if type(pc) ~= 'number' or type(opcode) ~= 'number' then error('no instruction decoded here', 0) end
    active.steps = active.steps + 1
    if active.steps > walkLimit then error('decode step limit', 0) end
    if repeated(loop,pc,opcode,registers) then return true end
    local point = loop .. ':' .. pc .. ':' .. opcode
    local visit = {loop=loop,pc=pc,opcode=opcode,point=point}
    active.registers = registers
    if active.point then active.model.edges[active.point][point] = true end
    active.point, active.definitionIndex = point,0
    if not active.model.edges[point] then
        active.model.edges[point] = {}
        active.model.points = (active.model.points or 0) + 1
    end
    local values = {}
    for _,iteration in ipairs(active.iterations) do
        if iteration.known then
            values[#values+1] = iteration.site .. '=' .. scalar(iteration.cursor)
        end
    end
    -- A key that changes on every pass round a loop: the code was decrypted on the first pass, so
    -- later values only matter if something still asks for one. The same place with everything
    -- else unchanged is another pass; a shared jump used from elsewhere is not.
    local order,rest = active.model.order[point] or {},{point}
    for _,slot in ipairs(order) do
        if not isKey(registers[slot]) then rest[#rest+1] = slot .. '=' .. scalar(registers[slot]) end
    end
    rest = concat(rest,'|')
    for _,slot in ipairs(order) do
        local value = registers[slot]
        if isKey(value) then
            local place = rest .. '=' .. slot
            local trail = active.trail[place]
            if not trail then trail = {count=0} active.trail[place] = trail end
            if not trail[value] then trail[value],trail.count = true,trail.count+1 end
            visit.trail = visit.trail or {}
            visit.trail[#visit.trail+1] = {place=place,value=value}
            if trail.count > 2 then
                registers[slot] = lostKey
                visit.replaced = visit.replaced or {}
                visit.replaced[slot] = lostKey
            end
        end
        -- Any other value a loop keeps changing, such as a counter the program itself uses.
        -- Values this very instruction needs, like the target at a shared jump, are kept.
        local other = type(value) == 'number' and not isKey(value) and anyNumber or type(value) == 'string' and truthy
        if other and not (active.model.seeds[point] and active.model.seeds[point][slot]) then
            local place = point .. '#' .. slot
            local trail = active.trail[place]
            if not trail then trail = {count=0} active.trail[place] = trail end
            if not trail[value] then trail[value],trail.count = true,trail.count+1 end
            visit.trail = visit.trail or {}
            visit.trail[#visit.trail+1] = {place=place,value=value}
            if trail.count > (active.model.tight and 4 or 24) then
                registers[slot] = other
                visit.replaced = visit.replaced or {}
                visit.replaced[slot] = other
            end
        end
        values[#values+1] = slot .. '=' .. scalar(registers[slot])
    end
    for _,region in ipairs(active.model.variants[point] or {}) do
        values[#values+1] = region .. '=' .. (active.patches[region] or 0)
    end
    local signature = concat(values, '|')
    local context = active.contexts[signature]
    if not context then
        context = active.nextContext
        active.nextContext,active.contexts[signature] = context + 1,context
        -- Far more variants than code: the counters of the program's own loops are being followed.
        if not active.model.tight and context > 2000 and context > 20 * active.model.points then
            active.model.tight = true
            error('loop counters', 0)
        end
    end
    local key = loop .. ':' .. pc .. ':' .. opcode .. ':' .. context
    edge(key)
    if not active.current then record('RENTRY\t' .. active.id .. '\t' .. key) end
    active.current, active.outcome = key, nil
    local prior, changed = active.states[key], false
    if not prior then
        prior = {}
        -- A register that is not listed holds an unknown value.
        for slot,value in pairs(registers) do
            if value ~= unknown then prior[slot] = value end
        end
        active.states[key], changed = prior, true
        active.patched[key], active.shared = active.patches, true
    else
        local before = active.patched[key]
        if before ~= active.patches then
            -- The same place reached with differently decrypted code ahead of it.
            for region,seed in pairs(active.patches) do
                if before[region] ~= seed then active.model.conflicts[region] = true end
            end
            for region,seed in pairs(before) do
                if active.patches[region] ~= seed then active.model.conflicts[region] = true end
            end
        end
        for slot,value in pairs(prior) do
            if registers[slot] ~= value then
                local joined = join(value,registers[slot])
                if joined ~= value then
                    prior[slot], changed = joined ~= unknown and joined or nil, true
                end
            end
        end
        for slot,held in pairs(registers) do
            local value = prior[slot]
            if value == nil then value = unknown end
            if held ~= value then
                registers[slot] = value
                visit.replaced = visit.replaced or {}
                visit.replaced[slot] = value
            end
        end
        -- Less is known here than before, so both sides of a branch have to be walked again.
        if changed then active.branches[key] = nil end
    end
    if changed then active.versions[key] = (active.versions[key] or 0) + 1 end
    visit.key,visit.version = key,active.versions[key]
    local position = #active.history + 1
    local visits = active.visits[position]
    if not visits then visits = {} active.visits[position] = visits end
    if not visit.replaced then
        -- Thousands of waiting paths pass here with the same outcome: keep one note for all.
        local same = active.plain[key]
        if same and same.version == visit.version then visit = same else active.plain[key] = visit end
    end
    visits[#visits+1] = visit
    if not changed and #active.history >= #active.forced then return false end
    active.quiet = not changed
    record('RSTEP\t' .. active.id .. '\t' .. key)
    return true
end
env.__instruction152 = function(fields, helpers, ...)
    if active.quiet then return end
    for index, name in ipairs(fields) do
        local value = choose(index,...)
        if type(value)=='string' and #value>4096 and #value<=8388608 then
            local hex = {}
            for pos=1,#value do hex[pos] = string.format('%02x',string.byte(value,pos)) end
            hex = table.concat(hex)
            local width, count = 32768, math.ceil(#hex/32768)
            for part=1,count do
                record('RREADPART\t' .. active.id .. '\t' .. active.current .. '\t' .. name .. '\t' ..
                       part .. '\t' .. count .. '\t' .. hex:sub((part-1)*width+1,part*width))
            end
        else
            record('RREAD\t' .. active.id .. '\t' .. active.current .. '\t' .. name .. '\t' .. scalar(value))
        end
    end
    if helpers then
        for name, fn in pairs(helpers) do
            record('RBIT\t' .. name .. '\t' .. scalar(fn))
        end
    end
end
local function depends(destination, ...)
    -- A Lua function has at most 255 registers: anything else was decrypted with a wrong key.
    for index=0,choose('#',...) do
        local slot = index == 0 and destination or choose(index,...)
        if type(slot) ~= 'number' or slot < 0 or slot > 255 and (slot < 3000 or slot > 3063) then error('no instruction decoded here', 0) end
    end
    if active.quiet then active.definitionIndex = active.definitionIndex + 1 return end
    local definitions = active.model.definitions[active.point]
    if not definitions then definitions = {} active.model.definitions[active.point] = definitions end
    active.definitionIndex = active.definitionIndex + 1
    local deps = {...}
    local prior = definitions[active.definitionIndex]
    if prior then
        if prior.slot ~= destination or #prior.deps ~= #deps then error('inconsistent decode dependencies',0) end
        for index,slot in ipairs(deps) do
            if prior.deps[index] ~= slot then error('inconsistent decode dependencies',0) end
        end
    else
        definitions[active.definitionIndex] = {slot=destination,deps=deps}
    end
end
-- Every decision of a path is kept, also those that were certain at the time: what is known at a
-- place shrinks as more paths reach it, and a replay has to take the same turns regardless.
-- Waiting paths share their common beginning: a long function has thousands of them.
local function pathTo(length)
    local links = active.links
    local first = length
    while first > 0 and not links[first] do first = first - 1 end
    for pos=first+1,length do
        links[pos] = {before=links[pos-1],value=active.history[pos],length=pos,visits=active.visits[pos] or {}}
    end
    return links[length]
end
local function decisions(link)
    local list,links = {},{}
    while link do
        list[link.length],links[link.length] = link.value,link
        link = link.before
    end
    return list,links
end
local function branch(value)
    local pos = #active.history + 1
    if pos >= #active.forced then active.quiet = false end
    local selected = active.forced[pos]
    if value ~= unknown then
        if selected == nil then selected = isTruthy(value) end
        active.history[pos],active.passed = selected,0
        active.outcome = selected and 'true' or 'false'
        record('RCONST\t' .. active.id .. '\t' .. active.current .. '\t' .. active.outcome)
        return selected
    end
    selected = selected == true
    local choices = active.branches[active.current]
    if not choices then choices = {} active.branches[active.current] = choices end
    local opposite = not selected
    if not choices[opposite] then
        active.queue[#active.queue+1] = {before=pathTo(pos-1),value=opposite,length=pos,
                                               visits=active.links[pos] and active.links[pos].visits or active.visits[pos] or {}}
        choices[opposite] = true
    end
    choices[selected] = true
    active.history[pos],active.passed = selected,0
    active.outcome = selected and 'true' or 'false'
    return selected
end
env.__branch152 = function(value, registers, slot, literal, equal)
    local selected = branch(value)
    if registers then
        depends(slot, slot)
        if literal == truthTest then
            if registers[slot] == unknown then registers[slot] = selected == equal and truthy or falsy end
            return selected
        end
        if selected == equal and (registers[slot] == unknown or bounds[registers[slot]]) and type(literal) == 'number' then
            registers[slot] = literal
        end
    end
    return selected
end
env.__for152 = function(registers, base, numeric)
    local iteration = {site=active.point,base=base,numeric=numeric}
    if numeric and active.model.unrolled[active.point] then
        local first,limit,step = registers[base],registers[base+1],registers[base+2]
        if type(first)=='number' and type(limit)=='number' and type(step)=='number' and
           step~=0 and first==first and limit==limit and step==step and
           math.abs((limit-first)/step)<=4096 then
            iteration.known,iteration.cursor,iteration.limit,iteration.step = true,first-step,limit,step
        end
    end
    active.iterations[#active.iterations+1] = iteration
end
env.__next152 = function(registers, base, count, forNumber)
    local iteration = active.iterations[#active.iterations]
    if not iteration or iteration.numeric~=forNumber then error('inconsistent decode iteration',0) end
    active.model.loops[active.point] = iteration.site
    local value,selected = unknown
    if iteration.known then
        value = iteration.cursor+iteration.step
        selected = iteration.step>0 and value<=iteration.limit or iteration.step<0 and value>=iteration.limit
        iteration.cursor = value
        local pos = #active.history + 1
        if pos >= #active.forced then active.quiet = false end
        if active.forced[pos] ~= nil then selected = active.forced[pos] end
        active.history[pos],active.passed = selected,0
    else
        selected = branch(unknown)
    end
    if iteration.known then
        active.outcome = selected and 'true' or 'false'
    end
    if selected then
        for slot=base,base+count-1 do
            active.define(slot)
            registers[slot] = count == 1 and forNumber and (iteration.known and value or anyNumber) or unknown
        end
    end
    return selected
end
-- The VM keeps the iteration state of enclosing loops on a stack. It is popped by its own
-- instruction, on a normal exit and on break alike.
env.__leave152 = function()
    active.iterations[#active.iterations] = nil
end
-- An instruction that could not be lifted: nothing is known about the registers after it.
env.__lost152 = function(registers, handler, moves)
    for slot in pairs(registers) do registers[slot] = unknown end
    if moves then error('unlifted instruction changes control flow: '..handler, 0) end
end
env.__end152 = function(registers)
    for slot in pairs(registers and active.open or {}) do closing(registers,slot) end
    edge('end')
    active.current = nil
end
env.__depends152 = depends
env.__jump152 = function(registers, slot)
    return known(registers, slot, 'unresolved indirect VM jump')
end
-- The VM's private variables have register numbers of their own (see key_registers).
local keyNames = {}
env.__keyname152 = function(number)
    if not keyNames[number] then
        keyNames[number] = {}
        names[keyNames[number]] = 'key:' .. number
    end
    return keyNames[number]
end
-- An instruction is encrypted once, so only one key can be right for the code that decrypts it.
-- A path that lost track of the key can take the one other paths used here.
env.__private152 = function(registers, number, value)
    registers[number] = value
    if not active.private[number] then
        active.private[number] = true
        record('RKEY\t' .. active.id .. '\t' .. number .. '\t' .. scalar(value))
    end
end
env.__uses152 = function(registers, number)
    local solved = active.model.solved
    local place = active.point .. '=' .. number
    local value = registers[number]
    if type(value) == 'number' then
        if solved[place] == nil then solved[place] = value
        elseif solved[place] ~= value then solved[place] = false end
        return known(registers, number, 'unresolved VM decryption key')
    end
    if active.model.shared[place] then
        registers[number] = active.model.shared[place]
        record('RUSED\t' .. active.id .. '\t' .. active.current .. '\tshared')
        return known(registers, number, 'unresolved VM decryption key')
    end
    if active.model.shared[place] == nil then active.model.lost[place] = true end
    return known(registers, number, 'unresolved VM decryption key')
end
env.__key152 = function(registers, slot, number)
    local value = registers[slot]
    depends(number, slot)
    if type(value) ~= 'number' then
        local seen = prototypes[active.id].observed[active.point]
        if seen then
            record('RUSED\t' .. active.id .. '\t' .. active.current .. '\tobserved')
            value = seen
        end
    end
    registers[number] = value
    return value
end
env.__unsupported152 = function(reason) error(reason, 0) end
-- The usual block decryption XORs the code with a stream that is linear in its key (xorshift), so
-- the code only depends on the XOR of all keys applied to it: order is irrelevant and applying a
-- key twice undoes it. Any other form is told apart by the order of its keys.
env.__patch152 = function(base, count, seed, linear)
    if type(base)~='number' or type(count)~='number' or type(seed)~='number' then return end
    if active.shared then
        local copy = {}
        for region,value in pairs(active.patches) do copy[region] = value end
        active.patches, active.shared = copy, false
    end
    local region = base .. ':' .. count
    local value = active.patches[region] or 0
    if linear then value = bxor(value, seed) else value = (value * 31 + seed) % 4503599627370496 end
    active.patches[region] = value ~= 0 and value or nil
end
-- What a place has to keep apart follows from what the paths behind it need. That is worked out
-- between the visited contexts, not between instructions: a shared jump leads to many places, but
-- each of its contexts to one, so the needs of all targets do not spread over the whole function.
local function sources()
    local parents,points = {},{}
    for key in pairs(active.states) do points[key] = key:match('^[^:]+:[^:]+:[^:]+') end
    for key,outcomes in pairs(active.edges) do
        for _,target in pairs(outcomes) do
            local list = parents[target]
            if not list then list = {} parents[target] = list end
            list[#list+1] = key
        end
    end
    return parents,points
end
-- Places that can reach a block with several decryptions must keep those apart.
local function separate(model, parents, points)
    local changed = false
    for region in pairs(model.conflicts) do
        local base,count = region:match('^(%-?%d+):(%d+)$')
        base,count = tonumber(base),tonumber(count)
        local queue,seen = {},{}
        for key in pairs(points) do
            local pc = tonumber(key:match('^%d+:(%d+):'))
            if base and pc > base and pc <= base+count then queue[#queue+1],seen[key] = key,true end
        end
        local cursor = 1
        while cursor <= #queue do
            local key = queue[cursor]
            cursor = cursor+1
            local point = points[key]
            if point then
                local list = model.variants[point]
                if not list then list = {} model.variants[point] = list end
                if not list[region] then list[region],list[#list+1],changed = true,region,true end
            end
            for _,parent in ipairs(parents[key] or {}) do
                if not seen[parent] then queue[#queue+1],seen[parent] = parent,true end
            end
        end
    end
    return changed
end
local function partition(model, parents, points)
    local moves = {}
    for point,definitions in pairs(model.definitions) do
        local final = {}
        for index=#definitions,1,-1 do
            local definition = definitions[index]
            -- "final" maps a register after the instruction to the registers it came from.
            for slot,origin in pairs(final) do
                if origin[definition.slot] then
                    origin[definition.slot] = nil
                    for _,dep in ipairs(definition.deps) do origin[dep] = true end
                end
            end
            if not final[definition.slot] then
                local origin = {}
                for _,dep in ipairs(definition.deps) do origin[dep] = true end
                final[definition.slot] = origin
            end
        end
        moves[point] = final
    end
    local need,queue = {},{}
    local function add(key, slot)
        local list = need[key]
        if not list then list = {} need[key] = list end
        if not list[slot] then list[slot] = true queue[#queue+1] = key queue[#queue+1] = slot end
    end
    for key,point in pairs(points) do
        for slot in pairs(model.seeds[point] or {}) do add(key,slot) end
    end
    local cursor = 1
    while cursor <= #queue do
        local key,slot = queue[cursor],queue[cursor+1]
        queue[cursor],queue[cursor+1] = false,false
        cursor = cursor+2
        for _,parent in ipairs(parents[key] or {}) do
            local origin = moves[points[parent]] and moves[points[parent]][slot]
            if origin then
                for source in pairs(origin) do add(parent,source) end
            else add(parent,slot) end
        end
    end
    local changed,found = false,{}
    for key,slots in pairs(need) do
        local point = points[key]
        if point then
            local list = found[point]
            if not list then list = {} found[point] = list end
            for slot in pairs(slots) do list[slot] = true end
        end
    end
    for point,slots in pairs(found) do
        local order = model.order[point] or {}
        local grown
        for _,slot in ipairs(order) do slots[slot] = nil end
        for slot in pairs(slots) do
            if not grown then grown = {unpackValues(order,1,#order)} end
            grown[#grown+1] = slot
        end
        if grown then
            table.sort(grown)
            model.order[point],changed = grown,true
        end
    end
    return changed
end
-- The decryptions in force on this path, for blocks other paths decrypt with another key.
local function keyed(model)
    local found = {}
    for region in pairs(model.separated) do
        found[#found+1] = region .. '=' .. (active.patches[region] or 0)
    end
    table.sort(found)
    return concat(found,',')
end
-- Where a register that had to be known comes from: the instructions that set it on some path.
-- The second result says that a loop counter is among them, so that loop has to be unrolled.
local function origins(model, point, slot)
    local parents = {}
    for source,edges in pairs(model.edges) do
        for target in pairs(edges) do
            parents[target] = parents[target] or {}
            parents[target][#parents[target]+1] = source
        end
    end
    local queue,seen,found,unroll = {{point,slot}},{},{},false
    local cursor = 1
    while cursor <= #queue and cursor < 20000 do
        local item = queue[cursor]
        cursor = cursor+1
        for _,source in ipairs(parents[item[1]] or {}) do
            local hit
            local definitions = model.definitions[source] or {}
            for index=#definitions,1,-1 do
                if definitions[index].slot == item[2] then hit = definitions[index] break end
            end
            local next = hit and hit.deps or {item[2]}
            local site = model.loops[source]
            if hit and site and not model.unrolled[site] then model.unrolled[site],unroll = true,true end
            if hit and #hit.deps == 0 then found[source .. '=' .. item[2]] = true end
            for _,dependency in ipairs(next) do
                local key = source .. '=' .. dependency
                if not seen[key] then seen[key],queue[#queue+1] = true,{source,dependency} end
            end
        end
    end
    local list = {}
    for name in pairs(found) do list[#list+1] = name end
    table.sort(list)
    return concat(list,',',1,math.min(#list,24)),unroll
end
-- What one pass found out about calls and results.
local found
local function settle(id)
    found.results[id] = active.returned or {count=0,values={}}
    for child in pairs(active.escaped) do found.escaped[child] = true end
    for child,calls in pairs(active.calls) do
        local all = found.calls[child]
        if not all then
            -- A copy: a walk that is used again keeps its own.
            all = {count=calls.count,open=calls.open,values={unpackValues(calls.values,1,calls.count)}}
            found.calls[child] = all
        else
            for index=1,math.max(all.count,calls.count) do
                local value = index <= calls.count and calls.values[index]
                if index > all.count then all.values[index] = false end
                note(all.values,index,value)
            end
            all.count = math.max(all.count,calls.count)
            if calls.open then all.open = math.min(all.open or calls.open,calls.open) end
        end
    end
end
-- Take over what the pass agreed on. True when another pass is needed: something it used no longer
-- holds (that is given up for good), or a key was missing and there is more to go on now.
local function learn(start)
    local fresh, broken = false, false
    local function merge(kind, id, values, count)
        local used = facts[kind][id] or {}
        local kept
        for index=1,255 do
            local name = kind .. ':' .. id .. ':' .. index
            local value = index <= count and values[index] or nil
            if used[index] and used[index] ~= value then facts.wrong[name],broken = true,true end
            if value and not facts.wrong[name] then
                if not used[index] then fresh = true end
                kept = kept or {}
                kept[index] = value
            end
        end
        facts[kind][id] = kept
    end
    for id in ipairs(prototypes) do
        local calls = found.calls[id]
        local values,count = {},0
        if calls and not found.escaped[id] then
            values,count = calls.values,math.min(calls.count,calls.open or 255)
        end
        merge('arguments',id,values,count)
        local back = found.results[id]
        if back then merge('results',id,back.values,math.min(back.count,back.open or 255)) end
    end
    return broken or fresh and found.stuck
end
local originalFinish = finishTrace
finishTrace = function()
    if startAt == 0 then drain() out('DEEP\t' .. deepest) return end
    local failure = originalFinish()
    if failure then return failure end
    for _,proto in ipairs(prototypes) do
        if not proto.saved then proto.saved = snapshot(proto.arguments) end
        -- Key constants in the variables that a function of the finished run really captured.
        if proto.traced and proto.object then proto.captures = proto.upvalues and #proto.upvalues or 0 end
        for index,cell in next,proto.upvalues or {} do
            local value = cellValue(proto,cell)
            if type(value)=='number' and value%1==0 and value>=65536 then
                proto.given[index],proto.seen[index] = value,true
            end
        end
    end
    local start = {}
    local function duplicate(list)
        local copy = {}
        for key,value in pairs(list) do copy[key] = value end
        return copy
    end
    for id,proto in ipairs(prototypes) do
        start[id] = {given=duplicate(proto.given),copies=duplicate(proto.copies),seen=duplicate(proto.seen),passed=duplicate(proto.passed)}
    end
    local emitNow, finished = emit
    -- A walk only depends on these. Where they did not change, the last one still holds.
    local walks, models = {}, {}
    local function inputs(id, asked)
        local known,count = {},0
        local function add(name, list)
            for index,value in pairs(list or {}) do
                if value and value ~= unknown then known[name .. index],count = value,count+1 end
            end
        end
        local proto = prototypes[id]
        add('passed ',proto.passed) add('given ',proto.given) add('copies ',proto.copies)
        for other in pairs(asked) do add('result ' .. other .. ' ',facts.results[other]) end
        local strict = {}
        for slot in pairs(volatile[id] or {}) do strict[#strict+1] = slot end
        table.sort(strict)
        return {known=known,count=count,strict=concat(strict,' ') .. '/' .. tostring(proto.captures)}
    end
    local function holds(walk, id)
        local now = inputs(id,walk.active.asked)
        if now.strict ~= walk.inputs.strict then return false end
        for name,value in pairs(walk.inputs.known) do
            if now.known[name] ~= value then return false end
        end
        return now.count == walk.inputs.count
    end
    -- What is known since only adds to what that walk assumed: it is still right, if less complete.
    local function compatible(walk, id)
        local now = inputs(id,walk.active.asked)
        if now.strict ~= walk.inputs.strict then return false end
        for name,value in pairs(walk.inputs.known) do
            if now.known[name] ~= value then return false end
        end
        return true
    end
    local function finish(id)
        settle(id)
        if active.stuck then found.stuck = true end
        for child,gives in pairs(active.gives) do
            local target = prototypes[child]
            for index,value in pairs(gives.copies) do
                local before = target.copies[index]
                if before ~= nil and before ~= value then value = join(before,value) end
                target.copies[index] = value
            end
            for index,first in pairs(gives.first) do
                -- What the running program held outranks what other paths suggest.
                local value = gives.cells[index]
                if value == nil then value = first end
                if not target.seen[index] then agree(target.given,index,value) end
            end
            for index,value in pairs(gives.cells) do
                if gives.first[index]==nil and not target.seen[index] then agree(target.given,index,value) end
            end
        end
    end
    for pass=1,12 do
    finished = {}
    found = {calls={},results={},escaped={},stuck=false}
    emit = function(line) finished[#finished+1] = line end
    for id,proto in ipairs(prototypes) do
        for _,name in ipairs({'given','copies','seen','passed'}) do
            proto[name] = start[id] and duplicate(start[id][name]) or {}
        end
        -- Calls that ran outrank calls that were only read.
        for index,value in pairs(not modest[id] and facts.arguments[id] or {}) do
            if proto.passed[index] == nil then proto.passed[index] = value end
        end
    end
    local id = 1
    while id <= #prototypes do
        local function empty()
            return {edges={},definitions={},seeds={},order={},conflicts={},separated={},variants={},loops={},unrolled={},solved={},shared={},lost={}}
        end
        local model = models[id] or empty()
        -- What had to be kept apart in an earlier pass still has to be: start from there.
        models[id] = model
        for _,name in ipairs({'solved','shared','lost','definitions','seeds','edges','conflicts','loops'}) do model[name] = {} end
        model.exhausted,model.points = nil,nil
        local retry = true
        for index,value in pairs(prototypes[id].given) do
            emit('RGIVEN\t' .. id .. '\t' .. index .. '\t' .. scalar(value))
        end
        local walk = walks[id]
        local usable = walk and compatible(walk,id)
        local function reuse()
            retry,active,model = false,walk.active,walk.active.model
            for _,line in ipairs(active.events) do emit(line) end
            finish(id)
        end
        if walk and (holds(walk,id) or usable and walk.final) then reuse() end
        local walked, spent, lighter = retry, 0, false
        while retry do
            retry = false
            active = {id=id, queue={false}, versions={}, plain={}, edges={}, states={}, branches={}, steps=0, model=model,
                      contexts={}, nextContext=1, patched={}, events={}, bytes=0, gives={}, captured={}, calls={}, escaped={}, asked={}, linked={}, private={},define=depends}
            local cursor = 1
            while cursor <= #active.queue do
                if usable and (spent + active.steps > 3 * walk.cost + 60000 or gcinfo() > 3000000) then
                    -- One more known key opened mostly decoys. Stay with the smaller result.
                    walk.final = true
                    break
                end
                if walk and not usable and not modest[id] and spent + active.steps > 4 * walk.cost + 200000
                    and gcinfo() > 2500000 then
                    -- Keys that other functions hand over make this search explode and use up the
                    -- memory (more than 2.5 GB). Do without them here.
                    modest[id],lighter = true,true
                    break
                end
                if cursor > 100000 then record('RFAIL\t' .. id .. '\tdecode path limit') break end
                active.history, active.quiet = {}, false
                active.forced, active.links = decisions(active.queue[cursor])
                active.queue[cursor] = false
                active.visits,active.repeating = {},true
                active.passed = 0
                active.current, active.outcome, active.point, active.wanted = nil, nil, nil, nil
                active.iterations, active.patches, active.shared, active.open, active.trail = {}, {}, false, {}, {}
                restore(prototypes[id].saved)
                local arguments = prototypes[id].arguments
                local ok, why = pcall(prototypes[id].run,unpackValues(arguments,1,arguments.n))
                active.quiet = false
                if why == 'loop counters' then retry = true break end
                if not ok then
                    if active.wanted then active.stuck = true end
                    -- Other branches may still decode: keep them and report this one.
                    active.failures = (active.failures or 0) + 1
                    local list,unroll = ''
                    if active.wanted then list,unroll = origins(model,active.point,active.wanted) end
                    if unroll then retry = true end
                    if active.failures <= 64 then
                        record('RFAIL\t' .. id .. '\t' .. scalar(why) .. '\t' .. (active.current or '-')
                            .. '\t' .. keyed(model) .. '\t'
                            .. list)
                    end
                    if active.steps > walkLimit or active.bytes > byteLimit then break end
                end
                cursor = cursor + 1
            end
            if usable and walk.final then reuse() walked = false break end
            if lighter then
                lighter,retry,spent = false,true,0
                model = empty()
                models[id],prototypes[id].passed = model,start[id] and duplicate(start[id].passed) or {}
            else
            spent = spent + active.steps
            local parents,points = sources()
            if partition(model,parents,points) then retry = true end
            if separate(model,parents,points) then retry = true end
            for place in pairs(model.lost) do
                if model.solved[place] then retry = true end
            end
            if active.steps > walkLimit then
                -- Too large to finish. One more round uses what this one learnt, then it stays partial.
                if model.exhausted then retry = false end
                model.exhausted = true
            end
            -- Within one round every replay has to see the same facts.
            model.lost,model.shared = {},{}
            for place,value in pairs(model.solved) do model.shared[place] = value end
            if not retry then
                for _,line in ipairs(active.events) do emit(line) end
                finish(id)
            end
            end
        end
        if walked then
            local kept = active
            for _,name in ipairs({'states','edges','branches','contexts','versions','plain','patched','queue','private','linked'}) do
                if name ~= 'queue' then kept[name] = nil end
            end
            kept.queued,kept.queue = #kept.queue,{}
            kept.model = duplicate(kept.model)
            walks[id] = {inputs=inputs(id,kept.asked),active=kept,cost=spent}
        end
        emit('RDONE\t' .. id .. '\t' .. active.steps .. '\t' .. active.nextContext - 1 .. '\t' .. active.queued)
        id = id + 1
    end
    emit = emitNow
    local again = shareWrites()
    if not learn(start) and not again then break end
    end
    for _,line in ipairs(finished) do emit(line) end
    active = nil
    emit('RCOMPLETE\t' .. #prototypes)
    drain()
end
