-- Trusted corpus only. The reference always passes the logical state.
local programs = {}
for i, path in ipairs(arg) do
    programs[i] = assert(loadfile(path, "t", {}))()
end
local function int(s)
    local n = assert(tonumber("0x" .. s))
    assert(math.type(n) == "integer")
    return n
end
local function tofloat(s)
    return (string.unpack(">d", string.pack(">I8", int(s))))
end
local function hex(v)
    assert(math.type(v) == "integer")
    return string.format("%016x", v)
end
local function tagged(v)
    if math.type(v) == "integer" then return "i:" .. hex(v) end
    assert(math.type(v) == "float")
    return "f:" .. hex((string.unpack(">I8", string.pack(">d", v))))
end
local previous, state
for line in io.lines() do
    local id, _, mode, x, y, gain, init =
        line:match("^(%d+) (%d+) (%d+) (%x+) (%x+) (%x+) (%x+)$")
    assert(id)
    if mode == "0" then state = int(init) else assert(previous == id) end
    local writes = {}
    local function write(ch, value)
        writes[#writes + 1] = " " .. hex(ch) .. "=" .. hex(value)
    end
    local out = table.pack(programs[tonumber(id)+1](int(x), int(y), tofloat(gain), state, write))
    assert(out.n == 2)
    state, previous = out[2], id
    print(tagged(out[1]) .. " " .. hex(state) .. table.concat(writes))
end
