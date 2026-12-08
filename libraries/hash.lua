-- HashLib by Egor Skriptunoff, boatbomber, and howmanysmall, I'm not trusting exploits to have a built in crypt library.

local ipairs = ipairs

local bit32_band = bit32.band
local bit32_bor = bit32.bor
local bit32_bxor = bit32.bxor
local bit32_lshift = bit32.lshift
local bit32_rshift = bit32.rshift
local bit32_lrotate = bit32.lrotate
local bit32_rrotate = bit32.rrotate

local sha2_K_lo, sha2_K_hi, sha2_H_lo, sha2_H_hi, sha3_RC_lo, sha3_RC_hi = {}, {}, {}, {}, {}, {}
local sha2_H_ext256 = {[224] = {}; [256] = sha2_H_hi;}
local sha2_H_ext512_lo, sha2_H_ext512_hi = {[384] = {}; [512] = sha2_H_lo;}, {[384] = {}; [512] = sha2_H_hi;}
local md5_K, md5_sha1_H = {}, {0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0}
local md5_next_shift = {0, 0, 0, 0, 0, 0, 0, 0, 28, 25, 26, 27, 0, 0, 10, 9, 11, 12, 0, 15, 16, 17, 18, 0, 20, 22, 23, 21}
local HEX64, XOR64A5, lanes_index_base
local common_W = {}
local K_lo_modulo, hi_factor, hi_factor_keccak = 4294967296, 0, 0

local TWO_POW_NEG_56 = 2^-56
local TWO_POW_NEG_17 = 2^-17
local TWO_POW_2  = 2^2;  local TWO_POW_3  = 2^3;  local TWO_POW_4  = 2^4
local TWO_POW_5  = 2^5;  local TWO_POW_6  = 2^6;  local TWO_POW_7  = 2^7
local TWO_POW_8  = 2^8;  local TWO_POW_9  = 2^9;  local TWO_POW_10 = 2^10
local TWO_POW_11 = 2^11; local TWO_POW_12 = 2^12; local TWO_POW_13 = 2^13
local TWO_POW_14 = 2^14; local TWO_POW_15 = 2^15; local TWO_POW_16 = 2^16
local TWO_POW_17 = 2^17; local TWO_POW_18 = 2^18; local TWO_POW_19 = 2^19
local TWO_POW_20 = 2^20; local TWO_POW_21 = 2^21; local TWO_POW_22 = 2^22
local TWO_POW_23 = 2^23; local TWO_POW_24 = 2^24; local TWO_POW_25 = 2^25
local TWO_POW_26 = 2^26; local TWO_POW_27 = 2^27; local TWO_POW_28 = 2^28
local TWO_POW_29 = 2^29; local TWO_POW_30 = 2^30; local TWO_POW_31 = 2^31
local TWO_POW_32 = 2^32; local TWO_POW_40 = 2^40
local TWO56_POW_7 = 256^7

local function sha256_feed_64(H, str, offs, size)
	local W, K = common_W, sha2_K_hi
	local h1,h2,h3,h4,h5,h6,h7,h8 = H[1],H[2],H[3],H[4],H[5],H[6],H[7],H[8]
	for pos = offs, offs+size-1, 64 do
		for j = 1, 16 do
			pos = pos+4
			local a,b,c,d = string.byte(str, pos-3, pos)
			W[j] = ((a*256+b)*256+c)*256+d
		end
		for j = 17, 64 do
			local a,b = W[j-15], W[j-2]
			W[j] = bit32_bxor(bit32_rrotate(a,7),bit32_lrotate(a,14),bit32_rshift(a,3)) + bit32_bxor(bit32_lrotate(b,15),bit32_lrotate(b,13),bit32_rshift(b,10)) + W[j-7] + W[j-16]
		end
		local a,b,c,d,e,f,g,h = h1,h2,h3,h4,h5,h6,h7,h8
		for j = 1, 64 do
			local z = bit32_bxor(bit32_rrotate(e,6),bit32_rrotate(e,11),bit32_lrotate(e,7)) + bit32_band(e,f) + bit32_band(-1-e,g) + h + K[j] + W[j]
			h=g; g=f; f=e; e=z+d; d=c; c=b; b=a
			a = z + bit32_band(d,c) + bit32_band(a,bit32_bxor(d,c)) + bit32_bxor(bit32_rrotate(a,2),bit32_rrotate(a,13),bit32_lrotate(a,10))
		end
		h1,h2,h3,h4 = (a+h1)%4294967296,(b+h2)%4294967296,(c+h3)%4294967296,(d+h4)%4294967296
		h5,h6,h7,h8 = (e+h5)%4294967296,(f+h6)%4294967296,(g+h7)%4294967296,(h+h8)%4294967296
	end
	H[1],H[2],H[3],H[4],H[5],H[6],H[7],H[8] = h1,h2,h3,h4,h5,h6,h7,h8
end

local function md5_feed_64(H, str, offs, size)
	local W, K, md5_next_shift = common_W, md5_K, md5_next_shift
	local h1,h2,h3,h4 = H[1],H[2],H[3],H[4]
	for pos = offs, offs+size-1, 64 do
		for j = 1, 16 do
			pos = pos+4
			local a,b,c,d = string.byte(str, pos-3, pos)
			W[j] = ((d*256+c)*256+b)*256+a
		end
		local a,b,c,d = h1,h2,h3,h4
		local s = 25
		for j = 1, 16 do
			local F = bit32_rrotate(bit32_band(b,c)+bit32_band(-1-b,d)+a+K[j]+W[j],s)+b
			s=md5_next_shift[s]; a=d; d=c; c=b; b=F
		end
		s = 27
		for j = 17, 32 do
			local F = bit32_rrotate(bit32_band(d,b)+bit32_band(-1-d,c)+a+K[j]+W[(5*j-4)%16+1],s)+b
			s=md5_next_shift[s]; a=d; d=c; c=b; b=F
		end
		s = 28
		for j = 33, 48 do
			local F = bit32_rrotate(bit32_bxor(bit32_bxor(b,c),d)+a+K[j]+W[(3*j+2)%16+1],s)+b
			s=md5_next_shift[s]; a=d; d=c; c=b; b=F
		end
		s = 26
		for j = 49, 64 do
			local F = bit32_rrotate(bit32_bxor(c,bit32_bor(b,-1-d))+a+K[j]+W[(j*7-7)%16+1],s)+b
			s=md5_next_shift[s]; a=d; d=c; c=b; b=F
		end
		h1=(a+h1)%4294967296; h2=(b+h2)%4294967296
		h3=(c+h3)%4294967296; h4=(d+h4)%4294967296
	end
	H[1],H[2],H[3],H[4] = h1,h2,h3,h4
end

local function sha1_feed_64(H, str, offs, size)
	local W = common_W
	local h1,h2,h3,h4,h5 = H[1],H[2],H[3],H[4],H[5]
	for pos = offs, offs+size-1, 64 do
		for j = 1, 16 do
			pos = pos+4
			local a,b,c,d = string.byte(str, pos-3, pos)
			W[j] = ((a*256+b)*256+c)*256+d
		end
		for j = 17, 80 do
			W[j] = bit32_lrotate(bit32_bxor(W[j-3],W[j-8],W[j-14],W[j-16]),1)
		end
		local a,b,c,d,e = h1,h2,h3,h4,h5
		for j = 1, 20 do
			local z = bit32_lrotate(a,5)+bit32_band(b,c)+bit32_band(-1-b,d)+0x5A827999+W[j]+e
			e=d; d=c; c=bit32_rrotate(b,2); b=a; a=z
		end
		for j = 21, 40 do
			local z = bit32_lrotate(a,5)+bit32_bxor(b,c,d)+0x6ED9EBA1+W[j]+e
			e=d; d=c; c=bit32_rrotate(b,2); b=a; a=z
		end
		for j = 41, 60 do
			local z = bit32_lrotate(a,5)+bit32_band(d,c)+bit32_band(b,bit32_bxor(d,c))+0x8F1BBCDC+W[j]+e
			e=d; d=c; c=bit32_rrotate(b,2); b=a; a=z
		end
		for j = 61, 80 do
			local z = bit32_lrotate(a,5)+bit32_bxor(b,c,d)+0xCA62C1D6+W[j]+e
			e=d; d=c; c=bit32_rrotate(b,2); b=a; a=z
		end
		h1=(a+h1)%4294967296; h2=(b+h2)%4294967296; h3=(c+h3)%4294967296
		h4=(d+h4)%4294967296; h5=(e+h5)%4294967296
	end
	H[1],H[2],H[3],H[4],H[5] = h1,h2,h3,h4,h5
end

do
	local function mul(src1, src2, factor, result_length)
		local result, carry, value, weight = table.create(result_length), 0, 0, 1
		for j = 1, result_length do
			for k = math.max(1, j+1-#src2), math.min(j, #src1) do
				carry = carry + factor * src1[k] * src2[j+1-k]
			end
			local digit = carry % TWO_POW_24
			result[j] = math.floor(digit)
			carry = (carry - digit) / TWO_POW_24
			value = value + digit * weight
			weight = weight * TWO_POW_24
		end
		return result, value
	end

	local idx, step, p, one, sqrt_hi, sqrt_lo = 0, {4,1,2,-2,2}, 4, {1}, sha2_H_hi, sha2_H_lo
	repeat
		p = p + step[p % 6]
		local d = 1
		repeat
			d = d + step[d % 6]
			if d*d > p then
				local root = p^(1/3)
				local R = root * TWO_POW_40
				R = mul(table.create(1, math.floor(R)), one, 1, 2)
				local _, delta = mul(R, mul(R, R, 1, 4), -1, 4)
				local hi = R[2]%65536*65536 + math.floor(R[1]/256)
				local lo = R[1]%256*16777216 + math.floor(delta*(TWO_POW_NEG_56/3)*root/p)
				if idx < 16 then
					root = math.sqrt(p)
					R = root * TWO_POW_40
					R = mul(table.create(1, math.floor(R)), one, 1, 2)
					_, delta = mul(R, R, -1, 2)
					local hi = R[2]%65536*65536 + math.floor(R[1]/256)
					local lo = R[1]%256*16777216 + math.floor(delta*TWO_POW_NEG_17/root)
					local idx = idx%8+1
					sha2_H_ext256[224][idx] = lo
					sqrt_hi[idx], sqrt_lo[idx] = hi, lo + hi*hi_factor
					if idx > 7 then sqrt_hi, sqrt_lo = sha2_H_ext512_hi[384], sha2_H_ext512_lo[384] end
				end
				idx = idx+1
				sha2_K_hi[idx], sha2_K_lo[idx] = hi, lo%K_lo_modulo + hi*hi_factor
				break
			end
		until p%d == 0
	until idx > 79
end

for width = 224, 256, 32 do
	local H_lo, H_hi = {}, {}
	for j = 1, 8 do
		H_lo[j] = bit32_bxor(sha2_H_lo[j], 0xA5A5A5A5) % 4294967296
		H_hi[j] = bit32_bxor(sha2_H_hi[j], 0xA5A5A5A5) % 4294967296
	end
	sha2_H_ext512_lo[width] = H_lo
	sha2_H_ext512_hi[width] = H_hi
end

do
	for idx = 1, 64 do
		local hi, lo = math.modf(math.abs(math.sin(idx)) * TWO_POW_16)
		md5_K[idx] = hi*65536 + math.floor(lo*TWO_POW_16)
	end
end

do
	local sh_reg = 29
	local function next_bit()
		local r = sh_reg%2
		sh_reg = bit32_bxor((sh_reg-r)/2, 142*r)
		return r
	end
	for idx = 1, 24 do
		local lo, m = 0, nil
		for _ = 1, 6 do
			m = m and m*m*2 or 1
			lo = lo + next_bit()*m
		end
		local hi = next_bit()*m
		sha3_RC_hi[idx], sha3_RC_lo[idx] = hi, lo + hi*hi_factor_keccak
	end
end

local function sha256ext(width, message)
	local Array256 = sha2_H_ext256[width]
	local length, tail = 0, ""
	local H = table.create(8)
	H[1],H[2],H[3],H[4],H[5],H[6],H[7],H[8] = Array256[1],Array256[2],Array256[3],Array256[4],Array256[5],Array256[6],Array256[7],Array256[8]
	local function partial(message_part)
		if message_part then
			local partLength = #message_part
			if tail then
				length = length + partLength
				local offs = 0
				local tailLength = #tail
				if tail ~= "" and tailLength+partLength >= 64 then
					offs = 64-tailLength
					sha256_feed_64(H, tail..string.sub(message_part,1,offs), 0, 64)
					tail = ""
				end
				local size = partLength-offs
				local size_tail = size%64
				sha256_feed_64(H, message_part, offs, size-size_tail)
				tail = tail..string.sub(message_part, partLength+1-size_tail)
				return partial
			else
				error("Adding more chunks is not allowed after receiving the result", 2)
			end
		else
			if tail then
				local final_blocks = table.create(10)
				final_blocks[1] = tail
				final_blocks[2] = "\128"
				final_blocks[3] = string.rep("\0", (-9-length)%64+1)
				tail = nil
				length = length*(8/TWO56_POW_7)
				for j = 4, 10 do
					length = length%1*256
					final_blocks[j] = string.char(math.floor(length))
				end
				final_blocks = table.concat(final_blocks)
				sha256_feed_64(H, final_blocks, 0, #final_blocks)
				local max_reg = width/32
				for j = 1, max_reg do
					H[j] = string.format("%08x", H[j]%4294967296)
				end
				H = table.concat(H, "", 1, max_reg)
			end
			return H
		end
	end
	if message then return partial(message)() else return partial end
end

local function md5(message)
	local H, length, tail = table.create(4), 0, ""
	H[1],H[2],H[3],H[4] = md5_sha1_H[1],md5_sha1_H[2],md5_sha1_H[3],md5_sha1_H[4]
	local function partial(message_part)
		if message_part then
			local partLength = #message_part
			if tail then
				length = length+partLength
				local offs = 0
				if tail ~= "" and #tail+partLength >= 64 then
					offs = 64-#tail
					md5_feed_64(H, tail..string.sub(message_part,1,offs), 0, 64)
					tail = ""
				end
				local size = partLength-offs
				local size_tail = size%64
				md5_feed_64(H, message_part, offs, size-size_tail)
				tail = tail..string.sub(message_part, partLength+1-size_tail)
				return partial
			else
				error("Adding more chunks is not allowed after receiving the result", 2)
			end
		else
			if tail then
				local final_blocks = table.create(3)
				final_blocks[1] = tail
				final_blocks[2] = "\128"
				final_blocks[3] = string.rep("\0", (-9-length)%64)
				tail = nil
				length = length*8
				for j = 4, 11 do
					local low_byte = length%256
					final_blocks[j] = string.char(low_byte)
					length = (length-low_byte)/256
				end
				final_blocks = table.concat(final_blocks)
				md5_feed_64(H, final_blocks, 0, #final_blocks)
				for j = 1, 4 do
					H[j] = string.format("%08x", H[j]%4294967296)
				end
				H = string.gsub(table.concat(H), "(..)(..)(..)(..)", "%4%3%2%1")
			end
			return H
		end
	end
	if message then return partial(message)() else return partial end
end

local function sha1(message)
	local H, length, tail = table.pack(table.unpack(md5_sha1_H)), 0, ""
	local function partial(message_part)
		if message_part then
			local partLength = #message_part
			if tail then
				length = length+partLength
				local offs = 0
				if tail ~= "" and #tail+partLength >= 64 then
					offs = 64-#tail
					sha1_feed_64(H, tail..string.sub(message_part,1,offs), 0, 64)
					tail = ""
				end
				local size = partLength-offs
				local size_tail = size%64
				sha1_feed_64(H, message_part, offs, size-size_tail)
				tail = tail..string.sub(message_part, partLength+1-size_tail)
				return partial
			else
				error("Adding more chunks is not allowed after receiving the result", 2)
			end
		else
			if tail then
				local final_blocks = table.create(10)
				final_blocks[1] = tail
				final_blocks[2] = "\128"
				final_blocks[3] = string.rep("\0", (-9-length)%64+1)
				tail = nil
				length = length*(8/TWO56_POW_7)
				for j = 4, 10 do
					length = length%1*256
					final_blocks[j] = string.char(math.floor(length))
				end
				final_blocks = table.concat(final_blocks)
				sha1_feed_64(H, final_blocks, 0, #final_blocks)
				for j = 1, 5 do
					H[j] = string.format("%08x", H[j]%4294967296)
				end
				H = table.concat(H)
			end
			return H
		end
	end
	if message then return partial(message)() else return partial end
end

local function HexToBinFunction(hh)
	return string.char(tonumber(hh, 16))
end

local function hex2bin(hex_string)
	return (string.gsub(hex_string, "%x%x", HexToBinFunction))
end

local base64_symbols = {
	["+"] = 62, ["-"] = 62, [62] = "+";
	["/"] = 63, ["_"] = 63, [63] = "/";
	["="] = -1, ["."] = -1, [-1] = "=";
}
local symbol_index = 0
for j, pair in ipairs{"AZ", "az", "09"} do
	for ascii = string.byte(pair), string.byte(pair, 2) do
		local ch = string.char(ascii)
		base64_symbols[ch] = symbol_index
		base64_symbols[symbol_index] = ch
		symbol_index = symbol_index+1
	end
end

local function bin2base64(binary_string)
	local stringLength = #binary_string
	local result = table.create(math.ceil(stringLength/3))
	local length = 0
	for pos = 1, #binary_string, 3 do
		local c1,c2,c3,c4 = string.byte(string.sub(binary_string,pos,pos+2)..'\0', 1, -1)
		length = length+1
		result[length] =
			base64_symbols[math.floor(c1/4)] ..
			base64_symbols[c1%4*16+math.floor(c2/16)] ..
			base64_symbols[c3 and c2%16*4+math.floor(c3/64) or -1] ..
			base64_symbols[c4 and c3%64 or -1]
	end
	return table.concat(result)
end

local function base642bin(base64_string)
	local result, chars_qty = {}, 3
	for pos, ch in string.gmatch(string.gsub(base64_string, "%s+", ""), "()(.)") do
		local code = base64_symbols[ch]
		if code < 0 then chars_qty = chars_qty-1; code = 0 end
		local idx = pos%4
		if idx > 0 then
			result[-idx] = code
		else
			local c1 = result[-1]*4+math.floor(result[-2]/16)
			local c2 = (result[-2]%16)*16+math.floor(result[-3]/4)
			local c3 = (result[-3]%4)*64+code
			result[#result+1] = string.sub(string.char(c1,c2,c3), 1, chars_qty)
		end
	end
	return table.concat(result)
end

local BinaryStringMap = {}
for Index = 0, 255 do
	BinaryStringMap[string.format("%02x", Index)] = string.char(Index)
end

local block_size_for_HMAC
local function hmac(hash_func, key, message, AsBinary)
	local block_size = block_size_for_HMAC[hash_func]
	if not block_size then error("Unknown hash function", 2) end
	local KeyLength = #key
	if KeyLength > block_size then
		key = string.gsub(hash_func(key), "%x%x", HexToBinFunction)
		KeyLength = #key
	end
	local append = hash_func()(string.gsub(key, ".", function(c)
		return string.char(bit32_bxor(string.byte(c), 0x36))
	end) .. string.rep("6", block_size-KeyLength))
	local result
	local function partial(message_part)
		if not message_part then
			result = result or hash_func(
				string.gsub(key, ".", function(c)
					return string.char(bit32_bxor(string.byte(c), 0x5c))
				end) .. string.rep("\\", block_size-KeyLength)
				.. (string.gsub(append(), "%x%x", HexToBinFunction))
			)
			return result
		elseif result then
			error("Adding more chunks is not allowed after receiving the result", 2)
		else
			append(message_part)
			return partial
		end
	end
	if message then
		local FinalMessage = partial(message)()
		return AsBinary and (string.gsub(FinalMessage, "%x%x", BinaryStringMap)) or FinalMessage
	else
		return partial
	end
end

local sha = {
	md5 = md5,
	sha1 = sha1,
	sha224 = function(message) return sha256ext(224, message) end,
	sha256 = function(message) return sha256ext(256, message) end,
	sha512_224 = function(message) return nil end,
	sha512_256 = function(message) return nil end,
	sha384 = function(message) return nil end,
	sha512 = function(message) return nil end,
	sha3_224 = function(message) return nil end,
	sha3_256 = function(message) return nil end,
	sha3_384 = function(message) return nil end,
	sha3_512 = function(message) return nil end,
	shake128 = function(message, digest_size_in_bytes) return nil end,
	shake256 = function(message, digest_size_in_bytes) return nil end,
	hmac = hmac,
	hex_to_bin = hex2bin,
	base64_to_bin = base642bin,
	bin_to_base64 = bin2base64,
}

block_size_for_HMAC = {
	[sha.md5] = 64,
	[sha.sha1] = 64,
	[sha.sha224] = 64,
	[sha.sha256] = 64,
}

return sha
