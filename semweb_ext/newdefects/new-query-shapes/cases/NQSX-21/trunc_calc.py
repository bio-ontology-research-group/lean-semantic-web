# Applies the text of F&O 3.1 19.1.2.1 literally to the xs:double nearest to 0.1 and compares with IEEE nearest.
import struct
x = 0.1
m, e = x.as_integer_ratio()          # x = m / e exactly, e = 2^k
import math
# write x = M * 2^E with M an integer (53 bits)
M, E = math.frexp(x)                 # x = M * 2^E, 0.5 <= M < 1
M = int(M * 2**53); E -= 53
N = 0
while abs(M) > 2**24 - 1:            # "permitted range ... -2^24-1 to +2^24-1" read as +-(2^24 - 1)
    M //= 2; E += 1; N += 1          # integer division by 2^N
trunc = M * 2.0**E
nearest = struct.unpack('f', struct.pack('f', x))[0]
print("literal text (truncate mantissa):", repr(trunc), "mantissa", M, "exponent", E)
print("IEEE round to nearest (float32): ", repr(nearest))
print("equal:", trunc == nearest)
