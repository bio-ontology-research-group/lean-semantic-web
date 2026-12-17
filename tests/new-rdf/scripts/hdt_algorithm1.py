# Algorithm 1 of the HDT member submission, transcribed as printed, run on the Example 6 bitmaps.
Bp = [int(c) for c in "001000101"]; Sp = [2,3,1,2,4,3]
Bo = [int(c) for c in "0101010010101"]; So = [6,2,3,4,5,1,2]
def select1(B, i):          # position (1-based) of the i-th 1-bit; i = 0 is undefined in Section 6, 0 used here
    if i == 0: return 0
    c = 0
    for pos, b in enumerate(B, 1):
        c += b
        if c == i: return pos
    raise IndexError
def rank0(B, i): return sum(1 for b in B[:i] if b == 0)
def retrieve(S, start, size): return S[start-1:start-1+size]          # 1-based start
def printed(s):
    begin = select1(Bp, s-1) + 2; end = select1(Bp, s) - 1; size = end - begin
    return begin, end, size, retrieve(Sp, 1 + rank0(Bp, begin), size)
def prose(s):               # what Section 3.4.3 describes: list of subject s = positions select1(s-1)+1 .. select1(s)-1
    begin = select1(Bp, s-1) + 1; end = select1(Bp, s) - 1; size = end - begin + 1
    return begin, end, size, retrieve(Sp, 1 + rank0(Bp, begin-1), size)
for s in (1, 2, 3):
    print("subject", s, "printed (begin, end, size, Ps) =", printed(s), "| prose-consistent =", prose(s))
print("Section 3.4.3 states P2 = {1,2,4}")
