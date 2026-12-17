# Literal transcription (written for this test) of printed XSD 1.1 Appendix E algorithms.
# Sequences count from 0, as the spec's own example says. No repairs are applied.
import sys, re, math
from fractions import Fraction as F
def digitValue(d): return int(d)
def digitSequenceValue(S):                       # Return the sum of digitValue(S_i) x 10^(length(S)-i)
    return sum(digitValue(S[i])*10**(len(S)-i) for i in range(len(S)))
def fractionDigitSequenceValue(S):               # printed: digitValue(S_i) - 10^-i   (minus, as printed)
    return sum(F(digitValue(S[i]))-F(10)**(-i) for i in range(len(S)))
def unsignedNoDecimalMap(N): return digitSequenceValue(list(N))
def fractionFragValue(N): return fractionDigitSequenceValue(list(N))
def unsignedDecimalPtMap(D):
    m=re.fullmatch(r'(?:([0-9]+)\.([0-9]*))|(?:\.([0-9]+))',D)
    if not m: raise ValueError('argument does not match unsignedDecimalPtNumeral: %r'%D)
    if m.group(3) is not None: return fractionFragValue(m.group(3))
    N,Fr=m.group(1),m.group(2)
    if Fr=='' : return unsignedNoDecimalMap(N)
    return unsignedNoDecimalMap(N)+fractionFragValue(Fr)
def FractionDigitRemainderSeq(f, n=5):           # printed: s0 = f - 10, s_{j+1} = (s_j mod 1) - 10
    s=[f-10]
    for _ in range(n-1): s.append((s[-1]%1)-10)
    return s
def scientificMap(N):                            # printed: decimalPtMap(C) x 10^unsignedDecimalPtMap(E)
    m=re.fullmatch(r'(.*?)[eE](.*)',N); C,E=m.group(1),m.group(2)
    return F(C)*F(10)**int(unsignedDecimalPtMap(E))
def unsignedScientificCanonicalMap(n): return 'E'
def scientificCanonicalMap(n):                   # printed: '-' & usc(-n) when n negative, usc(i) otherwise
    return '-'+unsignedScientificCanonicalMap(-n) if n<0 else unsignedScientificCanonicalMap(i)
def decimalPtCanonicalMap(n):                    # printed with i in place of n
    return '-'+str(-i) if n<0 else str(i)
def show(label, fn):
    try: print(label,'=>',fn())
    except Exception as e: print(label,'=> ERROR',type(e).__name__+':',e)
w=sys.argv[1]
print('# literal transcription of the printed algorithm (Python %s), not a product'%sys.version.split()[0])
if w=='27':
    show("digitSequenceValue('123' as sequence 1,2,3), document intends 123", lambda: digitSequenceValue([1,2,3]))
    show("fractionDigitSequenceValue(4,5,6,7), document intends 0.4567", lambda: float(fractionDigitSequenceValue([4,5,6,7])))
    show("unsignedDecimalPtMap('123.4567'), document intends 123.4567", lambda: float(unsignedDecimalPtMap('123.4567')))
    show("unsignedDecimalPtMap('0.125'), document intends 0.125", lambda: float(unsignedDecimalPtMap('0.125')))
elif w=='28':
    show("FractionDigitRemainderSeq(0.4567), document example prints 4.567, 5.67, 6.7, 7, 0, 0", lambda: [float(x) for x in FractionDigitRemainderSeq(F('0.4567'))])
    show("same with 's_j x 10' (the repair) ", lambda: [float(x) for x in (lambda f:[f*10, (f*10%1)*10, ((f*10%1)*10)%1*10, (((f*10%1)*10)%1*10)%1*10, 0])(F('0.4567'))])
elif w=='29':
    for N in ['1.5E3','1.5E-3','12e-2']:
        show("scientificMap(%r)"%N, lambda: float(scientificMap(N)))
elif w=='30':
    show("scientificCanonicalMap(123.4567)", lambda: scientificCanonicalMap(F('123.4567')))
    show("decimalPtCanonicalMap(123.4567)", lambda: decimalPtCanonicalMap(F('123.4567')))
