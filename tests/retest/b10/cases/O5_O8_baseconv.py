# CID 1.0 sections 3.1 (size, step 3) and 3.2 (finalBytes offset, step 8): literal readings vs Example 18/19 code vs libraries
import math, importlib.metadata as md
from multiformats import multibase
import multibase as pymb
B58='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
B64='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_'

def enc(bytes_, base, alpha, size_mode):
    """size_mode: 'example' = floor(n*f+1) (Example 18); 'literal' = integer(f) * n + 1 with integer arithmetic applied to the quotient first"""
    zeroes=0; length=0; begin=0; end=len(bytes_)
    while begin!=end and bytes_[begin]==0: begin+=1; zeroes+=1
    n=end-begin
    f=math.log(256)/math.log(base)
    if size_mode=='example': size=math.floor(n*f+1)
    elif size_mode=='literal': size=int(f)*n+1      # "All mathematical operations MUST be performed using integer arithmetic": the quotient is an integer
    elif size_mode=='round': size=round(f)*n+1
    bv=[0]*size
    while begin!=end:
        carry=bytes_[begin]; i=0; p=size-1
        while (carry!=0 or i<length) and p!=-1:
            carry+=256*bv[p]; bv[p]=carry%base; carry//=base; p-=1; i+=1
        length=i; begin+=1
    pos=size-length
    while pos!=size and bv[pos]==0: pos+=1
    return alpha[0]*zeroes+''.join(alpha[bv[k]] for k in range(pos,size)), size

def dec(s, base, alpha, offset_mode):
    m={c:i for i,c in enumerate(alpha)}
    so=0; zeroes=0; dl=0
    while so<len(s) and s[so]==alpha[0]: zeroes+=1; so+=1
    ds=math.floor((len(s)-so)*math.log(base)/math.log(256)+1)
    db=[0]*ds
    while so<len(s):
        carry=m[s[so]]; i=0; bo=ds-1
        while (carry!=0 or i<dl) and bo!=-1:
            carry+=base*db[bo]; db[bo]=carry%256; carry//=256; bo-=1; i+=1
        dl=i; so+=1
    do=ds-dl
    while do!=ds and db[do]==0: do+=1
    fb=[0]*(zeroes+ds-do)
    start = zeroes if offset_mode=='zero_based' else zeroes+1   # step 8: "offset equal to the number of zeroes in finalBytes plus 1"
    j=start
    for k in range(do,ds):
        if j<len(fb): fb[j]=db[k]
        else: fb.append(None) if False else None   # writes past the end are lost (typed array semantics)
        j+=1
    return bytes(fb)

print('multiformats',md.version('multiformats'),'py-multibase',md.version('py-multibase'))
inputs=[b'f',b'fo',b'foo',b'foobar',b'Hello world',bytes([0,0,255]),bytes([0xed,1])+bytes([7])*32, bytes(range(1,33))]
print('=== O5: Base Encode size (step 3). Example-18 size vs literal integer-arithmetic size vs libraries')
for base,alpha,name,mbn,pre in [(58,B58,'base58btc','base58btc','z'),(64,B64,'base64url','base64url','u')]:
    print('---',name)
    for b in inputs:
        ref=multibase.encode(b,mbn)[1:]
        ref2=pymb.encode(mbn if mbn!='base64url' else 'base64url',b).decode()[1:]
        a,sa=enc(b,base,alpha,'example'); l,sl=enc(b,base,alpha,'literal')
        print(f'n={len(b):2d} size(example)={sa:2d} size(literal)={sl:2d} library={ref!r} example={a!r} literal={l!r} ->','literal OK' if l==ref else 'literal WRONG')
print('=== O8: Base Decode step 8 offset (zeroes+1 literal vs zeroes)')
for base,alpha,name in [(58,B58,'base58btc')]:
    for b in [b'foobar',bytes([0,0,255]),bytes([0,1,2,3]),b'\x00abc',b'abc']:
        s,_=enc(b,base,alpha,'example')
        lib=multibase.decode('z'+s)
        z=dec(s,base,alpha,'zero_based'); o=dec(s,base,alpha,'plus_one')
        print(f'input={b.hex()} enc={s!r} library={lib.hex()} offset=zeroes -> {z.hex()} offset=zeroes+1 -> {o.hex()}', 'plus_one WRONG' if o!=b else 'plus_one ok')
