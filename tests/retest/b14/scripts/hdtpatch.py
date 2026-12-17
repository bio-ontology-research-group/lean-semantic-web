import sys, struct
def crc32c(b):
    c=0xffffffff
    for x in b:
        c^=x
        for _ in range(8): c=(c>>1)^(0x82F63B78 if c&1 else 0)
    return c^0xffffffff

sys.path.insert(0,'scripts')
from hdtparse import *
src,dst,mode=sys.argv[1:4]
d,loc1,bp,Sp,loc2,bo,So=parse(src)
# locate bitmaps again
t,fmt,props,p=ctrl(d,0); t,fmt,props,p=ctrl(d,p); m=int(props.split('=')[1].rstrip(';')); p+=m
t,fmt,props,p=ctrl(d,p); q=d.index(b'$HDT',p); t,fmt,props,p=ctrl(d,q)
Bp,p1,l1=bitmap(d,p); Bo,p2,l2=bitmap(d,p1)
out=bytearray(d)
def setbits(loc,bits):
    q,nb=loc; ba=bytearray(nb)
    for i,b in enumerate(bits):
        if b: ba[i//8]|=1<<(i%8)
    out[q:q+nb]=ba; out[q+nb:q+nb+4]=struct.pack('<I',crc32c(bytes(ba)))
def setarr(loc,vals,w):
    q,nb=loc; x=0
    for i,v in enumerate(vals): x|=v<<(i*w)
    ba=x.to_bytes(nb,'little'); out[q:q+nb]=ba; out[q+nb:q+nb+4]=struct.pack('<I',crc32c(ba))
# sanity: crc check

if mode=='unsortedP':   # s1 predicate list in order p3,p1,p2
    setarr(loc1,[3,1,2,2],bp); setbits(l2,[1,0,1,1,0,1]); setarr(loc2,[3,1,2,1,1,3],bo)
elif mode=='unsortedO':  # s1 p1 object list order o2,o1 ; s2 p2: o3,o1 
    setarr(loc2,[2,1,1,3,3,1],bo)
open(dst,'wb').write(out)
