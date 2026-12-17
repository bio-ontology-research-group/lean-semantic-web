import sys, struct, zlib
def vbyte(d, p):
    v=0; sh=0
    while True:
        b=d[p]; p+=1
        v |= (b & 0x7f) << sh; sh+=7
        if b & 0x80: break
    return v, p
def ctrl(d,p):
    assert d[p:p+4]==b'$HDT', d[p:p+8]
    p+=4; t=d[p]; p+=1
    e=d.index(b'\0',p); fmt=d[p:e].decode(); p=e+1
    e=d.index(b'\0',p); props=d[p:e].decode(); p=e+1
    p+=2
    return t,fmt,props,p
def bitmap(d,p):
    t=d[p]; n,q=vbyte(d,p+1); q+=1  # crc8
    nb=(n+7)//8; data=d[q:q+nb]; bits=[(data[i//8]>>(i%8))&1 for i in range(n)]
    return bits, q+nb+4, (q,nb)
def logarr(d,p):
    t=d[p]; bpe=d[p+1]; n,q=vbyte(d,p+2); q+=1
    nb=(n*bpe+7)//8; data=int.from_bytes(d[q:q+nb],'little')
    vals=[(data>>(i*bpe))&((1<<bpe)-1) for i in range(n)]
    return vals,bpe, q+nb+4, (q,nb)
def parse(path):
    d=open(path,'rb').read()
    t,fmt,props,p=ctrl(d,0); print('global',fmt,repr(props))
    t,fmt,props,p=ctrl(d,p); print('header',fmt,repr(props)); 
    m=int(dict(x.split('=') for x in props.split(';') if x)['length']) if 'length=' in props else 0
    p+=m
    t,fmt,props,p=ctrl(d,p); print('dictionary',fmt,repr(props))
    # skip dict: find triples ctrl
    q=d.index(b'$HDT',p); 
    t,fmt,props,p=ctrl(d,q); print('triples',fmt,repr(props))
    Bp,p,_=bitmap(d,p); Bo,p,_=bitmap(d,p)
    Sp,bp,p,loc1=logarr(d,p); So,bo,p,loc2=logarr(d,p)
    print('Bp',''.join(map(str,Bp))); print('Sp',Sp,'bits',bp); print('Bo',''.join(map(str,Bo))); print('So',So,'bits',bo)
    return d,loc1,bp,Sp,loc2,bo,So
if __name__=='__main__': parse(sys.argv[1])
