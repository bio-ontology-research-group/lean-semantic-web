import re,sys
def load(n):
    t=open(f'cases/example{n}_bytes.txt').read()
    assert t.startswith('bytes(') and t.endswith(')')
    t=t[6:-1]
    out=bytearray(); i=0
    while i<len(t):
        if t[i]=='\\':
            c=t[i+1]
            if c=='n': out.append(10); i+=2
            elif c=='r': out.append(13); i+=2
            elif c=='x': out.append(int(t[i+2:i+4],16)); i+=4
            else: raise Exception(c)
        else: out.append(ord(t[i])); i+=1
    return bytes(out)
if __name__=='__main__':
    for n in (13,21):
        b=load(n); open(f'cases/example{n}.bin','wb').write(b)
        print(n,len(b))
    b=load(21)
    print(b[:50])
    for name,off,ln in (('DL',41,234),('ZZ',275,202)):
        seg=b[off:off+ln]
        print(name,'declared offset',off,'length',ln,'-> segment starts',seg[:12],'ends',seg[-12:])
    # actual
    i=b.index(b'ZZZ'); print('ZZ subfile begins at', b.index(b'ZZZZA')+0, 'actual end', len(b), 'length to CR', len(b)-1-b.index(b'ZZZZA')+1)
    dl=b.index(b'DLDAQ'); print('DL begins', dl)
