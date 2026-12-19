import re,sys,json
t=open('<work>/full/did-core/src/did-core.txt').read().split('\n')
def ex(n,out):
    i=[k for k,l in enumerate(t) if l.strip().startswith('Example %d:'%n)][0]
    body=[];k=i+1
    while not t[k].strip().startswith(('Example','A.2')) and k<i+200:
        body.append(t[k]);k+=1
    s='\n'.join(body)
    s=re.sub(r'\s//[^\n"]*$','',s,flags=re.M)
    s=s[s.index('{'):s.rindex('}')+1]
    open(out,'w').write(s)
ex(31,'cases/ex31.json'); ex(32,'cases/ex32.json'); 

