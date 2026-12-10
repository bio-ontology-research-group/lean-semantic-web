import random,re,sys,os
D={
'issue233':'''<http://example.org/a> <http://example.org/p> _:n1 _:n1 .
_:n4 <http://example.org/p> _:n0 _:n2 .
_:n4 <http://example.org/q> _:n3 _:n4 .
_:n3 <http://example.org/p> _:n2 _:n0 .
''',
'champin':'''_:n0 <x:p> _:n1 _:n2 .
_:n1 <x:p> _:n0 _:n3 .
_:n2 <x:p> _:n3 .
''',
'control':'''_:a <http://example.org/p> _:b .
_:b <http://example.org/p> _:c .
_:c <http://example.org/p> _:a .
_:a <http://example.org/q> "x" .
_:d <http://example.org/p> _:a <http://example.org/g> .
''',
'hafeok_iri':'''_:c <http://example.org/p> _:x <http://example.org/g> .
_:d <http://example.org/p> _:x .
_:c <http://example.org/p> _:y .
_:d <http://example.org/p> _:y <http://example.org/g> .
<http://example.org/a> <http://example.org/q> _:c .
''',
}
N=int(sys.argv[1]) if len(sys.argv)>1 else 40
random.seed(1)
for name,txt in D.items():
    os.makedirs(f'data/{name}',exist_ok=True)
    lines=[l for l in txt.strip().split('\n')]
    labels=sorted(set(re.findall(r'_:(\w+)',txt)))
    for i in range(N):
        perm=labels[:]; random.shuffle(perm)
        m={l:f'b{p}' for l,p in zip(labels,perm)}
        ls=[re.sub(r'_:(\w+)',lambda x:'_:'+m[x.group(1)],l) for l in lines]
        random.shuffle(ls)
        open(f'data/{name}/{i:03d}.nq','w').write('\n'.join(ls)+'\n')
