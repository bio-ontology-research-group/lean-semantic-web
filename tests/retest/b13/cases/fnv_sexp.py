# independent re-implementation of the hashing text (Step 1,2,3) for the mapping built in SH.java
def fnv(b):
    h=0xcbf29ce484222325
    for c in b: h=((h^c)*0x100000001b3)&0xFFFFFFFFFFFFFFFF
    return '%016X'%int.from_bytes(h.to_bytes(8,'big'),'little')  # spec vectors only reproduce with the 8 bytes in little-endian order
def sexp(i,sim):
    def f(n,v): return '(%d:%s%d:%s)'%(len(n),n,len(v),v)
    return '(7:mapping('+f('subject_id','http://example.org/s%d'%i)+f('predicate_id','http://www.w3.org/2004/02/skos/core#exactMatch')+f('object_id','http://example.org/o%d'%i)+f('mapping_justification','https://w3id.org/semapv/vocab/LexicalMatching')+f('similarity_score',sim)+'))'
cases=[(0,'0.0625',['0.062','0.063']),(1,'-0.0625',['-0.062','-0.063']),(2,'0.3125',['0.312','0.313']),(3,'-0.3125',['-0.312','-0.313']),(11,'0.1875',['0.187','0.188']),(12,'-0.1875',['-0.187','-0.188'])]
for i,orig,cands in cases:
    for c in cands: print('input',orig,'string',c,'hash',fnv(sexp(i,c).encode()))

print('--- SSSOM-O8 sort/unit variants')
def f(n,v,unit='chars'):
    L=len(v) if unit=='chars' else len(v.encode())
    return '(%d:%s%d:%s)'%(len(n),n,L,v)
def mk(creators,unit):
    s='(7:mapping('+f('subject_id','http://example.org/s')+f('subject_label','caf\u00e9',unit)+f('predicate_id','http://www.w3.org/2004/02/skos/core#exactMatch')+f('object_id','http://example.org/o')+f('mapping_justification','https://w3id.org/semapv/vocab/ManualMappingCuration')
    s+='(10:creator_id('+''.join('%d:%s'%(len(c.encode() if unit=='octets' else c),c) for c in creators)+'))'
    s+='))'
    return s
for order,cs in (('sort-expanded',sorted(['http://zzz.example.org/p','http://aaa.example.org/q'])),('sort-curie-then-expand',['http://zzz.example.org/p','http://aaa.example.org/q'])):
    for unit in ('chars','octets'):
        print(order,unit,fnv(mk(cs,unit).encode()))
