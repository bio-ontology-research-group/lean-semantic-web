# reference S-expressions for cases/t_cre.tsv (creator_id aa:p|bb:q, aa=http://zzz.example.org/, bb=http://aaa.example.org/)
def fnv(b):
    h=0xcbf29ce484222325
    for c in b: h=((h^c)*0x100000001b3)&0xFFFFFFFFFFFFFFFF
    return '%016X'%int.from_bytes(h.to_bytes(8,'big'),'little')
def f(n,v): return '(%d:%s%d:%s)'%(len(n),n,len(v.encode()),v)
S=f('subject_id','http://example.org/s'); P=f('predicate_id','http://www.w3.org/2004/02/skos/core#exactMatch'); O=f('object_id','http://example.org/o'); J=f('mapping_justification','https://w3id.org/semapv/vocab/ManualMappingCuration')
for name,vals in (('sorted on CURIEs first (aa:p, bb:q) then expanded',['http://zzz.example.org/p','http://aaa.example.org/q']),('expanded first, then sorted (aaa..., zzz...)',['http://aaa.example.org/q','http://zzz.example.org/p'])):
    c='(10:creator_id('+''.join('%d:%s'%(len(x),x) for x in vals)+'))'
    print(name, fnv(('(7:mapping('+S+P+O+J+c+'))').encode()))
