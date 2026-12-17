# test: does the Java hash equal FNV-1a over UTF-8 bytes of the S-expression with Java-style signed bytes (sign-extended into the 64-bit XOR)?
def fnv(b,signed):
    h=0xcbf29ce484222325
    for c in b:
        if signed and c>=128: c=c-256
        h=((h^(c & 0xFFFFFFFFFFFFFFFF))*0x100000001b3)&0xFFFFFFFFFFFFFFFF
    return '%016X'%int.from_bytes(h.to_bytes(8,'big'),'little')
def f(n,v,L): return '(%d:%s%d:%s)'%(len(n),n,L,v)
S=f('subject_id','http://example.org/s',20); P=f('predicate_id','http://www.w3.org/2004/02/skos/core#exactMatch',46); O=f('object_id','http://example.org/o',20); J=f('mapping_justification','https://w3id.org/semapv/vocab/ManualMappingCuration',51)
for v in ('café','caféé€'):
  for L,lab in ((len(v),'chars'),(len(v.encode()),'octets')):
    for signed in (False,True):
        print(repr(v),'length',L,lab,'signed-bytes' if signed else 'unsigned', fnv(('(7:mapping('+S+f('subject_label',v,L)+P+O+J+'))').encode(),signed))
