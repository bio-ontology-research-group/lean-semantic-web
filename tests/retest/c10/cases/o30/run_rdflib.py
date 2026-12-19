import rdflib
from rdflib.compare import isomorphic, to_isomorphic
def load(f,fmt):
    g=rdflib.Graph(); g.parse(f,format=fmt); return g
T=load('corky.ttl','turtle'); X=load('corky.rdf','xml')
print('Turtle triples:',len(T),' RDF/XML triples:',len(X),' isomorphic(Turtle,RDF/XML):',isomorphic(T,X))
for f in ('corky.inline.jsonld','corky.vocab.jsonld','corky.vocabonly.jsonld'):
    J=load(f,'json-ld')
    print(f,'-> triples:',len(J),' isomorphic to Turtle:',isomorphic(T,J))
    for s,p,o in sorted(J): print('   ',s.n3()[:40],p.n3()[:55],o.n3()[:60])
