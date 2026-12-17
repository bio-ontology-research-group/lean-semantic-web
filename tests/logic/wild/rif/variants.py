import rdflib, pyoxigraph
from rdflib import Graph
rdflib.NORMALIZE_LITERALS=False
P="PREFIX ex: <http://example.org/> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> "
asks={'ex:a p "1"^^decimal (fact "+1"^^decimal)':'ASK{ex:a ex:p "1"^^xsd:decimal}','ex:a p "+1"^^decimal (same spelling)':'ASK{ex:a ex:p "+1"^^xsd:decimal}','ex:b p "1.0"^^decimal (fact "1"^^integer)':'ASK{ex:b ex:p "1.0"^^xsd:decimal}'}
g=Graph().parse("data2.ttl"); print("rdflib 7.6.0, NORMALIZE_LITERALS=False, stored:",sorted(o.n3() for o in g.objects()))
for k,q in asks.items(): print("  rdflib",k,"->",g.query(P+q).askAnswer)
s=pyoxigraph.Store(); s.load(open("data2.ttl","rb").read(),format=pyoxigraph.RdfFormat.TURTLE); print("pyoxigraph 0.5.14 stored:",sorted(str(q.object) for q in s))
for k,q in asks.items(): print("  oxigraph",k,"->",s.query(P+q))
