import rdflib, pyoxigraph
from rdflib import Graph
P="PREFIX ex: <http://example.org/> "
cases = {
 "A anon []  WHERE 2 distinct sols": "INSERT { ex:k ex:r [] } WHERE { ?s ex:p ?v }",
 "B labelled _:x, 2 distinct sols": "INSERT { ex:k ex:r _:x } WHERE { ?s ex:p ?v }",
 "C anon [], duplicate sols VALUES(1 1)": "INSERT { ex:k ex:r [] } WHERE { VALUES ?v { 1 1 } }",
 "D anon [], subselect project ?v (dup)": "INSERT { ex:k ex:r [] } WHERE { { SELECT ?v { ?s ex:p ?v } } }",
 "E anon [], UNION of 2 identical": "INSERT { ex:k ex:r [] } WHERE { { BIND(1 AS ?v) } UNION { BIND(1 AS ?v) } }",
 "F labelled _:x, subselect (dup)": "INSERT { _:x ex:q ?v } WHERE { { SELECT ?v { ?s ex:p ?v } } }",
 "G anon, dup via SELECT w/o var": "INSERT { ex:k ex:r [] } WHERE { { SELECT * { ?s ex:p ?v } } }",
}
DATA="@prefix ex: <http://example.org/> . ex:a ex:p 1 . ex:b ex:p 1 ."
for n,u in cases.items():
    g=Graph(); g.parse(data=DATA,format="turtle"); g.update(P+u)
    nr=len([1 for t in g if str(t[1])!="http://example.org/p"])
    s=pyoxigraph.Store(); s.load(DATA.encode(),format=pyoxigraph.RdfFormat.TURTLE); s.update(P+u)
    no=len([1 for q in s if "example.org/p" not in str(q.predicate)])
    print(f"{n:45s} rdflib={nr} oxigraph={no}")
