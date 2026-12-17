from rdflib import Graph
P="PREFIX ex: <http://example.org/> "
g=Graph(); g.parse(data="@prefix ex: <http://example.org/> . ex:a ex:p 1 . ex:b ex:p 1 .", format="turtle")
for q in ["SELECT ?v { ?s ex:p ?v }", "SELECT ?v { { SELECT ?v { ?s ex:p ?v } } }", "SELECT ?v { { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } UNION { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } }","SELECT ?v { ?s ex:p ?v . ?s ex:p ?v2}"]:
    print(len(list(g.query(P+q))), q)
