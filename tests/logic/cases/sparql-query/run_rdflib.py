import rdflib, sys
cases = [
 ("bnode-in-EXISTS (CG issue 3)", "_:c <http://e/p> <http://e/d> . <http://e/e> <http://e/q> <http://e/b> .",
  "SELECT ?x WHERE { ?x <http://e/p> <http://e/d> FILTER EXISTS { ?x <http://e/q> <http://e/b> } }"),
 ("MINUS flip inside EXISTS (CG issue 4)", "<http://e/d> <http://e/p> <http://e/c> .",
  "SELECT ?x WHERE { ?x <http://e/p> <http://e/c> FILTER EXISTS { ?x <http://e/p> <http://e/c> MINUS { ?x <http://e/p> <http://e/c> } } }"),
 ("BIND rebind inside EXISTS", "<http://e/a> <http://e/p> 2 .",
  "SELECT * WHERE { ?s <http://e/p> ?x FILTER EXISTS { BIND(1 AS ?x) } }"),
 ("Trailing VALUES vs SELECT AS", "<http://e/a> <http://e/p> 2 .",
  "SELECT (1 AS ?x) WHERE { } VALUES ?x { 2 }"),
 ("BINDscope7 (negative syntax test)", "<http://e/s> <http://e/p> 1 . <http://e/s> <http://e/q> 5 .",
  "SELECT * WHERE { { <http://e/s> <http://e/p> ?o . <http://e/s> <http://e/q> ?o1 . } BIND((1+?o) AS ?o1) }"),
 ("doubly nested filter in OPTIONAL", "<http://e/a> <http://e/p> 1 . <http://e/a> <http://e/q> 2 .",
  "SELECT * WHERE { ?s <http://e/p> ?v OPTIONAL { { ?s <http://e/q> ?w FILTER(?v = 1) } } }"),
 ("COUNT over empty, implicit group", "",
  "SELECT (COUNT(*) AS ?c) WHERE { ?s ?p ?o }"),
 ("subquery projection inside EXISTS (errata-query-8)", "<http://e/a> <http://e/p> 1 . <http://e/b> <http://e/r> 1 .",
  "SELECT ?x WHERE { ?x <http://e/p> ?v FILTER EXISTS { SELECT ?w { ?x <http://e/r> ?w } } }"),
]
for name, data, q in cases:
    g = rdflib.Graph(); g.parse(data=data, format="turtle")
    try:
        res = list(g.query(q))
        print(f"{name}: {[tuple(str(t) if t is not None else 'UNBOUND' for t in r) for r in res]}")
    except Exception as e:
        print(f"{name}: ERROR {type(e).__name__}: {str(e)[:150]}")
