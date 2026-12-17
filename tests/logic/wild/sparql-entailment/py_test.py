import rdflib, owlrl, pyoxigraph
from rdflib import Graph
print("rdflib", rdflib.__version__, "owlrl", owlrl.__version__, "pyoxigraph", pyoxigraph.__version__)
P = """PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> PREFIX ex: <http://example.org/> PREFIX owl: <http://www.w3.org/2002/07/owl#> """
DATA = P.replace("PREFIX","@prefix").replace("> @prefix",">.\n@prefix").rstrip()+" .\n" + 'ex:s ex:p "0100"^^xsd:integer, "100"^^xsd:decimal, "1.0"^^xsd:double, "+1"^^xsd:integer .\n'
def run(name, g, q):
    rows = list(g.query(P+q)); print(f"[{name}] rows={len(rows)}", [tuple(map(str,r)) for r in rows[:4]])
sems = {"RDFS": owlrl.RDFS_Semantics, "RDFS+axioms": owlrl.RDFS_Semantics, "OWLRL": owlrl.OWLRL_Semantics}
for nm, S in sems.items():
    print("==== owlrl", nm)
    g = Graph()
    owlrl.DeductiveClosure(S, axiomatic_triples=(nm!="OWLRL"), datatype_axioms=(nm=="RDFS+axioms")).expand(g)
    print("closure of empty graph: triples =", len(g))
    run("count-bnode-prop", g, "SELECT (COUNT(*) AS ?c) WHERE { [] rdf:type rdf:Property }")
    run("count-bnode-res", g, "SELECT (COUNT(*) AS ?c) WHERE { [] rdf:type rdfs:Resource }")
    g = Graph(); g.parse(data=DATA, format="turtle")
    owlrl.DeductiveClosure(S, axiomatic_triples=(nm!="OWLRL"), datatype_axioms=(nm=="RDFS+axioms")).expand(g)
    run("lits", g, "SELECT ?x WHERE { ex:s ex:p ?x }")
    run("lit-by-value-100", g, "SELECT ?x WHERE { ex:s ex:p 100 }")
    run("count-bnode-obj", g, "SELECT (COUNT(*) AS ?c) WHERE { ex:s ex:p [] }")
# SE-4 rdflib
g = Graph(); g.parse(data="@prefix ex: <http://example.org/> . ex:a ex:p 1 . ex:b ex:p 1 .", format="turtle")
g.update(P+"INSERT { _:x ex:q ?v } WHERE { { SELECT ?v { ?s ex:p ?v } } }")
g.update(P+"INSERT { ex:k ex:r [] } WHERE { ?s ex:p ?v }")
g.update(P+"INSERT { ex:k ex:t [] } WHERE { { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } UNION { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } }")
print("SE4 rdflib:"); [print("  ", t) for t in g if "example.org/p" not in str(t[1])]
# pyoxigraph
s = pyoxigraph.Store()
s.load('@prefix ex: <http://example.org/> . ex:a ex:p 1 . ex:b ex:p 1 .'.encode(), format=pyoxigraph.RdfFormat.TURTLE)
s.update(P+"INSERT { _:x ex:q ?v } WHERE { { SELECT ?v { ?s ex:p ?v } } }")
s.update(P+"INSERT { ex:k ex:r [] } WHERE { ?s ex:p ?v }")
s.update(P+"INSERT { ex:k ex:t [] } WHERE { { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } UNION { SELECT DISTINCT ?v WHERE { ?s ex:p ?v } } }")
print("SE4 oxigraph:"); [print("  ", q.subject, q.predicate, q.object) for q in s if "example.org/p" not in str(q.predicate)]
