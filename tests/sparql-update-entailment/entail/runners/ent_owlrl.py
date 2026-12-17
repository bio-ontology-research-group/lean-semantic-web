import rdflib, owlrl
from rdflib import Graph
P="PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> "
for name, sem in [("RDFS_Semantics", owlrl.RDFS_Semantics)]:
    for ax in (True, False):
        g = Graph()
        owlrl.DeductiveClosure(sem, axiomatic_triples=ax, datatype_axioms=False).expand(g)
        print("====", "owlrl", owlrl.__version__ if hasattr(owlrl,'__version__') else '', name, "axiomatic_triples=%s"%ax, "empty graph; triples after closure:", len(g))
        for nm,q in [("O4 ?x a rdf:Property", "SELECT ?x WHERE { ?x rdf:type rdf:Property }"), ("O5 rdf:type rdf:type ?o","SELECT ?o WHERE { rdf:type rdf:type ?o }")]:
            rows = sorted(str(r[0]).replace("http://www.w3.org/1999/02/22-rdf-syntax-ns#","rdf:").replace("http://www.w3.org/2000/01/rdf-schema#","rdfs:") for r in g.query(P+q))
            print("[%s] rows=%d"%(nm,len(rows)))
            for r in rows: print("   ", r)
