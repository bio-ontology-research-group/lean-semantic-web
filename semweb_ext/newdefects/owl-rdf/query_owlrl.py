# usage: python -I query_owlrl.py file.ttl "s p o" ... : runs OWLRL_Extension and reports whether each triple (prefixed names) is derived
import sys, rdflib, owlrl
from owlrl.Namespaces import ERRNS
g = rdflib.Graph(); g.parse(sys.argv[1])
owlrl.DeductiveClosure(owlrl.OWLRL_Extension, axiomatic_triples=False, datatype_axioms=False).expand(g)
ns = {"ex": "http://example.org/", "owl": str(rdflib.OWL), "rdfs": str(rdflib.RDFS), "rdf": str(rdflib.RDF)}
def r(t):
    p, l = t.split(":", 1); return rdflib.URIRef(ns[p] + l)
print("errors:", [str(o)[:200] for o in g.objects(None, ERRNS.error)])
for q in sys.argv[2:]:
    s, p, o = map(r, q.split())
    print(f"{q}: {(s, p, o) in g}")
