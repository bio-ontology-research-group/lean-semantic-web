import sys, rdflib, owlrl
from rdflib import URIRef
A=URIRef("http://example.org/o16#a"); B=URIRef("http://example.org/o16#b"); Q=URIRef("http://example.org/o16#q")
g=rdflib.Graph(); g.parse(sys.argv[1])
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False).expand(g)
print("owlrl", owlrl.__version__, ": :a :q :b derived?", (A,Q,B) in g)
import reasonable
g=rdflib.Graph(); g.parse(sys.argv[1]); r=reasonable.PyReasoner(); r.from_graph(g)
out=[(str(s),str(p),str(o)) for s,p,o in r.reason()]
print("reasonable 0.4.4: :a :q :b derived?", (str(A),str(Q),str(B)) in out)
