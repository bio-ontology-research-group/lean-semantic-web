import rdflib, owlrl
from rdflib import URIRef
ERR=URIRef("http://www.daml.org/2002/03/agents/agent-ont#error")
print("owlrl 7.6.2 / rdflib", rdflib.__version__)
for sem in (owlrl.OWLRL_Semantics, owlrl.RDFS_OWLRL_Semantics):
  for f in ("prof1","prof1-control-unqualified"):
    g=rdflib.Graph(); g.parse(f"run/{f}.ttl")
    owlrl.DeductiveClosure(sem, rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False).expand(g)
    print(sem.__name__, f, "errors:", [str(o) for _,_,o in g.triples((None,ERR,None))])
