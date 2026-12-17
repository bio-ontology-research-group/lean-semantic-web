import rdflib, owlrl
from rdflib import URIRef, Literal, XSD
ERR=URIRef("http://www.daml.org/2002/03/agents/agent-ont#error")
OWL=rdflib.OWL
for f in ("prof1","prof1-control-unqualified"):
    g=rdflib.Graph(); g.parse(f"run/{f}.ttl")
    g.add((Literal("5",datatype=XSD.integer),OWL.differentFrom,Literal("6",datatype=XSD.integer)))  # supplies the dt-diff fact owlrl lacks
    owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False).expand(g)
    print(f, "errors:", [str(o) for _,_,o in g.triples((None,ERR,None))])
