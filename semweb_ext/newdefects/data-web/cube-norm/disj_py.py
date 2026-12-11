import sys, rdflib, owlrl
d=sys.argv[1]
h=rdflib.Graph(); h.parse(d+"/dimmeasure.ttl"); h.parse(d+"/vocab-cube.ttl")
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(h)
errs=[str(o) for s,p,o in h if str(p)=="http://www.daml.org/2002/03/agents/agent-ont#error" or "error" in str(p).lower()]
print("owlrl 7.6.2 OWLRL_Semantics on file+data, error triples:", len(errs)); [print(" ",e[:200]) for e in errs]
