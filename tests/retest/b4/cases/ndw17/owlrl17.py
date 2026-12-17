import sys, rdflib, owlrl
g=rdflib.Graph(); g.parse("vocab-cube.ttl"); g.parse("data.ttl")
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
print("owlrl 7.6.2 / rdflib", rdflib.__version__)
print("--- rdfs:subClassOf qb:Attachable (after OWL RL closure) ---")
for r in g.query(open("sub.rq").read()): print(r[0])
print("--- ?x a qb:Attachable ---")
for r in g.query(open("q.rq").read()): print(r[0])
