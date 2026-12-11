import sys, rdflib, owlrl
d=sys.argv[1]
ic3=open(d+"/ic3.rq").read(); p1=open(d+"/phase1.ru").read()
g=rdflib.Graph(); g.parse(d+"/untyped_dsd.ttl"); g.update(p1)
print("rdflib 7.6.0 Phase1 then IC-3:", bool(g.query(ic3).askAnswer))
h=rdflib.Graph(); h.parse(d+"/untyped_dsd.ttl"); h.parse(d+"/vocab-cube.ttl")
owlrl.DeductiveClosure(owlrl.RDFS_Semantics).expand(h)
print("owlrl 7.6.2 RDFS_Semantics closure then IC-3:", bool(h.query(ic3).askAnswer))
