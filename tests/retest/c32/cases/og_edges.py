import sys, fastobo, pronto
f=sys.argv[1]
g=fastobo.load_graph(f)
print("fastobo load_graph frames (OBO text):")
for fr in g: print("  ", str(fr).replace("\n"," / "))
o=pronto.Ontology(f)
for t in o.terms():
    print("pronto", t.id, "is_a:", sorted(s.id for s in t.superclasses(distance=1,with_self=False)), "relationships:", {r.id:[x.id for x in v] for r,v in t.relationships.items()})
print("pronto relationships:", [r.id for r in o.relationships()])
