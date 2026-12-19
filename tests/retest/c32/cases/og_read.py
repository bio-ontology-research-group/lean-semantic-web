import sys, json, jsonschema, fastobo, pronto
schema=json.load(open(sys.argv[1]))
f=sys.argv[2]
d=json.load(open(f))
print("== jsonschema 4.26.0 (obographs-schema.json):", end=" ")
try: jsonschema.validate(d,schema); print("VALID")
except Exception as e: print("INVALID:",str(e).splitlines()[0][:200])
print("== obographs-python 0.1.0:")
try:
    import obographs as og
    doc=og.GraphDocument.model_validate(d)
    print("  document context:", getattr(doc,'context',None))
    for g in doc.graphs:
        print("  graph id:", g.id, "| graph context attr:", getattr(g,'context',None))
        print("  nodes:", [n.id for n in g.nodes])
        print("  edges:", [(e.sub,e.pred,e.obj) for e in g.edges])
except Exception as e: print("  ERROR:",type(e).__name__,str(e).replace("\n"," | ")[:300])
print("== fastobo 0.14.2 load_graph:")
try:
    g=fastobo.load_graph(f)
    print("  raw:", [str(c) for c in g.header], )
    c=g.compact_ids()
    print("  compact_ids frames:", [str(fr.id) for fr in c])
    for fr in c:
        print("   ", str(fr).replace("\n"," / "))
except Exception as e: print("  ERROR:",type(e).__name__,str(e).replace("\n"," | ")[:300])
print("== pronto 2.7.4:")
try:
    o=pronto.Ontology(f)
    print("  terms:", sorted(t.id for t in o.terms()), "rels:", sorted(r.id for r in o.relationships()))
    for t in o.terms(): print("   ", t.id, "superclasses:", sorted(s.id for s in t.superclasses(distance=1,with_self=False)))
except Exception as e: print("  ERROR:",type(e).__name__,str(e).replace("\n"," | ")[:300])
