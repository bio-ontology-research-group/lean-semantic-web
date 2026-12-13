import sys, fastobo, pronto
f=sys.argv[1]
try:
    d=fastobo.load(f); print("fastobo OK: frames=",len(d), "header=",[str(c) for c in d.header][:6])
except Exception as e: print("fastobo ERROR:",type(e).__name__, str(e).replace("\n"," | ")[:300])
try:
    o=pronto.Ontology(f); print("pronto OK: terms=",sorted(t.id for t in o.terms()), "rels=",sorted(r.id for r in o.relationships()))
except Exception as e: print("pronto ERROR:",type(e).__name__, str(e).replace("\n"," | ")[:300])
