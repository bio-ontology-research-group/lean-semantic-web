import sys, rdflib
fmt = sys.argv[1]; 
for f in sys.argv[2:]:
    try:
        g = rdflib.Graph(); g.parse(f, format=fmt)
        # bnodes shown as _:b for stable output
        lines = sorted((" ".join(x.n3() if not isinstance(x, rdflib.BNode) else "_:b" for x in t)) for t in g)
        print(f.split('/')[-1], "OK", len(g)); [print("   ", l) for l in lines]
    except Exception as e:
        print(f.split('/')[-1], "ERROR", type(e).__name__, str(e).replace("\n", " ")[:150])
