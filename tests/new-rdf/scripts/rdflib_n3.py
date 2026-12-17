import sys, rdflib
for f in sys.argv[1:]:
    try:
        g = rdflib.Graph(); g.parse(f, format='n3')
        print(f.split('/')[-1], "OK", len(g)); [print("   ", t) for t in sorted(g)]
    except Exception as e:
        print(f.split('/')[-1], "ERROR", type(e).__name__, str(e).replace("\n"," ")[:200])
