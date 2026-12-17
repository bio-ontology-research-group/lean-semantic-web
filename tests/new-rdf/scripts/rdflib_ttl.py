import sys, rdflib
for f in sys.argv[1:]:
    try:
        g = rdflib.Graph(); g.parse(f, format='turtle')
        print(f.split('/')[-1], "OK", len(g)); [print("   ", l) for l in sorted(g.serialize(format='nt').splitlines()) if l]
    except Exception as e:
        print(f.split('/')[-1], "ERROR", type(e).__name__, str(e).replace("\n"," ")[:200])
