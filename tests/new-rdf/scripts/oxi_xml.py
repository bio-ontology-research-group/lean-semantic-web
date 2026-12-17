import sys, pyoxigraph as ox
for f in sys.argv[1:]:
    try:
        qs = sorted(str(q) for q in ox.parse(open(f,'rb').read(), format=ox.RdfFormat.RDF_XML))
        print(f.split('/')[-1], "OK", len(qs)); [print("   ", q) for q in qs]
    except Exception as e:
        print(f.split('/')[-1], "ERROR", type(e).__name__, str(e).replace("\n"," ")[:200])
