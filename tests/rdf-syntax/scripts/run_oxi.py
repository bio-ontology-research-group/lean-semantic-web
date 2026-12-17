import sys, pyoxigraph as ox
fmt = {"nt": ox.RdfFormat.N_TRIPLES, "nq": ox.RdfFormat.N_QUADS, "ttl": ox.RdfFormat.TURTLE}[sys.argv[1]]
for f in sys.argv[2:]:
    try:
        qs = list(ox.parse(open(f, 'rb').read(), format=fmt))
        print(f.split('/')[-1], "OK", len(qs)); [print("   ", str(q).replace("_:", "_:") ) for q in sorted(map(str, qs))]
    except Exception as e:
        print(f.split('/')[-1], "ERROR", type(e).__name__, str(e).replace("\n", " ")[:150])
