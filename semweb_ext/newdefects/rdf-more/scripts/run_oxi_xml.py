import sys, pyoxigraph as ox
for f in sys.argv[1:]:
    n = f.rsplit('/',1)[-1]
    try:
        ts = list(ox.parse(path=f, format=ox.RdfFormat.RDF_XML, base_iri='http://base.example/doc'))
        print(n, 'OK', len(ts))
        for t in sorted(str(x) for x in ts): print('   ', t)
    except Exception as e:
        print(n, 'ERROR', type(e).__name__, str(e).replace('\n',' ')[:200])
