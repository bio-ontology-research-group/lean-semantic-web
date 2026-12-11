import sys, rdflib
for f in sys.argv[1:]:
    n = f.rsplit('/',1)[-1]
    try:
        g = rdflib.Graph(); g.parse(f, format='xml', publicID='http://base.example/doc')
        print(n, 'OK', len(g))
        for l in sorted(t.n3() if hasattr(t,'n3') else str(t) for t in []): pass
        for s,p,o in sorted(g, key=str):
            print('   ', s.n3() if not isinstance(s, rdflib.BNode) else '_:b', p.n3(), o.n3() if not isinstance(o, rdflib.BNode) else '_:b')
    except Exception as e:
        print(n, 'ERROR', type(e).__name__, str(e).replace('\n',' ')[:200])
