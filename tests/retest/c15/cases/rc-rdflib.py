import sys, rdflib
for f in sys.argv[1:]:
    g=rdflib.Graph().parse(f,format='json-ld')
    print('rdflib',rdflib.__version__,f)
    for s,p,o in g:
        if 'survey' in str(s): print('  ',p.n3() if hasattr(p,'n3') else p, o.n3())
