import rdflib, pyoxigraph as ox
for fmt,f in [('nt','lang/lang.nt'),('turtle','lang/lang.ttl')]:
    g=rdflib.Graph().parse(f,format=fmt); print('rdflib',rdflib.__version__,fmt,'triples',len(g),[ (str(o.language)) for o in g.objects()])
    r=list(g.query('SELECT (COUNT(*) AS ?c) WHERE {?s ?p ?o}'))[0][0]; print('  sparql count',r)
    r=list(g.query('ASK {?s ?p "a"@en}'))[0]; r2=list(g.query('ASK {?s ?p "a"@EN}'))[0];print('  ASK "a"@en',r,'ASK "a"@EN',r2)
    r=list(g.query('SELECT (LANG(?o) AS ?l) WHERE {?s ?p ?o}'));print('  LANG()',[str(x[0]) for x in r])
    s=ox.Store(); s.load(open(f,'rb').read(),format=ox.RdfFormat.N_TRIPLES if fmt=='nt' else ox.RdfFormat.TURTLE)
    print('pyoxigraph',fmt,'triples',len(s),[q.object.language for q in s])
    print('  sparql count',[ list(x)[0].value for x in s.query('SELECT (COUNT(*) AS ?c) WHERE {?s ?p ?o}')])
    print('  LANG()',[x[0].value for x in s.query('SELECT (LANG(?o) AS ?l) WHERE {?s ?p ?o}')])
