import sys,fastobo,pronto
for f in sys.argv[1:]:
    doc=fastobo.load(f)
    print(f,"fastobo header:",[str(c) for c in doc.header if 'treat' in str(c)])
    o=pronto.Ontology(f)
    for t in o.terms(): print(f,"pronto",t.id,"superclasses:",[s.id for s in t.superclasses(distance=1,with_self=False)])
