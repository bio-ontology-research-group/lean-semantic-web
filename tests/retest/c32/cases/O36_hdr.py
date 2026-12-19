import sys, fastobo, pronto
f=sys.argv[1]
d=fastobo.load(f)
for c in d.header: print("fastobo header clause:", repr(str(c)))
o=pronto.Ontology(f)
m=o.metadata
print("pronto format_version:",repr(m.format_version),"ontology:",repr(m.ontology),"remarks:",m.remarks,"default_namespace:",repr(m.default_namespace))
