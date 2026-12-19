import sys, fastobo, pronto, io
f=sys.argv[1]
d=fastobo.load(f)
print("fastobo header after load:", [str(c) for c in d.header])
print("--- fastobo dumps (header):"); print(str(d).split("\n\n")[0])
o=pronto.Ontology(f)
print("--- pronto metadata.owl_axioms:", getattr(o.metadata,'owl_axioms',None))
b=io.BytesIO(); o.dump(b, format="obo"); print("--- pronto dump (header):"); print(b.getvalue().decode().split("\n\n")[0])
