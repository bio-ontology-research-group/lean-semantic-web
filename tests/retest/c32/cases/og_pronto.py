import sys, pronto, io, json
o=pronto.Ontology(sys.argv[1])
b=io.BytesIO(); o.dump(b, format="json"); print(json.dumps(json.loads(b.getvalue()),indent=1))
