import sys, rdflib
print("rdflib", rdflib.__version__)
for q in sys.argv[1:]:
    ds = rdflib.Dataset()
    ds.default_context.parse(data='@prefix : <http://example.org/> . :s :p 1 .', format='turtle')
    try:
        r = ds.query(open(q).read())
        print(q.split('/')[-1], "Dataset rows:", [tuple(str(x) for x in row) for row in r])
    except Exception as e:
        print(q.split('/')[-1], "Dataset ERROR", type(e).__name__, str(e)[:150])
