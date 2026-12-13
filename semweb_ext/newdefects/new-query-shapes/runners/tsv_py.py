import sys, rdflib, pyoxigraph as ox, io
ttl, rq = sys.argv[2], sys.argv[3]
data=open(ttl).read(); q=open(rq).read()
if sys.argv[1]=="rdflib":
    g=rdflib.Graph(); g.parse(data=data, format="turtle", publicID="http://example.org/base/")
    res=g.query(q); sys.stdout.buffer.write(res.serialize(format="tsv"))
else:
    s=ox.Store(); s.load(data.encode(), format=ox.RdfFormat.TURTLE, base_iri="http://example.org/base/")
    res=s.query(q); out=io.BytesIO(); res.serialize(out, format=ox.QueryResultsFormat.TSV); sys.stdout.buffer.write(out.getvalue())
