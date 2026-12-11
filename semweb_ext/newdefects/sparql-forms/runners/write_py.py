import sys, os
tool, ttl, rq, fmt = sys.argv[1:5]
data = open(ttl).read(); q = open(rq).read()
if tool == "rdflib":
    import rdflib
    g = rdflib.Graph(); g.parse(data=data, format="turtle")
    r = g.query(q)
    try:
        sys.stdout.buffer.write(r.serialize(format=fmt))
    except Exception as e:
        print("ERROR", type(e).__name__, str(e)[:200])
else:
    import pyoxigraph as ox
    s = ox.Store()
    if data.strip(): s.load(data.encode(), ox.RdfFormat.TURTLE)
    r = s.query(q)
    sys.stdout.buffer.write(r.serialize(format=getattr(ox.QueryResultsFormat, fmt.upper())))
