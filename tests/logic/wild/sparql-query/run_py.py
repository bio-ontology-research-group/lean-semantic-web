import sys, glob, os
eng = sys.argv[1]
for q in sorted(glob.glob("cases/*.rq")):
    b = q[:-3]; name=os.path.basename(b)
    data=open(b+".ttl").read(); query=open(q).read()
    try:
        if eng=="rdflib":
            import rdflib
            g=rdflib.Graph(); g.parse(data=data,format="turtle")
            r=g.query(query)
            rows=sorted(tuple("UNBOUND" if t is None else (("_:bnode" if isinstance(t,rdflib.BNode) else str(t))) for t in row) for row in r)
            out=f"vars={[str(v) for v in r.vars]} rows={rows}"
        else:
            import pyoxigraph as ox
            s=ox.Store(); s.load(data.encode(),format=ox.RdfFormat.TURTLE)
            r=s.query(query)
            vs=[v.value for v in r.variables]
            rows=sorted(tuple("UNBOUND" if row[v] is None else ("_:bnode" if isinstance(row[v],ox.BlankNode) else str(row[v])) for v in r.variables) for row in r)
            out=f"vars={vs} rows={rows}"
    except Exception as e:
        out=f"ERROR {type(e).__name__}: {str(e)[:150]}"
    print(f"{name}: {out}")
