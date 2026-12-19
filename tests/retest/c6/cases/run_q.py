import sys, rdflib
g = rdflib.Graph(); g.parse(sys.argv[1], format="turtle")
print("rdflib", rdflib.__version__, "triples", len(g))
for q in sys.argv[2:]:
    print("##", q)
    r = g.query(open(q).read())
    cols = [str(v) for v in r.vars]
    print(" | ".join(cols))
    for row in r:
        print(" | ".join(str(x).replace("https://schema.org/","schema:") if x is not None else "-" for x in row))
