import sys, csv, rdflib, owlrl, importlib.metadata as m
from owlrl import DeductiveClosure, RDFS_Semantics, RDFS_OWLRL_Semantics
D = sys.argv[1]
PFX = """PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> """
cfgs = {"rdfs": dict(rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False),
        "rdfs+axioms": dict(rdfs_closure=False, axiomatic_triples=True, datatype_axioms=False),
        "rdfs+axioms+dtaxioms": dict(rdfs_closure=False, axiomatic_triples=True, datatype_axioms=True),
        "rdfs_closure+all": dict(rdfs_closure=True, axiomatic_triples=True, datatype_axioms=True)}
print("rdflib", rdflib.__version__, "owlrl", m.version("owlrl"))
rows = list(csv.DictReader(open(D+"/probes.tsv"), delimiter="\t"))
for name, kw in cfgs.items():
    out = []
    for r in rows:
        g = rdflib.Graph(); g.parse(f"{D}/{r['data']}.ttl")
        DeductiveClosure(RDFS_Semantics, **kw).expand(g)
        try: a = g.query(PFX + r["ask"]).askAnswer
        except Exception as e: a = "ERR " + type(e).__name__
        out.append(f"{r['id']}={a}")
    print(name, "|", " ".join(out))
