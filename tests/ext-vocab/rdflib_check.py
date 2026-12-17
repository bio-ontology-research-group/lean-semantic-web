import sys, rdflib, logging, warnings
logging.basicConfig(level=logging.WARNING, format="log %(levelname)s: %(message)s")
from rdflib import Dataset, Graph, Literal
f=sys.argv[1]
fmt='trig' if f.endswith('.trig') else 'turtle'
try:
    g=Dataset() if fmt=='trig' else Graph()
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        g.parse(f, format=fmt)
    n=len(g) if fmt=='turtle' else sum(1 for _ in g.quads())
    ill=[str(o) for s,p,o in (g.triples((None,None,None)) if fmt=='turtle' else ((q[0],q[1],q[2]) for q in g.quads())) if isinstance(o,Literal) and o.ill_typed]
    print(f"rdflib {rdflib.__version__}: OK triples={n} ill_typed={ill}")
    for x in w: print("warning:", str(x.message)[:200])
except Exception as e:
    print(f"rdflib {rdflib.__version__}: FAIL {type(e).__name__}: {str(e).splitlines()[0][:300] if str(e) else ''}")
