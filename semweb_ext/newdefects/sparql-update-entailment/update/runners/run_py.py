# usage: run_py.py <rdflib|oxigraph> <data.trig|-> <update.ru>
import sys
tool, data, upd = sys.argv[1:4]
u = open(upd).read()
if tool == "rdflib":
    import rdflib
    ds = rdflib.Dataset()
    if data != "-": ds.parse(data, format="trig")
    try: ds.update(u)
    except Exception as e: print("ERROR", type(e).__name__, str(e).replace("\n"," ")[:200])
    q = sorted(("DEFAULT" if str(c) == str(ds.default_context.identifier) else "<%s>" % c, s.n3(), p.n3(), o.n3()) for s,p,o,c in ds.quads((None,None,None,None)))
    for x in q: print("  "+" ".join(x))
    print("GRAPHS", sorted("<%s>" % g.identifier for g in ds.graphs() if g.identifier != ds.default_context.identifier))
else:
    import pyoxigraph as ox
    st = ox.Store()
    if data != "-": st.load(path=data, format=ox.RdfFormat.TRIG)
    try: st.update(u)
    except Exception as e: print("ERROR", type(e).__name__, str(e).replace("\n"," ")[:200])
    q = sorted(("DEFAULT" if isinstance(x.graph_name, ox.DefaultGraph) else str(x.graph_name), str(x.subject), str(x.predicate), str(x.object)) for x in st)
    for x in q: print("  "+" ".join(x))
    print("GRAPHS", sorted(str(g) for g in st.named_graphs()))
