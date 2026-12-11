import sys, os, re
tool, d = sys.argv[1], sys.argv[2]
def ordered(q): return re.search(r'ORDER\s+BY', q, re.I) is not None
def t_rdflib(v):
    from rdflib import BNode, Literal
    if v is None: return "UNBOUND"
    if isinstance(v, BNode): return "_:bnode"
    if isinstance(v, Literal):
        s='"%s"'%v
        if v.language: return s+"@"+v.language
        return s+"^^<%s>"%(v.datatype or "http://www.w3.org/2001/XMLSchema#string")
    return "<%s>"%v
def t_ox(v):
    import pyoxigraph as ox
    if v is None: return "UNBOUND"
    if isinstance(v, ox.BlankNode): return "_:bnode"
    if isinstance(v, ox.Literal):
        s='"%s"'%v.value
        if v.language: return s+"@"+v.language
        return s+"^^<%s>"%v.datatype.value
    return "<%s>"%v.value
for f in sorted(x for x in os.listdir(d) if x.endswith(".rq") or x.endswith(".ru")):
    b=os.path.join(d,f[:-3]); q=open(os.path.join(d,f)).read(); data=open(b+".ttl").read() if os.path.exists(b+".ttl") else ""
    srt = (lambda l: l) if ordered(q) else sorted
    try:
        if tool=="rdflib":
            import rdflib
            g=rdflib.Graph(); g.parse(data=data, format="turtle", publicID="http://example.org/base/")
            if f.endswith(".ru"):
                g.update(q); print("%s: UPDATE OK, triples now %d"%(f,len(g))); continue
            r=g.query(q)
            if r.type=="SELECT":
                rows=srt([" ".join("%s=%s"%(v,t_rdflib(row[i])) for i,v in enumerate(r.vars)) for row in r])
                print("%s: rows(%d)=%s"%(f,len(rows),rows))
            elif r.type=="ASK": print("%s: ASK=%s"%(f,"true" if r.askAnswer else "false"))
            else:
                ts=sorted("%s %s %s"%tuple(t_rdflib(x) for x in tr) for tr in r)
                print("%s: triples(%d)=%s"%(f,len(ts),ts))
        else:
            import pyoxigraph as ox
            s=ox.Store()
            if data: s.load(data.encode(), ox.RdfFormat.TURTLE, base_iri="http://example.org/base/")
            if f.endswith(".ru"):
                s.update(q); print("%s: UPDATE OK, triples now %d"%(f,len(s))); continue
            r=s.query(q)
            if isinstance(r, ox.QuerySolutions):
                vs=[v.value for v in r.variables]
                rows=srt([" ".join("%s=%s"%(v,t_ox(sol[v])) for v in vs) for sol in r])
                print("%s: rows(%d)=%s"%(f,len(rows),rows))
            elif isinstance(r, ox.QueryBoolean): print("%s: ASK=%s"%(f,"true" if bool(r) else "false"))
            else:
                ts=sorted("%s %s %s"%(t_ox(tr.subject),t_ox(tr.predicate),t_ox(tr.object)) for tr in r)
                print("%s: triples(%d)=%s"%(f,len(ts),ts))
    except Exception as e:
        print("%s: ERROR %s: %s"%(f,type(e).__name__,str(e).replace("\n"," ")[:200]))
