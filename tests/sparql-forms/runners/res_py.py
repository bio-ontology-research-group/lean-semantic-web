import sys, os
tool, d = sys.argv[1], sys.argv[2]
def t_rdflib(v):
    from rdflib import BNode, Literal
    if v is None: return "UNBOUND"
    if isinstance(v, BNode): return "_:b"
    if isinstance(v, Literal):
        s='"%s"'%v
        if v.language: return s+"@"+v.language
        return s+"^^<%s>"%(v.datatype or "http://www.w3.org/2001/XMLSchema#string")
    return "<%s>"%v
def t_ox(v):
    import pyoxigraph as ox
    if v is None: return "UNBOUND"
    if isinstance(v, ox.BlankNode): return "_:b"
    if isinstance(v, ox.Literal):
        s='"%s"'%v.value
        if v.language: return s+"@"+v.language
        return s+"^^<%s>"%v.datatype.value
    return "<%s>"%v.value
ext = {".srx":("xml","XML"), ".srj":("json","JSON"), ".csv":("csv","CSV"), ".tsv":("tsv","TSV")}
for f in sorted(os.listdir(d)):
    e = os.path.splitext(f)[1]
    if e not in ext: continue
    p = os.path.join(d,f)
    try:
        if tool=="rdflib":
            from rdflib.query import Result
            with open(p,"rb") as fh: r = Result.parse(fh, format=ext[e][0])
            if r.type=="ASK": out="BOOLEAN=%s"%r.askAnswer
            else: out="vars=%s rows=%s"%([str(v) for v in r.vars], [" ".join("%s=%s"%(v,t_rdflib(row[i])) for i,v in enumerate(r.vars)) for row in r])
        else:
            import pyoxigraph as ox
            with open(p,"rb") as fh: r = ox.parse_query_results(fh.read(), getattr(ox.QueryResultsFormat, ext[e][1]))
            if isinstance(r, ox.QueryBoolean): out="BOOLEAN=%s"%bool(r)
            else:
                vs=[v.value for v in r.variables]
                out="vars=%s rows=%s"%(vs, [" ".join("%s=%s"%(v,t_ox(s[v])) for v in vs) for s in r])
    except Exception as ex:
        out="ERROR %s: %s"%(type(ex).__name__, str(ex).replace("\n"," ")[:160])
    print("%s: %s"%(f,out))
