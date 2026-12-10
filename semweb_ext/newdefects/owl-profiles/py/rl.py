import sys, rdflib, owlrl
from rdflib import URIRef, RDF, OWL, Literal
def owlrl_close(path):
    g=rdflib.Graph(); g.parse(path)
    cl=owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False)
    cl.expand(g)
    return g, getattr(cl,'error_messages',None)
def reasonable_close(path):
    import reasonable
    g=rdflib.Graph(); g.parse(path)
    r=reasonable.PyReasoner(); r.from_graph(g)
    return list(r.reason())
which=sys.argv[1]; path=sys.argv[2]
print("owlrl", owlrl.__version__ if hasattr(owlrl,'__version__') else '?', "rdflib", rdflib.__version__)
if which=="o9":
    g,err=owlrl_close(path)
    print("owlrl AnnotationProperty-typed:", sorted(str(s) for s in g.subjects(RDF.type,OWL.AnnotationProperty)))
    try:
        out=reasonable_close(path)
        print("reasonable AnnotationProperty-typed:", sorted(str(s) for s,p,o in out if p==RDF.type and o==OWL.AnnotationProperty))
    except BaseException as e: print("reasonable exception", repr(e)[:300])
elif which=="o10":
    g,err=owlrl_close(path)
    print("owlrl error_messages:", err)
    try:
        out=reasonable_close(path); print("reasonable ok, triples:", len(out))
        print("reasonable ill-typed literal typed:", [ (str(s),str(o)) for s,p,o in out if p==RDF.type and 'integer' in str(o) or 'dateTime' in str(o)][:8])
    except BaseException as e: print("reasonable exception:", repr(e)[:300])
elif which=="o11":
    Q=URIRef("http://example.org/o11#q"); P=URIRef("http://example.org/o11#p")
    g,err=owlrl_close(path)
    print("owlrl: q-edges:", sorted((str(s)[-1],str(o)[-1]) for s,o in g.subject_objects(Q)), "errors:", err)
    try:
        out=reasonable_close(path)
        print("reasonable: q-edges:", sorted((str(s)[-1],str(o)[-1]) for s,p,o in out if str(p)==str(Q)))
        print("reasonable: p-edges:", sorted((str(s)[-1],str(o)[-1]) for s,p,o in out if str(p)==str(P)))
    except BaseException as e: print("reasonable exception:", repr(e)[:300])
