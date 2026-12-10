import sys, rdflib, owlrl
from rdflib import URIRef, RDF, BNode
OWL=rdflib.OWL
def run(path, sem):
    g=rdflib.Graph(); g.parse(path)
    owlrl.DeductiveClosure(sem, rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False).expand(g)
    return g
for sem_name in ("OWLRL_Semantics","RDFS_OWLRL_Semantics"):
    sem=getattr(owlrl,sem_name)
    print("##", sem_name, "owlrl", owlrl.__version__ if hasattr(owlrl,'__version__') else '')
    for f in ("prof1","prof1-control-unqualified"):
        g=run(f"run/{f}.ttl",sem)
        errs=[t for t in g.triples((None,URIRef("http://www.w3.org/2002/07/owl#Nothing"),None))]
        # owlrl reports inconsistency by adding triples w/ rdfs:comment / DatatypeInconsistency etc.
        bad=[t for t in g if 'inconsisten' in str(t).lower() or 'error' in str(t).lower() or 'illegal' in str(t).lower()]
        sa=[t for t in g.triples((None,OWL.sameAs,None)) if str(t[0]).startswith('"') or isinstance(t[0],rdflib.Literal)]
        print(f, "triples",len(g),"inconsistency/err triples:",len(bad), "literal sameAs:", len(sa))
        for t in bad[:3]: print("  ",t)
        # also: is :a a :B?
        print("  a rdf:type :B ?", (URIRef("http://example.org/prof1#a"),RDF.type,URIRef("http://example.org/prof1#B")) in g)
    g=run(sys.argv[1],sem)
    D=URIRef("http://example.org/prof2#D"); a=URIRef("http://example.org/prof2#a")
    print("prof2: :a a :D ?", (a,RDF.type,D) in g)
    print("prof2 sameAs triples:", [ (str(s),str(o)) for s,_,o in g.triples((None,OWL.sameAs,None)) if s!=o][:6])
print("#### detail")
for f in ("prof1","prof1-control-unqualified"):
    g=rdflib.Graph(); g.parse(f"run/{f}.ttl")
    cl=owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, rdfs_closure=False, axiomatic_triples=False, datatype_axioms=False)
    cl.expand(g)
    print(f,"error_messages:",getattr(cl,'error_messages',None))
    print(" literal sameAs:",[(str(s),str(o)) for s,_,o in g.triples((None,OWL.sameAs,None)) if isinstance(s,rdflib.Literal) and s!=o])
