import rdflib, owlrl
from rdflib import URIRef, RDF, Namespace
XSD=Namespace("http://www.w3.org/2001/XMLSchema#")
print("rdflib", rdflib.__version__, "owlrl", owlrl.__version__ if hasattr(owlrl,'__version__') else '')
for sem in (owlrl.RDFS_Semantics, owlrl.OWLRL_Semantics):
    g=rdflib.Graph(); g.parse('dqv-spec-file.ttl'); g.parse('nvx_dqv_metrics.ttl')
    owlrl.DeductiveClosure(sem).expand(g)
    print(sem.__name__, "xsd:boolean rdf:type xsd:anySimpleType inferred:", (XSD.boolean, RDF.type, XSD.anySimpleType) in g)
    errs=[t for t in g.triples((None,URIRef('http://www.w3.org/2005/11/its/rdf#error'),None))]
    print(" errors:", errs[:3])
