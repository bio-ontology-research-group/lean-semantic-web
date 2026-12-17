import sys, rdflib, owlrl
g = rdflib.Graph().parse(sys.argv[1], format="turtle")
owlrl.DeductiveClosure(owlrl.RDFS_Semantics, axiomatic_triples=True, datatype_axioms=True).expand(g)
XSD=rdflib.XSD.string
print("owlrl 7.6.2 RDFS closure: triples whose object is xsd:string and predicate rdf:type")
for s,p,o in sorted(g.triples((None, rdflib.RDF.type, XSD))): print("  ", s.n3(), "rdf:type xsd:string", "| subject is a", type(s).__name__)
print("blank-node subjects with rdf:type xsd:string:", sum(1 for s,p,o in g.triples((None, rdflib.RDF.type, XSD)) if isinstance(s, rdflib.BNode)))
