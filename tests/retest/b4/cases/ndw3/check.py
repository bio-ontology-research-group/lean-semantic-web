import sys, rdflib, owlrl
from rdflib import URIRef, RDF, OWL
LDP="http://www.w3.org/ns/ldp#"; EX="http://example.org/"
g=rdflib.Graph(); g.parse(sys.argv[1])
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
E_=URIRef(LDP+"PreferEmptyContainer"); M=URIRef(LDP+"PreferMinimalContainer")
print("owlrl", owlrl.__version__ if hasattr(owlrl,'__version__') else '', "rdflib", rdflib.__version__)
print("Empty owl:sameAs Minimal :", (E_,OWL.sameAs,M) in g or (M,OWL.sameAs,E_) in g)
print("Empty rdf:type ex:Preference (marker typed on Minimal):", (E_,RDF.type,URIRef(EX+"Preference")) in g)
print("ex:s ldp:PreferEmptyContainer ex:o (property use of the other name):", (URIRef(EX+"s"),E_,URIRef(EX+"o")) in g)
print("Empty rdf:type rdf:Property:", (E_,RDF.type,RDF.Property) in g, "; Minimal rdf:type rdf:Property:", (M,RDF.type,RDF.Property) in g)
print("Empty rdfs:subPropertyOf Minimal:", (E_,rdflib.RDFS.subPropertyOf,M) in g)
