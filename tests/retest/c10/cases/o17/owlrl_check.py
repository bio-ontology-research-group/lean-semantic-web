import sys,rdflib,owlrl
from rdflib import URIRef,RDF,OWL,RDFS,Namespace
for f in sys.argv[1:]:
    g=rdflib.Graph(); g.parse(f,format='turtle')
    owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
    ex=Namespace('http://example.org/'); D=Namespace('http://www.w3.org/ns/dqv#')
    print(f)
    print('  :onLanguage a owl:DatatypeProperty ?', (ex.onLanguage,RDF.type,OWL.DatatypeProperty) in g)
    print('  :onLanguage a owl:Class (punned)   ?', (ex.onLanguage,RDF.type,OWL.Class) in g)
    print('  dqv:Measurement a owl:Class        ?', (D.Measurement,RDF.type,OWL.Class) in g)
    print('  dqv:Measurement a rdfs:Class       ?', (D.Measurement,RDF.type,RDFS.Class) in g)
    print('  owl:DataProperty a rdfs:Class      ?', (URIRef('http://www.w3.org/2002/07/owl#DataProperty'),RDF.type,RDFS.Class) in g)
    print('  :mTwo a dqv:QualityMeasurement     ?', (ex.mTwo,RDF.type,D.QualityMeasurement) in g)
