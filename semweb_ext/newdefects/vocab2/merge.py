import sys, rdflib
from rdflib.namespace import OWL, RDF
out=sys.argv[1]; g=rdflib.Graph()
for f in sys.argv[2:]:
    fmt = 'xml' if f.endswith('.owl') or f.endswith('.rdf') else 'turtle'
    g.parse(f, format=fmt)
for s,o in list(g.subject_objects(OWL.imports)): g.remove((s,OWL.imports,o))
for s in list(g.subjects(RDF.type, OWL.Ontology)): g.remove((s,RDF.type,OWL.Ontology))
g.add((rdflib.URIRef('urn:merged-input'),RDF.type,OWL.Ontology))
g.serialize(out, format='turtle')
print(out, len(g), 'triples')
