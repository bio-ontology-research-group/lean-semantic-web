# merge RDF files into one N-Triples file, dropping owl:Ontology headers and owl:imports
import sys
from rdflib import Graph, RDF, OWL
g=Graph()
for f in sys.argv[1:-1]: g.parse(f)
for s in list(g.subjects(RDF.type, OWL.Ontology)):
    for t in list(g.triples((s,None,None))): g.remove(t)
for t in list(g.triples((None,OWL.imports,None))): g.remove(t)
g.serialize(sys.argv[-1],format='nt',encoding='utf-8')
