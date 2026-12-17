# Which built-in annotation properties does an OWL 2 RL closure of an empty graph type as owl:AnnotationProperty?
import rdflib, owlrl
from rdflib import RDF, RDFS, OWL, Graph
g=Graph()
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, axiomatic_triples=True, datatype_axioms=False).expand(g)
for p in [RDFS.label,RDFS.comment,RDFS.seeAlso,RDFS.isDefinedBy,OWL.deprecated,OWL.versionInfo,OWL.priorVersion,OWL.backwardCompatibleWith,OWL.incompatibleWith]:
    print(p, (p,RDF.type,OWL.AnnotationProperty) in g)
print("owlrl", owlrl.__version__ if hasattr(owlrl,'__version__') else '?', "rdflib", rdflib.__version__)
