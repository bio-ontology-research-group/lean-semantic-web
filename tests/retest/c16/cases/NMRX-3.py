# Closure of a one-triple graph under two OWL 2 RL implementations; which built-in annotation properties are typed owl:AnnotationProperty?
import sys, rdflib
from rdflib import RDF, RDFS, OWL, Graph, URIRef, Literal
props=[RDFS.label,RDFS.comment,RDFS.seeAlso,RDFS.isDefinedBy,OWL.deprecated,OWL.versionInfo,OWL.priorVersion,OWL.backwardCompatibleWith,OWL.incompatibleWith]
def base():
    g=Graph(); g.add((URIRef('http://example.org/a'),RDFS.label,Literal('a'))); return g
tool=sys.argv[1]
g=base()
if tool=='owlrl':
    import owlrl
    owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, axiomatic_triples=True, datatype_axioms=False).expand(g)
    print('owlrl', owlrl.__version__ if hasattr(owlrl,'__version__') else '7.6.2', 'rdflib', rdflib.__version__)
else:
    import reasonable
    r=reasonable.PyReasoner(); r.from_graph(g); out=r.reason(); 
    g=Graph(); [g.add(t) for t in out]
    print('reasonable', '0.4.4', 'closure size', len(g))
for p in props: print(p, (p,RDF.type,OWL.AnnotationProperty) in g)
