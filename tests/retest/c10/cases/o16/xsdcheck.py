import sys, rdflib
from rdflib import Graph, Namespace, XSD, Literal
from rdflib.namespace import XSD as X
g=Graph(); g.parse(sys.argv[1],format='turtle')
DQV=Namespace('http://www.w3.org/ns/dqv#')
for m,dt in g.subject_objects(DQV.expectedDataType):
    local=str(dt).split('#')[-1]
    try:
        getattr(X,local); ok=True
    except AttributeError: ok=False
    print(f'{m.split("/")[-1]} expectedDataType xsd:{local}  known XSD term in rdflib XSD namespace: {ok}')
l=Literal("1500",datatype=XSD.interger); print('literal with xsd:interger: value=',repr(l.value), 'ill-typed? ', l.ill_typed)
