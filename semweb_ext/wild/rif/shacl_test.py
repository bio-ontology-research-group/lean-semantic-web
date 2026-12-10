import rdflib, pyshacl
from rdflib import Graph
print("pyshacl",pyshacl.__version__ if hasattr(pyshacl,'__version__') else '')
rdflib.NORMALIZE_LITERALS=False
sh="""@prefix ex: <http://example.org/> . @prefix sh: <http://www.w3.org/ns/shacl#> . @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
ex:S a sh:NodeShape ; sh:targetNode ex:s ; sh:property [ sh:path ex:p ; sh:hasValue "1"^^xsd:integer ] .
ex:T a sh:NodeShape ; sh:targetNode ex:s ; sh:property [ sh:path ex:p ; sh:in ("1"^^xsd:integer) ] .
"""
data='@prefix ex: <http://example.org/> . @prefix xsd: <http://www.w3.org/2001/XMLSchema#> . ex:s ex:p "01"^^xsd:integer .'
d=Graph().parse(data=data,format="turtle"); print("data literal:",[o.n3() for o in d.objects()])
s=Graph().parse(data=sh,format="turtle")
c,_,txt=pyshacl.validate(d,shacl_graph=s,inference='none'); print("conforms:",c); print(txt[:600])
