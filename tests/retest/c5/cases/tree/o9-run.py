import rdflib, owlrl
from rdflib import RDF, URIRef
g = rdflib.Graph(); g.parse("cases/tree/tree-vocab.ttl"); n_vocab = len(g)
g.parse("cases/tree/o9-data.ttl", format="turtle")
owlrl.DeductiveClosure(owlrl.RDFS_Semantics).expand(g)
T = rdflib.Namespace("https://w3id.org/tree#"); EX = rdflib.Namespace("http://example.org/")
print("vocabulary file: domain of tree:remainingItems =", list(g.objects(T.remainingItems, rdflib.RDFS.domain)))
print("vocabulary file: range of tree:zoom =", [str(o) for o in g.objects(T.zoom, rdflib.RDFS.range)])
print("after RDFS entailment, types of ex:rel (a relation, per TREE 8.2.2):", sorted(str(o).replace("https://w3id.org/tree#","tree:") for o in g.objects(EX.rel, RDF.type) if str(o).startswith("https://w3id.org/tree#")))
print("is ex:rel inferred a tree:Node? ", (EX.rel, RDF.type, T.Node) in g)
print("literal 3 (xsd:integer) as value of tree:zoom; range xsd:float is not violated by RDFS (no datatype check)")
