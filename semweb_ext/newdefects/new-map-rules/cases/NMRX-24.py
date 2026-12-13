import rdflib
g=rdflib.Graph(); g.parse("$DATA/newdefects/new-map-rules/dl/prov-o.ttl",format="turtle")
P="http://www.w3.org/ns/prov#"
for t in ["generatedAtTime","wasGeneratedAtTime","hadRevision","wasRevisionOf","has_provenance"]:
    print(t,"as subject:",any(True for _ in g.triples((rdflib.URIRef(P+t),None,None))))
