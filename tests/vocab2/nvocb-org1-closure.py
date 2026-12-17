# Run: python -I nvocb-org1-closure.py <org.ttl> <data.ttl>
# (1) the GLD ORG Validation Suite's own inference closure (domain/range/subclass SPARQL UPDATEs), via rdflib
# (2) OWL-RL closure via owlrl
import sys, rdflib, owlrl
from rdflib.namespace import RDF
ORG='http://www.w3.org/ns/org#'
def load():
    g=rdflib.Graph(); g.parse(sys.argv[1],format='turtle'); g.parse(sys.argv[2],format='turtle'); return g
def report(tag,g):
    for u in ('http://example.com/sample1#unit1','http://example.com/sample1#unit2','http://example.com/sample1#org1','http://example.org/comms','http://example.org/mediaTeam','http://example.org/cabinetOffice'):
        t=sorted(str(o).replace(ORG,'org:') for o in g.objects(rdflib.URIRef(u),RDF.type) if str(o).startswith(ORG))
        if t: print(tag,u.split('/')[-1],t)
g=load()
for q in ["INSERT { ?x ?p ?y } WHERE { ?sp rdfs:subPropertyOf+ ?p . ?x ?sp ?y }",
          "INSERT { ?i a ?c } WHERE { ?p rdfs:domain ?c . ?i ?p ?x }",
          "INSERT { ?i a ?c } WHERE { ?p rdfs:range ?c . ?x ?p ?i }",
          "INSERT { ?i a ?c } WHERE { ?sc rdfs:subClassOf+ ?c . ?i a ?sc }"]:
    g.update(q)
report('GLD-closure',g)
g2=load(); owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g2); report('owlrl',g2)
