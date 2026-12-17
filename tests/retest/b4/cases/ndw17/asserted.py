# no reasoning: is qb:MeasureProperty (transitively) declared a subclass of qb:Attachable in the published vocabulary?
import pyoxigraph as ox, rdflib
Q = """PREFIX qb: <http://purl.org/linked-data/cube#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>
SELECT ?c WHERE { ?c rdfs:subClassOf+ qb:Attachable } ORDER BY ?c"""
Q2 = """PREFIX qb: <http://purl.org/linked-data/cube#> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>
ASK { qb:MeasureProperty rdfs:subClassOf+ qb:Attachable }"""
s = ox.Store(); s.load(path="vocab-cube.ttl", format=ox.RdfFormat.TURTLE)
print("pyoxigraph", getattr(ox,'__version__','0.5.14'), "- subclasses of qb:Attachable declared in the vocabulary:")
for r in s.query(Q): print("  ", r["c"].value)
print("pyoxigraph ASK { qb:MeasureProperty rdfs:subClassOf+ qb:Attachable } =", s.query(Q2))
g = rdflib.Graph(); g.parse("vocab-cube.ttl")
print("rdflib", rdflib.__version__, "- subclasses of qb:Attachable declared in the vocabulary:")
for r in g.query(Q): print("  ", r[0])
print("rdflib ASK { qb:MeasureProperty rdfs:subClassOf+ qb:Attachable } =", g.query(Q2).askAnswer)
