# fact ex:s ex:p "01"^^xsd:integer ; rules written as SPARQL CONSTRUCT / ASK asking for "1"^^xsd:integer
import rdflib, pyoxigraph, sys
print("rdflib", rdflib.__version__, "pyoxigraph", pyoxigraph.__version__ if hasattr(pyoxigraph,'__version__') else '')
PFX="PREFIX ex: <http://example.org/> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> "
Q={
 "A pattern ex:s ex:p 1 (literal in triple pattern)": PFX+"ASK { ex:s ex:p 1 }",
 "B pattern ex:s ex:p \"1\"^^xsd:integer": PFX+'ASK { ex:s ex:p "1"^^xsd:integer }',
 "C FILTER(?x = 1)": PFX+"ASK { ex:s ex:p ?x FILTER(?x = 1) }",
 "D FILTER(sameTerm(?x,1))": PFX+"ASK { ex:s ex:p ?x FILTER(sameTerm(?x,1)) }",
 "E VALUES ?x {1}": PFX+"ASK { VALUES ?x {1} ex:s ex:p ?x }",
 "F pattern ex:s ex:p \"01\"^^xsd:integer (same spelling)": PFX+'ASK { ex:s ex:p "01"^^xsd:integer }',
}
g=rdflib.Graph(); g.parse("data.ttl")
print("[rdflib]")
for k,q in Q.items(): print("  ",k,"->",bool(g.query(q).askAnswer))
# CONSTRUCT-rule in rdflib
r=g.query(PFX+'CONSTRUCT {ex:s ex:q ex:yes} WHERE { ex:s ex:p "1"^^xsd:integer }')
print("   CONSTRUCT-rule derives:",len(r.graph) if hasattr(r,'graph') else len(list(r)))
s=pyoxigraph.Store(); s.load(open("data.ttl","rb").read(),format=pyoxigraph.RdfFormat.TURTLE)
print("[pyoxigraph]")
for k,q in Q.items(): print("  ",k,"->",s.query(q))
print("   stored term:", [str(t.object) for t in s])
