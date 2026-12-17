# Separate "normalised on load" from "matched by value": keep the spelling "01" in the store.
import rdflib, pyoxigraph
from rdflib import Literal, URIRef, XSD
rdflib.NORMALIZE_LITERALS=False
ex="http://example.org/"
lit=Literal("01",datatype=XSD.integer)
print("rdflib lexical form kept:",str(lit), "| eq to Literal('1',integer):", lit==Literal("1",datatype=XSD.integer))
g=rdflib.Graph(); g.add((URIRef(ex+"s"),URIRef(ex+"p"),lit))
print("rdflib stored:",[o.n3() for _,_,o in g])
PFX="PREFIX ex: <http://example.org/> PREFIX xsd: <http://www.w3.org/2001/XMLSchema#> "
for k,q in {"pattern 1":PFX+"ASK{ex:s ex:p 1}","pattern \"01\"^^xsd:integer":PFX+'ASK{ex:s ex:p "01"^^xsd:integer}',"FILTER(?x=1)":PFX+"ASK{ex:s ex:p ?x FILTER(?x=1)}","FILTER(sameTerm(?x,1))":PFX+"ASK{ex:s ex:p ?x FILTER(sameTerm(?x,1))}"}.items():
    print("  rdflib",k,"->",g.query(q).askAnswer)
# also: does rdflib normalise on parse (default)?
g2=rdflib.Graph(); rdflib.NORMALIZE_LITERALS=True; g2.parse("data.ttl"); print("rdflib default parse stores:",[o.n3() for _,_,o in g2])
# oxigraph: programmatic insert, then N-Triples dump
s=pyoxigraph.Store()
t=pyoxigraph.Literal("01",datatype=pyoxigraph.NamedNode("http://www.w3.org/2001/XMLSchema#integer"))
print("oxigraph term:",t)
s.add(pyoxigraph.Quad(pyoxigraph.NamedNode(ex+"s"),pyoxigraph.NamedNode(ex+"p"),t,pyoxigraph.DefaultGraph()))
print("oxigraph stored:",[str(q.object) for q in s])
for k,q in {"pattern 1":PFX+"ASK{ex:s ex:p 1}","pattern \"01\"^^xsd:integer":PFX+'ASK{ex:s ex:p "01"^^xsd:integer}',"FILTER(?x=1)":PFX+"ASK{ex:s ex:p ?x FILTER(?x=1)}","FILTER(sameTerm(?x,1))":PFX+"ASK{ex:s ex:p ?x FILTER(sameTerm(?x,1))}","SELECT ?x":PFX+"SELECT ?x {ex:s ex:p ?x}"}.items():
    r=s.query(q); print("  oxigraph",k,"->",r if not hasattr(r,'__iter__') or isinstance(r,pyoxigraph.QueryBoolean) else [str(x['x']) for x in r])
# in-memory dataset parse of ntriples
for q in pyoxigraph.parse(b'<http://example.org/s> <http://example.org/p> "01"^^<http://www.w3.org/2001/XMLSchema#integer> .',format=pyoxigraph.RdfFormat.N_TRIPLES): print("oxigraph parse keeps:",q.object)
