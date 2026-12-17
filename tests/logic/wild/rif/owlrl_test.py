# OWL-RL (owlrl) on: ex:s ex:p "01"^^xsd:integer ; ex:C == (ex:p hasValue "1"^^xsd:integer)
import rdflib, owlrl
from rdflib import Graph, Literal, URIRef, BNode, XSD, RDF, OWL
print("rdflib",rdflib.__version__,"owlrl",owlrl.__version__ if hasattr(owlrl,'__version__') else '')
def run(label, normalize, dt):
    rdflib.NORMALIZE_LITERALS=normalize
    ex=lambda n: URIRef("http://example.org/"+n)
    g=Graph(); r=BNode()
    g.add((ex("s"),ex("p"),Literal("01",datatype=XSD.integer)))
    g.add((ex("C"),OWL.equivalentClass,r)); g.add((r,RDF.type,OWL.Restriction)); g.add((r,OWL.onProperty,ex("p"))); g.add((r,OWL.hasValue,Literal("1",datatype=XSD.integer)))
    print(label,"| literals in graph:",sorted({o.n3() for o in g.objects() if isinstance(o,Literal)}))
    owlrl.DeductiveClosure(owlrl.OWLRL_Semantics, datatype_axioms=dt).expand(g)
    print("   ex:s rdf:type ex:C derived ->",(ex("s"),RDF.type,ex("C")) in g, "| owl:sameAs between literals:",[(a.n3(),b.n3()) for a,_,b in g.triples((None,OWL.sameAs,None)) if isinstance(a,Literal) and a!=b])
run("spelling kept, datatype axioms off",False,False)
run("spelling kept, datatype axioms on",False,True)
run("rdflib default normalisation",True,False)
