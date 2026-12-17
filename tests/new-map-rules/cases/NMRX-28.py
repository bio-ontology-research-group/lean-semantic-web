# PROV-DC Table 6 + Table 8 as printed, plus PROV-O's inverse annotation (prov:inverse "hadRevision") read as owl:inverseOf.
import sys, owlrl, rdflib
from rdflib import Graph, Namespace, RDF, OWL, RDFS
DCT=Namespace("http://purl.org/dc/terms/"); PROV=Namespace("http://www.w3.org/ns/prov#"); EX=Namespace("http://example.org/")
g=Graph()
# Table 6
g.add((PROV.wasRevisionOf,RDFS.subPropertyOf,DCT.isVersionOf))
# Table 8
g.add((DCT.hasVersion,RDFS.subPropertyOf,PROV.hadRevision))
# prose of Table 8: hasVersion is the inverse of isVersionOf; PROV-O: hadRevision is the inverse of wasRevisionOf
g.add((DCT.hasVersion,OWL.inverseOf,DCT.isVersionOf))
g.add((PROV.hadRevision,OWL.inverseOf,PROV.wasRevisionOf))
# Table 6 rationale: West Side Story is a version (adaptation) of Romeo and Juliet, not a revision
g.add((EX.RomeoAndJuliet,DCT.hasVersion,EX.WestSideStory))
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
for s,p,o in sorted(g.triples((None,None,None))):
    if s in (EX.RomeoAndJuliet,EX.WestSideStory) and p in (DCT.hasVersion,DCT.isVersionOf,PROV.hadRevision,PROV.wasRevisionOf):
        print(s.n3(),p.n3(),o.n3())
print("derived prov:wasRevisionOf(WestSideStory,RomeoAndJuliet):",(EX.WestSideStory,PROV.wasRevisionOf,EX.RomeoAndJuliet) in g)
