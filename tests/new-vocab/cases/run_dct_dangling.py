import sys, rdflib
from rdflib import RDF, RDFS, URIRef, Namespace
DCAM=Namespace("http://purl.org/dc/dcam/"); DCT="http://purl.org/dc/terms/"
print("rdflib", rdflib.__version__)
for f in sys.argv[1:]:
    g=rdflib.Graph(); g.parse(f)
    subj=set(s for s in g.subjects() if isinstance(s,URIRef))
    print("##", f)
    for p in (DCAM.rangeIncludes, DCAM.domainIncludes, RDFS.range, RDFS.domain):
        for s,o in g.subject_objects(p):
            if isinstance(o,URIRef) and str(o).startswith(DCT) and o not in subj:
                print(" undefined target:", p.n3(), s.n3(), "->", o)
    for s,o in g.subject_objects(DCAM.rangeIncludes):
        if o==URIRef(DCT+"Period"):
            print(" Period is typed:", [t.n3() for t in g.objects(o,RDF.type)], "used by", s.n3())
