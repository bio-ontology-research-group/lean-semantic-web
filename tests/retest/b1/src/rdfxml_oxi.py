import sys, pyoxigraph as o
for q in sorted(str(t)+' .' for t in o.parse(path=sys.argv[1],format=o.RdfFormat.RDF_XML,base_iri='http://base.example/doc')): print(q)
