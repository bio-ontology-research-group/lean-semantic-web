# usage: python -I owlready_probe.py file.ttl -> loads with owlready2 (via N-Triples), prints ontology metadata and individuals
import sys, os, rdflib, owlready2, importlib.metadata as md
g = rdflib.Graph(); g.parse(sys.argv[1])
nt = os.path.join(os.environ["TMPDIR"], os.path.basename(sys.argv[1]) + ".nt"); g.serialize(nt, format="nt")
w = owlready2.World(); o = w.get_ontology("file://" + nt).load(format="ntriples")
print("owlready2", md.version("owlready2"), "file", os.path.basename(sys.argv[1]))
print("  ontology metadata comment:", list(o.metadata.comment))
print("  individuals:", [(str(i), list(i.comment)) for i in w.individuals()])
print("  search ex:o:", w.search(iri="http://example.org/o"))
