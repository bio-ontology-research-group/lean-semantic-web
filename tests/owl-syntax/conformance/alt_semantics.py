"""Check the OWL 2 test-case export (all.rdf) for alternativeSemanticsTest partners whose status differs,
for EXTRACREDIT tests, for tests without status, and for SyntaxTranslationTest."""
import sys, rdflib
g = rdflib.Graph(); g.parse(sys.argv[1], format="xml")
T = rdflib.Namespace("http://www.w3.org/2007/OWL/testOntology#")
ident = {s: str(o) for s, o in g.subject_objects(T.identifier)}
status = {s: str(o).split('#')[-1] for s, o in g.subject_objects(T.status)}
print("test cases:", len(set(g.subjects(rdflib.RDF.type, T.TestCase))))
from collections import Counter
print("status counts:", Counter(status.values()), "no status:", len([s for s in ident if s not in status]))
for s, o in sorted(g.subject_objects(T.alternativeSemanticsTest), key=lambda p: ident.get(p[0], '')):
    print("ALT", ident.get(s), status.get(s, "none"), "->", ident.get(o, o), status.get(o, "none"),
          "" if (o, T.alternativeSemanticsTest, s) in g else "(not symmetric in data)")
types = Counter(str(o).split('#')[-1] for o in g.objects(None, rdflib.RDF.type))
print("types:", dict(types))
