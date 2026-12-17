"""usage: py_tools.py horned|owlready docs...  -- load OWL/XML with py-horned-owl or owlready2 and print the axioms"""
import sys, os, io, contextlib
tool = sys.argv[1]
if tool == "horned":
    import pyhornedowl
    from importlib.metadata import version
    print("py-horned-owl", version("py-horned-owl"))
    for d in sys.argv[2:]:
        print("==", os.path.basename(d))
        try:
            o = pyhornedowl.open_ontology_from_file(d, "owx")
            for a in sorted(str(x) for x in o.get_axioms()): print("  ", a[:300])
        except BaseException as e: print("  LOAD-ERROR", type(e).__name__, str(e)[:300])
else:
    import owlready2
    print("owlready2", owlready2.VERSION)
    for d in sys.argv[2:]:
        print("==", os.path.basename(d))
        try:
            w = owlready2.World()
            o = w.get_ontology("file://" + os.path.abspath(d)).load(format="owlxml")
            g = w.as_rdflib_graph()
            for t in sorted(str(x) for x in g.triples((None, None, None))): print("  ", t[:300])
        except BaseException as e: print("  LOAD-ERROR", type(e).__name__, str(e)[:300])
