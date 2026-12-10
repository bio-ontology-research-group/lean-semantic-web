import sys, owlready2
from owlready2 import *
print("owlready2", owlready2.__version__ if hasattr(owlready2,'__version__') else '0.51')
owlready2.JAVA_EXE = "java"
owlready2.reasoning.JAVA_MEMORY = 2000
w = World()
o = w.get_ontology("file://"+sys.argv[1]).load()
print("loaded", len(list(o.classes())), "classes", len(list(o.object_properties())), "objprops", len(list(o.annotation_properties())), "annprops")
import warnings
for n in ("wasRevisionOf","specializationOf"):
    e = w["http://www.w3.org/ns/prov#"+n]
    print(n, type(e), [c.__name__ if hasattr(c,'__name__') else c for c in type(e).__mro__][:4], "is ObjectProp:", isinstance(e, ObjectPropertyClass), "is AnnProp:", isinstance(e, AnnotationPropertyClass))
with o:
    X = w["http://www.w3.org/ns/prov#Entity"]
    a = X("a"); b = X("b")
    try:
        a.specializationOf = [b]
        print("a.specializationOf set ok:", a.specializationOf)
    except Exception as e: print("set specializationOf failed:", repr(e))
    try:
        sync_reasoner_hermit(w, infer_property_values=True)
        print("HermiT ok; a.alternateOf =", a.alternateOf)
    except Exception as e: print("HermiT failed:", repr(e)[:300])
    try:
        sync_reasoner_pellet(w, infer_property_values=True, infer_data_property_values=True)
        print("Pellet ok; a.alternateOf =", a.alternateOf)
    except Exception as e: print("Pellet failed:", repr(e)[:300])
