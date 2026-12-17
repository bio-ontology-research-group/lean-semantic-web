# owlready2 + its bundled HermiT: consistency of each RDF file given on the command line
import sys, owlready2
from owlready2 import World, sync_reasoner, OwlReadyInconsistentOntologyError
print("owlready2", owlready2.VERSION)
for f in sys.argv[1:]:
    w = World()
    try:
        onto = w.get_ontology("file://" + f).load()
    except Exception as e:
        print(f.split("/")[-1], "LOAD EXC", type(e).__name__, str(e)[:150]); continue
    try:
        with onto: sync_reasoner(w, infer_property_values=False, debug=0)
        print(f.split("/")[-1], "HermiT(owlready2): consistent")
    except OwlReadyInconsistentOntologyError:
        print(f.split("/")[-1], "HermiT(owlready2): INCONSISTENT")
    except Exception as e:
        print(f.split("/")[-1], "HermiT(owlready2) EXC", type(e).__name__, str(e).strip().split("\n")[-1][:200])
