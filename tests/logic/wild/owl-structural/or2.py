import sys
from owlready2 import *
import owlready2
print("owlready2", owlready2.VERSION)
for f in sys.argv[1:]:
    onto = get_ontology("file://"+f).load()
    try:
        with onto: sync_reasoner_pellet(infer_property_values=False, debug=0)
        print(f, "Pellet: consistent (no OwlReadyInconsistentOntologyError)")
    except Exception as e:
        print(f, "Pellet EXC", type(e).__name__, str(e)[:200])
