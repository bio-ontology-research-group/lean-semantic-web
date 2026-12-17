import sys, owlready2
from owlready2 import *
owlready2.reasoning.JAVA_MEMORY = 2000
w = World()
o = w.get_ontology("file://"+sys.argv[1]).load()
X = w["http://www.w3.org/ns/prov#Entity"]
with o:
    a,b,c,d,e,f = [X(n) for n in "abcdef"]
    a.specializationOf=[b]          # punned property, subPropertyOf alternateOf
    c.hadPrimarySource=[d]          # control: unpunned, subPropertyOf wasDerivedFrom
    e.wasRevisionOf=[f]             # punned, subPropertyOf wasDerivedFrom
    sync_reasoner_hermit(w, infer_property_values=True)
    print("a.alternateOf (via punned specializationOf):", a.alternateOf)
    print("c.wasDerivedFrom (via unpunned hadPrimarySource):", c.wasDerivedFrom)
    print("e.wasDerivedFrom (via punned wasRevisionOf):", e.wasDerivedFrom)
