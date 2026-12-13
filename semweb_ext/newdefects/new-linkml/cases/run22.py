from linkml_runtime.utils.schemaview import SchemaView
import sys
sv = SchemaView(sys.argv[1])
print("== NLML-9 (range): slot v range=string, slot_usage in Child range=integer")
print("Parent induced v.range:", sv.induced_slot("v","Parent").range)
print("Child  induced v.range:", sv.induced_slot("v","Child").range)
print("slot w2 is_a w: w range=string, w2 range=integer; induced w2 range:", sv.induced_slot("w2").range)
print("== NLML-10 (ApplySlotUsage): Child.slot_usage v: range integer, alias vv")
s = sv.induced_slot("v","Child")
print("Child induced v: range=%s alias=%s name=%s" % (s.range, s.alias, s.name))
print("== NLML-11 (AddMissingValues): inlined for slots of class Relationship (owner Relationship has no identifier)")
for n in ["related_to","note"]:
    s = sv.induced_slot(n,"Relationship")
    print("slot", n, "range", s.range, "| induced.inlined:", s.inlined, "| sv.is_inlined:", sv.is_inlined(s))
