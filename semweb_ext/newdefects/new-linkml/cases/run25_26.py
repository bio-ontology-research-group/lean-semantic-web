from linkml_runtime.utils.schemaview import SchemaView
import sys
sv = SchemaView("nlml25_pattern.yaml")
print("== NLML-12 structured pattern materialization")
sv.materialize_patterns()
for n in ["quantity","raw"]:
    print(n, "-> pattern:", repr(sv.get_slot(n).pattern))
sv = SchemaView("nlml26_enum.yaml")
print("== NLML-13 permissible values (induced_enum)")
for n in ["Base","Derived","Minus","Inc","IncMinus","Conc"]:
    e = sv.induced_enum(n) if hasattr(sv,"induced_enum") else sv.get_enum(n)
    print(n, sorted(e.permissible_values.keys()))
