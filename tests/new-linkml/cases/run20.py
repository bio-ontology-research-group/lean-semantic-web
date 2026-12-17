from linkml_runtime.utils.schemaview import SchemaView
sv = SchemaView("imp/main2.yaml")
sv.merge_imports()
s = sv.schema
print("after merge_imports:")
print(" prefixes:", sorted(s.prefixes))
print(" default_prefix:", s.default_prefix, "| default_range:", s.default_range)
print(" settings:", sorted(s.settings))
print(" description:", s.description, "| id:", s.id)
print(" classes:", sorted(s.classes))
print(" n.range of FromOther2 attribute n (induced):", SchemaView("imp/main2.yaml").induced_slot("n","FromOther2").range)
