from linkml_runtime.utils.schemaview import SchemaView
sv = SchemaView("dup/main.yaml")
print("imports_closure:", sorted(sv.imports_closure()))
print("schema ids in closure:", [sv.schema_map[n].id for n in sv.imports_closure()])
d = sv.all_classes()["Dup"]
print("Dup.description:", d.description, "| attributes:", list(d.attributes))
print("all_classes names:", sorted(sv.all_classes()))
sv2 = SchemaView("dup/main.yaml")
sv2.merge_imports()
print("merge_imports -> Dup attrs:", list(sv2.schema.classes["Dup"].attributes))
