from linkml_runtime.utils.schemaview import SchemaView
sv = SchemaView("imp/main.yaml")
print("imports_closure:", sorted(sv.imports_closure()))
print("class FromOther present:", "FromOther" in sv.all_classes())
