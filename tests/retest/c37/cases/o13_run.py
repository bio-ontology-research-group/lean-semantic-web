import sys
from linkml_runtime.utils.schemaview import SchemaView
sv=SchemaView(sys.argv[1])
print("SchemaView.get_uri(Person, expand=True):", sv.get_uri("Person", expand=True))
print("SchemaView.get_uri(name, expand=True):", sv.get_uri("name", expand=True))
print("SchemaView.expand_curie('schema:Person'):", sv.expand_curie("schema:Person"))
