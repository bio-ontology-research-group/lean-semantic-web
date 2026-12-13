from linkml_runtime.utils.schemaview import SchemaView
sv = SchemaView("nlml21_uris.yaml")
print("import closure:", sorted(sv.imports_closure()))
print("type 'string' resolved from imported linkml:types ->", sv.get_type("string").uri, "| from_schema:", sv.get_type("string").from_schema)
for s in ["bar:A","linkml:types","foo:B","http://example.org/bar/A","urn:isbn:123","unknown:x"]:
    print("expand_curie(%r) = %r" % (s, sv.expand_curie(s)))
print("get_uri(A, expand=True) =", sv.get_uri("A", expand=True))
print("namespaces.uri_for('bar:A')   =", sv.namespaces().uri_for("bar:A"))
print("namespaces.uri_for('http://example.org/bar/A') =", sv.namespaces().uri_for("http://example.org/bar/A"))
print("namespaces.curie_for('http://example.org/bar/A') =", sv.namespaces().curie_for("http://example.org/bar/A"))
