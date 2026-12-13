from linkml_runtime.utils.schemaview import SchemaView
import sys
sv = SchemaView(sys.argv[1])
for c in ["A","B"]:
    e = sv.get_element(c)
    print("class", c, "class_uri asserted:", e.class_uri, "| get_uri expand=False:", sv.get_uri(c, expand=False), "| expand=True:", sv.get_uri(c, expand=True))
for s in ["s1","s2"]:
    print("slot", s, "slot_uri asserted:", sv.get_slot(s).slot_uri, "| get_uri expand=False:", sv.get_uri(s, expand=False), "| expand=True:", sv.get_uri(s, expand=True))
# also after induced/merge
sv.merge_imports()
print("after merge_imports: A.class_uri =", sv.get_class("A").class_uri, "; B.class_uri =", sv.get_class("B").class_uri)
