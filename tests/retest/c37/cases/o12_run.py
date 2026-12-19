import sys
from linkml_runtime.utils.schemaview import SchemaView
sv=SchemaView(sys.argv[1])
print("class Person slots:", sv.get_class("Person").slots)
print("all_slots:", sorted(sv.all_slots()))
print("class_slots(Person):", sv.class_slots("Person"))
for s in sv.get_class("Person").slots:
    print(" ", s, "defined" if sv.get_slot(s) else "NOT defined")
