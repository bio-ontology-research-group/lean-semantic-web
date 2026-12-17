from linkml_runtime.utils.schemaview import SchemaView
from linkml_runtime.linkml_model.meta import SchemaDefinition
from linkml_runtime.loaders import yaml_loader
for f in ["nlml11_slots.yaml","nlml11_slotdefs.yaml"]:
    print("==", f)
    try:
        s = yaml_loader.load(f, target_class=SchemaDefinition)
        print("loaded; slots:", list(s.slots), "| types:", list(s.types), "| attribute slot_definitions present?", hasattr(s,"slot_definitions"))
        sv = SchemaView(f)
        print("SchemaView all_slots:", sorted(sv.all_slots()))
    except Exception as e:
        print("ERROR", type(e).__name__, str(e)[:200])
