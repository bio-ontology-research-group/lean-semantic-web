from linkml_runtime.loaders import yaml_loader
from linkml_runtime.linkml_model.meta import SchemaDefinition
from linkml_runtime.utils.schemaview import SchemaView
import sys
for f in ["nlml39_inlined_as_dict.yaml","nlml39_inlined_as_list_false.yaml","nlml39_inlined_as_simple_dict.yaml"]:
    print("==", f)
    try:
        SchemaView(f).all_classes()
        print("SchemaView: loaded")
    except Exception as e:
        print("SchemaView: ERROR", type(e).__name__, str(e)[:160])
