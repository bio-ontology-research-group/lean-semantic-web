import sys, json, importlib.util, subprocess
from linkml_runtime.loaders import yaml_loader
from linkml_runtime.dumpers import json_dumper
mod=sys.argv[1]
spec=importlib.util.spec_from_file_location("m",mod); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
p=yaml_loader.load("o8_data.yaml", target_class=m.Person)
u=p.height.unit
print("type of i.height.unit value:", type(u).__name__, "| str:", str(u), "| == 'cm':", u=="cm")
print("json:", json.dumps(json.loads(json_dumper.dumps(p))["height"]))
