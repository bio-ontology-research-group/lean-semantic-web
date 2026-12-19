from linkml.validator import Validator
from linkml.validator.plugins import JsonschemaValidationPlugin, RecommendedSlotsPlugin, PydanticValidationPlugin
import yaml
data=yaml.safe_load(open("n14_data.yaml"))
for name,plugins in [("JsonschemaValidationPlugin",[JsonschemaValidationPlugin(closed=True)]),
                     ("PydanticValidationPlugin",[PydanticValidationPlugin()]),
                     ("RecommendedSlotsPlugin",[RecommendedSlotsPlugin()])]:
    v=Validator("n14_checks.yaml", validation_plugins=plugins)
    print("##", name)
    try:
        for r in v.iter_results(data, "Org"): print("  ", r.severity.value, "|", r.message[:110])
    except Exception as e: print("  exception:", str(e)[:200])
