from linkml.validator import Validator
from linkml.validator.plugins import JsonschemaValidationPlugin, RecommendedSlotsPlugin
import yaml
data=yaml.safe_load(open("n14_abstract_data.yaml"))
v=Validator("n14_checks.yaml", validation_plugins=[JsonschemaValidationPlugin(closed=True),RecommendedSlotsPlugin()])
print("## instance of abstract class Thing, and Org-only deprecated slot unused")
rs=list(v.iter_results(data,"Thing"))
print("results:", [(r.severity.value,r.message[:90]) for r in rs] or "none (no Abstract result)")
