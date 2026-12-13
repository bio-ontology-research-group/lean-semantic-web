import sys
from linkml.validator import Validator
from linkml.validator.plugins import JsonschemaValidationPlugin, RecommendedSlotsPlugin
from linkml.validator.validation_context import ValidationContext
import yaml
schema = sys.argv[1]
for f in sys.argv[2:]:
    data = yaml.safe_load(open(f))
    v = Validator(schema, validation_plugins=[JsonschemaValidationPlugin(closed=True), RecommendedSlotsPlugin()])
    rep = v.validate(data, target_class="C")
    print("---", f, data)
    for r in rep.results:
        print(r.severity.name, r.type, r.message)
    if not rep.results: print("no results")
