# usage: jsv.py schema.json file... ; python-jsonschema (Draft 2019/7 by $schema)
import sys,json,jsonschema
s=json.load(open(sys.argv[1]))
print("jsonschema",jsonschema.__version__)
cls=jsonschema.validators.validator_for(s)
cls.check_schema(s)
v=cls(s)
for f in sys.argv[2:]:
    errs=list(v.iter_errors(json.load(open(f))))
    print(f, "VALID" if not errs else "INVALID: "+"; ".join(e.message[:150] for e in errs[:3]))
