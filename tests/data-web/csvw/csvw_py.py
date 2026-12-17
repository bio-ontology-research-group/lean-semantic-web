import sys, json
from csvw import CSVW
c = CSVW(sys.argv[1], validate=True)
print(json.dumps(c.to_json(), indent=1, default=str))
print("is_valid:", c.is_valid, "warnings:", [str(w.message) for w in c.warnings])
