import json
from pyld import jsonld
d=json.load(open("cases/nums.json"))
print("python json types:",{k:type(v).__name__ for k,v in d.items() if k[0]!='@'})
ex=jsonld.expand(d)[0]
for k,v in ex.items():
    if k[0]!='@': print("pyld",k.split('#')[1],"->",json.dumps(v))
