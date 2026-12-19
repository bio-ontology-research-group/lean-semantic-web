import json
from pydid import DIDDocument
t=open("cases/dupkey.json").read()
d=json.loads(t); print("python json.loads: id =",d["id"])
print("pydid on that: id =",DIDDocument.deserialize(d).id)
