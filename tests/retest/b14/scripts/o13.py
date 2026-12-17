import json, sys, importlib.metadata as md
from pydid import DIDDocument
print("pydid", md.version("pydid"))
for f in sys.argv[1:]:
    d = json.load(open(f))
    try:
        doc = DIDDocument.deserialize(d); print(f.split('/')[-1], "pydid ACCEPTED, services:", doc.service)
    except Exception as e:
        print(f.split('/')[-1], "pydid REJECTED:", type(e).__name__, str(e).replace("\n"," ")[:300])
