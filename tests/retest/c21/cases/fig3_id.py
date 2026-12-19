import json,pydid
from pydid import DIDDocument
base=json.load(open("cases/fig4_ld.json"))   # Figure 3/4 JSON box
for label,idv in [("id as in the JSON boxes: did:example:123","did:example:123"),("id as in the data model box: example:123","example:123")]:
    d=dict(base); d["id"]=idv
    try: doc=DIDDocument.deserialize(d); print(label,"-> ACCEPTED, id =",doc.id)
    except Exception as e: print(label,"-> REJECTED:",str(e).replace("\n"," | ")[:200])
