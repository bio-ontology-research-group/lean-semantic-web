import json,copy
from pydid import DIDDocument
base={"@context":["https://www.w3.org/ns/did/v1"],"id":"did:example:123","verificationMethod":[{"id":"did:example:123#k","type":"Multikey","controller":"did:example:123","publicKeyMultibase":"z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"}],"authentication":["did:example:123#k"]}
def t(label,f):
    d=copy.deepcopy(base); f(d)
    try: doc=DIDDocument.deserialize(d); print(label,"-> ACCEPTED; authentication =",doc.authentication,"; alsoKnownAs =",getattr(doc,'also_known_as',None))
    except Exception as e: print(label,"-> REJECTED:",str(e).replace("\n"," | ")[:150])
t("repeated set item in authentication (same string twice)",lambda d:d.update(authentication=["did:example:123#k","did:example:123#k"]))
t("authentication is a single string, not an array",lambda d:d.update(authentication="did:example:123#k"))
t("alsoKnownAs is a single string, not an array",lambda d:d.update(alsoKnownAs="did:example:456"))
t("id is the number 5",lambda d:d.update(id=5))
t("controller is a number",lambda d:d.update(controller=7))
