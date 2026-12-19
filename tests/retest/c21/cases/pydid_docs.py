import json,sys,pydid
from pydid import DIDDocument
print("pydid",pydid.__version__ if hasattr(pydid,'__version__') else '0.5.3')
def tryit(name,path,mod=None):
    d=json.load(open(path))
    if mod: mod(d)
    try:
        doc=DIDDocument.deserialize(d)
        print(name,"-> ACCEPTED; id =",doc.id, "; vm ids =",[str(v.id) for v in (doc.verification_method or [])])
    except Exception as e:
        print(name,"-> REJECTED:",type(e).__name__,str(e).replace("\n"," | ")[:300])
tryit("Example 32 as printed (no id)","cases/ex32.json")
tryit("Example 32 with id added","cases/ex32.json",lambda d:d.update(id="did:example:123"))
tryit("Example 9 (authentication '#key-1')","cases/ex9.json")
tryit("relative verificationMethod id '#key-1' (DID 1.1 5.2 form)","cases/ex15rel.json")
def absid(d): d["verificationMethod"][0]["id"]="did:example:123456789abcdefghi#key-1"
tryit("absolute ids, authentication '#key-1'","cases/ex15rel.json",absid)
def bad(d): d["authentication"]=["key-1"]
tryit("absolute vm id, authentication 'key-1' (relative path ref)","cases/ex15rel.json",lambda d:(absid(d),bad(d)))
def junk(d): d["authentication"]=["not a url at all"]; absid(d)
tryit("authentication 'not a url at all'","cases/ex15rel.json",junk)
