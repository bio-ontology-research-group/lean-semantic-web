import json,sys
from pyld import jsonld
d=sys.argv[1]; ctx=json.load(open(d+"/cid-v1-context.jsonld")); doc=json.load(open(d+"/cid_doc.json"))
def loader(url,options=None):
    return {"contentType":"application/ld+json","contextUrl":None,"documentUrl":url,"document":ctx}
jsonld.set_document_loader(loader)
nq=jsonld.to_rdf(doc,{"format":"application/n-quads"})
print("pyld 3.3.0"); print("\n".join(sorted({l.split(" ")[1] for l in nq.splitlines() if l})))
