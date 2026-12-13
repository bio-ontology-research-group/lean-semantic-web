import json,sys,re
ctx=json.load(open(sys.argv[1]+"/cid-v1-context.jsonld"))["@context"]
ttl=open(sys.argv[2]).read()
NS="https://w3id.org/security#"
def walk(c,out,pre=""):
    for k,v in c.items():
        if k.startswith("@"): continue
        iri = v if isinstance(v,str) else (v.get("@id") if isinstance(v,dict) else None)
        if iri and iri.startswith("http"): out.append((pre+k,iri))
        if isinstance(v,dict) and "@context" in v: walk(v["@context"],out,pre+k+"/")
out=[];walk(ctx,out)
bad=[]
for k,iri in out:
    ok = iri in (NS+k.split("/")[-1], NS+k.split("/")[-1]+"method")
    if not ok: bad.append((k,iri))
print("terms with an IRI in the context:",len(out)); print("not of the form #TERM or #TERMmethod:",len(bad))
for k,i in bad:
    local=i.split('#')[-1]
    print(f"  {k:24s} -> {i}   (in security-vocab.ttl as sec:{local}? {'sec:'+local in ttl or '<'+i+'>' in ttl})")
