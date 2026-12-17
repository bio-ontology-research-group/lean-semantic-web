import sys, json, urllib.request, urllib.parse, time
exec(open("q.py").read())
name, url = sys.argv[1], sys.argv[2]
for k,q in Q.items():
    body = urllib.parse.urlencode({"query": P+q}).encode()
    req = urllib.request.Request(url, data=body, headers={"Accept":"application/sparql-results+json","User-Agent":"sparql-conformance-probe/0.1 (research test, read-only)","Content-Type":"application/x-www-form-urlencoded"})
    try:
        d = json.load(urllib.request.urlopen(req, timeout=60))
        rows = [{v: b[v]["value"] if b[v]["type"]!="bnode" else "_:bnode" for v in b} for b in d["results"]["bindings"]]
        print(f"{k}: rows={json.dumps(rows)}")
    except Exception as e:
        msg = getattr(e,"read",lambda:b"")().decode("utf8","replace")[:200].replace("\n"," ")
        print(f"{k}: ERROR {e} {msg}")
    time.sleep(1.5)
