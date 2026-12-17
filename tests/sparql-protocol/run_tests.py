"""Protocol / Graph Store / Service Description probes for the NSPP audit.

Usage: python3 -I run_tests.py <server> <out.txt>
server in: fuseki, oxigraph, rdf4j, rdflib
All servers are local (127.0.0.1). Each test resets the data first.
"""
import http.client, sys, urllib.parse as up, json

H = "127.0.0.1"
SERVERS = {
    "fuseki":   dict(port=38431, query="/ds/sparql", update="/ds/update", gsp="/ds/data", sd="/ds/sparql"),
    "oxigraph": dict(port=38432, query="/query", update="/update", gsp="/store", sd="/query"),
    "rdf4j":    dict(port=38434, query="/rdf4j-server/repositories/test", update="/rdf4j-server/repositories/test/statements",
                     gsp="/rdf4j-server/repositories/test/rdf-graphs/service", sd="/rdf4j-server/repositories/test"),
    "rdflib":   dict(port=38433, query="/", update="/", gsp=None, sd="/"),
}
S = SERVERS[sys.argv[1]]
OUT = open(sys.argv[2], "w")

def log(*a):
    s = " ".join(str(x) for x in a)
    print(s); OUT.write(s + "\n"); OUT.flush()

def req(method, path, body=None, headers=None):
    c = http.client.HTTPConnection(H, S["port"], timeout=60)
    hd = dict(headers or {})
    if isinstance(body, str):
        body = body.encode("utf-8")
    c.request(method, path, body=body, headers=hd)
    r = c.getresponse()
    data = r.read()
    res = (r.status, r.getheader("Content-Type"), r.getheader("Location"), data.decode("utf-8", "replace"))
    c.close()
    return res

def show(label, res, maxlen=400):
    st, ct, loc, body = res
    b = body.replace("\n", "\\n")
    log(f"[{label}] status={st} ctype={ct} location={loc} body={b[:maxlen]}")

def form(d):
    return up.urlencode(d, doseq=True)

def update(u):
    return req("POST", S["update"], form([("update", u)]), {"Content-Type": "application/x-www-form-urlencoded"})

def select(q, extra=""):
    path = S["query"] + "?" + form([("query", q)]) + extra
    return req("GET", path, headers={"Accept": "application/sparql-results+json"})

SEED = """INSERT DATA { <http://ex/d> <http://ex/p> "default" .
 GRAPH <http://ex/g1> { <http://ex/x1> <http://ex/p> "g1" }
 GRAPH <http://ex/g2> { <http://ex/x2> <http://ex/p> "g2" } }"""

def reset():
    r = update("DROP SILENT ALL")
    r2 = update(SEED)
    if r2[0] >= 300:
        log("RESET FAILED", r, r2)

def dump(label):
    r = select("SELECT ?g ?s ?o WHERE { { ?s <http://ex/p> ?o } UNION { GRAPH ?g { ?s <http://ex/p> ?o } } } ORDER BY ?g ?s")
    rows = []
    try:
        j = json.loads(r[3])
        for b in j["results"]["bindings"]:
            rows.append(tuple(b.get(v, {}).get("value", "-").replace("http://ex/", "") for v in ("g", "s", "o")))
    except Exception as e:
        rows = ["unparsable: " + r[3][:200]]
    log(f"  state after {label}: {rows}")

def graphs(label):
    r = select("SELECT DISTINCT ?g WHERE { GRAPH ?g { } } ORDER BY ?g")
    try:
        gs = [b["g"]["value"] for b in json.loads(r[3])["results"]["bindings"]]
    except Exception:
        gs = "unparsable: " + r[3][:200]
    log(f"  graphs (GRAPH ?g {{}}) after {label}: {gs}")

Q_ALL = "SELECT ?g ?s WHERE { { ?s ?p ?o } UNION { GRAPH ?g { ?s ?p ?o } } } ORDER BY ?g ?s"

def T_sd():
    log("== SD: GET endpoint, no query string")
    for acc in (None, "text/turtle"):
        show(f"SD GET Accept={acc}", req("GET", S["sd"], headers={"Accept": acc} if acc else {}), 300)

def T1_query_and_update():
    log("== T1 (obs1): URL-encoded POST with both query= and update=")
    reset()
    path = S["query"] if S["query"] == S["update"] else S["query"]
    for ep in sorted({S["query"], S["update"]}):
        reset()
        body = form([("query", "ASK { ?s ?p ?o }"), ("update", "INSERT DATA { <http://ex/new> <http://ex/p> \"inserted\" }")])
        show(f"T1 POST {ep}", req("POST", ep, body, {"Content-Type": "application/x-www-form-urlencoded", "Accept": "application/sparql-results+json"}))
        dump(f"T1 POST {ep}")

def T2_url_params_with_form_post():
    log("== T2 (obs2): URL-encoded POST query in body, default-graph-uri in the URL")
    reset()
    ep = S["query"] + "?" + form([("default-graph-uri", "http://ex/g1")])
    show("T2 body query, URL dataset", req("POST", ep, form([("query", "SELECT ?s WHERE { ?s ?p ?o }")]),
                                         {"Content-Type": "application/x-www-form-urlencoded", "Accept": "application/sparql-results+json"}))
    ep2 = S["query"] + "?" + form([("query", "SELECT ?s WHERE { ?s ?p ?o }")])
    show("T2b URL query, empty form body", req("POST", ep2, "", {"Content-Type": "application/x-www-form-urlencoded", "Accept": "application/sparql-results+json"}))

def T3_partial_dataset():
    log("== T3 (obs3): protocol gives only default-graph-uri, query has FROM NAMED (and converse)")
    reset()
    q = "SELECT ?g ?s FROM NAMED <http://ex/g2> WHERE { { ?s ?p ?o } UNION { GRAPH ?g { ?s ?p ?o } } } ORDER BY ?g ?s"
    show("T3a FROM NAMED g2 in query + default-graph-uri=g1", select(q, "&" + form([("default-graph-uri", "http://ex/g1")])))
    q2 = "SELECT ?g ?s FROM <http://ex/g1> WHERE { { ?s ?p ?o } UNION { GRAPH ?g { ?s ?p ?o } } } ORDER BY ?g ?s"
    show("T3b FROM g1 in query + named-graph-uri=g2", select(q2, "&" + form([("named-graph-uri", "http://ex/g2")])))
    show("T3c baseline: FROM g1 FROM NAMED g2 in query only",
         select("SELECT ?g ?s FROM <http://ex/g1> FROM NAMED <http://ex/g2> WHERE { { ?s ?p ?o } UNION { GRAPH ?g { ?s ?p ?o } } } ORDER BY ?g ?s"))
    show("T3d baseline: protocol default-graph-uri=g1 only", select(Q_ALL, "&" + form([("default-graph-uri", "http://ex/g1")])))

def T4_using_conflict():
    log("== T4 (obs5): using-graph-uri together with WITH / USING in the update")
    for label, u in [("WITH", "WITH <http://ex/g1> INSERT { <http://ex/new> <http://ex/p> ?o } WHERE { ?s <http://ex/p> ?o }"),
                     ("USING", "INSERT { <http://ex/new> <http://ex/p> ?o } USING <http://ex/g1> WHERE { ?s <http://ex/p> ?o }")]:
        reset()
        body = form([("update", u), ("using-graph-uri", "http://ex/g2")])
        show(f"T4 {label} + using-graph-uri=g2", req("POST", S["update"], body, {"Content-Type": "application/x-www-form-urlencoded"}))
        dump(f"T4 {label}")

def T5_using_every_op():
    log("== T5 (obs6): using-graph-uri with operations that have no USING in the grammar")
    for label, u in [("INSERT DATA", "INSERT DATA { <http://ex/new> <http://ex/p> \"n\" }"),
                     ("DELETE WHERE", "DELETE WHERE { ?s <http://ex/p> ?o }"),
                     ("CLEAR DEFAULT", "CLEAR DEFAULT"),
                     ("DELETE/INSERT", "INSERT { <http://ex/new> <http://ex/p> ?o } WHERE { ?s <http://ex/p> ?o }")]:
        reset()
        body = form([("update", u), ("using-graph-uri", "http://ex/g1")])
        show(f"T5 {label} + using-graph-uri=g1", req("POST", S["update"], body, {"Content-Type": "application/x-www-form-urlencoded"}))
        dump(f"T5 {label}")

def T6_ask_csv():
    log("== T6 (obs8): ASK with Accept text/csv and text/tab-separated-values")
    reset()
    for acc in ("text/csv", "text/tab-separated-values"):
        show(f"T6 ASK Accept={acc}", req("GET", S["query"] + "?" + form([("query", "ASK { ?s ?p ?o }")]), headers={"Accept": acc}))

def T7_update_charset():
    log("== T7 (obs7): direct update with charset=ISO-8859-1")
    reset()
    u = 'INSERT DATA { <http://ex/new> <http://ex/p> "café" }'.encode("latin-1")
    show("T7 direct update latin-1", req("POST", S["update"], u, {"Content-Type": "application/sparql-update; charset=ISO-8859-1"}))
    dump("T7")

def gsp(method, query, body=None, ctype=None, accept=None):
    hd = {}
    if ctype: hd["Content-Type"] = ctype
    if accept: hd["Accept"] = accept
    return req(method, S["gsp"] + (("?" + query) if query is not None else ""), body, hd)

def T8_gsp_query_components():
    log("== T8 (obs13): GSP query components other than one graph= or default")
    reset()
    g1 = up.quote("http://ex/g1", safe=""); g2 = up.quote("http://ex/g2", safe="")
    for label, q in [("graph twice", f"graph={g1}&graph={g2}"), ("graph+default", f"graph={g1}&default"),
                     ("default+other", "default&foo=bar"), ("graph relative", "graph=g1"), ("default=", "default=")]:
        show(f"T8 GET {label}", gsp("GET", q, accept="application/n-triples"))

def T9_store_iri():
    log("== T9 (obs14): methods on the Graph Store IRI itself, unknown method")
    reset()
    show("T9 GET store", gsp("GET", None, accept="application/n-triples"))
    show("T9 PROPFIND ?default", gsp("PROPFIND", "default"))
    show("T9 PUT store (turtle)", gsp("PUT", None, '<http://ex/s> <http://ex/p> "put-store" .', "text/turtle"))
    dump("T9 PUT store")
    reset()
    show("T9 DELETE store", gsp("DELETE", None))
    dump("T9 DELETE store")

def T10_post_missing_graph():
    log("== T10 (obs15): POST to a graph that does not exist")
    reset()
    show("T10 POST ?graph=g3 (missing)", gsp("POST", "graph=" + up.quote("http://ex/g3", safe=""), '<http://ex/x3> <http://ex/p> "g3" .', "text/turtle"))
    dump("T10")

def T11_post_empty_store():
    log("== T11 (obs16): POST with empty body to the Graph Store IRI and to an existing graph")
    reset()
    show("T11 POST store empty turtle", gsp("POST", None, "", "text/turtle"))
    graphs("T11 store")
    reset()
    show("T11 POST store non-empty turtle", gsp("POST", None, '<http://ex/x4> <http://ex/p> "new" .', "text/turtle"))
    dump("T11 store non-empty"); graphs("T11 store non-empty")
    reset()
    show("T11 POST ?graph=g1 empty turtle", gsp("POST", "graph=" + up.quote("http://ex/g1", safe=""), "", "text/turtle"))

def T12_delete_default():
    log("== T12 (obs18): DELETE ?default, DELETE missing graph, DELETE twice default")
    reset()
    show("T12 DELETE ?default", gsp("DELETE", "default"))
    show("T12 DELETE ?default again (now empty)", gsp("DELETE", "default"))
    show("T12 DELETE ?graph=g3 (missing)", gsp("DELETE", "graph=" + up.quote("http://ex/g3", safe="")))

def T13_put_empty():
    log("== T13 (obs19): PUT with empty body to a new graph")
    reset()
    show("T13 PUT ?graph=g5 empty turtle", gsp("PUT", "graph=" + up.quote("http://ex/g5", safe=""), "", "text/turtle"))
    graphs("T13")
    show("T13 GET ?graph=g5", gsp("GET", "graph=" + up.quote("http://ex/g5", safe=""), accept="application/n-triples"))

tests = [T_sd, T1_query_and_update, T2_url_params_with_form_post, T3_partial_dataset, T4_using_conflict,
         T5_using_every_op, T6_ask_csv, T7_update_charset]
if S["gsp"]:
    tests += [T8_gsp_query_components, T9_store_iri, T10_post_missing_graph, T11_post_empty_store, T12_delete_default, T13_put_empty]
for t in tests:
    try:
        t()
    except Exception as e:
        log(f"!! {t.__name__} raised {type(e).__name__}: {e}")
OUT.close()
