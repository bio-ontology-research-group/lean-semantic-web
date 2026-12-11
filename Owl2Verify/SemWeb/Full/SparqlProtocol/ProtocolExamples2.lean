import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolExamples1

/-!
# SPARQL 1.1 Protocol: examples 3.1.3 to 3.1.12

Each request and response trace is encoded as a `Request` / `Response`; the request is classified
by `Request.asQueryRequest` / `asUpdateRequest`, the response is checked by `Engine.Allowed` for the
toy engine of `ProtocolToy`, and wrong responses are refused.  The document abbreviates long
query strings as "EncodedQuery"; those examples use numbered placeholders (see `ProtocolToy`).
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.SparqlProtocol


/-- 3.1.3 CONSTRUCT with simple RDF dataset and HTTP content negotiation. -/
def ex313Req : Request :=
  getQ "www.example" ("query=" ++ pConstruct ++ "&default-graph-uri=http%3A%2F%2Fwww.example%2Fjose-foaf.rdf")
    [("User-agent", "sparql-client/0.1"), ("Accept", "text/turtle, application/rdf+xml")]
def ex313Resp : Response :=
  okResp "text/turtle" (.graph .turtle
    [tr jose (uri (foafNs ++ "depiction")) (uri "http://www.example/jose/jose.jpg"),
     tr jose (uri (foafNs ++ "schoolHomepage")) (uri "http://www.edu.example/"),
     tr jose foafName (plain "Jose Jimeñez"), tr jose foafNick (plain "Jo")])

example : exEngine.Allowed st0 ex313Req ex313Resp := by decide +kernel
example : respectsAccept ex313Req ex313Resp = true := by decide +kernel
/-- An N-Triples answer would not respect the `Accept` header of 3.1.3. -/
example : respectsAccept ex313Req (okResp "application/n-triples" (.graph .ntriples [])) = false := by decide +kernel

/-- 3.1.4 ASK with simple RDF Dataset. -/
def ex314Req : Request :=
  getQ "www.example" ("query=" ++ pAsk ++ "&default-graph-uri=http%3A%2F%2Fwww.example%2Fbooks")
    [("User-agent", "sparql-client/0.1")]
def ex314Resp : Response := xmlRes (.ask true)
example : exEngine.Allowed st0 ex314Req ex314Resp := by decide +kernel
example : ¬ exEngine.Allowed st0 ex314Req (xmlRes (.ask false)) := by decide +kernel

/-- 3.1.5 DESCRIBE with simple RDF Dataset. -/
def ex315Req : Request :=
  getQ "www.example" ("query=" ++ pDescribe ++ "&default-graph-uri=http%3A%2F%2Fwww.example%2Fbooks")
    [("User-agent", "sparql-client/0.1")]
def ex315Resp : Response := okResp "application/rdf+xml" (.graph .rdfxml [tr book6 dcTitle (plain "Example Book #6 ")])
example : exEngine.Allowed st0 ex315Req ex315Resp := by decide +kernel

/-- 3.1.6 SELECT with complex RDF Dataset. -/
def ex316Req : Request :=
  getQ "www.example"
    ("query=" ++ pPub ++
     "&default-graph-uri=http%3A%2F%2Fwww.example%2Fpublishers&default-graph-uri=http%3A%2F%2Fwww.example%2Fmorepublishers" ++
     "&named-graph-uri=http%3A%2F%2Fyour.example%2Ffoaf-alice&named-graph-uri=http%3A%2F%2Fwww.example%2Ffoaf-bob" ++
     "&named-graph-uri=http%3A%2F%2Fwww.example%2Ffoaf-susan&named-graph-uri=http%3A%2F%2Fthis.example%2Fjohn%2Ffoaf")
    [("User-agent", "sparql-client/0.1")]
def ex316Resp : Response :=
  xmlRes (.select ["who", "g", "mbox"] [[("who", plain "Bob Hacker"), ("g", uri "http://www.example/foaf-bob"),
                                         ("mbox", uri "mailto:bob@oldcorp.example")]])
example : ex316Req.asQueryRequest.map (fun q => (q.defaultGraphUris.length, q.namedGraphUris.length)) = some (2, 4) := by
  decide +kernel
-- `foaf-susan` is not a graph of the toy service, so the dataset cannot be built: only a failure is allowed.
example : ¬ exEngine.Allowed st0 ex316Req ex316Resp := by decide +kernel
example : exEngine.Allowed st0 ex316Req { status := 500, body := .text "Query Request Refused" } := by decide +kernel

/-- 3.1.7 SELECT with query-only RDF Dataset. -/
def ex317Req : Request := getQ "www.example" ("query=" ++ pPubFrom) [("User-agent", "sparql-client/0.1")]
def ex317Resp : Response :=
  xmlRes (.select ["who", "g", "mbox"] [[("who", plain "Alice Hacker"), ("g", uri "http://www.example/alice"),
                                         ("mbox", uri "mailto:alice@work.example")]])
example : exEngine.Allowed st0 ex317Req ex317Resp := by decide +kernel

/-- 3.1.8 SELECT with ambiguous RDF Dataset: the protocol's dataset wins. -/
def ex318Req : Request :=
  getQ "www.example"
    ("query=" ++ pPubAmbig ++ "&default-graph-uri=http%3A%2F%2Fwww.example%2Fmorepublishers" ++
     "&named-graph-uri=http%3A%2F%2Fwww.example%2Fbob&named-graph-uri=http%3A%2F%2Fwww.example%2Falice")
    [("User-agent", "sparql-client/0.1")]
def ex318Resp : Response :=
  xmlRes (.select ["who", "g", "mbox"]
    [[("who", plain "Bob Hacker"), ("g", uri "http://www.example/bob"), ("mbox", uri "mailto:bob@oldcorp.example")],
     [("who", plain "Alice Hacker"), ("g", uri "http://www.example/alice"), ("mbox", uri "mailto:alice@work.example")]])
/-- What the dataset of the query itself would have produced. -/
def ex318Wrong : Response :=
  xmlRes (.select ["who", "g", "mbox"]
    [[("who", plain "John Hacker"), ("g", uri "http://www.example/john"), ("mbox", uri "mailto:john@home.example")],
     [("who", plain "Susan Hacker"), ("g", uri "http://www.example/susan"), ("mbox", uri "mailto:susan@home.example")]])
example : exEngine.Allowed st0 ex318Req ex318Resp := by decide +kernel
example : ¬ exEngine.Allowed st0 ex318Req ex318Wrong := by decide +kernel
/-- Without the protocol's dataset the query's own would be used (2.1.4). -/
example : exEngine.Allowed st0 { ex318Req with query := some ("query=" ++ pPubAmbig) } ex318Wrong := by
  decide +kernel

/-- 3.1.9 SELECT with malformed query fault: 400. -/
def ex319Req : Request :=
  getQ "www.example" ("query=" ++ pMalformed ++ "&default-graph-uri=http%3A%2F%2Fwww.example%2Fmorepublishers")
    [("User-agent", "sparql-client/0.1")]
def ex319Resp : Response :=
  { status := 400, headers := [("Content-Type", "text/plain; charset=UTF-8")],
    body := .text "4:syntax error, unexpected ORDER, expecting '}'" }
example : exEngine.Allowed st0 ex319Req ex319Resp := by decide +kernel
example : ¬ exEngine.Allowed st0 ex319Req { ex319Resp with status := 500 } := by decide +kernel
example : ¬ exEngine.Allowed st0 ex319Req ex311Resp := by decide +kernel

/-- 3.1.10 SELECT with query request refused fault: 500. -/
def ex3110Req : Request :=
  getQ "www.example" ("query=" ++ pRefused ++ "&default-graph-uri=http%3A%2F%2Fanother.example%2Fprotein-db.rdf")
    [("User-agent", "sparql-client/0.1")]
def ex3110Resp : Response :=
  { status := 500, headers := [("Content-Type", "text/plain")],
    body := .text "SPARQL Processing Service: Query Request Refused" }
example : exEngine.Allowed st0 ex3110Req ex3110Resp := by decide +kernel
example : ¬ exEngine.Allowed st0 ex3110Req (xmlRes (.select ["valence"] [])) := by decide +kernel

/-- 3.1.11 Long SELECT query using POST with URL encoding. -/
def ex3111Req : Request :=
  { method := .post, host := "www.example", path := "/sparql/",
    headers := [("User-agent", "sparql-client/0.1"), ("Content-Type", "application/x-www-form-urlencoded")],
    body := .raw ("query=" ++ pLong ++ "&default-graph-uri=http%3A%2F%2Fanother.example%2Fcalendar.rdf") }
def ex3111Resp : Response :=
  xmlRes (.select ["summary"] [[("summary", plain "Chiefs vs. Cleveland @ Cleveland Stadium")],
                               [("summary", plain "Chiefs vs. Jacksonville @ Arrowhead Stadium")]])
example : ex3111Req.asQueryRequest =
    some ⟨.viaUrlEncodedPost, pLong, ["http://another.example/calendar.rdf"], []⟩ := by decide +kernel
example : exEngine.Allowed st0 ex3111Req ex3111Resp := by decide +kernel

/-- 3.1.12 Long SELECT query using direct POST. -/
def ex3112Req : Request :=
  { method := .post, host := "www.example", path := "/sparql/",
    query := some "default-graph-uri=http%3A%2F%2Fanother.example%2Fcalendar.rdf",
    headers := [("User-agent", "sparql-client/0.1"), ("Content-Type", "application/sparql-query")],
    body := .raw pLongDirect }
example : ex3112Req.asQueryRequest =
    some ⟨.viaPostDirectly, pLongDirect, ["http://another.example/calendar.rdf"], []⟩ := by decide +kernel
example : exEngine.Allowed st0 ex3112Req ex3111Resp := by decide +kernel
/-- The two bindings convey the same query (3.1.12 "The same query used in the previous example"):
both texts are parsed to the same query by the engine. -/
example : (ex3111Req.asQueryRequest.bind fun q => exEngine.parseQuery q.query) =
    (ex3112Req.asQueryRequest.bind fun q => exEngine.parseQuery q.query) := by decide +kernel
example : (ex3111Req.asQueryRequest.map fun q => (q.defaultGraphUris, q.namedGraphUris)) =
    (ex3112Req.asQueryRequest.map fun q => (q.defaultGraphUris, q.namedGraphUris)) := by decide +kernel
