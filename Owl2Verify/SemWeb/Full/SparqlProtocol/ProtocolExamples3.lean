import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolExamples2

/-!
# SPARQL 1.1 Protocol: examples 3.2.1 to 3.2.6 and rules

Each request and response trace is encoded as a `Request` / `Response`; the request is classified
by `Request.asQueryRequest` / `asUpdateRequest`, the response is checked by `Engine.Allowed` for the
toy engine of `ProtocolToy`, and wrong responses are refused.  The document abbreviates long
query strings as "EncodedQuery"; those examples use numbered placeholders (see `ProtocolToy`).
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.SparqlProtocol


/-- 3.2.1 UPDATE using URL-encoded parameters. -/
def ex321Req : Request :=
  { method := .post, host := "localhost:8888", path := "/test",
    headers := [("Accept", "text/plain"), ("Content-Length", "62"),
                ("Content-Type", "application/x-www-form-urlencoded")],
    body := .raw ("update=" ++ enc321) }
example : pctEncode u1 = enc321 := by decide +kernel
example : ex321Req.asUpdateRequest = some ⟨.viaUrlEncodedPost, u1, [], []⟩ := by decide +kernel
example : ex321Req.asQueryRequest = none := by decide +kernel
/-- The body is 62 octets, as the trace says. -/
example : ex321Req.contentLengthOk = true := by decide +kernel
example : exEngine.Allowed st0 ex321Req { status := 204 } := by decide +kernel
/-- The effect: the triple `<a> <p> <b>` resolved against the base IRI. -/
example : exEngine.exchangeOk st0 ex321Req { status := 204 } { default := [tripleOf "a" "p" "b"] } = true := by
  decide +kernel
example : tripleOf "a" "p" "b" = tr (uri "http://localhost:8888/a") (uri "http://localhost:8888/p") (uri "http://localhost:8888/b") := by
  decide +kernel

/-- 3.2.2 UPDATE using POST directly. -/
def ex322Req : Request :=
  { method := .post, host := "localhost:8888", path := "/test",
    headers := [("Accept", "*/*"), ("Content-Type", "application/sparql-update"), ("Content-Length", "27")],
    body := .raw u1 }
example : ex322Req.asUpdateRequest = some ⟨.viaPostDirectly, u1, [], []⟩ := by decide +kernel
example : ex322Req.contentLengthOk = true := by decide +kernel
/-- 2.2.1 and 2.2.2 convey the same update. -/
example : (ex321Req.asUpdateRequest.map (·.update)) = (ex322Req.asUpdateRequest.map (·.update)) := by decide +kernel

/-- 3.2.3 UPDATE specifying dataset and using POST directly. -/
def ex323Req : Request :=
  { method := .post, host := "localhost:8888", path := "/test",
    query := some "using-graph-uri=http%3A%2F%2Flocalhost%3A8888%2Fpeople",
    headers := [("Accept", "*/*"), ("Content-Type", "application/sparql-update"), ("Content-Length", "136")],
    body := .raw qUpd3 }
example : ex323Req.asUpdateRequest = some ⟨.viaPostDirectly, qUpd3, ["http://localhost:8888/people"], []⟩ := by
  decide +kernel
example : ex323Req.contentLengthOk = true := by decide +kernel
example : exEngine.Allowed st0 ex323Req { status := 204 } := by decide +kernel
/-- 2.2.3: the `using-graph-uri` becomes a `USING` clause of the operation. -/
example : (ex323Req.asUpdateRequest.bind fun u => (exEngine.parseUpdate u.update).map (effectiveUpdateOps u)) =
    some [{ text := qUpd3, usingGraphs := ["http://localhost:8888/people"] }] := by decide +kernel

/-- 3.2.4 Multi-operation UPDATE using URL-encoded parameters. -/
def ex324Req : Request :=
  { method := .post, host := "localhost:8888", path := "/test",
    headers := [("Accept", "*/*"), ("Content-Type", "application/x-www-form-urlencoded"), ("Content-Length", "130")],
    body := .raw ("update=" ++ enc324) }
example : pctEncode (u4a ++ " ;\n" ++ u4b) = enc324 := by decide +kernel
example : ex324Req.asUpdateRequest = some ⟨.viaUrlEncodedPost, u4a ++ " ;\n" ++ u4b, [], []⟩ := by decide +kernel
example : ex324Req.contentLengthOk = true := by decide +kernel
/-- The two operations delete then insert: from `<a> <p> <old>` to `<a> <p> <new>`. -/
example : exEngine.exchangeOk { default := [tripleOf "a" "p" "old"] } ex324Req { status := 204 }
    { default := [tripleOf "a" "p" "new"] } = true := by decide +kernel
example : exEngine.exchangeOk { default := [tripleOf "a" "p" "old"] } ex324Req { status := 204 }
    { default := [tripleOf "a" "p" "old"] } = false := by decide +kernel

/-- 3.2.5 Multi-operation UPDATE specifying dataset and using URL-encoded parameters. -/
def ex325Req : Request :=
  { method := .post, host := "localhost:8888", path := "/test",
    headers := [("Accept", "*/*"), ("Content-Type", "application/x-www-form-urlencoded"), ("Content-Length", "130")],
    body := .raw ("using-named-graph-uri=http%3A%2F%2Flocalhost%3A8888%2Falice%2Ffoaf.rdf&" ++
      "using-named-graph-uri=http%3A%2F%2Flocalhost%3A8888%2Feve%2Ffoaf.rdf&update=EncodedUpdate325") }
example : ex325Req.asUpdateRequest = some ⟨.viaUrlEncodedPost, "EncodedUpdate325", [],
    ["http://localhost:8888/alice/foaf.rdf", "http://localhost:8888/eve/foaf.rdf"]⟩ := by decide +kernel
/-- The trace's `Content-Length: 130` is the length of the previous example's body: the body shown is
longer (see Observations). -/
example : { ex325Req with body := .raw body325 }.contentLengthOk = false := by decide +kernel
example : byteLength body325 = 457 := by decide +kernel
example : exEngine.Allowed st0 ex325Req { status := 204 } := by decide +kernel

/-- 3.2.6 Multi-operation UPDATE specifying dataset and using POST directly. -/
def ex326Req : Request :=
  { method := .post, host := "localhost:8888", path := "/test",
    query := some "using-named-graph-uri=http%3A%2F%2Flocalhost%3A8888%2Falice%2Ffoaf.rdf&using-named-graph-uri=http%3A%2F%2Flocalhost%3A8888%2Feve%2Ffoaf.rdf",
    headers := [("Accept", "*/*"), ("Content-Type", "application/sparql-update"), ("Content-Length", "190")],
    body := .raw qUpd5 }
example : ex326Req.asUpdateRequest = some ⟨.viaPostDirectly, qUpd5, [],
    ["http://localhost:8888/alice/foaf.rdf", "http://localhost:8888/eve/foaf.rdf"]⟩ := by decide +kernel
example : ex326Req.contentLengthOk = true := by decide +kernel
/-- 3.2.5 and 3.2.6 convey the same update request: same dataset parameters, same operations. -/
example : (ex325Req.asUpdateRequest.map fun u => (u.usingGraphUris, u.usingNamedGraphUris)) =
    (ex326Req.asUpdateRequest.map fun u => (u.usingGraphUris, u.usingNamedGraphUris)) := by decide +kernel
example : (ex325Req.asUpdateRequest.bind fun u => exEngine.parseUpdate u.update) =
    (ex326Req.asUpdateRequest.bind fun u => exEngine.parseUpdate u.update) := by decide +kernel

/-! ### Rules of 2.2.3 and the failure codes, on derived requests (not from the document) -/

/-- 2.2.3: `using-graph-uri` together with an operation that has a `WITH` clause is an error. -/
def exConflictReq : Request :=
  { method := .post, host := "localhost:8888", path := "/test",
    query := some "using-graph-uri=http%3A%2F%2Flocalhost%3A8888%2Fpeople",
    headers := [("Content-Type", "application/sparql-update")], body := .raw uWith }
example : ¬ exEngine.Allowed st0 exConflictReq { status := 204 } := by decide +kernel
example : exEngine.Allowed st0 exConflictReq { status := 400 } := by decide +kernel
example : exEngine.Allowed st0 { exConflictReq with query := none } { status := 204 } := by decide +kernel

/-- 2.2.5: an update string that does not parse is answered with a failure; 400 is recommended. -/
def exBadUpdateReq : Request := { exConflictReq with query := none, body := .raw "INSERT DATA {" }
example : ¬ exEngine.Allowed st0 exBadUpdateReq { status := 200 } := by decide +kernel
example : exEngine.Allowed st0 exBadUpdateReq { status := 400 } := by decide +kernel
example : exEngine.Allowed st0 exBadUpdateReq { status := 500 } := by decide +kernel
example : exEngine.updateResponseRecommended st0 ⟨.viaPostDirectly, "INSERT DATA {", [], []⟩ { status := 400 } = true := by
  decide +kernel
example : exEngine.updateResponseRecommended st0 ⟨.viaPostDirectly, "INSERT DATA {", [], []⟩ { status := 500 } = false := by
  decide +kernel

/-- 2.1.6: a 3XX is allowed but not recommended. -/
example : exEngine.Allowed st0 ex311Req { status := 303 } := by decide +kernel
example : exEngine.queryResponseRecommended ⟨.viaGet, qCreator, [], []⟩ { status := 303 } = false := by decide +kernel

/-- 2.1.6: the content type must be the media type of the body's format. -/
example : ¬ exEngine.Allowed st0 ex311Req { ex311Resp with headers := [("Content-Type", "text/plain")] } := by
  decide +kernel
example : exEngine.Allowed st0 ex311Req { ex311Resp with headers := [("Content-Type", "Application/SPARQL-Results+XML; charset=utf-8")] } := by
  decide +kernel

/-- 2.1.1: a GET with a body is not a query request; 2.1.2: a POST with the wrong content type is not
either. -/
example : { ex311Req with body := .raw "x" }.asQueryRequest = none := by decide +kernel
example : { ex3111Req with headers := [("Content-Type", "text/plain")] }.asQueryRequest = none := by decide +kernel
/-- 2.1.3: the query string of a direct POST must not carry `query`; a non-UTF-8 charset is invalid. -/
example : { ex3112Req with query := some "query=x" }.asQueryRequest = none := by decide +kernel
example : { ex3112Req with headers := [("Content-Type", "application/sparql-query; charset=ISO-8859-1")] }.asQueryRequest = none := by
  decide +kernel
example : { ex3112Req with headers := [("Content-Type", "application/sparql-query; charset=UTF-8")] }.asQueryRequest.isSome = true := by
  decide +kernel
/-- 2.1: exactly one `query`. -/
example : (getQ "h" "query=a&query=b").asQueryRequest = none := by decide +kernel
example : (getQ "h" "default-graph-uri=a").asQueryRequest = none := by decide +kernel
/-- 2.2: only POST. -/
example : { ex322Req with method := .get }.asUpdateRequest = none := by decide +kernel

/-- A request that fits both a query and an update binding (a form body with both parameters):
the protocol does not say which it is (Observations). -/
def exBothReq : Request :=
  { method := .post, host := "h", headers := [("Content-Type", "application/x-www-form-urlencoded")],
    body := .raw "query=ASK&update=CLEAR" }
example : exBothReq.asQueryRequest.isSome = true ∧ exBothReq.asUpdateRequest.isSome = true := by decide +kernel

/-- 2.3: the base IRI is the embedded `BASE`, else the service's. -/
example : effectiveBase exEngine none = "http://localhost:8888/test" := rfl
example : effectiveBase exEngine (some "http://x.example/") = "http://x.example/" := rfl
example : resolveIri resolveSimple exEngine none "a" = "http://localhost:8888/a" := by decide +kernel

/-- 5 Conformance: part statuses. -/
example : partStatus "3" = some .informative := rfl
example : partStatus "2" = some .normative := rfl


end Owl2Verify.SemWeb.Full.SparqlProtocol
