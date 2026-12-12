import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolExamples1
import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolHttp
import Owl2Verify.SemWeb.Full.SparqlProtocol.GraphStoreExamples
import Owl2Verify.SemWeb.Full.SparqlProtocol.GraphStoreAllowed
import Owl2Verify.SemWeb.Full.SparqlProtocol.Multipart

/-!
# Checks for the completion pass (December 2026)

Expected values come from the text of the documents: RFC 3986 5.4 (reference resolution
examples), RFC 2616 3.9 and 14.1 (quality values, the `Accept` examples), RFC 2616 6.1.1 (status
codes), RFC 3987 3.1 and 3.2.1 (the u-umlaut example, read in the IRI-to-URI direction), the
UTF-8 escapes of the kanji in the trace of Protocol 3.1.13, and the status-code sentences of the
Graph Store HTTP Protocol.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-! ## RFC 2616 6.1.1 status codes -/

example : Status.definedInRfc2616 204 = true := by decide
example : Status.definedInRfc2616 307 = true := by decide
example : Status.definedInRfc2616 306 = false := by decide
/-- 422 (used by GSP 5.7) is not an RFC 2616 code (Observation 20). -/
example : Status.definedInRfc2616 422 = false := by decide
example : Status.definedInRfc2616 431 = false := by decide
example : Status.wellFormed 431 = true := by decide
example : Status.cls 431 = 4 := by decide

/-! ## RFC 2616 3.9 and 14.1 -/

example : parseQValue? "0.5".toList = some 500 := by decide
example : parseQValue? "0.123".toList = some 123 := by decide
example : parseQValue? "1.000".toList = some 1000 := by decide
example : parseQValue? "1".toList = some 1000 := by decide
example : parseQValue? "0".toList = some 0 := by decide
example : parseQValue? "1.5".toList = none := by decide
example : parseQValue? "0.1234".toList = none := by decide

/-- RFC 2616 14.1: "Accept: text/*;q=0.3, text/html;q=0.7, text/html;level=1,
text/html;level=2;q=0.4, */*;q=0.5 would cause the following values to be associated:
text/html;level=1 = 1, text/html = 0.7, text/plain = 0.3, image/jpeg = 0.5,
text/html;level=2 = 0.4, text/html;level=3 = 0.7". -/
def rfcAccept : String :=
  "text/*;q=0.3, text/html;q=0.7, text/html;level=1, text/html;level=2;q=0.4, */*;q=0.5"
example : acceptQuality (some rfcAccept) "text/html;level=1" = 1000 := by decide +kernel
example : acceptQuality (some rfcAccept) "text/html" = 700 := by decide +kernel
example : acceptQuality (some rfcAccept) "text/plain" = 300 := by decide +kernel
example : acceptQuality (some rfcAccept) "image/jpeg" = 500 := by decide +kernel
example : acceptQuality (some rfcAccept) "text/html;level=2" = 400 := by decide +kernel
example : acceptQuality (some rfcAccept) "text/html;level=3" = 700 := by decide +kernel
/-- "Accept: audio/*; q=0.2, audio/basic": audio/basic preferred, other audio at 0.2. -/
example : acceptQuality (some "audio/*; q=0.2, audio/basic") "audio/basic" = 1000 := by decide +kernel
example : acceptQuality (some "audio/*; q=0.2, audio/basic") "audio/mpeg" = 200 := by decide +kernel
example : acceptQuality (some "audio/*; q=0.2, audio/basic") "text/plain" = 0 := by decide +kernel
/-- No `Accept` header: "it is assumed that the client accepts all media types". -/
example : acceptQuality none "application/n-triples" = 1000 := by decide +kernel
/-- The `charset` parameter of a range is not compared (modelling note in `MediaRange.matches`). -/
example : acceptQuality (some "text/turtle; charset=utf-8") "text/turtle" = 1000 := by decide +kernel

/-! ## RFC 3986 5.4 reference resolution examples (base `http://a/b/c/d;p?q`) -/

def rfcBase : String := "http://a/b/c/d;p?q"

/-- 5.4.1 Normal Examples. -/
def rfcNormal : List (String × String) :=
  [("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"), ("g/", "http://a/b/c/g/"),
   ("/g", "http://a/g"), ("//g", "http://g"), ("?y", "http://a/b/c/d;p?y"),
   ("g?y", "http://a/b/c/g?y"), ("#s", "http://a/b/c/d;p?q#s"), ("g#s", "http://a/b/c/g#s"),
   ("g?y#s", "http://a/b/c/g?y#s"), (";x", "http://a/b/c/;x"), ("g;x", "http://a/b/c/g;x"),
   ("g;x?y#s", "http://a/b/c/g;x?y#s"), ("", "http://a/b/c/d;p?q"), (".", "http://a/b/c/"),
   ("./", "http://a/b/c/"), ("..", "http://a/b/"), ("../", "http://a/b/"),
   ("../g", "http://a/b/g"), ("../..", "http://a/"), ("../../", "http://a/"),
   ("../../g", "http://a/g")]

/-- 5.4.2 Abnormal Examples. -/
def rfcAbnormal : List (String × String) :=
  [("../../../g", "http://a/g"), ("../../../../g", "http://a/g"), ("/./g", "http://a/g"),
   ("/../g", "http://a/g"), ("g.", "http://a/b/c/g."), (".g", "http://a/b/c/.g"),
   ("g..", "http://a/b/c/g.."), ("..g", "http://a/b/c/..g"), ("./../g", "http://a/b/g"),
   ("./g/.", "http://a/b/c/g/"), ("g/./h", "http://a/b/c/g/h"), ("g/../h", "http://a/b/c/h"),
   ("g;x=1/./y", "http://a/b/c/g;x=1/y"), ("g;x=1/../y", "http://a/b/c/y"),
   ("g?y/./x", "http://a/b/c/g?y/./x"), ("g?y/../x", "http://a/b/c/g?y/../x"),
   ("g#s/./x", "http://a/b/c/g#s/./x"), ("g#s/../x", "http://a/b/c/g#s/../x"),
   -- "http:g" = "http:g" for strict parsers
   ("http:g", "http:g")]

example : rfcNormal.all (fun p => rfc3986Resolve rfcBase p.1 == p.2) = true := by decide +kernel
example : rfcAbnormal.all (fun p => rfc3986Resolve rfcBase p.1 == p.2) = true := by decide +kernel
/-- 5.2.4: the two traced examples of `remove_dot_segments`. -/
example : removeDotSegments "/a/b/c/./../../g" = "/a/g" := by decide +kernel
example : removeDotSegments "mid/content=5/../6" = "mid/6" := by decide +kernel
/-- Appendix B: the components of `http://www.ics.uci.edu/pub/ietf/uri/#Related`. -/
example : parseURIRef "http://www.ics.uci.edu/pub/ietf/uri/#Related" =
    { scheme := some "http", authority := some "www.ics.uci.edu", path := "/pub/ietf/uri/",
      query := none, fragment := some "Related" } := by decide +kernel

/-! ## Protocol 2.3 with RFC 3986 resolution -/

/-- The toy service of Section 3 has base `http://localhost:8888/test`; the triple of example 3.2.1
`<a> <p> <b>` resolves as with the stand-in resolver used there. -/
example : resolveRfc3986 exEngine none "a" = "http://localhost:8888/a" := by decide +kernel
example : resolveRfc3986 exEngine none "a" = resolveIri resolveSimple exEngine none "a" := by decide +kernel
example : resolveRfc3986 exEngine (some "http://x.example/dir/") "../b" = "http://x.example/b" := by decide +kernel

/-! ## RFC 3987 3.1: IRI to URI -/

/-- RFC 3987 3.2.1 example, read from step 5 back to step 1: `D&#xFC;rst` is `D%C3%BCrst`. -/
example : iriToUri "http://www.example.org/Dürst" = "http://www.example.org/D%C3%BCrst" := by decide +kernel
/-- RFC 3987 3.1: "http://r&#xE9;sum&#xE9;.example.org" converts (without ToASCII) to
"http://r%C3%A9sum%C3%A9.example.org". -/
example : iriToUri "http://résumé.example.org" = "http://r%C3%A9sum%C3%A9.example.org" := by decide +kernel
/-- Protocol 3.1.13: `食べる` is sent as `%E9%A3%9F%E3%81%B9%E3%82%8B`. -/
example : iriToUri "kanji.ttl#食べる" = "kanji.ttl#%E9%A3%9F%E3%81%B9%E3%82%8B" := by decide +kernel
/-- "The mapping is also an identity transformation for URIs". -/
example : iriToUri "http://a/b/c/d;p?q" = "http://a/b/c/d;p?q" := by decide +kernel

/-! ## Protocol: status codes, dataset refusal, content negotiation, client encoding -/

/-- 3.1.1: the document's response is allowed also under the HTTP status-code rule. -/
example : exEngine.AllowedHttp st0 ex311Req ex311Resp := by decide +kernel
/-- A 2XX code that RFC 2616 does not define is allowed by `Allowed` but not by `AllowedHttp`. -/
example : exEngine.Allowed st0 ex311Req { ex311Resp with status := 299 } := by decide +kernel
example : ¬ exEngine.AllowedHttp st0 ex311Req { ex311Resp with status := 299 } := by decide +kernel

/-- 2.1.4: a service that does not allow protocol clients to specify the dataset may answer the
request of 3.1.2 (which carries `default-graph-uri`) with 400. -/
def exEngineNoDs : Engine := { exEngine with allowsClientDataset := false }
example : (ex312Req.asQueryRequest.map fun q => exEngineNoDs.datasetRefusal q { status := 400 }) = some true := by
  decide +kernel
example : exEngineNoDs.Allowed st0 ex312Req { status := 400 } := by decide +kernel
/-- Without a protocol dataset (3.1.1) there is nothing to refuse. -/
example : (ex311Req.asQueryRequest.map fun q => exEngineNoDs.datasetRefusal q { status := 400 }) = some false := by
  decide +kernel

/-- 2.1.5 with quality values: `text/turtle;q=0` refuses Turtle although the range is listed. -/
def exQReq : Request := { ex311Req with headers := [("Accept", "text/turtle;q=0, */*;q=0.1")] }
example : respectsAcceptQ exQReq (okResp "text/turtle" (.graph .turtle [])) = false := by decide +kernel
example : respectsAcceptQ exQReq (okResp "application/rdf+xml" (.graph .rdfxml [])) = true := by decide +kernel
/-- The `q`-blind check of the first version accepts the Turtle answer. -/
example : respectsAccept exQReq (okResp "text/turtle" (.graph .turtle [])) = true := by decide +kernel

/-- 2.1.1: the traces of 3.1.1 and 3.1.2 are percent-encoded; a raw space is not. -/
example : ex311Req.clientEncodingOk = true := by decide +kernel
example : ex312Req.clientEncodingOk = true := by decide +kernel
example : (getQ "www.example" "query=SELECT * WHERE {}").clientEncodingOk = false := by decide +kernel

/-! ## Graph Store HTTP Protocol: the relation `gsAllowed` -/

/-- The reference handler's answers to the examples are allowed (instances of `gsHandle_allowed`,
also computed). -/
example : gsAllowed cfgG stG ex41 (gsHandle cfgG stG ex41).1 (gsHandle cfgG stG ex41).2 = true := by
  decide +kernel
example : gsAllowed cfgS stG ex42a (gsHandle cfgS stG ex42a).1 (gsHandle cfgS stG ex42a).2 = true :=
  gsHandle_allowed _ _ _

/-- 5.2: GET without `Accept` must be one of RDF/XML, Turtle, N-Triples: JSON-LD is refused, Turtle
allowed. -/
def exGetNoAccept : Request := gsReq .get "/rdf-graph-store" (some "default")
example : gsAllowed cfgS stG exGetNoAccept { status := 200, payload := some [tC], format := some "application/ld+json" } stG
    = false := by decide +kernel
example : gsAllowed cfgS stG exGetNoAccept { status := 200, payload := some [tC], format := some "text/turtle" } stG
    = true := by decide +kernel
/-- 5.2: the payload must be the graph. -/
example : gsAllowed cfgS stG exGetNoAccept { status := 200, payload := some [tA], format := some "text/turtle" } stG
    = false := by decide +kernel
/-- 5.1: GET of missing content must be 404; 500 is refused. -/
def exGetMissing : Request := gsReq .get "/rdf-graph-store" (some "graph=urn:nothing")
example : gsAllowed cfgS stG exGetMissing { status := 404 } stG = true := by decide +kernel
example : gsAllowed cfgS stG exGetMissing { status := 500 } stG = false := by decide +kernel
/-- 5.2: 406 with an `Accept` header the server could satisfy is allowed (SHOULD-level rule) but not
recommended; with an unsatisfiable `Accept` it is recommended. -/
example : gsAllowed cfgS stG ex42b { status := 406 } stG = true := by decide +kernel
example : gsRecommended cfgS stG ex42b { status := 406 } stG = false := by decide +kernel
def exGetNQ : Request := gsReq .get "/rdf-graph-store" (some "default") [("Accept", "application/n-quads")]
example : gsRecommended cfgS stG exGetNQ (gsHandle cfgS stG exGetNQ).1 stG = true := by decide +kernel
/-- 5.6: an answer to HEAD with a message body is refused. -/
def exHead : Request := gsReq .head "/rdf-graph-store" (some "default") accTtl
example : gsAllowed cfgS stG exHead { status := 200, payload := some [tC], format := some "text/turtle" } stG
    = false := by decide +kernel
example : gsAllowed cfgS stG exHead { status := 200, format := some "text/turtle" } stG = true := by decide +kernel

/-- 5.3: PUT replacing existing content may answer 200 or 204, not 201; PUT creating content must
answer 201. -/
def exPutOld : Request := putReq ("graph=" ++ pctEncode otherG) "DOC-A"
def exPutNew : Request := putReq "graph=urn:new" "DOC-A"
example : gsAllowed cfgS stG exPutOld { status := 200 } (stG.setNamed otherG [tA]) = true := by decide +kernel
example : gsAllowed cfgS stG exPutOld { status := 201 } (stG.setNamed otherG [tA]) = false := by decide +kernel
example : gsAllowed cfgS stG exPutNew { status := 201 } (stG.setNamed "urn:new" [tA]) = true := by decide +kernel
example : gsAllowed cfgS stG exPutNew { status := 200 } (stG.setNamed "urn:new" [tA]) = false := by decide +kernel
/-- 5.3: a 201 that did not store the payload is refused; an error that changes nothing is allowed. -/
example : gsAllowed cfgS stG exPutNew { status := 201 } stG = false := by decide +kernel
example : gsAllowed cfgS stG exPutNew { status := 409 } stG = true := by decide +kernel
/-- 5.1: an unsupported content type must be 415, not 400. -/
def exPutBadType : Request := gsReq .put "/rdf-graph-store" (some "graph=urn:g") [("Content-Type", "text/x-unknown")] (.raw "DOC-A")
example : gsAllowed cfgS stG exPutBadType { status := 415 } stG = true := by decide +kernel
example : gsAllowed cfgS stG exPutBadType { status := 400 } stG = false := by decide +kernel
/-- 5.1: 422 is not an HTTP/1.1 code, so it is refused outside PATCH. -/
example : gsAllowed cfgS stG exPutNew { status := 422 } stG = false := by decide +kernel

/-- 5.4: success is 200/204 with the content deleted, or 202 ("not yet enacted"); a 204 that keeps
the content is refused; missing content must be 404. -/
def exDel : Request := gsReq .delete "/rdf-graph-store" (some ("graph=" ++ pctEncode otherG))
example : gsAllowed cfgS stG exDel { status := 200 } (stG.removeNamed otherG) = true := by decide +kernel
example : gsAllowed cfgS stG exDel { status := 202 } stG = true := by decide +kernel
example : gsAllowed cfgS stG exDel { status := 204 } stG = false := by decide +kernel
example : gsAllowed cfgS stG (gsReq .delete "/rdf-graph-store" (some "graph=urn:nothing")) { status := 204 } stG
    = false := by decide +kernel
/-- 5.4: the overridden DELETE answered with 403 is the recommended answer. -/
def stP : GraphStore := { default := [], named := [("http://example.com/rdf-graphs/protected", [tA])] }
def exDelP : Request := gsReq .delete "/rdf-graphs/protected"
example : gsRecommended cfgG stP exDelP (gsHandle cfgG stP exDelP).1 (gsHandle cfgG stP exDelP).2 = true := by
  decide +kernel
example : gsRecommended cfgG stP exDelP { status := 500 } stP = false := by decide +kernel

/-- 5.5: POST to a graph that does not exist: the reference handler's 404 is allowed, and so is
the `INSERT DATA` effect (the graph is created) (Observation 15); a 204 that changes nothing is
refused. -/
def exPostMissing : Request := gsReq .post "/rdf-graph-store" (some "graph=urn:nothing") ctTtl (.raw "DOC-A")
example : gsAllowed cfgS stG exPostMissing { status := 404 } stG = true := by decide +kernel
example : gsAllowed cfgS stG exPostMissing { status := 201 } (stG.setNamed "urn:nothing" [tA]) = true := by
  decide +kernel
example : gsAllowed cfgS stG exPostMissing { status := 204 } stG = false := by decide +kernel
/-- 5.5: POST to the Graph Store: the new graph must be new and hold the payload; 201 with
`Location` different from the request IRI is the recommended answer. -/
example : gsRecommended cfgG stG ex55 (gsHandle cfgG stG ex55).1 (gsHandle cfgG stG ex55).2 = true := by
  decide +kernel
def newG : IRI := "http://example.com/rdf-graphs/newGraph1"
example : gsAllowed cfgG stG ex55 { status := 201, location := some newG } (stG.setNamed newG [tA]) = true := by
  decide +kernel
/-- Reusing an existing graph's IRI is refused; so is a success without a returned IRI. -/
example : gsAllowed cfgG stG ex55 { status := 201, location := some empl } (stG.setNamed empl [tA]) = false := by
  decide +kernel
example : gsAllowed cfgG stG ex55 { status := 201 } stG = false := by decide +kernel
/-- 5.5: a 200 instead of 201 is allowed (lower-case "should") but not recommended. -/
example : gsAllowed cfgG stG ex55 { status := 200, location := some newG } (stG.setNamed newG [tA]) = true := by
  decide +kernel
example : gsRecommended cfgG stG ex55 { status := 200, location := some newG } (stG.setNamed newG [tA]) = false := by
  decide +kernel
/-- 5.5: empty POST to the Graph Store: 204 without a new graph is allowed (Observation 16). -/
def exPostStoreEmpty : Request := gsReq .post "/rdf-graphs" none ctTtl (.raw "")
example : gsAllowed cfgG stG exPostStoreEmpty { status := 204 } stG = true := by decide +kernel
example : gsAllowed cfgG stG exPostStoreEmpty { status := 201, location := some newG } (stG.setNamed newG []) = true := by
  decide +kernel

/-- 5.1 / 4.2: an unknown method with a non-absolute `graph` value may get 400 or 405 (both MUSTs
apply, Observation 23); 501 is refused on the reading of Observation 14. -/
def exPropfindRel : Request := gsReq (.other "PROPFIND") "/rdf-graph-store" (some "graph=rel")
example : gsAllowed cfgS stG exPropfindRel { status := 400 } stG = true := by decide +kernel
example : gsAllowed cfgS stG exPropfindRel { status := 405 } stG = true := by decide +kernel
example : gsAllowed cfgS stG exPropfindRel { status := 501 } stG = false := by decide +kernel
/-- A GET with a non-absolute `graph` value must be 400. -/
example : gsAllowed cfgS stG ex42c { status := 405 } stG = false := by decide +kernel
/-- Methods on the Graph Store IRI other than POST are not defined: anything is allowed. -/
example : gsAllowed cfgS stG (gsReq .delete "/rdf-graph-store") { status := 204 } {} = true := by decide +kernel

/-- Section 6: the PUT refused by the policy may be 401 or 403 (recommended), or any failure. -/
def exSecret : Request := gsReq .put "/rdf-graphs/secret" none ctTtl (.raw "DOC-A")
example : gsRecommended cfgG stG exSecret { status := 401 } stG = true := by decide +kernel
example : gsAllowed cfgG stG exSecret { status := 500 } stG = true := by decide +kernel
example : gsRecommended cfgG stG exSecret { status := 500 } stG = false := by decide +kernel

/-- 5.7: PATCH touching another graph: 422 is allowed and recommended; applying it is refused. -/
example : gsRecommended cfgS stG (patchReq gsUpdOther) { status := 422 } stG = true := by decide +kernel
example : gsAllowed cfgS stG (patchReq gsUpdOther) { status := 204 } (stG.setNamed "urn:other" [tB]) = false := by
  decide +kernel
example : gsAllowed cfgS stG (patchReq gsUpdA) (gsHandle cfgS stG (patchReq gsUpdA)).1
    (gsHandle cfgS stG (patchReq gsUpdA)).2 = true := by decide +kernel

/-- 5.5: the `INSERT DATA` request of the document has the effect `insertDataStore`, on every store,
also for a graph that does not exist. -/
theorem postOps_insertDataStore (st : GraphStore) (g : IRI) (P : Graph) :
    GSOp.execSeq (postOps (.named g) P) st = some (insertDataStore st (.named g) P) := by
  simp only [postOps, GSOp.execSeq, GSOp.exec, insertDataStore]
  cases st.get g <;> rfl

/-- 5.5: answering POST to a named graph with 201 and the `INSERT DATA` effect is always allowed
for a payload that parses to `P` in its only allowed way. -/
theorem post_insert_data_allowed (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (P : Graph)
    (hp : payloadOutcomes cfg r.payload = [.ok P]) :
    gsPostOk cfg st r (.named g) { status := 201 } (insertDataStore st (.named g) P) = true := by
  simp [gsPostOk, hp, postOutcomeOk, sameb_self, Status.is2xx]

/-! ## RFC 2046 / RFC 2388 multipart bodies -/

/-- The RFC 2046 5.1.1 example ("simple boundary"): two parts, the first implicitly typed and not
ending with a line break, the second explicitly typed and ending with one; preamble and epilogue
are ignored. -/
def rfc2046Body : String :=
  "This is the preamble.  It is to be ignored, though it\r\nis a handy place for composition agents to include an\r\nexplanatory note to non-MIME conformant readers.\r\n\r\n" ++
  "--simple boundary\r\n\r\nThis is implicitly typed plain US-ASCII text.\r\nIt does NOT end with a linebreak.\r\n" ++
  "--simple boundary\r\nContent-type: text/plain; charset=us-ascii\r\n\r\nThis is explicitly typed plain US-ASCII text.\r\nIt DOES end with a linebreak.\r\n\r\n" ++
  "--simple boundary--\r\n\r\nThis is the epilogue.  It is also to be ignored.\r\n"
example : boundaryOf? "multipart/mixed; boundary=\"simple boundary\"" = some "simple boundary" := by decide +kernel
example : boundaryOk "simple boundary" = true := by decide +kernel
/-- "boundary=gc0pJq0M:08jU534c0p" is a valid boundary value once quoted (the colon is a bchar). -/
example : boundaryOk "gc0pJq0M:08jU534c0p" = true := by decide +kernel
example : boundaryOk "ends with space " = false := by decide +kernel
example : decodeMultipart "simple boundary" rfc2046Body =
    some [{ contentType := none, filename := none,
            body := "This is implicitly typed plain US-ASCII text.\r\nIt does NOT end with a linebreak." },
          { contentType := some "text/plain; charset=us-ascii", filename := none,
            body := "This is explicitly typed plain US-ASCII text.\r\nIt DOES end with a linebreak.\r\n" }] := by
  decide +kernel
/-- A body without the close-delimiter is malformed. -/
example : decodeMultipart "x" "--x\r\n\r\nabc" = none := by decide +kernel

/-- Graph Store 5.5 with a raw `multipart/form-data` body: two RDF documents, the second typed by
its file name (`Content-Disposition: form-data; name="files"; filename="b.ttl"`); the decoded request
merges both into the default graph, as the pre-parsed example of `GraphStoreExamples` does. -/
def formBody : String :=
  "--AaB03x\r\nContent-Disposition: form-data; name=\"files\"; filename=\"a.ttl\"\r\nContent-Type: text/turtle\r\n\r\nDOC-A" ++
  "\r\n--AaB03x\r\nContent-Disposition: form-data; name=\"files\"; filename=\"b.ttl\"\r\n\r\nDOC-B\r\n--AaB03x--\r\n"
def exFormRaw : Request :=
  gsReq .post "/rdf-graph-store" (some "default") [("Content-Type", "multipart/form-data; boundary=AaB03x")] (.raw formBody)
example : (exFormRaw.decodeForm.map (·.body)) =
    some (.multipart [⟨some "text/turtle", some "a.ttl", "DOC-A"⟩, ⟨none, some "b.ttl", "DOC-B"⟩]) := by decide +kernel
example : (gsHandleRaw cfgS stG exFormRaw).2.default = [tC, tA, tB] := by decide +kernel
example : gsAllowedRaw cfgS stG exFormRaw (gsHandleRaw cfgS stG exFormRaw).1 (gsHandleRaw cfgS stG exFormRaw).2 = true :=
  gsHandleRaw_allowed _ _ _
/-- A form body without its close-delimiter must be answered with 400 (5.1). -/
def exFormBad : Request := { exFormRaw with body := .raw "--AaB03x\r\n\r\nDOC-A" }
example : (gsHandleRaw cfgS stG exFormBad).1.status = 400 := by decide +kernel
example : gsAllowedRaw cfgS stG exFormBad { status := 204 } (stG) = false := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlProtocol
