import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolToy

/-!
# SPARQL 1.1 Protocol: examples 3.1.1 and 3.1.2

Each request and response trace is encoded as a `Request` / `Response`; the request is classified
by `Request.asQueryRequest` / `asUpdateRequest`, the response is checked by `Engine.Allowed` for the
toy engine of `ProtocolToy`, and wrong responses are refused.  The document abbreviates long
query strings as "EncodedQuery"; those examples use numbered placeholders (see `ProtocolToy`).
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-! ### 3.1 Examples of SPARQL Query -/

/-- 3.1.1 SELECT with service-supplied RDF Dataset. -/
def ex311Req : Request := getQ "www.example" ("query=" ++ enc311) [("User-agent", "my-sparql-client/0.1")]
def ex311Resp : Response := xmlRes (.select ["book", "who"] [[("book", book5), ("who", anon5)]])

example : pctEncode qCreator = enc311 := by decide +kernel
example : ex311Req.asQueryRequest = some ⟨.viaGet, qCreator, [], []⟩ := by decide +kernel
example : exEngine.Allowed st0 ex311Req ex311Resp := by decide +kernel

/-- 3.1.2 SELECT with simple RDF Dataset. -/
def ex312Req : Request :=
  getQ "www.other.example" ("query=" ++ enc312 ++ "&default-graph-uri=http%3A%2F%2Fwww.other.example%2Fbooks")
    [("User-agent", "my-sparql-client/0.1")]
def ex312Resp : Response :=
  xmlRes (.select ["book", "who"] [[("book", uri "http://www.other.example/book/book1"), ("who", plain "Author One")]])

example : ex312Req.asQueryRequest = some ⟨.viaGet, qCreator, ["http://www.other.example/books"], []⟩ := by decide +kernel
example : exEngine.Allowed st0 ex312Req ex312Resp := by decide +kernel
/-- The service-default answer to 3.1.2 is not allowed: the protocol's dataset is used. -/
example : ¬ exEngine.Allowed st0 ex312Req ex311Resp := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlProtocol
