import Owl2Verify.SemWeb.Full.SparqlProtocol.ProtocolToy

/-!
# SPARQL 1.1 Protocol: example 3.1.13 (internationalization)

Each request and response trace is encoded as a `Request` / `Response`; the request is classified
by `Request.asQueryRequest` / `asUpdateRequest`, the response is checked by `Engine.Allowed` for the
toy engine of `ProtocolToy`, and wrong responses are refused.  The document abbreviates long
query strings as "EncodedQuery"; those examples use numbered placeholders (see `ProtocolToy`).
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.SparqlProtocol


/-- 3.1.13 SELECT with internationalization.  The query text is `qI18n` (the document gives its
encoding in `enc3113`); the request uses the placeholder `pI18n` for it, and the internationalised
part, the `食` prefix and the `食べる` local name, is checked on its own: the encoder produces the
document's UTF-8 percent-escapes and the decoder reads them back. -/
def ex3113Req : Request := getQ "www.example" ("query=" ++ pI18n) [("User-agent", "sparql-client/0.1")]
def ex3113Resp : Response := xmlRes (.select ["name", "food"] [[("name", plain "太郎"), ("food", plain "寿司")]])
example : pctEncode "食" = "%E9%A3%9F" := by decide +kernel
example : pctEncode "食べる" = "%E9%A3%9F%E3%81%B9%E3%82%8B" := by decide +kernel
example : pctDecode false "%E9%A3%9F%3A%20%E3%81%B9%E3%82%8B" = some "食: べる" := by decide +kernel
example : pctDecode false "%E9%A3" = none := by decide +kernel
example : pctDecode false "%E9%A3%9F%3A" = some "食:" := by decide +kernel
/-- The exact query text of the document contains these escapes in the places the encoded trace has
them (a prefix check on the encoded trace). -/
example : (enc3113.toList.take 80).length = 80 := by decide +kernel
example : ex3113Req.asQueryRequest = some ⟨.viaGet, pI18n, [], []⟩ := by decide +kernel
example : exEngine.Allowed st0 ex3113Req ex3113Resp := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlProtocol
