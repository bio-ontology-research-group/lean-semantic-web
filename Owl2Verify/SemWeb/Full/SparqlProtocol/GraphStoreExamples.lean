import Owl2Verify.SemWeb.Full.SparqlProtocol.Common
import Owl2Verify.SemWeb.Full.SparqlProtocol.GraphStore

/-!
# SPARQL 1.1 Graph Store HTTP Protocol: the examples of Sections 4 and 5, as checked statements

Every HTTP trace of the document (4.1 direct, 4.2 indirect with `graph=` and with `default`, and
the PUT, DELETE, POST, HEAD, PATCH examples with their SPARQL Update equivalents) is encoded as a
`Request` and run through `gsHandle` for a toy configuration.  The traces use placeholders
(`..graph_uri..`, `... RDF payload ...`); here they are a concrete graph IRI and concrete payload
documents that the toy parser knows.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-! ## A toy configuration -/

theorem len_le_sum (l : List String) (k : String) (h : k ∈ l) : k.length ≤ (l.map String.length).sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with e | e
    · subst e; omega
    · have := ih e; omega

theorem assocGet_some_mem (g : IRI) (l : List (IRI × Graph)) (G : Graph) (h : assocGet g l = some G) :
    g ∈ l.map (·.1) := by
  induction l with
  | nil => simp [assocGet] at h
  | cons p t ih =>
    obtain ⟨k, v⟩ := p
    by_cases e : k = g
    · simp [e]
    · simp [assocGet, e] at h
      simp [ih h]

/-- A fresh IRI: longer than every graph name of the store, and longer than the store IRI. -/
def freshOf (store : IRI) (st : GraphStore) : IRI :=
  store ++ "/new/" ++ String.ofList (List.replicate ((st.names.map String.length).sum + 1) 'n')

theorem freshOf_new (store : IRI) (st : GraphStore) : st.get (freshOf store st) = none := by
  cases h : st.get (freshOf store st) with
  | none => rfl
  | some G =>
    exfalso
    have hm := assocGet_some_mem _ _ _ h
    have := len_le_sum _ _ hm
    simp [freshOf, GraphStore.names] at this
    omega

theorem freshOf_ne (store : IRI) (st : GraphStore) : freshOf store st ≠ store := by
  intro h
  have := congrArg String.length h
  simp [freshOf] at this
  have h5 : "/new/".length = 5 := by decide
  omega

def tNs : String := "http://example.com/"
def tA : Triple := ⟨.iri (tNs ++ "alice"), .iri (tNs ++ "worksFor"), .iri (tNs ++ "acme")⟩
def tB : Triple := ⟨.iri (tNs ++ "bob"), .iri (tNs ++ "worksFor"), .iri (tNs ++ "acme")⟩
def tC : Triple := ⟨.iri (tNs ++ "carol"), .iri (tNs ++ "worksFor"), .iri (tNs ++ "initech")⟩

/-- The documents the toy parser understands. -/
def gsDocs : List (String × Graph) := [("DOC-A", [tA]), ("DOC-B", [tB]), ("DOC-C", [tC]), ("", [])]

/-- Toy RDF parser: Turtle, RDF/XML and N-Triples are known media types; a body is a document name. -/
def gsParse (mt body : String) : ParseResult :=
  if mt == "text/turtle" || mt == "application/rdf+xml" || mt == "application/n-triples" then
    if mt == "application/rdf+xml" && body == "" then .syntaxError
    else match gsDocs.find? (fun p => p.1 == body) with
      | some p => .ok p.2
      | none => .syntaxError
  else .unsupportedMediaType

def gsUpdA : String := "INSERT DATA { <A> }"
def gsUpdOther : String := "INSERT DATA { GRAPH <urn:other> { <B> } }"

/-- The toy configuration, for a given Graph Store IRI. -/
def mkCfg (store : IRI) : GSConfig where
  storeIri := store
  freshIri := freshOf store
  fresh_new := freshOf_new store
  fresh_ne := freshOf_ne store
  parse := gsParse
  guessType fn := if fn.endsWith ".ttl" then some "text/turtle" else none
  serialisable := ["text/turtle", "application/rdf+xml"]
  defaultFormat := "application/rdf+xml"
  defaultFormat_ok := Or.inl rfl
  parseUpdate s :=
    if s == gsUpdA then some [.insertData (.named "http://www.example.com/other/graph") [tA]]
    else if s == gsUpdOther then some [.insertData (.named "urn:other") [tB]]
    else none
  authorised m t := !(m == .put && t == .named "http://example.com/rdf-graphs/secret")
  deleteOverridden t := t == .named "http://example.com/rdf-graphs/protected"

/-- Configuration for the `/rdf-graph-store` examples of Section 4.2 and 5. -/
def cfgS : GSConfig := mkCfg "http://example.com/rdf-graph-store"
/-- Configuration for the `/rdf-graphs` examples of Section 4.1 and 5.5. -/
def cfgG : GSConfig := mkCfg "http://example.com/rdf-graphs"

def gsReq (m : Method) (path : String) (query : Option String := none)
    (hs : List (String × String) := []) (body : Body := .none) : Request :=
  { method := m, host := "example.com", path := path, query := query, headers := hs, body := body }

def otherG : IRI := "http://www.example.com/other/graph"
def empl : IRI := "http://example.com/rdf-graphs/employees"
def stG : GraphStore := { default := [tC], named := [(empl, [tA]), (otherG, [tB])] }
def accTtl : List (String × String) := [("Accept", "text/turtle; charset=utf-8")]
def ctTtl : List (String × String) := [("Content-Type", "text/turtle")]

/-! ## 4 Graph Identification -/

/-- 4.1: `GET /rdf-graphs/employees` identifies the graph with that IRI. -/
def ex41 : Request := gsReq .get "/rdf-graphs/employees" none accTtl
example : identify cfgG ex41 = .named empl := by decide +kernel
example : (gsHandle cfgG stG ex41).1 =
    { status := 200, payload := some [tA], format := some "text/turtle" } := by decide +kernel

/-- 4.2: `GET /rdf-graph-store?graph=http%3A//www.example.com/other/graph`. -/
def ex42a : Request := gsReq .get "/rdf-graph-store" (some "graph=http%3A//www.example.com/other/graph") accTtl
example : identify cfgS ex42a = .named otherG := by decide +kernel
example : (gsHandle cfgS stG ex42a).1 = { status := 200, payload := some [tB], format := some "text/turtle" } := by
  decide +kernel
/-- The full request IRI identifies the same content as the embedded IRI (4.2): a store whose graph
names include the request IRI itself would be addressed directly instead (here: not the case). -/
example : ex42a.requestIri = "http://example.com/rdf-graph-store?graph=http%3A//www.example.com/other/graph" := by
  decide +kernel

/-- 4.2: `GET /rdf-graph-store?default`. -/
def ex42b : Request := gsReq .get "/rdf-graph-store" (some "default") accTtl
example : identify cfgS ex42b = .defaultGraph := by decide +kernel
example : (gsHandle cfgS stG ex42b).1 = { status := 200, payload := some [tC], format := some "text/turtle" } := by
  decide +kernel

/-- 4.2: the graph IRI must be absolute, else 400. -/
def ex42c : Request := gsReq .get "/rdf-graph-store" (some "graph=other/graph") accTtl
example : identify cfgS ex42c = .badRequest := by decide +kernel
example : (gsHandle cfgS stG ex42c).1.status = 400 := by decide +kernel
example : isAbsoluteIri "http://www.example.com/other/graph" = true := by decide
example : isAbsoluteIri "other/graph" = false := by decide
example : isAbsoluteIri "urn:x" = true := by decide
example : isAbsoluteIri "http://x/y#frag" = false := by decide
example : isAbsoluteIri "" = false := by decide
/-- 4.2: the Graph Store is identified by its IRI without query. -/
example : identify cfgS (gsReq .get "/rdf-graph-store") = .graphStore := by decide +kernel
/-- 4.2: percent-decoding of the `graph` value. -/
example : identify cfgS (gsReq .get "/rdf-graph-store" (some "graph=http%3A%2F%2Fa.example%2Fg")) =
    .named "http://a.example/g" := by decide +kernel

/-! ## 5.1 Status Codes -/

/-- 5.1: parse failure is 400. -/
example : (gsHandle cfgS stG (gsReq .put "/rdf-graph-store" (some "graph=urn:g") ctTtl (.raw "garbage"))).1.status = 400 := by
  decide +kernel
/-- 5.1: unsupported content type is 415 (POST and PUT). -/
example : (gsHandle cfgS stG (gsReq .put "/rdf-graph-store" (some "graph=urn:g")
    [("Content-Type", "text/x-unknown")] (.raw "DOC-A"))).1.status = 415 := by decide +kernel
example : (gsHandle cfgS stG (gsReq .post "/rdf-graph-store" (some "default")
    [("Content-Type", "text/x-unknown")] (.raw "DOC-A"))).1.status = 415 := by decide +kernel
/-- 5.1: an unsupported verb gets 405. -/
example : (gsHandle cfgS stG (gsReq .options "/rdf-graph-store" (some "default"))).1.status = 405 := by decide +kernel
example : (gsHandle cfgS stG (gsReq (.other "TRACE") "/rdf-graph-store" (some "default"))).1.status = 405 := by decide +kernel
/-- 5.1: missing graph content is 404. -/
example : (gsHandle cfgS stG (gsReq .get "/rdf-graph-store" (some "graph=urn:nothing") accTtl)).1.status = 404 := by
  decide +kernel
/-- Section 6 (security): a request refused by the policy is 403. -/
example : (gsHandle cfgG stG (gsReq .put "/rdf-graphs/secret" none ctTtl (.raw "DOC-A"))).1.status = 403 := by
  decide +kernel

/-! ## 5.2 HTTP GET -/

/-- 5: without `Accept`, one of RDF/XML, Turtle, N-Triples. -/
example : (gsHandle cfgS stG (gsReq .get "/rdf-graph-store" (some "default"))).1.format = some "application/rdf+xml" := by
  decide +kernel
/-- 5.2: no supported format acceptable: 406. -/
example : (gsHandle cfgS stG (gsReq .get "/rdf-graph-store" (some "default") [("Accept", "application/n-quads")])).1.status = 406 := by
  decide +kernel
/-- 5.2: GET equals the `CONSTRUCT` result: named graph and default graph. -/
example : (gsHandle cfgS stG ex42a).1.payload = some (constructAll stG (.named otherG)) := by decide +kernel
example : (gsHandle cfgS stG ex42b).1.payload = some (constructAll stG .default) := by decide +kernel

/-! ## 5.3 HTTP PUT -/

def putReq (q : String) (doc : String) : Request := gsReq .put "/rdf-graph-store" (some q) ctTtl (.raw doc)

/-- 5.3: PUT to a new graph IRI is 201, to an existing one 204 (200 or 204 allowed). -/
example : (gsHandle cfgS stG (putReq "graph=urn:new" "DOC-A")).1.status = 201 := by decide +kernel
example : (gsHandle cfgS stG (putReq ("graph=" ++ pctEncode otherG) "DOC-A")).1.status = 204 := by decide +kernel
/-- 5.3: after PUT the graph is the payload. -/
example : ((gsHandle cfgS stG (putReq ("graph=" ++ pctEncode otherG) "DOC-A")).2.get otherG) = some [tA] := by
  decide +kernel
/-- 5.3 equivalence with `DROP SILENT GRAPH <g>; INSERT DATA { GRAPH <g> { .. } }`, checked on the
store. -/
example : (GSOp.execSeq (putOps (.named otherG) [tA]) stG).map (fun s => s.get otherG) = some (some [tA]) := by
  decide +kernel
example : (GSOp.execSeq (putOps (.named "urn:new") [tA]) stG).map (fun s => s.get "urn:new") = some (some [tA]) := by
  decide +kernel
/-- 5.3 default graph: `DROP SILENT DEFAULT; INSERT DATA { .. }`. -/
example : (gsHandle cfgS stG (putReq "default" "DOC-A")).2.default = [tA] := by decide +kernel
example : (GSOp.execSeq (putOps .default [tA]) stG).map (·.default) = some [tA] := by decide +kernel
/-- 5.3: an empty Turtle document creates an empty graph; an empty RDF/XML document is a 400. -/
example : (gsHandle cfgS stG (putReq "graph=urn:empty" "")).1.status = 201 := by decide +kernel
example : ((gsHandle cfgS stG (putReq "graph=urn:empty" "")).2.get "urn:empty") = some [] := by decide +kernel
example : (gsHandle cfgS stG (gsReq .put "/rdf-graph-store" (some "graph=urn:empty")
    [("Content-Type", "application/rdf+xml")] (.raw ""))).1.status = 400 := by decide +kernel
/-- 5: without `Content-Type` the payload is parsed as RDF/XML. -/
example : (gsHandle cfgS stG (gsReq .put "/rdf-graph-store" (some "graph=urn:g") [] (.raw "DOC-A"))).1.status = 201 := by
  decide +kernel

/-! ## 5.4 HTTP DELETE -/

example : (gsHandle cfgS stG (gsReq .delete "/rdf-graph-store" (some ("graph=" ++ pctEncode otherG)))).1.status = 204 := by
  decide +kernel
example : (gsHandle cfgS stG (gsReq .delete "/rdf-graph-store" (some ("graph=" ++ pctEncode otherG)))).2.get otherG = none := by
  decide +kernel
example : (gsHandle cfgS stG (gsReq .delete "/rdf-graph-store" (some "graph=urn:nothing"))).1.status = 404 := by
  decide +kernel
/-- 5.4: `DROP GRAPH` fails on the same missing graph; `DROP DEFAULT` empties the default graph. -/
example : GSOp.execSeq (deleteOps (.named "urn:nothing")) stG = none := by decide +kernel
example : (gsHandle cfgS stG (gsReq .delete "/rdf-graph-store" (some "default"))).2.default = [] := by decide +kernel
example : (GSOp.execSeq (deleteOps .default) stG).map (·.default) = some [] := by decide +kernel
/-- 5.4: "MAY be overridden": 403. -/
example : (gsHandle cfgG
    { default := [], named := [("http://example.com/rdf-graphs/protected", [tA])] }
    (gsReq .delete "/rdf-graphs/protected")).1.status = 403 := by decide +kernel

/-! ## 5.5 HTTP POST -/

example : (gsHandle cfgS stG (gsReq .post "/rdf-graph-store" (some ("graph=" ++ pctEncode otherG)) ctTtl (.raw "DOC-A"))).2.get otherG
    = some [tB, tA] := by decide +kernel
example : (GSOp.execSeq (postOps (.named otherG) [tA]) stG).map (·.get otherG) = some (some [tB, tA]) := by
  decide +kernel
example : (gsHandle cfgS stG (gsReq .post "/rdf-graph-store" (some "default") ctTtl (.raw "DOC-A"))).2.default = [tC, tA] := by
  decide +kernel
/-- 5.5: an empty body is answered with 204 and changes nothing. -/
example : (gsHandle cfgS stG (gsReq .post "/rdf-graph-store" (some "default") ctTtl (.raw ""))).1.status = 204 := by
  decide +kernel
/-- 5.5: the reference handler answers POST to a graph that does not exist with 404 (the lower-case
"should respond with a 404" sentence), while the equivalent `INSERT DATA` would create it; both
outcomes are admitted by `gsAllowed` (Observation 15). -/
example : (gsHandle cfgS stG (gsReq .post "/rdf-graph-store" (some "graph=urn:nothing") ctTtl (.raw "DOC-A"))).1.status = 404 := by
  decide +kernel
example : (GSOp.execSeq (postOps (.named "urn:nothing") [tA]) stG).map (·.get "urn:nothing") = some (some [tA]) := by
  decide +kernel
/-- 5.5: POST to the Graph Store: `POST /rdf-graphs`, `201 Created` with a `Location` that is not
the request IRI and not an existing graph.  The request line is the one of the trace that the
Recommendation's source keeps inside an HTML comment (not published, Observation 17); what is
checked here is the published sentence "MUST create a new RDF graph ... and return a designated
graph IRI ... should be specified in the Location HTTP header along with a 201 Created code and be
different from the request IRI". -/
def ex55 : Request := gsReq .post "/rdf-graphs" none [("Content-Type", "application/rdf+xml")] (.raw "DOC-A")
example : (gsHandle cfgG stG ex55).1.status = 201 := by decide +kernel
example : ((gsHandle cfgG stG ex55).1.location.bind fun n => stG.get n) = none := by decide +kernel
example : (gsHandle cfgG stG ex55).1.location ≠ some ex55.requestIri := by decide +kernel
example : ((gsHandle cfgG stG ex55).1.location.bind fun n => (gsHandle cfgG stG ex55).2.get n) = some [tA] := by
  decide +kernel
/-- 5.5: a multipart submission merges all its documents; a part without `Content-Type` is typed by
its file name (here `.ttl`), else the request is a 400. -/
def exMulti : Request :=
  gsReq .post "/rdf-graph-store" (some "default") [("Content-Type", "multipart/form-data; boundary=x")]
    (.multipart [⟨some "text/turtle", some "a.ttl", "DOC-A"⟩, ⟨none, some "b.ttl", "DOC-B"⟩])
example : (gsHandle cfgS stG exMulti).2.default = [tC, tA, tB] := by decide +kernel
example : (gsHandle cfgS stG
    { exMulti with body := .multipart [⟨some "text/turtle", some "a.ttl", "DOC-A"⟩, ⟨none, some "b.txt", "DOC-B"⟩] }).1.status = 400 := by
  decide +kernel

/-! ## 5.6 HTTP HEAD -/

example : (gsHandle cfgS stG (gsReq .head "/rdf-graph-store" (some "default") accTtl)).1 =
    { status := 200, payload := none, format := some "text/turtle" } := by decide +kernel
example : (gsHandle cfgS stG (gsReq .head "/rdf-graph-store" (some "graph=urn:nothing"))).1.status = 404 := by
  decide +kernel

/-! ## 5.7 HTTP PATCH -/

def patchReq (body : String) : Request :=
  gsReq .patch "/rdf-graph-store" (some ("graph=" ++ pctEncode otherG)) [("Content-Type", "application/sparql-update")] (.raw body)
/-- 5.7: an update that changes only the indicated graph is applied. -/
example : (gsHandle cfgS stG (patchReq gsUpdA)).1.status = 204 := by decide +kernel
example : (gsHandle cfgS stG (patchReq gsUpdA)).2.get otherG = some [tB, tA] := by decide +kernel
/-- 5.7: an update that changes another graph is a 422. -/
example : (gsHandle cfgS stG (patchReq gsUpdOther)).1.status = 422 := by decide +kernel
/-- 5.7: other cases of the handler (not stated by the document, see Observations). -/
example : (gsHandle cfgS stG (patchReq "garbage")).1.status = 400 := by decide +kernel
example : (gsHandle cfgS stG { patchReq gsUpdA with headers := ctTtl }).1.status = 415 := by decide +kernel

/-! ## The equivalences of Section 5, quantified -/

/-- The stated equivalences and status codes are theorems `put_named_equiv`, `put_default_equiv`,
`delete_named_equiv`, `delete_default_equiv`, `post_named_equiv`, `post_default_equiv`,
`get_named_construct`, `get_default_construct`, `head_eq_get_without_body`, `patch_equiv`, and the
new-graph property `post_store_new_graph`; here, one instance each against the toy configuration. -/
example : ∃ st', GSOp.execSeq (putOps (.named otherG) [tA]) stG = some st' ∧ st'.same (putStore stG (.named otherG) [tA]) :=
  put_named_equiv stG otherG [tA]
example : ∃ st', GSOp.execSeq (postOps (.named otherG) [tA]) stG = some st' ∧ st'.same (postStore stG (.named otherG) [tA]) :=
  post_named_equiv stG otherG [tA] [tB] (by decide +kernel)

end Owl2Verify.SemWeb.Full.SparqlProtocol
