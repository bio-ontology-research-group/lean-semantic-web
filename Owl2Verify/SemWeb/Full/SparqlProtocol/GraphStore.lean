import Owl2Verify.SemWeb.Full.SparqlProtocol.Common

/-!
# SPARQL 1.1 Graph Store HTTP Protocol (W3C Recommendation, 21 March 2013)

Part 2 of `SparqlProtocol`.  Direct and indirect graph identification (Section 4) and the
operations of Section 5 (GET, PUT, DELETE, POST, HEAD, PATCH) as executable functions on a
`GraphStore`, with the document's stated SPARQL Update (and CONSTRUCT) equivalents as theorems.

Parameters (fields of `GSConfig`): RDF document parsing and serialisation, the media-type guess
from a file name, authorisation, the delete override, fresh graph IRIs, the SPARQL Update parser.
-/

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-! ## 2 Terminology and 4 Graph Identification -/

/-- What a request IRI designates (4.1, 4.2): a named graph, the default graph, the Graph Store
itself, or an invalid indirect reference ("400 Bad Request"). -/
inductive GraphTarget where
  /-- 4.1 / 4.2: a graph IRI, directly or via `?graph=...`. -/
  | named (g : IRI)
  /-- 4.2: "a query component comprised of the string default". -/
  | defaultGraph
  /-- 4.2: "http://www.example.com/rdf-graph-store identifies the Graph Store". -/
  | graphStore
  /-- 4.2: "The query string IRI MUST be an absolute IRI and the server MUST respond with a 400
  Bad Request if it is not." (and the other malformed indirect forms, see Observations) -/
  | badRequest
  deriving DecidableEq, Repr

/-- The graph a target designates, as a graph reference of the update language. -/
def GraphTarget.toRef : GraphTarget → Option GraphRef
  | .named g => some (.named g)
  | .defaultGraph => some .default
  | _ => none

/-- Result of parsing an RDF payload.  5.1: a parse failure is "400 Bad Request"; a content type
"not understood by the graph store" is "415 Unsupported Media Type". -/
inductive ParseResult where
  | unsupportedMediaType
  | syntaxError
  | ok (g : Graph)
  deriving DecidableEq, Repr

/-- A Graph Store HTTP service with the delegated pieces as fields.
- `storeIri`: the IRI of the Graph Store (4.2).
- `freshIri`: the IRI of the new graph created by POST to the store (5.5: "MUST create a new RDF
  graph ... and return a designated graph IRI associated with the new graph"), with two
  properties: it names no existing graph (a *new* graph), and it differs from the request IRI
  (the store IRI; "should ... be different from the request IRI", a SHOULD-level property that
  this reference configuration always meets).
- `parse mediaType body`: the RDF document parser for a media type.
- `guessType filename`: guessing a media type from a file extension (5.5 multipart).
- `guessByContent body`: 5 "the implementation has a routine that can guess the type by the
  content of the resource" (MAY, used only when no `Content-Type` is given; default: no guess).
- `serialisable`: media types the server can produce; `defaultFormat` is one of "RDF XML, Turtle,
  or N-Triples" (5, GET without `Accept`).
- `parseUpdate`: the SPARQL Update parser (fragment of `GSOp`), for PATCH.
- `authorised`: authentication/authorisation policy (Section 6 Security Considerations); a refusal
  is answered with 403.
- `deleteOverridden`: "This method MAY be overridden by human intervention" (5.4). -/
structure GSConfig where
  storeIri : IRI
  freshIri : GraphStore → IRI
  fresh_new : ∀ st : GraphStore, st.get (freshIri st) = none
  fresh_ne : ∀ st : GraphStore, freshIri st ≠ storeIri
  parse : String → String → ParseResult
  guessType : String → Option String
  guessByContent : String → Option String := fun _ => none
  serialisable : List String
  defaultFormat : String
  defaultFormat_ok : defaultFormat = "application/rdf+xml" ∨ defaultFormat = "text/turtle" ∨
    defaultFormat = "application/n-triples"
  parseUpdate : String → Option (List GSOp)
  authorised : Method → GraphTarget → Bool
  deleteOverridden : GraphTarget → Bool

/-- 4.1 and 4.2: how the request IRI designates graph content.
- Direct identification: the request IRI is the graph IRI.
- Indirect identification: when the request IRI is the Graph Store's, its query component
  `graph=<percent-encoded absolute IRI>` designates that graph, `default` designates the default
  graph; a store request without query designates the store.
Modelling choices (Observations): a `graph` that is not absolute, a repeated `graph`, and `graph`
together with `default` give `badRequest`; a query on the store IRI without `graph` and not equal
to `default` is treated as direct identification of the full request IRI. -/
def identify (cfg : GSConfig) (r : Request) : GraphTarget :=
  if r.requestIriNoQuery == cfg.storeIri then
    match r.query with
    | none => .graphStore
    | some "default" => .defaultGraph
    | some _ =>
      match r.urlParams with
      | none => .badRequest
      | some ps =>
        match paramValues "graph" ps with
        | [] => .named r.requestIri
        | [g] => if isAbsoluteIri g && !(ps.any (fun p => p.1 == "default")) then .named g
                 else .badRequest
        | _ => .badRequest
  else .named r.requestIri

/-! ## 5 Graph Management Operations: payloads, media types, formats -/

/-- The RDF payload of a request: nothing, one document, or the documents of a
`multipart/form-data` submission (5.5). -/
inductive Payload where
  | single (contentType : Option String) (body : String)
  | multipart (parts : List Part)
  deriving DecidableEq, Repr

/-- The payload of a request.  Modelling note: a request without body is the empty document. -/
def Request.payload (r : Request) : Payload :=
  match r.body with
  | .none => .single (hdr r.headers "Content-Type") ""
  | .raw s => .single (hdr r.headers "Content-Type") s
  | .multipart ps => .multipart ps

/-- 5: "the server MUST parse the RDF payload according to media type specified in the
Content-Type header if it is provided in the request ... Otherwise, if this header is not
provided, the server SHOULD attempt to parse the RDF payload as RDF/XML." -/
def parseSingle (cfg : GSConfig) (ct : Option String) (body : String) : ParseResult :=
  match ct with
  | some c => cfg.parse (mediaTypeOf c) body
  | none => cfg.parse "application/rdf+xml" body

/-- Parse one form part (5.5): "if the Content-Type is not provided, implementations MAY attempt
to determine it from the file's extension rather than respond with 400 Bad Request". -/
def parsePart (cfg : GSConfig) (p : Part) : ParseResult :=
  match p.contentType with
  | some c => cfg.parse (mediaTypeOf c) p.body
  | none =>
    match p.filename.bind cfg.guessType with
    | some mt => cfg.parse mt p.body
    | none => .syntaxError

/-- Merge the graphs of all parts ("an RDF merge of the graphs"); the first failure wins. -/
def parseParts (cfg : GSConfig) : List Part → ParseResult
  | [] => .ok []
  | p :: ps =>
    match parsePart cfg p, parseParts cfg ps with
    | .ok g, .ok h => .ok (Graph.merge g h)
    | .ok _, bad => bad
    | bad, _ => bad

/-- Parse a request payload. -/
def parsePayload (cfg : GSConfig) : Payload → ParseResult
  | .single ct body => parseSingle cfg ct body
  | .multipart ps => parseParts cfg ps

/-- The payload is an empty body (5.5: "if the request body is empty, the implementation SHOULD
respond with 204 No Content"). -/
def Payload.isEmpty : Payload → Bool
  | .single _ b => b.isEmpty
  | .multipart ps => ps.all (fun p => p.body.isEmpty)

/-- 5.2: the format of a GET response: "If the Accept header is not provided with a GET request,
the server MUST return one of RDF XML, Turtle, or N-Triples"; otherwise a supported format the
`Accept` header allows (`none`: 406). -/
def chooseFormat (cfg : GSConfig) (r : Request) : Option String :=
  match hdr r.headers "Accept" with
  | none => some cfg.defaultFormat
  | some _ => cfg.serialisable.find? (fun mt => r.accepts mt)

/-! ## Responses -/

/-- A Graph Store HTTP response: status, optional RDF payload with its media type, optional
`Location` header. -/
structure GSResponse where
  status : Nat
  payload : Option Graph := none
  format : Option String := none
  location : Option IRI := none
  deriving DecidableEq, Repr

/-! ## Store effects of the operations -/

/-- PUT (5.3): store the payload as the content of the identified graph. -/
def putStore (st : GraphStore) : GraphTarget → Graph → GraphStore
  | .named g, P => st.setNamed g P
  | .defaultGraph, P => { st with default := P }
  | _, _ => st

/-- DELETE (5.4): delete the identified graph content (the default graph is emptied). -/
def deleteStore (st : GraphStore) : GraphTarget → GraphStore
  | .named g => st.removeNamed g
  | .defaultGraph => { st with default := [] }
  | _ => st

/-- POST to graph content (5.5): merge the payload graph into the identified graph. -/
def postStore (st : GraphStore) : GraphTarget → Graph → GraphStore
  | .named g, P => match st.get g with
      | some H => st.setNamed g (H ++ P)
      | none => st
  | .defaultGraph, P => { st with default := st.default ++ P }
  | _, _ => st

/-- POST to the Graph Store (5.5): a new graph with the payload's statements. -/
def postNewStore (st : GraphStore) (n : IRI) (P : Graph) : GraphStore := st.setNamed n P

/-- The graph content identified by a target, if it exists. -/
def GraphStore.content (st : GraphStore) : GraphTarget → Option Graph
  | .named g => st.get g
  | .defaultGraph => some st.default
  | _ => none

/-! ## 5.2 HTTP GET and 5.6 HTTP HEAD -/

/-- 5.2 HTTP GET: "MUST retrieve an RDF payload that is a serialization of the named graph paired
with the graph IRI in the Graph Store".  404 when the content does not exist (5.1), 406 when no
requested format is supported ("SHOULD"), 405 on the Graph Store itself (Observations). -/
def gsGet (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) : GSResponse :=
  match tgt with
  | .badRequest => { status := 400 }
  | .graphStore => { status := 405 }
  | t =>
    match st.content t with
    | none => { status := 404 }
    | some G =>
      match chooseFormat cfg r with
      | none => { status := 406 }
      | some f => { status := 200, payload := some G, format := some f }

/-- 5.6 HTTP HEAD: "identical to GET except that the server MUST NOT return a message-body". -/
def gsHead (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) : GSResponse :=
  { gsGet cfg st r tgt with payload := none }

/-! ## 5.3 HTTP PUT -/

/-- 5.3 HTTP PUT: store the payload as the graph content.  400 for a payload that does not parse;
415 for an unsupported content type; 201 if new graph content is created; 200 or 204 (here 204) if
existing content is modified; 405 on the Graph Store. -/
def gsPut (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) :
    GSResponse × GraphStore :=
  match tgt with
  | .badRequest => ({ status := 400 }, st)
  | .graphStore => ({ status := 405 }, st)
  | t =>
    match r.payload with
    | .multipart _ => ({ status := 415 }, st)
    | .single ct body =>
      match parseSingle cfg ct body with
      | .unsupportedMediaType => ({ status := 415 }, st)
      | .syntaxError => ({ status := 400 }, st)
      | .ok P =>
        match st.content t with
        | none => ({ status := 201 }, putStore st t P)
        | some _ => ({ status := 204 }, putStore st t P)

/-! ## 5.4 HTTP DELETE -/

/-- 5.4 HTTP DELETE: delete the identified graph content.  404 if there is none; 403 if the method
is overridden; 200 or 204 (here 204) on success. -/
def gsDelete (cfg : GSConfig) (st : GraphStore) (tgt : GraphTarget) : GSResponse × GraphStore :=
  match tgt with
  | .badRequest => ({ status := 400 }, st)
  | .graphStore => ({ status := 405 }, st)
  | t =>
    match st.content t with
    | none => ({ status := 404 }, st)
    | some _ =>
      if cfg.deleteOverridden t then ({ status := 403 }, st)
      else ({ status := 204 }, deleteStore st t)

/-! ## 5.5 HTTP POST -/

/-- 5.5 HTTP POST.  On graph content: merge the payload into it.  On the Graph Store: create a new
graph with the payload ("MUST create a new RDF graph comprised of the statements in the RDF
payload and return a designated graph IRI"), answer `201 Created` with its IRI in `Location`
("should").  An empty body gives 204 ("SHOULD"), a nonexistent graph 404 (the lower-case
"should respond with a 404" reading; the relation `gsAllowed` also admits the `INSERT DATA`
reading, see Observation 15), unparsable 400, unsupported content type 415. -/
def gsPost (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) :
    GSResponse × GraphStore :=
  match tgt with
  | .badRequest => ({ status := 400 }, st)
  | .graphStore =>
    if r.payload.isEmpty then ({ status := 204 }, st)
    else
      match parsePayload cfg r.payload with
      | .unsupportedMediaType => ({ status := 415 }, st)
      | .syntaxError => ({ status := 400 }, st)
      | .ok P =>
        let n := cfg.freshIri st
        ({ status := 201, location := some n }, postNewStore st n P)
  | t =>
    match st.content t with
    | none => ({ status := 404 }, st)
    | some _ =>
      if r.payload.isEmpty then ({ status := 204 }, st)
      else
        match parsePayload cfg r.payload with
        | .unsupportedMediaType => ({ status := 415 }, st)
        | .syntaxError => ({ status := 400 }, st)
        | .ok P => ({ status := 204 }, postStore st t P)

/-! ## 5.7 HTTP PATCH (informative) -/

/-- 5.7 HTTP PATCH: a SPARQL Update request as patch document.  "If a SPARQL 1.1 Update request is
used as the RDF payload for a PATCH request that makes changes to more than one graph or the graph
it modifies is not the one indicated, it would be prudent for the server to respond with a 422
Unprocessable Entity status."  The graph must exist (5.1: 404, checked first since the 404 is a
MUST and the other codes are the model's choices), the patch must be `application/sparql-update`
(else 415) and parse (else 400); a failed execution is 500 (Observations). -/
def gsPatch (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) :
    GSResponse × GraphStore :=
  match tgt with
  | .badRequest => ({ status := 400 }, st)
  | .graphStore => ({ status := 405 }, st)
  | t =>
    match st.content t with
    | none => ({ status := 404 }, st)
    | some _ =>
    if r.mediaType != some "application/sparql-update" then ({ status := 415 }, st)
    else
      match r.bodyText with
      | none => ({ status := 400 }, st)
      | some txt =>
        match cfg.parseUpdate txt with
        | none => ({ status := 400 }, st)
        | some ops =>
          match t.toRef with
          | none => ({ status := 405 }, st)
          | some ref =>
            if !(ops.all (fun o => o.touches == ref)) then ({ status := 422 }, st)
            else
              match GSOp.execSeq ops st with
              | none => ({ status := 500 }, st)
              | some st' => ({ status := 204 }, st')

/-! ## The protocol as a whole -/

/-- The Graph Store HTTP Protocol handler: identify the graph (Section 4), apply the
authorisation policy (Section 6: 403), then the operation of Section 5 by method; any other
method is answered with 405 ("A request using an unsupported HTTP verb ... MUST receive a response
with a 405 Method Not Allowed").  OPTIONS service discovery (5.8) is not in the Recommendation. -/
def gsHandle (cfg : GSConfig) (st : GraphStore) (r : Request) : GSResponse × GraphStore :=
  let tgt := identify cfg r
  if tgt = .badRequest then ({ status := 400 }, st)
  else if !cfg.authorised r.method tgt then ({ status := 403 }, st)
  else
    match r.method with
    | .get => (gsGet cfg st r tgt, st)
    | .head => (gsHead cfg st r tgt, st)
    | .put => gsPut cfg st r tgt
    | .delete => gsDelete cfg st tgt
    | .post => gsPost cfg st r tgt
    | .patch => gsPatch cfg st r tgt
    | _ => ({ status := 405 }, st)

/-! ## The stated equivalences -/

/-- 5.2: `CONSTRUCT { ?s ?p ?o } WHERE { GRAPH <graph_uri> { ?s ?p ?o } }` and
`CONSTRUCT { ?s ?p ?o } WHERE { ?s ?p ?o }` evaluated on the Graph Store as a dataset.  Local
evaluation of exactly these two queries (a basic graph pattern of one all-variable triple pattern
matches every triple of the graph; a missing named graph matches nothing). -/
def constructAll (st : GraphStore) : GraphRef → Graph
  | .default => st.default
  | .named g => (st.get g).getD []

/-- 5.3 PUT, named graph: `DROP SILENT GRAPH <graph_uri>; INSERT DATA { GRAPH <graph_uri> { .. } }`;
default graph: `DROP SILENT DEFAULT; INSERT DATA { .. }`. -/
def putOps : GraphRef → Graph → List GSOp
  | .named g, P => [.dropGraph true g, .insertData (.named g) P]
  | .default, P => [.dropDefault true, .insertData .default P]

/-- 5.4 DELETE: `DROP GRAPH <graph_uri>` / `DROP DEFAULT`. -/
def deleteOps : GraphRef → List GSOp
  | .named g => [.dropGraph false g]
  | .default => [.dropDefault false]

/-- 5.5 POST on graph content: `INSERT DATA { GRAPH <graph_uri> { .. } }` / `INSERT DATA { .. }`. -/
def postOps (r : GraphRef) (P : Graph) : List GSOp := [.insertData r P]

/-- Same observable content: same default graph and, for every IRI, the same named graph
(identical triple lists). -/
def GraphStore.same (a b : GraphStore) : Prop := a.default = b.default ∧ ∀ g, a.get g = b.get g

theorem GraphStore.same_refl (a : GraphStore) : a.same a := ⟨rfl, fun _ => rfl⟩

theorem GraphStore.same_eqv {a b : GraphStore} (h : a.same b) : a.eqv b := by
  refine ⟨?_, fun g => ?_⟩
  · rw [h.1]; exact Graph.eqv_refl _
  · rw [h.2 g]; cases b.get g <;> simp [Graph.eqv_refl]

/-- 5.3 (named graph): PUT has the same effect as `DROP SILENT GRAPH; INSERT DATA`. -/
theorem put_named_equiv (st : GraphStore) (g : IRI) (P : Graph) :
    ∃ st', GSOp.execSeq (putOps (.named g) P) st = some st' ∧ st'.same (putStore st (.named g) P) := by
  by_cases h : st.has g = true
  · refine ⟨((st.removeNamed g).setNamed g P), ?_, ?_⟩
    · have hn : (st.removeNamed g).get g = none := by simp [GraphStore.get_removeNamed]
      simp [putOps, GSOp.execSeq, GSOp.exec, h, hn]
    · refine ⟨rfl, fun x => ?_⟩
      simp only [putStore, GraphStore.get_setNamed, GraphStore.get_removeNamed]
      by_cases e : x = g <;> simp [e]
  · refine ⟨st.setNamed g P, ?_, GraphStore.same_refl _⟩
    have hn : st.get g = none := by
      cases hg : st.get g <;> simp_all [GraphStore.has]
    simp [putOps, GSOp.execSeq, GSOp.exec, h, hn]

/-- 5.3 (default graph): PUT has the same effect as `DROP SILENT DEFAULT; INSERT DATA`. -/
theorem put_default_equiv (st : GraphStore) (P : Graph) :
    ∃ st', GSOp.execSeq (putOps .default P) st = some st' ∧ st'.same (putStore st .defaultGraph P) := by
  refine ⟨{ st with default := P }, ?_, GraphStore.same_refl _⟩
  simp [putOps, GSOp.execSeq, GSOp.exec]

/-- 5.4 (named graph): DELETE of existing content has the same effect as `DROP GRAPH`. -/
theorem delete_named_equiv (st : GraphStore) (g : IRI) (h : st.has g = true) :
    GSOp.execSeq (deleteOps (.named g)) st = some (deleteStore st (.named g)) := by
  simp [deleteOps, GSOp.execSeq, GSOp.exec, h, deleteStore]

/-- 5.4 (named graph): DELETE of missing content is a 404, and `DROP GRAPH` fails on it. -/
theorem delete_named_missing (st : GraphStore) (g : IRI) (h : st.has g = false) :
    GSOp.execSeq (deleteOps (.named g)) st = none := by
  simp [deleteOps, GSOp.execSeq, GSOp.exec, h]

/-- 5.4 (default graph): DELETE has the same effect as `DROP DEFAULT`. -/
theorem delete_default_equiv (st : GraphStore) :
    GSOp.execSeq (deleteOps .default) st = some (deleteStore st .defaultGraph) := by
  simp [deleteOps, GSOp.execSeq, GSOp.exec, deleteStore]

/-- 5.5 (named graph): POST to existing content has the same effect as `INSERT DATA`. -/
theorem post_named_equiv (st : GraphStore) (g : IRI) (P : Graph) (H : Graph) (h : st.get g = some H) :
    ∃ st', GSOp.execSeq (postOps (.named g) P) st = some st' ∧ st'.same (postStore st (.named g) P) := by
  refine ⟨st.setNamed g (H ++ P), ?_, ?_⟩
  · simp [postOps, GSOp.execSeq, GSOp.exec, h]
  · simp [postStore, h, GraphStore.same_refl]

/-- 5.5 (default graph): POST has the same effect as `INSERT DATA`. -/
theorem post_default_equiv (st : GraphStore) (P : Graph) :
    ∃ st', GSOp.execSeq (postOps .default P) st = some st' ∧ st'.same (postStore st .defaultGraph P) := by
  refine ⟨{ st with default := st.default ++ P }, ?_, GraphStore.same_refl _⟩
  simp [postOps, GSOp.execSeq, GSOp.exec]

/-- 5.2: a successful GET of a named graph returns the graph the CONSTRUCT query returns. -/
theorem get_named_construct (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (G : Graph)
    (f : String) (hg : st.get g = some G) (hf : chooseFormat cfg r = some f) :
    gsGet cfg st r (.named g) = { status := 200, payload := some (constructAll st (.named g)), format := some f } := by
  simp [gsGet, GraphStore.content, hg, hf, constructAll]

/-- 5.2: a successful GET of the default graph returns the graph the CONSTRUCT query returns. -/
theorem get_default_construct (cfg : GSConfig) (st : GraphStore) (r : Request) (f : String)
    (hf : chooseFormat cfg r = some f) :
    gsGet cfg st r .defaultGraph = { status := 200, payload := some (constructAll st .default), format := some f } := by
  simp [gsGet, GraphStore.content, hf, constructAll]

/-- 5.2: the two operations "are considered to be equivalent" / "are equivalent": a successful GET
of the named graph `g` (resp. of the default graph) returns the result of
`CONSTRUCT { ?s ?p ?o } WHERE { GRAPH <g> { ?s ?p ?o } }` (resp.
`CONSTRUCT { ?s ?p ?o } WHERE { ?s ?p ?o }`) on the Graph Store as dataset.  The evaluation of
these queries is delegated to SPARQL 1.1 Query: it is the explicit argument `evalConstruct`
(store and graph reference to the resulting graph). -/
def GetMatchesConstruct (cfg : GSConfig) (evalConstruct : GraphStore → GraphRef → Graph) : Prop :=
  (∀ (st : GraphStore) (r : Request) (g : IRI) (G : Graph) (f : String),
      st.get g = some G → chooseFormat cfg r = some f →
      gsGet cfg st r (.named g) =
        { status := 200, payload := some (evalConstruct st (.named g)), format := some f }) ∧
  (∀ (st : GraphStore) (r : Request) (f : String), chooseFormat cfg r = some f →
      gsGet cfg st r .defaultGraph =
        { status := 200, payload := some (evalConstruct st .default), format := some f })

/-- The local evaluation `constructAll` of the two queries is one such evaluator. -/
theorem getMatchesConstruct_constructAll (cfg : GSConfig) :
    GetMatchesConstruct cfg constructAll :=
  ⟨fun st r g G f hg hf => get_named_construct cfg st r g G f hg hf,
   fun st r f hf => get_default_construct cfg st r f hf⟩

/-- 5.6: HEAD is GET without the message body. -/
theorem head_eq_get_without_body (cfg : GSConfig) (st : GraphStore) (r : Request) (t : GraphTarget) :
    gsHead cfg st r t = { gsGet cfg st r t with payload := none } := rfl

theorem head_status_eq_get (cfg : GSConfig) (st : GraphStore) (r : Request) (t : GraphTarget) :
    (gsHead cfg st r t).status = (gsGet cfg st r t).status := rfl

/-- 5.6: HEAD returns no message body. -/
theorem head_no_body (cfg : GSConfig) (st : GraphStore) (r : Request) (t : GraphTarget) :
    (gsHead cfg st r t).payload = none := rfl

/-! ### Status codes of the operations -/

/-- 5.3: new graph content is answered with 201. -/
theorem put_new_201 (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (P : Graph)
    (hp : parseSingle cfg (hdr r.headers "Content-Type") (match r.body with | .raw s => s | _ => "") = .ok P)
    (hs : ∀ ps, r.body ≠ .multipart ps) (hn : st.get g = none) :
    gsPut cfg st r (.named g) = ({ status := 201 }, st.setNamed g P) := by
  unfold gsPut Request.payload
  cases hb : r.body with
  | none => simp_all [GraphStore.content, putStore]
  | raw s => simp_all [GraphStore.content, putStore]
  | multipart ps => exact absurd hb (hs ps)

/-- 5.3: modification of existing graph content is answered with 204. -/
theorem put_existing_204 (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (P G : Graph)
    (hp : parseSingle cfg (hdr r.headers "Content-Type") (match r.body with | .raw s => s | _ => "") = .ok P)
    (hs : ∀ ps, r.body ≠ .multipart ps) (hn : st.get g = some G) :
    gsPut cfg st r (.named g) = ({ status := 204 }, st.setNamed g P) := by
  unfold gsPut Request.payload
  cases hb : r.body with
  | none => simp_all [GraphStore.content, putStore]
  | raw s => simp_all [GraphStore.content, putStore]
  | multipart ps => exact absurd hb (hs ps)

/-- 5.4 and 5.1: DELETE of nonexistent content is 404. -/
theorem delete_missing_404 (cfg : GSConfig) (st : GraphStore) (g : IRI) (hn : st.get g = none) :
    gsDelete cfg st (.named g) = ({ status := 404 }, st) := by
  simp [gsDelete, GraphStore.content, hn]

/-- 5.2 and 5.1: GET of nonexistent content is 404. -/
theorem get_missing_404 (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (hn : st.get g = none) :
    (gsGet cfg st r (.named g)).status = 404 := by
  simp [gsGet, GraphStore.content, hn]

/-- 5.5: POST on the Graph Store creates a graph, answers 201 with a `Location` that differs from
the request IRI and names no existing graph. -/
theorem post_store_201 (cfg : GSConfig) (st : GraphStore) (r : Request) (P : Graph)
    (hne : r.payload.isEmpty = false) (hp : parsePayload cfg r.payload = .ok P) :
    ∃ n, gsPost cfg st r .graphStore = ({ status := 201, location := some n }, postNewStore st n P)
      ∧ n ≠ cfg.storeIri ∧ st.get n = none := by
  refine ⟨cfg.freshIri st, ?_, cfg.fresh_ne st, cfg.fresh_new st⟩
  simp [gsPost, hne, hp]

/-- 5.5 (published text): POST on the Graph Store with a non-empty payload that parses creates a
*new* graph, under an IRI that names no graph of the old store and is returned in `Location`,
whose content is exactly the payload; nothing else changes.  (Replaces `post_new_equiv`, which
stated the `CREATE GRAPH; INSERT DATA` equivalence of a passage that is inside an HTML comment of
the Recommendation and so is not part of the published text.) -/
theorem post_store_new_graph (cfg : GSConfig) (st : GraphStore) (r : Request) (P : Graph)
    (hne : r.payload.isEmpty = false) (hp : parsePayload cfg r.payload = .ok P) :
    ∃ n, (gsPost cfg st r .graphStore).1.location = some n ∧ st.get n = none ∧
      (gsPost cfg st r .graphStore).2.get n = some P ∧
      (∀ g, g ≠ n → (gsPost cfg st r .graphStore).2.get g = st.get g) ∧
      (gsPost cfg st r .graphStore).2.default = st.default := by
  refine ⟨cfg.freshIri st, ?_, cfg.fresh_new st, ?_, ?_, ?_⟩
  · simp [gsPost, hne, hp]
  · simp [gsPost, hne, hp, postNewStore, GraphStore.get_setNamed]
  · intro g hg
    simp [gsPost, hne, hp, postNewStore, GraphStore.get_setNamed, hg]
  · simp [gsPost, hne, hp, postNewStore, GraphStore.setNamed]

/-- 5.5: the reference handler answers POST on graph content that does not exist with 404 and leaves
the store unchanged (one of the two readings that `gsAllowed` admits, Observation 15). -/
theorem post_missing_404 (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (hn : st.get g = none) :
    gsPost cfg st r (.named g) = ({ status := 404 }, st) := by
  simp [gsPost, GraphStore.content, hn]

/-- 5.5: an empty POST body to existing content is 204 and changes nothing. -/
theorem post_empty_204 (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (G : Graph)
    (hn : st.get g = some G) (he : r.payload.isEmpty = true) :
    gsPost cfg st r (.named g) = ({ status := 204 }, st) := by
  simp [gsPost, GraphStore.content, hn, he]

/-- 4.2: a request IRI whose `graph` value is not absolute is a 400, for every method. -/
theorem bad_indirect_400 (cfg : GSConfig) (st : GraphStore) (r : Request)
    (h : identify cfg r = .badRequest) : (gsHandle cfg st r).1.status = 400 := by
  simp [gsHandle, h]

/-- 5 (405): any method outside GET, HEAD, PUT, DELETE, POST, PATCH is answered with 405, once the
target is valid and authorised. -/
theorem other_method_405 (cfg : GSConfig) (st : GraphStore) (r : Request) (m : String)
    (hm : r.method = .other m) (hb : identify cfg r ≠ .badRequest)
    (ha : cfg.authorised r.method (identify cfg r) = true) : (gsHandle cfg st r).1.status = 405 := by
  have ha' : cfg.authorised (Method.other m) (identify cfg r) = true := by rw [← hm]; exact ha
  simp [gsHandle, hb, ha', hm]

/-! ### Cheap structural properties -/

/-- PUT is idempotent (content-wise). -/
theorem put_idempotent (st : GraphStore) (g : IRI) (P : Graph) :
    ((st.setNamed g P).setNamed g P).same (st.setNamed g P) := by
  refine ⟨rfl, fun x => ?_⟩
  simp only [GraphStore.get_setNamed]
  by_cases e : x = g <;> simp [e]

/-- After DELETE of a named graph, the graph is gone. -/
theorem delete_then_missing (st : GraphStore) (g : IRI) : (st.removeNamed g).get g = none := by
  simp [GraphStore.get_removeNamed]

/-- After PUT, GET (of the same graph) finds exactly the payload. -/
theorem put_then_get (st : GraphStore) (g : IRI) (P : Graph) :
    (st.setNamed g P).get g = some P := by
  simp [GraphStore.get_setNamed]

/-- POST only adds: every triple of the old graph survives. -/
theorem post_monotone (st : GraphStore) (g : IRI) (P H : Graph) (h : st.get g = some H) (t : Triple)
    (ht : t ∈ H) : ∃ H', (postStore st (.named g) P).get g = some H' ∧ t ∈ H' := by
  refine ⟨H ++ P, ?_, List.mem_append_left _ ht⟩
  simp [postStore, h, GraphStore.get_setNamed]

/-- PATCH with an update that only touches the identified graph runs exactly that update. -/
theorem patch_equiv (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (txt : String)
    (ops : List GSOp) (G : Graph) (st' : GraphStore)
    (hm : r.mediaType = some "application/sparql-update") (hb : r.bodyText = some txt)
    (hp : cfg.parseUpdate txt = some ops) (hg : st.get g = some G)
    (ht : ops.all (fun o => o.touches == GraphRef.named g) = true)
    (he : GSOp.execSeq ops st = some st') :
    gsPatch cfg st r (.named g) = ({ status := 204 }, st') := by
  simp [gsPatch, hm, hb, hp, GraphStore.content, hg, GraphTarget.toRef, ht, he]

/-- 5.7: a patch that touches another graph is answered with 422. -/
theorem patch_other_graph_422 (cfg : GSConfig) (st : GraphStore) (r : Request) (g : IRI) (txt : String)
    (ops : List GSOp) (G : Graph)
    (hm : r.mediaType = some "application/sparql-update") (hb : r.bodyText = some txt)
    (hp : cfg.parseUpdate txt = some ops) (hg : st.get g = some G)
    (ht : ops.all (fun o => o.touches == GraphRef.named g) = false) :
    gsPatch cfg st r (.named g) = ({ status := 422 }, st) := by
  simp [gsPatch, hm, hb, hp, GraphStore.content, hg, GraphTarget.toRef, ht]

end Owl2Verify.SemWeb.Full.SparqlProtocol
