import Owl2Verify.SemWeb.Full.SparqlProtocol.GraphStore
import Owl2Verify.SemWeb.Full.SparqlProtocol.Http

/-!
# Graph Store HTTP Protocol: which responses are allowed (completion pass, December 2026)

`GraphStore.lean` gives one executable handler `gsHandle`, which picks a single answer where the
text allows several (204 where "200 OK or 204 No Content" is allowed, no 202, 404 for POST to a
missing graph, ...).  This file states the rules of Sections 4, 5 and 6 about methods,
parameters, media types and status codes as a decidable relation on data

    gsAllowed cfg st r resp st'  :  "for request `r` on store `st`, answering `resp` and leaving
                                     the store as `st'` is allowed by the text"

(MUST level), a second predicate `gsRecommended` for the SHOULD-level rules, and proves that the
reference handler satisfies the MUST-level relation for every configuration, store and request
(`gsHandle_allowed`).

Readings (see the Observations of the coverage file):
* where the text gives no rule (GET, HEAD, PUT, DELETE, PATCH on the Graph Store IRI itself,
  Observation 14) the relation allows anything;
* 5.1 "unsupported HTTP verb in conjunction with a malformed or unsupported request syntax MUST
  receive ... 405" is read with "or": every method outside GET, HEAD, PUT, DELETE, POST, PATCH
  gets 405; when the request is also an invalid indirect reference both 400 (4.2) and 405 are
  allowed (Observation 23);
* POST to a named graph that does not exist: both the lower-case "should respond with a 404" and
  the `INSERT DATA` effect (the graph is created) are allowed (Observation 15);
* POST with an empty body to the Graph Store: both the SHOULD 204 (nothing created) and the MUST
  "create a new RDF graph" are allowed (Observation 16);
* a server failure (5XX) that leaves the store unchanged is allowed wherever the text fixes no
  status code with MUST.
-/

set_option linter.unusedSimpArgs false

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-! ## Store comparison -/

theorem Graph.eqvb_refl (g : Graph) : Graph.eqvb g g = true :=
  (Graph.eqvb_iff g g).2 (Graph.eqv_refl g)

/-- Decidable sameness of two stores: the default graphs and every named graph are equal as sets
of triples, and the same graph names exist. -/
def GraphStore.sameb (a b : GraphStore) : Bool :=
  Graph.eqvb a.default b.default &&
  (a.names ++ b.names).all fun g =>
    match a.get g, b.get g with
    | some G, some H => Graph.eqvb G H
    | none, none => true
    | _, _ => false

theorem GraphStore.sameb_refl (a : GraphStore) : a.sameb a = true := by
  unfold GraphStore.sameb
  simp only [Graph.eqvb_refl, Bool.true_and, List.all_eq_true]
  intro g _
  cases a.get g <;> simp [Graph.eqvb_refl]

/-! ## Allowed parse outcomes (Section 5, 5.5) -/

/-- Section 5: a single RDF document "MUST" be parsed by the media type of `Content-Type` if it is
given; otherwise the server "SHOULD attempt to parse the RDF payload as RDF/XML", or "MAY" parse it
with the type a guessing routine reports when that routine reports "clearly some other document
format and not RDF/XML". -/
def singleOutcomes (cfg : GSConfig) (ct : Option String) (body : String) : List ParseResult :=
  match ct with
  | some c => [cfg.parse (mediaTypeOf c) body]
  | none =>
    cfg.parse "application/rdf+xml" body ::
      (match cfg.guessByContent body with
       | some mt => if mt == "application/rdf+xml" then [] else [cfg.parse mt body]
       | none => [])

/-- 5.5: a form part is parsed by its `Content-Type`; without one, "implementations MAY attempt to
determine it from the file's extension rather than respond with 400 Bad Request". -/
def partOutcomes (cfg : GSConfig) (p : Part) : List ParseResult :=
  match p.contentType with
  | some c => [cfg.parse (mediaTypeOf c) p.body]
  | none =>
    ParseResult.syntaxError ::
      (match p.filename.bind cfg.guessType with
       | some mt => [cfg.parse mt p.body]
       | none => [])

/-- Combination of two parse results: RDF merge of two graphs, else the first failure. -/
def combineParse : ParseResult → ParseResult → ParseResult
  | .ok g, .ok h => .ok (Graph.merge g h)
  | .ok _, bad => bad
  | bad, _ => bad

/-- 5.5: "an RDF merge of the graphs - that the documents submitted with the multipart form are a
serialization of": every combination of allowed part outcomes. -/
def partsOutcomes (cfg : GSConfig) : List Part → List ParseResult
  | [] => [.ok []]
  | p :: ps => (partOutcomes cfg p).flatMap fun a => (partsOutcomes cfg ps).map (combineParse a)

/-- The allowed parse outcomes of a request payload. -/
def payloadOutcomes (cfg : GSConfig) : Payload → List ParseResult
  | .single ct b => singleOutcomes cfg ct b
  | .multipart ps => partsOutcomes cfg ps

theorem parseSingle_mem (cfg : GSConfig) (ct : Option String) (b : String) :
    parseSingle cfg ct b ∈ singleOutcomes cfg ct b := by
  cases ct <;> simp [parseSingle, singleOutcomes]

theorem parsePart_mem (cfg : GSConfig) (p : Part) : parsePart cfg p ∈ partOutcomes cfg p := by
  unfold parsePart partOutcomes
  cases p.contentType with
  | some c => simp
  | none =>
    cases p.filename.bind cfg.guessType with
    | none => simp
    | some mt => simp

theorem parseParts_mem (cfg : GSConfig) (ps : List Part) : parseParts cfg ps ∈ partsOutcomes cfg ps := by
  induction ps with
  | nil => simp [parseParts, partsOutcomes]
  | cons p ps ih =>
    simp only [partsOutcomes, List.mem_flatMap, List.mem_map]
    refine ⟨parsePart cfg p, parsePart_mem cfg p, parseParts cfg ps, ih, ?_⟩
    simp only [parseParts]
    cases parsePart cfg p <;> cases parseParts cfg ps <;> rfl

theorem parsePayload_mem (cfg : GSConfig) (pl : Payload) : parsePayload cfg pl ∈ payloadOutcomes cfg pl := by
  cases pl with
  | single ct b => exact parseSingle_mem cfg ct b
  | multipart ps => exact parseParts_mem cfg ps

/-! ## The relation, by method -/

/-- 5.1: "Implementations MUST use the response status codes defined in HTTP [RFC2616]"; for PATCH
(5.7, informative) also `422 Unprocessable Entity`, which RFC 2616 does not define
(Observation 20). -/
def gsStatusOk (m : Method) (s : Nat) : Bool :=
  Status.definedInRfc2616 s || (m == .patch && s == 422)

/-- The three formats of Section 5 for a GET without `Accept`. -/
def isDefaultGetFormat (f : String) : Bool :=
  f == "application/rdf+xml" || f == "text/turtle" || f == "application/n-triples"

/-- 5.2 / 5.6 on existing graph content `G`:
- success (2XX) with an RDF payload that "is a serialization of the named graph" (here: the same
  graph up to set equality; for HEAD no payload, "MUST NOT return a message-body"), a
  `Content-Type`, and without `Accept` one of RDF/XML, Turtle, N-Triples ("MUST");
- or 406 when an `Accept` header is present ("SHOULD" for an unsupported format);
- or a server failure (5XX). -/
def getContentOk (r : Request) (G : Graph) (head : Bool) (resp : GSResponse) : Bool :=
  (Status.is2xx resp.status &&
    (if head then resp.payload.isNone
     else match resp.payload with
          | some H => Graph.eqvb H G
          | none => false) &&
    (match resp.format with
     | some f => match hdr r.headers "Accept" with
                 | none => isDefaultGetFormat f
                 | some _ => true
     | none => false)) ||
  ((hdr r.headers "Accept").isSome && resp.status == 406) ||
  Status.is5xx resp.status

/-- 5.2 GET and 5.6 HEAD: the store does not change; missing graph content is 404 (5.1 "If the RDF
graph content identified in the request does not exist in the server, and the operation requires
that it does, a 404 Not Found response code MUST be provided"); GET on the Graph Store IRI itself
is not defined (anything allowed). -/
def gsGetOk (st : GraphStore) (r : Request) (tgt : GraphTarget) (head : Bool) (resp : GSResponse)
    (st' : GraphStore) : Bool :=
  st'.sameb st &&
  match tgt with
  | .graphStore => true
  | .badRequest => resp.status == 400
  | t => match st.content t with
    | none => resp.status == 404
    | some G => getContentOk r G head resp

/-- 5.3 PUT, for one parse outcome: 415 for a media type "not understood" (MUST), 400 when parsing
fails (MUST); otherwise the payload becomes the graph content (the store equals `putStore`), with
"201 Created" if new graph content is created and "200 OK or 204 No Content" if existing content
is modified (MUST); or an error response when "the resource could not be created or modified"
(SHOULD give an appropriate one), store unchanged. -/
def putOutcomeOk (st : GraphStore) (t : GraphTarget) (res : ParseResult) (resp : GSResponse)
    (st' : GraphStore) : Bool :=
  match res with
  | .unsupportedMediaType => resp.status == 415 && st'.sameb st
  | .syntaxError => resp.status == 400 && st'.sameb st
  | .ok P =>
    (st'.sameb (putStore st t P) &&
      match st.content t with
      | none => resp.status == 201
      | some _ => resp.status == 200 || resp.status == 204) ||
    (Status.isFailure resp.status && st'.sameb st)

/-- 5.3 PUT.  A multipart body may also be refused with 415; PUT on the Graph Store IRI itself is
not defined. -/
def gsPutOk (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) (resp : GSResponse)
    (st' : GraphStore) : Bool :=
  match tgt with
  | .graphStore => true
  | .badRequest => resp.status == 400 && st'.sameb st
  | t =>
    (match r.payload with
     | .multipart _ => resp.status == 415 && st'.sameb st
     | .single _ _ => false) ||
    (payloadOutcomes cfg r.payload).any (fun res => putOutcomeOk st t res resp st')

/-- 5.4 DELETE: 404 if there is no such content (MUST); "200 OK or 204 No Content MUST be given in
the response if the operation succeeded" (the content is deleted) "or 202 (Accepted) if the action
has not yet been enacted" (store as before, or already deleted); the method "SHOULD" delete and
"MAY be overridden", so a failure that leaves the store unchanged is also allowed.  DELETE on the
Graph Store IRI itself is not defined. -/
def gsDeleteOk (st : GraphStore) (tgt : GraphTarget) (resp : GSResponse) (st' : GraphStore) : Bool :=
  match tgt with
  | .graphStore => true
  | .badRequest => resp.status == 400 && st'.sameb st
  | t => match st.content t with
    | none => resp.status == 404 && st'.sameb st
    | some _ =>
      ((resp.status == 200 || resp.status == 204) && st'.sameb (deleteStore st t)) ||
      (resp.status == 202 && (st'.sameb st || st'.sameb (deleteStore st t))) ||
      (Status.isFailure resp.status && st'.sameb st)

/-- 5.5 the effect of `INSERT DATA { [GRAPH <g>] { P } }` on the identified graph (creating a named
graph that does not exist, as SPARQL Update does). -/
def insertDataStore (st : GraphStore) (t : GraphTarget) (P : Graph) : GraphStore :=
  match t with
  | .named g => match st.get g with
    | some H => st.setNamed g (H ++ P)
    | none => st.setNamed g P
  | .defaultGraph => { st with default := st.default ++ P }
  | _ => st

/-- 5.5 POST on graph content, for one parse outcome: 415 / 400 (MUST); otherwise "an RDF merge of
the enclosed RDF payload ... into the RDF graph content" with a success code (no particular one is
named); or a server failure with the store unchanged. -/
def postOutcomeOk (st : GraphStore) (t : GraphTarget) (res : ParseResult) (resp : GSResponse)
    (st' : GraphStore) : Bool :=
  match res with
  | .unsupportedMediaType => resp.status == 415 && st'.sameb st
  | .syntaxError => resp.status == 400 && st'.sameb st
  | .ok P =>
    (Status.is2xx resp.status && st'.sameb (insertDataStore st t P)) ||
    (Status.is5xx resp.status && st'.sameb st)

/-- 5.5 POST on the Graph Store, for one parse outcome: 415 / 400 (MUST); otherwise the server "MUST
create a new RDF graph comprised of the statements in the RDF payload and return a designated
graph IRI associated with the new graph": a success code, the IRI returned (here: in `Location`),
naming no graph of the old store, and the new store is the old one plus that graph. -/
def postStoreOutcomeOk (st : GraphStore) (res : ParseResult) (resp : GSResponse) (st' : GraphStore) : Bool :=
  match res with
  | .unsupportedMediaType => resp.status == 415 && st'.sameb st
  | .syntaxError => resp.status == 400 && st'.sameb st
  | .ok P =>
    (Status.is2xx resp.status &&
      match resp.location with
      | some n => (st.get n).isNone && st'.sameb (st.setNamed n P)
      | none => false) ||
    (Status.is5xx resp.status && st'.sameb st)

/-- 5.5 POST.  Empty body: "SHOULD respond with 204 No Content" (nothing changes), or the MUST
behaviour for the empty payload.  Graph content that does not exist: 404 ("should respond with a
404") or the `INSERT DATA` effect (Observation 15). -/
def gsPostOk (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) (resp : GSResponse)
    (st' : GraphStore) : Bool :=
  match tgt with
  | .badRequest => resp.status == 400 && st'.sameb st
  | .graphStore =>
    (r.payload.isEmpty && resp.status == 204 && st'.sameb st) ||
    (payloadOutcomes cfg r.payload).any (fun res => postStoreOutcomeOk st res resp st')
  | t =>
    (r.payload.isEmpty && (st.content t).isSome && Status.is2xx resp.status && st'.sameb st) ||
    ((st.content t).isNone && resp.status == 404 && st'.sameb st) ||
    (payloadOutcomes cfg r.payload).any (fun res => postOutcomeOk st t res resp st')

/-- 5.7 PATCH (informative): missing content is 404 (5.1, the operation requires the content);
otherwise a failure with the store unchanged, or success when the body is an
`application/sparql-update` request that changes only the indicated graph and the new store is
its result.  PATCH on the Graph Store IRI itself is not defined. -/
def gsPatchOk (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) (resp : GSResponse)
    (st' : GraphStore) : Bool :=
  match tgt with
  | .graphStore => true
  | .badRequest => resp.status == 400 && st'.sameb st
  | t => match st.content t with
    | none => resp.status == 404 && st'.sameb st
    | some _ =>
      (Status.isFailure resp.status && st'.sameb st) ||
      (Status.is2xx resp.status &&
        match r.mediaType, r.bodyText, t.toRef with
        | some "application/sparql-update", some txt, some ref =>
          match cfg.parseUpdate txt with
          | some ops => ops.all (fun o => o.touches == ref) &&
              (match GSOp.execSeq ops st with
               | some s => st'.sameb s
               | none => false)
          | none => false
        | _, _, _ => false)

/-- The six methods the Graph Store HTTP Protocol defines. -/
def Method.isGspMethod : Method → Bool
  | .get | .head | .put | .delete | .post | .patch => true
  | _ => false

/-- The MUST-level relation of the Graph Store HTTP Protocol:
- 5.1 status codes defined by HTTP (`gsStatusOk`);
- 5.6 no message body in an answer to HEAD;
- 4.2 an invalid indirect reference ("The query string IRI MUST be an absolute IRI and the server
  MUST respond with a 400 Bad Request if it is not") is 400, or 405 when the method is also
  unsupported (Observation 23); the store does not change;
- Section 6: a request contrary to the security policy (`cfg.authorised = false`) need not be
  carried out ("not required to carry out requested graph management operations"): a failure
  with the store unchanged is then allowed in addition;
- the operations of 5.2 to 5.7 by method; any other method: 405 (Observation 14). -/
def gsAllowed (cfg : GSConfig) (st : GraphStore) (r : Request) (resp : GSResponse) (st' : GraphStore) : Bool :=
  gsStatusOk r.method resp.status &&
  (r.method != .head || resp.payload.isNone) &&
  let tgt := identify cfg r
  if tgt == .badRequest then
    (resp.status == 400 || (!r.method.isGspMethod && resp.status == 405)) && st'.sameb st
  else
    (!cfg.authorised r.method tgt && Status.isFailure resp.status && st'.sameb st) ||
    match r.method with
    | .get => gsGetOk st r tgt false resp st'
    | .head => gsGetOk st r tgt true resp st'
    | .put => gsPutOk cfg st r tgt resp st'
    | .delete => gsDeleteOk st tgt resp st'
    | .post => gsPostOk cfg st r tgt resp st'
    | .patch => gsPatchOk cfg st r tgt resp st'
    | _ => resp.status == 405 && st'.sameb st

/-- The `Prop` form. -/
def GSAllowed (cfg : GSConfig) (st : GraphStore) (r : Request) (resp : GSResponse) (st' : GraphStore) : Prop :=
  gsAllowed cfg st r resp st' = true

instance (cfg : GSConfig) (st : GraphStore) (r : Request) (resp : GSResponse) (st' : GraphStore) :
    Decidable (GSAllowed cfg st r resp st') := inferInstanceAs (Decidable (_ = true))

/-! ## SHOULD-level rules -/

/-- The SHOULD-level rules, on top of `gsAllowed`:
- Section 6: a refusal by policy uses 401 or 403 ("may consider responding with the 401 status
  code", "the 403 status code ... can be sent");
- 5.2: a successful GET/HEAD answers in a format the `Accept` header accepts ("in any of the
  preferred representation formats specified in the Accept request-header field"; quality above 0,
  RFC 2616 14.1), and 406 only when no format the server can produce is acceptable;
- 5.2.1 (informative): a successful GET is 200;
- 5.4: an overridden DELETE is 403 ("should be returned"); a DELETE that is not overridden is
  carried out;
- 5.5: POST to the Graph Store answers 201 with a `Location` different from the request IRI; an
  empty body is answered with 204;
- 5.7: a patch that changes another graph is answered with 422 ("it would be prudent"). -/
def gsRecommended (cfg : GSConfig) (st : GraphStore) (r : Request) (resp : GSResponse) (st' : GraphStore) : Bool :=
  gsAllowed cfg st r resp st' &&
  let tgt := identify cfg r
  (if tgt == .badRequest then true
   else if !cfg.authorised r.method tgt then resp.status == 401 || resp.status == 403
   else match r.method with
    | .get | .head =>
      (if Status.is2xx resp.status then
         resp.status == 200 && (match resp.format with | some f => r.acceptsQ f | none => false)
       else true) &&
      (if resp.status == 406 then !(cfg.serialisable.any r.acceptsQ) else true)
    | .delete =>
      (match st.content tgt with
       | some _ => if cfg.deleteOverridden tgt then resp.status == 403
                   else (resp.status == 200 || resp.status == 204 || resp.status == 202)
       | none => true)
    | .post =>
      (if r.payload.isEmpty then resp.status == 204
       else if tgt == .graphStore && Status.is2xx resp.status then
         resp.status == 201 && resp.location != some r.requestIriNoQuery
       else true)
    | .patch =>
      (match st.content tgt, tgt.toRef, r.bodyText with
       | some _, some ref, some txt =>
         match cfg.parseUpdate txt with
         | some ops => if ops.all (fun o => o.touches == ref) then true else resp.status == 422
         | none => true
       | _, _, _ => true)
    | _ => true)

/-! ## The reference handler satisfies the relation -/

theorem sameb_self (st : GraphStore) : st.sameb st = true := GraphStore.sameb_refl st

theorem gsGet_ok (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget)
    (hb : tgt ≠ .badRequest) : gsGetOk st r tgt false (gsGet cfg st r tgt) st = true := by
  unfold gsGetOk gsGet
  rw [sameb_self, Bool.true_and]
  cases tgt with
  | badRequest => exact absurd rfl hb
  | graphStore => rfl
  | named g =>
    simp only []
    cases hc : st.content (.named g) with
    | none => rfl
    | some G =>
      simp only []
      unfold getContentOk chooseFormat
      cases ha : hdr r.headers "Accept" with
      | none =>
        have := cfg.defaultFormat_ok
        rcases this with h | h | h <;> simp [h, Graph.eqvb_refl, isDefaultGetFormat, Status.is2xx]
      | some a =>
        cases hf : cfg.serialisable.find? (fun mt => r.accepts mt) with
        | none => simp
        | some f => simp [Graph.eqvb_refl, Status.is2xx]
  | defaultGraph =>
    simp only []
    unfold getContentOk chooseFormat
    simp only [GraphStore.content]
    cases ha : hdr r.headers "Accept" with
    | none =>
      have := cfg.defaultFormat_ok
      rcases this with h | h | h <;> simp [h, Graph.eqvb_refl, isDefaultGetFormat, Status.is2xx]
    | some a =>
      cases hf : cfg.serialisable.find? (fun mt => r.accepts mt) with
      | none => simp
      | some f => simp [Graph.eqvb_refl, Status.is2xx]

theorem gsHead_ok (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget)
    (hb : tgt ≠ .badRequest) : gsGetOk st r tgt true (gsHead cfg st r tgt) st = true := by
  unfold gsGetOk gsHead gsGet
  rw [sameb_self, Bool.true_and]
  cases tgt with
  | badRequest => exact absurd rfl hb
  | graphStore => rfl
  | named g =>
    simp only []
    cases hc : st.content (.named g) with
    | none => rfl
    | some G =>
      simp only []
      unfold getContentOk chooseFormat
      cases ha : hdr r.headers "Accept" with
      | none =>
        have := cfg.defaultFormat_ok
        rcases this with h | h | h <;> simp [h, isDefaultGetFormat, Status.is2xx]
      | some a =>
        cases hf : cfg.serialisable.find? (fun mt => r.accepts mt) with
        | none => simp
        | some f => simp [Status.is2xx]
  | defaultGraph =>
    simp only []
    unfold getContentOk chooseFormat
    simp only [GraphStore.content]
    cases ha : hdr r.headers "Accept" with
    | none =>
      have := cfg.defaultFormat_ok
      rcases this with h | h | h <;> simp [h, isDefaultGetFormat, Status.is2xx]
    | some a =>
      cases hf : cfg.serialisable.find? (fun mt => r.accepts mt) with
      | none => simp
      | some f => simp [Status.is2xx]

theorem gsPut_ok (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget)
    (hb : tgt ≠ .badRequest) :
    gsPutOk cfg st r tgt (gsPut cfg st r tgt).1 (gsPut cfg st r tgt).2 = true := by
  cases tgt with
  | badRequest => exact absurd rfl hb
  | graphStore => simp [gsPut, gsPutOk]
  | named g =>
    simp only [gsPut, gsPutOk]
    cases hp : r.payload with
    | multipart ps => simp [sameb_self]
    | single ct body =>
      simp only [payloadOutcomes, Bool.false_or]
      apply List.any_eq_true.2
      refine ⟨parseSingle cfg ct body, parseSingle_mem _ _ _, ?_⟩
      cases hres : parseSingle cfg ct body with
      | unsupportedMediaType => simp [putOutcomeOk, sameb_self]
      | syntaxError => simp [putOutcomeOk, sameb_self]
      | ok P =>
        cases hc : st.content (.named g) <;> simp [putOutcomeOk, sameb_self, hc]
  | defaultGraph =>
    simp only [gsPut, gsPutOk]
    cases hp : r.payload with
    | multipart ps => simp [sameb_self]
    | single ct body =>
      simp only [payloadOutcomes, Bool.false_or]
      apply List.any_eq_true.2
      refine ⟨parseSingle cfg ct body, parseSingle_mem _ _ _, ?_⟩
      cases hres : parseSingle cfg ct body with
      | unsupportedMediaType => simp [putOutcomeOk, sameb_self]
      | syntaxError => simp [putOutcomeOk, sameb_self]
      | ok P => simp [putOutcomeOk, sameb_self, GraphStore.content]

theorem gsDelete_ok (cfg : GSConfig) (st : GraphStore) (tgt : GraphTarget) (hb : tgt ≠ .badRequest) :
    gsDeleteOk st tgt (gsDelete cfg st tgt).1 (gsDelete cfg st tgt).2 = true := by
  cases tgt with
  | badRequest => exact absurd rfl hb
  | graphStore => simp [gsDelete, gsDeleteOk]
  | named g =>
    simp only [gsDelete, gsDeleteOk]
    cases hc : st.content (.named g) with
    | none => simp [sameb_self]
    | some G =>
      cases hd : cfg.deleteOverridden (.named g) <;>
        simp [hd, sameb_self, Status.isFailure, Status.is4xx]
  | defaultGraph =>
    simp only [gsDelete, gsDeleteOk, GraphStore.content]
    cases hd : cfg.deleteOverridden .defaultGraph <;>
      simp [hd, sameb_self, Status.isFailure, Status.is4xx]

theorem insertDataStore_existing (st : GraphStore) (t : GraphTarget) (P G : Graph)
    (h : st.content t = some G) : insertDataStore st t P = postStore st t P := by
  cases t with
  | named g => simp_all [insertDataStore, postStore, GraphStore.content]
  | defaultGraph => rfl
  | graphStore => rfl
  | badRequest => rfl

theorem gsPost_ok (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget)
    (hb : tgt ≠ .badRequest) :
    gsPostOk cfg st r tgt (gsPost cfg st r tgt).1 (gsPost cfg st r tgt).2 = true := by
  cases tgt with
  | badRequest => exact absurd rfl hb
  | graphStore =>
    simp only [gsPost, gsPostOk]
    cases he : r.payload.isEmpty with
    | true => simp [sameb_self]
    | false =>
      simp only [Bool.false_and, Bool.false_or, ite_false, Bool.false_eq_true]
      apply List.any_eq_true.2
      refine ⟨parsePayload cfg r.payload, parsePayload_mem _ _, ?_⟩
      cases hres : parsePayload cfg r.payload with
      | unsupportedMediaType => simp [postStoreOutcomeOk, sameb_self]
      | syntaxError => simp [postStoreOutcomeOk, sameb_self]
      | ok P => simp [postStoreOutcomeOk, sameb_self, cfg.fresh_new st, postNewStore, Status.is2xx]
  | named g =>
    simp only [gsPost, gsPostOk]
    cases hc : st.content (.named g) with
    | none => simp [sameb_self]
    | some G =>
      simp only []
      cases he : r.payload.isEmpty with
      | true => simp [sameb_self, Status.is2xx]
      | false =>
        simp only [ite_false, Bool.false_eq_true]
        apply Bool.or_eq_true_iff.2; right
        apply List.any_eq_true.2
        refine ⟨parsePayload cfg r.payload, parsePayload_mem _ _, ?_⟩
        cases hres : parsePayload cfg r.payload with
        | unsupportedMediaType => simp [postOutcomeOk, sameb_self]
        | syntaxError => simp [postOutcomeOk, sameb_self]
        | ok P =>
          simp [postOutcomeOk, insertDataStore_existing st _ P G hc, sameb_self, Status.is2xx]
  | defaultGraph =>
    simp only [gsPost, gsPostOk, GraphStore.content]
    cases he : r.payload.isEmpty with
    | true => simp [sameb_self, Status.is2xx]
    | false =>
      simp only [ite_false, Bool.false_eq_true]
      apply Bool.or_eq_true_iff.2; right
      apply List.any_eq_true.2
      refine ⟨parsePayload cfg r.payload, parsePayload_mem _ _, ?_⟩
      cases hres : parsePayload cfg r.payload with
      | unsupportedMediaType => simp [postOutcomeOk, sameb_self]
      | syntaxError => simp [postOutcomeOk, sameb_self]
      | ok P => simp [postOutcomeOk, insertDataStore, postStore, sameb_self, Status.is2xx]

theorem gsPatch_ok (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget)
    (hb : tgt ≠ .badRequest) :
    gsPatchOk cfg st r tgt (gsPatch cfg st r tgt).1 (gsPatch cfg st r tgt).2 = true := by
  cases tgt with
  | badRequest => exact absurd rfl hb
  | graphStore => simp [gsPatch, gsPatchOk]
  | named g =>
    simp only [gsPatch, gsPatchOk]
    cases hc : st.content (.named g) with
    | none => simp [sameb_self]
    | some G =>
      simp only []
      repeat' split
      all_goals simp_all [sameb_self, Status.isFailure, Status.is4xx, Status.is5xx, Status.is2xx,
        GraphTarget.toRef]
  | defaultGraph =>
    simp only [gsPatch, gsPatchOk, GraphStore.content]
    repeat' split
    all_goals simp_all [sameb_self, Status.isFailure, Status.is4xx, Status.is5xx, Status.is2xx,
      GraphTarget.toRef]

/-! ### Status codes of the handler -/

theorem gsGet_status (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) :
    Status.definedInRfc2616 (gsGet cfg st r tgt).status = true := by
  unfold gsGet; repeat' split
  all_goals rfl

theorem gsHead_status (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) :
    Status.definedInRfc2616 (gsHead cfg st r tgt).status = true := gsGet_status cfg st r tgt

theorem gsPut_status (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) :
    Status.definedInRfc2616 (gsPut cfg st r tgt).1.status = true := by
  unfold gsPut; repeat' split
  all_goals rfl

theorem gsDelete_status (cfg : GSConfig) (st : GraphStore) (tgt : GraphTarget) :
    Status.definedInRfc2616 (gsDelete cfg st tgt).1.status = true := by
  unfold gsDelete; repeat' split
  all_goals rfl

theorem gsPost_status (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) :
    Status.definedInRfc2616 (gsPost cfg st r tgt).1.status = true := by
  unfold gsPost; repeat' split
  all_goals rfl

theorem gsPatch_status (cfg : GSConfig) (st : GraphStore) (r : Request) (tgt : GraphTarget) :
    gsStatusOk .patch (gsPatch cfg st r tgt).1.status = true := by
  unfold gsPatch; repeat' split
  all_goals rfl

/-- The reference handler `gsHandle` of `GraphStore.lean` gives, for every configuration, store and
request, an answer and a new store that the MUST-level rules allow.  (This closes the claim listed
as "not proved" in the first version of the coverage file: every `gsHandle` answer is among those
the text allows.) -/
theorem gsHandle_allowed (cfg : GSConfig) (st : GraphStore) (r : Request) :
    gsAllowed cfg st r (gsHandle cfg st r).1 (gsHandle cfg st r).2 = true := by
  unfold gsAllowed gsHandle
  simp only []
  by_cases hb : identify cfg r = .badRequest
  · simp [hb, gsStatusOk, sameb_self]; rfl
  · by_cases ha : cfg.authorised r.method (identify cfg r) = true
    · have hg := gsGet_ok cfg st r _ hb
      have hh := gsHead_ok cfg st r _ hb
      have hpu := gsPut_ok cfg st r _ hb
      have hd := gsDelete_ok cfg st _ hb
      have hpo := gsPost_ok cfg st r _ hb
      have hpa := gsPatch_ok cfg st r _ hb
      have sg := gsGet_status cfg st r (identify cfg r)
      have sh := gsHead_status cfg st r (identify cfg r)
      have spu := gsPut_status cfg st r (identify cfg r)
      have sd := gsDelete_status cfg st (identify cfg r)
      have spo := gsPost_status cfg st r (identify cfg r)
      have spa := gsPatch_status cfg st r (identify cfg r)
      cases hm : r.method <;>
        simp_all [gsStatusOk, sameb_self, head_no_body] <;> rfl
    · simp [hb, ha, gsStatusOk, sameb_self, Status.isFailure, Status.is4xx]; rfl

end Owl2Verify.SemWeb.Full.SparqlProtocol
