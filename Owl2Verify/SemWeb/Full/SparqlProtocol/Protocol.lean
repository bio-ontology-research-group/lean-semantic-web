import Owl2Verify.SemWeb.Full.SparqlProtocol.Common

/-!
# SPARQL 1.1 Protocol (W3C Recommendation, 21 March 2013)

Part 1 of `SparqlProtocol`.  The query and update operations, their parameters, the rules for how
the protocol-supplied RDF Dataset relates to the query's `FROM` and the update's `USING`/`WITH`,
status codes and content types, and the conformance section, as a model of HTTP requests and
responses with a decidable predicate "this response is allowed for this request".

Parameters (fields of `Engine`): SPARQL query and update parsing, query evaluation, update
execution, retrieval of graphs by IRI, the implementation-defined default dataset, and the
service's base IRI.
-/

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-! ## Terminology (Section 1.2) and shared vocabulary -/

/-- The four SPARQL query forms ([SPARQL]). -/
inductive QueryForm where
  | select | ask | construct | describe
  deriving DecidableEq, Repr

/-- A solution mapping of a query result, as variable/term pairs. -/
abbrev Solution := List (String × Term)

/-- The result of a query: a solution sequence (SELECT), a boolean (ASK), or an RDF graph
(CONSTRUCT, DESCRIBE).  This is an abstract result, not a serialisation. -/
inductive QueryResult where
  | select (vars : List String) (rows : List Solution)
  | ask (b : Bool)
  | graph (g : Graph)
  deriving DecidableEq, Repr

/-- A result is of the shape its query form produces. -/
def QueryResult.matchesForm : QueryResult → QueryForm → Bool
  | .select _ _, .select => true
  | .ask _, .ask => true
  | .graph _, .construct => true
  | .graph _, .describe => true
  | _, _ => false

/-- A parsed SPARQL query, as far as the protocol needs it: its form, its `BASE` declaration, the
dataset given by its `FROM` / `FROM NAMED` clauses, and its source text. -/
structure ParsedQuery where
  form : QueryForm
  base : Option IRI := none
  fromClause : DatasetDesc := {}
  text : String
  deriving DecidableEq, Repr

/-- One operation of a SPARQL Update request, as far as the protocol needs it: whether and how
it carries `WITH`, `USING`, `USING NAMED`, and its remaining text. -/
structure UpdOp where
  withGraph : Option IRI := none
  usingGraphs : List IRI := []
  usingNamedGraphs : List IRI := []
  text : String
  deriving DecidableEq, Repr

/-- The operation has a `USING`, `USING NAMED` or `WITH` clause. -/
def UpdOp.hasDatasetClause (op : UpdOp) : Bool :=
  op.withGraph.isSome || !op.usingGraphs.isEmpty || !op.usingNamedGraphs.isEmpty

/-! ## 2 SPARQL Protocol Operations -/

/-- The three query parameter names of 2.1. -/
def queryParamNames : List String := ["query", "default-graph-uri", "named-graph-uri"]
/-- The three update parameter names of 2.2. -/
def updateParamNames : List String := ["update", "using-graph-uri", "using-named-graph-uri"]
/-- All six protocol parameter names. -/
def protocolParamNames : List String := queryParamNames ++ updateParamNames

/-- No protocol parameter occurs (table column "Query String Parameters: None"). -/
def noProtocolParams (ps : List (String × String)) : Bool :=
  ps.all (fun p => !(protocolParamNames.contains p.1))

/-- The request's `Content-Type` header has no `charset` other than UTF-8 ("UTF-8 is the only
valid charset here", 2.1.3).  For `application/sparql-update` (2.2.2) the same rule comes from the
media type registration in SPARQL 1.1 Update ("The encoding is always UTF-8"), not from the
Protocol text. -/
def utf8Only (r : Request) : Bool :=
  match hdr r.headers "Content-Type" with
  | none => true
  | some ct => (charsetOf? ct).all (· == "utf-8")

/-! ### 2.1 query operation -/

/-- 2.1 table: the three ways to send a query. -/
inductive QueryBinding where
  /-- 2.1.1 query via GET -/
  | viaGet
  /-- 2.1.2 query via POST with URL-encoded parameters -/
  | viaUrlEncodedPost
  /-- 2.1.3 query via POST directly -/
  | viaPostDirectly
  deriving DecidableEq, Repr

/-- The content of a query operation request: exactly one `query`, zero or more
`default-graph-uri`, zero or more `named-graph-uri`. -/
structure QueryRequest where
  binding : QueryBinding
  query : String
  defaultGraphUris : List IRI
  namedGraphUris : List IRI
  deriving DecidableEq, Repr

/-- The RDF Dataset specified by the protocol request (2.1.4). -/
def QueryRequest.dataset (q : QueryRequest) : DatasetDesc :=
  { default := q.defaultGraphUris, named := q.namedGraphUris }

/-- 2.1: does this HTTP request conform to one of the three query bindings?  If so, its content.
- GET (2.1.1): parameters in the query string, "MUST NOT include a message body"; exactly one
  `query`.
- URL-encoded POST (2.1.2): `Content-Type: application/x-www-form-urlencoded`, the parameters in
  the body, none in the query string; exactly one `query`.
- POST directly (2.1.3): `Content-Type: application/sparql-query`, the query as the body in UTF-8,
  `default-graph-uri` and `named-graph-uri` in the query string. -/
def Request.asQueryRequest (r : Request) : Option QueryRequest :=
  match r.method with
  | .get =>
    match r.body, r.urlParams with
    | .none, some ps =>
      match paramValues "query" ps with
      | [q] => some { binding := .viaGet, query := q,
                      defaultGraphUris := paramValues "default-graph-uri" ps,
                      namedGraphUris := paramValues "named-graph-uri" ps }
      | _ => none
    | _, _ => none
  | .post =>
    match r.mediaType, r.urlParams, r.body with
    | some "application/x-www-form-urlencoded", some ups, .raw b =>
      if noProtocolParams ups then
        match parseParams true b with
        | some bps =>
          match paramValues "query" bps with
          | [q] => some { binding := .viaUrlEncodedPost, query := q,
                          defaultGraphUris := paramValues "default-graph-uri" bps,
                          namedGraphUris := paramValues "named-graph-uri" bps }
          | _ => none
        | none => none
      else none
    | some "application/sparql-query", some ups, .raw q =>
      if (paramValues "query" ups).isEmpty && utf8Only r then
        some { binding := .viaPostDirectly, query := q,
               defaultGraphUris := paramValues "default-graph-uri" ups,
               namedGraphUris := paramValues "named-graph-uri" ups }
      else none
    | _, _, _ => none
  | _ => none

/-! ### 2.2 update operation -/

/-- 2.2 table: the two ways to send an update request. -/
inductive UpdateBinding where
  /-- 2.2.1 update via POST with URL-encoded parameters -/
  | viaUrlEncodedPost
  /-- 2.2.2 update via POST directly -/
  | viaPostDirectly
  deriving DecidableEq, Repr

/-- The content of an update operation request: exactly one `update`, zero or more
`using-graph-uri`, zero or more `using-named-graph-uri`. -/
structure UpdateRequest where
  binding : UpdateBinding
  update : String
  usingGraphUris : List IRI
  usingNamedGraphUris : List IRI
  deriving DecidableEq, Repr

/-- 2.2: does this HTTP request conform to one of the two update bindings?  "The update operation
must be invoked using the HTTP POST method." -/
def Request.asUpdateRequest (r : Request) : Option UpdateRequest :=
  match r.method with
  | .post =>
    match r.mediaType, r.urlParams, r.body with
    | some "application/x-www-form-urlencoded", some ups, .raw b =>
      if noProtocolParams ups then
        match parseParams true b with
        | some bps =>
          match paramValues "update" bps with
          | [u] => some { binding := .viaUrlEncodedPost, update := u,
                          usingGraphUris := paramValues "using-graph-uri" bps,
                          usingNamedGraphUris := paramValues "using-named-graph-uri" bps }
          | _ => none
        | none => none
      else none
    | some "application/sparql-update", some ups, .raw u =>
      if (paramValues "update" ups).isEmpty && utf8Only r then
        some { binding := .viaPostDirectly, update := u,
               usingGraphUris := paramValues "using-graph-uri" ups,
               usingNamedGraphUris := paramValues "using-named-graph-uri" ups }
      else none
    | _, _, _ => none
  | _ => none

/-- 2: a request is a SPARQL Protocol request when it conforms to a query or an update binding. -/
inductive Operation where
  | query (q : QueryRequest)
  | update (u : UpdateRequest)
  deriving DecidableEq, Repr

/-! ## The service model (parameters) -/

/-- A SPARQL Protocol service, with everything the protocol delegates as a field.
- `parseQuery`, `parseUpdate`: the SPARQL and SPARQL Update grammars ("legal sequence of
  characters in the language defined by the SPARQL grammar").
- `load`: retrieving a graph by IRI; `none` models "could not be retrieved" (example 3.1.10).
- `defaultDataset`: "an implementation-defined default RDF dataset" (2.1.4).
- `evalQuery`, `execUpdate`: SPARQL Query evaluation and SPARQL Update execution, the latter on a
  Graph Store; `execUpdate = none` is an update failure.
- `allowsClientDataset`: whether protocol clients may specify the RDF Dataset (2.1.4).
- `supportsQuery`, `supportsUpdate`: which operations are implemented (5 Conformance).
- `baseIri`: "SPARQL Protocol services must define their own base URI" (2.3). -/
structure Engine where
  parseQuery : String → Option ParsedQuery
  parseUpdate : String → Option (List UpdOp)
  load : IRI → Option Graph
  defaultDataset : DatasetDesc
  evalQuery : ParsedQuery → Dataset → QueryResult
  execUpdate : List UpdOp → GraphStore → Option GraphStore
  allowsClientDataset : Bool
  supportsQuery : Bool
  supportsUpdate : Bool
  baseIri : IRI
  /-- Assumed of the evaluator: a result has the shape of its query form. -/
  eval_form : ∀ pq ds, (evalQuery pq ds).matchesForm pq.form = true

/-! ## 2.1.4 and 2.2.3 Specifying an RDF Dataset -/

/-- Build the RDF Dataset described by IRIs: the default graph is the RDF merge of the graphs of
all default IRIs; fails if some graph cannot be retrieved. -/
def buildDataset (load : IRI → Option Graph) (d : DatasetDesc) : Option Dataset :=
  match d.default.mapM load, d.named.mapM (fun g => (load g).map (fun G => (g, G))) with
  | some gs, some ns => some ⟨gs.foldl Graph.merge [], ns⟩
  | _, _ => none

/-- 2.1.4: "If different RDF Datasets are specified in both the protocol request and the SPARQL
query string, then the SPARQL service must execute the query using the RDF Dataset given in the
protocol request."  "If an RDF Dataset is not specified in either the protocol request or the
SPARQL query string, then implementations may execute the query against an
implementation-defined default RDF dataset."  Modelling note: the protocol dataset replaces the
query dataset as a whole as soon as either of its two parameter lists is non-empty. -/
def effectiveQueryDataset (e : Engine) (q : QueryRequest) (pq : ParsedQuery) : DatasetDesc :=
  if !q.dataset.isEmpty then q.dataset
  else if !pq.fromClause.isEmpty then pq.fromClause
  else e.defaultDataset

/-- 2.2.3: "It is an error to supply the using-graph-uri or using-named-graph-uri parameters when
using this protocol to convey a SPARQL 1.1 Update request that contains an operation that uses
the USING, USING NAMED, or WITH clause." -/
def updateDatasetConflict (u : UpdateRequest) (ops : List UpdOp) : Bool :=
  (!u.usingGraphUris.isEmpty || !u.usingNamedGraphUris.isEmpty) && ops.any UpdOp.hasDatasetClause

/-- 2.2.3: "A SPARQL Update processor should treat each occurrence of the using-graph-uri=g
parameter ... as if a USING <g> clause were included for every operation in the SPARQL 1.1 Update
request. Similarly, ... using-named-graph-uri=g ... as if a USING NAMED <g> clause were
included." -/
def applyProtocolDataset (u : UpdateRequest) (op : UpdOp) : UpdOp :=
  { op with
    usingGraphs := op.usingGraphs ++ u.usingGraphUris
    usingNamedGraphs := op.usingNamedGraphs ++ u.usingNamedGraphUris }

/-- The update operations as executed: each with the protocol's dataset added. -/
def effectiveUpdateOps (u : UpdateRequest) (ops : List UpdOp) : List UpdOp :=
  ops.map (applyProtocolDataset u)

/-! ## 2.3 Determining the Base IRI -/

/-- 2.3: "The BASE keyword in a SPARQL query or a SPARQL update request string defines the Base IRI
... SPARQL Protocol services must define their own base URI, which may be the service endpoint."
The base IRI against which relative IRIs are resolved: the embedded `BASE` (RFC 3986 5.1.1) if
there is one, otherwise the service's own (5.1.4).  Dereferencing (5.1.3) is not used.  The
resolution itself (RFC 3986 5.2) is delegated: it is any function `resolve`. -/
def effectiveBase (e : Engine) (embedded : Option IRI) : IRI := embedded.getD e.baseIri

/-- Resolve a relative reference by a given resolver (RFC 3986 5.2, a parameter). -/
def resolveIri (resolve : IRI → IRI → IRI) (e : Engine) (embedded : Option IRI) (ref : IRI) : IRI :=
  resolve (effectiveBase e embedded) ref

/-! ## Responses -/

/-- Result document formats of 2.1.6: "XML, JSON, or CSV/TSV". -/
inductive ResultsFormat where
  | xml | json | csv | tsv
  deriving DecidableEq, Repr

/-- The media type defined for each results format. -/
def ResultsFormat.mediaType : ResultsFormat → String
  | .xml => "application/sparql-results+xml"
  | .json => "application/sparql-results+json"
  | .csv => "text/csv"
  | .tsv => "text/tab-separated-values"

/-- RDF serialisations of 2.1.6: "for example, in the RDF/XML syntax, or an equivalent RDF graph
serialization". -/
inductive RdfFormat where
  | rdfxml | turtle | ntriples | jsonld
  deriving DecidableEq, Repr

/-- The media type of each RDF serialisation. -/
def RdfFormat.mediaType : RdfFormat → String
  | .rdfxml => "application/rdf+xml"
  | .turtle => "text/turtle"
  | .ntriples => "application/n-triples"
  | .jsonld => "application/ld+json"

/-- Response message body. -/
inductive RespBody where
  | none
  /-- A SPARQL Results Document (SELECT or ASK) in a given format. -/
  | results (f : ResultsFormat) (r : QueryResult)
  /-- An RDF graph serialised in a given format (CONSTRUCT or DESCRIBE). -/
  | graph (f : RdfFormat) (g : Graph)
  /-- Any other text (error messages, implementation-defined bodies). -/
  | text (s : String)
  deriving DecidableEq, Repr

/-- An HTTP response. -/
structure Response where
  status : Nat
  headers : List (String × String) := []
  body : RespBody := .none
  deriving DecidableEq, Repr

/-- Media type of the response's `Content-Type` header. -/
def Response.contentType (r : Response) : Option String :=
  (hdr r.headers "Content-Type").map mediaTypeOf

/-- "The content type of the response to a successful query operation must be the media type
defined for the format of the response body." -/
def RespBody.mediaType : RespBody → Option String
  | .results f _ => some f.mediaType
  | .graph f _ => some f.mediaType
  | _ => Option.none

/-- A response body is a serialisation of a query result: a results document for SELECT/ASK, an
RDF graph for DESCRIBE/CONSTRUCT (2.1.6). -/
def RespBody.represents : RespBody → QueryResult → Bool
  | .results _ r, r' => (match r with | .graph _ => false | _ => true) && decide (r = r')
  | .graph _ g, .graph g' => Graph.eqvb g g'
  | _, _ => false

/-! ## 2.1.6 / 2.1.7 and 2.2.4 / 2.2.5: which responses are allowed -/

/-- 2.1.6 and 2.1.7.  Allowed responses to a query operation:
- not implemented: any 4XX or 5XX;
- query not a legal SPARQL string: 400 ("400 if the SPARQL query supplied in the request is not a
  legal sequence of characters");
- otherwise: a failure (500 for failure or refusal, "other 4XX or 5XX" for other conditions);
  or a 3XX ("may choose instead to use a 3XX response code"); or a 2XX whose body is a
  serialisation of the query's result over the effective dataset of 2.1.4 (so a dataset that
  cannot be retrieved allows no 2XX), with `Content-Type` the body format's media type. -/
def Engine.queryResponseOk (e : Engine) (q : QueryRequest) (resp : Response) : Bool :=
  if !e.supportsQuery then Status.isFailure resp.status
  else
    match e.parseQuery q.query with
    | none => resp.status == 400
    | some pq =>
      Status.isFailure resp.status || Status.is3xx resp.status ||
      (Status.is2xx resp.status &&
        match buildDataset e.load (effectiveQueryDataset e q pq) with
        | some ds =>
          resp.body.represents (e.evalQuery pq ds) && resp.body.mediaType.isSome &&
          resp.contentType == resp.body.mediaType
        | none => false)

/-- 2.2.4 and 2.2.5.  Allowed responses to an update operation:
- not implemented, or the update string is not legal, or it contains a dataset clause while the
  request carries `using-graph-uri` / `using-named-graph-uri` ("it is an error"), or the update
  fails: a failure (4XX or 5XX);
- otherwise a failure ("other 4XX or 5XX for other failure conditions"), a 2XX or a 3XX. -/
def Engine.updateResponseOk (e : Engine) (st : GraphStore) (u : UpdateRequest) (resp : Response) : Bool :=
  if !e.supportsUpdate then Status.isFailure resp.status
  else
    match e.parseUpdate u.update with
    | none => Status.isFailure resp.status
    | some ops =>
      if updateDatasetConflict u ops then Status.isFailure resp.status
      else
        match e.execUpdate (effectiveUpdateOps u ops) st with
        | none => Status.isFailure resp.status
        | some _ => Status.isFailure resp.status || Status.is2xx resp.status || Status.is3xx resp.status

/-- The SHOULD-level conditions beyond `queryResponseOk`: "a protocol service should use a 2XX
HTTP response code for a successful query". -/
def Engine.queryResponseRecommended (e : Engine) (q : QueryRequest) (resp : Response) : Bool :=
  e.queryResponseOk q resp && !Status.is3xx resp.status

/-- The SHOULD-level conditions beyond `updateResponseOk`: 2XX for success, 400 for an illegal
update string, 500 for failed execution. -/
def Engine.updateResponseRecommended (e : Engine) (st : GraphStore) (u : UpdateRequest)
    (resp : Response) : Bool :=
  e.updateResponseOk st u resp && !Status.is3xx resp.status &&
  (if !e.supportsUpdate then true
   else match e.parseUpdate u.update with
        | none => resp.status == 400
        | some ops =>
          if updateDatasetConflict u ops then true
          else match e.execUpdate (effectiveUpdateOps u ops) st with
               | none => resp.status == 500
               | some _ => true)

/-- 2.1.5 "Protocol clients should use HTTP content negotiation": the response's body format is
acceptable according to the request's `Accept` header (a client-side expectation, not a
conformance condition). -/
def respectsAccept (r : Request) (resp : Response) : Bool :=
  match resp.body.mediaType with
  | some mt => r.accepts mt
  | none => true

/-- "this response is allowed for this request": the decidable predicate asked for.  A request that
is not a SPARQL Protocol request (it fits no binding of 2.1 / 2.2) is unconstrained by this
specification (modelling note, see Observations); a request that fits both a query and an update
binding is answered correctly if it is a correct answer to either. -/
def Engine.responseOk (e : Engine) (st : GraphStore) (r : Request) (resp : Response) : Bool :=
  match r.asQueryRequest, r.asUpdateRequest with
  | none, none => true
  | some q, none => e.queryResponseOk q resp
  | none, some u => e.updateResponseOk st u resp
  | some q, some u => e.queryResponseOk q resp || e.updateResponseOk st u resp

/-- The `Prop` form of the allowed-response predicate. -/
def Engine.Allowed (e : Engine) (st : GraphStore) (r : Request) (resp : Response) : Prop :=
  e.responseOk st r resp = true

instance (e : Engine) (st : GraphStore) (r : Request) (resp : Response) :
    Decidable (e.Allowed st r resp) := inferInstanceAs (Decidable (_ = true))

/-- Exchange-level predicate: the response is allowed, and the new store is the one the update
produced when an update is reported successful (2XX or 3XX); a query leaves the store unchanged. -/
def Engine.exchangeOk (e : Engine) (st : GraphStore) (r : Request) (resp : Response)
    (st' : GraphStore) : Bool :=
  e.responseOk st r resp &&
  (match r.asQueryRequest, r.asUpdateRequest with
   | none, none => true
   | some _, none => decide (st' = st)
   | none, some u =>
     (Status.isFailure resp.status) ||
     (match e.parseUpdate u.update with
      | none => false
      | some ops => !updateDatasetConflict u ops &&
          decide (e.execUpdate (effectiveUpdateOps u ops) st = some st'))
   | some _, some _ => true)

/-! ## 5 Conformance -/

/-- A service's behaviour: a response and a new store for each request and store. -/
abbrev Behaviour := Request → GraphStore → Response × GraphStore

/-- 5: "A conformant SPARQL Protocol service: must implement either the query operation or the
update operation in the way described in this document; may implement both the query and update
operations; must be consistent with the normative constraints ... described in 4. Policy
Considerations."  Section 4 states only MAY-level options for services (restrictions, refusal,
omitting update, authentication) and a duty on users, so it adds no condition (see the coverage
file).  "In the way described" is formalised as: every exchange is allowed. -/
def Engine.Conformant (e : Engine) (b : Behaviour) : Prop :=
  (e.supportsQuery = true ∨ e.supportsUpdate = true) ∧
  ∀ r st, e.exchangeOk st r (b r st).1 (b r st).2 = true

/-- Section 5, status of each part of the document: normative or informative. -/
inductive PartStatus where
  | normative | informative
  deriving DecidableEq, Repr

/-- Section 5 table: the status of the parts of the SPARQL 1.1 Protocol, by section number. -/
def partStatus : String → Option PartStatus
  | "1" => some .normative
  | "2" => some .normative
  | "3" => some .informative
  | "4" => some .normative
  | "5" => some .normative
  | "6" => some .informative
  | "A.1" => some .normative
  | "A.2" => some .informative
  | _ => none

/-! ## Structural facts -/

/-- 2.1.1: a GET query request has no message body ("The HTTP request MUST NOT include a message
body"). -/
theorem asQueryRequest_get_nobody (r : Request) (q : QueryRequest) (hm : r.method = .get)
    (h : r.asQueryRequest = some q) : r.body = .none := by
  unfold Request.asQueryRequest at h
  rw [hm] at h
  cases hb : r.body with
  | none => rfl
  | raw s => simp [hb] at h
  | multipart ps => simp [hb] at h

/-- 2.2: an update request is always sent by POST. -/
theorem asUpdateRequest_post (r : Request) (u : UpdateRequest) (h : r.asUpdateRequest = some u) :
    r.method = .post := by
  unfold Request.asUpdateRequest at h
  cases hm : r.method <;> simp [hm] at h ⊢

/-- 2.1: a query request is sent by GET or POST. -/
theorem asQueryRequest_method (r : Request) (q : QueryRequest) (h : r.asQueryRequest = some q) :
    r.method = .get ∨ r.method = .post := by
  unfold Request.asQueryRequest at h
  cases hm : r.method <;> simp [hm] at h ⊢

/-- A GET request is never an update request. -/
theorem get_not_update (r : Request) (hm : r.method = .get) : r.asUpdateRequest = none := by
  unfold Request.asUpdateRequest
  rw [hm]

/-- 2.1.4: a dataset specified in the protocol request wins over the query's `FROM`. -/
theorem effective_protocol_wins (e : Engine) (q : QueryRequest) (pq : ParsedQuery)
    (h : q.dataset.isEmpty = false) : effectiveQueryDataset e q pq = q.dataset := by
  simp [effectiveQueryDataset, h]

/-- 2.1.4: without a protocol dataset the query's `FROM` is used. -/
theorem effective_query_from (e : Engine) (q : QueryRequest) (pq : ParsedQuery)
    (h : q.dataset.isEmpty = true) (h' : pq.fromClause.isEmpty = false) :
    effectiveQueryDataset e q pq = pq.fromClause := by
  simp [effectiveQueryDataset, h, h']

/-- 2.1.4: with neither, the implementation-defined default dataset. -/
theorem effective_default (e : Engine) (q : QueryRequest) (pq : ParsedQuery)
    (h : q.dataset.isEmpty = true) (h' : pq.fromClause.isEmpty = true) :
    effectiveQueryDataset e q pq = e.defaultDataset := by
  simp [effectiveQueryDataset, h, h']

/-- 2.1.4: when both specify the same dataset the result is that dataset (no ambiguity). -/
theorem effective_same (e : Engine) (q : QueryRequest) (pq : ParsedQuery)
    (h : q.dataset = pq.fromClause) (hne : pq.fromClause.isEmpty = false) :
    effectiveQueryDataset e q pq = pq.fromClause := by
  simp [effectiveQueryDataset, h, hne]

/-- 2.2.3: the error condition, spelled out. -/
theorem updateDatasetConflict_iff (u : UpdateRequest) (ops : List UpdOp) :
    updateDatasetConflict u ops = true ↔
      ((u.usingGraphUris ≠ [] ∨ u.usingNamedGraphUris ≠ []) ∧ ∃ op ∈ ops, op.hasDatasetClause = true) := by
  simp only [updateDatasetConflict, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1
    · left; intro e; simp [e] at h1
    · right; intro e; simp [e] at h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases h1 with h1 | h1
    · left; cases hx : u.usingGraphUris with
      | nil => exact absurd hx h1
      | cons _ _ => rfl
    · right; cases hx : u.usingNamedGraphUris with
      | nil => exact absurd hx h1
      | cons _ _ => rfl

/-- 2.2.3: without `using-*` parameters the operations are executed as written. -/
theorem effectiveUpdateOps_noparams (u : UpdateRequest) (ops : List UpdOp)
    (h1 : u.usingGraphUris = []) (h2 : u.usingNamedGraphUris = []) : effectiveUpdateOps u ops = ops := by
  have : ∀ op, applyProtocolDataset u op = op := by
    intro op; simp [applyProtocolDataset, h1, h2]
  simp [effectiveUpdateOps, show applyProtocolDataset u = id from funext this]

/-- 2.2.3: each `using-graph-uri=g` becomes `USING <g>` of every operation. -/
theorem applyProtocolDataset_using (u : UpdateRequest) (op : UpdOp) :
    (applyProtocolDataset u op).usingGraphs = op.usingGraphs ++ u.usingGraphUris ∧
    (applyProtocolDataset u op).usingNamedGraphs = op.usingNamedGraphs ++ u.usingNamedGraphUris := ⟨rfl, rfl⟩

/-- 2.2.3: every operation is treated, none is skipped. -/
theorem effectiveUpdateOps_length (u : UpdateRequest) (ops : List UpdOp) :
    (effectiveUpdateOps u ops).length = ops.length := by
  simp [effectiveUpdateOps]

theorem Status.not_2xx_failure {s : Nat} (h : Status.is2xx s = true) : Status.isFailure s = false := by
  simp [Status.is2xx, Status.isFailure, Status.is4xx, Status.is5xx] at h ⊢; omega

theorem Status.not_2xx_3xx {s : Nat} (h : Status.is2xx s = true) : Status.is3xx s = false := by
  simp [Status.is2xx, Status.is3xx] at h ⊢; omega

/-- 2.1.7: an illegal query string is answered with exactly 400. -/
theorem query_syntax_error_400 (e : Engine) (q : QueryRequest) (resp : Response)
    (hs : e.supportsQuery = true) (hp : e.parseQuery q.query = none) :
    e.queryResponseOk q resp = true ↔ resp.status = 400 := by
  simp [Engine.queryResponseOk, hs, hp]

/-- 5: an operation the service does not implement can only be answered with a failure. -/
theorem query_unsupported_failure (e : Engine) (q : QueryRequest) (resp : Response)
    (hs : e.supportsQuery = false) : e.queryResponseOk q resp = true ↔ Status.isFailure resp.status = true := by
  simp [Engine.queryResponseOk, hs]

theorem update_unsupported_failure (e : Engine) (st : GraphStore) (u : UpdateRequest) (resp : Response)
    (hs : e.supportsUpdate = false) :
    e.updateResponseOk st u resp = true ↔ Status.isFailure resp.status = true := by
  simp [Engine.updateResponseOk, hs]

/-- 2.2.3: with a dataset clause and `using-*` parameters, success is not allowed. -/
theorem update_conflict_failure (e : Engine) (st : GraphStore) (u : UpdateRequest) (resp : Response)
    (ops : List UpdOp) (hs : e.supportsUpdate = true) (hp : e.parseUpdate u.update = some ops)
    (hc : updateDatasetConflict u ops = true) :
    e.updateResponseOk st u resp = true ↔ Status.isFailure resp.status = true := by
  simp [Engine.updateResponseOk, hs, hp, hc]

/-- 2.2.5: an illegal update string cannot be reported successful. -/
theorem update_syntax_error_failure (e : Engine) (st : GraphStore) (u : UpdateRequest) (resp : Response)
    (hs : e.supportsUpdate = true) (hp : e.parseUpdate u.update = none) :
    e.updateResponseOk st u resp = true ↔ Status.isFailure resp.status = true := by
  simp [Engine.updateResponseOk, hs, hp]

/-- 2.1.6: a 2XX answer to a query carries the result over the effective dataset, in a body whose
media type is the `Content-Type`. -/
theorem query_success_shape (e : Engine) (q : QueryRequest) (resp : Response)
    (hs : e.supportsQuery = true) (hok : e.queryResponseOk q resp = true)
    (h2 : Status.is2xx resp.status = true) :
    ∃ pq ds, e.parseQuery q.query = some pq ∧
      buildDataset e.load (effectiveQueryDataset e q pq) = some ds ∧
      resp.body.represents (e.evalQuery pq ds) = true ∧
      resp.contentType = resp.body.mediaType ∧ resp.body.mediaType.isSome = true := by
  unfold Engine.queryResponseOk at hok
  simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  cases hp : e.parseQuery q.query with
  | none =>
    rw [hp] at hok
    simp at hok
    simp [Status.is2xx] at h2
    omega
  | some pq =>
    rw [hp] at hok
    have hf := Status.not_2xx_failure h2
    have h3 := Status.not_2xx_3xx h2
    cases hd : buildDataset e.load (effectiveQueryDataset e q pq) with
    | none =>
      simp [hd, hf, h3] at hok
    | some ds =>
      refine ⟨pq, ds, rfl, hd, ?_⟩
      simp only [hd, hf, h3, Bool.false_or, Bool.and_eq_true, h2, true_and, beq_iff_eq] at hok
      exact ⟨hok.1.1, hok.2, hok.1.2⟩

/-- The recommended answers are allowed ones. -/
theorem queryResponseRecommended_ok (e : Engine) (q : QueryRequest) (resp : Response)
    (h : e.queryResponseRecommended q resp = true) : e.queryResponseOk q resp = true := by
  simp [Engine.queryResponseRecommended] at h
  exact h.1

theorem updateResponseRecommended_ok (e : Engine) (st : GraphStore) (u : UpdateRequest) (resp : Response)
    (h : e.updateResponseRecommended st u resp = true) : e.updateResponseOk st u resp = true := by
  simp [Engine.updateResponseRecommended] at h
  exact h.1.1

/-- 5: a conformant service implements the query operation or the update operation. -/
theorem conformant_implements (e : Engine) (b : Behaviour) (h : e.Conformant b) :
    e.supportsQuery = true ∨ e.supportsUpdate = true := h.1

/-- A request that is not a SPARQL Protocol request is not constrained by the model. -/
theorem allowed_of_not_protocol (e : Engine) (st : GraphStore) (r : Request) (resp : Response)
    (h1 : r.asQueryRequest = none) (h2 : r.asUpdateRequest = none) : e.Allowed st r resp := by
  simp [Engine.Allowed, Engine.responseOk, h1, h2]

end Owl2Verify.SemWeb.Full.SparqlProtocol
