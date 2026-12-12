import Owl2Verify.SemWeb.Full.Sparql12.Syntax

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Protocol

  SPARQL 1.2 Protocol (W3C Working Draft 20 November 2026), the changes: 2.1 version
  announcement (syntactic VERSION directive versus the `version` parameter, rejection of
  unsupported versions), the `version` parameter of the query and update operations (2.2, 2.3
  tables: "version (0 or 1)", media-type parameter for direct POST), the HTTP QUERY method; and
  the related rule of SPARQL 1.2 Query 4.4 and the `application/sparql-query` media type
  (Query 21: "Optional parameters: version").  HTTP itself is not modelled.
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## Requests -/

/-- 2.2 "The query operation MUST be invoked with either the HTTP GET or HTTP POST method (or, if
the SPARQL Protocol service supports such requests, the HTTP QUERY method [RFC10008])." -/
inductive HttpMethod | get | post | query
  deriving DecidableEq, Repr

/-- The three ways of sending a query (2.2 table) and the update ways (2.3 table). -/
inductive QueryVia | getParams | postUrlEncoded | postDirect | queryMethod
  deriving DecidableEq, Repr

/-- An abstract request: method, query-string / form parameters, and the media type parameters
of the Content-Type (for direct POST). -/
structure Request where
  via : QueryVia
  params : List (String × String)
  mediaTypeParams : List (String × String) := []
  body : Option String := none
  deriving Repr

def Request.count (r : Request) (k : String) : Nat := (r.params.filter (·.1 == k)).length

/-- 2.2 table: "query (exactly 1), version (0 or 1), default-graph-uri (0 or more),
named-graph-uri (0 or more)" for GET and URL-encoded POST; for direct POST the query is the body
and "application/sparql-query (with optional version media-type parameter)". -/
def Request.queryWf (r : Request) : Bool :=
  match r.via with
  | .getParams | .postUrlEncoded => r.count "query" == 1 && r.count "version" ≤ 1
  | .postDirect | .queryMethod =>
      r.count "query" == 0 && r.body.isSome && (r.mediaTypeParams.filter (·.1 == "version")).length ≤ 1

/-- 2.3 "Client requests for this operation MUST include exactly one SPARQL update request
string (parameter name: update) and MAY include a version (parameter name: version)". -/
def Request.updateWf (r : Request) : Bool :=
  match r.via with
  | .postUrlEncoded => r.count "update" == 1 && r.count "version" ≤ 1
  | .postDirect => r.count "update" == 0 && r.body.isSome &&
      (r.mediaTypeParams.filter (·.1 == "version")).length ≤ 1
  | _ => false

/-- The version passed by parameter (query string, form, or media-type parameter). -/
def Request.paramVersion (r : Request) : Option String :=
  match r.via with
  | .getParams | .postUrlEncoded => r.params.lookup "version"
  | _ => r.mediaTypeParams.lookup "version"

/-! ## 2.1 Version announcement versus Query 4.4 -/

/-- The version announced syntactically: the label of a VERSION directive in the prologue.
The grammar ([4] Prologue) allows several directives; which one counts is not said
(Observation 19); the first is taken. -/
def syntacticVersion (prologue : List PrologueItem) : Option String :=
  prologue.findSome? fun i => match i with | .version d => some d.label | _ => none

/-- Protocol 2.1: "When the version is indicated both in syntax and a parameter, they SHOULD be
the same. If they differ, parsers MUST use the version from the parameter". -/
def protocolVersion (prologue : List PrologueItem) (r : Request) : Option String :=
  match r.paramVersion with
  | some v => some v
  | none => syntacticVersion prologue

/-- Query 4.4: "The SPARQL 1.2 Protocol also provides a version announcement using the version
parameter of the Media Type.  This is considered if there is no VERSION directive." -/
def queryDocVersion (prologue : List PrologueItem) (r : Request) : Option String :=
  match syntacticVersion prologue with
  | some v => some v
  | none => r.paramVersion

/-- The two documents agree when at most one announcement is present ... -/
theorem version_rules_agree_single (prologue : List PrologueItem) (r : Request)
    (h : syntacticVersion prologue = none ∨ r.paramVersion = none) :
    protocolVersion prologue r = queryDocVersion prologue r := by
  unfold protocolVersion queryDocVersion
  rcases h with h | h <;> rw [h] <;> cases r.paramVersion <;> cases syntacticVersion prologue <;> simp_all

/-- ... but not when a VERSION directive and a different `version` parameter are both present:
Protocol 2.1 selects the parameter, Query 4.4 the directive (Observation 12). -/
theorem version_rules_conflict :
    let prologue := [PrologueItem.version ⟨"1.1"⟩]
    let r : Request := ⟨.getParams, [("query", "..."), ("version", "1.2")], [], none⟩
    protocolVersion prologue r = some "1.2" ∧ queryDocVersion prologue r = some "1.1" := by
  decide

/-- 2.1 "If a request contains a version announcement for a version that the service does not
recognize or support, the service SHOULD reject the request with a response with a 4XX HTTP
response code."  `supported` is the service's choice; Query 21 says acceptable values of the
media-type parameter "are defined in Version Labels" (SPARQL labels) while Protocol 2.1 says
"Values for the version string are discussed in RDF 1.2 Concepts" (Observation 13). -/
def shouldReject (supported : String → Bool) (announced : Option String) : Bool :=
  match announced with
  | some v => !supported v
  | none => false

def sparqlLabelKnown (v : String) : Bool := (VersionLabel.ofString? v).isSome

example : shouldReject sparqlLabelKnown (some "1.3") = true := by decide
example : shouldReject sparqlLabelKnown (some "1.2-basic") = false := by decide

/-- 2.1 "only queries that make use of SPARQL 1.2-specific functionality are encouraged to
announce their version (i.e., for queries that do not make use of SPARQL 1.2-specific
functionality it is discouraged to announce a version)": an advisory predicate. -/
def announcementDiscouraged (f : Features) (announced : Option String) : Bool :=
  announced.isSome && ConformsTo true .v11 { f with versionDirective := false }

/-- The example of Protocol 2.2.1 (the query `<< _:a foaf:name ?name >> ex:statedBy ?person`
sent with `version=1.2`): a well-formed GET request announcing 1.2 by parameter. -/
example : (⟨.getParams, [("query", "SELECT ..."), ("version", "1.2")], [], none⟩ : Request).queryWf
    = true := by decide
example : (⟨.getParams, [("query", "q"), ("version", "1.2"), ("version", "1.1")], [], none⟩ :
    Request).queryWf = false := by decide

end Owl2Verify.SemWeb.Full.Sparql12
