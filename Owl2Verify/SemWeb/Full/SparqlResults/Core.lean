/-!
  Owl2Verify.SemWeb.Full.SparqlResults.Core

  Shared abstract structure for the three SPARQL result formats:
  * SPARQL Query Results XML Format (Second Edition), W3C Rec 21 March 2013
    (https://www.w3.org/TR/rdf-sparql-XMLres/),
  * SPARQL 1.1 Query Results JSON Format, W3C Rec 21 March 2013
    (https://www.w3.org/TR/sparql11-results-json/),
  * SPARQL 1.1 Query Results CSV and TSV Formats, W3C Rec 21 March 2013
    (https://www.w3.org/TR/sparql11-results-csv-tsv/).

  RDF terms and solution sequences are defined LOCALLY here (this module imports no other
  `SemWeb.Full` module).  Modelling notes:
  * A literal is `lit lexicalForm kind` with `kind` = plain / language-tagged / typed.  The
    three formats were written for RDF 1.0 (plain vs typed literals); an RDF 1.1 simple literal
    is `typed xsd:string` and a language-tagged literal has datatype `rdf:langString`.  The
    formats encode `plain` (no datatype member) differently from `typed xsd:string`, so the
    two are kept apart here, which is what makes the round-trip theorems exact.
  * A solution (solution mapping) is an association list of bound variables (names without
    the leading `?`/`$`); unbound variables are simply absent.  `Solution.get` is the partial
    function it denotes.  A solution sequence is a list of solutions (order is significant).
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-- RDF literal kind: no datatype/language (RDF 1.0 plain), language tag, or datatype IRI. -/
inductive LitKind where
  | plain
  | lang (tag : String)
  | typed (dt : String)
  deriving DecidableEq, Repr

/-- RDF term (SPARQL Query 1.1 section 4: IRI, literal, blank node), as used by the results
formats.  Blank nodes carry their label. -/
inductive Term where
  | iri (i : String)
  | bnode (label : String)
  | lit (lex : String) (k : LitKind)
  deriving DecidableEq, Repr

/-- A solution: association list variable name -> RDF term (unbound variables are absent). -/
abbrev Solution := List (String × Term)

/-- A solution sequence (order significant). -/
abbrev SolutionSeq := List Solution

/-- The partial function denoted by a solution (first binding wins). -/
def Solution.get : Solution → String → Option Term
  | [], _ => none
  | (k, t) :: r, v => if k = v then some t else Solution.get r v

/-- Two solutions denote the same partial function. -/
def Solution.Equiv (μ ν : Solution) : Prop := ∀ v, μ.get v = ν.get v

/-- Well-formed solution over the projected variables `vars`: each variable bound at most once,
and only variables of the header are bound (JSON 3.2.1: "Each variable name that appears as a
key ... will have appeared in the "vars" array"; XML 2.3.1 likewise). -/
def Solution.WF (vars : List String) (μ : Solution) : Prop :=
  (μ.map Prod.fst).Nodup ∧ ∀ p ∈ μ, p.1 ∈ vars

/-- Header of a results document: the ordered projected variables (empty for ASK results) and
the `link` references (relative URIs as strings; JSON 3.1.2, XML 2.2). -/
structure Header where
  vars : List String
  links : List String
  deriving DecidableEq, Repr

/-- Body: `results`/`bindings` for SELECT, `boolean` for ASK. -/
inductive Body where
  | bindings (sols : SolutionSeq)
  | boolean (b : Bool)
  deriving DecidableEq, Repr

/-- Abstract SPARQL results document (common to XML 2, JSON 2, 3, 4): a head, and either a
solution sequence or a boolean. -/
structure SrDoc where
  head : Header
  body : Body
  deriving DecidableEq, Repr

/-- XML 2.2: "For a boolean query result, no elements are required inside head and variable
must not be present."  (Used as the precondition of the round trip theorems.) -/
def SrDoc.BooleanHeadOk (d : SrDoc) : Prop :=
  match d.body with
  | .boolean _ => d.head.vars = []
  | .bindings _ => True

/-- Full well-formedness: boolean head has no variables; every solution is well-formed w.r.t.
the head variables. -/
def SrDoc.WF (d : SrDoc) : Prop :=
  d.BooleanHeadOk ∧
  match d.body with
  | .bindings sols => ∀ μ ∈ sols, Solution.WF d.head.vars μ
  | .boolean _ => True

theorem SrDoc.WF.booleanHeadOk {d : SrDoc} (h : d.WF) : d.BooleanHeadOk := h.1

/-- Total `Option` traversal of a list. -/
def mapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: r => match f a with
    | none => none
    | some b => match mapOpt f r with
      | none => none
      | some bs => some (b :: bs)

theorem mapOpt_map {α β γ : Type} (f : β → Option γ) (g : α → β) (l : List α) (h : α → γ)
    (hf : ∀ a ∈ l, f (g a) = some (h a)) : mapOpt f (l.map g) = some (l.map h) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, mapOpt]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx]))]

theorem mapOpt_map_id {α β : Type} (f : β → Option α) (g : α → β) (l : List α)
    (hf : ∀ a ∈ l, f (g a) = some a) : mapOpt f (l.map g) = some l := by
  have := mapOpt_map f g l id hf
  simpa using this

/-- Well-known IRIs used by the formats' examples. -/
def xsdInteger : String := "http://www.w3.org/2001/XMLSchema#integer"
def xsdDecimal : String := "http://www.w3.org/2001/XMLSchema#decimal"
def xsdDouble : String := "http://www.w3.org/2001/XMLSchema#double"
def xsdBoolean : String := "http://www.w3.org/2001/XMLSchema#boolean"
def rdfXMLLiteral : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral"

/-! ## The example of CSV/TSV section 1.1 -/

/-- Section 1.1 "Example": the variables `x` and `literal`. -/
def table11Vars : List String := ["x", "literal"]

/-- Section 1.1 "Example": the eight rows of the table (the comment column is not part of the
table).  The labels `b0`, `b1` are those of the CSV example (3.3); the TSV example (4.3) uses
`blank0`, `blank1` for the same terms. -/
def table11Rows : SolutionSeq :=
  [ [("x", .iri "http://example/x"), ("literal", .lit "String" .plain)],
    [("x", .iri "http://example/x"), ("literal", .lit "String-with-dquote\"" .plain)],
    [("x", .bnode "b0"), ("literal", .lit "Blank node" .plain)],
    [("literal", .lit "Missing 'x'" .plain)],
    [],
    [("x", .iri "http://example/x")],
    [("x", .bnode "b1"), ("literal", .lit "String-with-lang" (.lang "en"))],
    [("x", .bnode "b1"), ("literal", .lit "123" (.typed xsdInteger))] ]

end Owl2Verify.SemWeb.Full.SparqlResults
