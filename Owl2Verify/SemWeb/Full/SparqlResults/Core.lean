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

/-! ## Order of the header variables (XML 2.2, JSON 3.1.1) -/

/-- The projection of the query the results come from: an explicit `SELECT ?v1 ... ?vn` list,
or `SELECT *` over the in-scope variables of the pattern. -/
inductive Projection where
  | explicit (vars : List String)
  | star (inScope : List String)
  deriving DecidableEq, Repr

/-- XML 2.2: "The order of the variable names in the sequence is the order of the variable
names given to the argument of the SELECT statement in the SPARQL query.  If SELECT * is used,
the order of the names is undefined."  JSON 3.1.1: "The order of variable names should
correspond to the variables in the SELECT clause of the query, unless the query is of the form
SELECT * in which case order is not significant."  For `SELECT *` the header lists the in-scope
variables in any order (a permutation). -/
def HeadOrderOk (p : Projection) (vars : List String) : Prop :=
  match p with
  | .explicit l => vars = l
  | .star sc => vars.Perm sc

/-! ## RDF 1.1 reading of the literal kinds -/

def xsdString : String := "http://www.w3.org/2001/XMLSchema#string"

/-- Under RDF 1.1 a simple literal (`plain`) and a literal typed `xsd:string` are the same
term.  `Term.rdf11` maps both to one representative (`plain`); every other term is unchanged.
The formats themselves were written for RDF 1.0 and encode the two differently. -/
def Term.rdf11 : Term → Term
  | .lit s (.typed d) => if d = xsdString then .lit s .plain else .lit s (.typed d)
  | t => t

/-- RDF 1.1 term equality. -/
def Term.Rdf11Eq (a b : Term) : Prop := a.rdf11 = b.rdf11

theorem Term.rdf11_idem (t : Term) : t.rdf11.rdf11 = t.rdf11 := by
  cases t with
  | iri => rfl
  | bnode => rfl
  | lit s k =>
    cases k with
    | plain => rfl
    | lang => rfl
    | typed d => by_cases h : d = xsdString <;> simp [Term.rdf11, h]

/-- The solution with every term replaced by its RDF 1.1 representative. -/
def Solution.rdf11 (μ : Solution) : Solution := μ.map (fun p => (p.1, p.2.rdf11))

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

/-! ## Solutions of the W3C test suite `sparql11/csv-tsv-res` (hand-transcribed) -/

private def exo (s : String) : String := "http://example.org/" ++ s

/-- `SELECT * WHERE { ?s ?p ?o } ORDER BY ?s ?p ?o` over `csv-tsv-res/data.ttl`
(`:s3 :p3 "bar"^^xsd:string`, `:s4 :p4 4`, `:s5 :p5 5.5`, `:s6 :p6 _:o6`; the blank node's label
in a results document is arbitrary, `a` here). -/
def testData1Sols (bl : String) : SolutionSeq :=
  [ [("s", .iri (exo "s1")), ("p", .iri (exo "p1")), ("o", .iri (exo "s2"))],
    [("s", .iri (exo "s2")), ("p", .iri (exo "p2")), ("o", .lit "foo" .plain)],
    [("s", .iri (exo "s3")), ("p", .iri (exo "p3")), ("o", .lit "bar" (.typed xsdString))],
    [("s", .iri (exo "s4")), ("p", .iri (exo "p4")), ("o", .lit "4" (.typed xsdInteger))],
    [("s", .iri (exo "s5")), ("p", .iri (exo "p5")), ("o", .lit "5.5" (.typed xsdDecimal))],
    [("s", .iri (exo "s6")), ("p", .iri (exo "p6")), ("o", .bnode bl)] ]

/-- The same query over `csv-tsv-res/data2.ttl` ("some corner cases of typed literals"). -/
def testData2Sols : SolutionSeq :=
  [ [("s", .iri (exo "s1")), ("p", .iri (exo "p1")), ("o", .lit "1" (.typed xsdString))],
    [("s", .iri (exo "s2")), ("p", .iri (exo "p2")), ("o", .lit "2.2" (.typed xsdDecimal))],
    [("s", .iri (exo "s3")), ("p", .iri (exo "p3")),
      ("o", .lit "-3" (.typed "http://www.w3.org/2001/XMLSchema#negativeInteger"))],
    [("s", .iri (exo "s4")), ("p", .iri (exo "p4")), ("o", .lit "4,4" (.typed xsdString))],
    [("s", .iri (exo "s5")), ("p", .iri (exo "p5")),
      ("o", .lit "5,5" (.typed "http://example.org/myCustomDatatype"))],
    [("s", .iri (exo "s6")), ("p", .iri (exo "p6")), ("o", .lit "1.0E6" (.typed xsdDouble))],
    [("s", .iri (exo "s7")), ("p", .iri (exo "p7")),
      ("o", .lit "a7" (.typed "http://www.w3.org/2001/XMLSchema#hexBinary"))] ]

/-- A text given as its lines, each ended by LF.  (Test texts are stored line by line: the
kernel decodes a long `String` literal in time quadratic in its length.) -/
def linesLF (ls : List String) : List Char := ls.flatMap (fun l => l.toList ++ ['\n'])

/-- The same with CRLF line ends. -/
def linesCRLF (ls : List String) : List Char := ls.flatMap (fun l => l.toList ++ ['\r', '\n'])

end Owl2Verify.SemWeb.Full.SparqlResults
