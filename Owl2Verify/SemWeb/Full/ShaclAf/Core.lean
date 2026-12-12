import Owl2Verify.SemWeb.Full.ShaclAf.Rdf

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Core

  SHACL Advanced Features (W3C WG Note 08 June 2017): the SHACL / SHACL-SPARQL pieces the
  document builds on, and the external engines it relies on, made explicit.

  * Copied from `ShaclFull.Shapes` (SHACL 2.1.3, 5.2.1, 6.2.1): the five Core target kinds,
    the prefix-declaration mechanism, parameter declarations and parameter names.
  * New: decimal numbers (the value space of the numeric literals used for sh:order), a
    stable insertion sort, label templates (SHACL 6.2.2, used by 3.2 target types).
  * Parameters (never axioms): a SPARQL 1.1 engine (`SparqlEngine`) and SHACL Core
    validation (`ShaclCore`): conformance of a node to a shape and well-formedness of shapes.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf

/-! ## SHACL 2.1.3 Core targets (copied) -/

/-- SHACL 2.1.3.1 sh:targetNode. -/
def nodeTargets (SG : Graph) (s : Term) : List Term := values SG s (sh "targetNode")

/-- SHACL 2.1.3.2 sh:targetClass: the SHACL instances of c in DG. -/
def classTargets (SG DG : Graph) (s : Term) : List Term :=
  (values SG s (sh "targetClass")).flatMap (shaclInstances DG)

/-- SHACL 2.1.3.3 implicit class targets. -/
def implicitClassTargets (SG DG : Graph) (s : Term) : List Term :=
  if (isShaclInstance SG s (sh "NodeShape") || isShaclInstance SG s (sh "PropertyShape")) &&
     isShaclInstance SG s (rdfs "Class") then shaclInstances DG s else []

/-- SHACL 2.1.3.4 sh:targetSubjectsOf. -/
def subjectsOfTargets (SG DG : Graph) (s : Term) : List Term :=
  (values SG s (sh "targetSubjectsOf")).flatMap (allSubjectsOf DG)

/-- SHACL 2.1.3.5 sh:targetObjectsOf. -/
def objectsOfTargets (SG DG : Graph) (s : Term) : List Term :=
  (values SG s (sh "targetObjectsOf")).flatMap (allValuesOf DG)

/-- SHACL 2.1.3 "The target of a shape is the union of all RDF terms produced by the
    individual targets": the Core targets only (custom targets are added in `Targets`). -/
def coreTargetOf (SG DG : Graph) (s : Term) : List Term :=
  dedup (nodeTargets SG s ++ classTargets SG DG s ++ implicitClassTargets SG DG s ++
         subjectsOfTargets SG DG s ++ objectsOfTargets SG DG s)

/-! ## SHACL 5.2.1 prefix declarations (copied) -/

/-- SHACL 5.2.1: the values of sh:prefixes/owl:imports*/sh:declare. -/
def prefixDecls (G : Graph) (x : Term) : List Term :=
  let starts := values G x (sh "prefixes")
  let reached := reachRounds (fun n => values G n (owl "imports")) ((nodes G).length + 2) starts
  dedup (reached.flatMap (fun n => values G n (sh "declare")))

def litLex : Term → Option String
  | .lit l => some l.lex
  | _ => none

/-- SHACL 5.2.1 prefix mappings (sh:prefix, sh:namespace). -/
def prefixMappings (G : Graph) (x : Term) : List (String × String) :=
  dedup ((prefixDecls G x).flatMap (fun d =>
    ((values G d (sh "prefix")).filterMap litLex).flatMap (fun p =>
      ((values G d (sh "namespace")).filterMap litLex).map (fun ns => (p, ns)))))

/-- SHACL 5.2.1 "If such a collection of prefix declarations contains multiple namespaces for
    the same value of sh:prefix, then the shapes graph is ill-formed." -/
def prefixConflict (G : Graph) (x : Term) : Bool :=
  let ms := prefixMappings G x
  ms.any (fun m => ms.any (fun m' => m.1 = m'.1 ∧ m.2 ≠ m'.2))

/-- SHACL 5.2.1 "prepending PREFIX declarations for all prefix mappings". -/
def withPrefixes (G : Graph) (x : Term) (query : String) : String :=
  String.join ((prefixMappings G x).map (fun m => "PREFIX " ++ m.1 ++ ": <" ++ m.2 ++ ">\n")) ++ query

/-! ## SHACL 6.2.1 parameter declarations (copied) -/

/-- SHACL 6.2.1 "The values of sh:parameter are called parameter declarations." -/
def parameterDecls (SG : Graph) (c : Term) : List Term := values SG c (sh "parameter")

/-- The parameter (property) of a parameter declaration: its value for sh:path. -/
def declPath (SG : Graph) (d : Term) : Option Term := (values SG d (sh "path")).head?

/-- SHACL 6.2.1 sh:optional "If set to true then the parameter declaration declares an
    optional parameter." -/
def declOptional (SG : Graph) (d : Term) : Bool := decide (trueT ∈ values SG d (sh "optional"))

/-- SHACL 6.2.1 "The parameter name of a parameter declaration is defined as the local name
    of the value of sh:path." -/
def parameterName (SG : Graph) (d : Term) : Option String :=
  match declPath SG d with
  | some (.iri s) => localName s
  | _ => none

/-- Literal lexical form of an xsd:string (or language-tagged) literal. -/
def stringValue : Term → Option String
  | .lit l => if l.dt = xsd "string" || l.dt = rdfNS ++ "langString" then some l.lex else none
  | _ => none

/-- Is the term an xsd:boolean literal "true" or "false"? -/
def isBoolLit (t : Term) : Bool := t = trueT || t = falseT

/-- Is the term a literal with datatype xsd:string? -/
def isXsdString : Term → Bool
  | .lit l => l.dt = xsd "string" && l.lang = ""
  | _ => false

/-! ## Decimal numbers (value space of xsd:decimal and its integer subtypes) -/

/-- A decimal number m × 10^(-e). -/
structure Dec where
  mant : Int
  exp : Nat
deriving DecidableEq, Repr

def pow10 : Nat → Int
  | 0 => 1
  | n + 1 => 10 * pow10 n

/-- Order of decimals by cross-multiplication. -/
def Dec.le (a b : Dec) : Bool := decide (a.mant * pow10 b.exp ≤ b.mant * pow10 a.exp)
def Dec.lt (a b : Dec) : Bool := decide (a.mant * pow10 b.exp < b.mant * pow10 a.exp)
def Dec.ofInt (i : Int) : Dec := { mant := i, exp := 0 }

/-- XSD decimal lexical space `[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)`, to its value. -/
def parseDecimalLex (s : String) : Option Dec :=
  let (neg, cs) := match s.toList with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let ip := cs.takeWhile (· ≠ '.')
  let rest := cs.drop ip.length
  let fp := match rest with | '.' :: f => f | _ => []
  let hasDot := !rest.isEmpty
  if ip.isEmpty && fp.isEmpty then none
  else if !(ip.all isDigit && fp.all isDigit) then none
  else if hasDot && rest.length ≠ fp.length + 1 then none
  else
    let digits := ip ++ fp
    let n : Nat := digits.foldl (fun a c => 10 * a + (c.toNat - 48)) 0
    some { mant := if neg then -(n : Int) else n, exp := fp.length }

/-- Numeric value of a literal whose datatype is xsd:decimal or one of the integer types;
    other numeric datatypes (xsd:float, xsd:double) are handled by the `numeric` field of the
    parameters (floating point is out of scope, see the coverage file). -/
def decValue (t : Term) : Option Dec :=
  match t with
  | .lit l =>
    if l.dt = xsd "decimal" then parseDecimalLex l.lex
    else (intValue l).map Dec.ofInt
  | _ => none

/-! ## Stable insertion sort (used for "ordered by" in 5.2 and 8.4) -/

def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le y x then y :: insertBy le x ys else x :: y :: ys

/-- Stable insertion sort by a total preorder `le`: elements that compare equal keep their
    input order (each new element is inserted after all elements not greater than it). -/
def stableSort {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => insertBy le x acc) []

/-- Group a list (already sorted by a key) into maximal runs with equal key. -/
def groupByKey {α κ : Type} [DecidableEq κ] (key : α → κ) : List α → List (List α)
  | [] => []
  | x :: xs =>
    match groupByKey key xs with
    | (y :: ys) :: gs => if key x = key y then (x :: y :: ys) :: gs else [x] :: (y :: ys) :: gs
    | _ => [[x]]

/-- Lexicographic order on strings by code points. -/
def strLe (a b : String) : Bool := decide (a ≤ b)

/-! ## SHACL 6.2.2 label templates (used by 3.2 sh:labelTemplate) -/

/-- Replace each "{$name}" or "{?name}" in the template by the string form of the binding of
    name (SHACL 6.2.2: "Each value of sh:labelTemplate ... may contain variable names wrapped
    in curly braces {?varName} or {$varName} ...").  Unbound names are left unchanged. -/
def fillTemplateAux (μ : Solution) : Nat → List Char → List Char
  | 0, cs => cs
  | _ + 1, [] => []
  | f + 1, '{' :: m :: cs =>
    if m = '$' || m = '?' then
      let name := cs.takeWhile (· ≠ '}')
      let after := cs.drop name.length
      match after, μ.get (String.ofList name) with
      | '}' :: rest, some t =>
        ((strOf t).getD "").toList ++ fillTemplateAux μ f rest
      | _, _ => '{' :: fillTemplateAux μ f (m :: cs)
    else '{' :: fillTemplateAux μ f (m :: cs)
  | f + 1, c :: cs => c :: fillTemplateAux μ f cs

def fillTemplate (μ : Solution) (tmpl : String) : String :=
  String.ofList (fillTemplateAux μ (tmpl.length + 1) tmpl.toList)

/-! ## External engines as parameters -/

/-- SPARQL 1.1 Query as a parameter.  Queries are strings (with PREFIX lines already
    prepended, SHACL 5.2.1); pre-bound variables are passed as a solution (SHACL Appendix A
    pre-binding).  Each function returns `none` when the string is not a valid query of the
    required form.  Assumed (not checked): the functions implement SPARQL 1.1 Query.
    * `select G μ q`: projected result variables and the solution sequence of SELECT q.
    * `ask G μ q`: result of ASK q.
    * `construct G μ q`: constructed triples of CONSTRUCT q.
    * `selectStar q`: q uses the `SELECT *` syntax.
    * `selectToAsk q`: "the SPARQL ASK query that is produced by replacing the SelectClause
      with ASK in the outermost SELECT query" (3.1). -/
structure SparqlEngine where
  select : Graph → Solution → String → Option (List String × List Solution)
  ask : Graph → Solution → String → Option Bool
  construct : Graph → Solution → String → Option Graph
  selectStar : String → Bool
  selectToAsk : String → Option String

/-- SHACL Core / SHACL-SPARQL validation as a parameter (another specification).
    * `conforms SG DG n s`: node n conforms to shape s (SHACL 3.4 "conforms to").
    * `wfShape SG s`: s is a well-formed shape (SHACL 3.4.2 / Appendix B).
    * `numeric t`: numeric value of a literal with a numeric datatype other than
      xsd:decimal and the integer types (xsd:float, xsd:double), if any. -/
structure ShaclCore where
  conforms : Graph → Graph → Term → Term → Bool
  wfShape : Graph → Term → Bool
  numeric : Term → Option Dec := fun _ => none

/-- Numeric value of a literal: decimal / integer types natively, others by parameter. -/
def numValue (C : ShaclCore) (t : Term) : Option Dec :=
  match decValue t with
  | some d => some d
  | none => C.numeric t

end Owl2Verify.SemWeb.Full.ShaclAf
