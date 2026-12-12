/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Syntax

  SPARQL 1.2 RL (W3C Working Draft 07 December 2026), Section 4.1 "Elements of the Abstract
  Syntax", together with the RDF 1.2 terms it is built on (delegated to RDF 1.2 Concepts; a
  small local copy, no other module is imported).

  Modelling notes.
  * RDF terms: IRIs and literals are strings (no IRI syntax check, no lexical-to-value map);
    blank nodes are either labelled (`BNode.label`, as written in documents) or created during
    evaluation (`BNode.fresh n`), so a created blank node can never clash with one of the input.
    Triple terms are `Term.triple`.
  * A graph is a list of triples read as a set (membership only).
  * The negation element body and the group pattern are lists of `InnerElt` (triple pattern,
    filter, assignment): the abstract syntax of 4.1 does not nest negation or group elements.
    That the negation body has no assignment is `RuleElement.shapeOK`.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl

/-! ## RDF 1.2 terms (delegated: RDF 1.2 Concepts) -/

/-- Blank nodes: a label written in a document, or a blank node created by evaluation
    (6.1 "fresh blank node"). -/
inductive BNode where
  | label (s : String)
  | fresh (n : Nat)
  deriving DecidableEq, Repr

/-- RDF 1.2 literal: lexical form, datatype IRI, language tag and base direction (empty string
    = absent). -/
structure Literal where
  lex : String
  dt : String
  lang : String := ""
  dir : String := ""
  deriving DecidableEq, Repr

/-- RDF 1.2 term: IRI, literal, blank node, or triple term. -/
inductive Term where
  | iri (s : String)
  | lit (l : Literal)
  | bnode (b : BNode)
  | triple (s p o : Term)
  deriving DecidableEq, Repr

/-- An RDF triple. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- RDF 1.2 well-formed triple: subject IRI or blank node, predicate IRI (object anything);
    triple terms inside must be well-formed as well. -/
def Term.wfTriple : Term → Bool
  | .triple s p o =>
      (match s with | .iri _ => true | .bnode _ => true | _ => false) &&
      (match p with | .iri _ => true | _ => false) &&
      o.wfTriple
  | _ => true

def Triple.wf (t : Triple) : Bool :=
  (match t.s with | .iri _ => true | .bnode _ => true | _ => false) &&
  (match t.p with | .iri _ => true | _ => false) && t.o.wfTriple

/-- RDF graph: a list read as a set. -/
abbrev Graph := List Triple

def xsd (s : String) : String := "http://www.w3.org/2001/XMLSchema#" ++ s
def rdfNs (s : String) : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ s

/-- `n as an xsd:integer` (6.4). -/
def intLit (n : Int) : Term := .lit { lex := toString n, dt := xsd "integer" }

/-! ## 4.1 Elements of the abstract syntax -/

/-- 4.1 "Variable": a variable name (without `?`/`$`). -/
abbrev Var := String

/-- 4.1 "Triple pattern" / "Triple template" elements: "a variable, an RDF term, or a pattern
    for a triple term with variables". -/
inductive PTerm where
  | var (v : Var)
  | iri (s : String)
  | lit (l : Literal)
  | bnode (b : BNode)
  | tt (s p o : PTerm)
  deriving DecidableEq, Repr

/-- An RDF term as a variable-free `PTerm`. -/
def PTerm.ofTerm : Term → PTerm
  | .iri s => .iri s
  | .lit l => .lit l
  | .bnode b => .bnode b
  | .triple s p o => .tt (PTerm.ofTerm s) (PTerm.ofTerm p) (PTerm.ofTerm o)

/-- Variables occurring in a `PTerm` (left to right, possibly repeated). -/
def PTerm.vars : PTerm → List Var
  | .var v => [v]
  | .tt s p o => s.vars ++ p.vars ++ o.vars
  | _ => []

/-- Blank nodes occurring in a `PTerm`. -/
def PTerm.bnodes : PTerm → List BNode
  | .bnode b => [b]
  | .tt s p o => s.bnodes ++ p.bnodes ++ o.bnodes
  | _ => []

/-- 4.1 "Triple pattern": a 3-tuple. -/
structure TriplePattern where
  s : PTerm
  p : PTerm
  o : PTerm
  deriving DecidableEq, Repr

/-- 4.1 "Triple template": same shape as a triple pattern; it appears in the head. -/
abbrev TripleTemplate := TriplePattern

def TriplePattern.vars (t : TriplePattern) : List Var := t.s.vars ++ t.p.vars ++ t.o.vars
def TriplePattern.bnodes (t : TriplePattern) : List BNode :=
  t.s.bnodes ++ t.p.bnodes ++ t.o.bnodes

/-- 4.1: "The second element of the tuple is an IRI or a variable." -/
def TriplePattern.predOK (t : TriplePattern) : Bool :=
  match t.p with | .var _ => true | .iri _ => true | _ => false

/-- Built-in calls of production [126] (all 53 alternatives). -/
inductive BuiltIn where
  | STR | LANG | LANGMATCHES | LANGDIR | DATATYPE | IRI | URI | BNODE | ABS | CEIL | FLOOR
  | ROUND | CONCAT | SUBSTR | STRLEN | REPLACE | UCASE | LCASE | ENCODE_FOR_URI | CONTAINS
  | STRSTARTS | STRENDS | STRBEFORE | STRAFTER | YEAR | MONTH | DAY | HOURS | MINUTES
  | SECONDS | TIMEZONE | TZ | NOW | UUID | STRUUID | IF | STRLANG | STRLANGDIR | STRDT
  | sameTerm | isIRI | isURI | isBLANK | isLITERAL | isNUMERIC | hasLANG | hasLANGDIR | REGEX
  | isTRIPLE | TRIPLE | SUBJECT | PREDICATE | OBJECT
  deriving DecidableEq, Repr

/-- Number of arguments allowed by [126] for each built-in. -/
def BuiltIn.arityOK : BuiltIn → Nat → Bool
  | .BNODE, n => n == 0 || n == 1
  | .CONCAT, _ => true
  | .SUBSTR, n => n == 2 || n == 3
  | .REPLACE, n => n == 3 || n == 4
  | .REGEX, n => n == 2 || n == 3
  | .NOW, n | .UUID, n | .STRUUID, n => n == 0
  | .LANGMATCHES, n | .CONTAINS, n | .STRSTARTS, n | .STRENDS, n | .STRBEFORE, n
  | .STRAFTER, n | .STRLANG, n | .STRDT, n | .sameTerm, n => n == 2
  | .IF, n | .STRLANGDIR, n | .TRIPLE, n => n == 3
  | _, n => n == 1

/-- Operators of the expression grammar [108]-[125] and built-ins / function calls. -/
inductive Op where
  | builtin (b : BuiltIn)
  | func (iri : String)          -- [118] FunctionCall, [121] iriOrFunction with ArgList
  | or | and                       -- [109], [110] (functional forms)
  | eq | ne | lt | gt | le | ge     -- [112]
  | inList | notInList             -- [112] 'IN' / 'NOT' 'IN' (functional forms)
  | add | sub | mul | div           -- [114], [115]
  | not | plus | minus              -- [116]
  deriving DecidableEq, Repr

mutual
/-- 4.1 "Expression": "an RDF term, a variable, or the application of a function or a
    functional form to arguments". `tripleTerm` is [122] ExprTripleTerm. -/
inductive Expr where
  | term (t : Term)
  | var (v : Var)
  | app (op : Op) (args : Args)
  | tripleTerm (s p o : Expr)
/-- Argument lists of `Expr.app`. -/
inductive Args where
  | nil
  | cons (e : Expr) (rest : Args)
end

deriving instance DecidableEq for Expr
deriving instance Repr for Expr

def Args.ofList : List Expr → Args
  | [] => .nil
  | e :: es => .cons e (Args.ofList es)

def Args.length : Args → Nat
  | .nil => 0
  | .cons _ r => r.length + 1

mutual
/-- "every variable mentioned in" an expression. -/
def Expr.vars : Expr → List Var
  | .term _ => []
  | .var v => [v]
  | .app _ as => as.vars
  | .tripleTerm s p o => s.vars ++ p.vars ++ o.vars
def Args.vars : Args → List Var
  | .nil => []
  | .cons e r => e.vars ++ r.vars
end

mutual
/-- Arity of built-ins as in [126]; binary operators have two arguments; IN has at least one. -/
def Expr.arityOK : Expr → Bool
  | .term _ | .var _ => true
  | .app op as =>
      as.arityOK &&
      (match op with
       | .builtin b => b.arityOK as.length
       | .func _ => true
       | .inList | .notInList => decide (1 ≤ as.length)
       | .not | .plus | .minus => as.length == 1
       | _ => as.length == 2)
  | .tripleTerm s p o => s.arityOK && p.arityOK && o.arityOK
def Args.arityOK : Args → Bool
  | .nil => true
  | .cons e r => e.arityOK && r.arityOK
end

/-- 4.1 "Aggregation function" names (table "Component Notation": COUNT, MIN, MAX or SUM). -/
inductive AggName where
  | COUNT | MIN | MAX | SUM
  deriving DecidableEq, Repr

/-- 4.1 "aggregation argument which is either a variable or *". -/
inductive AggArg where
  | star
  | var (v : Var)
  deriving DecidableEq, Repr

/-- 4.1 "An aggregation function is a triple consisting of a name, an aggregation argument
    ... and a distinct flag". -/
structure AggFunc where
  name : AggName
  argument : AggArg
  distinct : Bool
  deriving DecidableEq, Repr

/-- 4.1 "Only the aggregation function named COUNT can have an aggregation argument of *, or
    have a distinct flag with value true." -/
def AggFunc.ok (f : AggFunc) : Bool :=
  f.name == .COUNT || (f.argument != .star && !f.distinct)

/-- 4.1 "Aggregation assignment": aggregation variable and aggregation function. -/
structure AggAssign where
  /-- `aggregation.variable` -/
  aggVar : Var
  /-- `aggregation.function` -/
  func : AggFunc
  deriving DecidableEq, Repr

/-- The rule elements allowed inside a negation element body (triple pattern elements and
    filter elements) and a group pattern (also assignment elements). -/
inductive InnerElt where
  | tp (t : TriplePattern)
  | filter (expr : Expr)
  | assign (var : Var) (expr : Expr)
  deriving DecidableEq, Repr

/-- 4.1 "Rule element": triple pattern element, filter element, negation element (with flag
    `.evalground` and body `.inner`), assignment element, or group element (keys, pattern,
    aggregations). -/
inductive RuleElement where
  | tp (t : TriplePattern)
  | filter (expr : Expr)
  | neg (evalground : Bool) (inner : List InnerElt)
  | assign (var : Var) (expr : Expr)
  | group (keys : List Var) (pattern : List InnerElt) (aggregations : List AggAssign)
  deriving DecidableEq, Repr

/-- An inner element viewed as a rule element. -/
def InnerElt.toRE : InnerElt → RuleElement
  | .tp t => .tp t
  | .filter e => .filter e
  | .assign v e => .assign v e

/-- 4.1 shape conditions: a negation element body has only triple pattern and filter
    elements; the aggregation functions obey the COUNT restriction; predicates of triple
    patterns are IRIs or variables; expressions have the arities of the grammar. -/
def InnerElt.shapeOK (allowAssign : Bool) : InnerElt → Bool
  | .tp t => t.predOK
  | .filter e => e.arityOK
  | .assign _ e => allowAssign && e.arityOK

def RuleElement.shapeOK : RuleElement → Bool
  | .tp t => t.predOK
  | .filter e => e.arityOK
  | .assign _ e => e.arityOK
  | .neg _ inner => inner.all (InnerElt.shapeOK false)
  | .group _ pat aggs => pat.all (InnerElt.shapeOK true) && aggs.all (fun a => a.func.ok)

/-- 4.1 "Rule": head (triple templates), body (rule elements), flag `.evalground`, and an
    optional identifier ("a URI or a blank node"). -/
structure Rule where
  id : Option PTerm := none
  head : List TripleTemplate
  body : List RuleElement
  evalground : Bool := false
  deriving DecidableEq, Repr

/-- 4.1 "Rule set": rules, data blocks, imports. `data` keeps the data blocks; `ruleset.data`
    of the notation table is their union (`RuleSet.dataGraph`). -/
structure RuleSet where
  rules : List Rule
  dataBlocks : List Graph := []
  imports : List String := []
  deriving DecidableEq, Repr

/-- Table "Component Notation": `ruleset.data`, "the RDF graph formed by the union of the data
    blocks in the rule set". -/
def RuleSet.dataGraph (rs : RuleSet) : Graph := rs.dataBlocks.flatten

/-- 4.1 "A resolved rule set is a rule set that has no imports." -/
def RuleSet.resolved (rs : RuleSet) : Bool := rs.imports.isEmpty

/-- Shape conditions of 4.1 for a whole rule. -/
def Rule.shapeOK (r : Rule) : Bool :=
  r.head.all TriplePattern.predOK && r.body.all RuleElement.shapeOK &&
  (match r.id with | none => true | some (.iri _) => true | some (.bnode _) => true | _ => false)

/-! ## Run-once and general rules (4.1) -/

/-- "a template for a triple term in which a variable occurs" somewhere in the `PTerm`. -/
def PTerm.hasTripleTermWithVar : PTerm → Bool
  | .tt s p o => !(s.vars ++ p.vars ++ o.vars).isEmpty || s.hasTripleTermWithVar ||
      p.hasTripleTermWithVar || o.hasTripleTermWithVar
  | _ => false

def TriplePattern.hasTripleTermWithVar (t : TriplePattern) : Bool :=
  t.s.hasTripleTermWithVar || t.p.hasTripleTermWithVar || t.o.hasTripleTermWithVar

/-- 4.1 "Run-once rule": the body has an assignment element; or a group element; or a triple
    template of the head has a blank node; or a template for a triple term in which a variable
    occurs. ("The rule body has" is read as a top-level element of the body: assignments
    inside a group pattern are covered by the group element anyway.) -/
def Rule.runOnce (r : Rule) : Bool :=
  r.body.any (fun e => match e with | .assign .. => true | _ => false) ||
  r.body.any (fun e => match e with | .group .. => true | _ => false) ||
  r.head.any (fun t => !t.bnodes.isEmpty) ||
  r.head.any TriplePattern.hasTripleTermWithVar

/-- 4.1 "General rule": a rule that is not a run-once rule. -/
def Rule.general (r : Rule) : Bool := !r.runOnce

/-- A general rule has no blank node in its head (used by the evaluation theorems). -/
theorem Rule.general_head_noBnodes (r : Rule) (h : r.general = true) :
    ∀ t ∈ r.head, t.bnodes = [] := by
  intro t ht
  simp only [Rule.general, Rule.runOnce, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  have h3 := h.1.2
  simp only [List.any_eq_false, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
    Decidable.not_not] at h3
  exact h3 t ht

end Owl2Verify.SemWeb.Full.SparqlRl
