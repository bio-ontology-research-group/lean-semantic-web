/-!
  LeanSemanticWeb.Specs.TreeLdes.Core

  Shared basis for the TREE hypermedia specification (W3C TREE Community Group, Draft
  Community Group Report 20 June 2025), Linked Data Event Streams (SEMIC, 9 May 2026) and
  Triple Pattern Fragments (Hydra W3C Community Group, unofficial draft):

  * a local RDF model (terms, quads, datasets as lists) and triple-pattern matching;
  * the vocabulary IRIs the three documents use (`tree:`, `ldes:`, `hydra:`, `void:`, `rdf:`,
    `sh:`, `xsd:`);
  * SHACL property paths (SHACL 2.3.1, which TREE 6 and LDES 3.5.2 delegate to): the path
    syntax, reading a path from RDF, and evaluation with explicit fuel;
  * HTTP as an explicit parameter: a dereferencing function returning the final IRI after
    redirects, the status code, headers and the parsed dataset.  Content negotiation, the RDF
    syntaxes and redirect following itself are inside that parameter.

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.TreeLdes

/-! ## RDF terms, quads and datasets (RDF 1.1 Concepts, delegated) -/

/-- An RDF term: IRI, blank node or literal (lexical form, datatype IRI, optional language
tag).  [rdf-concepts], referenced by TREE 3 and LDES 2. -/
inductive Term where
  | iri (s : String)
  | bnode (s : String)
  | lit (lex : String) (dt : String) (lang : Option String)
  deriving DecidableEq, Repr, Inhabited

/-- A quad; `g = none` is the default graph. -/
structure Quad where
  s : Term
  p : Term
  o : Term
  g : Option Term
  deriving DecidableEq, Repr, Inhabited

/-- A dataset (a page's parsed content) as a list of quads. -/
abbrev Dataset := List Quad

namespace Term
def isIri : Term → Bool | .iri _ => true | _ => false
def isBnode : Term → Bool | .bnode _ => true | _ => false
def isLit : Term → Bool | .lit .. => true | _ => false
/-- IRI text, if an IRI. -/
def iriStr? : Term → Option String | .iri s => some s | _ => none
end Term

/-! ## Vocabulary IRIs -/

def treeNs : String := "https://w3id.org/tree#"
def ldesNs : String := "https://w3id.org/ldes#"
def hydraNs : String := "http://www.w3.org/ns/hydra/core#"
def voidNs : String := "http://rdfs.org/ns/void#"
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def shNs : String := "http://www.w3.org/ns/shacl#"
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"

/-- `tree:` term. -/
def tree (l : String) : Term := .iri (treeNs ++ l)
/-- `ldes:` term. -/
def ldes (l : String) : Term := .iri (ldesNs ++ l)
/-- `hydra:` term. -/
def hydra (l : String) : Term := .iri (hydraNs ++ l)
/-- `void:` term. -/
def voidT (l : String) : Term := .iri (voidNs ++ l)
/-- `rdf:` term. -/
def rdf (l : String) : Term := .iri (rdfNs ++ l)
/-- `sh:` term. -/
def sh (l : String) : Term := .iri (shNs ++ l)
/-- `xsd:` datatype IRI. -/
def xsd (l : String) : String := xsdNs ++ l

def rdfType : Term := rdf "type"

/-- Typed literal helpers. -/
def intLit (n : Int) : Term := .lit (toString n) (xsd "integer") none
def boolLit (b : Bool) : Term := .lit (if b then "true" else "false") (xsd "boolean") none
def strLit (s : String) : Term := .lit s (xsd "string") none
def dtLit (s : String) : Term := .lit s (xsd "dateTime") none

/-! ## Pattern matching helpers -/

/-- Triples of the default graph as `(s, p, o)`. -/
def defaultTriples (d : Dataset) : List (Term × Term × Term) :=
  d.filterMap fun q => if q.g = none then some (q.s, q.p, q.o) else none

/-- All triples, graph names forgotten. -/
def allTriples (d : Dataset) : List (Term × Term × Term) :=
  d.map fun q => (q.s, q.p, q.o)

/-- Objects `?o` of `s p ?o` (any graph). -/
def objs (d : Dataset) (s p : Term) : List Term :=
  d.filterMap fun q => if q.s = s ∧ q.p = p then some q.o else none

/-- Subjects `?s` of `?s p o` (any graph). -/
def subjs (d : Dataset) (p o : Term) : List Term :=
  d.filterMap fun q => if q.p = p ∧ q.o = o then some q.s else none

/-- Subject–object pairs of predicate `p` (any graph). -/
def pairs (d : Dataset) (p : Term) : List (Term × Term) :=
  d.filterMap fun q => if q.p = p then some (q.s, q.o) else none

/-- Remove duplicates, keeping first occurrences. -/
def dedup {α} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let r := dedup xs; if x ∈ r then r else x :: r

theorem mem_dedup {α} [DecidableEq α] (x : α) : ∀ l : List α, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: ys => by
    have ih := mem_dedup x ys
    by_cases h : y ∈ dedup ys
    · simp only [dedup, h, ite_true, List.mem_cons]
      constructor
      · intro hx; exact Or.inr (ih.mp hx)
      · intro hx; cases hx with
        | inl e => subst e; exact h
        | inr e => exact ih.mpr e
    · simp only [dedup, h, ite_false, List.mem_cons]
      rw [ih]

theorem nodup_dedup {α} [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => by simp [dedup]
  | y :: ys => by
    by_cases h : y ∈ dedup ys
    · simp only [dedup, h, ite_true]; exact nodup_dedup ys
    · simp only [dedup, h, ite_false]
      exact List.nodup_cons.mpr ⟨h, nodup_dedup ys⟩

/-! ## HTTP as a parameter -/

/-- The result of dereferencing an IRI, after the HTTP client has followed redirects: the final
IRI (`<>` of the page, TREE 3 and LDES 3.1 "the base IRI (after redirect)"), the status code,
the response headers (names in lower case) and the parsed RDF dataset.  RDF syntax parsing,
content negotiation and redirect following are inside the parameter. -/
structure Response where
  finalIri : String
  status : Nat
  headers : List (String × String)
  data : Dataset
  deriving Repr, Inhabited

/-- Dereferencing (HTTP GET with redirects followed), a parameter. -/
abbrev Deref := String → Response

/-- Header lookup (names already lower case). -/
def Response.header (r : Response) (n : String) : Option String := r.headers.lookup n

/-! ## SHACL property paths (SHACL 2.3.1, delegated by TREE 6 and LDES 3.5.2) -/

/-- SHACL property path.  `seq` and `alt` are binary; an RDF list of length `n ≥ 2` is read as
a right-nested chain (`readPath`). -/
inductive Path where
  | pred (p : Term)
  | inv (p : Path)
  | seq (a b : Path)
  | alt (a b : Path)
  | zeroOrMore (p : Path)
  | oneOrMore (p : Path)
  | zeroOrOne (p : Path)
  deriving DecidableEq, Repr, Inhabited

/-- Read the members of an RDF list starting at `l` (fuel bounds the list length). -/
def readList (d : Dataset) : Nat → Term → Option (List Term)
  | 0, _ => none
  | n + 1, l =>
    if l = rdf "nil" then some []
    else match objs d l (rdf "first"), objs d l (rdf "rest") with
      | [x], [r] => (readList d n r).map (x :: ·)
      | _, _ => none

/-- Fold a list of paths with a binary constructor (lists of length ≥ 2, SHACL 2.3.1.2/2.3.1.3). -/
def foldPaths (c : Path → Path → Path) : List Path → Option Path
  | [] => none
  | [_] => none
  | [a, b] => some (c a b)
  | a :: rest => (foldPaths c rest).map (c a)

/-- Read a SHACL property path from its RDF encoding (SHACL 2.3.1): an IRI is a predicate path;
a list is a sequence path; a blank node with exactly one of `sh:inversePath`,
`sh:alternativePath`, `sh:zeroOrMorePath`, `sh:oneOrMorePath`, `sh:zeroOrOnePath`.  Fuel bounds
the nesting depth. -/
def readPath (d : Dataset) : Nat → Term → Option Path
  | 0, _ => none
  | n + 1, t =>
    let readMany (l : Term) (c : Path → Path → Path) : Option Path :=
      match readList d (d.length + 1) l with
      | some ts => (ts.mapM (readPath d n)).bind (foldPaths c)
      | none => none
    match t with
    | .iri _ => if objs d t (rdf "first") = [] then some (.pred t) else readMany t .seq
    | .bnode _ =>
      if objs d t (rdf "first") ≠ [] then readMany t .seq
      else match objs d t (sh "inversePath"), objs d t (sh "alternativePath"),
                 objs d t (sh "zeroOrMorePath"), objs d t (sh "oneOrMorePath"),
                 objs d t (sh "zeroOrOnePath") with
        | [x], [], [], [], [] => (readPath d n x).map .inv
        | [], [l], [], [], [] => readMany l .alt
        | [], [], [x], [], [] => (readPath d n x).map .zeroOrMore
        | [], [], [], [x], [] => (readPath d n x).map .oneOrMore
        | [], [], [], [], [x] => (readPath d n x).map .zeroOrOne
        | _, _, _, _, _ => none
    | .lit .. => none

/-- Decimal digits to a natural number (structural, so the kernel can evaluate it). -/
def digitsVal : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => if c.isDigit then digitsVal cs (acc * 10 + (c.toNat - '0'.toNat)) else none

/-- `xsd:integer` lexical form to an integer (optional sign, at least one digit). -/
def parseIntL : List Char → Option Int
  | [] => none
  | ['-'] => none
  | ['+'] => none
  | '-' :: ds => (digitsVal ds 0).map fun n => -(n : Int)
  | '+' :: ds => (digitsVal ds 0).map fun n => (n : Int)
  | ds => (digitsVal ds 0).map fun n => (n : Int)

def parseInt (s : String) : Option Int := parseIntL s.toList

/-- One step of reachability closure: add everything `step` reaches from the current set. -/
def closureStep {α} [DecidableEq α] (step : α → List α) (cur : List α) : List α :=
  dedup (cur ++ cur.flatMap step)

/-- Iterate `closureStep` `n` times.  Modelling note: with `n` at least the number of distinct
terms of the graph plus one, this reaches the fixpoint (each productive round adds a term). -/
def closureN {α} [DecidableEq α] (step : α → List α) : Nat → List α → List α
  | 0, cur => cur
  | n + 1, cur => closureN step n (closureStep step cur)

/-- The closure keeps every start element. -/
theorem mem_closureN {α} [DecidableEq α] (step : α → List α) (x : α) :
    ∀ (n : Nat) (cur : List α), x ∈ cur → x ∈ closureN step n cur
  | 0, _, h => h
  | n + 1, cur, h => by
    apply mem_closureN step x n
    simp only [closureStep]
    rw [mem_dedup]
    exact List.mem_append_left _ h

/-- Value nodes of a SHACL path from a focus node over a triple list (SHACL 2.3.1). -/
def evalPath (ts : List (Term × Term × Term)) : Path → Term → List Term
  | .pred p, x => ts.filterMap fun (s, q, o) => if s = x ∧ q = p then some o else none
  | .inv p, x =>
    -- inverse: all y with x ∈ eval p y; candidates are terms of the graph
    let cands := dedup (ts.flatMap fun (s, _, o) => [s, o])
    cands.filter fun y => x ∈ evalPath ts p y
  | .seq a b, x => dedup ((evalPath ts a x).flatMap (evalPath ts b))
  | .alt a b, x => dedup (evalPath ts a x ++ evalPath ts b x)
  | .zeroOrMore p, x => closureN (evalPath ts p) (ts.length + 1) [x]
  | .oneOrMore p, x => closureN (evalPath ts p) (ts.length + 1) (evalPath ts p x)
  | .zeroOrOne p, x => dedup (x :: evalPath ts p x)

/-- Shorthand: evaluate over all triples of a dataset. -/
def evalPathD (d : Dataset) (p : Path) (x : Term) : List Term := evalPath (allTriples d) p x

end LeanSemanticWeb.Specs.TreeLdes
