import Lean.Elab.Term

/-!
# LD Patch: RDF terms, graphs, node sets

Part of the Lean translation of *Linked Data Patch Format* (W3C Working Group Note
28 July 2015, https://www.w3.org/TR/ldpatch/), see `audit/semweb/coverage/ld-patch.md`.

This file holds the RDF data model the document relies on ([rdf11-concepts], delegated):

* texts are lists of Unicode code points (`Text := List Nat`); the macro `cps!` turns a string
  literal into such a list when the term is elaborated, so kernel checks never decode a
  `String` (that is quadratic in the kernel);
* RDF terms (IRIs, literals "composed of a lexical form and an optional language tag ... or
  datatype IRI" (Section 3), blank nodes), triples, graphs as lists read as sets;
* blank nodes come in three kinds: `orig l` (a blank node of a target graph, written `_:l`
  in a data document), `gen k` (an anonymous blank node `[]` or collection cell of a data
  document), and `fresh k` (a blank node created by an LD Patch document, Section 4.1 "any
  blank node identifier appearing in an LD Patch document is understood to denote a fresh
  blank node, distinct from any node initially present in the target graph");
* set operations on node sets and graphs, and isomorphism of graphs up to a renaming of
  blank nodes given explicitly (used to compare results with the document's output graphs).

No other `Owl2Verify` module is imported; nothing is copied from other modules except the
idea of the `cps!` macro (from `Full/TurtleFamily/Base.lean`, re-implemented here).
-/

namespace Owl2Verify.SemWeb.Full.LdPatch

/-- A text: a list of Unicode code points. -/
abbrev Text := List Nat

/-- Code points of a Lean string (fine for short strings in definitions; kernel checks on
documents use `cps!`). -/
def txt (s : String) : Text := s.toList.map Char.toNat

open Lean in
/-- `cps! "text"`: the list of code points of a string literal, computed at elaboration. -/
macro "cps! " s:str : term => do
  let l := s.getString.toList.map fun c => Syntax.mkNumLit (toString c.toNat)
  `(([$(l.toArray),*] : Text))

/-- Decimal digits of a natural number, as code points. -/
def natText (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

/-! ## Terms -/

/-- Blank nodes (see the module comment for the three kinds). -/
inductive BNode where
  | orig (label : Text)
  | gen (k : Nat)
  | fresh (k : Nat)
  deriving DecidableEq, Repr

/-- Section 3: "Parsers should treat Literals as being composed of a lexical form and an
optional language tag [BCP47] (as used by Turtle [Turtle]) or datatype IRI." -/
inductive LitTag where
  | none
  | lang (tag : Text)
  | dt (iri : Text)
  deriving DecidableEq, Repr

/-- RDF terms. -/
inductive Term where
  | iri (i : Text)
  | lit (lex : Text) (tag : LitTag)
  | bnode (b : BNode)
  deriving DecidableEq, Repr

/-- RDF triples. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph: a list read as a set (order and repetitions are irrelevant). -/
abbrev Graph := List Triple

/-- Node sets of path expressions (4.2), lists read as sets. -/
abbrev NodeSet := List Term

def Term.isBNode : Term → Bool
  | .bnode _ => true
  | _ => false

def Term.isIriOrLit : Term → Bool
  | .iri _ | .lit _ _ => true
  | .bnode _ => false

/-! ## Vocabulary -/

def rdfNs : Text := txt "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xsdNs : Text := txt "http://www.w3.org/2001/XMLSchema#"

def rdfType : Term := .iri (rdfNs ++ txt "type")
def rdfFirst : Term := .iri (rdfNs ++ txt "first")
def rdfRest : Term := .iri (rdfNs ++ txt "rest")
def rdfNil : Term := .iri (rdfNs ++ txt "nil")
def xsdString : Text := xsdNs ++ txt "string"
def xsdInteger : Text := xsdNs ++ txt "integer"
def xsdDecimal : Text := xsdNs ++ txt "decimal"
def xsdDouble : Text := xsdNs ++ txt "double"
def xsdBoolean : Text := xsdNs ++ txt "boolean"

/-! ## Sets as lists -/

/-- Insert into a list read as a set. -/
def setIns {α : Type} [DecidableEq α] (xs : List α) (x : α) : List α :=
  if x ∈ xs then xs else xs ++ [x]

/-- Remove repetitions, keeping first occurrences. -/
def dedup {α : Type} [DecidableEq α] (xs : List α) : List α := xs.foldl setIns []

/-- Set equality of two lists. -/
def setEq {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) && ys.all (fun y => decide (y ∈ xs))

theorem mem_setIns {α : Type} [DecidableEq α] (xs : List α) (x y : α) :
    y ∈ setIns xs x ↔ y ∈ xs ∨ y = x := by
  unfold setIns
  split
  · constructor
    · intro h; exact Or.inl h
    · intro h; cases h with
      | inl h => exact h
      | inr h => subst h; assumption
  · simp [List.mem_append]

theorem mem_foldl_setIns {α : Type} [DecidableEq α] (ys : List α) :
    ∀ (acc : List α) (y : α), y ∈ ys.foldl setIns acc ↔ y ∈ acc ∨ y ∈ ys := by
  induction ys with
  | nil => intro acc y; simp
  | cons x xs ih =>
      intro acc y
      simp only [List.foldl_cons]
      rw [ih, mem_setIns]
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · intro h
        rcases h with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem mem_dedup {α : Type} [DecidableEq α] (xs : List α) (y : α) : y ∈ dedup xs ↔ y ∈ xs := by
  unfold dedup
  rw [mem_foldl_setIns]
  simp

/-! ## Graph operations -/

/-- Union: add the triples of `g` that are not yet present (4.3.2 "All triples in g must be
added to the target graph"). -/
def gUnion (G g : Graph) : Graph := g.foldl setIns G

/-- Difference (4.3.4 "All triples in g must be removed from the target graph"). -/
def gMinus (G g : Graph) : Graph := G.filter (fun t => !decide (t ∈ g))

theorem mem_gUnion (G g : Graph) (t : Triple) : t ∈ gUnion G g ↔ t ∈ G ∨ t ∈ g :=
  mem_foldl_setIns g G t

theorem mem_gMinus (G g : Graph) (t : Triple) : t ∈ gMinus G g ↔ t ∈ G ∧ t ∉ g := by
  unfold gMinus
  simp [List.mem_filter]

/-- Set equality of graphs. -/
def gEq (G H : Graph) : Bool := setEq G H

/-! ## Blank nodes of a graph, isomorphism up to an explicit renaming -/

def Term.bnodes : Term → List BNode
  | .bnode b => [b]
  | _ => []

def Triple.bnodes (t : Triple) : List BNode := t.s.bnodes ++ t.p.bnodes ++ t.o.bnodes

def Graph.bnodes (G : Graph) : List BNode := dedup (G.flatMap Triple.bnodes)

/-- Rename blank nodes by an association list (unlisted ones stay). -/
def Term.rename (m : List (BNode × BNode)) : Term → Term
  | .bnode b => .bnode ((m.lookup b).getD b)
  | t => t

def Triple.rename (m : List (BNode × BNode)) (t : Triple) : Triple :=
  ⟨t.s.rename m, t.p.rename m, t.o.rename m⟩

/-- `isoBy m G H`: the renaming `m` is defined on every blank node of `G`, injective, and maps
`G` onto `H` as sets. Graph isomorphism in the sense of [rdf11-concepts] 3.6 with the bijection
given explicitly. -/
def isoBy (m : List (BNode × BNode)) (G H : Graph) : Bool :=
  G.bnodes.all (fun b => (m.lookup b).isSome) &&
  (G.bnodes.all fun b => G.bnodes.all fun b' =>
     b == b' || m.lookup b != m.lookup b') &&
  setEq (G.map (Triple.rename m)) H

/-- Two graphs are isomorphic (renaming of blank nodes). -/
def Iso (G H : Graph) : Prop := ∃ m, isoBy m G H = true

/-- Largest index of a `fresh` blank node in a graph, plus one (0 if there is none). Fresh
blank nodes of a patch are numbered from here (`Exec.lean`). -/
def Graph.freshBound (G : Graph) : Nat :=
  G.bnodes.foldl (fun n b => match b with | .fresh k => max n (k + 1) | _ => n) 0

end Owl2Verify.SemWeb.Full.LdPatch
