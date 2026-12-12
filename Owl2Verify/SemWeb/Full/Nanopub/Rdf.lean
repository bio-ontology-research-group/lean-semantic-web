/-!
  Owl2Verify.SemWeb.Full.Nanopub.Rdf

  The small RDF 1.1 data model that the Nanopublication Guidelines and the Trusty URI
  specification (version 1) rely on: character strings, IRIs, literals, terms, triples and
  quads (triples with a graph name), plus code points and UTF-8 encoding.

  Character strings are `List Char` (written with the `npcs%` macro, which expands a string
  literal into its list of characters when the file is elaborated), because the Lean kernel
  decodes the UTF-8 bytes of `String` literals at great cost. The macro is a local copy of the
  `cs%` macro of `Owl2Verify/SemWeb/Full/Rdfa/Syntax.lean` (not imported; renamed and scoped to
  avoid clashes).
-/

namespace Owl2Verify.SemWeb.Full.Nanopub

/-- Character strings: lists of Unicode characters. -/
abbrev Str := List Char

/-- `npcs% "abc"` is the list of characters `['a', 'b', 'c']`. -/
scoped syntax "npcs%" str : term

open Lean in
scoped macro_rules
  | `(npcs% $s:str) => do
    let elems : Array (TSyntax `term) := s.getString.toList.toArray.map fun c => ⟨Syntax.mkCharLit c⟩
    `(([$elems,*] : List Char))

/-- IRIs ("URIs" in both documents) are represented by their character string. Whether a string
is a syntactically valid URI is delegated to RFC 3986 and is a parameter where needed. -/
abbrev IRI := Str

/-- RDF 1.1 literals. A literal either carries a datatype IRI (a simple literal has datatype
`xsd:string`, "according to RDF 1.1"), or it carries a language tag (datatype `rdf:langString`,
which is left implicit, as in the Trusty URI serialisation). -/
inductive Literal where
  | typed (lex : Str) (datatype : IRI)
  | langTagged (lex : Str) (lang : Str)
  deriving DecidableEq, Repr

/-- The lexical form ("literal label") of a literal. -/
def Literal.label : Literal → Str
  | .typed l _ => l
  | .langTagged l _ => l

/-- RDF terms: IRIs, blank nodes and literals. -/
inductive Term where
  | iri (i : IRI)
  | bnode (b : Str)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- An RDF triple, "subject-predicate-object tuples" (Guidelines §3). Positions are not
restricted by the type; `Triple.WF` gives the RDF 1.1 restrictions. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- RDF 1.1 Concepts §3.1: subject an IRI or blank node, predicate an IRI. -/
def Triple.wfB (t : Triple) : Bool :=
  (match t.s with | .lit _ => false | _ => true) && (match t.p with | .iri _ => true | _ => false)

/-- `Triple.wfB` as a proposition. -/
abbrev Triple.WF (t : Triple) : Prop := t.wfB = true

/-- An RDF quad, "subject-predicate-object + context" (Guidelines §5, criterion 1). The context
is `none` for a triple without a graph name (the "null value" that criterion 2 forbids). -/
structure Quad where
  s : Term
  p : Term
  o : Term
  g : Option IRI
  deriving DecidableEq, Repr

/-- The triple part of a quad. -/
def Quad.triple (q : Quad) : Triple := ⟨q.s, q.p, q.o⟩

/-- A set of quads, represented by a list (order and repetition do not matter). -/
abbrev QuadSet := List Quad

/-- An RDF graph, represented by a list of triples. -/
abbrev Graph := List Triple

/-- The triples of a quad set placed in graph `g`. -/
def graphOf (Q : QuadSet) (g : IRI) : Graph :=
  (Q.filter (fun q => q.g == some g)).map Quad.triple

/-- Put every triple of a graph into the named graph `g`. -/
def inGraph (g : IRI) (G : Graph) : QuadSet := G.map fun t => ⟨t.s, t.p, t.o, some g⟩

/-! ## Strings: comparison and UTF-8 -/

/-- Lexicographic comparison of strings by code point (Trusty URI spec, RA: "If two strings
have different characters at at least one position, the string with the smaller integer value
at the first differing position is first. Otherwise, the shorter string is first."). -/
def cmpStr : Str → Str → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then .lt else if b.toNat < a.toNat then .gt else cmpStr as bs

theorem cmpStr_refl (a : Str) : cmpStr a a = .eq := by
  induction a with
  | nil => rfl
  | cons c cs ih => simp [cmpStr, ih]

theorem cmpStr_swap (a b : Str) : cmpStr b a = (cmpStr a b).swap := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons c cs ih =>
    cases b with
    | nil => rfl
    | cons d ds =>
      simp only [cmpStr]
      by_cases h1 : c.toNat < d.toNat
      · have : ¬ d.toNat < c.toNat := by omega
        simp [h1, this, Ordering.swap]
      · by_cases h2 : d.toNat < c.toNat
        · simp [h1, h2, Ordering.swap]
        · simp [h1, h2, ih]

theorem cmpStr_eq_iff (a b : Str) : cmpStr a b = .eq ↔ a = b := by
  constructor
  · intro h
    induction a generalizing b with
    | nil => cases b <;> simp_all [cmpStr]
    | cons c cs ih =>
      cases b with
      | nil => simp [cmpStr] at h
      | cons d ds =>
        simp only [cmpStr] at h
        by_cases h1 : c.toNat < d.toNat
        · simp [h1] at h
        · by_cases h2 : d.toNat < c.toNat
          · simp [h1, h2] at h
          · simp [h1, h2] at h
            have hcd : c = d := Char.toNat_inj.mp (by omega)
            rw [hcd, ih ds h]
  · intro h; subst h; exact cmpStr_refl a

/-- UTF-8 encoding of one character (RFC 3629), as byte values. -/
def utf8Char (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- UTF-8 encoding of a string. -/
def utf8 : Str → List Nat
  | [] => []
  | c :: cs => utf8Char c ++ utf8 cs

example : utf8 (npcs% "aé€😀") = [0x61, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80] := by
  decide

/-- Does `pat` occur in `s` as a contiguous substring? -/
def containsStr (pat : Str) : Str → Bool
  | [] => pat.isEmpty
  | c :: cs => pat.isPrefixOf (c :: cs) || containsStr pat cs

/-- Replace every (left-most, non-overlapping) occurrence of the non-empty string `pat` in `s`
by `rep`. Fuel: the length of `s` bounds the number of steps. -/
def replaceAllAux (pat rep : Str) : Nat → Str → Str
  | 0, s => s
  | _ + 1, [] => []
  | fuel + 1, c :: cs =>
    if !pat.isEmpty && pat.isPrefixOf (c :: cs) then rep ++ replaceAllAux pat rep fuel ((c :: cs).drop pat.length)
    else c :: replaceAllAux pat rep fuel cs

/-- `replaceAll pat rep s`. -/
def replaceAll (pat rep s : Str) : Str := replaceAllAux pat rep (s.length + 1) s

example : replaceAll (npcs% "ab") (npcs% " ") (npcs% "xabyab#ab") = npcs% "x y # " := by decide

end Owl2Verify.SemWeb.Full.Nanopub
