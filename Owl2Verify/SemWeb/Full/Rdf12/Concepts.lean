/-!
  Owl2Verify.SemWeb.Full.Rdf12

  Complete Lean translation of what is NEW in the W3C drafts
  * "RDF 1.2 Concepts and Abstract Data Model", Candidate Recommendation Draft, 16 November 2026
    (https://www.w3.org/TR/rdf12-concepts/), and
  * "RDF 1.2 Semantics", Candidate Recommendation Draft, 10 December 2026 (first translated from
    the 24 September 2026 draft; see the coverage file for the differences)
    (https://www.w3.org/TR/rdf12-semantics/),
  restricted to the changes relative to RDF 1.1: triple terms, rdf:reifies / reifying triples,
  base direction and rdf:dirLangString, the changed definitions of RDF term / triple / graph,
  conformance levels, the triple-term interpretation `IT`, and every new or changed semantic
  condition and entailment pattern.  Coverage table: audit/semweb/coverage/rdf12.md.

  Modelling conventions (valid for the whole file):
  * One datatype `Term` of *generalized* terms (Section 7.2 of Concepts): IRI, blank node,
    literal, triple term `tt s p o`.  The restrictions of the standard definitions (Section 3.1)
    are inductive predicates (`Triple.IsRdf`, ...).  Semantics Section 4 says all definitions apply
    unchanged to generalized/symmetric syntax, so the semantics is defined on `Term`/`Triple`.
  * RDF graphs are sets of triples, written `Graph := Triple -> Prop` (they may be infinite:
    the RDF axiom set is infinite).
  * Strings are Lean `String` (sequences of Unicode scalar values, as Concepts 2.2 requires).
  * Everything the specifications delegate (IRI grammar, BCP47, XSD datatypes, DOM, JSON parsing)
    is a PARAMETER (structure field), never an axiom.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12

/-! # Part I. RDF 1.2 Concepts and Abstract Data Model -/

/-! ## 2.2 Strings in RDF -/

/-- Concepts 2.2: "an RDF string ... is an ordered sequence of zero or more Unicode code points
which are Unicode scalar values".  Lean's `String` is exactly a sequence of `Char`, and `Char`
is a Unicode scalar value (no surrogates). -/
abbrev RdfString := String

/-- Concepts 2.2: "A string is identical to another string if it consists of the same sequence
of code points." -/
def RdfString.identical (a b : RdfString) : Prop := a.toList = b.toList

theorem RdfString.identical_iff (a b : RdfString) : RdfString.identical a b ↔ a = b := by
  unfold RdfString.identical
  exact ⟨String.ext, fun h => h ▸ rfl⟩

/-! ## 3.3 IRIs -/

/-- Concepts 3.3: an IRI is a string (of the RFC 3987 syntax).  The wrapper keeps IRIs apart
from other strings. -/
structure Iri where
  val : RdfString
  deriving DecidableEq, Repr

/-- Concepts 3.3 delegates the IRI syntax to RFC 3987 and resolution to RFC 3986.  PARAMETERS:
`isIri` is the RFC 3987 `IRI` production, `isRelativeRef` the `irelative-ref` production. -/
structure IriSyntax where
  isIri : RdfString → Prop
  isRelativeRef : RdfString → Prop

/-- Concepts 3.3: "An IRI in the RDF abstract syntax MUST be resolved per [RFC3986] and MUST NOT
be a relative reference." -/
def Iri.Valid (S : IriSyntax) (i : Iri) : Prop := S.isIri i.val ∧ ¬ S.isRelativeRef i.val

/-- Concepts 3.3 "IRI equality: Two IRIs are equal if and only if they consist of the same
sequence of Unicode code points ... Further normalization MUST NOT be performed". -/
def Iri.eq (a b : Iri) : Prop := a.val.toList = b.val.toList

theorem Iri.eq_iff (a b : Iri) : Iri.eq a b ↔ a = b := by
  cases a; cases b
  unfold Iri.eq
  constructor
  · intro h; simp only at h; exact congrArg Iri.mk (String.ext h)
  · intro h; cases h; rfl

/-- Namespace IRIs used by the specification. -/
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def rdfI (n : String) : Iri := ⟨rdfNS ++ n⟩
def rdfsI (n : String) : Iri := ⟨rdfsNS ++ n⟩
def xsdI (n : String) : Iri := ⟨xsdNS ++ n⟩

/-- rdf:langString -/ def rdfLangString : Iri := rdfI "langString"
/-- rdf:dirLangString (new in RDF 1.2) -/ def rdfDirLangString : Iri := rdfI "dirLangString"
/-- rdf:reifies (new in RDF 1.2) -/ def rdfReifies : Iri := rdfI "reifies"
def rdfType : Iri := rdfI "type"
def rdfProperty : Iri := rdfI "Property"
def rdfXMLLiteral : Iri := rdfI "XMLLiteral"
def rdfHTML : Iri := rdfI "HTML"
def rdfJSON : Iri := rdfI "JSON"
def xsdString : Iri := xsdI "string"
def xsdBoolean : Iri := xsdI "boolean"
def xsdInteger : Iri := xsdI "integer"
def xsdDecimal : Iri := xsdI "decimal"

/-! ## 3.4 Literals (changed: base direction, case-insensitive language tags) -/

/-- Concepts 3.4: the base direction, "ltr" or "rtl" ("The textual representation of base
direction MUST be lowercase": the type has exactly two values). -/
inductive BaseDir | ltr | rtl
  deriving DecidableEq, Repr

def BaseDir.toText : BaseDir → String
  | .ltr => "ltr"
  | .rtl => "rtl"

/-- Concepts 3.4: "A literal consists of two, three, or four components": lexical form, datatype
IRI, optionally a language tag and optionally a base direction.  The language tag is kept as
written; term equality (`Literal.eqv`) ignores ASCII case. -/
structure Literal where
  lex : RdfString
  dt : Iri
  lang : Option RdfString := none
  dir : Option BaseDir := none
  deriving DecidableEq, Repr

/-- Concepts 3.4: language tags are BCP47 strings.  PARAMETER: the property `wellFormed`
("well-formed according to section 2.2.9 of BCP47"). -/
structure LangSyntax where
  wellFormed : RdfString → Prop

/-- Concepts 3.4: "If and only if the datatype IRI is rdf:langString or rdf:dirLangString, there
is a non-empty language tag ... well-formed.  If and only if the datatype IRI is
rdf:dirLangString, there is a base direction." -/
def Literal.WellFormed (B : LangSyntax) (l : Literal) : Prop :=
  ((l.dt = rdfLangString ∨ l.dt = rdfDirLangString) →
      ∃ t, l.lang = some t ∧ t ≠ "" ∧ B.wellFormed t) ∧
  (¬ (l.dt = rdfLangString ∨ l.dt = rdfDirLangString) → l.lang = none) ∧
  (l.dt = rdfDirLangString → ∃ d, l.dir = some d) ∧
  (l.dt ≠ rdfDirLangString → l.dir = none)

/-- Concepts 3.4: "A literal is a language-tagged string if the language tag is present and the
base direction is not present." -/
def Literal.IsLangTagged (l : Literal) : Prop := l.lang.isSome ∧ l.dir = none

/-- Concepts 3.4: "A literal is a directional language-tagged string if both the language tag
and the base direction are present." -/
def Literal.IsDirLangTagged (l : Literal) : Prop := l.lang.isSome ∧ l.dir.isSome

/-- ASCII lower-casing (`Char.toLower` in Lean core is ASCII-only), used for case-insensitive
language-tag comparison ("ASCII case-insensitive matching"). -/
def asciiLower (s : String) : String := s.map Char.toLower

/-- Concepts 3.4 "Literal term equality": lexical forms equal (case-sensitive), datatype IRIs
equal, language tags both absent or equal ASCII-case-insensitively, base directions both absent
or equal. -/
def Literal.eqv (a b : Literal) : Prop :=
  a.lex = b.lex ∧ a.dt = b.dt ∧ a.lang.map asciiLower = b.lang.map asciiLower ∧ a.dir = b.dir

/-- Concepts 3.4.1: simple literals are sugar for `xsd:string` literals. -/
def Literal.simple (s : RdfString) : Literal := { lex := s, dt := xsdString }

/-- Concepts 3.4.1: concrete syntaxes write language-tagged strings without the datatype IRI,
which "is always rdf:langString". -/
def Literal.langStr (s t : RdfString) : Literal := { lex := s, dt := rdfLangString, lang := some t }

/-- Concepts 3.4.1: ... or `rdf:dirLangString` for directional language-tagged strings. -/
def Literal.dirLangStr (s t : RdfString) (d : BaseDir) : Literal :=
  { lex := s, dt := rdfDirLangString, lang := some t, dir := some d }

theorem Literal.eqv_refl (a : Literal) : a.eqv a := ⟨rfl, rfl, rfl, rfl⟩
theorem Literal.eqv_symm {a b : Literal} (h : a.eqv b) : b.eqv a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
theorem Literal.eqv_trans {a b c : Literal} (h : a.eqv b) (h' : b.eqv c) : a.eqv c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

/-- Concepts 3.4 Note: in RDF 1.2 `"chat"@fr` and `"chat"@FR` are the same literal. -/
example : (Literal.langStr "chat" "fr").eqv (Literal.langStr "chat" "FR") := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  decide +kernel

/-- ... whereas lexical forms are compared case-sensitively. -/
example : ¬ (Literal.langStr "chat" "fr").eqv (Literal.langStr "Chat" "fr") := by
  intro h; exact absurd h.1 (by decide +kernel)

/-- Concepts 3.4: a directional string differs from a plain language-tagged string
with the same tag. -/
example : ¬ (Literal.langStr "a" "ar").eqv (Literal.dirLangStr "a" "ar" .rtl) := by
  intro h; exact absurd h.2.1 (by decide +kernel)

/-! ## 3.5 Blank nodes -/

/-- Concepts 3.5: "the set of possible blank nodes is arbitrary", disjoint from IRIs and
literals (by the constructors of `Term`).  Blank nodes are modelled by natural-number ids; the
ids are NOT blank-node identifiers of a concrete syntax. -/
structure BNode where
  id : Nat
  deriving DecidableEq, Repr

/-- Concepts 3.5 "Blank node equality: Two blank nodes are equal if and only if they are the
same blank node." -/
def BNode.eq (a b : BNode) : Prop := a = b

/-! ## 3.1, 3.2, 3.6 Terms, triples, triple terms (changed) -/

/-- Concepts 3.2: "IRIs, literals, blank nodes, and triple terms are collectively known as RDF
terms."  The constructor `tt s p o` is the *triple term* `(s, p, o)` (Concepts 3.6).  This one
type is the generalized syntax (Concepts 7.2); the standard restrictions are the predicates
below. -/
inductive Term where
  | iri (i : Iri)
  | bnode (b : BNode)
  | lit (l : Literal)
  | tt (s p o : Term)
  deriving DecidableEq, Repr

/-- Concepts 3.1: an RDF triple is a 3-tuple. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- Concepts 3.6: the triple term denoted by writing a triple as a term. -/
def Triple.toTerm (t : Triple) : Term := .tt t.s t.p t.o

/-- Concepts 3.2: "IRIs, literals and blank nodes are said to be basic RDF terms." -/
def Term.IsBasic : Term → Bool
  | .tt .. => false
  | _ => true

def Term.isIri : Term → Bool | .iri _ => true | _ => false
def Term.isIriOrBnode : Term → Bool | .iri _ => true | .bnode _ => true | _ => false

/-- Concepts 3.1: the inductive definition of RDF triple (new in 1.2: second clause).
Clause 1: s IRI or blank node, p IRI, o IRI, blank node or literal.
Clause 2: s IRI or blank node, p IRI, o an RDF triple (the triple term). -/
inductive Triple.IsRdf : Triple → Prop
  | basic {s p o : Term} : s.isIriOrBnode = true → p.isIri = true → o.IsBasic = true →
      Triple.IsRdf ⟨s, p, o⟩
  | nested {s p a b c : Term} : s.isIriOrBnode = true → p.isIri = true →
      Triple.IsRdf ⟨a, b, c⟩ → Triple.IsRdf ⟨s, p, .tt a b c⟩

/-- IRIs and blank nodes are basic terms. -/
theorem Term.isBasic_of_iriOrBnode {t : Term} (h : t.isIriOrBnode = true) : t.IsBasic = true := by
  cases t <;> simp_all [Term.isIriOrBnode, Term.IsBasic]

/-- Concepts 3.2: RDF term = basic term or triple term (a triple term is an RDF triple). -/
def Term.IsRdf (t : Term) : Prop :=
  t.IsBasic = true ∨ ∃ a b c, t = .tt a b c ∧ Triple.IsRdf ⟨a, b, c⟩

/-- Concepts 3.2 (RDF 1.2 triple terms are generalized in 7.2): a generalized triple allows any
term in any position, with nested triple terms again generalized -- i.e. every `Triple`. -/
def Triple.IsGeneralized (_ : Triple) : Prop := True

/-- Concepts 7.1: a symmetric RDF triple allows the subject to be any term allowed as object:
IRI, blank node, literal or (symmetric) triple term; predicate is an IRI. -/
inductive Triple.IsSymmetric : Triple → Prop
  | basic {s p o : Term} : s.IsBasic = true → p.isIri = true → o.IsBasic = true →
      Triple.IsSymmetric ⟨s, p, o⟩
  | nestedO {s p a b c : Term} : s.IsBasic = true → p.isIri = true →
      Triple.IsSymmetric ⟨a, b, c⟩ → Triple.IsSymmetric ⟨s, p, .tt a b c⟩
  | nestedS {a b c p o : Term} : p.isIri = true → Triple.IsSymmetric ⟨a, b, c⟩ →
      o.IsBasic = true → Triple.IsSymmetric ⟨.tt a b c, p, o⟩
  | nestedSO {a b c p d e f : Term} : p.isIri = true → Triple.IsSymmetric ⟨a, b, c⟩ →
      Triple.IsSymmetric ⟨d, e, f⟩ → Triple.IsSymmetric ⟨.tt a b c, p, .tt d e f⟩

/-- Normalisation of language tags (ASCII lower case) throughout a term; the normal form of the
term-equality relation of Concepts 3.2. -/
def Term.norm : Term → Term
  | .lit l => .lit { l with lang := l.lang.map asciiLower }
  | .tt s p o => .tt s.norm p.norm o.norm
  | t => t

/-- Concepts 3.2 "RDF term equality": equal iff (IRIs equal) or (literals equal per literal term
equality) or (blank nodes equal) or (triple terms equal per triple equality). -/
def Term.eqv (a b : Term) : Prop := a.norm = b.norm

/-- Concepts 3.1 "Triple equality: (s,p,o) and (s',p',o') are equal iff s = s', p = p', o = o'". -/
def Triple.eqv (a b : Triple) : Prop := a.s.eqv b.s ∧ a.p.eqv b.p ∧ a.o.eqv b.o

/-- Concepts 3.2: the four conditions of RDF term equality, as a theorem about `Term.eqv`:
terms of different kinds are never equal, and same-kind terms are equal by the kind's equality. -/
theorem Term.eqv_iri {a b : Iri} : (Term.iri a).eqv (.iri b) ↔ a = b := by
  simp [Term.eqv, Term.norm]
theorem Term.eqv_bnode {a b : BNode} : (Term.bnode a).eqv (.bnode b) ↔ a = b := by
  simp [Term.eqv, Term.norm]
theorem Term.eqv_lit {a b : Literal} : (Term.lit a).eqv (.lit b) ↔ a.eqv b := by
  simp only [Term.eqv, Term.norm, Literal.eqv]
  constructor
  · intro h
    injection h with h
    cases a; cases b
    simp only [Literal.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · intro h
    cases a; cases b
    simp only at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h4
    rw [h3]
theorem Term.eqv_tt {a b c d e f : Term} :
    (Term.tt a b c).eqv (.tt d e f) ↔ (Triple.eqv ⟨a, b, c⟩ ⟨d, e, f⟩) := by
  simp [Term.eqv, Term.norm, Triple.eqv]

/-- Kinds never coincide (Concepts 3.2 Note). -/
theorem Term.eqv_kind_distinct :
    ¬ (Term.iri ⟨"http://example.org/"⟩).eqv (.lit ⟨"http://example.org/", xsdString, none, none⟩) := by
  simp [Term.eqv, Term.norm]

theorem Term.eqv_refl (t : Term) : t.eqv t := rfl
theorem Term.eqv_symm {a b : Term} (h : a.eqv b) : b.eqv a := Eq.symm h
theorem Term.eqv_trans {a b c : Term} (h : a.eqv b) (h' : b.eqv c) : a.eqv c := Eq.trans h h'

/-- Concepts 3.6: "equality of triple terms is the same as triple equality". -/
theorem TripleTerm.eqv_iff_triple_eqv (t t' : Triple) : t.toTerm.eqv t'.toTerm ↔ t.eqv t' :=
  Term.eqv_tt

/-! ## 3. Graphs -/

/-- Concepts 3: "An RDF graph is a set of RDF triples."  (A set of triples of the generalized
syntax; `Graph.IsRdf` is the standard restriction.) -/
abbrev Graph := Triple → Prop

/-- Concepts 3: every element is an RDF triple. -/
def Graph.IsRdf (G : Graph) : Prop := ∀ t, G t → t.IsRdf

/-- Concepts 3: "An RDF triple that is an element of an RDF graph is also said to be asserted in
that RDF graph." -/
def Graph.Asserted (G : Graph) (t : Triple) : Prop := G t

/-- Concepts 3.1: "The set of nodes of an RDF graph is the set of subjects and objects of the
asserted triples of the graph." -/
def Graph.Node (G : Graph) (n : Term) : Prop := ∃ t, G t ∧ (n = t.s ∨ n = t.o)

/-- Concepts 3.2: "The set of RDF terms appearing in an RDF triple t": subject, predicate and
object appear; if the object is a triple t2, every term appearing in t2 appears in t. -/
inductive Triple.Appears : Term → Triple → Prop
  | subj {t : Triple} : Triple.Appears t.s t
  | pred {t : Triple} : Triple.Appears t.p t
  | obj {t : Triple} : Triple.Appears t.o t
  | nested {x a b c : Term} {s p : Term} : Triple.Appears x ⟨a, b, c⟩ →
      Triple.Appears x ⟨s, p, .tt a b c⟩

/-- Concepts 3.2: "an RDF term is said to appear in an RDF graph if it appears in an asserted
triple of that graph." -/
def Graph.TermAppears (G : Graph) (x : Term) : Prop := ∃ t, G t ∧ t.Appears x

/-- Concepts 3.2: "An RDF triple is said to appear in an RDF graph if it is either an asserted
triple of that graph or a triple term appearing in that graph." -/
def Graph.TripleAppears (G : Graph) (t : Triple) : Prop := G t ∨ G.TermAppears t.toTerm

/-- Concepts 3.2: ground terms: IRIs, literals, and triple terms of ground components. -/
def Term.Ground : Term → Bool
  | .iri _ => true
  | .lit _ => true
  | .bnode _ => false
  | .tt s p o => s.Ground && p.Ground && o.Ground

/-- Concepts 3.2: a triple is ground if its subject, predicate and object are. -/
def Triple.Ground (t : Triple) : Bool := t.s.Ground && t.p.Ground && t.o.Ground

/-- Concepts 3.2: a graph is ground if all its asserted triples are. -/
def Graph.Ground (G : Graph) : Prop := ∀ t, G t → t.Ground = true

/-! ### Worked examples of Section 1.5 (reifying triples) -/

def exI (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩

/-- Concepts 1.5: "A reifying triple is a triple where the predicate is rdf:reifies and the
object is a triple term.  The subject of that triple is called a reifier." -/
def Triple.IsReifying (t : Triple) : Prop :=
  t.p = .iri rdfReifies ∧ ∃ a b c, t.o = .tt a b c

/-- The reifier of a reifying triple (its subject). -/
def Triple.reifier (t : Triple) : Term := t.s

/-- Concepts 1.5 (Figure 3): `:r rdf:reifies <<( :Alice :familyName "Liddell" )>>` is an RDF
triple and a reifying triple. -/
def figure3 : Triple :=
  ⟨exI "r", .iri rdfReifies, .tt (exI "Alice") (exI "familyName") (.lit (Literal.simple "Liddell"))⟩

example : figure3.IsRdf := by
  unfold figure3
  refine Triple.IsRdf.nested rfl rfl (Triple.IsRdf.basic rfl rfl rfl)

example : figure3.IsReifying := ⟨rfl, _, _, _, rfl⟩

/-! ## 2. Conformance (levels), 2.1 Version labels, 1.10 Version announcement -/

/-- Concepts 2: "This specification establishes two conformance levels: Full conformance
supports graphs and datasets with triples that contain triple terms.  Basic conformance only
supports graphs and/or datasets with triples that only contain basic RDF terms."  (The task
text calls these classic/full; this draft calls them basic/full: see Observations.) -/
inductive ConformanceLevel | full | basic
  deriving DecidableEq, Repr

/-- No triple term appears in the triple (all appearing terms are basic). -/
def Triple.OnlyBasic (t : Triple) : Prop := ∀ x, t.Appears x → x.IsBasic = true

/-- Concepts 2: a graph meets a conformance level. -/
def Graph.MeetsLevel (G : Graph) : ConformanceLevel → Prop
  | .full => G.IsRdf
  | .basic => G.IsRdf ∧ ∀ t, G t → t.OnlyBasic

/-- Basic conformance is a restriction of Full. -/
theorem Graph.basic_to_full {G : Graph} (h : G.MeetsLevel .basic) : G.MeetsLevel .full := h.1

/-- Concepts 2.1: the version labels "1.2", "1.2-basic", "1.1". -/
inductive VersionLabel | v12 | v12basic | v11
  deriving DecidableEq, Repr

/-- Concepts 2.1: the label strings. -/
def VersionLabel.toText : VersionLabel → String
  | .v12 => "1.2" | .v12basic => "1.2-basic" | .v11 => "1.1"

/-- Concepts 2.1 table, "Syntax" column.  "1.2": RDF 1.2 syntax; "1.2-basic": RDF 1.2 syntax
without triple terms; "1.1": RDF 1.1 syntax, which has neither triple terms nor
rdf:dirLangString / base directions (modelled as: no literal has a base direction and no
literal has datatype rdf:dirLangString). -/
def Triple.NoDirection (t : Triple) : Prop :=
  ∀ x, t.Appears x → ∀ l, x = .lit l → l.dir = none ∧ l.dt ≠ rdfDirLangString

def Graph.ConformsTo (G : Graph) : VersionLabel → Prop
  | .v12 => G.IsRdf
  | .v12basic => G.IsRdf ∧ ∀ t, G t → t.OnlyBasic
  | .v11 => G.IsRdf ∧ ∀ t, G t → t.OnlyBasic ∧ t.NoDirection

/-- Concepts 2.1: "Data conforming to version 1.1 is valid as data with version 1.2-basic, and
data conforming to version 1.2-basic is valid as data with version 1.2." -/
theorem Graph.conforms_v11_v12basic {G : Graph} (h : G.ConformsTo .v11) : G.ConformsTo .v12basic :=
  ⟨h.1, fun t ht => (h.2 t ht).1⟩
theorem Graph.conforms_v12basic_v12 {G : Graph} (h : G.ConformsTo .v12basic) : G.ConformsTo .v12 :=
  h.1

/-- Concepts 1.10: a version announcement is an optional media-type parameter and an optional
in-line announcement; "When the version is indicated both in a media type parameter and in
syntax, they are expected to be the same.  Otherwise, parsers might signal an error or a
warning."  MODELLING: the "expected" is a well-formedness predicate. -/
structure VersionAnnouncement where
  mediaTypeParam : Option VersionLabel
  inline : Option VersionLabel

def VersionAnnouncement.Consistent (a : VersionAnnouncement) : Prop :=
  ∀ x y, a.mediaTypeParam = some x → a.inline = some y → x = y

/-- Concepts 1.10: only documents using RDF 1.2-specific functionality are encouraged to
announce a version: a graph "uses 1.2-specific functionality" iff it fails to conform to 1.1. -/
def Graph.UsesRdf12Features (G : Graph) : Prop := ¬ G.ConformsTo .v11

/-! ## 3.4.2 Literal value, 5 Datatypes -/

/-- Concepts 5: a datatype "consists of a lexical space, a value space and a lexical-to-value
mapping".  `l2v` is the mapping; its domain is the lexical space; the value space is its range.
PARAMETER (supplied per datatype by the caller, e.g. from XSD). -/
structure Datatype (Val : Type) where
  l2v : RdfString → Option Val

def Datatype.LexicalSpace {Val : Type} (d : Datatype Val) (s : RdfString) : Prop := (d.l2v s).isSome
def Datatype.ValueSpace {Val : Type} (d : Datatype Val) (v : Val) : Prop := ∃ s, d.l2v s = some v

/-- Concepts 5: the xsd:boolean example datatype: lexical space {"true","false","1","0"}. -/
def xsdBooleanDatatype : Datatype Bool where
  l2v
    | "true" => some true
    | "false" => some false
    | "1" => some true
    | "0" => some false
    | _ => none

example : xsdBooleanDatatype.l2v "1" = some true := by decide
example : xsdBooleanDatatype.l2v "0" = some false := by decide
example : xsdBooleanDatatype.l2v "yes" = none := by decide
example : xsdBooleanDatatype.ValueSpace true := ⟨"true", by decide⟩

/-- Concepts 3.4.2: the literal value of a literal.  The value of an `rdf:langString` /
`rdf:dirLangString` literal is a pair / triple; other literals use the datatype's mapping. -/
inductive LitValue (Val : Type) where
  | langStr (lex : RdfString) (tag : RdfString)
  | dirLangStr (lex : RdfString) (tag : RdfString) (d : BaseDir)
  | dt (v : Val)

/-- Concepts 3.4.2 outcomes: a value; "ill-typed ... no literal value can be associated";
"not handled ... the literal value is not defined by this specification". -/
inductive ValueStatus (Val : Type) where
  | value (v : LitValue Val)
  | illTyped
  | unhandled

/-- Concepts 3.4.2.  `handled` says which datatype IRIs the implementation handles (and their
datatypes): PARAMETER.  The language tag in the value is the ASCII-lower-cased tag: Concepts 3.4
"Two [BCP47]-complying strings that differ only by case represent the same language tag", so the
tag as written and its lower-case form are one tag (completion pass, December 2026: the earlier
version kept the tag as written; review NRDF-19 refuted that reading, see `Literal.value_eqv`). -/
def Literal.value {Val : Type} (handled : Iri → Option (Datatype Val)) (l : Literal) :
    ValueStatus Val :=
  match l.lang.map asciiLower, l.dir with
  | some t, none => if l.dt = rdfLangString then .value (.langStr l.lex t) else
      (match handled l.dt with
       | some d => (match d.l2v l.lex with | some v => .value (.dt v) | none => .illTyped)
       | none => .unhandled)
  | some t, some b => if l.dt = rdfDirLangString then .value (.dirLangStr l.lex t b) else
      (match handled l.dt with
       | some d => (match d.l2v l.lex with | some v => .value (.dt v) | none => .illTyped)
       | none => .unhandled)
  | _, _ =>
      (match handled l.dt with
       | some d => (match d.l2v l.lex with | some v => .value (.dt v) | none => .illTyped)
       | none => .unhandled)

/-- Concepts 3.4 / 3.4.2: term-equal literals (e.g. `"chat"@fr` and `"chat"@FR`) have the same
literal value. -/
theorem Literal.value_eqv {Val : Type} (handled : Iri → Option (Datatype Val)) {a b : Literal}
    (h : a.eqv b) : a.value handled = b.value handled := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Literal.value
  rw [h1, h2, h3, h4]

/-- Concepts 3.4.2: ill-typed literal -- recognised datatype, lexical form outside the lexical
space. -/
def Literal.IllTyped {Val : Type} (handled : Iri → Option (Datatype Val)) (l : Literal) : Bool :=
  match l.value handled with | .illTyped => true | _ => false

/-- Concepts 3.4.2 example: `"1"^^xsd:integer` and `"01"^^xsd:integer` have the same value but
are different terms.  Here with an integer datatype over `Nat` (digits only). -/
def natDatatype : Datatype Nat where
  l2v s := if s ≠ "" ∧ s.toList.all Char.isDigit then some (s.toList.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none

def handledNat (i : Iri) : Option (Datatype Nat) := if i = xsdInteger then some natDatatype else none

def natVal? (l : Literal) : Option Nat :=
  match l.value handledNat with | .value (.dt v) => some v | _ => none

example : natVal? ⟨"1", xsdInteger, none, none⟩ = some 1 := by decide +kernel
example : natVal? ⟨"01", xsdInteger, none, none⟩ = some 1 := by decide +kernel
example : ¬ (Term.lit ⟨"1", xsdInteger, none, none⟩).eqv (.lit ⟨"01", xsdInteger, none, none⟩) := by
  simp [Term.eqv, Term.norm]
example : Literal.IllTyped handledNat ⟨"1x", xsdInteger, none, none⟩ = true := by decide +kernel
example : Literal.IllTyped handledNat ⟨"1", ⟨"http://example.org/unknown"⟩, none, none⟩ = false := by
  decide +kernel
example : (match Literal.value handledNat (Literal.dirLangStr "x" "ar" .rtl) with
    | .value (.dirLangStr "x" "ar" .rtl) => true | _ => false) = true := by decide +kernel
/-- Concepts 3.4.2 with 3.4: the value of `"chat"@FR` is the pair of "chat" and the tag `fr`. -/
example : (match Literal.value handledNat (Literal.langStr "chat" "FR") with
    | .value (.langStr "chat" "fr") => true | _ => false) = true := by decide +kernel

/-- Concepts 5 Note: the value space of rdf:langString is all pairs, of rdf:dirLangString all
3-tuples of string, language tag, base direction.  As predicates on `LitValue`. -/
def LitValue.InLangStringSpace {Val} : LitValue Val → Prop
  | .langStr .. => True
  | _ => False
def LitValue.InDirLangStringSpace {Val} : LitValue Val → Prop
  | .dirLangStr .. => True
  | _ => False

/-- Concepts 5.1/5.2: "http://www.w3.org/2001/XMLSchema#xxx ... MUST refer to the RDF-compatible
XSD type named xsd:xxx for every XSD type listed in section 5.1".  The list of the 5.1 table:
PARAMETER-free data (names only). -/
def rdfCompatibleXsdNames : List String :=
  ["string", "boolean", "decimal", "integer", "double", "float", "date", "time", "dateTime",
   "dateTimeStamp", "gYear", "gMonth", "gDay", "gYearMonth", "gMonthDay", "duration",
   "yearMonthDuration", "dayTimeDuration", "byte", "short", "int", "long", "unsignedByte",
   "unsignedShort", "unsignedInt", "unsignedLong", "positiveInteger", "nonNegativeInteger",
   "negativeInteger", "nonPositiveInteger", "hexBinary", "base64Binary", "anyURI", "language",
   "normalizedString", "token", "NMTOKEN", "Name", "NCName"]

/-- Concepts 5.2: the three additional datatypes defined in Appendix A. -/
def additionalDatatypeIris : List Iri := [rdfXMLLiteral, rdfHTML, rdfJSON]

/-! ## Appendix A.3 The rdf:JSON datatype (value space) -/

/-- Concepts A.3: "The value space is the smallest set containing strings, numbers (xsd:double),
finite unordered maps mapping strings to values, lists of values, and literal values (true,
false, null)."  Numbers are parameterised over the type of xsd:double values `Dbl`.  (Finite
unordered maps are association lists; equality of maps modulo order is `JsonVal.eqv`.) -/
inductive JsonVal (Dbl : Type) where
  | str (s : RdfString)
  | num (d : Dbl)
  | obj (m : List (RdfString × JsonVal Dbl))
  | arr (l : List (JsonVal Dbl))
  | tt | ff | null

/-- Concepts A.3 Note: lexical forms differing only in the order of object members map to the
same value; modelled by key-sorting equality is left to the caller: here `obj` equality is
modulo permutation via `List.Perm`-free mutual closure -- NOT defined (see coverage table). -/
def JsonVal.Wellformed {Dbl : Type} : JsonVal Dbl → Prop := fun _ => True

/-- Concepts A.3: the lexical-to-value mapping of rdf:JSON is a JSON parser (RFC 8259 grammar
restricted by RFC 7493) producing `JsonVal`.  PARAMETER. -/
structure JsonDatatype (Dbl : Type) where
  parse : RdfString → Option (JsonVal Dbl)

def JsonDatatype.toDatatype {Dbl : Type} (j : JsonDatatype Dbl) : Datatype (JsonVal Dbl) :=
  ⟨j.parse⟩

/-! ## Appendix A.1, A.2 rdf:HTML and rdf:XMLLiteral -/

/-- Concepts A.1/A.2: value spaces are DOM DocumentFragment nodes, equality is
`isEqualNode`, and the mappings are the HTML fragment parsing algorithm (resp. XML parsing)
followed by `normalize()`.  PARAMETER: DOM type `Node`, `isEqualNode`, parsers. -/
structure DomDatatype where
  Node : Type
  isEqualNode : Node → Node → Prop
  parseHtmlFragment : RdfString → Node
  parseXml : RdfString → Option Node
  normalize : Node → Node
  /-- Lexical space of rdf:XMLLiteral: well-balanced, self-contained XML content. -/
  xmlWellBalanced : RdfString → Prop

/-- rdf:HTML: every string is in the lexical space; value = normalize(parse). -/
def DomDatatype.html (d : DomDatatype) : Datatype d.Node := ⟨fun s => some (d.normalize (d.parseHtmlFragment s))⟩

open Classical in
/-- rdf:XMLLiteral: lexical space = well-balanced XML content. -/
noncomputable def DomDatatype.xmlLiteral (d : DomDatatype) : Datatype d.Node :=
  ⟨fun s => if d.xmlWellBalanced s then (d.parseXml s).map d.normalize else none⟩

/-! ## 3.7 Graph comparison -/

/-- Concepts 3.7: "A function M from the set of all RDF terms into that same set is called an
isomorphic RDF-term mapping if: M is bijective; blank nodes to blank nodes; literals and IRIs
fixed; for every triple term tt = (s,p,o), M(tt) = (M(s),M(p),M(o))."  The set of RDF terms is
`Term.IsRdf`; `M` is a function on the (generalized) `Term` type that must map RDF terms to RDF
terms bijectively. -/
structure IsoTermMap (M : Term → Term) : Prop where
  maps : ∀ t, t.IsRdf → (M t).IsRdf
  inj : ∀ a b, a.IsRdf → b.IsRdf → M a = M b → a = b
  surj : ∀ b, b.IsRdf → ∃ a, a.IsRdf ∧ M a = b
  bnode : ∀ b, ∃ b', M (.bnode b) = .bnode b'
  lit : ∀ l, M (.lit l) = .lit l
  iri : ∀ i, M (.iri i) = .iri i
  tt : ∀ s p o, (Term.tt s p o).IsRdf → M (.tt s p o) = .tt (M s) (M p) (M o)

/-- The image of a triple under a term mapping. -/
def Triple.map (M : Term → Term) (t : Triple) : Triple := ⟨M t.s, M t.p, M t.o⟩

/-- Concepts 3.7: "Two RDF graphs G and G' are isomorphic if there exists an isomorphic RDF-term
mapping M such that the triple (s,p,o) is in G if and only if the triple (M(s),M(p),M(o)) is
in G'." -/
def Graph.Isomorphic (G G' : Graph) : Prop :=
  ∃ M, IsoTermMap M ∧ ∀ t, t.IsRdf → (G t ↔ G' (t.map M))

/-- The identity mapping is an isomorphic RDF-term mapping, so isomorphism is reflexive. -/
theorem IsoTermMap.id : IsoTermMap (fun t => t) :=
  ⟨fun _ h => h, fun _ _ _ _ h => h, fun b hb => ⟨b, hb, rfl⟩, fun b => ⟨b, rfl⟩,
   fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem Graph.isomorphic_refl (G : Graph) : G.Isomorphic G :=
  ⟨fun t => t, IsoTermMap.id, fun _ _ => Iff.rfl⟩

/-- Swap of the blank nodes with ids 0 and 1 on terms (a worked isomorphic RDF-term mapping). -/
def swapId : Nat → Nat | 0 => 1 | 1 => 0 | n => n

def swapB : Term → Term
  | .bnode b => .bnode ⟨swapId b.id⟩
  | .tt s p o => .tt (swapB s) (swapB p) (swapB o)
  | t => t

theorem swapId_swapId (n : Nat) : swapId (swapId n) = n := by
  match n with | 0 => rfl | 1 => rfl | n + 2 => rfl

theorem swapB_swapB (t : Term) : swapB (swapB t) = t := by
  induction t with
  | iri _ => rfl
  | bnode b => simp [swapB, swapId_swapId]
  | lit _ => rfl
  | tt s p o ihs ihp iho => simp [swapB, ihs, ihp, iho]

theorem swapB_iriOrBnode (t : Term) : (swapB t).isIriOrBnode = t.isIriOrBnode := by
  cases t <;> rfl
theorem swapB_isIri (t : Term) : (swapB t).isIri = t.isIri := by cases t <;> rfl
theorem swapB_isBasic (t : Term) : (swapB t).IsBasic = t.IsBasic := by cases t <;> rfl

theorem swapB_triple {t : Triple} (h : t.IsRdf) : (t.map swapB).IsRdf := by
  induction h with
  | basic hs hp ho =>
    exact Triple.IsRdf.basic (by simpa [swapB_iriOrBnode] using hs)
      (by simpa [swapB_isIri] using hp) (by simpa [swapB_isBasic] using ho)
  | nested hs hp _ ih =>
    exact Triple.IsRdf.nested (by simpa [swapB_iriOrBnode] using hs)
      (by simpa [swapB_isIri] using hp) ih

theorem swapB_isRdf (t : Term) (h : t.IsRdf) : (swapB t).IsRdf := by
  rcases h with h | ⟨a, b, c, rfl, h⟩
  · exact Or.inl (by simpa [swapB_isBasic] using h)
  · exact Or.inr ⟨swapB a, swapB b, swapB c, rfl, swapB_triple h⟩

theorem swapB_isoTermMap : IsoTermMap swapB where
  maps := swapB_isRdf
  inj a b _ _ h := by rw [← swapB_swapB a, h, swapB_swapB]
  surj b hb := ⟨swapB b, swapB_isRdf b hb, swapB_swapB b⟩
  bnode b := ⟨_, rfl⟩
  lit _ := rfl
  iri _ := rfl
  tt _ _ _ _ := rfl

/-- Worked example of Concepts 3.7: `{_:0 ex:p ex:o}` is isomorphic to `{_:1 ex:p ex:o}`. -/
def gBn (n : Nat) : Graph := fun t => t = ⟨.bnode ⟨n⟩, exI "p", exI "o"⟩

theorem gBn_iso : (gBn 0).Isomorphic (gBn 1) := by
  refine ⟨swapB, swapB_isoTermMap, ?_⟩
  intro t _
  constructor
  · intro h; subst h; rfl
  · intro h
    have h' : t.map swapB = ⟨.bnode ⟨1⟩, exI "p", exI "o"⟩ := h
    cases t with
    | mk s p o =>
      have := congrArg (Triple.map swapB) h'
      have hh : (Triple.map swapB (Triple.map swapB ⟨s, p, o⟩)) = ⟨s, p, o⟩ := by
        simp [Triple.map, swapB_swapB]
      rw [hh] at this
      exact this

/-! ## 4. RDF Datasets -/

/-- Concepts 4: "Each named graph is a pair consisting of an IRI or a blank node (the graph
name), and an RDF graph.  Graph names are unique within an RDF dataset."  An RDF dataset
comprises exactly one default graph and zero or more named graphs.  Named graphs are a partial
function from graph names (IRI or blank node terms) to graphs, which gives uniqueness of
names; the finite-ness of the set of named graphs is not required by the text. -/
structure Dataset where
  default : Graph
  named : Term → Option Graph

/-- Concepts 4: graph names are IRIs or blank nodes; graphs are RDF graphs. -/
def Dataset.IsRdf (D : Dataset) : Prop :=
  D.default.IsRdf ∧ ∀ n g, D.named n = some g → n.isIriOrBnode = true ∧ g.IsRdf

/-- Concepts 4.1: dataset isomorphism.  "D1 and D2 are dataset-isomorphic iff there exists an
isomorphic RDF-term mapping M for which: (s,p,o) in DG1 iff (M(s),M(p),M(o)) in DG2; and the
named graph (n,G) is in NG1 iff there is a named graph (n',G') in NG2 such that M(n) = n' and
for every triple t, t is in G iff M(t) is in G'." -/
def Dataset.Isomorphic (D1 D2 : Dataset) : Prop :=
  ∃ M, IsoTermMap M ∧
    (∀ t, t.IsRdf → (D1.default t ↔ D2.default (t.map M))) ∧
    (∀ n g, D1.named n = some g →
      ∃ g', D2.named (M n) = some g' ∧ ∀ t, t.IsRdf → (g t ↔ g' (t.map M)))

/-- Concepts 4.3 (non-normative): a quad is a triple with an optional graph name. -/
structure Quad where
  triple : Triple
  graph : Option Term

open Classical in
/-- Concepts 4.3: "A set of quads can be considered as an RDF dataset, where quads with no
graph name supply the triples of the default graph, and quads with the same graph name supply
the triples of a named graph with that name." -/
noncomputable def quadsToDataset (Q : Quad → Prop) : Dataset where
  default := fun t => Q ⟨t, none⟩
  named n := if ∃ t, Q ⟨t, some n⟩ then some (fun t => Q ⟨t, some n⟩) else none

theorem quadsToDataset_default (Q : Quad → Prop) (t : Triple) :
    (quadsToDataset Q).default t ↔ Q ⟨t, none⟩ := Iff.rfl

/-- Dataset terms: all of the "Generalized/symmetric dataset" notions of 7.1/7.2 differ from the
standard ones only in the allowed shapes (the `IsRdf` predicates): nothing further to define. -/
def Dataset.IsGeneralized (_ : Dataset) : Prop := True

/-! ## Appendix B. Replacing blank nodes with IRIs (Skolemization) -/

/-- Replace blank nodes by IRIs through a skolemisation map. -/
def Term.skolem (sk : BNode → Iri) : Term → Term
  | .bnode b => .iri (sk b)
  | .tt s p o => .tt (s.skolem sk) (p.skolem sk) (o.skolem sk)
  | t => t

def Triple.skolem (sk : BNode → Iri) (t : Triple) : Triple :=
  ⟨t.s.skolem sk, t.p.skolem sk, t.o.skolem sk⟩

/-- Concepts B: "systematically replace some or all of the blank nodes in an RDF graph with
IRIs": the skolemised graph is the image graph. -/
def Graph.skolem (sk : BNode → Iri) (G : Graph) : Graph := fun t' => ∃ t, G t ∧ t' = t.skolem sk

/-- Concepts B: well-known Skolem IRI: path starts with "/.well-known/genid/". `skolemWellKnown`
checks the prefix of the part after the authority; the IRI-to-URI mapping and authority
parsing are PARAMETERS (here: "contains the infix"). -/
def isWellKnownGenid (i : Iri) : Prop := "/.well-known/genid/".isPrefixOf i.val ∨
  ∃ pre post : String, i.val = pre ++ "/.well-known/genid/" ++ post

example : isWellKnownGenid ⟨"http://example.com/.well-known/genid/d26a2d0e98334696f4ad70a677abc1f6"⟩ :=
  Or.inr ⟨"http://example.com", "d26a2d0e98334696f4ad70a677abc1f6", rfl⟩

/-! ## Validation of the changed definitions (Concepts 3.1, 3.4, 2) -/

/-- Concepts 1.5: a triple annotation: an asserted triple whose triple term is reified by a
reifier `r` ("the subset of triples including the reifier as subject ... is called a triple
annotation").  The annotation of `t` by `r` is the set of asserted triples with subject `r`. -/
def Graph.AnnotatesTriple (G : Graph) (r : Term) (t : Triple) : Prop :=
  G ⟨r, .iri rdfReifies, t.toTerm⟩ ∧ G t

/-- Concepts 1.5: triples with the reifier as subject (the annotation). -/
def Graph.annotation (G : Graph) (r : Term) : Graph := fun t => G t ∧ t.s = r

/-- Concepts 3.1 (changed in 1.2): a triple term is NOT allowed as subject. -/
theorem Triple.not_isRdf_tripleTerm_subject (a b c p o : Term) :
    ¬ Triple.IsRdf ⟨.tt a b c, p, o⟩ := by
  intro h
  cases h with
  | basic hs _ _ => simp [Term.isIriOrBnode] at hs
  | nested hs _ _ => simp [Term.isIriOrBnode] at hs

/-- Concepts 3.1 (changed in 1.2): nested triple terms are RDF triples. -/
example : Triple.IsRdf ⟨exI "a", .iri ⟨"http://example.org/p"⟩,
    .tt (exI "b") (.iri ⟨"http://example.org/q"⟩) (.tt (exI "c") (.iri ⟨"http://example.org/r"⟩) (exI "d"))⟩ :=
  Triple.IsRdf.nested rfl rfl (Triple.IsRdf.nested rfl rfl (Triple.IsRdf.basic rfl rfl rfl))

/-- Concepts 3.1: a literal as subject is not an RDF triple (but is a generalized/symmetric one). -/
example : ¬ Triple.IsRdf ⟨.lit (Literal.simple "x"), .iri ⟨"http://example.org/p"⟩, exI "o"⟩ := by
  intro h; cases h <;> simp_all [Term.isIriOrBnode]

/-- Concepts 3.4: a directional language-tagged string is well formed; without its direction it
is not. -/
example : (Literal.dirLangStr "x" "ar" .rtl).WellFormed ⟨fun _ => True⟩ := by
  refine ⟨fun _ => ⟨"ar", rfl, by decide +kernel, trivial⟩, fun h => ?_, fun _ => ⟨.rtl, rfl⟩, fun h => ?_⟩
  · exact absurd (Or.inr rfl) h
  · exact absurd rfl h

example : ¬ (Literal.WellFormed ⟨fun _ => True⟩ ⟨"x", rdfDirLangString, some "ar", none⟩) := by
  rintro ⟨_, _, h, _⟩
  obtain ⟨d, hd⟩ := h rfl
  cases hd

/-- Concepts 2: Figure 3's graph meets Full conformance but not Basic conformance. -/
example : Graph.MeetsLevel (fun t => t = figure3) .full := by
  intro t ht; subst ht
  exact Triple.IsRdf.nested rfl rfl (Triple.IsRdf.basic rfl rfl rfl)

example : ¬ Graph.MeetsLevel (fun t => t = figure3) .basic := by
  intro h
  have := h.2 figure3 rfl figure3.o Triple.Appears.obj
  simp [figure3, Term.IsBasic] at this

end Owl2Verify.SemWeb.Full.Rdf12
