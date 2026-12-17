/-!
  LeanSemanticWeb.Logic.RdfSemantics

  Audit of W3C RDF 1.1 Semantics (REC 25 February 2014,
  https://www.w3.org/TR/rdf11-semantics/) and of its successor draft
  RDF 1.2 Semantics (CRD 24 September 2026, https://www.w3.org/TR/rdf12-semantics/).
  Report: defects/logic/rdf-semantics.md.

  Findings certified here.  RS-1..RS-4 concern the completeness theorem of the
  *informative* Appendix A of RDF 1.1; in the RDF 1.2 CRD that theorem is only a
  conjecture ("postulated to be complete"), so the v12 results refute a conjecture.

  * RS-1  Appendix A completeness claim (RDF 1.1) is false for RDFS: the empty graph
          RDFS-entails `ex:zzz rdf:type rdfs:Resource` (Section 9.2 says so itself), but
          the generalized RDFS closure of the empty graph towards it never mentions
          `ex:zzz`.  (Known: w3c/rdf-semantics#46, repaired in RDF 1.2.)
  * RS-2  Appendix A completeness claim (RDF 1.1) is false for RDF: the empty graph
          RDF-entails `_:x rdf:type xsd:string`, the closure has no triple with object
          `xsd:string`.  (Known: w3c/rdf-semantics#44, rule rdfD1a in RDF 1.2.)
  * RS-3  Appendix A, step 2 adds container-membership axioms only for CMP IRIs that
          occur in E, not in S.  `ex:a ex:p rdf:_5` RDF-entails
          `ex:a ex:p _:x . _:x rdf:type rdf:Property`, and `ex:a rdf:_5 ex:b`
          RDFS-entails `ex:a rdfs:member ex:b`; the closures derive neither.  The RDF
          case is also proved for the RDF 1.2 CRD closure (rdfD1a + E-side GrdfD1).
          Partly known: ter Horst's 2005 procedure says "appears in either S or G";
          RDF 1.1 mis-transcribes it; open PR #204 restores "S or E".
  * RS-4  Editorial ambiguity: GrdfD1 is written for literals "sss"^^ddd; read literally it
          does not fire on language-tagged strings, and then `ex:a ex:p "chat"@fr`
          RDF-entails `ex:a ex:p _:x . _:x rdf:type rdf:langString` but the closure (RDF 1.1
          and the RDF 1.2 CRD) does not derive it; under the inclusive reading (probably the
          intended one) it does.  Not a false theorem under the intended reading.
  * RS-5  Section 7.2 (normative) states "if D ⊂ E and S E-entails G then S must
          D-entail G" and "if S D-entails G then S simply entails G"; Section 9.2 states
          "if S RDFS entails E then S also RDF entails E".  All three are reversed;
          counterexamples below.  (Known since Nov 2026: w3c/rdf-semantics#202.)

  Modelling summary (details next to each definition):
  * IRIs are a finite enumerated vocabulary `V` plus `rdf:_n` (`V.cmp n`) and
    `ex:n` (`V.ex n`); terms are IRIs, blank nodes, typed literals, language-tagged
    strings.  Triples are generalized (any term in any position).
  * Simple interpretations are transcribed from Section 5 (IR, IP, IEXT, IS, IL).
  * `RdfInterp` transcribes every RDF-interpretation condition of Section 8 for
    D = {rdf:langString, xsd:string} (both value-space conditions in both directions,
    IP condition, all RDF axioms incl. the infinite rdf:_n family), except that the
    datatypes themselves are abstract domain elements ("I(aaa) is the datatype
    identified by aaa" is not modelled).
  * `RdfsInterpW` adds only *some* RDFS conditions.  Every genuine RDFS interpretation
    is one, so an entailment proved over `RdfsInterpW` is a genuine RDFS entailment
    (the direction we need).  `RdfsInterpS` transcribes all RDFS conditions; the premises
    of RS-1 and RS-3(RDFS) are the empty graph and a one-triple graph, and their RDFS-consistency is proved with the full RDFS interpretation
    `rdfsModel : RdfsInterpS` (section "Full RDFS interpretations").
    RDF-consistency of the RDF premises IS proved (`rdfModel`).
  * Closures are transcribed from Appendix A as inductive predicates; "closure simply
    entails E" is taken as "an instance of E is a subset of the closure", the criterion
    the appendix itself uses (step 4 of the first procedure; interpolation lemma).
-/

namespace LeanSemanticWeb.Logic.RdfSemantics

/-! ## Syntax -/

/-- IRIs.  Named constructors are the rdf:, rdfs:, xsd: IRIs that occur in the
    axiomatic triples and rules; `cmp n` is `rdf:_n`; `ex n` is an arbitrary
    non-RDF IRI `ex:n`. -/
inductive V where
  | type | Property | Statement | subject | predicate | object | first | rest | value
  | nil | RList | langString | dirLangString | reifies | XMLLiteral | HTML | Alt | Bag | Seq
  | Resource | Class | Literal | Datatype | subClassOf | subPropertyOf | domain | range
  | member | Container | CMP | comment | seeAlso | isDefinedBy | label
  | xsdString | xsdDecimal
  | cmp (n : Nat)
  | ex (n : Nat)
  deriving DecidableEq, Repr

/-- RDF terms.  `lit s d` is "s"^^d; `lang s t` is the language-tagged string "s"@t. -/
inductive Term where
  | iri (v : V)
  | bnode (n : Nat)
  | lit (lex : String) (dt : V)
  | lang (lex tag : String)
  deriving DecidableEq, Repr

/-- Generalized RDF triple (Appendix A: any term in any position). -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

open V Term

def tr (a b c : V) : Triple := ⟨iri a, iri b, iri c⟩

/-! ## Axiomatic triples (Sections 8 and 9), transcribed verbatim -/

/-- RDF axioms without container membership IRIs (Section 8, "RDF axioms"). -/
def rdfAxV : List (V × V × V) :=
  [(type, type, Property), (subject, type, Property), (predicate, type, Property),
   (object, type, Property), (first, type, Property), (rest, type, Property),
   (value, type, Property), (nil, type, RList)]

/-- RDF 1.2 adds `rdf:reifies rdf:type rdf:Property`. -/
def rdfAxV12 : List (V × V × V) := (reifies, type, Property) :: rdfAxV

def rdfAxCmpV (n : Nat) : List (V × V × V) := [(cmp n, type, Property)]

/-- RDFS axiomatic triples without container membership IRIs (Section 9). -/
def rdfsAxV : List (V × V × V) :=
  [(type, domain, Resource), (domain, domain, Property), (range, domain, Property),
   (subPropertyOf, domain, Property), (subClassOf, domain, Class),
   (subject, domain, Statement), (predicate, domain, Statement), (object, domain, Statement),
   (member, domain, Resource), (first, domain, RList), (rest, domain, RList),
   (seeAlso, domain, Resource), (isDefinedBy, domain, Resource), (comment, domain, Resource),
   (label, domain, Resource), (value, domain, Resource),
   (type, range, Class), (domain, range, Class), (range, range, Class),
   (subPropertyOf, range, Property), (subClassOf, range, Class),
   (subject, range, Resource), (predicate, range, Resource), (object, range, Resource),
   (member, range, Resource), (first, range, Resource), (rest, range, RList),
   (seeAlso, range, Resource), (isDefinedBy, range, Resource), (comment, range, Literal),
   (label, range, Literal), (value, range, Resource),
   (Alt, subClassOf, Container), (Bag, subClassOf, Container), (Seq, subClassOf, Container),
   (CMP, subClassOf, Property), (isDefinedBy, subPropertyOf, seeAlso),
   (Datatype, subClassOf, Class)]

def rdfsAxCmpV (n : Nat) : List (V × V × V) :=
  [(cmp n, type, CMP), (cmp n, domain, Resource), (cmp n, range, Resource)]

def toTr (a : V × V × V) : Triple := tr a.1 a.2.1 a.2.2

/-! ## Closure (Appendix A) -/

/-- D = {rdf:langString, xsd:string} (RDF 1.1, step 4). -/
def D11 : List V := [langString, xsdString]
/-- D = {rdf:langString, rdf:dirLangString, xsd:string} (RDF 1.2). -/
def D12 : List V := [langString, dirLangString, xsdString]

/-- `rdf:_n` occurs in a term (a typed literal "contains two names: itself and its
    internal type IRI", Section 4). -/
def occ (n : Nat) (x : Term) : Prop := x = iri (cmp n) ∨ ∃ s, x = lit s (cmp n)

/-- Some container membership property IRI `rdf:_n` (n ≥ 1) occurs in E. -/
def cmpIn (E : List Triple) (n : Nat) : Prop :=
  1 ≤ n ∧ ∃ t ∈ E, occ n t.s ∨ occ n t.p ∨ occ n t.o

/-- Which literals GrdfD1 ("xxx aaa "sss"^^ddd") matches.  `langReading = false`: the
    literal notation "sss"^^ddd (as used in Section 7.1 for "every other IRI aaa in D",
    i.e. excluding language-tagged strings); `langReading = true`: any literal whose
    datatype IRI is ddd, language-tagged strings counting as rdf:langString. -/
def litDT (langReading : Bool) : Term → Option V
  | lit _ d => some d
  | lang _ _ => if langReading then some langString else none
  | _ => none

/-- Generalized RDF closure of S towards E (Appendix A, RDF part).
    `v12 = false`: RDF 1.1 text (steps 1-4).  `v12 = true`: RDF 1.2 CRD 2026-09-24
    (adds rdf:reifies axiom, rule rdfD1a, GrdfD1 applied to E, D12; RDF 1.2's GrdfD1
    fires on a literal in any position of the triple: `grdfD1` + `grdfD1any`).  RDF 1.2's Grdfs14
    is RDFS-only and concerns triple terms, which this term model does not have.
    rdfD1a's fresh blank node is over-approximated by *any* blank node (a larger
    closure only strengthens the negative results). -/
inductive RdfCl (v12 r : Bool) (S E : List Triple) : Triple → Prop where
  | ax {a} : a ∈ (if v12 then rdfAxV12 else rdfAxV) → RdfCl v12 r S E (toTr a)
  | src {t} : t ∈ S → RdfCl v12 r S E t
  | cmpE {n a} : cmpIn E n → a ∈ rdfAxCmpV n → RdfCl v12 r S E (toTr a)
  | cmp1 {a} : (¬ ∃ n, cmpIn E n) → a ∈ rdfAxCmpV 1 → RdfCl v12 r S E (toTr a)
  | grdfD1 {x a l d} : RdfCl v12 r S E ⟨x, a, l⟩ → litDT r l = some d →
      d ∈ (if v12 then D12 else D11) → RdfCl v12 r S E ⟨l, iri type, iri d⟩
  | rdfD2 {x a y} : RdfCl v12 r S E ⟨x, a, y⟩ → RdfCl v12 r S E ⟨a, iri type, iri Property⟩
  | rdfD1a {n d} : v12 = true → d ∈ D12 → RdfCl v12 r S E ⟨bnode n, iri type, iri d⟩
  | grdfD1any {x a y l d} : v12 = true → RdfCl v12 r S E ⟨x, a, y⟩ → (l = x ∨ l = a) →
      litDT r l = some d → d ∈ D12 → RdfCl v12 r S E ⟨l, iri type, iri d⟩
  | grdfD1E {x a y l d} : v12 = true → ⟨x, a, y⟩ ∈ E → (l = x ∨ l = a ∨ l = y) →
      litDT r l = some d → d ∈ D12 → RdfCl v12 r S E ⟨l, iri type, iri d⟩

/-- Generalized RDFS closure of S towards E, RDF 1.1 text (Appendix A, steps 1-4),
    rules GrdfD1, rdfD2, rdfs1-rdfs13, D = D11. -/
inductive RdfsCl (r : Bool) (S E : List Triple) : Triple → Prop where
  | ax {a} : a ∈ rdfAxV ++ rdfsAxV → RdfsCl r S E (toTr a)
  | src {t} : t ∈ S → RdfsCl r S E t
  | cmpE {n a} : cmpIn E n → a ∈ rdfAxCmpV n ++ rdfsAxCmpV n → RdfsCl r S E (toTr a)
  | cmp1 {a} : (¬ ∃ n, cmpIn E n) → a ∈ rdfAxCmpV 1 ++ rdfsAxCmpV 1 → RdfsCl r S E (toTr a)
  | grdfD1 {x a l d} : RdfsCl r S E ⟨x, a, l⟩ → litDT r l = some d → d ∈ D11 →
      RdfsCl r S E ⟨l, iri type, iri d⟩
  | rdfD2 {x a y} : RdfsCl r S E ⟨x, a, y⟩ → RdfsCl r S E ⟨a, iri type, iri Property⟩
  | rdfs1 {d} : d ∈ D11 → RdfsCl r S E ⟨iri d, iri type, iri Datatype⟩
  | rdfs2 {a x y z} : RdfsCl r S E ⟨a, iri domain, x⟩ → RdfsCl r S E ⟨y, a, z⟩ →
      RdfsCl r S E ⟨y, iri type, x⟩
  | rdfs3 {a x y z} : RdfsCl r S E ⟨a, iri range, x⟩ → RdfsCl r S E ⟨y, a, z⟩ →
      RdfsCl r S E ⟨z, iri type, x⟩
  | rdfs4a {x a y} : RdfsCl r S E ⟨x, a, y⟩ → RdfsCl r S E ⟨x, iri type, iri Resource⟩
  | rdfs4b {x a y} : RdfsCl r S E ⟨x, a, y⟩ → RdfsCl r S E ⟨y, iri type, iri Resource⟩
  | rdfs5 {x y z} : RdfsCl r S E ⟨x, iri subPropertyOf, y⟩ →
      RdfsCl r S E ⟨y, iri subPropertyOf, z⟩ → RdfsCl r S E ⟨x, iri subPropertyOf, z⟩
  | rdfs6 {x} : RdfsCl r S E ⟨x, iri type, iri Property⟩ → RdfsCl r S E ⟨x, iri subPropertyOf, x⟩
  | rdfs7 {a b x y} : RdfsCl r S E ⟨a, iri subPropertyOf, b⟩ → RdfsCl r S E ⟨x, a, y⟩ →
      RdfsCl r S E ⟨x, b, y⟩
  | rdfs8 {x} : RdfsCl r S E ⟨x, iri type, iri Class⟩ → RdfsCl r S E ⟨x, iri subClassOf, iri Resource⟩
  | rdfs9 {x y z} : RdfsCl r S E ⟨x, iri subClassOf, y⟩ → RdfsCl r S E ⟨z, iri type, x⟩ →
      RdfsCl r S E ⟨z, iri type, y⟩
  | rdfs10 {x} : RdfsCl r S E ⟨x, iri type, iri Class⟩ → RdfsCl r S E ⟨x, iri subClassOf, x⟩
  | rdfs11 {x y z} : RdfsCl r S E ⟨x, iri subClassOf, y⟩ → RdfsCl r S E ⟨y, iri subClassOf, z⟩ →
      RdfsCl r S E ⟨x, iri subClassOf, z⟩
  | rdfs12 {x} : RdfsCl r S E ⟨x, iri type, iri CMP⟩ → RdfsCl r S E ⟨x, iri subPropertyOf, iri member⟩
  | rdfs13 {x} : RdfsCl r S E ⟨x, iri type, iri Datatype⟩ → RdfsCl r S E ⟨x, iri subClassOf, iri Literal⟩

/-- Instance mapping on blank nodes (Section 4: blank nodes replaced by any term). -/
def inst (μ : Nat → Term) : Term → Term
  | bnode n => μ n
  | x => x

def instT (μ : Nat → Term) (t : Triple) : Triple := ⟨inst μ t.s, inst μ t.p, inst μ t.o⟩

/-- "the closure simply entails E", via the appendix's own criterion: some instance
    of E is a subset of the closure. -/
def ClEntails (Cl : Triple → Prop) (E : List Triple) : Prop :=
  ∃ μ : Nat → Term, ∀ t ∈ E, Cl (instT μ t)

/-! ## Semantics (Sections 5, 7, 8, 9) -/

/-- Simple interpretation (Section 5).  `U` is a carrier containing IR ∪ IP.
    IEXT p x y means <x,y> ∈ IEXT(p); it is only consulted when p ∈ IP. -/
structure Interp where
  U : Type
  IR : U → Prop
  IP : U → Prop
  IEXT : U → U → U → Prop
  IS : V → U
  IL : Term → Option U
  ne : ∃ x, IR x
  ext_dom : ∀ p x y, IEXT p x y → IR x ∧ IR y
  IS_dom : ∀ v, IR (IS v) ∨ IP (IS v)
  IL_dom : ∀ l u, IL l = some u → IR u

/-- [I+A] on terms (Section 5.1). -/
def den (I : Interp) (A : Nat → I.U) : Term → Option I.U
  | iri v => some (I.IS v)
  | bnode n => some (A n)
  | l => I.IL l

/-- Truth of a (generalized) triple under [I+A]. -/
def holds (I : Interp) (A : Nat → I.U) (t : Triple) : Prop :=
  ∃ s p o, den I A t.s = some s ∧ den I A t.p = some p ∧ den I A t.o = some o ∧
    I.IP p ∧ I.IEXT p s o

/-- I(G) = true: some blank-node assignment into IR makes every triple true. -/
def sat (I : Interp) (G : List Triple) : Prop :=
  ∃ A : Nat → I.U, (∀ n, I.IR (A n)) ∧ ∀ t ∈ G, holds I A t

/-- XML 1.0 Char production (the L2V of xsd:string is defined exactly on such strings). -/
def xmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 13 || (0x20 ≤ n && n ≤ 0xD7FF) ||
  (0xE000 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0x10FFFF)

def xmlValid (s : String) : Bool := s.toList.all xmlChar

/-- US-ASCII lower-casing of a language tag (Section 7.1). -/
def lowerTag (t : String) : String := t.map Char.toLower

/-- RDF interpretation recognizing D = {rdf:langString, xsd:string} (Sections 7.1, 8).
    `strVal s` is the string value s, `langVal s t` the pair <s,t>. -/
structure RdfInterp extends Interp where
  strVal : String → U
  langVal : String → String → U
  /-- D-interpretation, xsd:string: IL("sss"^^xsd:string) = L2V(sss), undefined if ill-typed. -/
  il_str : ∀ s, IL (lit s xsdString) = if xmlValid s then some (strVal s) else none
  /-- D-interpretation, rdf:langString: IL(E) = <sss, ttt lower-cased>. -/
  il_lang : ∀ s t, IL (lang s t) = some (langVal s (lowerTag t))
  /-- x ∈ IP iff <x, I(rdf:Property)> ∈ IEXT(I(rdf:type)). -/
  ip_iff : ∀ x, IP x ↔ IEXT (IS type) x (IS Property)
  /-- value-space condition for xsd:string (value space = valid strings). -/
  vs_str : ∀ x, IEXT (IS type) x (IS xsdString) ↔ ∃ s, xmlValid s = true ∧ x = strVal s
  /-- value-space condition for rdf:langString (pairs; tags lower case, RDF Concepts 3.3). -/
  vs_lang : ∀ x, IEXT (IS type) x (IS langString) ↔ ∃ s t, x = langVal s (lowerTag t)
  /-- RDF axioms (ground). -/
  ax : ∀ a ∈ rdfAxV, IP (IS a.2.1) ∧ IEXT (IS a.2.1) (IS a.1) (IS a.2.2)
  axCmp : ∀ n, 1 ≤ n → ∀ a ∈ rdfAxCmpV n, IP (IS a.2.1) ∧ IEXT (IS a.2.1) (IS a.1) (IS a.2.2)

/-- A *weakening* of RDFS interpretation (Section 9): only the conditions used below.
    Every RDFS interpretation recognizing D11 satisfies all fields, so entailment over
    this class implies RDFS entailment. -/
structure RdfsInterpW extends RdfInterp where
  /-- ICEXT(I(rdfs:Resource)) = IR (the ⊇ half). -/
  res_all : ∀ x, IR x → IEXT (IS type) x (IS Resource)
  /-- RDFS axiomatic triples for rdf:_n. -/
  axRdfsCmp : ∀ n, 1 ≤ n → ∀ a ∈ rdfsAxCmpV n,
    IP (IS a.2.1) ∧ IEXT (IS a.2.1) (IS a.1) (IS a.2.2)
  /-- x ∈ ICEXT(I(rdfs:ContainerMembershipProperty)) ⇒ <x, I(rdfs:member)> ∈ IEXT(I(rdfs:subPropertyOf)). -/
  cmp_sub : ∀ x, IEXT (IS type) x (IS CMP) → IEXT (IS subPropertyOf) x (IS member)
  /-- <x,y> ∈ IEXT(I(rdfs:subPropertyOf)) ⇒ x,y ∈ IP and IEXT(x) ⊆ IEXT(y). -/
  sub_prop : ∀ x y, IEXT (IS subPropertyOf) x y → IP x ∧ IP y ∧ ∀ u v, IEXT x u v → IEXT y u v

def SimpleEntails (S E : List Triple) : Prop := ∀ I : Interp, sat I S → sat I E
def RdfEntails (S E : List Triple) : Prop := ∀ I : RdfInterp, sat I.toInterp S → sat I.toInterp E
def RdfsEntailsW (S E : List Triple) : Prop :=
  ∀ I : RdfsInterpW, sat I.toInterp S → sat I.toInterp E
def RdfConsistent (S : List Triple) : Prop := ∃ I : RdfInterp, sat I.toInterp S

/-! ## Small helper lemmas -/

theorem ip_type (I : RdfInterp) : I.IP (I.IS type) :=
  (I.ax (type, type, Property) (by simp [rdfAxV])).1

theorem ir_of_IS (I : RdfInterp) (v : V) : I.IR (I.IS v) := by
  rcases I.IS_dom v with h | h
  · exact h
  · exact (I.ext_dom _ _ _ ((I.ip_iff _).1 h)).1

/-- An assignment into IR always exists. -/
noncomputable def someA (I : Interp) : Nat → I.U := fun _ => Classical.choose I.ne
theorem someA_ir (I : Interp) : ∀ n, I.IR (someA I n) := fun _ => Classical.choose_spec I.ne

/-! ## A concrete RDF interpretation (used for consistency and countermodels) -/

inductive Val where
  | nm (v : V)
  | str (s : String)
  | lng (s t : String)
  | unk (l : Term)
  deriving DecidableEq

/-- Values of ground terms: IRIs denote themselves, xsd:string literals their string,
    language-tagged strings their pair, other literals (unrecognized datatype) a fresh
    object. -/
def valOf : Term → Option Val
  | iri v => some (Val.nm v)
  | bnode _ => none
  | lit s d => if d = xsdString then (if xmlValid s then some (Val.str s) else none)
               else some (Val.unk (lit s d))
  | lang s t => some (Val.lng s (lowerTag t))

def rdfPropV : List V := [type, subject, predicate, object, first, rest, value]

def IPm (base : List Triple) (x : Val) : Prop :=
  (∃ v ∈ rdfPropV, x = Val.nm v) ∨ (∃ n, 1 ≤ n ∧ x = Val.nm (cmp n)) ∨
  (∃ t ∈ base, valOf t.p = some x)

def IEXTm (base : List Triple) (p x y : Val) : Prop :=
  (p = Val.nm type ∧
    ((y = Val.nm Property ∧ IPm base x) ∨
     (y = Val.nm xsdString ∧ ∃ s, xmlValid s = true ∧ x = Val.str s) ∨
     (y = Val.nm langString ∧ ∃ s t, x = Val.lng s (lowerTag t)) ∨
     (x = Val.nm nil ∧ y = Val.nm RList))) ∨
  (∃ t ∈ base, valOf t.s = some x ∧ valOf t.p = some p ∧ valOf t.o = some y)

/-- The model, for a ground base graph that never uses rdf:type as predicate. -/
def rdfModel (base : List Triple) (hb : ∀ t ∈ base, valOf t.p ≠ some (Val.nm type)) :
    RdfInterp where
  U := Val
  IR := fun _ => True
  IP := IPm base
  IEXT := IEXTm base
  IS := Val.nm
  IL := valOf
  ne := ⟨Val.nm type, trivial⟩
  ext_dom := fun _ _ _ _ => ⟨trivial, trivial⟩
  IS_dom := fun _ => Or.inl trivial
  IL_dom := fun _ _ _ => trivial
  strVal := Val.str
  langVal := Val.lng
  il_str := by intro s; simp [valOf]
  il_lang := by intro s t; simp [valOf]
  ip_iff := by
    intro x
    constructor
    · intro h; exact Or.inl ⟨rfl, Or.inl ⟨rfl, h⟩⟩
    · intro h
      rcases h with ⟨_, h | h | h | h⟩ | ⟨t, ht, _, hp, _⟩
      · exact h.2
      · simp at h
      · simp at h
      · simp at h
      · exact absurd hp (hb t ht)
  vs_str := by
    intro x
    constructor
    · intro h
      rcases h with ⟨_, h | h | h | h⟩ | ⟨t, ht, _, hp, _⟩
      · simp at h
      · exact h.2
      · simp at h
      · simp at h
      · exact absurd hp (hb t ht)
    · intro h; exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, h⟩)⟩
  vs_lang := by
    intro x
    constructor
    · intro h
      rcases h with ⟨_, h | h | h | h⟩ | ⟨t, ht, _, hp, _⟩
      · simp at h
      · simp at h
      · exact h.2
      · simp at h
      · exact absurd hp (hb t ht)
    · intro h; exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  ax := by
    intro a ha
    simp only [rdfAxV, List.mem_cons, List.not_mem_nil] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    all_goals first
      | exact ⟨Or.inl ⟨type, by simp [rdfPropV], rfl⟩,
               Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨_, by simp [rdfPropV], rfl⟩⟩⟩⟩
      | exact ⟨Or.inl ⟨type, by simp [rdfPropV], rfl⟩,
               Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩
      | exact absurd h id
  axCmp := by
    intro n hn a ha
    simp only [rdfAxCmpV, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact ⟨Or.inl ⟨type, by simp [rdfPropV], rfl⟩,
           Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨n, hn, rfl⟩)⟩⟩⟩

/-- The base graph is true in its own model (base ground, all terms denote). -/
theorem rdfModel_sat (base : List Triple) (hb : ∀ t ∈ base, valOf t.p ≠ some (Val.nm type))
    (hg : ∀ t ∈ base, (valOf t.s).isSome ∧ (valOf t.p).isSome ∧ (valOf t.o).isSome ∧
      (∀ n, t.s ≠ bnode n) ∧ (∀ n, t.p ≠ bnode n) ∧ (∀ n, t.o ≠ bnode n)) :
    sat (rdfModel base hb).toInterp base := by
  refine ⟨fun _ => Val.nm type, fun _ => trivial, ?_⟩
  intro t ht
  obtain ⟨hs, hp, ho, bs, bp, bo⟩ := hg t ht
  have key : ∀ x : Term, (∀ n, x ≠ bnode n) →
      den (rdfModel base hb).toInterp (fun _ => Val.nm type) x = valOf x := by
    intro x hx
    cases x with
    | iri v => rfl
    | bnode n => exact absurd rfl (hx n)
    | lit s d => rfl
    | lang s t => rfl
  obtain ⟨vs, evs⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨vp, evp⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨vo, evo⟩ := Option.isSome_iff_exists.1 ho
  refine ⟨vs, vp, vo, by rw [key _ bs]; exact evs, by rw [key _ bp]; exact evp, by rw [key _ bo]; exact evo, ?_, ?_⟩
  · exact Or.inr (Or.inr ⟨t, ht, evp⟩)
  · exact Or.inr ⟨t, ht, evs, evp, evo⟩

/-! ## Example IRIs -/

abbrev exA : Term := iri (ex 1)
abbrev exP : Term := iri (ex 2)
abbrev exB : Term := iri (ex 3)
abbrev exZ : Term := iri (ex 99)

def isLitT : Term → Bool
  | lit _ _ => true
  | lang _ _ => true
  | _ => false

/-! ## RS-1: fresh IRI typed rdfs:Resource (RDF 1.1 Appendix A, RDFS) -/

def E1 : List Triple := [⟨exZ, iri type, iri Resource⟩]

/-- Every (weak) RDFS interpretation satisfies `ex:zzz rdf:type rdfs:Resource`, from
    the empty graph: so ∅ RDFS-entails E1 (as Section 9.2 states). -/
theorem rs1_empty_rdfs_entails : RdfsEntailsW [] E1 := by
  intro I _
  refine ⟨someA I.toInterp, someA_ir I.toInterp, ?_⟩
  intro t ht
  simp only [E1, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨_, _, _, rfl, rfl, rfl, ip_type I.toRdfInterp,
    I.res_all _ (ir_of_IS I.toRdfInterp (ex 99))⟩

def noZ (t : Triple) : Prop := t.s ≠ exZ ∧ t.p ≠ exZ ∧ t.o ≠ exZ

instance (t : Triple) : Decidable (noZ t) := by unfold noZ; infer_instance

theorem rs1_inv (r : Bool) (t : Triple) (h : RdfsCl r [] E1 t) : noZ t := by
  induction h with
  | ax ha =>
      have : ∀ a ∈ rdfAxV ++ rdfsAxV, noZ (toTr a) := by decide
      exact this _ ha
  | src ht => simp at ht
  | cmpE hn ha =>
      simp only [rdfAxCmpV, rdfsAxCmpV, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [noZ, toTr, tr]
  | cmp1 _ ha =>
      simp only [rdfAxCmpV, rdfsAxCmpV, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [noZ, toTr, tr]
  | grdfD1 _ _ hd ih =>
      simp only [D11, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact ⟨ih.2.2, by simp, by rcases hd with rfl | rfl <;> simp⟩
  | rdfD2 _ ih => exact ⟨ih.2.1, by simp, by simp⟩
  | rdfs1 hd =>
      simp only [D11, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [noZ]
  | rdfs2 _ _ ih1 ih2 => exact ⟨ih2.1, by simp, ih1.2.2⟩
  | rdfs3 _ _ ih1 ih2 => exact ⟨ih2.2.2, by simp, ih1.2.2⟩
  | rdfs4a _ ih => exact ⟨ih.1, by simp, by simp⟩
  | rdfs4b _ ih => exact ⟨ih.2.2, by simp, by simp⟩
  | rdfs5 _ _ ih1 ih2 => exact ⟨ih1.1, by simp, ih2.2.2⟩
  | rdfs6 _ ih => exact ⟨ih.1, by simp, ih.1⟩
  | rdfs7 _ _ ih1 ih2 => exact ⟨ih2.1, ih1.2.2, ih2.2.2⟩
  | rdfs8 _ ih => exact ⟨ih.1, by simp, by simp⟩
  | rdfs9 _ _ ih1 ih2 => exact ⟨ih2.1, by simp, ih1.2.2⟩
  | rdfs10 _ ih => exact ⟨ih.1, by simp, ih.1⟩
  | rdfs11 _ _ ih1 ih2 => exact ⟨ih1.1, by simp, ih2.2.2⟩
  | rdfs12 _ ih => exact ⟨ih.1, by simp, by simp⟩
  | rdfs13 _ ih => exact ⟨ih.1, by simp, by simp⟩

/-- The RDF 1.1 generalized RDFS closure of ∅ towards E1 has no instance of E1. -/
theorem rs1_closure_misses (r : Bool) : ¬ ClEntails (RdfsCl r [] E1) E1 := by
  rintro ⟨μ, hμ⟩
  have h := rs1_inv r _ (hμ ⟨exZ, iri type, iri Resource⟩ (by simp [E1]))
  exact h.1 rfl

/-- RS-1 headline: the Appendix A completeness statement fails for S = ∅, E = E1
    (∅ is RDFS-consistent; the entailment holds; the closure does not entail E1). -/
theorem rs1_completeness_fails (r : Bool) :
    RdfsEntailsW [] E1 ∧ ¬ ClEntails (RdfsCl r [] E1) E1 :=
  ⟨rs1_empty_rdfs_entails, rs1_closure_misses r⟩

/-! ## RS-2: `_:x rdf:type xsd:string` from the empty graph (RDF 1.1, RDF) -/

def E2 : List Triple := [⟨bnode 0, iri type, iri xsdString⟩]

theorem rs2_empty_rdf_entails : RdfEntails [] E2 := by
  intro I _
  have hv : xmlValid "" = true := by decide
  have hIR : I.IR (I.strVal "") := I.IL_dom (lit "" xsdString) _ (by rw [I.il_str]; simp [hv])
  refine ⟨fun _ => I.strVal "", fun _ => hIR, ?_⟩
  intro t ht
  simp only [E2, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨_, _, _, rfl, rfl, rfl, ip_type I, (I.vs_str _).2 ⟨"", hv, rfl⟩⟩

theorem rs2_empty_consistent : RdfConsistent [] :=
  ⟨rdfModel [] (by simp), rdfModel_sat [] _ (by simp)⟩

theorem rs2_inv (r : Bool) (t : Triple) (h : RdfCl false r [] E2 t) :
    t.o = iri Property ∨ t.o = iri RList := by
  induction h with
  | ax ha =>
      simp [rdfAxV] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [toTr, tr]
  | src ht => simp at ht
  | cmpE _ ha | cmp1 _ ha =>
      simp only [rdfAxCmpV, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; simp [toTr, tr]
  | grdfD1 _ hl _ ih =>
      rcases ih with h | h <;> simp only at h <;> subst h <;> simp [litDT] at hl
  | rdfD2 _ _ => simp
  | rdfD1a h => simp at h
  | grdfD1any h => simp at h
  | grdfD1E h => simp at h

theorem rs2_closure_misses (r : Bool) : ¬ ClEntails (RdfCl false r [] E2) E2 := by
  rintro ⟨μ, hμ⟩
  have h := rs2_inv r _ (hμ ⟨bnode 0, iri type, iri xsdString⟩ (by simp [E2]))
  simp [instT, inst] at h

/-- RS-2 headline: ∅ is RDF-consistent, RDF-entails E2, but its RDF 1.1 closure
    towards E2 does not entail E2. -/
theorem rs2_completeness_fails (r : Bool) :
    RdfConsistent [] ∧ RdfEntails [] E2 ∧ ¬ ClEntails (RdfCl false r [] E2) E2 :=
  ⟨rs2_empty_consistent, rs2_empty_rdf_entails, rs2_closure_misses r⟩

/-! ## RS-3: container membership IRIs occurring only in S -/

/-- RDF case: S3 = { ex:a ex:p rdf:_5 }, E3 = { ex:a ex:p _:x . _:x rdf:type rdf:Property }. -/
def S3 : List Triple := [⟨exA, exP, iri (cmp 5)⟩]
def E3 : List Triple := [⟨exA, exP, bnode 0⟩, ⟨bnode 0, iri type, iri Property⟩]

theorem rs3_rdf_entails : RdfEntails S3 E3 := by
  intro I ⟨A, hA, hS⟩
  obtain ⟨s, p, o, hs, hp, ho, hIP, hE⟩ := hS ⟨exA, exP, iri (cmp 5)⟩ (by simp [S3])
  simp only [den] at hs hp ho
  cases hs; cases hp; cases ho
  have hax := I.axCmp 5 (by decide) (cmp 5, type, Property) (by simp [rdfAxCmpV])
  refine ⟨fun _ => I.IS (cmp 5), fun _ => (I.ext_dom _ _ _ hE).2, ?_⟩
  intro t ht
  simp only [E3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨_, _, _, rfl, rfl, rfl, hIP, hE⟩
  · exact ⟨_, _, _, rfl, rfl, rfl, hax.1, hax.2⟩

theorem rs3_consistent : RdfConsistent S3 := by
  refine ⟨rdfModel S3 (by simp [S3, valOf]), rdfModel_sat S3 _ ?_⟩
  simp [S3, valOf]

theorem rs3_noCmpE3 : ¬ ∃ n, cmpIn E3 n := by
  rintro ⟨n, _, t, ht, h⟩
  simp only [E3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> simp [occ] at h

def Inv3 (t : Triple) : Prop :=
  t.s ≠ iri (cmp 5) ∧ t.p ≠ iri (cmp 5) ∧
  isLitT t.o = false ∧ (t.s = exA → t.p = exP → t.o = iri (cmp 5)) ∧
  isLitT t.s = false ∧ isLitT t.p = false

theorem litDT_none_of (r : Bool) (x : Term) (h : isLitT x = false) : litDT r x = none := by
  cases x <;> simp_all [isLitT, litDT]

theorem rs3_inv (v12 r : Bool) (t : Triple) (h : RdfCl v12 r S3 E3 t) : Inv3 t := by
  induction h with
  | ax ha =>
      rename_i a
      have h1 : ∀ a ∈ rdfAxV12, Inv3 (toTr a) := by
        intro a ha
        simp only [rdfAxV12, rdfAxV, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Inv3, toTr, tr, isLitT]
      have h2 : ∀ a ∈ rdfAxV, a ∈ rdfAxV12 := fun a h => List.mem_cons_of_mem _ h
      cases v12 <;> simp at ha
      · exact h1 a (h2 a ha)
      · exact h1 a ha
  | src ht =>
      simp only [S3, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; simp [Inv3, isLitT]
  | cmpE hn _ => exact absurd ⟨_, hn⟩ rs3_noCmpE3
  | cmp1 _ ha =>
      simp only [rdfAxCmpV, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; simp [Inv3, toTr, tr, isLitT]
  | @grdfD1 x a l d _ hl _ ih =>
      have h3 : isLitT l = false := ih.2.2.1
      cases l <;> simp_all [litDT, isLitT]
  | rdfD2 _ ih => exact ⟨ih.2.1, by simp, rfl, by intro _ h; simp at h, ih.2.2.2.2.2, rfl⟩
  | rdfD1a _ _ => simp [Inv3, isLitT]
  | @grdfD1any x a y l d _ _ hlx hl _ ih =>
      rcases hlx with rfl | rfl
      · rw [litDT_none_of r _ ih.2.2.2.2.1] at hl; simp at hl
      · rw [litDT_none_of r _ ih.2.2.2.2.2] at hl; simp at hl
  | grdfD1E _ hE hlx hl _ =>
      simp only [E3, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with h | h <;> (simp only [Triple.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h) <;>
        rcases hlx with rfl | rfl | rfl <;> simp [litDT] at hl

theorem rs3_rdf_closure_misses (v12 r : Bool) : ¬ ClEntails (RdfCl v12 r S3 E3) E3 := by
  rintro ⟨μ, hμ⟩
  have h1 := rs3_inv v12 r _ (hμ ⟨exA, exP, bnode 0⟩ (by simp [E3]))
  have h2 := rs3_inv v12 r _ (hμ ⟨bnode 0, iri type, iri Property⟩ (by simp [E3]))
  have hx : μ 0 = iri (cmp 5) := h1.2.2.2.1 rfl rfl
  exact h2.1 hx

/-- RS-3 (RDF) headline: S3 is RDF-consistent and RDF-entails E3, but neither the
    RDF 1.1 closure (v12 = false) nor the RDF 1.2 CRD closure (v12 = true) of S3
    towards E3 entails E3, under either reading of GrdfD1. -/
theorem rs3_rdf_completeness_fails (v12 r : Bool) :
    RdfConsistent S3 ∧ RdfEntails S3 E3 ∧ ¬ ClEntails (RdfCl v12 r S3 E3) E3 :=
  ⟨rs3_consistent, rs3_rdf_entails, rs3_rdf_closure_misses v12 r⟩

/-- RDFS case: S3' = { ex:a rdf:_5 ex:b }, E3' = { ex:a rdfs:member ex:b }. -/
def S3' : List Triple := [⟨exA, iri (cmp 5), exB⟩]
def E3' : List Triple := [⟨exA, iri member, exB⟩]

theorem rs3_rdfs_entails : RdfsEntailsW S3' E3' := by
  intro I ⟨A, hA, hS⟩
  obtain ⟨s, p, o, hs, hp, ho, _, hE⟩ := hS ⟨exA, iri (cmp 5), exB⟩ (by simp [S3'])
  simp only [den] at hs hp ho
  cases hs; cases hp; cases ho
  have hax := I.axRdfsCmp 5 (by decide) (cmp 5, type, CMP) (by simp [rdfsAxCmpV])
  have hsub := I.sub_prop _ _ (I.cmp_sub _ hax.2)
  refine ⟨A, hA, ?_⟩
  intro t ht
  simp only [E3', List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨_, _, _, rfl, rfl, rfl, hsub.2.1, hsub.2.2 _ _ hE⟩

def isM (x : Term) : Prop := x = iri member ∨ x = iri (cmp 1)
def isK (x : Term) : Prop :=
  x = iri type ∨ x = iri subClassOf ∨ x = iri subPropertyOf ∨ x = iri domain ∨ x = iri range

instance (x : Term) : Decidable (isM x) := by unfold isM; infer_instance
instance (x : Term) : Decidable (isK x) := by unfold isK; infer_instance

/-- Invariant of the RDFS closure of S3' towards E3'. -/
def Inv3' (t : Triple) : Prop :=
  isLitT t.s = false ∧ isLitT t.p = false ∧ isLitT t.o = false ∧
  ¬ isM t.p ∧
  (t.p = iri subPropertyOf → isM t.o → isM t.s) ∧
  (t.p = iri subPropertyOf → isK t.o → t.s = t.o) ∧
  (t.p = iri type → t.o = iri CMP → isM t.s) ∧
  (t.p = iri subClassOf → t.o = iri CMP → t.s = iri CMP) ∧
  (t.p = iri domain → t.o ≠ iri CMP) ∧ (t.p = iri range → t.o ≠ iri CMP)

instance (t : Triple) : Decidable (Inv3' t) := by unfold Inv3'; infer_instance

theorem rs3_noCmpE3' : ¬ ∃ n, cmpIn E3' n := by
  rintro ⟨n, _, t, ht, h⟩
  simp only [E3', List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht; simp [occ] at h

theorem rs3_rdfs_inv (r : Bool) (t : Triple) (h : RdfsCl r S3' E3' t) : Inv3' t := by
  induction h with
  | ax ha =>
      have : ∀ a ∈ rdfAxV ++ rdfsAxV, Inv3' (toTr a) := by decide
      exact this _ ha
  | src ht =>
      simp only [S3', List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; decide
  | cmpE hn _ => exact absurd ⟨_, hn⟩ rs3_noCmpE3'
  | cmp1 _ ha =>
      have : ∀ a ∈ rdfAxCmpV 1 ++ rdfsAxCmpV 1, Inv3' (toTr a) := by decide
      exact this _ ha
  | grdfD1 _ hl _ ih =>
      rw [litDT_none_of r _ ih.2.2.1] at hl; simp at hl
  | rdfD2 _ ih =>
      obtain ⟨_, h2, _, h4, _⟩ := ih
      refine ⟨h2, rfl, rfl, by simp [isM], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [isK]
  | rdfs1 hd =>
      simp only [D11, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
  | rdfs2 _ _ ih1 ih2 =>
      obtain ⟨_, _, o1, _, _, _, _, _, d1, _⟩ := ih1
      obtain ⟨s2, _⟩ := ih2
      refine ⟨s2, rfl, o1, by simp [isM], by simp, by simp, ?_, by simp, by simp, by simp⟩
      intro _ hc; exact absurd hc (d1 rfl)
  | rdfs3 _ _ ih1 ih2 =>
      obtain ⟨_, _, o1, _, _, _, _, _, _, r1⟩ := ih1
      obtain ⟨_, _, o2, _⟩ := ih2
      refine ⟨o2, rfl, o1, by simp [isM], by simp, by simp, ?_, by simp, by simp, by simp⟩
      intro _ hc; exact absurd hc (r1 rfl)
  | rdfs4a _ ih =>
      exact ⟨ih.1, rfl, rfl, by simp [isM], by simp, by simp, by simp, by simp, by simp, by simp⟩
  | rdfs4b _ ih =>
      exact ⟨ih.2.2.1, rfl, rfl, by simp [isM], by simp, by simp, by simp, by simp, by simp,
        by simp⟩
  | rdfs5 _ _ ih1 ih2 =>
      obtain ⟨s1, _, _, _, m1, k1, _⟩ := ih1
      obtain ⟨_, _, o2, _, m2, k2, _⟩ := ih2
      refine ⟨s1, rfl, o2, by simp [isM], ?_, ?_, by simp, by simp, by simp, by simp⟩
      · intro _ hz; exact m1 rfl (m2 rfl hz)
      · intro _ hz
        have hy := k2 rfl hz
        simp only at hy
        subst hy
        exact k1 rfl hz
  | rdfs6 _ ih =>
      exact ⟨ih.1, rfl, ih.1, by simp [isM], fun _ h => h, fun _ _ => rfl, by simp, by simp,
        by simp, by simp⟩
  | @rdfs7 a b x y _ _ ih1 ih2 =>
      obtain ⟨_, _, o1, _, m1, k1, _⟩ := ih1
      by_cases hb : isK b
      · have hab : a = b := k1 rfl hb
        subst hab
        exact ih2
      · obtain ⟨s2, _, o2, n2, _⟩ := ih2
        have hbM : ¬ isM b := fun hm => n2 (m1 rfl hm)
        refine ⟨s2, o1, o2, hbM, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hp <;> subst hp <;>
          simp [isK] at hb
  | rdfs8 _ ih =>
      exact ⟨ih.1, rfl, rfl, by simp [isM], by simp, by simp, by simp, by simp, by simp, by simp⟩
  | rdfs9 _ _ ih1 ih2 =>
      obtain ⟨_, _, o1, _, _, _, _, c1, _⟩ := ih1
      obtain ⟨s2, _, _, _, _, _, t2, _⟩ := ih2
      refine ⟨s2, rfl, o1, by simp [isM], by simp, by simp, ?_, by simp, by simp, by simp⟩
      intro _ hc
      have hx := c1 rfl hc
      simp only at hx
      subst hx
      exact t2 rfl rfl
  | rdfs10 _ ih =>
      exact ⟨ih.1, rfl, ih.1, by simp [isM], by simp, by simp, by simp, fun _ h => h, by simp,
        by simp⟩
  | rdfs11 _ _ ih1 ih2 =>
      obtain ⟨s1, _, _, _, _, _, _, c1, _⟩ := ih1
      obtain ⟨_, _, o2, _, _, _, _, c2, _⟩ := ih2
      refine ⟨s1, rfl, o2, by simp [isM], by simp, by simp, by simp, ?_, by simp, by simp⟩
      intro _ hc
      have hy := c2 rfl hc
      simp only at hy
      subst hy
      exact c1 rfl rfl
  | rdfs12 _ ih =>
      obtain ⟨s1, _, _, _, _, _, t1, _⟩ := ih
      exact ⟨s1, rfl, rfl, by simp [isM], fun _ _ => t1 rfl rfl, by simp [isK], by simp,
        by simp, by simp, by simp⟩
  | rdfs13 _ ih =>
      exact ⟨ih.1, rfl, rfl, by simp [isM], by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem rs3_rdfs_closure_misses (r : Bool) : ¬ ClEntails (RdfsCl r S3' E3') E3' := by
  rintro ⟨μ, hμ⟩
  have h := rs3_rdfs_inv r _ (hμ ⟨exA, iri member, exB⟩ (by simp [E3']))
  exact h.2.2.2.1 (Or.inl rfl)

/-- RS-3 (RDFS) headline: S3' RDFS-entails E3' but the RDF 1.1 RDFS closure of S3'
    towards E3' does not entail E3'.  (RDFS-consistency: `rs3_rdfs_completeness_fails_full`.) -/
theorem rs3_rdfs_completeness_fails (r : Bool) :
    RdfsEntailsW S3' E3' ∧ ¬ ClEntails (RdfsCl r S3' E3') E3' :=
  ⟨rs3_rdfs_entails, rs3_rdfs_closure_misses r⟩

/-! ## RS-4: language-tagged strings and GrdfD1 -/

def S4 : List Triple := [⟨exA, exP, lang "chat" "fr"⟩]
def E4 : List Triple := [⟨exA, exP, bnode 0⟩, ⟨bnode 0, iri type, iri langString⟩]

theorem rs4_rdf_entails : RdfEntails S4 E4 := by
  intro I ⟨A, _, hS⟩
  obtain ⟨s, p, o, hs, hp, ho, hIP, hE⟩ := hS ⟨exA, exP, lang "chat" "fr"⟩ (by simp [S4])
  simp only [den] at hs hp ho
  cases hs; cases hp
  rw [I.il_lang] at ho
  cases ho
  refine ⟨fun _ => I.langVal "chat" (lowerTag "fr"), fun _ => (I.ext_dom _ _ _ hE).2, ?_⟩
  intro t ht
  simp only [E4, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨_, _, _, rfl, rfl, rfl, hIP, hE⟩
  · exact ⟨_, _, _, rfl, rfl, rfl, ip_type I, (I.vs_lang _).2 ⟨_, _, rfl⟩⟩

theorem rs4_consistent : RdfConsistent S4 := by
  refine ⟨rdfModel S4 (by simp [S4, valOf]), rdfModel_sat S4 _ ?_⟩
  simp [S4, valOf]

/-- Invariant under the literal reading (`r = false`): objects typed rdf:langString
    only ever have blank-node subjects (from rdfD1a, RDF 1.2), and no typed literal
    occurs in object position. -/
def Inv4 (t : Triple) : Prop :=
  (t.o = iri langString → ∃ n, t.s = bnode n) ∧ litDT false t.o = none ∧
  (t.s = exA → t.p = exP → t.o = lang "chat" "fr") ∧
  litDT false t.s = none ∧ litDT false t.p = none

theorem rs4_inv (v12 : Bool) (t : Triple) (h : RdfCl v12 false S4 E4 t) : Inv4 t := by
  induction h with
  | ax ha =>
      rename_i a
      have h1 : ∀ a ∈ rdfAxV12, Inv4 (toTr a) := by
        intro a ha
        simp only [rdfAxV12, rdfAxV, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Inv4, toTr, tr, litDT]
      cases v12 <;> simp at ha
      · exact h1 a (List.mem_cons_of_mem _ ha)
      · exact h1 a ha
  | src ht =>
      simp only [S4, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht; simp [Inv4, litDT]
  | cmpE hn _ =>
      obtain ⟨_, t, ht, h⟩ := hn
      simp only [E4, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp [occ] at h
  | cmp1 _ ha =>
      simp only [rdfAxCmpV, List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha; simp [Inv4, toTr, tr, litDT]
  | grdfD1 _ hl _ ih => rw [ih.2.1] at hl; simp at hl
  | rdfD2 _ ih =>
      exact ⟨by simp, by simp [litDT], by intro _ h; simp at h, ih.2.2.2.2, by simp [litDT]⟩
  | rdfD1a _ _ => simp [Inv4, litDT]
  | @grdfD1any x a y l d _ _ hlx hl _ ih =>
      rcases hlx with rfl | rfl
      · rw [ih.2.2.2.1] at hl; simp at hl
      · rw [ih.2.2.2.2] at hl; simp at hl
  | grdfD1E _ hE hlx hl _ =>
      simp only [E4, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with h | h <;> (simp only [Triple.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h) <;>
        rcases hlx with rfl | rfl | rfl <;> simp [litDT] at hl

theorem rs4_closure_misses (v12 : Bool) : ¬ ClEntails (RdfCl v12 false S4 E4) E4 := by
  rintro ⟨μ, hμ⟩
  have h1 := rs4_inv v12 _ (hμ ⟨exA, exP, bnode 0⟩ (by simp [E4]))
  have h2 := rs4_inv v12 _ (hμ ⟨bnode 0, iri type, iri langString⟩ (by simp [E4]))
  have hx : μ 0 = lang "chat" "fr" := h1.2.2.1 rfl rfl
  obtain ⟨n, hn⟩ := h2.1 rfl
  simp [instT, inst, hx] at hn

/-- Under the other reading (GrdfD1 also fires on language-tagged strings) the RDF 1.1
    closure does entail E4: the two readings give different answers. -/
theorem rs4_closure_entails_other_reading : ClEntails (RdfCl false true S4 E4) E4 := by
  have h0 : RdfCl false true S4 E4 ⟨exA, exP, lang "chat" "fr"⟩ := RdfCl.src (by simp [S4])
  refine ⟨fun _ => lang "chat" "fr", ?_⟩
  intro t ht
  simp only [E4, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact RdfCl.grdfD1 h0 (by simp [litDT, inst]) (by simp [D11])

/-- RS-4 headline. -/
theorem rs4_readings_diverge (v12 : Bool) :
    RdfConsistent S4 ∧ RdfEntails S4 E4 ∧ ¬ ClEntails (RdfCl v12 false S4 E4) E4 ∧
    ClEntails (RdfCl false true S4 E4) E4 :=
  ⟨rs4_consistent, rs4_rdf_entails, rs4_closure_misses v12, rs4_closure_entails_other_reading⟩

/-! ## RS-5: reversed monotonicity statements (Sections 7.2 and 9.2) -/

/-- Tiny fragment of the xsd:decimal lexical-to-value map: unsigned "digits" or
    "digits.digits", value n/10^k normalised by stripping trailing fractional zeros.
    Returns `none` on every other string (no constraint is imposed there). -/
def digitVal (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

def stripZeros : Nat → Nat → Nat → Nat × Nat
  | 0, n, k => (n, k)
  | fuel + 1, n, k => if k > 0 ∧ n % 10 = 0 then stripZeros fuel (n / 10) (k - 1) else (n, k)

def parseDec (s : String) : Option (Nat × Nat) :=
  let cs := s.toList
  match cs.span (· ≠ '.') with
  | (ip, []) => (digitVal ip).map fun n => (n, 0)
  | (ip, _ :: fp) =>
      match digitVal ip, digitVal fp with
      | some a, some b => some (stripZeros fp.length (a * 10 ^ fp.length + b) fp.length)
      | _, _ => none

/-- D-interpretation for D = {xsd:decimal} (only the decimal literal condition). -/
structure DecInterp extends Interp where
  decVal : Nat × Nat → U
  il_dec : ∀ s v, parseDec s = some v → IL (lit s xsdDecimal) = some (decVal v)

def DecEntails (S E : List Triple) : Prop := ∀ I : DecInterp, sat I.toInterp S → sat I.toInterp E

def S5 : List Triple := [⟨exA, exP, lit "25.0" xsdDecimal⟩]
def G5 : List Triple := [⟨exA, exP, lit "25" xsdDecimal⟩]

theorem rs5_dec_entails : DecEntails S5 G5 := by
  intro I ⟨A, hA, hS⟩
  obtain ⟨s, p, o, hs, hp, ho, hIP, hE⟩ := hS ⟨exA, exP, lit "25.0" xsdDecimal⟩ (by simp [S5])
  have h1 : parseDec "25.0" = some (25, 0) := by decide
  have h2 : parseDec "25" = some (25, 0) := by decide
  refine ⟨A, hA, ?_⟩
  intro t ht
  simp only [G5, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  refine ⟨s, p, o, hs, hp, ?_, hIP, hE⟩
  simp only [den] at ho ⊢
  rw [I.il_dec _ _ h1] at ho
  rw [I.il_dec _ _ h2, ho]

/-- Herbrand-style simple interpretation of S5. -/
def herb5 : Interp where
  U := Term
  IR := fun _ => True
  IP := fun _ => True
  IEXT := fun p x y => (⟨x, p, y⟩ : Triple) ∈ S5
  IS := iri
  IL := some
  ne := ⟨exA, trivial⟩
  ext_dom := fun _ _ _ _ => ⟨trivial, trivial⟩
  IS_dom := fun _ => Or.inl trivial
  IL_dom := fun _ _ _ => trivial

theorem rs5_not_simple : ¬ SimpleEntails S5 G5 := by
  intro h
  have hs : sat herb5 S5 := by
    refine ⟨fun n => bnode n, fun _ => trivial, ?_⟩
    intro t ht
    simp only [S5, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact ⟨_, _, _, rfl, rfl, rfl, trivial, by simp [herb5, S5]⟩
  obtain ⟨A, _, hG⟩ := h herb5 hs
  obtain ⟨s, p, o, hs', hp', ho', _, hE⟩ := hG ⟨exA, exP, lit "25" xsdDecimal⟩ (by simp [G5])
  simp only [den, herb5] at hs' hp' ho'
  cases hs'; cases hp'; cases ho'
  simp [herb5, S5] at hE

/-- RS-5a headline (Section 7.2): with D = {xsd:decimal}, S5 D-entails G5 but does not
    simply entail it, refuting both "if D ⊂ E and S E-entails G then S must D-entail G"
    (take D = {}, E = {xsd:decimal}) and "if S D-entails G then S simply entails G". -/
theorem rs5_dentails_not_simple : DecEntails S5 G5 ∧ ¬ SimpleEntails S5 G5 :=
  ⟨rs5_dec_entails, rs5_not_simple⟩

def E5 : List Triple := [⟨exA, iri type, iri Resource⟩]

theorem rs5_not_rdf : ¬ RdfEntails [] E5 := by
  intro h
  obtain ⟨A, _, hG⟩ := h (rdfModel [] (by simp)) (rdfModel_sat [] _ (by simp))
  obtain ⟨s, p, o, hs, hp, ho, _, hE⟩ := hG ⟨exA, iri type, iri Resource⟩ (by simp [E5])
  simp only [den] at hs hp ho
  cases hs; cases hp; cases ho
  rcases hE with ⟨_, h | h | h | h⟩ | ⟨t, ht, _⟩
  · simp [rdfModel] at h
  · simp [rdfModel] at h
  · simp [rdfModel] at h
  · simp [rdfModel] at h
  · simp at ht

/-- RS-5b headline (Section 9.2): ∅ RDFS-entails `ex:a rdf:type rdfs:Resource` but does
    not RDF-entail it, refuting "if S RDFS entails E then S also RDF entails E". -/
theorem rs5_rdfs_not_rdf : RdfsEntailsW [] E5 ∧ ¬ RdfEntails [] E5 := by
  refine ⟨?_, rs5_not_rdf⟩
  intro I _
  refine ⟨someA I.toInterp, someA_ir I.toInterp, ?_⟩
  intro t ht
  simp only [E5, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨_, _, _, rfl, rfl, rfl, ip_type I.toRdfInterp,
    I.res_all _ (ir_of_IS I.toRdfInterp (ex 1))⟩

/-! ## Full RDFS interpretations and RDFS-consistency (closes the RS-1 / RS-3 gap) -/

/-- RDFS interpretation recognizing D11 (Section 9): a transcription of every RDFS
    semantic condition on top of `RdfInterp`.  ICEXT(y) is `IEXT (IS type) · y`.
    The conditions ICEXT(I(rdf:langString)) = {I(E)} and ICEXT(I(xsd:string)) = value
    space are the fields `vs_lang`, `vs_str` of `RdfInterp`.  Gap as for `RdfInterp`:
    datatypes are abstract elements.  Where a condition mentions IEXT(x) we require it
    for x ∈ IP, as IEXT is only defined on IP. -/
structure RdfsInterpS extends RdfInterp where
  res_all : ∀ x, IR x → IEXT (IS type) x (IS Resource)
  dt : ∀ d ∈ D11, IEXT (IS type) (IS d) (IS Datatype)
  dom : ∀ x y u v, IEXT (IS domain) x y → IP x → IEXT x u v → IEXT (IS type) u y
  rng : ∀ x y u v, IEXT (IS range) x y → IP x → IEXT x u v → IEXT (IS type) v y
  sp_refl : ∀ x, IP x → IEXT (IS subPropertyOf) x x
  sp_trans : ∀ x y z, IP x → IP y → IP z → IEXT (IS subPropertyOf) x y →
    IEXT (IS subPropertyOf) y z → IEXT (IS subPropertyOf) x z
  sub_prop : ∀ x y, IEXT (IS subPropertyOf) x y → IP x ∧ IP y ∧ ∀ u v, IEXT x u v → IEXT y u v
  class_res : ∀ x, IEXT (IS type) x (IS Class) → IEXT (IS subClassOf) x (IS Resource)
  sc_refl : ∀ x, IEXT (IS type) x (IS Class) → IEXT (IS subClassOf) x x
  sc_trans : ∀ x y z, IEXT (IS type) x (IS Class) → IEXT (IS type) y (IS Class) →
    IEXT (IS type) z (IS Class) → IEXT (IS subClassOf) x y → IEXT (IS subClassOf) y z →
    IEXT (IS subClassOf) x z
  sc_sub : ∀ x y, IEXT (IS subClassOf) x y → IEXT (IS type) x (IS Class) ∧
    IEXT (IS type) y (IS Class) ∧ ∀ u, IEXT (IS type) u x → IEXT (IS type) u y
  cmp_sub : ∀ x, IEXT (IS type) x (IS CMP) → IEXT (IS subPropertyOf) x (IS member)
  dt_lit : ∀ x, IEXT (IS type) x (IS Datatype) → IEXT (IS subClassOf) x (IS Literal)
  axRdfs : ∀ a ∈ rdfsAxV, IP (IS a.2.1) ∧ IEXT (IS a.2.1) (IS a.1) (IS a.2.2)
  axRdfsCmp : ∀ n, 1 ≤ n → ∀ a ∈ rdfsAxCmpV n,
    IP (IS a.2.1) ∧ IEXT (IS a.2.1) (IS a.1) (IS a.2.2)

/-- Every full RDFS interpretation is a weak one, so `RdfsEntailsW` implies RDFS entailment. -/
def RdfsInterpS.toW (I : RdfsInterpS) : RdfsInterpW :=
  { I.toRdfInterp with
    res_all := I.res_all, axRdfsCmp := I.axRdfsCmp, cmp_sub := I.cmp_sub, sub_prop := I.sub_prop }

def RdfsEntails (S E : List Triple) : Prop := ∀ I : RdfsInterpS, sat I.toInterp S → sat I.toInterp E
def RdfsConsistent (S : List Triple) : Prop := ∃ I : RdfsInterpS, sat I.toInterp S

theorem rdfsW_imp (S E : List Triple) (h : RdfsEntailsW S E) : RdfsEntails S E :=
  fun I hs => h I.toW hs

/-- The model: every non-datatype class has the whole universe as extension, every
    property other than the five RDFS-structural ones relates everything. -/
def special (y : Val) : Prop := y = Val.nm xsdString ∨ y = Val.nm langString
def fullP (y : Val) : Prop :=
  y ≠ Val.nm type ∧ y ≠ Val.nm domain ∧ y ≠ Val.nm range ∧ y ≠ Val.nm subClassOf ∧
  y ≠ Val.nm subPropertyOf
def typeRel (x y : Val) : Prop :=
  (y = Val.nm xsdString → ∃ s, xmlValid s = true ∧ x = Val.str s) ∧
  (y = Val.nm langString → ∃ s t, x = Val.lng s (lowerTag t))

def IEXTr (p x y : Val) : Prop :=
  if p = Val.nm type then typeRel x y
  else if p = Val.nm domain then ¬ special y
  else if p = Val.nm range then ¬ special y
  else if p = Val.nm subClassOf then x = y ∨ ¬ special y
  else if p = Val.nm subPropertyOf then x = y ∨ fullP y
  else True

theorem typeRel_ns (x y : Val) (h : ¬ special y) : typeRel x y :=
  ⟨fun e => absurd (Or.inl e) h, fun e => absurd (Or.inr e) h⟩

theorem IEXTr_type (x y : Val) : IEXTr (Val.nm type) x y = typeRel x y := by simp [IEXTr]
theorem IEXTr_dom (x y : Val) : IEXTr (Val.nm domain) x y = ¬ special y := by simp [IEXTr]
theorem IEXTr_rng (x y : Val) : IEXTr (Val.nm range) x y = ¬ special y := by simp [IEXTr]
theorem IEXTr_sc (x y : Val) : IEXTr (Val.nm subClassOf) x y = (x = y ∨ ¬ special y) := by
  simp [IEXTr]
theorem IEXTr_sp (x y : Val) : IEXTr (Val.nm subPropertyOf) x y = (x = y ∨ fullP y) := by
  simp [IEXTr]
theorem IEXTr_full (p x y : Val) (h : fullP p) : IEXTr p x y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp [IEXTr, h1, h2, h3, h4, h5]

/-- Decidable check that a ground axiom (s, p, o) is true in the model. -/
def axOk (a : V × V × V) : Bool :=
  let o := a.2.2
  let p := a.2.1
  let ns := !(decide (o = xsdString) || decide (o = langString))
  (decide (p = type) && ns) || (decide (p = domain) && ns) || (decide (p = range) && ns) ||
  (decide (p = subClassOf) && ns) ||
  (decide (p = subPropertyOf) && decide (o ≠ type) && decide (o ≠ domain) &&
    decide (o ≠ range) && decide (o ≠ subClassOf) && decide (o ≠ subPropertyOf))

theorem axOk_sound (a : V × V × V) (h : axOk a = true) :
    IEXTr (Val.nm a.2.1) (Val.nm a.1) (Val.nm a.2.2) := by
  obtain ⟨s, p, o⟩ := a
  have hns : (!(decide (o = xsdString) || decide (o = langString))) = true →
      ¬ special (Val.nm o) := by
    intro h hs; rcases hs with hs | hs <;> simp_all
  simp only [axOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  · rw [IEXTr_type]; exact typeRel_ns _ _ (hns h)
  · rw [IEXTr_dom]; exact hns h
  · rw [IEXTr_rng]; exact hns h
  · rw [IEXTr_sc]; exact Or.inr (hns h)
  · rw [IEXTr_sp]; exact Or.inr ⟨by simpa using h1, by simpa using h2, by simpa using h3,
      by simpa using h4, by simpa using h5⟩

/-- A genuine RDFS interpretation (all fields of `RdfsInterpS`). -/
def rdfsModel : RdfsInterpS where
  U := Val
  IR := fun _ => True
  IP := fun _ => True
  IEXT := IEXTr
  IS := Val.nm
  IL := valOf
  ne := ⟨Val.nm type, trivial⟩
  ext_dom := fun _ _ _ _ => ⟨trivial, trivial⟩
  IS_dom := fun _ => Or.inl trivial
  IL_dom := fun _ _ _ => trivial
  strVal := Val.str
  langVal := Val.lng
  il_str := by intro s; simp [valOf]
  il_lang := by intro s t; simp [valOf]
  ip_iff := by
    intro x; simp only [true_iff]; rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special])
  vs_str := by
    intro x; rw [IEXTr_type]
    constructor
    · intro h; exact h.1 rfl
    · intro h; exact ⟨fun _ => h, fun e => by simp at e⟩
  vs_lang := by
    intro x; rw [IEXTr_type]
    constructor
    · intro h; exact h.2 rfl
    · intro h; exact ⟨fun e => by simp at e, fun _ => h⟩
  ax := by
    intro a ha
    exact ⟨trivial, axOk_sound a (by revert a; decide)⟩
  axCmp := by
    intro n _ a ha
    simp only [rdfAxCmpV, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact ⟨trivial, by rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special])⟩
  res_all := by intro x _; rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special])
  dt := by intro d _; rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special])
  dom := by
    intro x y u v h _ _; rw [IEXTr_dom] at h; rw [IEXTr_type]; exact typeRel_ns _ _ h
  rng := by
    intro x y u v h _ _; rw [IEXTr_rng] at h; rw [IEXTr_type]; exact typeRel_ns _ _ h
  sp_refl := by intro x _; rw [IEXTr_sp]; exact Or.inl rfl
  sp_trans := by
    intro x y z _ _ _ h1 h2
    rw [IEXTr_sp] at h1 h2 ⊢
    rcases h2 with rfl | h2
    · exact h1
    · exact Or.inr h2
  sub_prop := by
    intro x y h
    rw [IEXTr_sp] at h
    refine ⟨trivial, trivial, ?_⟩
    rcases h with rfl | h
    · exact fun _ _ h => h
    · exact fun u v _ => IEXTr_full y u v h
  class_res := by intro x _; rw [IEXTr_sc]; exact Or.inr (by simp [special])
  sc_refl := by intro x _; rw [IEXTr_sc]; exact Or.inl rfl
  sc_trans := by
    intro x y z _ _ _ h1 h2
    rw [IEXTr_sc] at h1 h2 ⊢
    rcases h2 with rfl | h2
    · exact h1
    · exact Or.inr h2
  sc_sub := by
    intro x y h
    rw [IEXTr_sc] at h
    refine ⟨by rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special]),
      by rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special]), ?_⟩
    rcases h with rfl | h
    · exact fun _ h => h
    · intro u _; rw [IEXTr_type]; exact typeRel_ns _ _ h
  cmp_sub := by
    intro x _; rw [IEXTr_sp]; exact Or.inr (by simp [fullP])
  dt_lit := by intro x _; rw [IEXTr_sc]; exact Or.inr (by simp [special])
  axRdfs := by
    intro a ha
    exact ⟨trivial, axOk_sound a (by revert a; decide)⟩
  axRdfsCmp := by
    intro n _ a ha
    simp only [rdfsAxCmpV, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨trivial, by rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special])⟩
    · exact ⟨trivial, by rw [IEXTr_dom]; simp [special]⟩
    · exact ⟨trivial, by rw [IEXTr_rng]; simp [special]⟩

theorem rs1_premise_rdfs_consistent : RdfsConsistent [] :=
  ⟨rdfsModel, fun _ => Val.nm type, fun _ => trivial, by simp⟩

theorem rs3_premise_rdfs_consistent : RdfsConsistent S3' := by
  refine ⟨rdfsModel, fun _ => Val.nm type, fun _ => trivial, ?_⟩
  intro t ht
  simp only [S3', List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact ⟨_, _, _, rfl, rfl, rfl, trivial,
    IEXTr_full (Val.nm (cmp 5)) (Val.nm (ex 1)) (Val.nm (ex 3)) (by simp [fullP])⟩

/-- RS-1, full form: the premise is RDFS-consistent, the entailment holds in every RDFS
    interpretation, and the RDF 1.1 closure misses it. -/
theorem rs1_completeness_fails_full (r : Bool) :
    RdfsConsistent [] ∧ RdfsEntails [] E1 ∧ ¬ ClEntails (RdfsCl r [] E1) E1 :=
  ⟨rs1_premise_rdfs_consistent, rdfsW_imp _ _ rs1_empty_rdfs_entails, rs1_closure_misses r⟩

/-- RS-3 (RDFS), full form. -/
theorem rs3_rdfs_completeness_fails_full (r : Bool) :
    RdfsConsistent S3' ∧ RdfsEntails S3' E3' ∧ ¬ ClEntails (RdfsCl r S3' E3') E3' :=
  ⟨rs3_premise_rdfs_consistent, rdfsW_imp _ _ rs3_rdfs_entails, rs3_rdfs_closure_misses r⟩

/-- RS-5 (9.2), full form: ∅ RDFS-entails E5 but does not RDF-entail it. -/
theorem rs5_rdfs_not_rdf_full : RdfsEntails [] E5 ∧ ¬ RdfEntails [] E5 :=
  ⟨rdfsW_imp _ _ rs5_rdfs_not_rdf.1, rs5_rdfs_not_rdf.2⟩

/-! ## Repairs

  Repaired Appendix A closure (see defects/logic/repairs/rdf-semantics.md):
  * step 2: CMP axioms for every rdf:_n occurring in S **or** E (RS-3, as PR #204);
  * step 3: rdf:_1 axioms always added (simplification; keeps the old closure inside);
  * new step: rdfD1a, one triple `_:nnn rdf:type ddd` for each ddd in D (RS-2, as RDF 1.2);
  * new step: GrdfD1, rdfs1 and rdfs4a/b applied to E (RS-1, as RDF 1.2);
  * GrdfD1 matches every literal whose datatype IRI is ddd, language-tagged strings
    counting as rdf:langString, in any position (RS-4). -/

def cmpInG (G : List Triple) (n : Nat) : Prop := 1 ≤ n ∧ ∃ t ∈ G, occ n t.s ∨ occ n t.p ∨ occ n t.o

inductive RdfClR (S E : List Triple) : Triple → Prop where
  | ax {a} : a ∈ rdfAxV → RdfClR S E (toTr a)
  | src {t} : t ∈ S → RdfClR S E t
  | cmpSE {n a} : cmpInG (S ++ E) n → a ∈ rdfAxCmpV n → RdfClR S E (toTr a)
  | cmp1 {a} : a ∈ rdfAxCmpV 1 → RdfClR S E (toTr a)
  | grdfD1 {x a y l d} : RdfClR S E ⟨x, a, y⟩ → (l = x ∨ l = a ∨ l = y) →
      litDT true l = some d → d ∈ D11 → RdfClR S E ⟨l, iri type, iri d⟩
  | grdfD1E {x a y l d} : ⟨x, a, y⟩ ∈ E → (l = x ∨ l = a ∨ l = y) →
      litDT true l = some d → d ∈ D11 → RdfClR S E ⟨l, iri type, iri d⟩
  | rdfD2 {x a y} : RdfClR S E ⟨x, a, y⟩ → RdfClR S E ⟨a, iri type, iri Property⟩
  | rdfD1a {n d} : d ∈ D11 → RdfClR S E ⟨bnode n, iri type, iri d⟩

inductive RdfsClR (S E : List Triple) : Triple → Prop where
  | ax {a} : a ∈ rdfAxV ++ rdfsAxV → RdfsClR S E (toTr a)
  | src {t} : t ∈ S → RdfsClR S E t
  | cmpSE {n a} : cmpInG (S ++ E) n → a ∈ rdfAxCmpV n ++ rdfsAxCmpV n → RdfsClR S E (toTr a)
  | cmp1 {a} : a ∈ rdfAxCmpV 1 ++ rdfsAxCmpV 1 → RdfsClR S E (toTr a)
  | grdfD1 {x a y l d} : RdfsClR S E ⟨x, a, y⟩ → (l = x ∨ l = a ∨ l = y) →
      litDT true l = some d → d ∈ D11 → RdfsClR S E ⟨l, iri type, iri d⟩
  | grdfD1E {x a y l d} : ⟨x, a, y⟩ ∈ E → (l = x ∨ l = a ∨ l = y) →
      litDT true l = some d → d ∈ D11 → RdfsClR S E ⟨l, iri type, iri d⟩
  | rdfs4E {x a y l} : ⟨x, a, y⟩ ∈ E → (l = x ∨ l = a ∨ l = y) →
      RdfsClR S E ⟨l, iri type, iri Resource⟩
  | rdfD2 {x a y} : RdfsClR S E ⟨x, a, y⟩ → RdfsClR S E ⟨a, iri type, iri Property⟩
  | rdfD1a {n d} : d ∈ D11 → RdfsClR S E ⟨bnode n, iri type, iri d⟩
  | rdfs1 {d} : d ∈ D11 → RdfsClR S E ⟨iri d, iri type, iri Datatype⟩
  | rdfs2 {a x y z} : RdfsClR S E ⟨a, iri domain, x⟩ → RdfsClR S E ⟨y, a, z⟩ →
      RdfsClR S E ⟨y, iri type, x⟩
  | rdfs3 {a x y z} : RdfsClR S E ⟨a, iri range, x⟩ → RdfsClR S E ⟨y, a, z⟩ →
      RdfsClR S E ⟨z, iri type, x⟩
  | rdfs4a {x a y} : RdfsClR S E ⟨x, a, y⟩ → RdfsClR S E ⟨x, iri type, iri Resource⟩
  | rdfs4b {x a y} : RdfsClR S E ⟨x, a, y⟩ → RdfsClR S E ⟨y, iri type, iri Resource⟩
  | rdfs5 {x y z} : RdfsClR S E ⟨x, iri subPropertyOf, y⟩ →
      RdfsClR S E ⟨y, iri subPropertyOf, z⟩ → RdfsClR S E ⟨x, iri subPropertyOf, z⟩
  | rdfs6 {x} : RdfsClR S E ⟨x, iri type, iri Property⟩ → RdfsClR S E ⟨x, iri subPropertyOf, x⟩
  | rdfs7 {a b x y} : RdfsClR S E ⟨a, iri subPropertyOf, b⟩ → RdfsClR S E ⟨x, a, y⟩ →
      RdfsClR S E ⟨x, b, y⟩
  | rdfs8 {x} : RdfsClR S E ⟨x, iri type, iri Class⟩ →
      RdfsClR S E ⟨x, iri subClassOf, iri Resource⟩
  | rdfs9 {x y z} : RdfsClR S E ⟨x, iri subClassOf, y⟩ → RdfsClR S E ⟨z, iri type, x⟩ →
      RdfsClR S E ⟨z, iri type, y⟩
  | rdfs10 {x} : RdfsClR S E ⟨x, iri type, iri Class⟩ → RdfsClR S E ⟨x, iri subClassOf, x⟩
  | rdfs11 {x y z} : RdfsClR S E ⟨x, iri subClassOf, y⟩ → RdfsClR S E ⟨y, iri subClassOf, z⟩ →
      RdfsClR S E ⟨x, iri subClassOf, z⟩
  | rdfs12 {x} : RdfsClR S E ⟨x, iri type, iri CMP⟩ →
      RdfsClR S E ⟨x, iri subPropertyOf, iri member⟩
  | rdfs13 {x} : RdfsClR S E ⟨x, iri type, iri Datatype⟩ →
      RdfsClR S E ⟨x, iri subClassOf, iri Literal⟩

theorem litDT_mono (r : Bool) (l : Term) (d : V) (h : litDT r l = some d) :
    litDT true l = some d := by
  cases l <;> cases r <;> simp_all [litDT]

/-- The repaired RDF closure contains the RDF 1.1 closure (either reading). -/
theorem repair_rdf_contains_old (r : Bool) (S E : List Triple) (t : Triple)
    (h : RdfCl false r S E t) : RdfClR S E t := by
  induction h with
  | ax ha => exact RdfClR.ax (by simpa using ha)
  | src ht => exact RdfClR.src ht
  | cmpE hn ha =>
      obtain ⟨h1, t, ht, ho⟩ := hn
      exact RdfClR.cmpSE ⟨h1, t, List.mem_append_right _ ht, ho⟩ ha
  | cmp1 _ ha => exact RdfClR.cmp1 ha
  | grdfD1 _ hl hd ih =>
      exact RdfClR.grdfD1 ih (Or.inr (Or.inr rfl)) (litDT_mono _ _ _ hl) (by simpa using hd)
  | rdfD2 _ ih => exact RdfClR.rdfD2 ih
  | rdfD1a h => simp at h
  | grdfD1any h => simp at h
  | grdfD1E h => simp at h

/-- The repaired RDFS closure contains the RDF 1.1 RDFS closure (either reading). -/
theorem repair_rdfs_contains_old (r : Bool) (S E : List Triple) (t : Triple)
    (h : RdfsCl r S E t) : RdfsClR S E t := by
  induction h with
  | ax ha => exact RdfsClR.ax ha
  | src ht => exact RdfsClR.src ht
  | cmpE hn ha =>
      obtain ⟨h1, t, ht, ho⟩ := hn
      exact RdfsClR.cmpSE ⟨h1, t, List.mem_append_right _ ht, ho⟩ ha
  | cmp1 _ ha => exact RdfsClR.cmp1 ha
  | grdfD1 _ hl hd ih => exact RdfsClR.grdfD1 ih (Or.inr (Or.inr rfl)) (litDT_mono _ _ _ hl) hd
  | rdfD2 _ ih => exact RdfsClR.rdfD2 ih
  | rdfs1 hd => exact RdfsClR.rdfs1 hd
  | rdfs2 _ _ ih1 ih2 => exact RdfsClR.rdfs2 ih1 ih2
  | rdfs3 _ _ ih1 ih2 => exact RdfsClR.rdfs3 ih1 ih2
  | rdfs4a _ ih => exact RdfsClR.rdfs4a ih
  | rdfs4b _ ih => exact RdfsClR.rdfs4b ih
  | rdfs5 _ _ ih1 ih2 => exact RdfsClR.rdfs5 ih1 ih2
  | rdfs6 _ ih => exact RdfsClR.rdfs6 ih
  | rdfs7 _ _ ih1 ih2 => exact RdfsClR.rdfs7 ih1 ih2
  | rdfs8 _ ih => exact RdfsClR.rdfs8 ih
  | rdfs9 _ _ ih1 ih2 => exact RdfsClR.rdfs9 ih1 ih2
  | rdfs10 _ ih => exact RdfsClR.rdfs10 ih
  | rdfs11 _ _ ih1 ih2 => exact RdfsClR.rdfs11 ih1 ih2
  | rdfs12 _ ih => exact RdfsClR.rdfs12 ih
  | rdfs13 _ ih => exact RdfsClR.rdfs13 ih

/-- Repairs work on the witnesses: the repaired closures entail E1, E2, E3, E3', E4. -/
theorem repair_rs1 : ClEntails (RdfsClR [] E1) E1 := by
  refine ⟨fun n => bnode n, ?_⟩
  intro t ht
  simp only [E1, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact RdfsClR.rdfs4E (x := exZ) (a := iri type) (y := iri Resource) (by simp [E1]) (Or.inl rfl)

theorem repair_rs2 : ClEntails (RdfClR [] E2) E2 := by
  refine ⟨fun n => bnode n, ?_⟩
  intro t ht
  simp only [E2, List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact RdfClR.rdfD1a (n := 0) (by simp [D11])

theorem repair_rs3_rdf : ClEntails (RdfClR S3 E3) E3 := by
  have h5 : cmpInG (S3 ++ E3) 5 := ⟨by decide, ⟨exA, exP, iri (cmp 5)⟩, by simp [S3], by simp [occ]⟩
  refine ⟨fun _ => iri (cmp 5), ?_⟩
  intro t ht
  simp only [E3, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact RdfClR.src (by simp [S3, instT, inst])
  · exact RdfClR.cmpSE (a := (cmp 5, type, Property)) h5 (by simp [rdfAxCmpV])

theorem repair_rs3_rdfs : ClEntails (RdfsClR S3' E3') E3' := by
  have h5 : cmpInG (S3' ++ E3') 5 :=
    ⟨by decide, ⟨exA, iri (cmp 5), exB⟩, by simp [S3'], by simp [occ]⟩
  have hc : RdfsClR S3' E3' ⟨iri (cmp 5), iri type, iri CMP⟩ :=
    RdfsClR.cmpSE (a := (cmp 5, type, CMP)) h5 (by simp [rdfAxCmpV, rdfsAxCmpV])
  have hs : RdfsClR S3' E3' ⟨exA, iri (cmp 5), exB⟩ := RdfsClR.src (by simp [S3'])
  refine ⟨fun n => bnode n, ?_⟩
  intro t ht
  simp only [E3', List.mem_cons, List.not_mem_nil, or_false] at ht
  subst ht
  exact RdfsClR.rdfs7 (RdfsClR.rdfs12 hc) hs

theorem repair_rs4 : ClEntails (RdfClR S4 E4) E4 := by
  have h0 : RdfClR S4 E4 ⟨exA, exP, lang "chat" "fr"⟩ := RdfClR.src (by simp [S4])
  refine ⟨fun _ => lang "chat" "fr", ?_⟩
  intro t ht
  simp only [E4, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact RdfClR.grdfD1 h0 (Or.inr (Or.inr rfl)) (by simp [litDT, inst]) (by simp [D11])

/-- The new rules are sound, in general (local soundness of each added rule). -/
theorem repair_rdfD1a_sound (I : RdfInterp) (d : V) (hd : d ∈ D11) :
    sat I.toInterp [⟨bnode 0, iri type, iri d⟩] := by
  simp only [D11, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · have hIR : I.IR (I.langVal "" (lowerTag "")) :=
      I.IL_dom (lang "" "") _ (by rw [I.il_lang])
    refine ⟨fun _ => I.langVal "" (lowerTag ""), fun _ => hIR, ?_⟩
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
    exact ⟨_, _, _, rfl, rfl, rfl, ip_type I, (I.vs_lang _).2 ⟨_, _, rfl⟩⟩
  · exact rs2_empty_rdf_entails I ⟨someA I.toInterp, someA_ir _, by simp⟩

theorem repair_grdfD1_lang_sound (I : RdfInterp) (A : Nat → I.U) (x a : Term) (s t : String)
    (h : holds I.toInterp A ⟨x, a, lang s t⟩) :
    holds I.toInterp A ⟨lang s t, iri type, iri langString⟩ := by
  obtain ⟨_, _, o, _, _, ho, _, _⟩ := h
  exact ⟨o, _, _, ho, rfl, rfl, ip_type I, by
    simp only [den] at ho; rw [I.il_lang] at ho; cases ho
    exact (I.vs_lang _).2 ⟨_, _, rfl⟩⟩

theorem repair_grdfD1_str_sound (I : RdfInterp) (A : Nat → I.U) (x a : Term) (s : String)
    (h : holds I.toInterp A ⟨x, a, lit s xsdString⟩) :
    holds I.toInterp A ⟨lit s xsdString, iri type, iri xsdString⟩ := by
  obtain ⟨_, _, o, _, _, ho, _, _⟩ := h
  refine ⟨o, _, _, ho, rfl, rfl, ip_type I, ?_⟩
  simp only [den] at ho; rw [I.il_str] at ho
  by_cases hv : xmlValid s = true
  · simp [hv] at ho; subst ho; exact (I.vs_str _).2 ⟨s, hv, rfl⟩
  · simp [hv] at ho

theorem repair_cmpS_sound (I : RdfsInterpS) (n : Nat) (hn : 1 ≤ n) (a : V × V × V)
    (ha : a ∈ rdfAxCmpV n ++ rdfsAxCmpV n) : ∀ A, holds I.toInterp A (toTr a) := by
  intro A
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨h1, h2⟩ := I.axCmp n hn a h
    exact ⟨_, _, _, rfl, rfl, rfl, h1, h2⟩
  · obtain ⟨h1, h2⟩ := I.axRdfsCmp n hn a h
    exact ⟨_, _, _, rfl, rfl, rfl, h1, h2⟩

/-- rdfs4 applied to a term of E is sound whenever that term denotes. -/
theorem repair_rdfs4E_sound (I : RdfsInterpS) (A : Nat → I.U) (hA : ∀ n, I.IR (A n))
    (l : Term) (u : I.U) (hu : den I.toInterp A l = some u) :
    holds I.toInterp A ⟨l, iri type, iri Resource⟩ := by
  have hIR : I.IR u := by
    cases l with
    | iri v => simp only [den] at hu; cases hu; exact ir_of_IS I.toRdfInterp v
    | bnode n => simp only [den] at hu; cases hu; exact hA n
    | lit s d => exact I.IL_dom _ _ hu
    | lang s t => exact I.IL_dom _ _ hu
  exact ⟨u, _, _, hu, rfl, rfl, ip_type I.toRdfInterp, I.res_all _ hIR⟩

/-- RS-5 repair: the corrected statements hold in general. -/
theorem repair_rs5_simple_imp_dec (S G : List Triple) (h : SimpleEntails S G) :
    DecEntails S G := fun I hs => h I.toInterp hs

theorem repair_rs5_rdf_imp_rdfs (S E : List Triple) (h : RdfEntails S E) : RdfsEntails S E :=
  fun I hs => h I.toRdfInterp hs

theorem repair_rs5 :
    (∀ S G, SimpleEntails S G → DecEntails S G) ∧ (∀ S E, RdfEntails S E → RdfsEntails S E) ∧
    (DecEntails S5 G5 ∧ ¬ SimpleEntails S5 G5) ∧ (RdfsEntails [] E5 ∧ ¬ RdfEntails [] E5) :=
  ⟨repair_rs5_simple_imp_dec, repair_rs5_rdf_imp_rdfs, rs5_dentails_not_simple,
    rs5_rdfs_not_rdf_full⟩

/-!
## Headline theorems

* `rs1_completeness_fails`      (RS-1, RDF 1.1 App. A, RDFS, fresh IRI)
* `rs2_completeness_fails`      (RS-2, RDF 1.1 App. A, RDF, `_:x rdf:type xsd:string`)
* `rs3_rdf_completeness_fails`  (RS-3, RDF 1.1 and 1.2 CRD App. A, RDF, rdf:_5 only in S)
* `rs3_rdfs_completeness_fails` (RS-3, RDF 1.1 App. A, RDFS, rdfs:member)
* `rs4_readings_diverge`        (RS-4, GrdfD1 and language-tagged strings)
* `rs5_dentails_not_simple`     (RS-5, Section 7.2 reversed claims)
* `rs5_rdfs_not_rdf`            (RS-5, Section 9.2 reversed claim)
* `rs1_completeness_fails_full`, `rs3_rdfs_completeness_fails_full`, `rs5_rdfs_not_rdf_full`
                                (same, over full RDFS interpretations `RdfsInterpS`, with
                                 RDFS-consistency of the premises proved via `rdfsModel`)

Repairs (defects/logic/repairs/rdf-semantics.md):
* `repair_rs1`, `repair_rs2`, `repair_rs3_rdf`, `repair_rs3_rdfs`, `repair_rs4`
                                (repaired closures entail the witnesses)
* `repair_rdf_contains_old`, `repair_rdfs_contains_old` (repaired closure ⊇ RDF 1.1 closure)
* `repair_rdfD1a_sound`, `repair_grdfD1_lang_sound`, `repair_grdfD1_str_sound`,
  `repair_cmpS_sound`, `repair_rdfs4E_sound` (local soundness of every added rule)
* `repair_rs5`                  (corrected 7.2 / 9.2 statements, general, plus strictness)
-/

end LeanSemanticWeb.Logic.RdfSemantics
