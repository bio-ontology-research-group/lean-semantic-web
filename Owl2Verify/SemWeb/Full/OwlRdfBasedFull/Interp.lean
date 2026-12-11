/-
  Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Interp

  OWL 2 RDF-Based Semantics (Second Edition), Part 2: Section 4 (datatype maps, vocabulary
  interpretations, parts of the universe, class extensions) and the conventions of Section 5
  (sequences, ISEQ, INNI, cardinality). The RDF Semantics (2004) notions it builds on (simple,
  RDF, RDFS and D-interpretations, satisfaction with blank nodes) are defined compactly here.

  Modelling decisions (all repeated in the coverage file):
  * The universe IR is a Lean type `U` (so "x ∈ IR" is always true); IP and LV are predicates.
  * IEXT is total on `U`; the field `IEXT_dom` makes IEXT(x) empty outside IP, which is how the
    partial map "IEXT : IP → P(IR × IR)" is read.
  * Data values form a parameter type `DS.DV` embedded injectively into the universe (`dv`).
    "LV ... contains the value spaces of each datatype of D" is stated through `dv`.
  * "IS(u) = d" (a datatype IS an individual): datatypes are embedded injectively into the
    universe (`dtv`), and `DConds.IS_eq` requires IS(u) = dtv(d) for (u, d) ∈ D. (Before the
    completion pass this was only the weaker `DConds.IS_dt`, now a derived theorem.)
  * The datatypes of Table 3.3 (their LS, VS, L2V, FS, F2V) are delegated to the OWL 2
    Structural Specification, Section 4: they are the parameter `DatatypeSpec.spec`.
-/
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Vocab

namespace Owl2Verify.SemWeb.Full.OwlRdfBasedFull

/-! ## Section 4.1: Datatype Maps -/

/-- Section 4.1: "a datatype d has the following components: LS(d), the lexical space ...;
VS(d), the value space ...; L2V(d), the lexical-to-value mapping"; and, as a "datatype with
facets", "FS(d), the facet space of d, which is a set of pairs of the form ( F , v ), where F
is an IRI called the constraining facet and v is an arbitrary data value", and "F2V(d), the
facet-to-value mapping of d, which maps each facet-value pair ( F , v ) in FS(d) to a subset
of VS(d)". Sets are predicates; `F2V F v x` reads "x ∈ F2V(d)((F, v))". -/
structure Datatype (DV : Type) where
  LS : String → Prop
  VS : DV → Prop
  L2V : String → DV
  FS : IRI → DV → Prop
  F2V : IRI → DV → DV → Prop

/-- Section 4.1, well-formedness: L2V maps LS into VS; F2V((F, v)) ⊆ VS(d) for (F, v) ∈ FS(d). -/
structure Datatype.WF {DV : Type} (d : Datatype DV) : Prop where
  l2v_mem : ∀ s, d.LS s → d.VS (d.L2V s)
  f2v_sub : ∀ F v x, d.FS F v → d.F2V F v x → d.VS x

/-- Section 4.1: "If the facet space FS(d) of a datatype d has not been explicitly defined
... then FS(d) is the empty set": a datatype without facets. -/
def Datatype.withoutFacets {DV : Type} (LS : String → Prop) (VS : DV → Prop)
    (L2V : String → DV) : Datatype DV :=
  ⟨LS, VS, L2V, fun _ _ => False, fun _ _ _ => False⟩

/-- Section 4.1: "a datatype map D [is] a set of name-datatype pairs ( u , d ) ... such that
no IRI appears twice in the set". A partial function from IRIs makes "no IRI appears twice"
hold by construction. -/
def DatatypeMap (DV : Type) := IRI → Option (Datatype DV)

/-- Section 4.1: "every datatype map D will entirely consist of datatypes with facets". -/
def DatatypeMap.WF {DV : Type} (D : DatatypeMap DV) : Prop :=
  ∀ u d, D u = some d → d.WF

/-- PARAMETER. The datatypes of Table 3.3 "with the specified lexical space LS(d), value
space VS(d), lexical-to-value mapping L2V(d), facet space FS(d) and facet-to-value mapping
F2V(d)" are described in Section 4 of the OWL 2 Structural Specification (and, for
rdf:XMLLiteral, Section 3.1 of the RDF Semantics). They are a parameter here, with the few
properties this document relies on:
* `spec_facets`: the constraining facets are the facet names of Table 3.4;
* `plain`: plain literals are data values (RDF Semantics 1.4: "I(E) = aaa", "I(E) = <aaa, ttt>"),
  injectively;
* `nat`, `nni_VS`: the value space of xsd:nonNegativeInteger is a copy of the natural numbers
  (used for INNI and for "#S ≥ n" in Section 5.6). -/
structure DatatypeSpec where
  DV : Type
  spec : DtName → Datatype DV
  spec_wf : ∀ u, (spec u).WF
  spec_facets : ∀ u F v, (spec u).FS F v → isFacetName F = true
  plain : String → Option String → DV
  plain_inj : ∀ s t s' t', plain s t = plain s' t' → s = s' ∧ t = t'
  nat : Nat → DV
  nat_inj : ∀ m n, nat m = nat n → m = n
  nni_VS : ∀ v, (spec .nonNegativeInteger).VS v ↔ ∃ k, v = nat k

/-- Definition 4.1 (OWL 2 RDF-Based Datatype Map): "A datatype map D is an OWL 2 RDF-Based
datatype map, if and only if for every datatype name u listed in Section 3.3 and its
respective set of constraining facets (Section 3.4) there is a name-datatype pair ( u, d ) in
D with the specified lexical space LS(d), value space VS(d), lexical-to-value mapping L2V(d),
facet space FS(d) and facet-to-value mapping F2V(d)." "Definition 4.1 does not prevent
additional datatypes": other IRIs may be mapped (to well-formed datatypes). -/
def IsOwl2DatatypeMap (DS : DatatypeSpec) (D : DatatypeMap DS.DV) : Prop :=
  D.WF ∧ ∀ u : DtName, D (.dt u) = some (DS.spec u)

/-- Section 4.1, note after Definition 4.1 (property of D only): "for every name-datatype pair
( u , d ) in D and for every facet-value pair ( F , v ) in FS(d) there exists a name-datatype
pair ( u* , d* ) in D such that v is in VS(d*)". -/
def FacetValuesCovered {DV : Type} (D : DatatypeMap DV) : Prop :=
  ∀ u d F v, D u = some d → d.FS F v → ∃ u' d', D u' = some d' ∧ d'.VS v

/-- "an OWL 2 RDF-Based datatype map D that exclusively contains the datatypes listed in
Section 3.3". -/
def ExclusivelyTable33 {DV : Type} (D : DatatypeMap DV) : Prop :=
  ∀ u, (D u).isSome = true → isDatatypeName u = true

/-- STATED CLAIM (Section 4.1, not proved: it depends on the parameter `DS.spec`, i.e. on
the Structural Specification): "For the special case of an OWL 2 RDF-Based datatype map D
that exclusively contains the datatypes listed in Section 3.3, it is ensured that there are
datatypes available for all the facet values". -/
def Claim41_FacetValuesAvailable (DS : DatatypeSpec) : Prop :=
  ∀ D : DatatypeMap DS.DV, IsOwl2DatatypeMap DS D → ExclusivelyTable33 D → FacetValuesCovered D

/-! ## Section 4.2: Vocabulary Interpretations

A D-interpretation is "a tuple I = ( IR , IP , IEXT , IS , IL , LV )". -/

/-- Section 4.2: the tuple ( IR , IP , IEXT , IS , IL , LV ) of an interpretation of a
vocabulary V, plus the embedding of data values (see the module header).
* "IR is the universe of I, i.e., a nonempty set": the type `U` with `nonempty`.
* "IP is a subset of IR, the properties of I."
* "IEXT ... is a mapping from IP to the powerset of IR × IR": `IEXT p x y` is
  "( x , y ) ∈ IEXT(p)", empty outside IP (`IEXT_dom`).
* "IS is a mapping from IRIs in V to their denotations in IR" (total here; values outside V
  are irrelevant because satisfaction checks V-membership).
* "IL is a mapping from typed literals "s"^^u in V to their denotations in IR": `IL s u`.
* "LV, the data values of I, is a subset of IR".
* Data values and datatypes are elements of IR: they are embedded injectively by `dv` and
  `dtv` (a representation choice equivalent to taking them as members of the set IR). -/
structure Interp (DS : DatatypeSpec) where
  U : Type
  nonempty : Nonempty U
  V : Term → Prop
  IP : U → Prop
  IEXT : U → U → U → Prop
  IEXT_dom : ∀ p x y, IEXT p x y → IP p
  IS : IRI → U
  IL : String → IRI → U
  LV : U → Prop
  dv : DS.DV → U
  dv_inj : ∀ a b, dv a = dv b → a = b
  /-- "IS(u) = d": a datatype d is itself an individual of IR. -/
  dtv : Datatype DS.DV → U
  dtv_inj : ∀ a b, dtv a = dtv b → a = b

namespace Interp
variable {DS : DatatypeSpec} (I : Interp DS)

/-- "I(x)": denotation of a literal (RDF Semantics 1.4: plain literals denote themselves,
typed literals denote IL). -/
def denLit : Literal → I.U
  | .plain s t => I.dv (DS.plain s t)
  | .typed s u => I.IL s u

/-- [I+A](E) (RDF Semantics 1.5): denotation of a term under a blank-node assignment A. -/
def den (A : Nat → I.U) : Term → I.U
  | .iri u => I.IS u
  | .blank b => A b
  | .lit l => I.denLit l

/-- "s, p and o are in V" (blank nodes are not names). -/
def inV : Term → Prop
  | .blank _ => True
  | t => I.V t

/-- RDF Semantics 1.4: "if E is a ground triple s p o. then I(E) = true if s, p and o are in
V, I(p) is in IP and <I(s),I(o)> is in IEXT(I(p))" (extended to [I+A], Section 1.5). -/
def holds (A : Nat → I.U) (t : Triple) : Prop :=
  I.inV t.s ∧ I.inV t.p ∧ I.inV t.o ∧ I.IP (I.den A t.p) ∧
    I.IEXT (I.den A t.p) (I.den A t.s) (I.den A t.o)

/-- RDF Semantics 1.5: "If E is an RDF graph then I(E) = true if [I+A'](E) = true for some
mapping A' from blank(E) to IR". The assignment is total on blank-node identifiers (only its
values on blank(E) matter). Satisfaction "as a D-interpretation" is this relation for a
D-interpretation (Definition 4.3). -/
def satisfies (G : Graph) : Prop :=
  ∃ A : Nat → I.U, ∀ t, G t → I.holds A t

/-- A ground triple is true (all its terms are IRIs or literals). -/
def holdsG (t : Triple) : Prop := ∀ A : Nat → I.U, I.holds A t

/-- IEXT(I(u)). -/
def ext (u : IRI) (x y : I.U) : Prop := I.IEXT (I.IS u) x y

/-- Section 4.5: "ICEXT(c) = { x ∈ IR | ( x , c ) ∈ IEXT(I(rdf:type)) }"; `ICEXT c x` reads
"x ∈ ICEXT(c)". (Also the first RDFS semantic condition, which is thereby definitional.) -/
def ICEXT (c x : I.U) : Prop := I.IEXT (I.IS (rdf .type)) x c

/-- ICEXT(I(u)). -/
def cext (u : IRI) (x : I.U) : Prop := I.ICEXT (I.IS u) x

/-! ### Section 4.4: Parts of the Universe (Table 4.1)

"Definition of S as { x ∈ IR | ( x , I(E) ) ∈ IEXT(I(rdf:type)) } where IRI E is ..." -/

/-- Table 4.1, individuals: IR, E = rdfs:Resource. (The tuple's IR is the type `U`; the two
coincide by `RdfsConds.IR_res`.) -/
def IRpart (x : I.U) : Prop := I.cext (rdfs .Resource) x
/-- Table 4.1, data values: LV, E = rdfs:Literal (coincides with the tuple's LV by
`RdfsConds.LV_lit`). -/
def LVpart (x : I.U) : Prop := I.cext (rdfs .Literal) x
/-- Table 4.1, ontologies: IX, E = owl:Ontology. -/
def IX (x : I.U) : Prop := I.cext (owl .Ontology) x
/-- Table 4.1, classes: IC, E = rdfs:Class. -/
def IC (x : I.U) : Prop := I.cext (rdfs .Class) x
/-- Table 4.1, datatypes: IDC, E = rdfs:Datatype. -/
def IDC (x : I.U) : Prop := I.cext (rdfs .Datatype) x
/-- Table 4.1, properties: IP, E = rdf:Property (coincides with the tuple's IP by
`RdfConds.IP_iff`). -/
def IPpart (x : I.U) : Prop := I.cext (rdf .Property) x
/-- Table 4.1, data properties: IODP, E = owl:DatatypeProperty. -/
def IODP (x : I.U) : Prop := I.cext (owl .DatatypeProperty) x
/-- Table 4.1, ontology properties: IOXP, E = owl:OntologyProperty. -/
def IOXP (x : I.U) : Prop := I.cext (owl .OntologyProperty) x
/-- Table 4.1, annotation properties: IOAP, E = owl:AnnotationProperty. -/
def IOAP (x : I.U) : Prop := I.cext (owl .AnnotationProperty) x

/-! ### Section 5 conventions: sequences, ISEQ, INNI, set cardinality -/

/-- Section 5, "Sequence expressions": "s sequence of a1 , … , an" means "s = I(rdf:nil) for
n = 0; and for n > 0 there exist z1 ∈ IR , … , zn ∈ IR, such that s = z1 , ( z1 , a1 ) ∈
IEXT(I(rdf:first)) , ( z1 , z2 ) ∈ IEXT(I(rdf:rest)) , … , ( zn , an ) ∈ IEXT(I(rdf:first)) ,
( zn , I(rdf:nil) ) ∈ IEXT(I(rdf:rest))". The membership part "all of them being members of
the set S" is stated separately at each use (`∀ a ∈ as, S a`). No well-formedness is required
("it is possible for a sequence head s to refer to more than one sequence"). -/
def IsSeq : I.U → List I.U → Prop
  | s, [] => s = I.IS (rdf .nil)
  | s, a :: as => I.ext (rdf .first) s a ∧ ∃ z, I.ext (rdf .rest) s z ∧ IsSeq z as

/-- Section 5, "Set names": "ISEQ: The set of all sequences ... ISEQ := ICEXT(I(rdf:List))". -/
def ISEQ (x : I.U) : Prop := I.cext (rdf .List) x

/-- Section 5, "Set names": "INNI := ICEXT(I(xsd:nonNegativeInteger))". -/
def INNI (x : I.U) : Prop := I.cext (xsd .nonNegativeInteger) x

/-- The individual denoting the natural number k (via the parameter `DS.nat`). -/
def natVal (k : Nat) : I.U := I.dv (DS.nat k)

end Interp

/-- Pairwise distinct list elements ("aj ≠ ak for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such
that j ≠ k"). -/
def Distinct {α : Type} (l : List α) : Prop := l.Pairwise (· ≠ ·)

/-- Section 5, "Set cardinality": "#S ≥ k": S has at least k distinct elements (also for
infinite S). -/
def CardGe {α : Type} (S : α → Prop) (k : Nat) : Prop :=
  ∃ l : List α, l.length = k ∧ Distinct l ∧ ∀ y ∈ l, S y

/-- "#S ≤ k": every list of distinct elements of S has length at most k (false for
infinite S). -/
def CardLe {α : Type} (S : α → Prop) (k : Nat) : Prop :=
  ∀ l : List α, Distinct l → (∀ y ∈ l, S y) → l.length ≤ k

/-- "#S = k". -/
def CardEq {α : Type} (S : α → Prop) (k : Nat) : Prop := CardGe S k ∧ CardLe S k

/-- Two lists related position-wise (used for "( x , yk ) ∈ IEXT(pk) for each 1 ≤ k ≤ n"). -/
def All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ All2 R as bs
  | _, _ => False

/-! ## RDF Semantics (2004) conditions, compactly -/

section RdfSem
variable {DS : DatatypeSpec}

/-- Simple interpretation (RDF Semantics 1.3): "A distinguished subset LV of IR, called the
set of literal values, which contains all the plain literals in V" (repeated in Section 4.2:
"LV ... contains at least the set of plain literals ... in V"). IR ≠ ∅ and LV ⊆ IR hold by
the choice of `U`. -/
structure SimpleConds (I : Interp DS) : Prop where
  plain_LV : ∀ s t, I.V (.lit (.plain s t)) → I.LV (I.dv (DS.plain s t))

/-- RDF interpretation (RDF Semantics 3.1): "a simple interpretation I of (V union rdfV)
which satisfies [the RDF semantic conditions] and all the [RDF axiomatic triples]".
The two rdf:XMLLiteral conditions are not repeated: rdf:XMLLiteral is a datatype of every
OWL 2 RDF-Based datatype map (Table 3.3), so `DConds` imposes them with the datatype given by
the parameter `DS.spec .XMLLiteral` (SIMPLIFIED: XML canonicalisation is delegated). -/
structure RdfConds (I : Interp DS) : Prop where
  vocab : ∀ u, isRdfVocab u = true → I.V (.iri u)
  /-- "x is in IP if and only if <x, I(rdf:Property)> is in IEXT(I(rdf:type))" -/
  IP_iff : ∀ x, I.IP x ↔ I.cext (rdf .Property) x
  axioms : ∀ t ∈ rdfAxioms, I.holdsG t
  axiomsCmp : ∀ n, ∀ t ∈ rdfAxiomsCmp n, I.holdsG t

/-- RDFS interpretation (RDF Semantics 4.1), every "RDFS semantic condition" and the RDFS
axiomatic triples. "x is in ICEXT(y) iff <x,y> is in IEXT(I(rdf:type))" and "IC =
ICEXT(I(rdfs:Class))" are definitional (`Interp.ICEXT`, `Interp.IC`). -/
structure RdfsConds (I : Interp DS) : Prop where
  vocab : ∀ u, isRdfsVocab u = true → I.V (.iri u)
  /-- "IR = ICEXT(I(rdfs:Resource))" -/
  IR_res : ∀ x, I.cext (rdfs .Resource) x
  /-- "LV = ICEXT(I(rdfs:Literal))" -/
  LV_lit : ∀ x, I.LV x ↔ I.cext (rdfs .Literal) x
  /-- "If <x,y> is in IEXT(I(rdfs:domain)) and <u,v> is in IEXT(x) then u is in ICEXT(y)" -/
  domain : ∀ x y u v, I.ext (rdfs .domain) x y → I.IEXT x u v → I.ICEXT y u
  /-- "If <x,y> is in IEXT(I(rdfs:range)) and <u,v> is in IEXT(x) then v is in ICEXT(y)" -/
  range : ∀ x y u v, I.ext (rdfs .range) x y → I.IEXT x u v → I.ICEXT y v
  /-- "IEXT(I(rdfs:subPropertyOf)) is transitive and reflexive on IP" -/
  subProp_refl : ∀ x, I.IP x → I.ext (rdfs .subPropertyOf) x x
  subProp_trans : ∀ x y z, I.ext (rdfs .subPropertyOf) x y → I.ext (rdfs .subPropertyOf) y z →
    I.ext (rdfs .subPropertyOf) x z
  /-- "If <x,y> is in IEXT(I(rdfs:subPropertyOf)) then x and y are in IP and IEXT(x) is a
  subset of IEXT(y)" -/
  subProp : ∀ x y, I.ext (rdfs .subPropertyOf) x y →
    I.IP x ∧ I.IP y ∧ ∀ u v, I.IEXT x u v → I.IEXT y u v
  /-- "If x is in IC then <x, I(rdfs:Resource)> is in IEXT(I(rdfs:subClassOf))" -/
  class_res : ∀ x, I.IC x → I.ext (rdfs .subClassOf) x (I.IS (rdfs .Resource))
  /-- "If <x,y> is in IEXT(I(rdfs:subClassOf)) then x and y are in IC and ICEXT(x) is a
  subset of ICEXT(y)" -/
  subClass : ∀ x y, I.ext (rdfs .subClassOf) x y →
    I.IC x ∧ I.IC y ∧ ∀ u, I.ICEXT x u → I.ICEXT y u
  /-- "IEXT(I(rdfs:subClassOf)) is transitive and reflexive on IC" -/
  subClass_refl : ∀ x, I.IC x → I.ext (rdfs .subClassOf) x x
  subClass_trans : ∀ x y z, I.ext (rdfs .subClassOf) x y → I.ext (rdfs .subClassOf) y z →
    I.ext (rdfs .subClassOf) x z
  /-- "If x is in ICEXT(I(rdfs:ContainerMembershipProperty)) then: < x, I(rdfs:member)> is in
  IEXT(I(rdfs:subPropertyOf))" -/
  cmp : ∀ x, I.cext (rdfs .ContainerMembershipProperty) x →
    I.ext (rdfs .subPropertyOf) x (I.IS (rdfs .member))
  /-- "If x is in ICEXT(I(rdfs:Datatype)) then <x, I(rdfs:Literal)> is in
  IEXT(I(rdfs:subClassOf))" -/
  datatype : ∀ x, I.IDC x → I.ext (rdfs .subClassOf) x (I.IS (rdfs .Literal))
  axioms : ∀ t ∈ rdfsAxioms, I.holdsG t
  axiomsCmp : ∀ n, ∀ t ∈ rdfsAxiomsCmp n, I.holdsG t

/-- D-interpretation (RDF Semantics 5.1, "General semantic conditions for datatypes") together
with the datatype clauses of Section 4.2 of this document:
* "IS(u) = d for any name-datatype pair ( u , d ) in D" / "if <aaa,x> is in D then I(aaa) = x"
  — `IS_eq`, with the datatype d as the individual `dtv d` (consequence `DConds.IS_dt`: names of
  D denote the same individual iff they name the same datatype);
* "if <aaa,x> is in D then ICEXT(x) is the value space of x and is a subset of LV";
* "LV ... contains ... the value spaces of each datatype of D" (Section 4.2);
* "IL("s"^^u) = L2V(d)(s), provided that d is a datatype of D, IS(u) = d, and s is in the
  lexical space LS(d); otherwise IL("s"^^u) is not in LV" (Section 4.2; `IL_known` is the
  RDF Semantics condition, `IL_unknown` the extra case that only Section 4.2 states, see
  Observation 1 in the coverage file);
* "if <aaa,x> is in D then I(aaa) is in ICEXT(I(rdfs:Datatype))";
* the interpretation is "of V union {aaa: < aaa, x > in D}": datatype names are in V. -/
structure DConds (D : DatatypeMap DS.DV) (I : Interp DS) : Prop where
  vocab : ∀ u d, D u = some d → I.V (.iri u)
  IS_eq : ∀ u d, D u = some d → I.IS u = I.dtv d
  ext_VS : ∀ u d, D u = some d → ∀ x, I.ICEXT (I.IS u) x ↔ ∃ v, d.VS v ∧ x = I.dv v
  VS_LV : ∀ u d, D u = some d → ∀ v, d.VS v → I.LV (I.dv v)
  IL_known : ∀ u d s ddd, D u = some d → I.V (.lit (.typed s ddd)) → I.IS ddd = I.IS u →
    (d.LS s → I.IL s ddd = I.dv (d.L2V s)) ∧ (¬ d.LS s → ¬ I.LV (I.IL s ddd))
  IL_unknown : ∀ s ddd, I.V (.lit (.typed s ddd)) →
    (¬ ∃ u d, D u = some d ∧ I.IS ddd = I.IS u) → ¬ I.LV (I.IL s ddd)
  isDatatype : ∀ u d, D u = some d → I.IDC (I.IS u)

/-- Consequence of "IS(u) = d" (Section 4.2): two names of D denote the same individual iff
they name the same datatype. (A field of `DConds` before the completion pass; now derived
from `DConds.IS_eq` and the injectivity of `dtv`.) -/
theorem DConds.IS_dt {D : DatatypeMap DS.DV} {I : Interp DS} (h : DConds D I) :
    ∀ u1 u2 d1 d2, D u1 = some d1 → D u2 = some d2 → (I.IS u1 = I.IS u2 ↔ d1 = d2) := by
  intro u1 u2 d1 d2 h1 h2
  rw [h.IS_eq u1 d1 h1, h.IS_eq u2 d2 h2]
  exact ⟨I.dtv_inj _ _, fun e => e ▸ rfl⟩

/-- Section 4.2, "D-interpretation with facets": "for each name-datatype pair ( u , d ) in D
and each facet-value pair ( F , v ) in the facet space FS(d) F is in the vocabulary V of I;
a name-datatype pair ( u* , d* ) exists in D, such that v is in the value space VS(d*)." -/
structure FacetConds (D : DatatypeMap DS.DV) (I : Interp DS) : Prop where
  facet_vocab : ∀ u d F v, D u = some d → d.FS F v → I.V (.iri F)
  facet_value : ∀ u d F v, D u = some d → d.FS F v → ∃ u' d', D u' = some d' ∧ d'.VS v

/-- Section 4.2: "A D-interpretation I of V with respect to D", which "has to meet all the
semantic conditions for ground graphs and blank nodes, those for RDF interpretations and RDFS
interpretations, and the 'general semantic conditions for datatypes'", extended to a
"D-interpretation with facets" ("it will always be assumed from now on that any
D-interpretation I is a D-interpretation with facets"). -/
structure DInterp (DS : DatatypeSpec) (D : DatatypeMap DS.DV) extends Interp DS where
  simpleC : SimpleConds toInterp
  rdfC : RdfConds toInterp
  rdfsC : RdfsConds toInterp
  dC : DConds D toInterp
  facetC : FacetConds D toInterp

end RdfSem

/-! ## Basic facts about the parts of the universe -/

section Parts
variable {DS : DatatypeSpec} {D : DatatypeMap DS.DV} (I : DInterp DS D)

/-- Table 4.1 agrees with the tuple: the parts named IR, LV and IP in Table 4.1 are the
universe, LV and IP of the D-interpretation (by the RDF and RDFS semantic conditions). -/
theorem table41_agrees_with_tuple :
    (∀ x, I.IRpart x) ∧ (∀ x, I.LVpart x ↔ I.LV x) ∧ (∀ x, I.IPpart x ↔ I.IP x) :=
  ⟨I.rdfsC.IR_res, fun x => (I.rdfsC.LV_lit x).symm, fun x => (I.rdfC.IP_iff x).symm⟩

/-- A ground triple of IRIs holds iff the IRIs are in V and the relation holds. -/
theorem holdsG_tr_iff (s p o : IRI) :
    I.holdsG (tr s p o) ↔ (I.V (.iri s) ∧ I.V (.iri p) ∧ I.V (.iri o)) ∧
      I.IP (I.IS p) ∧ I.IEXT (I.IS p) (I.IS s) (I.IS o) := by
  constructor
  · intro h
    have h' := h (fun _ => I.IS s)
    simp only [Interp.holds, tr, Interp.inV, Interp.den] at h'
    exact ⟨⟨h'.1, h'.2.1, h'.2.2.1⟩, h'.2.2.2⟩
  · intro h A
    simp only [Interp.holds, tr, Interp.inV, Interp.den]
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

/-- Ground triples from the RDF/RDFS axioms give the relation. -/
theorem ext_of_holdsG {s p o : IRI} (h : I.holdsG (tr s p o)) : I.ext p (I.IS s) (I.IS o) :=
  ((holdsG_tr_iff I s p o).1 h).2.2

/-- rdf:type relates only classes: (x, c) ∈ IEXT(I(rdf:type)) implies c ∈ IC (from the RDFS
axiomatic triple "rdf:type rdfs:range rdfs:Class"). -/
theorem ICEXT_class {c x : I.U} (h : I.ICEXT c x) : I.IC c := by
  have hax : I.holdsG (tr (rdf .type) (rdfs .range) (rdfs .Class)) :=
    I.rdfsC.axioms _ (by simp [rdfsAxioms])
  exact I.rdfsC.range _ _ _ _ (ext_of_holdsG I hax) h

/-- Every individual in the domain of a property is in IP (from `IEXT_dom`). -/
theorem IP_of_IEXT {p x y : I.U} (h : I.IEXT p x y) : I.IP p := I.IEXT_dom p x y h

/-- rdf:nil is a sequence (of length 0) and a member of ISEQ (RDF axiom "rdf:nil rdf:type
rdf:List"). -/
theorem nil_ISEQ : I.ISEQ (I.IS (rdf .nil)) := by
  have hax : I.holdsG (tr (rdf .nil) (rdf .type) (rdf .List)) :=
    I.rdfC.axioms _ (by simp [rdfAxioms])
  exact ext_of_holdsG I hax

/-- rdfs:Class is a class (rdfs-valid triple "rdfs:Class rdf:type rdfs:Class"). -/
theorem IC_rdfsClass : I.IC (I.IS (rdfs .Class)) := by
  have hax : I.holdsG (tr (rdfs .subClassOf) (rdfs .domain) (rdfs .Class)) :=
    I.rdfsC.axioms _ (by simp [rdfsAxioms])
  have hax2 : I.holdsG (tr (rdfs .Datatype) (rdfs .subClassOf) (rdfs .Class)) :=
    I.rdfsC.axioms _ (by simp [rdfsAxioms])
  exact ICEXT_class I (I.rdfsC.domain _ _ _ _ (ext_of_holdsG I hax) (ext_of_holdsG I hax2))

/-- RDF Semantics 3.1, the two rdf:XMLLiteral conditions of an RDF interpretation: "If
"xxx"^^rdf:XMLLiteral is in V and xxx is a well-typed XML literal string, then
IL("xxx"^^rdf:XMLLiteral) is the XML value of xxx; IL("xxx"^^rdf:XMLLiteral) is in LV;
IEXT(I(rdf:type)) contains <IL("xxx"^^rdf:XMLLiteral), I(rdf:XMLLiteral)>" and "If ... xxx is an
ill-typed XML literal string, then IL("xxx"^^rdf:XMLLiteral) is not in LV; IEXT(I(rdf:type))
does not contain <IL("xxx"^^rdf:XMLLiteral), I(rdf:XMLLiteral)>". They follow from the
datatype conditions (`DConds`) because rdf:XMLLiteral is in every OWL 2 RDF-Based datatype map
(Table 3.3); "well-typed" is "in the lexical space" and the "XML value" is L2V of the
parameter datatype `DS.spec .XMLLiteral`. -/
theorem rdf_xmlLiteral_conds (hD : IsOwl2DatatypeMap DS D) (s : String)
    (hV : I.V (.lit (.typed s (xsd .XMLLiteral)))) :
    ((DS.spec .XMLLiteral).LS s →
      I.IL s (xsd .XMLLiteral) = I.dv ((DS.spec .XMLLiteral).L2V s) ∧
      I.LV (I.IL s (xsd .XMLLiteral)) ∧ I.cext (xsd .XMLLiteral) (I.IL s (xsd .XMLLiteral))) ∧
    (¬ (DS.spec .XMLLiteral).LS s →
      ¬ I.LV (I.IL s (xsd .XMLLiteral)) ∧
      ¬ I.cext (xsd .XMLLiteral) (I.IL s (xsd .XMLLiteral))) := by
  have hd := hD.2 .XMLLiteral
  have hk := I.dC.IL_known _ _ s (xsd .XMLLiteral) hd hV rfl
  have hext := I.dC.ext_VS _ _ hd (I.IL s (xsd .XMLLiteral))
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have heq := hk.1 hs
    have hVS := (DS.spec_wf .XMLLiteral).l2v_mem s hs
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]; exact I.dC.VS_LV _ _ hd _ hVS
    · exact hext.2 ⟨_, hVS, heq⟩
  · refine ⟨hk.2 hs, fun hc => ?_⟩
    obtain ⟨v, hv, he⟩ := hext.1 hc
    exact hk.2 hs (he ▸ I.dC.VS_LV _ _ hd v hv)

end Parts

end Owl2Verify.SemWeb.Full.OwlRdfBasedFull
