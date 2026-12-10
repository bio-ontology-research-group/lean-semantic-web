/-!
  Owl2Verify.SemWeb.OwlStructural

  Audit of the parts of the W3C OWL 2 Structural Specification (Second Edition,
  11 Dec 2012), OWL 2 Direct Semantics and OWL 2 Conformance that the original
  audit did not cover (Section 11.2 regularity and equivalent-role collapsing are
  out of scope here; see `Owl2Verify/Section11.lean`).

  Contents
  * Part A  Simple object property expressions (Syntax 11.1) and n-ary
            `EquivalentObjectProperties`: the literal definition of the property
            hierarchy relation `→` only fires on two-argument equivalence axioms.
  * Part B  Theorem DS1 (Direct Semantics, informative Section 3) is false as stated when an
            ontology defines a datatype that the larger datatype map D' also contains.
  * Part C  The datatype-map 6-tuple (Direct Semantics 2.1) uses one facet function
            `⋅FS` for all datatypes; with owl:real and xsd:integer both in the map
            the literal requirements on `⋅FS` are unsatisfiable (notational only).
  * Part D  Anonymous-individual restriction, third condition (Syntax 11.2): the
            normative text, read as written, rejects the informative positive example.
  * Part E  (positive) xsd:dateTime order of Syntax 4.7: strict partial order,
            agrees with XSD 1.1 D.2.1, and the spec's worked examples are correct.
  * Part F  (positive) xsd:float signed zeros / NaN: identity vs equality as
            stated in Syntax 4.2.

  Self-contained: core Lean 4 only; no `sorry`, `axiom`, `native_decide`.
-/

namespace Owl2Verify.SemWeb.OwlStructural

/-! ## Part A: simple roles and n-ary EquivalentObjectProperties

Spec (Syntax 11.1), the relation `→`:
"if Ax contains an axiom EquivalentObjectProperties( OPE1 OPE2 ), then OPE1 → OPE2
 and OPE2 → OPE1 hold".
The grammar (Syntax 9.2.2) allows `EquivalentObjectProperties( OPE1 ... OPEn )`, n ≥ 2,
and no normative text says an n-ary axiom abbreviates its binary pairs.

Modelling simplifications: object properties are natural numbers; owl:topObjectProperty
and owl:bottomObjectProperty are not modelled (the witness does not use them); only the
axiom types that matter for `→`, for "composite", and for the simple-role restriction
are modelled. -/

inductive OPE where
  | pos (r : Nat)
  | neg (r : Nat)
  deriving DecidableEq, Repr

/-- `INV(OPE)` (Syntax 11.1). -/
def OPE.inv : OPE → OPE
  | .pos r => .neg r
  | .neg r => .pos r

inductive RAx where
  | sub (a b : OPE)                 -- SubObjectPropertyOf( a b )
  | chain (l : List OPE) (sup : OPE) -- SubObjectPropertyOf( ObjectPropertyChain( l ) sup ), |l| ≥ 2
  | equiv (l : List OPE)            -- EquivalentObjectProperties( l ), |l| ≥ 2
  | inverse (a b : OPE)             -- InverseObjectProperties( a b )
  | sym (a : OPE)                   -- SymmetricObjectProperty( a )
  | trans (a : OPE)                 -- TransitiveObjectProperty( a )
  | functional (a : OPE)            -- FunctionalObjectProperty( a ): needs simple a
  | maxCardIn (n : Nat) (a : OPE)   -- an axiom containing ObjectMaxCardinality( n a ): needs simple a
  deriving DecidableEq, Repr

/-- "composite" (Syntax 11.1), without the top/bottom clause. -/
def compositeIn (Ax : List RAx) (o : OPE) : Prop :=
  ∃ ax ∈ Ax, ax = .trans o ∨ ax = .trans o.inv ∨
    (∃ l, l.length > 1 ∧ (ax = .chain l o ∨ ax = .chain l o.inv))

/-- Base edges of `→`, LITERAL reading: the equivalence clause matches only axioms
    of the form `EquivalentObjectProperties( OPE1 OPE2 )`. -/
def baseEdgesLit : RAx → List (OPE × OPE)
  | .sub a b => [(a, b)]
  | .equiv [a, b] => [(a, b), (b, a)]
  | .inverse a b => [(a, b.inv), (b.inv, a)]
  | .sym a => [(a, a.inv)]
  | _ => []

/-- All ordered pairs of distinct list members. -/
def pairs : List OPE → List (OPE × OPE)
  | [] => []
  | x :: xs => (xs.flatMap fun y => [(x, y), (y, x)]) ++ pairs xs

/-- Base edges of `→`, PAIRWISE reading: an n-ary equivalence contributes all pairs
    (what the OWL API's `OWLObjectPropertyManager.getPropertyHierarchy` does). -/
def baseEdgesPair : RAx → List (OPE × OPE)
  | .equiv l => pairs l
  | ax => baseEdgesLit ax

/-- Last clause of `→`: "if OPE1 → OPE2 holds, then INV(OPE1) → INV(OPE2) holds as well".
    Closing once under INV suffices because INV is an involution. -/
def edgesOf (base : RAx → List (OPE × OPE)) (Ax : List RAx) : List (OPE × OPE) :=
  let b := Ax.flatMap base
  b ++ b.map fun e => (e.1.inv, e.2.inv)

/-- Reflexive-transitive closure `→*` of an edge list. -/
inductive Star (E : List (OPE × OPE)) : OPE → OPE → Prop where
  | refl (x : OPE) : Star E x x
  | tail {x y z : OPE} : Star E x y → (y, z) ∈ E → Star E x z

/-- "OPE is simple in Ax if, for each OPE' such that OPE' →* OPE holds, OPE' is not
    composite" (Syntax 11.1), parametric in the reading of `→`. -/
def simpleIn (base : RAx → List (OPE × OPE)) (Ax : List RAx) (o : OPE) : Prop :=
  ∀ o', Star (edgesOf base Ax) o' o → ¬ compositeIn Ax o'

/-- Restriction on Simple Roles (Syntax 11.2), for the modelled axiom types. -/
def simpleRoleRestriction (base : RAx → List (OPE × OPE)) (Ax : List RAx) : Prop :=
  ∀ ax ∈ Ax, (∀ a, ax = .functional a → simpleIn base Ax a) ∧
              (∀ n a, ax = .maxCardIn n a → simpleIn base Ax a)

/-- If no edge ends in `y`, only `y` itself reaches `y`. -/
theorem star_no_incoming {E : List (OPE × OPE)} {x y : OPE}
    (h : ∀ e ∈ E, e.2 ≠ y) (hs : Star E x y) : x = y := by
  cases hs with
  | refl => rfl
  | tail _ hyz => exact absurd rfl (h _ hyz)

/-- r = 0, s = 1, t = 2. -/
def r : OPE := .pos 0
def s : OPE := .pos 1
def t : OPE := .pos 2

/-- Witness: EquivalentObjectProperties( r s t ), TransitiveObjectProperty( t ),
    FunctionalObjectProperty( r ) (a ≤1 restriction on a role equal to a transitive one). -/
def AxA : List RAx := [.equiv [r, s, t], .trans t, .functional r]

theorem AxA_lit_edges_empty : edgesOf baseEdgesLit AxA = [] := by decide

theorem r_not_composite : ¬ compositeIn AxA r := by
  intro ⟨ax, hax, h⟩
  simp [AxA] at hax
  rcases hax with rfl | rfl | rfl <;>
    rcases h with h | h | ⟨l, _, h | h⟩ <;> simp_all [r, t, OPE.inv]

/-- LITERAL reading: `r` is simple, so the ontology passes the simple-role restriction.
    (Only the Simple Roles restriction is modelled. The 11.2 property-hierarchy
    restriction is also met, because `→` is empty and there are no chains, so the empty
    order works; this is argued here, not formalised.) -/
theorem AxA_r_simple_literal : simpleIn baseEdgesLit AxA r := by
  intro o' hs
  have : o' = r := star_no_incoming (by rw [AxA_lit_edges_empty]; simp) hs
  subst this; exact r_not_composite

theorem AxA_passes_literal : simpleRoleRestriction baseEdgesLit AxA := by
  intro ax hax
  simp [AxA] at hax
  rcases hax with rfl | rfl | rfl
  · exact ⟨(by intro a h; cases h), (by intro n a h; cases h)⟩
  · exact ⟨(by intro a h; cases h), (by intro n a h; cases h)⟩
  · refine ⟨?_, (by intro n a h; cases h)⟩
    intro a h; cases h; exact AxA_r_simple_literal

theorem t_composite : compositeIn AxA t := ⟨.trans t, by simp [AxA], Or.inl rfl⟩

/-- PAIRWISE reading: `t → r`, `t` composite, hence `r` is not simple and the
    ontology is rejected. -/
theorem AxA_r_not_simple_pairwise : ¬ simpleIn baseEdgesPair AxA r := by
  intro h
  have he : (t, r) ∈ edgesOf baseEdgesPair AxA := by decide
  exact h t (Star.tail (Star.refl t) he) t_composite

theorem AxA_fails_pairwise : ¬ simpleRoleRestriction baseEdgesPair AxA := by
  intro h
  exact AxA_r_not_simple_pairwise ((h (.functional r) (by simp [AxA])).1 r rfl)

/-- Direct Semantics (Table 6) for the axioms used: n-ary equivalence is pairwise
    equality of extensions; transitivity as usual. -/
def evalOPE {D : Type} (I : Nat → D → D → Prop) : OPE → D → D → Prop
  | .pos n, x, y => I n x y
  | .neg n, x, y => I n y x

/-- Semantically `r` IS transitive in every model of the first two axioms: the role on
    which the literal reading allows a functionality / cardinality restriction is
    transitive. Number restrictions on transitive roles make SHN undecidable
    (Horrocks, Sattler, Tobies 1999/2000), so the literal restriction does not
    achieve its stated purpose ("necessary in order to guarantee decidability"). -/
theorem AxA_r_semantically_transitive {D : Type} (I : Nat → D → D → Prop)
    (heq : ∀ a ∈ [r, s, t], ∀ b ∈ [r, s, t], ∀ x y, evalOPE I a x y ↔ evalOPE I b x y)
    (htr : ∀ x y z, evalOPE I t x y → evalOPE I t y z → evalOPE I t x z) :
    ∀ x y z, evalOPE I r x y → evalOPE I r y z → evalOPE I r x z := by
  intro x y z h1 h2
  have e := fun x y => heq r (by simp) t (by simp) x y
  exact (e x z).2 (htr x y z ((e x y).1 h1) ((e y z).1 h2))

/-- General form: for ANY ontology, if the edge list contains nothing ending in `y` or
    in `INV(y)` and `y` is not itself composite, `y` is simple. Adding
    `EquivalentObjectProperties( y y' T )` with fresh `y, y'` never adds such an edge
    under the literal reading, so every cardinality restriction on a transitive `T`
    can be moved onto a "simple" synonym `y`. -/
theorem simple_of_no_incoming (base : RAx → List (OPE × OPE)) (Ax : List RAx) (y : OPE)
    (h : ∀ e ∈ edgesOf base Ax, e.2 ≠ y) (hc : ¬ compositeIn Ax y) : simpleIn base Ax y := by
  intro o' hs
  rw [star_no_incoming h hs]; exact hc

theorem lit_ternary_equiv_no_edges (a b c : OPE) :
    baseEdgesLit (.equiv [a, b, c]) = [] := rfl

/-- RDF round trip. The normative mapping to RDF (Mapping to RDF Graphs, Table 1) writes
    `EquivalentObjectProperties( r s t )` as the triples `r owl:equivalentProperty s`,
    `s owl:equivalentProperty t`, and the reverse mapping reads each triple back as a
    BINARY `EquivalentObjectProperties`. This is the same ontology after the round trip. -/
def AxA_rdf : List RAx := [.equiv [r, s], .equiv [s, t], .trans t, .functional r]

/-- After the RDF round trip the LITERAL reading rejects the ontology: t → s → r and t
    is composite. So the same ontology is in OWL 2 DL as functional-style syntax and not
    after conversion to RDF and back. -/
theorem AxA_rdf_fails_literal : ¬ simpleRoleRestriction baseEdgesLit AxA_rdf := by
  intro h
  have hr := (h (.functional r) (by simp [AxA_rdf])).1 r rfl
  have e1 : (t, s) ∈ edgesOf baseEdgesLit AxA_rdf := by decide
  have e2 : (s, r) ∈ edgesOf baseEdgesLit AxA_rdf := by decide
  exact hr t (Star.tail (Star.tail (Star.refl t) e1) e2)
    ⟨.trans t, by simp [AxA_rdf], Or.inl rfl⟩

/-- Headline for OWLSTRUCT-1: the n-ary form passes and its RDF round trip fails the
    literal Section 11.2 simple-role restriction. -/
theorem AxA_roundtrip_divergence :
    simpleRoleRestriction baseEdgesLit AxA ∧ ¬ simpleRoleRestriction baseEdgesLit AxA_rdf :=
  ⟨AxA_passes_literal, AxA_rdf_fails_literal⟩


/-! ## Part B: Theorem DS1 (Direct Semantics, Section 3) is false as stated

DS1: "Let O1 and O2 be OWL 2 DL ontologies over a vocabulary V and D a datatype map such
that each datatype mentioned in O1 and O2 is rdfs:Literal, a datatype defined in the
respective ontology, or it occurs in NDT. Furthermore, let D' be a datatype map such that
NDT ⊆ NDT', ... and ⋅DT', ⋅LS', and ⋅FS' are extensions ... Then, O1 entails O2 w.r.t. D
if and only if O1 entails O2 w.r.t. D'."

Nothing forbids a datatype defined in O1 from belonging to NDT'. Syntax 11.2 only forbids
redefining datatypes of the OWL 2 datatype map. Section 3 of the Direct Semantics is
marked INFORMATIVE; no normative requirement depends on DS1 (Syntax 11.2 cites it only
as rationale). Repair: add "no datatype defined in O1 or O2 is in NDT'".
Not formalised: DS1's "each datatype mentioned" hypothesis and full OWL 2 DL membership
of O1 (only the first datatype condition of 11.2 is checked, `O1_datatype_restriction`).

Modelling simplifications: data values are `Val`; datatypes are naturals; only data
ranges built from datatypes, rdfs:Literal, complement and intersection; only
DatatypeDefinition axioms plus one unsatisfiable axiom `bottom` standing for
SubClassOf( owl:Thing owl:Nothing ) (unsatisfiable because ΔI is nonempty). Lexical and
facet spaces are not modelled (the witness has no literals or facets), so the DS1
side-conditions NLS = NLS', NFS = NFS' hold vacuously. -/

inductive Val where
  | num (n : Nat)
  | str (n : Nat)
  deriving DecidableEq, Repr

def isNum : Val → Prop
  | .num _ => True
  | .str _ => False

def isStr : Val → Prop
  | .num _ => False
  | .str _ => True

/-- Datatype IRIs: 0 = xsd:integer (OWL 2 datatype map), 1 = ex:dt (not in it). -/
def INT : Nat := 0
def EXDT : Nat := 1

inductive DRange where
  | dt (n : Nat)
  | literal
  | compl (d : DRange)
  | inter (a b : DRange)

/-- A datatype map, reduced to N_DT and the value spaces `⋅DT`. -/
structure DTMap where
  names : List Nat
  vs : Nat → Val → Prop

/-- Data part of an interpretation: ΔD and `⋅DT` on the vocabulary datatypes. -/
structure DInterp where
  dom : Val → Prop
  dtI : Nat → Val → Prop

def evalDR (I : DInterp) : DRange → Val → Prop
  | .dt n, v => I.dtI n v
  | .literal, v => I.dom v
  | .compl d, v => I.dom v ∧ ¬ evalDR I d v
  | .inter a b, v => evalDR I a v ∧ evalDR I b v

/-- Direct Semantics 2.2: ΔD nonempty; `(DT)DT ⊆ ΔD` for each DT in V_DT; `⋅DT` agrees
    with D on N_DT. -/
def IsInterp (M : DTMap) (voc : List Nat) (I : DInterp) : Prop :=
  (∃ v, I.dom v) ∧ (∀ n ∈ voc, ∀ v, I.dtI n v → I.dom v) ∧
  (∀ n ∈ M.names, ∀ v, I.dtI n v ↔ M.vs n v)

inductive DAx where
  | dtDef (n : Nat) (d : DRange)   -- DatatypeDefinition( n d )
  | bottom                         -- SubClassOf( owl:Thing owl:Nothing )

/-- Table 8: DatatypeDefinition( DT DR ) holds iff (DT)DT = (DR)DT. -/
def satDAx (I : DInterp) : DAx → Prop
  | .dtDef n d => ∀ v, I.dtI n v ↔ evalDR I d v
  | .bottom => False

def EntailsWrt (M : DTMap) (voc : List Nat) (O1 O2 : List DAx) : Prop :=
  ∀ I, IsInterp M voc I → (∀ a ∈ O1, satDAx I a) → ∀ a ∈ O2, satDAx I a

/-- D: just xsd:integer. -/
def Dmap : DTMap := ⟨[INT], fun _ => isNum⟩
/-- D': xsd:integer plus an implementation datatype ex:dt whose values are strings. -/
def Dmap' : DTMap := ⟨[INT, EXDT], fun n => if n = EXDT then isStr else isNum⟩

def vocB : List Nat := [INT, EXDT]
/-- O1 = { Declaration( Datatype( ex:dt ) ), DatatypeDefinition( ex:dt xsd:integer ) }. -/
def O1 : List DAx := [.dtDef EXDT (.dt INT)]
/-- O2 = { SubClassOf( owl:Thing owl:Nothing ) }. -/
def O2 : List DAx := [.bottom]

/-- DS1 hypotheses on D, D': N_DT ⊆ N_DT' and ⋅DT' extends ⋅DT. -/
theorem DS1_hyp_extension :
    (∀ n ∈ Dmap.names, n ∈ Dmap'.names) ∧
    (∀ n ∈ Dmap.names, ∀ v, Dmap.vs n v ↔ Dmap'.vs n v) := by
  refine ⟨by decide, ?_⟩
  intro n hn v
  simp [Dmap] at hn; subst hn
  simp [Dmap, Dmap', INT, EXDT]

/-- Syntax 11.2 "Restrictions on Datatypes", first condition, for O1: each datatype is
    exactly one of rdfs:Literal / in the OWL 2 datatype map / defined once. -/
def owl2Map : List Nat := [INT]
def definedIn (O : List DAx) (n : Nat) : Nat :=
  (O.filter fun a => match a with | .dtDef m _ => m == n | .bottom => false).length

theorem O1_datatype_restriction :
    (INT ∈ owl2Map ∧ definedIn O1 INT = 0) ∧ (EXDT ∉ owl2Map ∧ definedIn O1 EXDT = 1) := by
  decide

/-- w.r.t. D, O1 does not entail O2 (O1 has a model). -/
theorem DS1_not_entails_D : ¬ EntailsWrt Dmap vocB O1 O2 := by
  intro h
  let I : DInterp := ⟨fun _ => True, fun _ => isNum⟩
  have hI : IsInterp Dmap vocB I := by
    refine ⟨⟨.num 0, trivial⟩, fun _ _ _ _ => trivial, ?_⟩
    intro n _ v; exact Iff.rfl
  have hs : ∀ a ∈ O1, satDAx I a := by
    intro a ha; simp [O1] at ha; subst ha
    intro v; exact Iff.rfl
  exact h I hI hs .bottom (by simp [O2])

/-- w.r.t. D', O1 is inconsistent, hence entails O2. -/
theorem DS1_entails_D' : EntailsWrt Dmap' vocB O1 O2 := by
  intro I hI hs
  exfalso
  have hdef := hs (.dtDef EXDT (.dt INT)) (by simp [O1]) (.str 0)
  have hEX := hI.2.2 EXDT (by simp [Dmap', EXDT]) (.str 0)
  have hINT := hI.2.2 INT (by simp [Dmap', INT]) (.num 0)
  have hINTs := hI.2.2 INT (by simp [Dmap', INT]) (.str 0)
  simp [Dmap', EXDT, INT, isStr, isNum, evalDR] at hEX hINTs hdef
  exact hINTs (hdef.1 hEX)

/-- Headline: the conclusion of Theorem DS1 fails on a pair (D, D') and OWL 2 DL
    ontologies O1, O2 meeting its hypotheses. -/
theorem DS1_counterexample :
    ¬ (EntailsWrt Dmap vocB O1 O2 ↔ EntailsWrt Dmap' vocB O1 O2) := by
  intro h; exact DS1_not_entails_D (h.2 DS1_entails_D')


/-! ## Part C: one facet function `⋅FS` for all datatypes is unsatisfiable

Direct Semantics 2.1: "For each datatype DT ∈ NDT and each pair ( F , v ) ∈ NFS(DT), the
interpretation function ⋅FS assigns to ( F , v ) the set ( F , v )FS ⊆ (DT)DT." and "If,
however, D contains a datatype DT from the OWL 2 datatype map, then ... ( F , v )FS for
each ( F , v ) ∈ NFS(DT) are required to coincide with the definitions for DT in the OWL
2 datatype map."

(xsd:minInclusive, 5) lies in the facet space of owl:real (Syntax Table 4) and of
xsd:integer (XSD 1.1). The OWL 2 map sends it to {x ∈ ℝ | x ≥ 5} for owl:real and to
{x ∈ ℤ | x ≥ 5} for xsd:integer; a single `⋅FS` cannot be both. (Table 4 alone already
conflicts: owl:real and owl:rational map the same pair to different sets.)
The defect is NOTATIONAL: Table 3 intersects every facet set with (DT)DT, so indexing
`⋅FS` by DT, or dropping "⊆ (DT)DT" and taking the widest set, repairs it without changing
any entailment.

Modelling: numbers are halves `n/2` (`HVal n` means n/2), enough to separate the two sets
(5.5 = 11/2). owl:real's value space is restricted to these halves, which only makes the
two required sets more alike; they still differ. -/

abbrev HVal := Int
def realVS : HVal → Prop := fun _ => True
def intVS : HVal → Prop := fun x => x % 2 = 0

inductive Facet where
  | minInclusive
  deriving DecidableEq

/-- OWL 2 datatype map definitions (Syntax Table 4 for owl:real, XSD for xsd:integer). -/
def realMinIncl (v x : HVal) : Prop := realVS x ∧ x ≥ v
def intMinIncl (v x : HVal) : Prop := intVS x ∧ x ≥ v

/-- Requirements of Direct Semantics 2.1 on a single, datatype-independent `⋅FS`
    at the pair (xsd:minInclusive, 5) (i.e. `10` in half units). -/
def FSOk (FS : Facet × HVal → HVal → Prop) : Prop :=
  (∀ x, FS (.minInclusive, 10) x ↔ realMinIncl 10 x) ∧
  (∀ x, FS (.minInclusive, 10) x ↔ intMinIncl 10 x)

theorem FS_unsatisfiable : ¬ ∃ FS, FSOk FS := by
  intro ⟨FS, h1, h2⟩
  have a := (h1 11).2 ⟨trivial, by decide⟩
  have b := ((h2 11).1 a).1
  simp [intVS] at b

/-- Repair: index the facet function by the datatype, `( F , v )FS_DT`. -/
theorem FS_indexed_satisfiable :
    ∃ FS : Bool → Facet × HVal → HVal → Prop,
      (∀ x, FS true (.minInclusive, 10) x ↔ realMinIncl 10 x) ∧
      (∀ x, FS false (.minInclusive, 10) x ↔ intMinIncl 10 x) :=
  ⟨fun b p x => if b then realMinIncl p.2 x else intMinIncl p.2 x,
   fun _ => by simp, fun _ => by simp⟩


/-! ## Part D: anonymous-individual restriction, third condition (Syntax 11.2)

Spec: "each tree in F contains at least one anonymous individual _:x such that the set
Ax contains at most one assertion of the form ObjectPropertyAssertion( OPE _:x a ) or
ObjectPropertyAssertion( OPE a _:x ) with a a named individual."

Condition 3 is normative; the example is informative ("The examples in this document are
informative"), so a checker following the text must reject the example. The per-named
reading is unwritten; the literal reading is the natural parse (the same wording in
condition 2 counts over all OPE and both directions). Same conflict in the 2009 edition.
The spec's own example directly below (Francis/_:a1/Meg/Chris/Stewie) is presented as
satisfying the restrictions ("Unlike in the previous example, the following ontology
does not satisfy ..."), but `_:a1`, the only vertex of its only tree, occurs in four
such assertions.

Modelling: only ObjectPropertyAssertions are modelled; properties are naturals; the
forest test peels vertices of degree ≤ 1 (a standard acyclicity test for multigraphs
without self-loops; used here only as an executable check on the three spec examples,
no general correctness proof). The partition into trees is passed explicitly; for the
Francis example F has one vertex and no edges, so the only tree is `[1]`. -/

inductive Ind where
  | named (n : Nat)
  | anon (n : Nat)
  deriving DecidableEq, Repr

def Ind.isNamed : Ind → Bool
  | .named _ => true
  | .anon _ => false

structure OPA where
  p : Nat
  s : Ind
  o : Ind
  deriving DecidableEq, Repr

def anonEdges (ax : List OPA) : List (Nat × Nat) :=
  ax.filterMap fun a => match a.s, a.o with
    | .anon x, .anon y => some (x, y)
    | _, _ => none

def anonVerts (ax : List OPA) : List Nat :=
  (ax.flatMap fun a =>
    (match a.s with | .anon x => [x] | _ => []) ++ (match a.o with | .anon y => [y] | _ => [])).eraseDups

def touches (v : Nat) (e : Nat × Nat) : Bool := e.1 == v || e.2 == v

def deg (es : List (Nat × Nat)) (v : Nat) : Nat := (es.filter (touches v)).length

def peel : Nat → List Nat → List (Nat × Nat) → Bool
  | 0, vs, _ => vs.isEmpty
  | fuel + 1, vs, es =>
    match vs.find? (fun v => decide (deg es v ≤ 1)) with
    | none => vs.isEmpty
    | some v => peel fuel (vs.erase v) (es.filter fun e => !touches v e)

/-- Condition 1: F is a forest. -/
def cond1 (ax : List OPA) : Bool :=
  (anonEdges ax).all (fun e => e.1 != e.2) &&
    peel (anonVerts ax).length (anonVerts ax) (anonEdges ax)

def between (x y : Ind) (a : OPA) : Bool := (a.s == x && a.o == y) || (a.s == y && a.o == x)

/-- Condition 2: at most one assertion per edge of F. -/
def cond2 (ax : List OPA) : Bool :=
  (anonEdges ax).all fun e => decide ((ax.filter (between (.anon e.1) (.anon e.2))).length ≤ 1)

/-- Condition 3, LITERAL reading: total number of assertions linking `_:x` with any
    named individual is ≤ 1. -/
def okLit (ax : List OPA) (x : Nat) : Bool :=
  decide ((ax.filter fun a => (a.s == .anon x && a.o.isNamed) || (a.o == .anon x && a.s.isNamed)).length ≤ 1)

/-- Condition 3, PER-NAMED reading: for each named `a`, at most one assertion links `_:x`
    and `a`. -/
def okPerNamed (ax : List OPA) (x : Nat) : Bool :=
  (ax.filterMap fun a => if a.s.isNamed then some a.s else if a.o.isNamed then some a.o else none).all
    fun a => decide ((ax.filter (between (.anon x) a)).length ≤ 1)

def cond3 (ok : List OPA → Nat → Bool) (ax : List OPA) (trees : List (List Nat)) : Bool :=
  trees.all fun tr => tr.any (ok ax)

/-- Spec example (Syntax 11.2): hasChild = 0; Francis 0, Meg 1, Chris 2, Stewie 3; _:a1 = 1. -/
def exFrancis : List OPA :=
  [⟨0, .named 0, .anon 1⟩, ⟨0, .anon 1, .named 1⟩, ⟨0, .anon 1, .named 2⟩, ⟨0, .anon 1, .named 3⟩]

theorem exFrancis_F : anonVerts exFrancis = [1] ∧ anonEdges exFrancis = [] := by decide

theorem exFrancis_cond12 : cond1 exFrancis = true ∧ cond2 exFrancis = true := by decide

/-- Headline: the literal reading rejects the spec's positive example; the per-named
    reading accepts it. -/
theorem exFrancis_readings_differ :
    cond3 okLit exFrancis [[1]] = false ∧ cond3 okPerNamed exFrancis [[1]] = true := by
  decide

/-- The spec's two negative examples are rejected by conditions 1 / 2 (sanity check). -/
def exCycle : List OPA := [⟨0, .anon 1, .anon 2⟩, ⟨0, .anon 2, .anon 3⟩, ⟨0, .anon 3, .anon 1⟩]
def exDiamond : List OPA := [⟨0, .anon 1, .anon 2⟩, ⟨1, .anon 1, .anon 2⟩]

theorem negative_examples_rejected :
    cond1 exCycle = false ∧ (cond1 exDiamond && cond2 exDiamond) = false := by decide


/-! ## Part E (positive): xsd:dateTime order, Syntax 4.7 vs XSD 1.1 D.2.1

An instant is `⟨t, tz⟩`: for `tz = some o`, `t` is the timeOnTimeline in minutes (UTC)
and `o` the remembered offset; for `tz = none`, `t` is the timeOnTimeline computed as
if the value were UTC. Offsets range over ±14:00 = ±840 minutes.
Modelling: minutes instead of seconds; leap seconds absent as in XSD 1.1. -/

structure Inst where
  t : Int
  tz : Option Int
  deriving DecidableEq, Repr

/-- Syntax 4.7: same kind → compare timeOnTimeline; T1 (with tz) < T2 (without) iff
    T1 < T2low (= T2 at +14:00, i.e. t − 840); T2 < T1 iff T2high (= T2 at −14:00,
    i.e. t + 840) < T1. -/
def owlLt (a b : Inst) : Prop :=
  match a.tz, b.tz with
  | some _, some _ => a.t < b.t
  | none, none => a.t < b.t
  | some _, none => a.t < b.t - 840
  | none, some _ => a.t + 840 < b.t

/-- Equality: same timeOnTimeline and same kind (mixed values are never equal). -/
def owlEq (a b : Inst) : Prop :=
  match a.tz, b.tz with
  | some _, some _ => a.t = b.t
  | none, none => a.t = b.t
  | _, _ => False

/-- XSD 1.1 D.2.1: "ordered the same as their timeOnTimeline values, except that if one
    value's timezoneOffset is absent and the other's is not, and using maximum and
    minimum timezoneOffset values for the one whose timezoneOffset is actually absent
    changes the resulting (strict) inequality, the original two values are
    incomparable." So mixed a < b iff a < b under both imputations. -/
def xsdLt (a b : Inst) : Prop :=
  match a.tz, b.tz with
  | some _, none => a.t < b.t - 840 ∧ a.t < b.t + 840
  | none, some _ => a.t - 840 < b.t ∧ a.t + 840 < b.t
  | _, _ => a.t < b.t

theorem owlLt_iff_xsdLt (a b : Inst) : owlLt a b ↔ xsdLt a b := by
  rcases a with ⟨ta, _ | oa⟩ <;> rcases b with ⟨tb, _ | ob⟩ <;>
    simp [owlLt, xsdLt] <;> omega

theorem owlLt_irrefl (a : Inst) : ¬ owlLt a a := by
  rcases a with ⟨ta, _ | oa⟩ <;> simp [owlLt]

theorem owlLt_trans (a b c : Inst) : owlLt a b → owlLt b c → owlLt a c := by
  rcases a with ⟨ta, _ | oa⟩ <;> rcases b with ⟨tb, _ | ob⟩ <;> rcases c with ⟨tc, _ | oc⟩ <;>
    simp [owlLt] <;> omega

/-- `<` and `=` never overlap, so "x = v or x > v" (Table 4 style minInclusive) is a
    well-defined weak order. -/
theorem owlLt_not_eq (a b : Inst) : owlLt a b → ¬ owlEq a b := by
  rcases a with ⟨ta, _ | oa⟩ <;> rcases b with ⟨tb, _ | ob⟩ <;> simp [owlLt, owlEq] <;> omega

def minIncl (v x : Inst) : Prop := owlEq x v ∨ owlLt v x
def maxExcl (v x : Inst) : Prop := owlLt x v

instance (a b : Inst) : Decidable (owlLt a b) := by
  unfold owlLt; split <;> infer_instance
instance (a b : Inst) : Decidable (owlEq a b) := by
  unfold owlEq; split <;> infer_instance

/-- Minutes since 1956-01-01T00:00Z. v = "1956-01-01T04:00:00-05:00" = 09:00Z. -/
def vEx : Inst := ⟨540, some (-300)⟩
def x10Z : Inst := ⟨600, some 0⟩
def x10local : Inst := ⟨600, none⟩

/-- The spec's worked example: the restriction contains "1956-01-01T10:00:00Z" but not
    "1956-01-01T10:00:00"; the latter is incomparable with v, so it is in neither
    minInclusive v nor maxExclusive v. -/
theorem dateTime_spec_example :
    minIncl vEx x10Z ∧ ¬ minIncl vEx x10local ∧ ¬ maxExcl vEx x10local := by
  unfold minIncl maxExcl; decide

/-- Peter's birth dates (minutes since 1956-06-25T00:00Z): 04:00-05:00 and 10:00+01:00
    are both 09:00Z: equal but not identical, as Syntax 4.7 says. -/
theorem dateTime_equal_not_identical :
    owlEq ⟨540, some (-300)⟩ ⟨540, some 60⟩ ∧ (⟨540, some (-300)⟩ : Inst) ≠ ⟨540, some 60⟩ := by
  decide


/-! ## Part F (positive): xsd:float zeros and NaN (Syntax 4.2, XSD 1.1 3.3.4)

Counting in the Direct Semantics uses identity of data values; facets use equality.
Modelling: finite non-zero floats abstracted to nonzero integers. -/

inductive FV where
  | nan | pz | nz | pinf | ninf
  | fin (n : Int)
  deriving DecidableEq, Repr

/-- XSD 1.1: "Equality is identity, except that 0 = −0 ... and NaN ≠ NaN". -/
def fEq : FV → FV → Bool
  | .nan, _ => false
  | _, .nan => false
  | .pz, .nz => true
  | .nz, .pz => true
  | a, b => decide (a = b)

def fNum : FV → Option Int
  | .pz | .nz => some 0
  | .fin n => some n
  | _ => none

/-- Order on the non-NaN, finite part (enough for the [-1,1] example). -/
def fLe (a b : FV) : Bool :=
  match fNum a, fNum b with
  | some x, some y => decide (x ≤ y)
  | _, _ => false

def inClosed (lo hi x : FV) : Bool := fLe lo x && fLe x hi

/-- Values of a functional property, counted by identity (Table 4, #). -/
def distinctCount (l : List FV) : Nat := l.eraseDups.length

theorem float_zeros :
    fEq .pz .nz = true ∧ distinctCount [.pz, .nz] = 2 ∧
    inClosed (.fin (-1)) (.fin 1) .pz = true ∧ inClosed (.fin (-1)) (.fin 1) .nz = true := by
  decide

theorem float_nan :
    fEq .nan .nan = false ∧ distinctCount [.nan, .nan] = 1 := by decide

/-! ## Repairs (see `audit/semweb/repairs/owl-structural.md`) -/

/-! ### OWLSTRUCT-1 repair: "if Ax contains an axiom EquivalentObjectProperties( OPE1 ...
OPEn ), then OPEi → OPEj holds for each 1 ≤ i ≤ n and each 1 ≤ j ≤ n" = `baseEdgesPair`. -/

theorem mem_pairs {a b : OPE} : ∀ {l : List OPE}, a ∈ l → b ∈ l → a ≠ b → (a, b) ∈ pairs l
  | [], ha, _, _ => by cases ha
  | x :: xs, ha, hb, hne => by
    simp only [pairs, List.mem_append, List.mem_flatMap, List.mem_cons,
      Prod.mk.injEq]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hne
      · exact Or.inl ⟨b, hb', Or.inl ⟨rfl, rfl⟩⟩
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inl ⟨a, ha', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact Or.inr (mem_pairs ha' hb' hne)

/-- General: under the repaired rule, any member of an equivalence axiom that also
    contains a composite member is NOT simple. This excludes the whole class of
    witnesses (moving a cardinality restriction onto a synonym of a transitive role,
    whatever the arity of the equivalence). -/
theorem repair_equiv_member_not_simple (Ax : List RAx) (l : List OPE) (hl : RAx.equiv l ∈ Ax)
    (a c : OPE) (ha : a ∈ l) (hc : c ∈ l) (hne : c ≠ a) (hcomp : compositeIn Ax c) :
    ¬ simpleIn baseEdgesPair Ax a := by
  intro h
  have he : (c, a) ∈ edgesOf baseEdgesPair Ax := by
    simp only [edgesOf, List.mem_append]
    exact Or.inl (List.mem_flatMap.2 ⟨_, hl, mem_pairs hc ha hne⟩)
  exact h c (Star.tail (Star.refl c) he) hcomp

/-- Witness: the repaired check rejects both the n-ary form and its RDF split, so the
    round trip no longer changes OWL 2 DL membership on the witness. -/
theorem repair_roundtrip_agrees :
    ¬ simpleRoleRestriction baseEdgesPair AxA ∧ ¬ simpleRoleRestriction baseEdgesPair AxA_rdf := by
  refine ⟨AxA_fails_pairwise, ?_⟩
  intro h
  have hr := (h (.functional r) (by simp [AxA_rdf])).1 r rfl
  have e1 : (t, s) ∈ edgesOf baseEdgesPair AxA_rdf := by decide
  have e2 : (s, r) ∈ edgesOf baseEdgesPair AxA_rdf := by decide
  exact hr t (Star.tail (Star.tail (Star.refl t) e1) e2)
    ⟨.trans t, by simp [AxA_rdf], Or.inl rfl⟩

/-- Positive example kept: a ternary equivalence without transitivity or chains still
    passes the repaired check. -/
def AxA_ok : List RAx := [.equiv [r, s, t], .functional r]

theorem repair_keeps_positive : simpleRoleRestriction baseEdgesPair AxA_ok := by
  have nc : ∀ o, ¬ compositeIn AxA_ok o := by
    intro o ⟨ax, hax, h⟩
    simp [AxA_ok] at hax
    rcases hax with rfl | rfl <;> rcases h with h | h | ⟨l, _, h | h⟩ <;> cases h
  intro ax hax
  exact ⟨fun a _ o' _ => nc o', fun n a _ o' _ => nc o'⟩

/-- Gap closed: the witness contains no property chains, so the third condition of the
    11.2 property-hierarchy restriction is vacuous, and with `→` empty the empty order
    satisfies the other two conditions. -/
theorem AxA_no_chains : ∀ ax ∈ AxA, ∀ l o, ax ≠ RAx.chain l o := by
  intro ax hax l o
  simp [AxA] at hax
  rcases hax with rfl | rfl | rfl <;> simp

/-! ### OWLSTRUCT-2 repair: add to DS1's hypotheses "and no datatype defined in O1 or O2
belongs to NDT'". -/

/-- The counterexample violates the repaired hypothesis. -/
theorem repair_DS1_witness_excluded : EXDT ∈ Dmap'.names ∧ definedIn O1 EXDT = 1 := by decide

/-- Data ranges without complement and rdfs:Literal (monotone fragment), mentioning only
    datatypes from a given list. -/
def monoDR (ok : Nat → Prop) : DRange → Prop
  | .dt n => ok n
  | .literal => False
  | .compl _ => False
  | .inter a b => monoDR ok a ∧ monoDR ok b

theorem evalDR_congr (I J : DInterp) (ok : Nat → Prop) (h : ∀ n, ok n → ∀ v, I.dtI n v ↔ J.dtI n v) :
    ∀ d, monoDR ok d → ∀ v, evalDR I d v ↔ evalDR J d v
  | .dt n, hd, v => h n hd v
  | .literal, hd, _ => absurd hd id
  | .compl _, hd, _ => absurd hd id
  | .inter a b, ⟨ha, hb⟩, v => by
    simp only [evalDR]
    rw [evalDR_congr I J ok h a ha v, evalDR_congr I J ok h b hb v]

/-- Repaired DS1, consistency direction, on the fragment of ontologies made of datatype
    definitions with monotone right-hand sides: if every defined datatype is outside NDT',
    every right-hand side mentions only datatypes of NDT or defined ones, D' extends D,
    and every new datatype of D' has a value space, then a D-model extends to a D'-model.
    (General DS1 with complements and the object part is not formalised.) -/
theorem repair_DS1_fragment (M M' : DTMap) (voc : List Nat) (O : List DAx)
    (hext : ∀ n ∈ M.names, n ∈ M'.names)
    (hagree : ∀ n ∈ M.names, ∀ v, M.vs n v ↔ M'.vs n v)
    (hdefs : ∀ a ∈ O, ∃ n d, a = .dtDef n d ∧ n ∉ M'.names ∧
        monoDR (fun m => m ∈ M.names ∨ m ∉ M'.names) d)
    (I : DInterp) (hI : IsInterp M voc I) (hO : ∀ a ∈ O, satDAx I a) :
    ∃ J, IsInterp M' voc J ∧ ∀ a ∈ O, satDAx J a := by
  classical
  let J : DInterp :=
    ⟨fun v => I.dom v ∨ ∃ n ∈ M'.names, M'.vs n v,
     fun n v => if n ∈ M'.names then M'.vs n v else I.dtI n v⟩
  have keep : ∀ n, (n ∈ M.names ∨ n ∉ M'.names) → ∀ v, J.dtI n v ↔ I.dtI n v := by
    intro n hn v
    rcases hn with hn | hn
    · have := hI.2.2 n hn v
      simp only [J, hext n hn, ite_true]
      rw [this, hagree n hn v]
    · simp only [J, hn, ite_false]
  refine ⟨J, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := hI.1; exact ⟨v, Or.inl hv⟩
  · intro n hn v hv
    by_cases hm : n ∈ M'.names
    · exact Or.inr ⟨n, hm, by simpa [J, hm] using hv⟩
    · exact Or.inl (hI.2.1 n hn v (by simpa [J, hm] using hv))
  · intro n hn v; simp [J, hn]
  · intro a ha
    obtain ⟨n, d, rfl, hn, hd⟩ := hdefs a ha
    intro v
    rw [keep n (Or.inr hn) v, evalDR_congr J I _ keep d hd v]
    exact hO _ ha v

/-! ### OWLSTRUCT-3 repair: "( F , v )FS_DT ⊆ (DT)DT". With Table 3's intersection with
(DT)DT, the indexed reading and the "widest set" reading give the same data range. -/

theorem repair_FS_readings_coincide (v x : HVal) :
    (intVS x ∧ intMinIncl v x ↔ intVS x ∧ realMinIncl v x) ∧
    (realVS x ∧ realMinIncl v x ↔ realVS x ∧ realMinIncl v x) := by
  simp [intMinIncl, realMinIncl, realVS]

/-! ### OWLSTRUCT-4 repair: condition 3 reworded per named individual (`okPerNamed`). -/

theorem len_filter_mono {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => by simp
  | x :: xs => by
    have ih := len_filter_mono p q h xs
    by_cases hp : p x = true
    · simp [hp, h x hp]; omega
    · by_cases hq : q x = true
      · simp [hp, hq]; omega
      · simp [hp, hq]; omega

theorem namedOf_isNamed (ax : List OPA) :
    ∀ a ∈ ax.filterMap (fun a => if a.s.isNamed then some a.s else if a.o.isNamed then some a.o else none),
      a.isNamed = true := by
  intro a ha
  rcases List.mem_filterMap.1 ha with ⟨b, _, hb⟩
  by_cases h1 : b.s.isNamed = true
  · simp [h1] at hb; subst hb; exact h1
  · by_cases h2 : b.o.isNamed = true
    · simp [h1, h2] at hb; subst hb; exact h2
    · simp [h1, h2] at hb

/-- General: the repaired condition is implied by the old literal one, so no ontology that
    was OWL 2 DL becomes non-DL under the repair. -/
theorem repair_cond3_weaker (ax : List OPA) (x : Nat) : okLit ax x = true → okPerNamed ax x = true := by
  intro h
  simp only [okLit, decide_eq_true_eq] at h
  simp only [okPerNamed, List.all_eq_true, decide_eq_true_eq]
  intro a ha
  have hn := namedOf_isNamed ax a ha
  refine Nat.le_trans (len_filter_mono _ _ ?_ ax) h
  intro b hb
  simp only [between, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2, hn]
  · simp [h1, h2, hn]

theorem repair_cond3_trees (trees : List (List Nat)) (ax : List OPA) :
    cond3 okLit ax trees = true → cond3 okPerNamed ax trees = true := by
  simp only [cond3, List.all_eq_true, List.any_eq_true]
  intro h tr htr
  obtain ⟨x, hx, hl⟩ := h tr htr
  exact ⟨x, hx, repair_cond3_weaker ax x hl⟩

/-- Witness: the spec's Francis example passes all three repaired conditions; the two
    negative examples are still rejected. -/
theorem repair_anon_examples :
    (cond1 exFrancis && cond2 exFrancis && cond3 okPerNamed exFrancis [[1]]) = true ∧
    cond1 exCycle = false ∧ (cond1 exDiamond && cond2 exDiamond) = false := by decide

/-!
## Headline theorems
* `AxA_roundtrip_divergence`, `AxA_passes_literal`, `AxA_rdf_fails_literal`,
  `AxA_fails_pairwise`, `AxA_r_semantically_transitive`,
  `simple_of_no_incoming`                                     (Part A, finding 1)
* `DS1_counterexample`, `DS1_hyp_extension`, `O1_datatype_restriction` (Part B, finding 2)
* `FS_unsatisfiable`, `FS_indexed_satisfiable`                (Part C, finding 3)
* `exFrancis_readings_differ`, `exFrancis_cond12`, `negative_examples_rejected`
                                                              (Part D, finding 4)
* `owlLt_iff_xsdLt`, `owlLt_irrefl`, `owlLt_trans`, `owlLt_not_eq`,
  `dateTime_spec_example`, `dateTime_equal_not_identical`    (Part E, positive)
* `float_zeros`, `float_nan`                                  (Part F, positive)
* Repairs: `repair_equiv_member_not_simple`, `repair_roundtrip_agrees`,
  `repair_keeps_positive`, `AxA_no_chains`, `repair_DS1_witness_excluded`,
  `repair_DS1_fragment`, `repair_FS_readings_coincide`, `FS_indexed_satisfiable`,
  `repair_cond3_weaker`, `repair_cond3_trees`, `repair_anon_examples`
-/

end Owl2Verify.SemWeb.OwlStructural
