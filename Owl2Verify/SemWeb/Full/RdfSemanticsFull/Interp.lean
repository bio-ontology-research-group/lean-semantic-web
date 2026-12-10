import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Skolem

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Interp

  RDF 1.1 Semantics, part 4 of 6: Section 7 (literals and datatypes, D-interpretations,
  datatype entailment), Section 8 (RDF interpretations and RDF entailment, entailment
  patterns rdfD1 / rdfD2), Section 9 (RDFS interpretations and RDFS entailment, the
  entailment patterns rdfs1-rdfs13), with the generic facts the text states.

  Modelling of datatypes (Section 7: "The exact mechanism by which an IRI identifies a
  datatype is considered to be external to the semantics").  A `DatatypeTheory` is a
  PARAMETER: a type of values, a type of datatypes, the external identification of
  datatypes by IRIs, the lexical-to-value maps, and the language-tagged pair values.  The
  XSD datatypes themselves (RDF Concepts Section 5) are not transcribed; `StringConforms`
  states what Section 7.1 says about xsd:string.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## Section 7: literals and datatypes -/

/-- Section 7: datatypes, their identification by IRIs, and their lexical-to-value maps.
    * `ident a = some d`: "the IRI identifies that datatype" (external to the semantics);
    * `L2V d`: "A datatype is understood to define a partial mapping, called the
      lexical-to-value mapping, from a lexical space (a set of character strings) to
      values";
    * `langPair s t`: the value "<sss, ttt>" of a language-tagged string ("The value space
      of rdf:langString is the set of all pairs of a string with a language tag"). -/
structure DatatypeTheory where
  Val : Type
  Dt : Type
  ident : Iri → Option Dt
  L2V : Dt → String → Option Val
  langPair : String → String → Val
  langPair_inj : ∀ s t s' t', langPair s t = langPair s' t' → s = s' ∧ t = t'

/-- Section 7.1: "ttt converted to lower case using US-ASCII rules". -/
def lowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def lowerAscii (s : String) : String := String.ofList (s.toList.map lowerAsciiChar)

example : lowerAscii "en-US" = "en-us" := by decide

/-- XML 1.0 `Char` production (Section 7.1: "The only ill-typed literals of type xsd:string
    are those containing a Unicode code point which does not match the Char production in
    [XML10]"). -/
def xmlChar (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 13 || (0x20 ≤ n && n ≤ 0xD7FF) ||
    (0xE000 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0x10FFFF)

def xmlValid (s : String) : Bool := s.toList.all xmlChar

variable (T : DatatypeTheory)

/-- Section 7.1: the datatype IRIs rdf:langString and xsd:string identify datatypes, and
    the xsd:string lexical-to-value map is defined exactly on XML-valid strings (a
    hypothesis about the delegated XSD definitions, as stated in Section 7.1). -/
def DatatypeTheory.StringConforms : Prop :=
  (∃ d, T.ident .langString = some d) ∧
  ∃ d, T.ident .xsdString = some d ∧ ∀ s, (T.L2V d s).isSome = xmlValid s

/-- Section 7: "The value space of a datatype is the range of the lexical-to-value
    mapping."  For rdf:langString: the pairs of a string with a (lower-case, RDF Concepts
    3.3) language tag.  For an IRI that identifies no datatype the value space is empty. -/
def DatatypeTheory.ValueSpace (a : Iri) (v : T.Val) : Prop :=
  (a = .langString ∧ ∃ s t, v = T.langPair s (lowerAscii t)) ∨
  (a ≠ .langString ∧ ∃ d, T.ident a = some d ∧ ∃ s, T.L2V d s = some v)

/-- Well-formed literals (RDF Concepts 3.3): a literal typed rdf:langString must carry a
    language tag, so `"sss"^^rdf:langString` is not a literal. (BCP 47 tag syntax: not
    modelled.) -/
def Literal.WF : Literal → Prop
  | .typed _ d => d ≠ .langString
  | .lang _ _ => True

/-- Section 7: "An ill-typed literal is one whose datatype IRI is recognized, but whose
    character string is assigned no value by the lexical-to-value mapping for that
    datatype." -/
def IllTyped (D : Iri → Prop) (l : Literal) : Prop :=
  match l with
  | .typed s a => D a ∧ a ≠ .langString ∧ ∃ d, T.ident a = some d ∧ T.L2V d s = none
  | .lang _ _ => False

/-! ## Section 7.1: D-interpretations -/

/-- Section 7.1: "Let D be a set of IRIs identifying datatypes. A (simple) D-interpretation
    is a simple interpretation which satisfies the following conditions":
    * "If rdf:langString is in D, then for every language-tagged string E with lexical form
      sss and language tag ttt, IL(E)= < sss, ttt' >, where ttt' is ttt converted to lower
      case using US-ASCII rules";
    * "For every other IRI aaa in D, I(aaa) is the datatype identified by aaa, and for every
      literal "sss"^^aaa, IL("sss"^^aaa) = L2V(I(aaa))(sss)".
    Values and datatypes are elements of the universe through the injections `val` and
    `dtv` (the universe is an arbitrary type; injectivity keeps distinct values distinct). -/
structure DInterp (D : Iri → Prop) extends SimpleInterp where
  val : T.Val → U
  val_inj : ∀ v w, val v = val w → v = w
  dtv : T.Dt → U
  dtv_inj : ∀ d e, dtv d = dtv e → d = e
  lang_cond : D .langString → ∀ s t, IL (.lang s t) = some (val (T.langPair s (lowerAscii t)))
  dt_cond : ∀ a, D a → a ≠ .langString → ∃ d, T.ident a = some d ∧ IS a = dtv d ∧
    ∀ s, IL (.typed s a) = (T.L2V d s).map val

variable {T}

/-- "x is in the value space of I(aaa)". -/
def DInterp.InVS {D : Iri → Prop} (I : DInterp T D) (a : Iri) (x : I.U) : Prop :=
  ∃ v, x = I.val v ∧ T.ValueSpace a v

/-! ## Section 7.2: datatype entailment -/

variable (T)

/-- Section 7.2: "A graph is (simply) D-satisfiable ... when it has the value true in some
    D-interpretation". -/
def DSatisfiable (D : Iri → Prop) (G : Graph) : Prop := ∃ I : DInterp T D, I.Sat G

/-- Section 7.2: "a graph S (simply) D-entails ... a graph G when every D-interpretation
    which satisfies S also D-satisfies G." -/
def DEntails (D : Iri → Prop) (S G : Graph) : Prop :=
  ∀ I : DInterp T D, I.Sat S → I.Sat G

/-- Section 7.1: "any triple, and hence any graph, containing an ill-typed literal will be
    D-unsatisfiable, i.e. false in every D-interpretation". -/
theorem illTyped_unsat (D : Iri → Prop) (G : Graph) (l : Literal) (hl : IllTyped T D l)
    (hG : G.vocab (.lit l)) : ¬ DSatisfiable T D G := by
  rintro ⟨I, A, _, hsat⟩
  obtain ⟨t, ht, hn⟩ := hG
  cases l with
  | lang s t => exact hl.elim
  | typed s a =>
    obtain ⟨hD, hne, d, hd, hnone⟩ := hl
    obtain ⟨d', hd', _, hIL⟩ := I.dt_cond a hD hne
    rw [hd] at hd'; cases hd'
    have hund : I.plus A (.lit (.typed s a)) = none := by
      show I.IL (.typed s a) = none
      rw [hIL, hnone]; rfl
    have key : ∀ x : Term, x.names (.lit (.typed s a)) → x = .lit (.typed s a) := by
      intro x hx; cases x with
      | iri i => cases hx
      | bnode b => exact hx.elim
      | lit l' =>
        rcases hx with h | h
        · rw [h]
        · cases h
    apply I.false_of_undefined_literal (I.plus A) t (.lit (.typed s a)) _ hund (hsat t ht)
    rcases hn with h | h | h
    · exact Or.inl (key _ h).symm
    · exact Or.inr (Or.inl (key _ h).symm)
    · exact Or.inr (Or.inr (key _ h).symm)

/-- Section 7.2: "A D-unsatisfiable graph D-entails any graph." -/
theorem unsat_entails_all (D : Iri → Prop) (S G : Graph) (h : ¬ DSatisfiable T D S) :
    DEntails T D S G := fun I hS => absurd ⟨I, hS⟩ h

/-- Every E-interpretation is a D-interpretation when D ⊆ E. -/
def DInterp.restrict {D E : Iri → Prop} (hDE : ∀ a, D a → E a) (I : DInterp T E) :
    DInterp T D :=
  { I with
    lang_cond := fun h => I.lang_cond (hDE _ h)
    dt_cond := fun a ha hne => I.dt_cond a (hDE a ha) hne }

/-- Section 7.2 in the direction the definitions give: with more recognized datatypes there
    are fewer interpretations and so MORE entailments: if D ⊆ E and S D-entails G then S
    E-entails G.  (The document states the converse; see `RS5` in the Rules part.) -/
theorem dEntails_mono {D E : Iri → Prop} (hDE : ∀ a, D a → E a) {S G : Graph}
    (h : DEntails T D S G) : DEntails T E S G :=
  fun I hS => h (I.restrict T hDE) hS

/-- The stated direction of Section 7.2: "if D ⊂ E and S E-entails G then S must D-entail
    G" (a stated claim; refuted in the Rules part). -/
def Claim72Mono : Prop :=
  ∀ (D E : Iri → Prop) (S G : Graph), (∀ a, D a → E a) → DEntails T E S G → DEntails T D S G

/-- Section 7.2: "if S D-entails G then S simply entails G" (stated claim; refuted). -/
def Claim72Simple : Prop :=
  ∀ (D : Iri → Prop) (S G : Graph), DEntails T D S G → SimpleEntails S G

/-- A simple interpretation extended by fresh objects for values and datatypes (outside IR
    and IP) is a {}-interpretation; used to show simple entailment is {}-entailment. -/
def DInterp.ofSimple (I : SimpleInterp) : DInterp T (fun _ => False) where
  U := I.U ⊕ (T.Val ⊕ T.Dt)
  IR := fun x => match x with | .inl u => I.IR u | .inr _ => False
  IP := fun x => match x with | .inl u => I.IP u | .inr _ => False
  IEXT := fun p x y => match p, x, y with
    | .inl p, .inl x, .inl y => I.IEXT p x y
    | _, _, _ => False
  IS := fun i => .inl (I.IS i)
  IL := fun l => (I.IL l).map .inl
  IR_nonempty := let ⟨r, hr⟩ := I.IR_nonempty; ⟨.inl r, hr⟩
  IEXT_dom := by
    intro p x y h
    match p, x, y, h with
    | .inl p, .inl x, .inl y, h => exact I.IEXT_dom p x y h
  IS_range := fun i => I.IS_range i
  IL_range := by
    intro l x h
    cases hl : I.IL l with
    | none => rw [hl] at h; cases h
    | some u => rw [hl] at h; cases h; exact I.IL_range l u hl
  val := fun v => .inr (.inl v)
  val_inj := fun _ _ h => by cases h; rfl
  dtv := fun d => .inr (.inr d)
  dtv_inj := fun _ _ h => by cases h; rfl
  lang_cond := fun h => h.elim
  dt_cond := fun _ h => h.elim

theorem DInterp.ofSimple_sat (I : SimpleInterp) (G : Graph) :
    (DInterp.ofSimple T I).Sat G ↔ I.Sat G := by
  have den_eq : ∀ (A : Nat → I.U) (x : Term),
      (DInterp.ofSimple T I).plus (fun b => .inl (A b)) x = (I.plus A x).map .inl := by
    intro A x; cases x <;> rfl
  constructor
  · rintro ⟨A, hA, hG⟩
    -- every blank-node value lies in IR, hence in the left summand
    have hl : ∀ b, ∃ u, A b = .inl u ∧ I.IR u := by
      intro b
      have := hA b
      revert this
      cases A b with
      | inl u => exact fun h => ⟨u, rfl, h⟩
      | inr _ => exact fun h => h.elim
    let A' : Nat → I.U := fun b => Classical.choose (hl b)
    have hA' : ∀ b, A b = .inl (A' b) := fun b => (Classical.choose_spec (hl b)).1
    have hAA : A = fun b => .inl (A' b) := funext hA'
    refine ⟨A', fun b => (Classical.choose_spec (hl b)).2, fun t ht => ?_⟩
    obtain ⟨s, p, o, hs, hp, ho, hip, hext⟩ := hG t ht
    rw [hAA, den_eq] at hs hp ho
    match s, p, o, hip, hext with
    | .inl s, .inl p, .inl o, hip, hext =>
      refine ⟨s, p, o, ?_, ?_, ?_, hip, hext⟩
      · cases h : I.plus A' t.s <;> rw [h] at hs <;> cases hs; rfl
      · cases h : I.plus A' t.p <;> rw [h] at hp <;> cases hp; rfl
      · cases h : I.plus A' t.o <;> rw [h] at ho <;> cases ho; rfl
  · rintro ⟨A, hA, hG⟩
    refine ⟨fun b => .inl (A b), hA, fun t ht => ?_⟩
    obtain ⟨s, p, o, hs, hp, ho, hip, hext⟩ := hG t ht
    refine ⟨.inl s, .inl p, .inl o, ?_, ?_, ?_, hip, hext⟩
    · rw [den_eq, hs]; rfl
    · rw [den_eq, hp]; rfl
    · rw [den_eq, ho]; rfl

/-- Section 7.2: "Simple entailment is { }-entailment, i.e. D-entailment when D is the
    empty set". -/
theorem simple_iff_empty_D (S G : Graph) :
    DEntails T (fun _ => False) S G ↔ SimpleEntails S G := by
  constructor
  · intro h I hS
    exact (DInterp.ofSimple_sat T I G).1 (h _ ((DInterp.ofSimple_sat T I S).2 hS))
  · intro h I hS; exact h I.toSimpleInterp hS

/-- D-entailment is a monotonic extension of simple entailment (Section 3 MUST). -/
theorem dEntails_of_simple (D : Iri → Prop) {S G : Graph} (h : SimpleEntails S G) :
    DEntails T D S G := fun I hS => h I.toSimpleInterp hS

/-- Section 7: "Literals with such an "unknown" datatype IRI ... SHOULD be treated like IRIs
    and assumed to denote some thing in the universe IR." (an optional property of an
    interpretation, not part of the definition). -/
def DInterp.UnknownDenote {D : Iri → Prop} (I : DInterp T D) : Prop :=
  ∀ s a, ¬ D a → ∃ x, I.IL (.typed s a) = some x

/-! ## Section 8: RDF interpretations -/

/-- The default D for RDF: {rdf:langString, xsd:string} (Section 8.1). -/
def D_rdf (a : Iri) : Prop := a = .langString ∨ a = .xsdString

/-- Section 8: "An RDF interpretation recognizing D is a D-interpretation I where D includes
    rdf:langString and xsd:string, and which satisfies:
    * x is in IP if and only if <x, I(rdf:Property)> is in IEXT(I(rdf:type));
    * For every IRI aaa in D, < x, I(aaa) > is in IEXT(I(rdf:type)) if and only if x is in
      the value space of I(aaa);
    and satisfies every triple in the following infinite set: RDF axioms." -/
structure RdfInterp (D : Iri → Prop) extends DInterp T D where
  rec_lang : D .langString
  rec_string : D .xsdString
  prop_cond : ∀ x, IP x ↔ IEXT (IS .type) x (IS .Property)
  vs_cond : ∀ a, D a → ∀ x, IEXT (IS .type) x (IS a) ↔ toDInterp.InVS a x
  axioms : toSimpleInterp.TrueGround rdfAxioms

/-- Section 8.1: "S RDF entails E recognizing D when every RDF interpretation recognizing D
    which satisfies S also satisfies E." -/
def RdfEntails (D : Iri → Prop) (S E : Graph) : Prop :=
  ∀ I : RdfInterp T D, I.Sat S → I.Sat E

/-- Section 8.1: "E is RDF unsatisfiable (recognizing D) when it has no satisfying RDF
    interpretation (recognizing D)." -/
def RdfSatisfiable (D : Iri → Prop) (E : Graph) : Prop := ∃ I : RdfInterp T D, I.Sat E

theorem rdfEntails_of_dEntails (D : Iri → Prop) {S E : Graph} (h : DEntails T D S E) :
    RdfEntails T D S E := fun I hS => h I.toDInterp hS

variable {T}

namespace RdfInterp

variable {D : Iri → Prop} (I : RdfInterp T D)

/-- Truth of a ground triple of three IRIs. -/
theorem trueUnder_tri (a b c : Iri) :
    I.TrueUnder I.den (tri a b c) ↔ I.IP (I.IS b) ∧ I.IEXT (I.IS b) (I.IS a) (I.IS c) := by
  constructor
  · rintro ⟨s, p, o, hs, hp, ho, hip, hext⟩
    simp only [tri, SimpleInterp.den] at hs hp ho
    cases hs; cases hp; cases ho; exact ⟨hip, hext⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, _, _, rfl, rfl, rfl, h1, h2⟩

theorem rdfAx (a b c : Iri) (h : tri a b c ∈ rdfAxiomsBase) :
    I.IEXT (I.IS b) (I.IS a) (I.IS c) :=
  ((I.trueUnder_tri a b c).1 (I.axioms _ (Or.inl h))).2

/-- In an RDF interpretation IP ⊆ IR. -/
theorem IP_IR (x : I.U) (h : I.IP x) : I.IR x :=
  (I.IEXT_dom _ _ _ ((I.prop_cond x).1 h)).2.1

/-- Every IRI denotes a resource in an RDF interpretation (IS maps into IR ∪ IP = IR). -/
theorem IS_IR (i : Iri) : I.IR (I.IS i) := by
  rcases I.IS_range i with h | h
  · exact h
  · exact I.IP_IR _ h

/-- Section 9 remark: "Since I is an RDF interpretation, the first condition implies that
    IP = ICEXT(I(rdf:Property))." -/
theorem IP_eq_ICEXT_Property (x : I.U) : I.IP x ↔ I.IEXT (I.IS .type) x (I.IS .Property) :=
  I.prop_cond x

end RdfInterp

variable (T)

/-- Section 8.1: "all the RDF axioms are true in every RDF interpretation, and so are RDF
    entailed by the empty graph". -/
theorem rdfAxioms_entailed (D : Iri → Prop) : RdfEntails T D emptyGraph rdfAxioms := by
  intro I _
  exact (I.sat_ground_iff rdfAxioms_ground).2 I.axioms

/-- Section 8.1: "... contradicting interpolation for RDF entailment". -/
theorem rdf_interpolation_fails (D : Iri → Prop) :
    RdfEntails T D emptyGraph (tri .type .type .Property).toGraph ∧
      ¬ ∃ M : Nat → Term, ((tri .type .type .Property).toGraph.inst M).Subgraph emptyGraph := by
  refine ⟨?_, ?_⟩
  · intro I hS
    have hg : (tri .type .type .Property).toGraph.Ground := by
      rintro b ⟨t, rfl, hb⟩; exact tri_ground _ _ _ b hb
    apply (I.sat_ground_iff hg).2
    rintro t rfl
    exact I.axioms _ (Or.inl (by simp [rdfAxiomsBase]))
  · rintro ⟨M, hM⟩
    exact hM _ ⟨_, rfl, rfl⟩

/-! ### Section 8.1.1: patterns of RDF entailment -/

variable {T}

/-- rdf:type denotes a property (RDF axiom `rdf:type rdf:type rdf:Property`). -/
theorem RdfInterp.type_IP {D : Iri → Prop} (I : RdfInterp T D) : I.IP (I.IS .type) := by
  have h := I.axioms (tri .type .type .Property) (Or.inl (by simp [rdfAxiomsBase]))
  exact ((I.trueUnder_tri _ _ _).1 h).1

/-- The value of a well-formed literal with recognized datatype lies in the value space
    (the second RDF semantic condition, as used by rdfD1 / GrdfD1). -/
theorem RdfInterp.lit_typed {D : Iri → Prop} (I : RdfInterp T D) (l : Literal) (hwf : l.WF)
    (hD : D l.dt) (u : I.U) (hu : I.IL l = some u) :
    I.IP (I.IS .type) ∧ I.IEXT (I.IS .type) u (I.IS l.dt) := by
  refine ⟨I.type_IP, ?_⟩
  apply (I.vs_cond l.dt hD u).2
  cases l with
  | lang s t =>
    rw [I.lang_cond I.rec_lang] at hu; cases hu
    exact ⟨_, rfl, Or.inl ⟨rfl, s, t, rfl⟩⟩
  | typed s a =>
    obtain ⟨d, hd, _, hIL⟩ := I.dt_cond a hD hwf
    rw [hIL] at hu
    cases hv : T.L2V d s with
    | none => rw [hv] at hu; cases hu
    | some v =>
      rw [hv] at hu; cases hu
      exact ⟨v, rfl, Or.inr ⟨hwf, d, hd, s, hv⟩⟩

variable (T)

/-- rdfD1 (Section 8.1.1): "if S contains xxx aaa "sss"^^ddd . for ddd in D then S RDF
    entails, recognizing D, xxx aaa _:nnn . _:nnn rdf:type ddd ."  Stated for any
    well-formed literal whose datatype IRI is in D (language-tagged strings included, see
    Observations), with _:nnn distinct from blank nodes in xxx, aaa. -/
theorem rdfD1_sound (D : Iri → Prop) (x a : Term) (l : Literal) (n : Nat) (hwf : l.WF)
    (hD : D l.dt) (hx : x ≠ .bnode n) (ha : a ≠ .bnode n) :
    RdfEntails T D (ofList [⟨x, a, .lit l⟩])
      (ofList [⟨x, a, .bnode n⟩, ⟨.bnode n, .iri .type, .iri l.dt⟩]) := by
  classical
  rintro I ⟨A, hA, hS⟩
  obtain ⟨s, p, o, hs, hp, ho, hip, hext⟩ := hS ⟨x, a, .lit l⟩ (by simp [ofList])
  have hIR := I.IEXT_dom _ _ _ hext
  let A' : Nat → I.U := fun b => if b = n then o else A b
  have keep : ∀ y : Term, y ≠ .bnode n → I.plus A' y = I.plus A y := by
    intro y hy; cases y with
    | bnode b =>
      have : b ≠ n := fun e => hy (by rw [e])
      simp [SimpleInterp.plus, A', this]
    | _ => rfl
  have hn : I.plus A' (.bnode n) = some o := by simp [SimpleInterp.plus, A']
  refine ⟨A', fun b => by by_cases h : b = n <;> simp [A', h, hA, hIR.2.2], ?_⟩
  intro t ht
  simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨s, p, o, by rw [keep _ hx]; exact hs, by rw [keep _ ha]; exact hp, hn, hip, hext⟩
  · obtain ⟨h1, h2⟩ := I.lit_typed l hwf hD o ho
    exact ⟨o, _, _, hn, rfl, rfl, h1, h2⟩

variable {T}

/-- GrdfD1 (Appendix A, generalized RDF): "if S contains xxx aaa "sss"^^ddd . for ddd in D
    then S RDF entails "sss"^^ddd rdf:type ddd ." -/
theorem grdfD1_sound {D : Iri → Prop} (I : RdfInterp T D) (v : Term → Option I.U)
    (x a : Term) (l : Literal) (hv : v (.lit l) = I.IL l) (hwf : l.WF) (hD : D l.dt)
    (hvi : ∀ i, v (.iri i) = some (I.IS i))
    (h : I.TrueUnder v ⟨x, a, .lit l⟩) : I.TrueUnder v ⟨.lit l, .iri .type, .iri l.dt⟩ := by
  obtain ⟨s, p, o, _, _, ho, _, _⟩ := h
  rw [hv] at ho
  obtain ⟨h1, h2⟩ := I.lit_typed l hwf hD o ho
  exact ⟨o, _, _, by rw [hv]; exact ho, hvi _, hvi _, h1, h2⟩

/-- rdfD2 (Section 8.1.1): "if S contains xxx aaa yyy . then S RDF entails, recognizing D,
    aaa rdf:type rdf:Property ." (under any valuation of blank nodes). -/
theorem rdfD2_sound {D : Iri → Prop} (I : RdfInterp T D) (v : Term → Option I.U)
    (hvi : ∀ i, v (.iri i) = some (I.IS i)) (x a y : Term)
    (h : I.TrueUnder v ⟨x, a, y⟩) : I.TrueUnder v ⟨a, .iri .type, .iri .Property⟩ := by
  obtain ⟨s, p, o, _, hp, _, hip, _⟩ := h
  exact ⟨p, _, _, hp, hvi _, hvi _, I.type_IP, (I.prop_cond p).1 hip⟩

variable (T)

/-! ## Section 9: RDFS interpretations -/

/-- ICEXT(y) = { x : < x,y > is in IEXT(I(rdf:type)) } (Section 9). -/
def SimpleInterp.ICEXT (I : SimpleInterp) (y x : I.U) : Prop := I.IEXT (I.IS .type) x y

/-- IC = ICEXT(I(rdfs:Class)). -/
def SimpleInterp.IC (I : SimpleInterp) (x : I.U) : Prop := I.ICEXT (I.IS .Class) x

/-- LV = ICEXT(I(rdfs:Literal)). -/
def SimpleInterp.LV (I : SimpleInterp) (x : I.U) : Prop := I.ICEXT (I.IS .Literal) x

/-- Section 9: "An RDFS interpretation (recognizing D) is an RDF interpretation
    (recognizing D) I which satisfies the semantic conditions in the following table, and
    all the triples in the subsequent table of RDFS axiomatic triples."  One field per row
    of the table "RDFS semantic conditions" (ICEXT, IC, LV are the definitions above). -/
structure RdfsInterp (D : Iri → Prop) extends RdfInterp T D where
  /-- ICEXT(I(rdfs:Resource)) = IR -/
  c_resource : ∀ x, toSimpleInterp.ICEXT (IS .Resource) x ↔ IR x
  /-- ICEXT(I(rdf:langString)) is the set {I(E) : E a language-tagged string } -/
  c_langString : ∀ x, toSimpleInterp.ICEXT (IS .langString) x ↔ ∃ s t, IL (.lang s t) = some x
  /-- for every other IRI aaa in D, ICEXT(I(aaa)) is the value space of I(aaa) -/
  c_valueSpace : ∀ a, D a → a ≠ .langString → ∀ x,
    toSimpleInterp.ICEXT (IS a) x ↔ toDInterp.InVS a x
  /-- for every IRI aaa in D, I(aaa) is in ICEXT(I(rdfs:Datatype)) -/
  c_datatype : ∀ a, D a → toSimpleInterp.ICEXT (IS .Datatype) (IS a)
  /-- If <x,y> is in IEXT(I(rdfs:domain)) and <u,v> is in IEXT(x) then u is in ICEXT(y) -/
  c_domain : ∀ x y u v, IEXT (IS .domain) x y → IEXT x u v → toSimpleInterp.ICEXT y u
  /-- If <x,y> is in IEXT(I(rdfs:range)) and <u,v> is in IEXT(x) then v is in ICEXT(y) -/
  c_range : ∀ x y u v, IEXT (IS .range) x y → IEXT x u v → toSimpleInterp.ICEXT y v
  /-- IEXT(I(rdfs:subPropertyOf)) is transitive and reflexive on IP -/
  c_sp_refl : ∀ x, IP x → IEXT (IS .subPropertyOf) x x
  c_sp_trans : ∀ x y z, IP x → IP y → IP z → IEXT (IS .subPropertyOf) x y →
    IEXT (IS .subPropertyOf) y z → IEXT (IS .subPropertyOf) x z
  /-- If <x,y> is in IEXT(I(rdfs:subPropertyOf)) then x and y are in IP and IEXT(x) is a
      subset of IEXT(y) -/
  c_sp : ∀ x y, IEXT (IS .subPropertyOf) x y → IP x ∧ IP y ∧ ∀ u v, IEXT x u v → IEXT y u v
  /-- If x is in IC then < x, I(rdfs:Resource) > is in IEXT(I(rdfs:subClassOf)) -/
  c_sc_resource : ∀ x, toSimpleInterp.IC x → IEXT (IS .subClassOf) x (IS .Resource)
  /-- IEXT(I(rdfs:subClassOf)) is transitive and reflexive on IC -/
  c_sc_refl : ∀ x, toSimpleInterp.IC x → IEXT (IS .subClassOf) x x
  c_sc_trans : ∀ x y z, toSimpleInterp.IC x → toSimpleInterp.IC y → toSimpleInterp.IC z →
    IEXT (IS .subClassOf) x y → IEXT (IS .subClassOf) y z → IEXT (IS .subClassOf) x z
  /-- If < x,y > is in IEXT(I(rdfs:subClassOf)) then x and y are in IC and ICEXT(x) is a
      subset of ICEXT(y) -/
  c_sc : ∀ x y, IEXT (IS .subClassOf) x y → toSimpleInterp.IC x ∧ toSimpleInterp.IC y ∧
    ∀ u, toSimpleInterp.ICEXT x u → toSimpleInterp.ICEXT y u
  /-- If x is in ICEXT(I(rdfs:ContainerMembershipProperty)) then < x, I(rdfs:member) > is
      in IEXT(I(rdfs:subPropertyOf)) -/
  c_cmp : ∀ x, toSimpleInterp.ICEXT (IS .ContainerMembershipProperty) x →
    IEXT (IS .subPropertyOf) x (IS .member)
  /-- If x is in ICEXT(I(rdfs:Datatype)) then < x, I(rdfs:Literal) > is in
      IEXT(I(rdfs:subClassOf)) -/
  c_dt_literal : ∀ x, toSimpleInterp.ICEXT (IS .Datatype) x → IEXT (IS .subClassOf) x (IS .Literal)
  /-- RDFS axiomatic triples -/
  axiomsS : toSimpleInterp.TrueGround rdfsAxioms


/-- Section 9.2: "S RDFS entails E recognizing D when every RDFS interpretation recognizing
    D which satisfies S also satisfies E." -/
def RdfsEntails (D : Iri → Prop) (S E : Graph) : Prop :=
  ∀ I : RdfsInterp T D, I.Sat S → I.Sat E

def RdfsSatisfiable (D : Iri → Prop) (E : Graph) : Prop := ∃ I : RdfsInterp T D, I.Sat E

/-- Section 9.2, correct direction: "every RDFS interpretation is an RDF interpretation", so
    an RDF entailment is an RDFS entailment. -/
theorem rdfsEntails_of_rdfEntails (D : Iri → Prop) {S E : Graph} (h : RdfEntails T D S E) :
    RdfsEntails T D S E := fun I hS => h I.toRdfInterp hS

/-- Section 9.2 as stated: "if S RDFS entails E then S also RDF entails E" (stated claim;
    refuted in the Models part). -/
def Claim92 (D : Iri → Prop) : Prop := ∀ S E, RdfsEntails T D S E → RdfEntails T D S E

variable {T}

namespace RdfsInterp

variable {D : Iri → Prop} (I : RdfsInterp T D)

theorem rdfsAx (a b c : Iri) (h : tri a b c ∈ rdfsAxiomsBase) :
    I.IEXT (I.IS b) (I.IS a) (I.IS c) :=
  ((I.trueUnder_tri a b c).1 (I.axiomsS _ (Or.inl h))).2

theorem rdfsAxCmp (n : Nat) (hn : 1 ≤ n) (b c : Iri) (h : tri (.cmp n) b c ∈ rdfsAxiomsCmp n) :
    I.IEXT (I.IS b) (I.IS (.cmp n)) (I.IS c) :=
  ((I.trueUnder_tri _ b c).1 (I.axiomsS _ (Or.inr ⟨n, hn, h⟩))).2

theorem type_IP : I.IP (I.IS .type) := I.toRdfInterp.type_IP

/-- Section 9.2: "all triples of the form aaa rdf:type rdfs:Resource . where aaa is an IRI,
    are true in all RDFS interpretations." -/
theorem type_resource (i : Iri) : I.IEXT (I.IS .type) (I.IS i) (I.IS .Resource) :=
  (I.c_resource _).2 (I.toRdfInterp.IS_IR i)

/-- A subject of an rdfs:domain triple is a property ("rdfs:domain rdfs:domain
    rdf:Property"). -/
theorem domain_subject_prop (x y : I.U) (h : I.IEXT (I.IS .domain) x y) :
    I.IEXT (I.IS .type) x (I.IS .Property) :=
  I.c_domain _ _ _ _ (I.rdfsAx .domain .domain .Property (by simp [rdfsAxiomsBase])) h

/-- An object of an rdfs:range or rdfs:domain triple is a class. -/
theorem domain_object_class (x y : I.U) (h : I.IEXT (I.IS .domain) x y) : I.IC y :=
  I.c_range _ _ _ _ (I.rdfsAx .domain .range .Class (by simp [rdfsAxiomsBase])) h

theorem range_object_class (x y : I.U) (h : I.IEXT (I.IS .range) x y) : I.IC y :=
  I.c_range _ _ _ _ (I.rdfsAx .range .range .Class (by simp [rdfsAxiomsBase])) h

theorem range_subject_prop (x y : I.U) (h : I.IEXT (I.IS .range) x y) :
    I.IEXT (I.IS .type) x (I.IS .Property) :=
  I.c_domain _ _ _ _ (I.rdfsAx .range .domain .Property (by simp [rdfsAxiomsBase])) h

theorem sc_classes (x y : I.U) (h : I.IEXT (I.IS .subClassOf) x y) : I.IC x ∧ I.IC y :=
  ⟨(I.c_sc x y h).1, (I.c_sc x y h).2.1⟩

/-- Section 9, "Some rdfs-valid triples": all of them except the two about rdf:XMLLiteral
    and rdf:HTML hold in every RDFS interpretation (those two fail, see the Models part). -/
theorem rdfsValid_except_xml_html (t : Triple) (ht : t ∈ rdfsValidTriples)
    (hne : t ≠ tri .XMLLiteral .type .Class ∧ t ≠ tri .HTML .type .Class) :
    I.TrueUnder I.den t := by
  have tp := I.type_IP
  have scA := I.rdfsAx .Alt .subClassOf .Container (by simp [rdfsAxiomsBase])
  have scDt := I.rdfsAx .Datatype .subClassOf .Class (by simp [rdfsAxiomsBase])
  have scC := I.rdfsAx .ContainerMembershipProperty .subClassOf .Property (by simp [rdfsAxiomsBase])
  have hIC : ∀ i, I.IC (I.IS i) → I.TrueUnder I.den (tri i .type .Class) :=
    fun i h => (I.trueUnder_tri _ _ _).2 ⟨tp, h⟩
  have hP : ∀ i, I.IEXT (I.IS .type) (I.IS i) (I.IS .Property) →
      I.TrueUnder I.den (tri i .type .Property) :=
    fun i h => (I.trueUnder_tri _ _ _).2 ⟨tp, h⟩
  have dom : ∀ i c, tri i .domain c ∈ rdfsAxiomsBase → I.TrueUnder I.den (tri i .type .Property) :=
    fun i c h => hP i (I.domain_subject_prop _ _ (I.rdfsAx _ _ _ h))
  have domC : ∀ i c, tri i .domain c ∈ rdfsAxiomsBase → I.TrueUnder I.den (tri c .type .Class) :=
    fun i c h => hIC c (I.domain_object_class _ _ (I.rdfsAx _ _ _ h))
  have resIC : I.IC (I.IS .Resource) := (I.sc_classes _ _ (I.c_sc_resource _ (I.sc_classes _ _ scA).1)).2
  simp only [rdfsValidTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hIC _ resIC
  · exact hIC _ (I.sc_classes _ _ scDt).2
  · exact domC .comment .Literal |> fun f => by
      exact hIC _ (I.range_object_class _ _ (I.rdfsAx .comment .range .Literal (by simp [rdfsAxiomsBase])))
  · exact absurd rfl hne.1
  · exact absurd rfl hne.2
  · exact hIC _ (I.sc_classes _ _ scDt).1
  · exact hIC _ (I.sc_classes _ _ (I.rdfsAx .Seq .subClassOf .Container (by simp [rdfsAxiomsBase]))).1
  · exact hIC _ (I.sc_classes _ _ (I.rdfsAx .Bag .subClassOf .Container (by simp [rdfsAxiomsBase]))).1
  · exact hIC _ (I.sc_classes _ _ scA).1
  · exact hIC _ (I.sc_classes _ _ scA).2
  · exact domC .first .List (by simp [rdfsAxiomsBase])
  · exact hIC _ (I.sc_classes _ _ scC).1
  · exact hIC _ (I.sc_classes _ _ scC).2
  · exact domC .subject .Statement (by simp [rdfsAxiomsBase])
  · exact dom .domain .Property (by simp [rdfsAxiomsBase])
  · exact dom .range .Property (by simp [rdfsAxiomsBase])
  · exact dom .subPropertyOf .Property (by simp [rdfsAxiomsBase])
  · exact dom .subClassOf .Class (by simp [rdfsAxiomsBase])
  · exact dom .member .Resource (by simp [rdfsAxiomsBase])
  · exact dom .seeAlso .Resource (by simp [rdfsAxiomsBase])
  · exact dom .isDefinedBy .Resource (by simp [rdfsAxiomsBase])
  · exact dom .comment .Resource (by simp [rdfsAxiomsBase])
  · exact dom .label .Resource (by simp [rdfsAxiomsBase])

end RdfsInterp

variable (T)

/-- Section 9.2: "Even the empty graph has a large number of RDFS entailments which are not
    RDF entailments, for example all triples of the form aaa rdf:type rdfs:Resource ." -/
theorem empty_rdfsEntails_type_resource (D : Iri → Prop) (i : Iri) :
    RdfsEntails T D emptyGraph (tri i .type .Resource).toGraph := by
  intro I _
  have hg : (tri i .type .Resource).toGraph.Ground := by
    rintro b ⟨t, rfl, hb⟩; exact tri_ground _ _ _ b hb
  apply (I.sat_ground_iff hg).2
  rintro t rfl
  exact (I.trueUnder_tri _ _ _).2 ⟨I.type_IP, I.type_resource i⟩

/-! ### Section 9.2.1: soundness of the RDFS entailment patterns, under any valuation -/

section patterns

variable {T}
variable {D : Iri → Prop} (I : RdfsInterp T D) (v : Term → Option I.U)
  (hvi : ∀ i, v (.iri i) = some (I.IS i))
include hvi

/-- rdfs1: "any IRI aaa in D" ⇒ "aaa rdf:type rdfs:Datatype ." -/
theorem rdfs1_sound (a : Iri) (ha : D a) :
    I.TrueUnder v ⟨.iri a, .iri .type, .iri .Datatype⟩ :=
  ⟨_, _, _, hvi _, hvi _, hvi _, I.type_IP, I.c_datatype a ha⟩

/-- rdfs2: "aaa rdfs:domain xxx . yyy aaa zzz ." ⇒ "yyy rdf:type xxx ." -/
theorem rdfs2_sound (a x y z : Term) (h1 : I.TrueUnder v ⟨a, .iri .domain, x⟩)
    (h2 : I.TrueUnder v ⟨y, a, z⟩) : I.TrueUnder v ⟨y, .iri .type, x⟩ := by
  obtain ⟨a1, d1, x1, ha1, hd1, hx1, _, e1⟩ := h1
  obtain ⟨y2, a2, z2, hy2, ha2, _, _, e2⟩ := h2
  simp only at ha1 ha2 hd1; rw [hvi] at hd1; cases hd1
  rw [ha1] at ha2; cases ha2
  exact ⟨y2, _, x1, hy2, hvi _, hx1, I.type_IP, I.c_domain _ _ _ _ e1 e2⟩

/-- rdfs3: "aaa rdfs:range xxx . yyy aaa zzz ." ⇒ "zzz rdf:type xxx ." -/
theorem rdfs3_sound (a x y z : Term) (h1 : I.TrueUnder v ⟨a, .iri .range, x⟩)
    (h2 : I.TrueUnder v ⟨y, a, z⟩) : I.TrueUnder v ⟨z, .iri .type, x⟩ := by
  obtain ⟨a1, d1, x1, ha1, hd1, hx1, _, e1⟩ := h1
  obtain ⟨y2, a2, z2, _, ha2, hz2, _, e2⟩ := h2
  simp only at ha1 ha2 hd1; rw [hvi] at hd1; cases hd1
  rw [ha1] at ha2; cases ha2
  exact ⟨z2, _, x1, hz2, hvi _, hx1, I.type_IP, I.c_range _ _ _ _ e1 e2⟩

/-- rdfs4a: "xxx aaa yyy ." ⇒ "xxx rdf:type rdfs:Resource ." -/
theorem rdfs4a_sound (x a y : Term) (h : I.TrueUnder v ⟨x, a, y⟩) :
    I.TrueUnder v ⟨x, .iri .type, .iri .Resource⟩ := by
  obtain ⟨s, p, o, hs, _, _, _, e⟩ := h
  exact ⟨s, _, _, hs, hvi _, hvi _, I.type_IP, (I.c_resource s).2 (I.IEXT_dom _ _ _ e).2.1⟩

/-- rdfs4b: "xxx aaa yyy ." ⇒ "yyy rdf:type rdfs:Resource ." -/
theorem rdfs4b_sound (x a y : Term) (h : I.TrueUnder v ⟨x, a, y⟩) :
    I.TrueUnder v ⟨y, .iri .type, .iri .Resource⟩ := by
  obtain ⟨s, p, o, _, _, ho, _, e⟩ := h
  exact ⟨o, _, _, ho, hvi _, hvi _, I.type_IP, (I.c_resource o).2 (I.IEXT_dom _ _ _ e).2.2⟩

/-- rdfs5: "xxx rdfs:subPropertyOf yyy . yyy rdfs:subPropertyOf zzz ." ⇒
    "xxx rdfs:subPropertyOf zzz ." -/
theorem rdfs5_sound (x y z : Term) (h1 : I.TrueUnder v ⟨x, .iri .subPropertyOf, y⟩)
    (h2 : I.TrueUnder v ⟨y, .iri .subPropertyOf, z⟩) :
    I.TrueUnder v ⟨x, .iri .subPropertyOf, z⟩ := by
  obtain ⟨x1, p1, y1, hx1, hp1, hy1, hip, e1⟩ := h1
  obtain ⟨y2, p2, z2, hy2, hp2, hz2, _, e2⟩ := h2
  simp only at hp1 hp2 hy1 hy2; rw [hvi] at hp1 hp2; cases hp1; cases hp2
  rw [hy1] at hy2; cases hy2
  have c1 := I.c_sp _ _ e1; have c2 := I.c_sp _ _ e2
  exact ⟨x1, _, z2, hx1, hvi _, hz2, hip, I.c_sp_trans _ _ _ c1.1 c1.2.1 c2.2.1 e1 e2⟩

/-- rdfs6: "xxx rdf:type rdf:Property ." ⇒ "xxx rdfs:subPropertyOf xxx ." -/
theorem rdfs6_sound (x : Term) (h : I.TrueUnder v ⟨x, .iri .type, .iri .Property⟩) :
    I.TrueUnder v ⟨x, .iri .subPropertyOf, x⟩ := by
  obtain ⟨s, p, o, hs, hp, ho, _, e⟩ := h
  simp only at hp ho; rw [hvi] at hp ho; cases hp; cases ho
  have hIP := (I.prop_cond s).2 e
  have spP : I.IP (I.IS .subPropertyOf) :=
    (I.prop_cond _).2 (I.domain_subject_prop _ _ (I.rdfsAx .subPropertyOf .domain .Property (by simp [rdfsAxiomsBase])))
  exact ⟨s, _, s, hs, hvi _, hs, spP, I.c_sp_refl s hIP⟩

/-- rdfs7: "aaa rdfs:subPropertyOf bbb . xxx aaa yyy ." ⇒ "xxx bbb yyy ." -/
theorem rdfs7_sound (a b x y : Term) (h1 : I.TrueUnder v ⟨a, .iri .subPropertyOf, b⟩)
    (h2 : I.TrueUnder v ⟨x, a, y⟩) : I.TrueUnder v ⟨x, b, y⟩ := by
  obtain ⟨a1, p1, b1, ha1, hp1, hb1, _, e1⟩ := h1
  obtain ⟨x2, a2, y2, hx2, ha2, hy2, _, e2⟩ := h2
  simp only at ha1 ha2 hp1 hb1; rw [hvi] at hp1; cases hp1
  rw [ha1] at ha2; cases ha2
  have c := I.c_sp _ _ e1
  exact ⟨x2, b1, y2, hx2, hb1, hy2, c.2.1, c.2.2 _ _ e2⟩

/-- rdfs8: "xxx rdf:type rdfs:Class ." ⇒ "xxx rdfs:subClassOf rdfs:Resource ." -/
theorem rdfs8_sound (x : Term) (h : I.TrueUnder v ⟨x, .iri .type, .iri .Class⟩) :
    I.TrueUnder v ⟨x, .iri .subClassOf, .iri .Resource⟩ := by
  obtain ⟨s, p, o, hs, hp, ho, _, e⟩ := h
  simp only at hp ho; rw [hvi] at hp ho; cases hp; cases ho
  have scP : I.IP (I.IS .subClassOf) :=
    (I.prop_cond _).2 (I.domain_subject_prop _ _ (I.rdfsAx .subClassOf .domain .Class (by simp [rdfsAxiomsBase])))
  exact ⟨s, _, _, hs, hvi _, hvi _, scP, I.c_sc_resource s e⟩

/-- rdfs9: "xxx rdfs:subClassOf yyy . zzz rdf:type xxx ." ⇒ "zzz rdf:type yyy ." -/
theorem rdfs9_sound (x y z : Term) (h1 : I.TrueUnder v ⟨x, .iri .subClassOf, y⟩)
    (h2 : I.TrueUnder v ⟨z, .iri .type, x⟩) : I.TrueUnder v ⟨z, .iri .type, y⟩ := by
  obtain ⟨x1, p1, y1, hx1, hp1, hy1, _, e1⟩ := h1
  obtain ⟨z2, p2, x2, hz2, hp2, hx2, _, e2⟩ := h2
  simp only at hp1 hp2 hx1 hx2; rw [hvi] at hp1 hp2; cases hp1; cases hp2
  rw [hx1] at hx2; cases hx2
  exact ⟨z2, _, y1, hz2, hvi _, hy1, I.type_IP, (I.c_sc _ _ e1).2.2 _ e2⟩

/-- rdfs10: "xxx rdf:type rdfs:Class ." ⇒ "xxx rdfs:subClassOf xxx ." -/
theorem rdfs10_sound (x : Term) (h : I.TrueUnder v ⟨x, .iri .type, .iri .Class⟩) :
    I.TrueUnder v ⟨x, .iri .subClassOf, x⟩ := by
  obtain ⟨s, p, o, hs, hp, ho, _, e⟩ := h
  simp only at hp ho; rw [hvi] at hp ho; cases hp; cases ho
  have scP : I.IP (I.IS .subClassOf) :=
    (I.prop_cond _).2 (I.domain_subject_prop _ _ (I.rdfsAx .subClassOf .domain .Class (by simp [rdfsAxiomsBase])))
  exact ⟨s, _, s, hs, hvi _, hs, scP, I.c_sc_refl s e⟩

/-- rdfs11: "xxx rdfs:subClassOf yyy . yyy rdfs:subClassOf zzz ." ⇒
    "xxx rdfs:subClassOf zzz ." -/
theorem rdfs11_sound (x y z : Term) (h1 : I.TrueUnder v ⟨x, .iri .subClassOf, y⟩)
    (h2 : I.TrueUnder v ⟨y, .iri .subClassOf, z⟩) : I.TrueUnder v ⟨x, .iri .subClassOf, z⟩ := by
  obtain ⟨x1, p1, y1, hx1, hp1, hy1, hip, e1⟩ := h1
  obtain ⟨y2, p2, z2, hy2, hp2, hz2, _, e2⟩ := h2
  simp only at hp1 hp2 hy1 hy2; rw [hvi] at hp1 hp2; cases hp1; cases hp2
  rw [hy1] at hy2; cases hy2
  have c1 := I.c_sc _ _ e1; have c2 := I.c_sc _ _ e2
  exact ⟨x1, _, z2, hx1, hvi _, hz2, hip, I.c_sc_trans _ _ _ c1.1 c1.2.1 c2.2.1 e1 e2⟩

/-- rdfs12: "xxx rdf:type rdfs:ContainerMembershipProperty ." ⇒
    "xxx rdfs:subPropertyOf rdfs:member ." -/
theorem rdfs12_sound (x : Term)
    (h : I.TrueUnder v ⟨x, .iri .type, .iri .ContainerMembershipProperty⟩) :
    I.TrueUnder v ⟨x, .iri .subPropertyOf, .iri .member⟩ := by
  obtain ⟨s, p, o, hs, hp, ho, _, e⟩ := h
  simp only at hp ho; rw [hvi] at hp ho; cases hp; cases ho
  have spP : I.IP (I.IS .subPropertyOf) :=
    (I.prop_cond _).2 (I.domain_subject_prop _ _ (I.rdfsAx .subPropertyOf .domain .Property (by simp [rdfsAxiomsBase])))
  exact ⟨s, _, _, hs, hvi _, hvi _, spP, I.c_cmp s e⟩

/-- rdfs13: "xxx rdf:type rdfs:Datatype ." ⇒ "xxx rdfs:subClassOf rdfs:Literal ." -/
theorem rdfs13_sound (x : Term) (h : I.TrueUnder v ⟨x, .iri .type, .iri .Datatype⟩) :
    I.TrueUnder v ⟨x, .iri .subClassOf, .iri .Literal⟩ := by
  obtain ⟨s, p, o, hs, hp, ho, _, e⟩ := h
  simp only at hp ho; rw [hvi] at hp ho; cases hp; cases ho
  have scP : I.IP (I.IS .subClassOf) :=
    (I.prop_cond _).2 (I.domain_subject_prop _ _ (I.rdfsAx .subClassOf .domain .Class (by simp [rdfsAxiomsBase])))
  exact ⟨s, _, _, hs, hvi _, hvi _, scP, I.c_dt_literal s e⟩

end patterns

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
