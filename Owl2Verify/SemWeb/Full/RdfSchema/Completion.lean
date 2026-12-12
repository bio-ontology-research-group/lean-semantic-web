import Owl2Verify.SemWeb.Full.RdfSchema.Claims

/-!
  Owl2Verify.SemWeb.Full.RdfSchema.Completion

  Completion pass (December 2026) for RDF Schema 1.1.

  (1) A second RDFS interpretation `cmModel` (all fields of the fragment's `RdfsInterpS`) in
      which one resource `ex:101` is not a property, `rdf:first` relates nothing, and
      `rdf:HTML`, `rdf:XMLLiteral` are not datatypes.  It turns three earlier
      non-derivability results into proofs of NON-ENTAILMENT (countermodels):
      5.3.3 (`S rdf:predicate P` does not entail `P rdf:type rdf:Property`; RDF 1.1 erratum 31),
      the Note in 5.2 (no first element is required), 2.6/2.7 (`rdf:HTML`, `rdf:XMLLiteral`
      are not RDFS-valid instances of `rdfs:Datatype`).
  (2) Permissions of the text ("may") as consistency statements, checked in the fragment's
      `rdfsModel`: 5.1 a resource may occur twice in a container, a container may contain
      itself; 5.2 Note, several first elements; 5.3.1 distinct statements with the same values;
      2, 5.1.5 membership properties applied to non-containers.
  (3) The n-ary forms of 3.1 and 3.2 ("more than one rdfs:range / rdfs:domain"), the
      Introduction's `eg:author` example, 2 "Classes are themselves resources".
  (4) Rules rdfs4a and rdfs4b of RDF 1.1 Semantics Appendix A added to the engine (`deriveR`),
      with soundness; rule rdfs1 is the datatype condition already in `mtAxioms`
      (`mtDatatypeCond`, D = {rdf:langString, xsd:string}; xsd:string is not in the vocabulary
      of this module).
-/

namespace Owl2Verify.SemWeb.Full.RdfSchema

open Owl2Verify.SemWeb.RdfSemantics (V Val valOf RdfsInterpS typeRel special fullP rdfsModel
  IEXTr IEXTr_full IEXTr_type typeRel_ns rdfAxV rdfsAxV rdfAxCmpV rdfsAxCmpV D11 Term Triple
  sat holds den RdfsEntails RdfsConsistent)

/-! ## A second RDFS interpretation -/

/-- The resource that is not a property in `cmModel`: the value of `ex:101` (the image of the
    one-letter IRIs `ex "P"`, `ex "S"`, `ex "L"` under `N.toV`). -/
def zV : Val := Val.nm (V.ex 101)

/-- Pairs (u, y) with u NOT an instance of y in `cmModel`. -/
def Bad (u y : Val) : Prop :=
  (u = zV ∧ (y = Val.nm V.Property ∨ y = Val.nm V.CMP)) ∨
  ((u = Val.nm V.HTML ∨ u = Val.nm V.XMLLiteral) ∧ y = Val.nm V.Datatype)

/-- Classes with a restricted extension. -/
def badT (y : Val) : Prop :=
  y = Val.nm V.Property ∨ y = Val.nm V.CMP ∨ y = Val.nm V.Datatype

/-- Properties whose subjects are all properties in `cmModel`. -/
def domP (x : Val) : Prop :=
  x = Val.nm V.domain ∨ x = Val.nm V.range ∨ x = Val.nm V.subPropertyOf

/-- Properties that relate every pair in `cmModel`. -/
def fullQ (y : Val) : Prop := fullP y ∧ y ≠ zV ∧ y ≠ Val.nm V.first

/-- Property extensions of `cmModel`. -/
def IEXTc (p x y : Val) : Prop :=
  if p = Val.nm V.type then typeRel x y ∧ ¬ Bad x y
  else if p = Val.nm V.domain then
    x ≠ zV ∧ ¬ special y ∧ (badT y → domP x ∧ y = Val.nm V.Property)
  else if p = Val.nm V.range then
    x ≠ zV ∧ ¬ special y ∧ (badT y → x = Val.nm V.subPropertyOf ∧ y = Val.nm V.Property)
  else if p = Val.nm V.subClassOf then x = y ∨ (¬ special y ∧ ∀ u, Bad u y → Bad u x)
  else if p = Val.nm V.subPropertyOf then x ≠ zV ∧ y ≠ zV ∧ (x = y ∨ fullQ y)
  else if p = Val.nm V.first then False
  else True

theorem IEXTc_type (x y : Val) : IEXTc (Val.nm V.type) x y = (typeRel x y ∧ ¬ Bad x y) := by
  simp [IEXTc]
theorem IEXTc_dom (x y : Val) : IEXTc (Val.nm V.domain) x y =
    (x ≠ zV ∧ ¬ special y ∧ (badT y → domP x ∧ y = Val.nm V.Property)) := by simp [IEXTc]
theorem IEXTc_rng (x y : Val) : IEXTc (Val.nm V.range) x y =
    (x ≠ zV ∧ ¬ special y ∧ (badT y → x = Val.nm V.subPropertyOf ∧ y = Val.nm V.Property)) := by
  simp [IEXTc]
theorem IEXTc_sc (x y : Val) : IEXTc (Val.nm V.subClassOf) x y =
    (x = y ∨ (¬ special y ∧ ∀ u, Bad u y → Bad u x)) := by simp [IEXTc]
theorem IEXTc_sp (x y : Val) : IEXTc (Val.nm V.subPropertyOf) x y =
    (x ≠ zV ∧ y ≠ zV ∧ (x = y ∨ fullQ y)) := by simp [IEXTc]
theorem IEXTc_first (x y : Val) : IEXTc (Val.nm V.first) x y = False := by simp [IEXTc]
theorem IEXTc_full (p x y : Val) (h : fullQ p) : IEXTc p x y := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, _, h7⟩ := h
  simp [IEXTc, h1, h2, h3, h4, h5, h7]

theorem typeRel_nm (x : Val) (v : V) (h1 : v ≠ V.xsdString) (h2 : v ≠ V.langString) :
    typeRel x (Val.nm v) :=
  typeRel_ns _ _ (by simp [special, h1, h2])

/-- Every resource is an instance of the classes without restricted extension. -/
theorem cm_type_ok (x : Val) (v : V) (h1 : v ≠ V.xsdString) (h2 : v ≠ V.langString)
    (h3 : ¬ Bad x (Val.nm v)) : IEXTc (Val.nm V.type) x (Val.nm v) := by
  rw [IEXTc_type]; exact ⟨typeRel_nm x v h1 h2, h3⟩

theorem bad_badT {u y : Val} (h : Bad u y) : badT y := by
  rcases h with ⟨_, h | h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- A genuine RDFS interpretation (every field of `RdfsInterpS`) in which `ex:101` is a
    resource but not a property, `rdf:first` has the empty extension, and `rdf:HTML`,
    `rdf:XMLLiteral` are not in the class extension of `rdfs:Datatype`. -/
def cmModel : RdfsInterpS where
  U := Val
  IR := fun _ => True
  IP := fun x => x ≠ zV
  IEXT := IEXTc
  IS := Val.nm
  IL := valOf
  ne := ⟨Val.nm V.type, trivial⟩
  ext_dom := fun _ _ _ _ => ⟨trivial, trivial⟩
  IS_dom := fun _ => Or.inl trivial
  IL_dom := fun _ _ _ => trivial
  strVal := Val.str
  langVal := Val.lng
  il_str := by intro s; simp [valOf]
  il_lang := by intro s t; simp [valOf]
  ip_iff := by
    intro x
    rw [IEXTc_type]
    constructor
    · intro h; exact ⟨typeRel_nm x _ (by decide) (by decide), by simp [Bad, h]⟩
    · intro h e; apply h.2; left; exact ⟨e, Or.inl rfl⟩
  vs_str := by
    intro x; rw [IEXTc_type]
    constructor
    · intro h; exact h.1.1 rfl
    · intro h; exact ⟨⟨fun _ => h, fun e => by simp at e⟩, by simp [Bad, zV]⟩
  vs_lang := by
    intro x; rw [IEXTc_type]
    constructor
    · intro h; exact h.1.2 rfl
    · intro h; exact ⟨⟨fun e => by simp at e, fun _ => h⟩, by simp [Bad, zV]⟩
  ax := by
    simp [rdfAxV, IEXTc, Bad, typeRel, zV]
  axCmp := by
    intro n _ a ha
    simp only [rdfAxCmpV, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    simp [IEXTc, Bad, typeRel, zV]
  res_all := by intro x _; exact cm_type_ok x _ (by decide) (by decide) (by simp [Bad])
  dt := by
    intro d hd
    simp only [D11, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact cm_type_ok _ _ (by decide) (by decide) (by simp [Bad, zV])
    · exact cm_type_ok _ _ (by decide) (by decide) (by simp [Bad, zV])
  dom := by
    intro x y u v h hx hu
    rw [IEXTc_dom] at h
    rw [IEXTc_type]
    refine ⟨typeRel_ns _ _ h.2.1, fun hb => ?_⟩
    obtain ⟨hd, rfl⟩ := h.2.2 (bad_badT hb)
    have hz : u = zV := by
      rcases hb with ⟨e, _⟩ | ⟨_, e⟩
      · exact e
      · simp at e
    subst hz
    rcases hd with rfl | rfl | rfl
    · rw [IEXTc_dom] at hu; exact hu.1 rfl
    · rw [IEXTc_rng] at hu; exact hu.1 rfl
    · rw [IEXTc_sp] at hu; exact hu.1 rfl
  rng := by
    intro x y u v h hx hu
    rw [IEXTc_rng] at h
    rw [IEXTc_type]
    refine ⟨typeRel_ns _ _ h.2.1, fun hb => ?_⟩
    obtain ⟨rfl, rfl⟩ := h.2.2 (bad_badT hb)
    have hz : v = zV := by
      rcases hb with ⟨e, _⟩ | ⟨_, e⟩
      · exact e
      · simp at e
    subst hz
    rw [IEXTc_sp] at hu; exact hu.2.1 rfl
  sp_refl := by intro x hx; rw [IEXTc_sp]; exact ⟨hx, hx, Or.inl rfl⟩
  sp_trans := by
    intro x y z _ _ _ h1 h2
    rw [IEXTc_sp] at h1 h2 ⊢
    refine ⟨h1.1, h2.2.1, ?_⟩
    rcases h2.2.2 with rfl | h
    · exact h1.2.2
    · exact Or.inr h
  sub_prop := by
    intro x y h
    rw [IEXTc_sp] at h
    refine ⟨h.1, h.2.1, ?_⟩
    rcases h.2.2 with rfl | h
    · exact fun _ _ h => h
    · exact fun u v _ => IEXTc_full y u v h
  class_res := by
    intro x _; rw [IEXTc_sc]; exact Or.inr ⟨by simp [special], fun u hb => by simp [Bad] at hb⟩
  sc_refl := by intro x _; rw [IEXTc_sc]; exact Or.inl rfl
  sc_trans := by
    intro x y z _ _ _ h1 h2
    rw [IEXTc_sc] at h1 h2 ⊢
    rcases h2 with rfl | ⟨hs, h2⟩
    · exact h1
    · rcases h1 with rfl | ⟨_, h1⟩
      · exact Or.inr ⟨hs, h2⟩
      · exact Or.inr ⟨hs, fun u hb => h1 u (h2 u hb)⟩
  sc_sub := by
    intro x y h
    rw [IEXTc_sc] at h
    refine ⟨cm_type_ok x _ (by decide) (by decide) (by simp [Bad]),
      cm_type_ok y _ (by decide) (by decide) (by simp [Bad]), ?_⟩
    rcases h with rfl | ⟨hs, h⟩
    · exact fun _ h => h
    · intro u hu
      rw [IEXTc_type] at hu ⊢
      exact ⟨typeRel_ns _ _ hs, fun hb => hu.2 (h u hb)⟩
  cmp_sub := by
    intro x hx
    rw [IEXTc_type] at hx
    rw [IEXTc_sp]
    have hxz : x ≠ zV := fun e => hx.2 (Or.inl ⟨e, Or.inr rfl⟩)
    exact ⟨hxz, by simp [zV], Or.inr ⟨by simp [fullP], by simp [zV], by simp⟩⟩
  dt_lit := by
    intro x _; rw [IEXTc_sc]; exact Or.inr ⟨by simp [special], fun u hb => by simp [Bad] at hb⟩
  axRdfs := by
    simp [rdfsAxV, IEXTc, Bad, badT, domP, typeRel, special, zV, fullQ, fullP]
  axRdfsCmp := by
    intro n _ a ha
    simp only [rdfsAxCmpV, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [IEXTc, Bad, badT, typeRel, special, zV]


/-- Truth of a ground triple of this module in `cmModel`, unfolded. -/
theorem cm_gAtom (t : Tp) : gAtom cmModel t ↔
    (Val.nm t.p.toV ≠ zV ∧ IEXTc (Val.nm t.p.toV) (Val.nm t.s.toV) (Val.nm t.o.toV)) := Iff.rfl

theorem toV_P : (N.ext "P").toV = V.ex 101 := by decide
theorem toV_S : (N.ext "S").toV = V.ex 101 := by decide
theorem toV_L : (N.ext "L").toV = V.ex 101 := by decide

/-! ## Countermodels: statements of the text that RDFS does not entail -/

/-- 5.3.3 "A triple of the form: S rdf:predicate P states that S is an instance of
    rdf:Statement, that P is an instance of rdf:Property and that the predicate of S is P."
    The clause "P is an instance of rdf:Property" is NOT an RDFS entailment: `cmModel` satisfies
    `S rdf:predicate P` and not `P rdf:type rdf:Property` (the stated range of `rdf:predicate` is
    `rdfs:Resource`).  This is RDF 1.1 erratum 31 ("Inconsistent description of the domain of
    rdf:property", linked to #ch_predicate); RDF 1.2 Schema reads "P is an instance of
    rdfs:Resource".  Section 5.3 is non-normative and RDF Semantics prevails (Section 1).
    (Both one-letter IRIs denote `ex:101`, which only strengthens the countermodel.) -/
theorem S5_3_3_predicate_not_Property_entailed :
    ¬ Entails [tp (.ext "S") S.predicate (.ext "P")] [tp (.ext "P") S.type S.Property] := by
  intro h
  have hs : satG cmModel [tp (.ext "S") S.predicate (.ext "P")] := by
    intro t ht
    rw [List.mem_singleton] at ht; subst ht
    rw [cm_gAtom]
    simp only [tp, toV_S, toV_P]
    exact ⟨by simp [zV, N.toV, RdfName.toV],
      IEXTc_full _ _ _ (by simp [fullQ, fullP, zV, N.toV, RdfName.toV])⟩
  have h2 := (cm_gAtom _).1 (h cmModel hs _ (List.mem_singleton_self _))
  simp only [tp, toV_P] at h2
  have h3 := h2.2
  change IEXTc (Val.nm V.type) (Val.nm (V.ex 101)) (Val.nm V.Property) at h3
  rw [IEXTc_type] at h3
  exact h3.2 (Or.inl ⟨rfl, Or.inl rfl⟩)

/-- The note in 5.2: "RDFS does not require ... that a list-like structure have a first
    element", in the exact form of RDF Semantics (a blank node for the unknown first element):
    `L rdf:rest rdf:nil` does not RDFS-entail `L rdf:first _:b`.  Also shows that the
    "has one item" of 5.2.4 is not an RDFS consequence (informal intent). -/
theorem S5_2_note_first_not_required :
    ¬ RdfsEntails [⟨Term.iri (V.ex 7), Term.iri V.rest, Term.iri V.nil⟩]
      [⟨Term.iri (V.ex 7), Term.iri V.first, Term.bnode 0⟩] := by
  intro h
  have hs : sat cmModel.toInterp [⟨Term.iri (V.ex 7), Term.iri V.rest, Term.iri V.nil⟩] := by
    refine ⟨fun _ => Val.nm V.type, fun _ => trivial, ?_⟩
    intro t ht
    rw [List.mem_singleton] at ht; subst ht
    exact ⟨Val.nm (V.ex 7), Val.nm V.rest, Val.nm V.nil, rfl, rfl, rfl,
      show Val.nm V.rest ≠ zV by simp [zV],
      show IEXTc (Val.nm V.rest) (Val.nm (V.ex 7)) (Val.nm V.nil) from
        IEXTc_full _ _ _ (by simp [fullQ, fullP, zV])⟩
  obtain ⟨A, _, hE⟩ := h cmModel hs
  obtain ⟨s, p, o, _, hp, _, _, hex⟩ := hE _ (List.mem_singleton_self _)
  have hp' : Val.nm V.first = p := Option.some.inj hp
  subst hp'
  change IEXTc (Val.nm V.first) s o at hex
  simp [IEXTc] at hex

/-- The same, over the ground graphs of this module, for every candidate first element. -/
theorem S5_2_4_rest_nil_no_first_entailed (O : N) :
    ¬ Entails [tp (.ext "L") S.rest S.nil] [tp (.ext "L") S.first O] := by
  intro h
  have hs : satG cmModel [tp (.ext "L") S.rest S.nil] := by
    intro t ht
    rw [List.mem_singleton] at ht; subst ht
    rw [cm_gAtom]
    exact ⟨by simp [zV, tp, N.toV, RdfName.toV],
      IEXTc_full _ _ _ (by simp [fullQ, fullP, zV, tp, N.toV, RdfName.toV])⟩
  have h2 := ((cm_gAtom _).1 (h cmModel hs _ (List.mem_singleton_self _))).2
  change IEXTc (Val.nm V.first) _ _ at h2
  rw [IEXTc_first] at h2
  exact h2

/-- 2.6, 2.7 (non-normative) "rdf:HTML is an instance of rdfs:Datatype", "rdf:XMLLiteral is an
    instance of rdfs:Datatype": neither is RDFS-valid for D = {rdf:langString, xsd:string}
    (countermodel `cmModel`).  RDF 1.1 Semantics lets an interpretation "fail to recognize"
    these datatypes; same finding as the earlier full RDF Semantics translation (O6 there)
    and review NRDF-1. -/
theorem S2_6_7_HTML_XMLLiteral_not_entailed :
    ¬ Entails [] [tp S.HTML S.type S.Datatype] ∧
    ¬ Entails [] [tp S.XMLLiteral S.type S.Datatype] := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := ((cm_gAtom _).1 (h cmModel (fun _ h => by simp at h) _
      (List.mem_singleton_self _))).2
    change IEXTc (Val.nm V.type) (Val.nm V.HTML) (Val.nm V.Datatype) at h2
    rw [IEXTc_type] at h2
    exact h2.2 (Or.inr ⟨Or.inl rfl, rfl⟩)
  · have h2 := ((cm_gAtom _).1 (h cmModel (fun _ h => by simp at h) _
      (List.mem_singleton_self _))).2
    change IEXTc (Val.nm V.type) (Val.nm V.XMLLiteral) (Val.nm V.Datatype) at h2
    rw [IEXTc_type] at h2
    exact h2.2 (Or.inr ⟨Or.inr rfl, rfl⟩)

/-- `cmModel` is not degenerate for the other statements: the 5.3.3 premise is RDFS-satisfiable
    together with `rdf:Statement` typing (checks the countermodel is not vacuous). -/
theorem cm_predicate_premise_statement :
    satG cmModel [tp (.ext "S") S.predicate (.ext "P"), tp (.ext "S") S.type S.Statement] := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · rw [cm_gAtom]; simp only [tp, toV_S, toV_P]
    exact ⟨by simp [zV, N.toV, RdfName.toV],
      IEXTc_full _ _ _ (by simp [fullQ, fullP, zV, N.toV, RdfName.toV])⟩
  · rw [cm_gAtom]; simp only [tp, N.toV, RdfName.toV]
    exact ⟨by simp [zV],
      cm_type_ok _ _ (by decide) (by decide) (by simp [Bad, zV])⟩

/-! ## Permissions of the text, as RDFS-consistency -/

/-- Truth of a ground triple in the fragment's `rdfsModel` for a predicate that relates all. -/
theorem rm_full (t : Tp) (h : fullP (Val.nm t.p.toV)) : gAtom rdfsModel t :=
  ⟨trivial, IEXTr_full _ _ _ h⟩

/-- 5.1 "The same resource may appear in a container more than once. Unlike containment in the
    physical world, a container may be contained in itself." -/
theorem S5_1_container_repeat_and_self (C x : N) :
    ∃ I : RdfsInterpS, satG I [tp C (S.cmp 1) x, tp C (S.cmp 2) x, tp C (S.cmp 3) C] :=
  ⟨rdfsModel, fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> exact rm_full _ (by simp [fullP, tp, N.toV])⟩

/-- 5.2 Note "RDFS does not require that there be only one first element of a list-like
    structure": two distinct first elements are RDFS-consistent. -/
theorem S5_2_note_several_first (L : N) :
    ∃ I : RdfsInterpS, satG I [tp L S.first (.ext "a"), tp L S.first (.ext "bb")] ∧
      I.IS (N.ext "a").toV ≠ I.IS (N.ext "bb").toV :=
  ⟨rdfsModel, fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact rm_full _ (by simp [fullP, tp, N.toV, RdfName.toV]),
   show Val.nm (N.ext "a").toV ≠ Val.nm (N.ext "bb").toV by decide⟩

/-- 5.3.1 "Different individual rdf:Statement instances may have the same values for their
    rdf:predicate, rdf:subject and rdf:object properties." -/
theorem S5_3_1_same_values (a b c : N) :
    ∃ I : RdfsInterpS,
      satG I [tp (.ext "s1") S.subject a, tp (.ext "s1") S.predicate b, tp (.ext "s1") S.object c,
              tp (.ext "s22") S.subject a, tp (.ext "s22") S.predicate b,
              tp (.ext "s22") S.object c] ∧
      I.IS (N.ext "s1").toV ≠ I.IS (N.ext "s22").toV :=
  ⟨rdfsModel, fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact rm_full _ (by simp [fullP, tp, N.toV, RdfName.toV]),
   show Val.nm (N.ext "s1").toV ≠ Val.nm (N.ext "s22").toV by decide⟩

/-! ## The n-ary statements of 3.1, 3.2 and small worked statements -/

/-- 3.1 "Where P has more than one rdfs:range property, then the resources denoted by the
    objects of triples with predicate P are instances of all the classes stated by the
    rdfs:range properties", for any finite list of ranges. -/
theorem S3_1_all_ranges (P x y : N) (Cs : List N) :
    Entails (Cs.map (fun C => tp P S.range C) ++ [tp x P y]) (Cs.map (fun C => tp y S.type C)) := by
  intro I h t ht
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 ht
  exact r3 I (h _ (List.mem_append_left _ (List.mem_map_of_mem hC)))
    (h _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- 3.2 "Where a property P has more than one rdfs:domain property, then the resources
    denoted by subjects of triples with predicate P are instances of all the classes stated",
    for any finite list of domains. -/
theorem S3_2_all_domains (P x y : N) (Cs : List N) :
    Entails (Cs.map (fun C => tp P S.domain C) ++ [tp x P y]) (Cs.map (fun C => tp x S.type C)) := by
  intro I h t ht
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 ht
  exact r2 I (h _ (List.mem_append_left _ (List.mem_map_of_mem hC)))
    (h _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- Section 1 example: "define the eg:author property to have a domain of eg:Document and a
    range of eg:Person"; any subject of eg:author is then a document and any value a person. -/
theorem S1_author_example (d p : N) :
    Entails [tp (.ext "eg:author") S.domain (.ext "eg:Document"),
             tp (.ext "eg:author") S.range (.ext "eg:Person"), tp d (.ext "eg:author") p]
      [tp d S.type (.ext "eg:Document"), tp p S.type (.ext "eg:Person")] := by
  intro I h t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I (h (tp (.ext "eg:author") S.domain (.ext "eg:Document")) (by simp))
      (h (tp d (.ext "eg:author") p) (by simp))
  · exact r3 I (h (tp (.ext "eg:author") S.range (.ext "eg:Person")) (by simp))
      (h (tp d (.ext "eg:author") p) (by simp))

/-- 2 "Classes are themselves resources." -/
theorem S2_classes_are_resources (C : N) :
    Entails [tp C S.type S.Class] [tp C S.type S.Resource] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact (S2_1_things_are_resources C S.type S.Class) I h _ (by simp)

/-- 2 "If a class C' is a super-class of a class C, then all instances of C are also
    instances of C'" and 3 the same for super-properties: the inverse readings are the same
    triples, so `S2_subclass_instances` and `S3_subproperty_pairs` cover them; stated here for
    the record. -/
theorem S2_3_superclass_superproperty (C D x P Q u v : N) :
    Entails [tp C S.subClassOf D, tp x S.type C] [tp x S.type D] ∧
    Entails [tp P S.subPropertyOf Q, tp u P v] [tp u Q v] :=
  ⟨S2_subclass_instances C D x, S3_subproperty_pairs P Q u v⟩

/-! ## Rules rdfs4a and rdfs4b -/

/-- RDF 1.1 Semantics Appendix A, rdfs4a "xxx aaa yyy . => xxx rdf:type rdfs:Resource ." and
    rdfs4b "xxx aaa yyy . => yyy rdf:type rdfs:Resource ." -/
def rule4 (G : List Tp) : List Tp :=
  G.flatMap fun t => [tp t.s S.type S.Resource, tp t.o S.type S.Resource]

/-- All one-step consequences under rules rdfs2-rdfs13 (rdfs1 is `mtDatatypeCond`). -/
def deriveR (G : List Tp) : List Tp := derive G ++ rule4 G

def closureRAux : Nat → List Tp → List Tp
  | 0, G => G
  | n + 1, G => closureRAux n (addNew G (deriveR G))

/-- Closure under all RDFS rules (fuel = rounds, modelling note). -/
def closureR (n : Nat) (G : List Tp) : List Tp := closureRAux n (addNew [] G)

def isClosedR (G : List Tp) : Bool := (deriveR G).all G.contains

theorem rule4_sound (I : RdfsInterpS) (G : List Tp) (h : satG I G) : satG I (rule4 G) := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
  have hr := I.ext_dom _ _ _ (h u hu).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨ipType I, I.res_all _ hr.1⟩
  · exact ⟨ipType I, I.res_all _ hr.2⟩

theorem deriveR_sound (I : RdfsInterpS) (G : List Tp) (h : satG I G) : satG I (deriveR G) := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact derive_sound I G h t ht
  · exact rule4_sound I G h t ht

theorem closureR_sound (I : RdfsInterpS) (n : Nat) (G : List Tp) (h : satG I G) :
    satG I (closureR n G) := by
  suffices H : ∀ n G, satG I G → satG I (closureRAux n G) from
    H n _ (addNew_sound I [] G (fun _ h => by simp at h) h)
  intro n
  induction n with
  | zero => intro G h; exact h
  | succ n ih => intro G h; exact ih _ (addNew_sound I G _ h (deriveR_sound I G h))

/-- Rule rdfs4a, b on a one-triple graph (validation). -/
theorem rule4_example :
    rule4 [tp (.ext "S") S.predicate (.ext "P")] =
      [tp (.ext "S") S.type S.Resource, tp (.ext "P") S.type S.Resource] := by decide

/-- With all rules (rdfs1 as `mtDatatypeCond`, rdfs2-rdfs13 including rdfs4a, rdfs4b), the
    closure of the axiomatic triples (rdf:_1, rdf:_2) plus `S rdf:predicate P` is certified
    closed and still lacks `P rdf:type rdf:Property`; agrees with the countermodel
    `S5_3_3_predicate_not_Property_entailed`. -/
theorem S5_3_3_predicate_not_Property_allRules :
    tp (.ext "P") S.type S.Property ∉
      closureR 3 (mtAxioms 2 ++ [tp (.ext "S") S.predicate (.ext "P")]) ∧
    isClosedR (closureR 3 (mtAxioms 2 ++ [tp (.ext "S") S.predicate (.ext "P")])) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.RdfSchema
