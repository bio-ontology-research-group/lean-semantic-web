import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Rules

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Complete

  RDF 1.1 Semantics, part 7 (completion pass, December 2026): items the first pass left
  simplified or omitted, and items found missing on re-inventory.
  * Section 4: isomorphism is symmetric; isomorphic graphs are mutual instances.
  * Section 5.2: entailment by a set of graphs via union or merge.
  * Section 7 / 7.1 / 7.2.1 and the change notes: the datatype map as the restriction of a
    D-interpretation to D, ill-typed literals denote nothing, "ill-typed literals are the only
    way in which a graph can be simply D-unsatisfiable" (proved, both directions).
  * Section 9: the remarks after the RDFS tables (the class extension of rdfs:Class contains
    rdfs:Class, recognized datatypes as classes, all but one RDF axiom derivable).
  * Section 10: datasets (generalized datasets, two dataset readings that respect the
    SHOULD, the blank-node co-occurrence remark, the modal-like example extension).
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## Section 4: isomorphism -/

theorem Term.inst_renameB_bnode {f : Nat → Nat} {x : Term} {c : Nat}
    (h : x.inst (renameB f) = .bnode c) : ∃ b, x = .bnode b ∧ f b = c := by
  cases x with
  | bnode b => simp [Term.inst, renameB] at h; exact ⟨b, rfl, h⟩
  | iri i => simp [Term.inst] at h
  | lit l => simp [Term.inst] at h

/-- The blank nodes of a renamed graph are the images of the blank nodes of the graph. -/
theorem Graph.inst_renameB_bnodes {G : Graph} {f : Nat → Nat} {c : Nat}
    (h : (G.inst (renameB f)).bnodes c) : ∃ b, G.bnodes b ∧ f b = c := by
  obtain ⟨t, ⟨u, hu, rfl⟩, hc⟩ := h
  rcases hc with hc | hc | hc
  · obtain ⟨b, hb, e⟩ := Term.inst_renameB_bnode hc; exact ⟨b, ⟨u, hu, Or.inl hb⟩, e⟩
  · obtain ⟨b, hb, e⟩ := Term.inst_renameB_bnode hc; exact ⟨b, ⟨u, hu, Or.inr (Or.inl hb)⟩, e⟩
  · obtain ⟨b, hb, e⟩ := Term.inst_renameB_bnode hc; exact ⟨b, ⟨u, hu, Or.inr (Or.inr hb)⟩, e⟩

/-- Section 4 (with RDF Concepts 3.6, which the document cites for "isomorphic"):
    isomorphism is symmetric: the renaming, 1:1 on the blank nodes of G, has an inverse on
    the blank nodes of H that is again 1:1. -/
theorem Graph.iso_symm {G H : Graph} (h : G.Iso H) : H.Iso G := by
  classical
  obtain ⟨f, hf, rfl⟩ := h
  let g : Nat → Nat := fun c => if hc : ∃ b, G.bnodes b ∧ f b = c then Classical.choose hc else c
  have hg : ∀ b, G.bnodes b → g (f b) = b := by
    intro b hb
    have hex : ∃ b', G.bnodes b' ∧ f b' = f b := ⟨b, hb, rfl⟩
    simp only [g, dif_pos hex]
    obtain ⟨h1, h2⟩ := Classical.choose_spec hex
    exact hf _ _ h1 hb h2
  refine ⟨g, ?_, ?_⟩
  · intro a b ha hb hab
    obtain ⟨a', ha', rfl⟩ := Graph.inst_renameB_bnodes ha
    obtain ⟨b', hb', rfl⟩ := Graph.inst_renameB_bnodes hb
    rw [hg _ ha', hg _ hb'] at hab
    rw [hab]
  · rw [Graph.inst_comp]
    have key : ∀ t, G t → t.inst (fun b => (renameB f b).inst (renameB g)) = t := by
      intro t ht
      have : t.inst (fun b => (renameB f b).inst (renameB g)) = t.inst Term.bnode := by
        apply Triple.inst_congr
        intro b hb
        simp only [renameB, Term.inst]
        rw [hg b ⟨t, ht, hb⟩]
      rw [this, Triple.inst_id]
    funext t; apply propext
    constructor
    · intro ht; exact ⟨t, ht, (key t ht).symm⟩
    · rintro ⟨u, hu, rfl⟩; rw [key u hu]; exact hu

/-- Section 4: "Isomorphic graphs are mutual instances with an invertible instance mapping"
    (both directions). -/
theorem Graph.iso_mutual_instances {G H : Graph} (h : G.Iso H) :
    H.InstanceOf G ∧ G.InstanceOf H :=
  ⟨Graph.iso_instance h, Graph.iso_instance (Graph.iso_symm h)⟩

/-- Isomorphism is reflexive (identity renaming). -/
theorem Graph.iso_refl (G : Graph) : G.Iso G := by
  refine ⟨id, fun _ _ _ _ h => h, ?_⟩
  have : renameB id = Term.bnode := rfl
  rw [this]
  exact (Graph.instanceOf_refl G).elim fun M hM => by
    funext t; apply propext
    constructor
    · intro ht; exact ⟨t, ht, (Triple.inst_id t).symm⟩
    · rintro ⟨u, hu, rfl⟩; rw [Triple.inst_id]; exact hu

/-! ## Section 5.2: entailment by a set of graphs -/

/-- Section 5.2: "To determine whether a set of graphs entails a graph, the graphs in the set
    must first be combined into one graph, either by taking the union or the merge of the
    graphs."  The union of a (finite) set of graphs. -/
def unionAll (Gs : List Graph) : Graph := fun t => ∃ G ∈ Gs, G t

/-- The merge of a finite set of graphs: graph number i has its blank node b renamed to
    b * n + i (n the number of graphs), which standardizes the graphs apart. -/
def mergeAll (Gs : List Graph) : Graph :=
  fun t => ∃ i, ∃ h : i < Gs.length, (Gs[i].inst (renameB (fun b => b * Gs.length + i))) t

/-- Entailment by a set of graphs, union reading ("Unions preserve the common meaning of
    shared blank nodes"). -/
def SetEntailsUnion (Gs : List Graph) (E : Graph) : Prop := SimpleEntails (unionAll Gs) E

/-- Entailment by a set of graphs, merge reading ("merging effectively ignores any sharing of
    blank nodes.  Merging the set of graphs produces the same definition of entailment by a
    set that was defined in the 2004 RDF 1.0 specification"). -/
def SetEntailsMerge (Gs : List Graph) (E : Graph) : Prop := SimpleEntails (mergeAll Gs) E

theorem Triple.inst_renameB_noBNodePred {t : Triple} (f : Nat → Nat)
    (h : ∀ b, t.p ≠ .bnode b) : ∀ b, (t.inst (renameB f)).p ≠ .bnode b := by
  intro b hb
  obtain ⟨c, hc, _⟩ := Term.inst_renameB_bnode hb
  exact h c hc

/-- The union of a set of graphs is an instance of their merge (Section 4.1 for two graphs,
    here for any finite set). -/
theorem unionAll_instance_mergeAll (Gs : List Graph) :
    (unionAll Gs).InstanceOf (mergeAll Gs) := by
  refine ⟨fun b => .bnode (b / Gs.length), ?_⟩
  have back : ∀ i, i < Gs.length → ∀ u : Triple,
      (u.inst (renameB (fun b => b * Gs.length + i))).inst (fun b => .bnode (b / Gs.length)) = u := by
    intro i hi u
    rw [Triple.inst_comp]
    have : (fun b => ((renameB (fun b => b * Gs.length + i)) b).inst
        (fun b => Term.bnode (b / Gs.length))) = Term.bnode := by
      funext b
      show Term.bnode ((b * Gs.length + i) / Gs.length) = Term.bnode b
      congr 1
      have hpos : 0 < Gs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hi, Nat.zero_add]
    rw [this, Triple.inst_id]
  funext t; apply propext
  constructor
  · rintro ⟨G, hG, ht⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hG
    exact ⟨_, ⟨i, hi, ⟨t, ht, rfl⟩⟩, (back i hi t).symm⟩
  · rintro ⟨u, ⟨i, hi, ⟨v, hv, rfl⟩⟩, rfl⟩
    rw [back i hi v]
    exact ⟨_, List.getElem_mem hi, hv⟩

/-- Whatever a set of graphs entails under the merge reading it also entails under the union
    reading (for graphs without blank nodes in predicate position, e.g. RDF graphs). -/
theorem setEntailsMerge_union {Gs : List Graph} (hG : ∀ G ∈ Gs, G.NoBNodePred) {E : Graph}
    (h : SetEntailsMerge Gs E) : SetEntailsUnion Gs E := by
  have hm : (mergeAll Gs).NoBNodePred := by
    rintro t ⟨i, hi, ⟨u, hu, rfl⟩⟩
    exact Triple.inst_renameB_noBNodePred _ (hG _ (List.getElem_mem hi) u hu)
  exact simpleEntails_trans (instance_entails hm (unionAll_instance_mergeAll Gs)) h

/-- The two readings differ: the union of the two Section 5.1.1 graphs that share `_:x`
    entails "Alice and Bob have a child together", their merge does not. -/
theorem union_merge_differ :
    SetEntailsUnion [ofList aliceGraph, ofList bobGraph]
        (ofList (aliceGraph ++ bobGraph)) ∧
      ¬ SetEntailsMerge [ofList aliceGraph, ofList bobGraph] (ofList (aliceGraph ++ bobGraph)) := by
  constructor
  · rintro I ⟨A, hA, h⟩
    refine ⟨A, hA, fun t ht => h t ?_⟩
    simp only [ofList, List.mem_append] at ht
    rcases ht with ht | ht
    · exact ⟨_, List.mem_cons_self .., ht⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ht⟩
  · intro h
    -- the merge is the two-triple graph with distinct blank nodes 0 and 1
    have hm : mergeAll [ofList aliceGraph, ofList bobGraph] =
        ofList [⟨exI "ex:Alice", exI "ex:hasChild", .bnode 0⟩,
                ⟨exI "ex:Bob", exI "ex:hasChild", .bnode 1⟩] := by
      funext t; apply propext
      constructor
      · rintro ⟨i, hi, ⟨u, hu, rfl⟩⟩
        match i, hi with
        | 0, _ =>
          simp only [ofList, aliceGraph, List.getElem_cons_zero, List.mem_cons,
            List.not_mem_nil, or_false] at hu
          subst hu; simp [ofList, Triple.inst, Term.inst, renameB]
        | 1, _ =>
          simp only [ofList, bobGraph, List.getElem_cons_succ, List.getElem_cons_zero,
            List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu; simp [ofList, Triple.inst, Term.inst, renameB]
      · intro ht
        simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨0, by decide, ⟨⟨exI "ex:Alice", exI "ex:hasChild", .bnode 0⟩,
            by simp [ofList, aliceGraph], by simp [Triple.inst, Term.inst, renameB]⟩⟩
        · exact ⟨1, by decide, ⟨⟨exI "ex:Bob", exI "ex:hasChild", .bnode 0⟩,
            by simp [ofList, bobGraph], by simp [Triple.inst, Term.inst, renameB]⟩⟩
    unfold SetEntailsMerge at h
    rw [hm] at h
    have hn : (ofList (aliceGraph ++ bobGraph)).NoBNodePred := by
      intro t ht b hb
      simp only [ofList, aliceGraph, bobGraph, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> cases hb
    have := (simpleEntailsB_correct _ _ hn).2 h
    revert this; decide

/-! ## Section 5 change note: IL is partial -/

/-- Section 5 change note: "In the 2004 RDF 1.0 semantics, IL was a total, rather than
    partial, mapping."  A simple interpretation in which a literal has no denotation, so that
    a triple containing it is false. -/
def partialIL : SimpleInterp :=
  { onePoint with IL := fun _ => none, IL_range := fun _ _ h => by cases h }

theorem partialIL_example :
    partialIL.IL (.typed "a" .xsdString) = none ∧
      ¬ partialIL.Sat (ofList [⟨exI "ex:a", exI "ex:p", .lit (.typed "a" .xsdString)⟩]) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨A, _, h⟩
  obtain ⟨s, p, o, _, _, ho, _⟩ :=
    h ⟨exI "ex:a", exI "ex:p", .lit (.typed "a" .xsdString)⟩ (by simp [ofList])
  cases ho

/-! ## Section 7: datatype maps and ill-typed literals (change notes) -/

open Classical in
/-- Section 7 change note: "Formally, the datatype map corresponding to the set D is the
    restriction of a D-interpretation to the set D." -/
noncomputable def DInterp.datatypeMap {T : DatatypeTheory} {D : Iri → Prop} (I : DInterp T D)
    (a : Iri) : Option I.U :=
  if D a then some (I.IS a) else none

/-- Section 7 change note: "this IRI-to-datatype mapping is globally unique and externally
    specified": for every recognized IRI other than rdf:langString, every D-interpretation's
    datatype map sends it to (the image in its universe of) the datatype the IRI identifies.
    rdf:langString is the exception (Observation O3 / review NRDF-5). -/
theorem DInterp.datatypeMap_fixed {T : DatatypeTheory} {D : Iri → Prop} (I : DInterp T D)
    (a : Iri) (ha : D a) (hne : a ≠ .langString) :
    ∃ d, T.ident a = some d ∧ I.datatypeMap a = some (I.dtv d) := by
  classical
  obtain ⟨d, hd, hIS, _⟩ := I.dt_cond a ha hne
  exact ⟨d, hd, by simp [DInterp.datatypeMap, ha, hIS]⟩

/-- Section 7.1 and its change note ("In the 2004 RDF 1.0 specification, ill-typed literals
    were required to denote a value in IR"): in RDF 1.1 an ill-typed literal denotes
    nothing in any D-interpretation. -/
theorem DInterp.illTyped_none {T : DatatypeTheory} {D : Iri → Prop} (I : DInterp T D)
    (l : Literal) (hl : IllTyped T D l) : I.IL l = none := by
  cases l with
  | lang s t => exact hl.elim
  | typed s a =>
    obtain ⟨hD, hne, d, hd, hn⟩ := hl
    obtain ⟨d', hd', _, h⟩ := I.dt_cond a hD hne
    rw [hd] at hd'; cases hd'
    rw [h, hn]; rfl

/-- Section 7.1: "literals with an unrecognized type IRI are not ill-typed". -/
theorem illTyped_recognized {T : DatatypeTheory} {D : Iri → Prop} (s : String) (a : Iri)
    (h : ¬ D a) : ¬ IllTyped T D (.typed s a) := fun hl => h hl.1

/-- Section 7.1: "The special datatype rdf:langString has no ill-typed literals. Any
    syntactically legal literal with this type will denote a value in every
    D-interpretation where D includes rdf:langString." -/
theorem DInterp.langString_denotes {T : DatatypeTheory} {D : Iri → Prop} (I : DInterp T D)
    (hD : D .langString) (s t : String) : ∃ x, I.IL (.lang s t) = some x :=
  ⟨_, I.lang_cond hD s t⟩

/-! ## Section 7.2.1: "Ill-typed literals are the only way in which a graph can be simply
    D-unsatisfiable" -/

section onlyIllTyped

variable (T : DatatypeTheory) (D : Iri → Prop)

/-- The precondition of Section 7.1 ("Let D be a set of IRIs identifying datatypes"). -/
def DIdentifies : Prop := ∀ a, D a → a ≠ .langString → ∃ d, T.ident a = some d

open Classical in
/-- A D-interpretation in which every triple whose terms all denote is true: the universe is
    `Option (Val ⊕ Dt)`, `none` is a junk resource denoted by every IRI and literal the
    conditions do not fix, and every property holds between all resources. -/
noncomputable def satModel (hD : DIdentifies T D) : DInterp T D where
  U := Option (T.Val ⊕ T.Dt)
  IR := fun _ => True
  IP := fun _ => True
  IEXT := fun _ _ _ => True
  IS := fun a => if h : D a ∧ a ≠ .langString then some (.inr (Classical.choose (hD a h.1 h.2)))
    else none
  IL := fun l => match l with
    | .lang s t => if D .langString then some (some (.inl (T.langPair s (lowerAscii t))))
        else some none
    | .typed s a => if h : D a ∧ a ≠ .langString then
          (T.L2V (Classical.choose (hD a h.1 h.2)) s).map (fun v => some (.inl v))
        else some none
  IR_nonempty := ⟨none, trivial⟩
  IEXT_dom := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩
  IS_range := fun _ => Or.inl trivial
  IL_range := fun _ _ _ => trivial
  val := fun v => some (.inl v)
  val_inj := fun _ _ h => by cases h; rfl
  dtv := fun d => some (.inr d)
  dtv_inj := fun _ _ h => by cases h; rfl
  lang_cond := fun h s t => by simp [h]
  dt_cond := by
    intro a ha hne
    refine ⟨Classical.choose (hD a ha hne), Classical.choose_spec (hD a ha hne), ?_, ?_⟩
    · simp [ha, hne]
    · intro s; simp [ha, hne]

/-- Section 7.2.1, both directions: a graph is D-satisfiable exactly when it contains no
    ill-typed literal (given the precondition that the IRIs of D identify datatypes). -/
theorem dSatisfiable_iff_no_illTyped (hD : DIdentifies T D) (G : Graph) :
    DSatisfiable T D G ↔ ∀ l, G.vocab (.lit l) → ¬ IllTyped T D l := by
  classical
  constructor
  · intro h l hl hill
    exact illTyped_unsat T D G l hill hl h
  · intro h
    refine ⟨satModel T D hD, fun _ => none, fun _ => trivial, ?_⟩
    intro t ht
    have den : ∀ x : Term, (x = t.s ∨ x = t.p ∨ x = t.o) →
        ∃ u, (satModel T D hD).plus (fun _ => none) x = some u := by
      intro x hx
      cases x with
      | bnode b => exact ⟨_, rfl⟩
      | iri i => exact ⟨_, rfl⟩
      | lit l =>
        have hv : G.vocab (.lit l) := by
          refine ⟨t, ht, ?_⟩
          rcases hx with e | e | e
          · exact Or.inl (by rw [← e]; exact Or.inl rfl)
          · exact Or.inr (Or.inl (by rw [← e]; exact Or.inl rfl))
          · exact Or.inr (Or.inr (by rw [← e]; exact Or.inl rfl))
        have hn := h l hv
        show ∃ u, (satModel T D hD).IL l = some u
        cases l with
        | lang s t' =>
          by_cases hl : D .langString
          · exact ⟨some (.inl (T.langPair s (lowerAscii t'))), by simp only [satModel, hl, if_true]⟩
          · exact ⟨none, by simp only [satModel, hl, if_false]⟩
        | typed s a =>
          by_cases hc : D a ∧ a ≠ .langString
          · have hspec := Classical.choose_spec (hD a hc.1 hc.2)
            cases hv' : T.L2V (Classical.choose (hD a hc.1 hc.2)) s with
            | none => exact absurd ⟨hc.1, hc.2, _, hspec, hv'⟩ hn
            | some v => exact ⟨some (.inl v), by simp [satModel, hc, hv']⟩
          · exact ⟨none, by simp only [satModel, hc, dif_neg, not_false_eq_true]⟩
    obtain ⟨s, hs⟩ := den t.s (Or.inl rfl)
    obtain ⟨p, hp⟩ := den t.p (Or.inr (Or.inl rfl))
    obtain ⟨o, ho⟩ := den t.o (Or.inr (Or.inr rfl))
    exact ⟨s, p, o, hs, hp, ho, trivial, trivial⟩

end onlyIllTyped

/-! ## Section 9: remarks after the RDFS tables -/

/-- Truth of a ground triple of three IRIs, for any simple interpretation. -/
theorem SimpleInterp.trueUnder_tri' (I : SimpleInterp) (a b c : Iri) :
    I.TrueUnder I.den (tri a b c) ↔ I.IP (I.IS b) ∧ I.IEXT (I.IS b) (I.IS a) (I.IS c) := by
  constructor
  · rintro ⟨s, p, o, hs, hp, ho, hip, hext⟩
    simp only [tri, SimpleInterp.den] at hs hp ho
    cases hs; cases hp; cases ho; exact ⟨hip, hext⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, _, _, rfl, rfl, rfl, h1, h2⟩

namespace RdfsInterp

variable {T : DatatypeTheory} {D : Iri → Prop} (I : RdfsInterp T D)

/-- Section 9: "The class extension of rdfs:Class contains the class rdfs:Class." -/
theorem class_in_class : I.ICEXT (I.IS .Class) (I.IS .Class) :=
  (I.sc_classes _ _ (I.rdfsAx .Datatype .subClassOf .Class (by simp [rdfsAxiomsBase]))).2

/-- Section 9: "every recognized datatype can be treated as a class whose extension is the
    value space of the datatype" (the class part; the extension is `c_valueSpace`). -/
theorem datatype_class (a : Iri) (ha : D a) : I.IC (I.IS a) :=
  (I.c_sc _ _ (I.c_dt_literal _ (I.c_datatype a ha))).1

/-- Section 9: "... and every literal with that datatype either fails to refer, or refers to
    a value in that class". -/
theorem literal_in_class (l : Literal) (hwf : l.WF) (hD : D l.dt) (x : I.U)
    (hx : I.IL l = some x) : I.ICEXT (I.IS l.dt) x :=
  (I.toRdfInterp.lit_typed l hwf hD x hx).2

end RdfsInterp

/-- Section 9: "all but one of the RDF axiomatic triples can be derived from the RDFS
    axiomatic triples and the semantic conditions on ICEXT, rdfs:domain and rdfs:range": in
    any simple interpretation that satisfies the RDFS axiomatic triples and the rdfs:domain
    condition, every RDF axiom other than `rdf:nil rdf:type rdf:List` is true.  (That this
    one is not derivable is not proved here.) -/
theorem rdf_axioms_from_rdfs (I : SimpleInterp)
    (hdom : ∀ x y u v, I.IEXT (I.IS .domain) x y → I.IEXT x u v → I.ICEXT y u)
    (hax : I.TrueGround rdfsAxioms) :
    ∀ t, rdfAxioms t → t ≠ tri .nil .type .List → I.TrueUnder I.den t := by
  have ax : ∀ a b c, tri a b c ∈ rdfsAxiomsBase → I.IEXT (I.IS b) (I.IS a) (I.IS c) :=
    fun a b c h => ((I.trueUnder_tri' a b c).1 (hax _ (Or.inl h))).2
  have dd := ax .domain .domain .Property (by simp [rdfsAxiomsBase])
  have key : ∀ x c, I.IEXT (I.IS .domain) (I.IS x) (I.IS c) →
      I.TrueUnder I.den (tri x .type .Property) := by
    intro x c h
    have e : I.IEXT (I.IS .type) (I.IS x) (I.IS .Property) := hdom _ _ _ _ dd h
    exact (I.trueUnder_tri' _ _ _).2 ⟨(I.IEXT_dom _ _ _ e).1, e⟩
  intro t ht hne
  rcases ht with ht | ⟨n, hn, ht⟩
  · simp only [rdfAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact key _ _ (ax .type .domain .Resource (by simp [rdfsAxiomsBase]))
    · exact key _ _ (ax .subject .domain .Statement (by simp [rdfsAxiomsBase]))
    · exact key _ _ (ax .predicate .domain .Statement (by simp [rdfsAxiomsBase]))
    · exact key _ _ (ax .object .domain .Statement (by simp [rdfsAxiomsBase]))
    · exact key _ _ (ax .first .domain .List (by simp [rdfsAxiomsBase]))
    · exact key _ _ (ax .rest .domain .List (by simp [rdfsAxiomsBase]))
    · exact key _ _ (ax .value .domain .Resource (by simp [rdfsAxiomsBase]))
    · exact absurd rfl hne
  · simp only [rdfAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    exact key _ .Resource (((I.trueUnder_tri' _ _ _).1
      (hax _ (Or.inr ⟨n, hn, by simp [rdfsAxiomsCmp]⟩))).2)

/-- Section 9: "Two different classes can have the same class extension": in the explicit
    RDFS interpretation `rdfsModel`, rdfs:Class and rdfs:Datatype are distinct classes with
    the same extension. -/
theorem two_classes_same_extension :
    rdfsModel.IC (rdfsModel.IS .Class) ∧ rdfsModel.IC (rdfsModel.IS .Datatype) ∧
      rdfsModel.IS .Class ≠ rdfsModel.IS .Datatype ∧
      ∀ x, rdfsModel.ICEXT (rdfsModel.IS .Class) x ↔ rdfsModel.ICEXT (rdfsModel.IS .Datatype) x := by
  refine ⟨rdfsModel.class_in_class, ?_, ?_, fun (x : MU) => ?_⟩
  · show iextM (.nm .type) (.nm .Datatype) (.nm .Class)
    rw [iextM_type, icext_cls (Or.inl rfl)]; decide
  · show MU.nm .Class ≠ MU.nm .Datatype; decide
  · show iextM (.nm .type) x (.nm .Class) ↔ iextM (.nm .type) x (.nm .Datatype)
    rw [iextM_type, iextM_type, icext_cls (Or.inl rfl), icext_cls (Or.inr rfl)]

/-! ## Section 10: RDF datasets -/

/-- Generalized RDF datasets (Section 4: "All the definitions in this document apply unchanged
    to generalized RDF triples, graphs, and datasets"; graph names may be any term): only
    distinctness of the names is required. -/
def Dataset.WFGeneralized (ds : Dataset) : Prop := (ds.named.map Prod.fst).Nodup

theorem Dataset.WF.generalized {ds : Dataset} (h : ds.WF) : ds.WFGeneralized := h.2

/-- Section 10: "The graphs in a single dataset may share blank nodes": a blank node of the
    default graph also occurs in a named graph. -/
def Dataset.DefaultSharesWithNamed (ds : Dataset) : Prop :=
  ∃ b, ds.default.bnodes b ∧ ∃ p ∈ ds.named, p.2.bnodes b

/-- All triples of a dataset (default graph and named graphs, blank nodes shared). -/
def Dataset.allTriples (ds : Dataset) : Graph := fun t => ds.default t ∨ ∃ p ∈ ds.named, p.2 t

/-- A dataset reading: the dataset is true when its default graph is. -/
def Dataset.SatDefault (I : SimpleInterp) (ds : Dataset) : Prop := I.Sat ds.default

/-- A dataset reading: the dataset is true when all its triples are, blank nodes shared
    across its graphs. -/
def Dataset.SatUnion (I : SimpleInterp) (ds : Dataset) : Prop := I.Sat ds.allTriples

/-- Section 10: "a dataset SHOULD be understood to have at least the same content as its
    default graph": both readings respect this. -/
theorem satDefault_respects : DatasetContentAtLeastDefault Dataset.SatDefault :=
  fun _ _ h => h

theorem satUnion_respects : DatasetContentAtLeastDefault Dataset.SatUnion :=
  fun _ _ ⟨A, hA, h⟩ => ⟨A, hA, fun t ht => h t (Or.inl ht)⟩

theorem Dataset.allTriples_single (L L2 : List Triple) (n : Term) :
    Dataset.allTriples ⟨ofList L, [(n, ofList L2)]⟩ = ofList (L ++ L2) := by
  funext t; apply propext
  simp [Dataset.allTriples, ofList]

/-- Section 10 example datasets: default graph `ex:a ex:p _:x`, named graph `ex:g` with
    `_:x ex:q ex:b` (sharing `_:x`); the second dataset replaces the default graph by the
    logically equivalent `ex:a ex:p _:y`. -/
def dsEx1 : Dataset :=
  ⟨ofList [⟨exI "ex:a", exI "ex:p", .bnode 0⟩], [(exI "ex:g", ofList [⟨.bnode 0, exI "ex:q", exI "ex:b"⟩])]⟩

def dsEx2 : Dataset :=
  ⟨ofList [⟨exI "ex:a", exI "ex:p", .bnode 1⟩], [(exI "ex:g", ofList [⟨.bnode 0, exI "ex:q", exI "ex:b"⟩])]⟩

/-- Section 10: "replacing the default graph of a dataset by a logically equivalent graph will
    not in general produce a structurally similar dataset, since it may for example disrupt
    co-occurrences of blank nodes between the default graph and other graphs in the
    dataset". -/
theorem dataset_replace_default :
    SimpleEquivalent dsEx1.default dsEx2.default ∧ dsEx1.DefaultSharesWithNamed ∧
      ¬ dsEx2.DefaultSharesWithNamed ∧
      ¬ SimpleEntails dsEx2.allTriples dsEx1.allTriples := by
  have n1 : (ofList [(⟨exI "ex:a", exI "ex:p", .bnode 0⟩ : Triple)]).NoBNodePred := by
    intro t ht b hb; simp [ofList] at ht; subst ht; cases hb
  have n2 : (ofList [(⟨exI "ex:a", exI "ex:p", .bnode 1⟩ : Triple)]).NoBNodePred := by
    intro t ht b hb; simp [ofList] at ht; subst ht; cases hb
  refine ⟨⟨(simpleEntailsB_correct _ _ n2).1 (by decide),
    (simpleEntailsB_correct _ _ n1).1 (by decide)⟩, ?_, ?_, ?_⟩
  · exact ⟨0, ⟨_, List.mem_singleton.2 rfl, Or.inr (Or.inr rfl)⟩, _, List.mem_singleton.2 rfl,
      ⟨_, List.mem_singleton.2 rfl, Or.inl rfl⟩⟩
  · rintro ⟨b, ⟨t, ht, hb⟩, p, hp, ⟨u, hu, hb'⟩⟩
    simp only [dsEx2, ofList, List.mem_singleton] at ht hp
    subst ht; subst hp
    simp only [ofList, List.mem_singleton] at hu; subst hu
    simp [Triple.hasNat, exI] at hb hb'
    omega
  · intro h
    have hn : (ofList ([⟨exI "ex:a", exI "ex:p", .bnode 0⟩] ++
        [(⟨.bnode 0, exI "ex:q", exI "ex:b"⟩ : Triple)])).NoBNodePred := by
      intro t ht b hb
      simp only [ofList, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl <;> cases hb
    rw [show dsEx2.allTriples = _ from Dataset.allTriples_single _ _ _,
      show dsEx1.allTriples = _ from Dataset.allTriples_single _ _ _] at h
    have := (simpleEntailsB_correct _ _ hn).2 h
    revert this; decide

theorem Dataset.graphOf_absent (ds : Dataset) (n : Term) (h : ∀ g, (n, g) ∉ ds.named) :
    ds.graphOf n = emptyGraph := by
  unfold Dataset.graphOf
  have : ds.named.find? (·.1 == n) = none := by
    rw [List.find?_eq_none]
    intro p hp hpn
    apply h p.2
    have : p.1 = n := by simpa using hpn
    rw [← this]; exact hp
  rw [this]

/-- Section 10, the modal-like example extension "(adding in empty graphs as required)": a
    dataset without a graph named n does not entail a dataset whose graph named n is
    non-empty. -/
theorem modal_missing_name (d1 d2 : Dataset) (n : Term) (g : Graph) (t : Triple)
    (h1 : ∀ g, (n, g) ∉ d1.named) (hg : (n, g) ∈ d2.named) (ht : d2.graphOf n t) :
    ¬ ModalDatasetEntails d1 d2 := by
  intro h
  have := h.2 n ⟨g, Or.inr hg⟩
  rw [Dataset.graphOf_absent d1 n h1] at this
  exact empty_entails_only_empty _ this t ht

theorem modal_refl (d : Dataset) : ModalDatasetEntails d d :=
  ⟨simpleEntails_refl _, fun _ _ => simpleEntails_refl _⟩

theorem modal_trans {d1 d2 d3 : Dataset} (h1 : ModalDatasetEntails d1 d2)
    (h2 : ModalDatasetEntails d2 d3) : ModalDatasetEntails d1 d3 := by
  refine ⟨simpleEntails_trans h1.1 h2.1, fun n hn13 => ?_⟩
  by_cases h : ∃ g, (n, g) ∈ d2.named
  · obtain ⟨g, hg⟩ := h
    exact simpleEntails_trans (h1.2 n ⟨g, Or.inr hg⟩) (h2.2 n ⟨g, Or.inl hg⟩)
  · have e2 : d2.graphOf n = emptyGraph :=
      Dataset.graphOf_absent d2 n (fun g hg => h ⟨g, hg⟩)
    have hx : ∀ t, ¬ d3.graphOf n t := by
      by_cases h3 : ∃ g, (n, g) ∈ d3.named
      · obtain ⟨g, hg⟩ := h3
        have := h2.2 n ⟨g, Or.inr hg⟩
        rw [e2] at this
        exact empty_entails_only_empty _ this
      · rw [Dataset.graphOf_absent d3 n (fun g hg => h3 ⟨g, hg⟩)]
        exact fun _ h => h
    intro I _
    obtain ⟨r, hr⟩ := I.IR_nonempty
    exact ⟨fun _ => r, fun _ => hr, fun t ht => absurd ht (hx t)⟩

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
