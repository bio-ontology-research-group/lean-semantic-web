import Owl2Verify.SemWeb.Full.Powder.Processor

/-!
# POWDER: theorems about the semantic extension

What the formal semantics delivers, and where it stops:

* `hv_matches_iff`, `hv_notmatches_iff`, `iriset_ext_iff`, `notCE_ext_iff`: under the semantic
  extension of FORMAL 4.3, for a resource with a single name `u` and well-formed regular
  expressions, membership in the POWDER-S class of a POWDER-BASE IRI set is exactly the
  regular-expression reading of the set (`baseMember`), and membership in its `_not` class is
  exactly non-membership.
* `ol_scope_iff`, `ol_exclusive`: the ordered-list encoding of FORMAL 3.1 gives first-match
  semantics and mutually exclusive scopes, under the same single-name hypothesis.
* `illformed_empty`: if a regular expression is not well formed, both its `matchesregex` and
  `notmatchesregex` restrictions are empty.
* `two_names_both`: a resource with two names, one matching and one not, belongs to both
  restrictions — so the `iriset_n` and `iriset_n_not` classes overlap (see Observations).
* `se2_two_names`, `se2_someDT_empty`: the informative OWL 2 variant (FORMAL 4.6): with the
  functional `wdrs:hasIRI`, two names for one resource are contradictory, and a `someValuesFrom`
  over `xsd:string` is empty for named resources if `xsd:string` and `xsd:anyURI` literals
  denote different values.
-/

namespace Owl2Verify.SemWeb.Full.Powder

variable {D : Type} {I : Interp D} {pat : String → String → Bool} {eng : RegexEngine}

/-! ## Unfolding lemmas -/

theorem ext_hasValue (p : String) (v : Value) (x : D) :
    ext I pat (.hasValue p v) x = I.IEXT (I.IS p) x (I.val v) := by
  simp [ext]

theorem extAll_cons (e : CE) (es : List CE) (x : D) :
    extAll I pat (e :: es) x = (ext I pat e x ∧ extAll I pat es x) := by
  simp [extAll]

theorem extAny_cons (e : CE) (es : List CE) (x : D) :
    extAny I pat (e :: es) x = (ext I pat e x ∨ extAny I pat es x) := by
  simp [extAny]

theorem ext_inter (es : List CE) (x : D) : ext I pat (.inter es) x = extAll I pat es x := by
  simp [ext]

theorem ext_union (es : List CE) (x : D) : ext I pat (.union es) x = extAny I pat es x := by
  simp [ext]

theorem extAll_iff (es : List CE) (x : D) :
    extAll I pat es x ↔ ∀ e ∈ es, ext I pat e x := by
  induction es with
  | nil => simp [extAll]
  | cons e es ih => simp [extAll_cons, ih]

theorem extAny_iff (es : List CE) (x : D) :
    extAny I pat es x ↔ ∃ e ∈ es, ext I pat e x := by
  induction es with
  | nil => simp [extAny]
  | cons e es ih => simp [extAny_cons, ih]

/-! ## The semantic extension on single-named resources -/

/-- A resource has the single name `u`. -/
def UniqueName (I : Interp D) (u : String) : Prop := ∀ v, I.IS v = I.IS u → v = u

/-- FORMAL 4.3: for a well-formed `reg` and a resource named only `u`, the `matchesregex`
restriction holds iff `u` matches. -/
theorem hv_matches_iff (hSE : SE eng I) {u r : String} (hu : UniqueName I u)
    (hwf : eng.wf r = true) :
    ext I pat (.hasValue matchesP (reLit r)) (I.IS u) ↔ eng.matchesRe r u = true := by
  rw [ext_hasValue]
  show I.IEXT (I.IS matchesP) (I.IS u) (I.LV (reLit r)) ↔ _
  rw [(hSE (I.IS u) r).1]
  constructor
  · intro ⟨_, v, hv, he⟩
    rw [hu v he] at hv
    exact hv
  · intro h
    exact ⟨hwf, u, h, rfl⟩

/-- FORMAL 4.3, `notmatchesregex`. -/
theorem hv_notmatches_iff (hSE : SE eng I) {u r : String} (hu : UniqueName I u)
    (hwf : eng.wf r = true) :
    ext I pat (.hasValue notmatchesP (reLit r)) (I.IS u) ↔ eng.matchesRe r u = false := by
  rw [ext_hasValue]
  show I.IEXT (I.IS notmatchesP) (I.IS u) (I.LV (reLit r)) ↔ _
  rw [(hSE (I.IS u) r).2]
  constructor
  · intro ⟨_, v, hv, he⟩
    rw [hu v he] at hv
    exact hv
  · intro h
    exact ⟨hwf, u, h, rfl⟩

/-- Both restrictions are empty for a regular expression that is not well formed
("reg conforms with regular expression syntax" is a condition of both clauses). -/
theorem illformed_empty (hSE : SE eng I) {r : String} (hbad : eng.wf r = false) (x : D) :
    ¬ ext I pat (.hasValue matchesP (reLit r)) x ∧
    ¬ ext I pat (.hasValue notmatchesP (reLit r)) x := by
  rw [ext_hasValue, ext_hasValue]
  show ¬ I.IEXT (I.IS matchesP) x (I.LV (reLit r)) ∧ ¬ I.IEXT (I.IS notmatchesP) x (I.LV (reLit r))
  rw [(hSE x r).1, (hSE x r).2]
  constructor
  · intro ⟨h, _⟩; rw [hbad] at h; exact Bool.false_ne_true h
  · intro ⟨h, _⟩; rw [hbad] at h; exact Bool.false_ne_true h

/-- The IRI set class of a POWDER-BASE IRI set coincides with its regular-expression meaning
(FORMAL 4.3 "build up an OWL Class to represent the IRI set"), for single-named resources and
well-formed expressions. -/
theorem iriset_ext_iff (hSE : SE eng I) {u : String} (hu : UniqueName I u) :
    ∀ (s : IriSet), baseWellFormed eng s = true →
      (ext I pat (irisetCE s) (I.IS u) ↔ baseMember eng s u = true) := by
  intro s
  rw [irisetCE, ext_inter]
  induction s with
  | nil => intro _; simp [extAll, baseMember]
  | cons c cs ih =>
    intro hwf
    simp only [baseWellFormed, List.all_cons, Bool.and_eq_true] at hwf
    have ih' := ih hwf.2
    cases c with
    | regex pol r =>
      have hr : eng.wf r = true := hwf.1
      cases pol
      · -- include
        simp only [List.filterMap_cons, restrOf, extAll_cons, baseMember, List.all_cons,
          baseTest, Bool.and_eq_true]
        rw [hv_matches_iff hSE hu hr]
        exact and_congr Iff.rfl ih'
      · -- exclude
        simp only [List.filterMap_cons, restrOf, extAll_cons, baseMember, List.all_cons,
          baseTest, Bool.and_eq_true, Bool.not_eq_true']
        rw [hv_notmatches_iff hSE hu hr]
        exact and_congr Iff.rfl ih'
    | list _ _ _ => simp [baseWfC] at hwf
    | querycontains _ _ _ => simp [baseWfC] at hwf
    | iripattern _ _ => simp [baseWfC] at hwf
    | foreign _ => simp [baseWfC] at hwf

/-- The `_not` class (FORMAL 4.3, Example 3-8b) is exactly the complement, for single-named
resources and well-formed expressions. -/
theorem notCE_ext_iff (hSE : SE eng I) {u : String} (hu : UniqueName I u) :
    ∀ (s : IriSet), baseWellFormed eng s = true →
      (ext I pat (notCE s) (I.IS u) ↔ baseMember eng s u = false) := by
  intro s
  rw [notCE, ext_union]
  induction s with
  | nil => intro _; simp [extAny, baseMember]
  | cons c cs ih =>
    intro hwf
    simp only [baseWellFormed, List.all_cons, Bool.and_eq_true] at hwf
    have ih' := ih hwf.2
    cases c with
    | regex pol r =>
      have hr : eng.wf r = true := hwf.1
      cases pol
      · -- include
        simp only [List.filterMap_cons, notRestrOf, extAny_cons, baseMember, List.all_cons,
          baseTest, Bool.and_eq_false_iff]
        rw [hv_notmatches_iff hSE hu hr]
        exact or_congr Iff.rfl ih'
      · -- exclude
        simp only [List.filterMap_cons, notRestrOf, extAny_cons, baseMember, List.all_cons,
          baseTest, Bool.and_eq_false_iff, Bool.not_eq_false']
        rw [hv_matches_iff hSE hu hr]
        exact or_congr Iff.rfl ih'
    | list _ _ _ => simp [baseWfC] at hwf
    | querycontains _ _ _ => simp [baseWfC] at hwf
    | iripattern _ _ => simp [baseWfC] at hwf
    | foreign _ => simp [baseWfC] at hwf

/-! ## Ordered lists (FORMAL 3.1) -/

/-- The class of the DR at a position of an ordered list, with the `_not` classes of the
preceding DRs inlined (their `owl:equivalentClass` definitions in `olAxioms`): FORMAL 3.1 "the
intersection of the iriset of the current DR and the 'not' irisets from all preceding DRs". -/
def olCE (prev : List IriSet) (s : IriSet) : CE := .inter (irisetCE s :: prev.map notCE)

/-- First-match semantics: the DR's class holds iff its IRI set matches and no earlier one
does. -/
theorem ol_scope_iff (hSE : SE eng I) {u : String} (hu : UniqueName I u)
    (prev : List IriSet) (s : IriSet)
    (hwf : baseWellFormed eng s = true) (hprev : ∀ t ∈ prev, baseWellFormed eng t = true) :
    ext I pat (olCE prev s) (I.IS u) ↔
      (baseMember eng s u = true ∧ ∀ t ∈ prev, baseMember eng t u = false) := by
  rw [olCE, ext_inter, extAll_cons, iriset_ext_iff hSE hu s hwf, extAll_iff]
  apply and_congr Iff.rfl
  constructor
  · intro h t ht
    exact (notCE_ext_iff hSE hu t (hprev t ht)).1 (h (notCE t) (List.mem_map_of_mem ht))
  · intro h e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact (notCE_ext_iff hSE hu t (hprev t ht)).2 (h t ht)

/-- FORMAL Example 3-8: "belonging to description_1 automatically precludes belonging to
description_2 and description_3": two positions of an ordered list never share a single-named
resource. -/
theorem ol_exclusive (hSE : SE eng I) {u : String} (hu : UniqueName I u)
    (pre mid : List IriSet) (a b : IriSet)
    (hwa : baseWellFormed eng a = true) (hwb : baseWellFormed eng b = true)
    (hpre : ∀ t ∈ pre, baseWellFormed eng t = true)
    (hmid : ∀ t ∈ mid, baseWellFormed eng t = true) :
    ¬ (ext I pat (olCE pre a) (I.IS u) ∧ ext I pat (olCE (pre ++ a :: mid) b) (I.IS u)) := by
  intro ⟨h1, h2⟩
  have hall : ∀ t ∈ pre ++ a :: mid, baseWellFormed eng t = true := by
    intro t ht
    rcases List.mem_append.1 ht with h | h
    · exact hpre t h
    · rcases List.mem_cons.1 h with h' | h'
      · rw [h']; exact hwa
      · exact hmid t h'
  have e1 := (ol_scope_iff hSE hu pre a hwa hpre).1 h1
  have e2 := (ol_scope_iff hSE hu (pre ++ a :: mid) b hwb hall).1 h2
  have : baseMember eng a u = false := e2.2 a (List.mem_append_right _ (List.mem_cons_self))
  rw [e1.1] at this
  exact Bool.noConfusion this

/-! ## Resources with several names -/

/-- If two names of one resource are on different sides of a regular expression, the resource
is in both the `matchesregex` and the `notmatchesregex` restriction (the semantic extension
quantifies existentially over names). -/
theorem two_names_both (hSE : SE eng I) {r u1 u2 : String} (hwf : eng.wf r = true)
    (h1 : eng.matchesRe r u1 = true) (h2 : eng.matchesRe r u2 = false)
    (heq : I.IS u1 = I.IS u2) :
    ext I pat (.hasValue matchesP (reLit r)) (I.IS u1) ∧
    ext I pat (.hasValue notmatchesP (reLit r)) (I.IS u1) := by
  rw [ext_hasValue, ext_hasValue]
  show I.IEXT (I.IS matchesP) (I.IS u1) (I.LV (reLit r)) ∧
    I.IEXT (I.IS notmatchesP) (I.IS u1) (I.LV (reLit r))
  rw [(hSE (I.IS u1) r).1, (hSE (I.IS u1) r).2]
  exact ⟨⟨hwf, u1, h1, rfl⟩, ⟨hwf, u2, h2, heq.symm⟩⟩

/-- Consequence for an ordered list whose first DR has the IRI set `[includeregex r]`: the
resource is both in `iriset_1` and in `iriset_1_not`. -/
theorem two_names_iriset_and_not (hSE : SE eng I) {r u1 u2 : String} (hwf : eng.wf r = true)
    (h1 : eng.matchesRe r u1 = true) (h2 : eng.matchesRe r u2 = false)
    (heq : I.IS u1 = I.IS u2) :
    ext I pat (irisetCE [.regex .include r]) (I.IS u1) ∧
    ext I pat (notCE [.regex .include r]) (I.IS u1) := by
  have h := two_names_both (pat := pat) hSE hwf h1 h2 heq
  refine ⟨?_, ?_⟩
  · simp only [irisetCE, List.filterMap_cons, restrOf, List.filterMap_nil, ext_inter,
      extAll]
    exact ⟨h.1, trivial⟩
  · simp only [notCE, List.filterMap_cons, notRestrOf, List.filterMap_nil, ext_union,
      extAny]
    exact Or.inl h.2

/-! ## The informative OWL 2 variant (FORMAL 4.6) -/

/-- With `SE2` and the functional `wdrs:hasIRI`, a resource cannot have two names whose
`xsd:anyURI` literals denote different values. -/
theorem se2_two_names (h2 : SE2 I) (hf : Functional I hasIRIP) {a b : String}
    (heq : I.IS a = I.IS b) (hne : I.LV (.typed a xsdAnyURI) ≠ I.LV (.typed b xsdAnyURI)) :
    False := by
  have ha : I.IEXT (I.IS hasIRIP) (I.IS a) (I.LV (.typed a xsdAnyURI)) := (h2 _ a).2 rfl
  have hb : I.IEXT (I.IS hasIRIP) (I.IS a) (I.LV (.typed b xsdAnyURI)) := (h2 _ b).2 heq.symm
  exact hne (hf _ _ _ ha hb)

/-- FORMAL 4.6, Example 4-7: `someValuesFrom` an `xsd:string`-based datatype is empty for every
named resource when `xsd:string` literals and `xsd:anyURI` literals denote different values
(the `hasIRI` value of a named resource is its `xsd:anyURI` literal and the property is
functional). -/
theorem se2_someDT_empty (h2 : SE2 I) (hf : Functional I hasIRIP)
    (hdisj : ∀ s t, I.LV (.typed s xsdString) ≠ I.LV (.typed t xsdAnyURI))
    (u p : String) : ¬ ext I pat (.someDT hasIRIP p) (I.IS u) := by
  simp only [ext]
  intro ⟨s, hs, _⟩
  have hu : I.IEXT (I.IS hasIRIP) (I.IS u) (I.LV (.typed u xsdAnyURI)) := (h2 _ u).2 rfl
  exact hdisj s u (hf _ _ _ hs hu)

/-! ## Satisfaction helpers -/

theorem sat_sub {c : CName} {e : CE} (h : satAx I pat (.sub c e)) {x : D} (hx : I.IC c x) :
    ext I pat e x := h x hx

theorem sat_equiv {c : CName} {e : CE} (h : satAx I pat (.equiv c e)) (x : D) :
    I.IC c x ↔ ext I pat e x := h x

end Owl2Verify.SemWeb.Full.Powder
