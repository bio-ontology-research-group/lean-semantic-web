import Owl2Verify.SemWeb.Full.SparqlFederated.Props

/-!
# Boundedness, strong boundedness, service-boundedness, service-safeness

SUPPLEMENT.  The W3C Recommendation (Section 4, informative) contains none of these notions: it
only says that `SERVICE ?x` "can be executed as a series of separate invocations".  The formal
definitions come from C. Buil-Aranda, M. Arenas, O. Corcho, A. Polleres, "Federating Queries in
SPARQL 1.1: Syntax, Semantics and Evaluation" (preprint submitted to the Journal of Web
Semantics, October 2012; saved as `paper.pdf`), Section 2: Definition 1 (Boundedness),
Definition 2 (Strong boundedness, `SB`), Definition 3 (Service-boundedness), Definition 4
(Service-safeness), Proposition 1, Proposition 2, Theorems 1 and 2.  They are translated here
against the evaluation function of the Recommendation (multisets, errors, `Invocation`).
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated

/-! ## Constants mentioned in a pattern (`dom(P)`) -/

def VT.consts : VT → List Term
  | .var _ => []
  | .term t => [t]

def TP.consts (tp : TP) : List Term := tp.s.consts ++ tp.p.consts ++ tp.o.consts

def VarOrIri.consts : VarOrIri → List Term
  | .var _ => []
  | .iri c => [.iri c]

def Expr.consts : Expr → List Term
  | .const t => [t]
  | .var _ => []
  | .bound _ => []
  | .isIRI e => e.consts
  | .isBlank e => e.consts
  | .isLiteral e => e.consts
  | .eq a b => a.consts ++ b.consts
  | .not e => e.consts
  | .and a b => a.consts ++ b.consts
  | .or a b => a.consts ++ b.consts
  | .regex e _ => e.consts

/-- "dom(P) refers to the set of elements from (I ∪ L) that are mentioned in P". -/
def Pattern.consts : Pattern → List Term
  | .bgp ts => ts.flatMap TP.consts
  | .join a b => a.consts ++ b.consts
  | .leftJoin a b e => a.consts ++ b.consts ++ e.consts
  | .union a b => a.consts ++ b.consts
  | .minus a b => a.consts ++ b.consts
  | .filter e a => e.consts ++ a.consts
  | .extend a _ e => a.consts ++ e.consts
  | .table rows => rows.flatMap fun μ => μ.map Prod.snd
  | .graph c a => c.consts ++ a.consts
  | .service c a _ => c.consts ++ a.consts
  | .project _ a => a.consts

/-- Variables of a triple pattern, `var(t)`. -/
def VT.vars : VT → List Var
  | .var x => [x]
  | .term _ => []

def TP.vars (tp : TP) : List Var := tp.s.vars ++ tp.p.vars ++ tp.o.vars

/-! ## Definition 1: boundedness -/

/-- The terms of a graph. -/
def gdom (g : Graph) : List Term := g.flatMap fun t => [t.1, t.2.1, t.2.2]

/-- Paper, Definition 1 (first bullet): `?X` is bound in `P` if for every dataset `DS`, every RDF
graph `G` in `DS` and every `µ ∈ ⟦P⟧^DS_G`: `?X ∈ dom(µ)` and
`µ(?X) ∈ dom(DS) ∪ names(DS) ∪ dom(P)`.  A mapping with an error outcome has no `µ`. -/
def BoundSem (env : Env) (P : Pattern) (X : Var) : Prop :=
  ∀ (ds : Dataset) (g : Graph), g ∈ ds.graphs → ∀ l, eval env ds g P = some l → ∀ μ ∈ l,
    ∃ t, μ.get X = some t ∧ (t ∈ ds.dom ∨ t ∈ ds.names ∨ t ∈ P.consts)

/-- Definition 1 (both bullets): for a SELECT query `(SELECT W P1)`, `?X` is bound if it is bound
in `P1`. -/
def Bound (env : Env) : Pattern → Var → Prop
  | .project _ a, X => BoundSem env a X
  | P, X => BoundSem env P X

/-! ## Definition 2: strong boundedness -/

/-- Paper, Definition 2: the set `SB(P)` of strongly bound variables.  The rule for `BINDINGS`
is the `table` rule (the paper's `(P1 BINDINGS W {A..})` is `Join(P1, Table)`: the union of
`SB(P1)` with the variables defined in every row).  `Minus` and `Extend` are not in the paper's
language; they get the conservative clause `SB(P1)`. -/
def SB : Pattern → List Var
  | .bgp ts => ts.flatMap TP.vars
  | .join a b => SB a ++ SB b
  | .leftJoin a _ _ => SB a
  | .union a b => (SB a).filter fun x => decide (x ∈ SB b)
  | .minus a _ => SB a
  | .filter _ a => SB a
  | .extend a _ _ => SB a
  | .table rows =>
      (rows.flatMap fun μ => μ.map Prod.fst).filter fun x => rows.all fun r => (r.get x).isSome
  | .graph (.iri _) _ => []
  | .graph (.var c) a => c :: SB a
  | .service _ _ _ => []
  | .project W a => (SB a).filter fun x => decide (x ∈ W)

/-! ## Basic facts about mappings -/

theorem get_mem_pair : ∀ (a : Mapping) (X : Var) (t : Term), a.get X = some t → (X, t) ∈ a
  | [], X, t, h => by simp [Mapping.get] at h
  | (y, u) :: r, X, t, h => by
    by_cases hy : y = X
    · subst hy; simp [Mapping.get] at h; simp [h]
    · simp [Mapping.get, hy] at h
      exact List.mem_cons_of_mem _ (get_mem_pair r X t h)

theorem get_append_left : ∀ (a : Mapping) (X : Var) (t : Term), a.get X = some t →
    ∀ b : Mapping, (a ++ b).get X = some t
  | [], X, t, h, b => by simp [Mapping.get] at h
  | (y, u) :: r, X, t, h, b => by
    by_cases hy : y = X
    · subst hy; simp [Mapping.get] at h ⊢; exact h
    · simp [Mapping.get, hy] at h ⊢; exact get_append_left r X t h b

theorem get_append_none : ∀ (a : Mapping) (X : Var), a.get X = none → ∀ b : Mapping,
    (a ++ b).get X = b.get X
  | [], X, h, b => by simp
  | (y, u) :: r, X, h, b => by
    by_cases hy : y = X
    · subst hy; simp [Mapping.get] at h
    · simp [Mapping.get, hy] at h ⊢; exact get_append_none r X h b

theorem get_filter_key (q : Var → Bool) (X : Var) (hq : q X = true) :
    ∀ b : Mapping, Mapping.get (b.filter fun p => q p.1) X = b.get X
  | [] => by simp [Mapping.get]
  | (y, u) :: r => by
    by_cases hy : y = X
    · subst hy; simp [List.filter, hq, Mapping.get]
    · cases hqy : q y <;> simp [List.filter, hqy, Mapping.get, hy, get_filter_key q X hq r]

theorem get_merge_left {a : Mapping} {X : Var} {t : Term} (h : a.get X = some t) (b : Mapping) :
    (a.merge b).get X = some t := get_append_left a X t h _

theorem get_merge_right {a b : Mapping} {X : Var} {t : Term} (hc : a.compat b = true)
    (h : b.get X = some t) : (a.merge b).get X = some t := by
  unfold Mapping.merge
  cases ha : a.get X with
  | none =>
    rw [get_append_none a X ha, get_filter_key (fun y => (a.get y).isNone) X (by simp [ha])]
    exact h
  | some t' =>
    have := List.all_eq_true.mp hc (X, t') (get_mem_pair a X t' ha)
    simp [h] at this
    subst this
    exact get_append_left a X t' ha _

theorem get_mem_snd : ∀ (a : Mapping) (X : Var) (t : Term), a.get X = some t → t ∈ a.map Prod.snd := by
  intro a X t h
  exact List.mem_map.mpr ⟨(X, t), get_mem_pair a X t h, rfl⟩

theorem mem_joinL {l1 l2 : List Mapping} {μ : Mapping} (h : μ ∈ joinL l1 l2) :
    ∃ a ∈ l1, ∃ b ∈ l2, a.compat b = true ∧ μ = a.merge b := by
  unfold joinL at h
  simp only [List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨a, ha, b, hb, hh⟩ := h
  by_cases hc : a.compat b = true
  · simp [hc] at hh; exact ⟨a, ha, b, hb, hc, hh.symm⟩
  · simp [hc] at hh

theorem mem_leftJoinL {env : Env} {l1 l2 : List Mapping} {e : Expr} {μ : Mapping}
    (h : μ ∈ leftJoinL env l1 l2 e) :
    ∃ a ∈ l1, μ = a ∨ ∃ b ∈ l2, a.compat b = true ∧ μ = a.merge b := by
  unfold leftJoinL at h
  simp only [List.mem_flatMap] at h
  obtain ⟨a, ha, hh⟩ := h
  refine ⟨a, ha, ?_⟩
  split at hh
  · simp at hh; exact Or.inl hh
  · simp only [List.mem_filterMap] at hh
    obtain ⟨b, hb, hh2⟩ := hh
    right
    refine ⟨b, hb, ?_⟩
    by_cases hc : a.compat b = true
    · by_cases hf : filterOK env e (a.merge b) = true
      · simp [hc, hf] at hh2; exact ⟨hc, hh2.symm⟩
      · simp [hc, hf] at hh2
    · simp [hc] at hh2

theorem mem_extendL {env : Env} {l : List Mapping} {v : Var} {e : Expr} {μ : Mapping}
    (h : μ ∈ extendL env l v e) : ∃ a ∈ l, μ = a ∨ ∃ t, μ = a ++ [(v, t)] := by
  unfold extendL at h
  obtain ⟨a, ha, hh⟩ := List.mem_map.mp h
  refine ⟨a, ha, ?_⟩
  cases h1 : a.get v <;> cases h2 : evalExpr env.regex a e <;> simp [h1, h2] at hh
  all_goals first | exact Or.inl hh.symm | exact Or.inr ⟨_, hh.symm⟩

theorem get_restrict {W : List Var} {X : Var} (hX : X ∈ W) (μ : Mapping) :
    (Mapping.restrict W μ).get X = μ.get X := by
  unfold Mapping.restrict
  exact get_filter_key (fun y => decide (y ∈ W)) X (by simp [hX]) μ

theorem mapM_some_mem {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by simp at h; subst h; simp at hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons] at h
    cases h1 : f x with
    | none => simp [h1] at h
    | some b =>
      cases h2 : xs.mapM f with
      | none => simp [h1, h2] at h
      | some bs =>
        simp [h1, h2] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨x, List.mem_cons_self, h1⟩
        · obtain ⟨x', hx', hf⟩ := mapM_some_mem f xs bs h2 y hy'
          exact ⟨x', List.mem_cons_of_mem _ hx', hf⟩

/-! ## Matching a triple pattern -/

theorem matchTriple_vars {tp : TP} {tr : Triple} {m : Mapping} (h : tp.matchTriple tr = some m) :
    ∀ X ∈ tp.vars, ∃ t, m.get X = some t ∧ (t = tr.1 ∨ t = tr.2.1 ∨ t = tr.2.2) := by
  intro X hX
  unfold TP.matchTriple at h
  cases hs : tp.s.bind tr.1 with
  | none => simp [hs] at h
  | some a =>
  cases hp : tp.p.bind tr.2.1 with
  | none => simp [hs, hp] at h
  | some b =>
  cases ho : tp.o.bind tr.2.2 with
  | none => simp [hs, hp, ho] at h
  | some c =>
    simp only [hs, hp, ho] at h
    by_cases hab : a.compat b = true
    · by_cases hc : (a.merge b).compat c = true
      · simp [hab, hc] at h
        subst h
        unfold TP.vars at hX
        simp only [List.mem_append] at hX
        rcases hX with (hX | hX) | hX
        · -- subject
          cases hsv : tp.s with
          | term _ => simp [hsv, VT.vars] at hX
          | var x =>
            simp [hsv, VT.vars] at hX; subst hX
            simp [hsv, VT.bind] at hs; subst hs
            exact ⟨tr.1, get_merge_left (get_merge_left (by simp [Mapping.get]) _) _, Or.inl rfl⟩
        · cases hpv : tp.p with
          | term _ => simp [hpv, VT.vars] at hX
          | var x =>
            simp [hpv, VT.vars] at hX; subst hX
            simp [hpv, VT.bind] at hp; subst hp
            exact ⟨tr.2.1, get_merge_left (get_merge_right hab (by simp [Mapping.get])) _,
              Or.inr (Or.inl rfl)⟩
        · cases hov : tp.o with
          | term _ => simp [hov, VT.vars] at hX
          | var x =>
            simp [hov, VT.vars] at hX; subst hX
            simp [hov, VT.bind] at ho; subst ho
            exact ⟨tr.2.2, get_merge_right hc (by simp [Mapping.get]), Or.inr (Or.inr rfl)⟩
      · simp [hab, hc] at h
    · simp [hab] at h

theorem mem_gdom {g : Graph} {tr : Triple} (h : tr ∈ g) {t : Term}
    (ht : t = tr.1 ∨ t = tr.2.1 ∨ t = tr.2.2) : t ∈ gdom g :=
  List.mem_flatMap.mpr ⟨tr, h, by rcases ht with rfl | rfl | rfl <;> simp⟩

theorem bgp_fold (g : Graph) : ∀ (ts : List TP) (acc : List Mapping) (μ : Mapping),
    μ ∈ ts.foldl (fun acc tp => joinL acc (g.filterMap tp.matchTriple)) acc →
    (∃ a ∈ acc, ∀ X t, a.get X = some t → μ.get X = some t) ∧
    (∀ X ∈ ts.flatMap TP.vars, ∃ t, μ.get X = some t ∧ t ∈ gdom g)
  | [], acc, μ, h => ⟨⟨μ, h, fun _ _ h => h⟩, by simp⟩
  | tp :: ts, acc, μ, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨⟨a1, ha1, ext⟩, hv⟩ := bgp_fold g ts _ μ h
    obtain ⟨a0, ha0, b, hb, hc, rfl⟩ := mem_joinL ha1
    refine ⟨⟨a0, ha0, fun X t h0 => ext X t (get_merge_left h0 b)⟩, ?_⟩
    intro X hX
    simp only [List.flatMap_cons, List.mem_append] at hX
    rcases hX with hX | hX
    · obtain ⟨tr, htr, hm⟩ := List.mem_filterMap.mp hb
      obtain ⟨t, hbt, hte⟩ := matchTriple_vars hm X hX
      exact ⟨t, ext X t (get_merge_right hc hbt), mem_gdom htr hte⟩
    · exact hv X hX

/-! ## Proposition 1 -/

/-- The set `dom(DS) ∪ names(DS) ∪ dom(P)` of Definition 1, as a predicate. -/
def Good (ds : Dataset) (C : List Term) (t : Term) : Prop :=
  t ∈ ds.dom ∨ t ∈ ds.names ∨ t ∈ C

theorem Good.mono {ds : Dataset} {C C' : List Term} {t : Term} (h : ∀ u, u ∈ C → u ∈ C') :
    Good ds C t → Good ds C' t := by
  intro g
  rcases g with g | g | g
  · exact Or.inl g
  · exact Or.inr (Or.inl g)
  · exact Or.inr (Or.inr (h t g))

theorem eval_graph_var (env : Env) (ds : Dataset) (g : Graph) (x : Var) (a : Pattern) :
    eval env ds g (.graph (.var x) a) =
      (ds.named.mapM fun p => (eval env ds p.2 a).map (joinL [[(x, Term.iri p.1)]])).map List.flatten := rfl

/-- Paper, Proposition 1 (for every pattern): every strongly bound variable is bound.  The
statement is proved for all patterns (the paper states it for queries); it is the semantic
`BoundSem`, with `project` handled by the second bullet of Definition 1 in `sb_bound`. -/
theorem sb_sound (env : Env) : ∀ (P : Pattern) (X : Var), X ∈ SB P → BoundSem env P X := by
  intro P
  induction P with
  | bgp ts =>
    intro X hX ds g hg l hl μ hμ
    simp only [eval, Option.some.injEq] at hl
    subst hl
    obtain ⟨_, hv⟩ := bgp_fold g ts omega0 μ (by unfold evalBGP at hμ; exact hμ)
    obtain ⟨t, ht, htg⟩ := hv X (by simpa [SB] using hX)
    exact ⟨t, ht, Or.inl (List.mem_flatMap.mpr ⟨g, hg, htg⟩)⟩
  | join a b iha ihb =>
    intro X hX ds g hg l hl μ hμ
    cases h1 : eval env ds g a with
    | none => simp [eval, h1] at hl
    | some l1 =>
    cases h2 : eval env ds g b with
    | none => simp [eval, h1, h2] at hl
    | some l2 =>
      simp only [eval, h1, h2, Option.some.injEq] at hl
      subst hl
      obtain ⟨a0, ha0, b0, hb0, hc, rfl⟩ := mem_joinL hμ
      simp only [SB, List.mem_append] at hX
      rcases hX with hX | hX
      · obtain ⟨t, ht, hg'⟩ := iha X hX ds g hg l1 h1 a0 ha0
        exact ⟨t, get_merge_left ht b0,
          Good.mono (by intro u hu; simp [Pattern.consts, hu]) hg'⟩
      · obtain ⟨t, ht, hg'⟩ := ihb X hX ds g hg l2 h2 b0 hb0
        exact ⟨t, get_merge_right hc ht,
          Good.mono (by intro u hu; simp [Pattern.consts, hu]) hg'⟩
  | leftJoin a b e iha ihb =>
    intro X hX ds g hg l hl μ hμ
    cases h1 : eval env ds g a with
    | none => simp [eval, h1] at hl
    | some l1 =>
    cases h2 : eval env ds g b with
    | none => simp [eval, h1, h2] at hl
    | some l2 =>
      simp only [eval, h1, h2, Option.some.injEq] at hl
      subst hl
      obtain ⟨a0, ha0, hh⟩ := mem_leftJoinL hμ
      obtain ⟨t, ht, hg'⟩ := iha X (by simpa [SB] using hX) ds g hg l1 h1 a0 ha0
      have mono := Good.mono (ds := ds) (t := t) (C := a.consts) (C' := (Pattern.leftJoin a b e).consts)
        (by intro u hu; simp [Pattern.consts, hu]) hg'
      rcases hh with rfl | ⟨b0, hb0, hc, rfl⟩
      · exact ⟨t, ht, mono⟩
      · exact ⟨t, get_merge_left ht b0, mono⟩
  | union a b iha ihb =>
    intro X hX ds g hg l hl μ hμ
    cases h1 : eval env ds g a with
    | none => simp [eval, h1] at hl
    | some l1 =>
    cases h2 : eval env ds g b with
    | none => simp [eval, h1, h2] at hl
    | some l2 =>
      simp only [eval, h1, h2, Option.some.injEq] at hl
      subst hl
      simp only [SB, List.mem_filter, decide_eq_true_eq] at hX
      unfold unionL at hμ
      rcases List.mem_append.mp hμ with hμ | hμ
      · obtain ⟨t, ht, hg'⟩ := iha X hX.1 ds g hg l1 h1 μ hμ
        exact ⟨t, ht, Good.mono (by intro u hu; simp [Pattern.consts, hu]) hg'⟩
      · obtain ⟨t, ht, hg'⟩ := ihb X hX.2 ds g hg l2 h2 μ hμ
        exact ⟨t, ht, Good.mono (by intro u hu; simp [Pattern.consts, hu]) hg'⟩
  | minus a b iha ihb =>
    intro X hX ds g hg l hl μ hμ
    cases h1 : eval env ds g a with
    | none => simp [eval, h1] at hl
    | some l1 =>
    cases h2 : eval env ds g b with
    | none => simp [eval, h1, h2] at hl
    | some l2 =>
      simp only [eval, h1, h2, Option.some.injEq] at hl
      subst hl
      unfold minusL at hμ
      obtain ⟨t, ht, hg'⟩ := iha X (by simpa [SB] using hX) ds g hg l1 h1 μ (List.mem_filter.mp hμ).1
      exact ⟨t, ht, Good.mono (by intro u hu; simp [Pattern.consts, hu]) hg'⟩
  | filter e a iha =>
    intro X hX ds g hg l hl μ hμ
    cases h1 : eval env ds g a with
    | none => simp [eval, h1] at hl
    | some l1 =>
      simp only [eval, h1, Option.map, Option.some.injEq] at hl
      subst hl
      obtain ⟨t, ht, hg'⟩ := iha X (by simpa [SB] using hX) ds g hg l1 h1 μ (List.mem_filter.mp hμ).1
      exact ⟨t, ht, Good.mono (by intro u hu; simp [Pattern.consts, hu]) hg'⟩
  | extend a v e iha =>
    intro X hX ds g hg l hl μ hμ
    cases h1 : eval env ds g a with
    | none => simp [eval, h1] at hl
    | some l1 =>
      simp only [eval, h1, Option.map, Option.some.injEq] at hl
      subst hl
      obtain ⟨a0, ha0, hh⟩ := mem_extendL hμ
      obtain ⟨t, ht, hg'⟩ := iha X (by simpa [SB] using hX) ds g hg l1 h1 a0 ha0
      have mono := Good.mono (ds := ds) (t := t) (C := a.consts) (C' := (Pattern.extend a v e).consts)
        (by intro u hu; simp [Pattern.consts, hu]) hg'
      rcases hh with rfl | ⟨t', rfl⟩
      · exact ⟨t, ht, mono⟩
      · exact ⟨t, get_append_left _ X t ht _, mono⟩
  | table rows =>
    intro X hX ds g hg l hl μ hμ
    simp only [eval, Option.some.injEq] at hl
    subst hl
    simp only [SB, List.mem_filter, List.all_eq_true] at hX
    have hs := hX.2 μ hμ
    cases h : μ.get X with
    | none => simp [h] at hs
    | some t =>
      exact ⟨t, rfl, Or.inr (Or.inr (List.mem_flatMap.mpr ⟨μ, hμ, get_mem_snd μ X t h⟩))⟩
  | graph c a iha =>
    cases c with
    | iri c' => intro X hX; simp [SB] at hX
    | var x =>
      intro X hX ds g hg l hl μ hμ
      rw [eval_graph_var] at hl
      generalize hm : (ds.named.mapM fun p => (eval env ds p.2 a).map (joinL [[(x, Term.iri p.1)]])) = M at hl
      cases M with
      | none => simp at hl
      | some ls =>
        simp only [Option.map, Option.some.injEq] at hl
        subst hl
        obtain ⟨r, hr, hμr⟩ := List.mem_flatten.mp hμ
        obtain ⟨p, hp, hfp⟩ := mapM_some_mem _ _ ls hm r hr
        cases he : eval env ds p.2 a with
        | none => simp [he] at hfp
        | some l' =>
          simp only [he, Option.map, Option.some.injEq] at hfp
          subst hfp
          obtain ⟨a0, ha0, b0, hb0, hc, rfl⟩ := mem_joinL hμr
          have ha0' : a0 = [(x, Term.iri p.1)] := by simpa using ha0
          subst ha0'
          have hgp : p.2 ∈ ds.graphs :=
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
          simp only [SB, List.mem_cons] at hX
          rcases hX with rfl | hX
          · exact ⟨Term.iri p.1, get_merge_left (by simp [Mapping.get]) b0,
              Or.inr (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))⟩
          · obtain ⟨t, ht, hg'⟩ := iha X hX ds p.2 hgp l' he b0 hb0
            exact ⟨t, get_merge_right hc ht,
              Good.mono (by intro u hu; simp [Pattern.consts, hu]) hg'⟩
  | service c a s iha =>
    intro X hX; simp [SB] at hX
  | project W a iha =>
    intro X hX ds g hg l hl μ hμ
    cases h1 : eval env ds g a with
    | none => simp [eval, h1] at hl
    | some l1 =>
      simp only [eval, h1, Option.map, Option.some.injEq] at hl
      subst hl
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hμ
      simp only [SB, List.mem_filter, decide_eq_true_eq] at hX
      obtain ⟨t, ht, hg'⟩ := iha X hX.1 ds g hg l1 h1 a0 ha0
      exact ⟨t, by rw [get_restrict hX.2]; exact ht,
        Good.mono (by intro u hu; simp [Pattern.consts, hu]) hg'⟩

/-- Paper, Proposition 1: for every SPARQL query `P` and variable `?X`, if `?X ∈ SB(P)` then
`?X` is bound in `P` (Definition 1, both bullets). -/
theorem proposition1 (env : Env) (P : Pattern) (X : Var) (h : X ∈ SB P) : Bound env P X := by
  cases P with
  | project W a => exact sb_sound env a X (by simp only [SB, List.mem_filter] at h; exact h.1)
  | _ => exact sb_sound env _ X h

/-! ## Definitions 3 and 4: service-boundedness and service-safeness -/

/-- The children of a node of the parse tree `T(P)` ("every node corresponds to a sub-pattern of
P"; the tree makes no distinction between operators). -/
def Pattern.children : Pattern → List Pattern
  | .bgp _ => []
  | .table _ => []
  | .join a b => [a, b]
  | .leftJoin a b _ => [a, b]
  | .union a b => [a, b]
  | .minus a b => [a, b]
  | .filter _ a => [a]
  | .extend a _ _ => [a]
  | .graph _ a => [a]
  | .service _ a _ => [a]
  | .project _ a => [a]

/-- All nodes of `T(P)`, as labels, root first. -/
def Pattern.nodes : Pattern → List Pattern
  | .bgp ts => [.bgp ts]
  | .table r => [.table r]
  | .join a b => .join a b :: (a.nodes ++ b.nodes)
  | .leftJoin a b e => .leftJoin a b e :: (a.nodes ++ b.nodes)
  | .union a b => .union a b :: (a.nodes ++ b.nodes)
  | .minus a b => .minus a b :: (a.nodes ++ b.nodes)
  | .filter e a => .filter e a :: a.nodes
  | .extend a v e => .extend a v e :: a.nodes
  | .graph c a => .graph c a :: a.nodes
  | .service c a s => .service c a s :: a.nodes
  | .project W a => .project W a :: a.nodes

/-- The common shape of Definitions 3 and 4: for every node `u` of `T(P)` with label
`(SERVICE ?X P1)` (`anc` holds the labels of the ancestors of the current node, nearest first):
(1) some ancestor `v` of `u` has a label `P2` with `ok P2 ?X`; (2) `P1` itself satisfies the
condition (as a query of its own, so with no ancestors).  A service with an IRI endpoint imposes
no condition itself; its pattern is still visited. -/
def SvcOK (ok : Pattern → Var → Prop) : List Pattern → Pattern → Prop
  | _, .bgp _ => True
  | _, .table _ => True
  | anc, P@(.join a b) => SvcOK ok (P :: anc) a ∧ SvcOK ok (P :: anc) b
  | anc, P@(.leftJoin a b _) => SvcOK ok (P :: anc) a ∧ SvcOK ok (P :: anc) b
  | anc, P@(.union a b) => SvcOK ok (P :: anc) a ∧ SvcOK ok (P :: anc) b
  | anc, P@(.minus a b) => SvcOK ok (P :: anc) a ∧ SvcOK ok (P :: anc) b
  | anc, P@(.filter _ a) => SvcOK ok (P :: anc) a
  | anc, P@(.extend a _ _) => SvcOK ok (P :: anc) a
  | anc, P@(.graph _ a) => SvcOK ok (P :: anc) a
  | anc, P@(.project _ a) => SvcOK ok (P :: anc) a
  | anc, P@(.service c a _) =>
      (match c with
        | .var x => (∃ v ∈ anc, ok v x) ∧ SvcOK ok [] a
        | .iri _ => True) ∧ SvcOK ok (P :: anc) a

/-- Definition 3 (service-boundedness): the condition is "`?X` is bound in `P2`". -/
def ServiceBound (env : Env) (P : Pattern) : Prop := SvcOK (Bound env) [] P

/-- Definition 4 (service-safeness): the condition is "`?X ∈ SB(P2)`". -/
def ServiceSafe (P : Pattern) : Prop := SvcOK (fun v x => x ∈ SB v) [] P

theorem SvcOK_mono {ok1 ok2 : Pattern → Var → Prop} (h : ∀ v x, ok1 v x → ok2 v x) :
    ∀ (P : Pattern) (anc : List Pattern), SvcOK ok1 anc P → SvcOK ok2 anc P := by
  intro P
  induction P with
  | bgp => intro anc _; trivial
  | table => intro anc _; trivial
  | join a b iha ihb => intro anc hh; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | leftJoin a b e iha ihb => intro anc hh; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | union a b iha ihb => intro anc hh; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | minus a b iha ihb => intro anc hh; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | filter e a iha => intro anc hh; exact iha _ hh
  | extend a v e iha => intro anc hh; exact iha _ hh
  | graph c a iha => intro anc hh; exact iha _ hh
  | project W a iha => intro anc hh; exact iha _ hh
  | service c a s iha =>
    intro anc hh
    refine ⟨?_, iha _ hh.2⟩
    cases c with
    | iri _ => trivial
    | var x =>
      obtain ⟨⟨v, hv, hok⟩, hs⟩ := hh.1
      exact ⟨⟨v, hv, h v x hok⟩, iha _ hs⟩

/-- Paper, Proposition 2: a service-safe query is service-bound (a corollary of Proposition 1). -/
theorem proposition2 (env : Env) (P : Pattern) (h : ServiceSafe P) : ServiceBound env P :=
  SvcOK_mono (fun v x hx => proposition1 env v x hx) P [] h

/-- A decidable version of `SvcOK` for decidable conditions, used to check examples with
`decide` (the paper's bottom-up algorithm for service-safeness checking visits every node once
with the set of strongly bound variables of the ancestors). -/
def SvcOKb (ok : Pattern → Var → Bool) : List Pattern → Pattern → Bool
  | _, .bgp _ => true
  | _, .table _ => true
  | anc, P@(.join a b) => SvcOKb ok (P :: anc) a && SvcOKb ok (P :: anc) b
  | anc, P@(.leftJoin a b _) => SvcOKb ok (P :: anc) a && SvcOKb ok (P :: anc) b
  | anc, P@(.union a b) => SvcOKb ok (P :: anc) a && SvcOKb ok (P :: anc) b
  | anc, P@(.minus a b) => SvcOKb ok (P :: anc) a && SvcOKb ok (P :: anc) b
  | anc, P@(.filter _ a) => SvcOKb ok (P :: anc) a
  | anc, P@(.extend a _ _) => SvcOKb ok (P :: anc) a
  | anc, P@(.graph _ a) => SvcOKb ok (P :: anc) a
  | anc, P@(.project _ a) => SvcOKb ok (P :: anc) a
  | anc, P@(.service c a _) =>
      (match c with
        | .var x => anc.any (fun v => ok v x) && SvcOKb ok [] a
        | .iri _ => true) && SvcOKb ok (P :: anc) a

/-- The service-safeness test. -/
def safeB (P : Pattern) : Bool := SvcOKb (fun v x => decide (x ∈ SB v)) [] P

theorem svcOKb_sound {okb : Pattern → Var → Bool} {ok : Pattern → Var → Prop}
    (h : ∀ v x, okb v x = true → ok v x) :
    ∀ (P : Pattern) (anc : List Pattern), SvcOKb okb anc P = true → SvcOK ok anc P := by
  intro P
  induction P with
  | bgp => intro anc _; trivial
  | table => intro anc _; trivial
  | join a b iha ihb =>
    intro anc hh; simp only [SvcOKb, Bool.and_eq_true] at hh; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | leftJoin a b e iha ihb =>
    intro anc hh; simp only [SvcOKb, Bool.and_eq_true] at hh; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | union a b iha ihb =>
    intro anc hh; simp only [SvcOKb, Bool.and_eq_true] at hh; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | minus a b iha ihb =>
    intro anc hh; simp only [SvcOKb, Bool.and_eq_true] at hh; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | filter e a iha => intro anc hh; exact iha _ hh
  | extend a v e iha => intro anc hh; exact iha _ hh
  | graph c a iha => intro anc hh; exact iha _ hh
  | project W a iha => intro anc hh; exact iha _ hh
  | service c a s iha =>
    intro anc hh
    simp only [SvcOKb, Bool.and_eq_true] at hh
    refine ⟨?_, iha _ hh.2⟩
    cases c with
    | iri _ => trivial
    | var x =>
      simp only [Bool.and_eq_true, List.any_eq_true] at hh
      obtain ⟨⟨v, hv, hok⟩, hs⟩ := hh.1
      exact ⟨⟨v, hv, h v x hok⟩, iha _ hs⟩

theorem safeB_sound {P : Pattern} (h : safeB P = true) : ServiceSafe P :=
  svcOKb_sound (fun v x hx => by simpa using hx) P [] h

/-! ## The service rule of the paper (Figure 1, rule 6) against the Recommendation -/

/-- Paper, Figure 1 rule (6) for `c ∈ I`: the endpoint's answer if `c ∈ dom(ep)`, and `{µ∅}` if
`c ∈ I \ dom(ep)`.  It has no error outcome; it coincides with the Recommendation's `Invocation`
with `SilentOp = true` whenever the endpoint answers successfully or does not exist.  This is a
difference between the paper and the Recommendation, not a defect of the Recommendation (the
paper is not the specification; review NSPF-21). -/
def paperService (env : Env) (c : IRI) (a : Pattern) : Option (List Mapping) :=
  match env.svc c with
  | some r => (r a).map fun l => l.map (env.importMu c)
  | none => some omega0

theorem paperService_missing {env : Env} {c : IRI} (a : Pattern) (h : env.svc c = none) :
    paperService env c a = invocation env c a true := by
  simp [paperService, invocation, failure, h]

theorem paperService_success {env : Env} {c : IRI} {a : Pattern} {r : Remote} {l : List Mapping}
    (h : env.svc c = some r) (h2 : r a = some l) (silent : Bool) :
    paperService env c a = invocation env c a silent := by
  simp [paperService, invocation, h, h2]

end Owl2Verify.SemWeb.Full.SparqlFederated
