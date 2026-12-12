import Owl2Verify.SemWeb.Full.LdPatch.Exec

/-!
# LD Patch: general facts stated or relied on by the document

* 4.3.8 / RFC 5789: atomicity of the server and the set of status codes;
* 4.3.2 / 4.3.4: Add and Delete never fail on existing / missing triples (only an unbound
  variable, a 400, can stop them), and their effect on the graph;
* 4.3.3 / 4.3.5: what a successful AddNew / DeleteExisting implies;
* 4.3.1: a successful Bind binds the variable to the unique node the path reaches;
* 4.3.6: after Cut no arc leaves or enters the cut node;
* 4.1: the blank nodes of a patch are distinct from every blank node of the target graph;
* 4.2: a satisfied Unicity constraint leaves exactly one node;
* 4.3.7: normalised slices are in range, and the length of a replaced list.
-/

namespace Owl2Verify.SemWeb.Full.LdPatch

/-! ## 4.3.8 Server -/

/-- 4.3.8: "If the entire patch document cannot be successfully applied ... then the server
MUST NOT apply any of the changes": a response other than 200 leaves the graph unchanged. -/
theorem serve_atomic (env : Env) (target : Text) (G : Graph) (doc : Text) :
    (serve env target G doc).code ≠ 200 → (serve env target G doc).graph = G := by
  unfold serve
  split
  · intro _; rfl
  · split
    · intro h; exact absurd rfl h
    · intro _; rfl

/-- The answer is 200 (applied), 400 (Bad Request) or 422 (Unprocessable Entity). -/
theorem serve_codes (env : Env) (target : Text) (G : Graph) (doc : Text) :
    (serve env target G doc).code = 200 ∨ (serve env target G doc).code = 400 ∨
    (serve env target G doc).code = 422 := by
  unfold serve
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inl rfl
    · rename_i e _
      cases e <;> simp [EErr.code]

/-- Every parse failure (syntax, undeclared prefix, unbound variable, slice order) is a 400. -/
theorem serve_parse_error (env : Env) (target : Text) (G : Graph) (doc : Text) (e : PErr)
    (h : parse env target doc = .error e) : (serve env target G doc).code = 400 := by
  unfold serve; rw [h]

/-- A 200 answer carries the graph computed by the processor. -/
theorem serve_ok (env : Env) (target : Text) (G : Graph) (doc : Text) (p : Patch) (G' : Graph)
    (hp : parse env target doc = .ok p) (ha : applyPatch G p = .ok G') :
    serve env target G doc = ⟨200, G'⟩ := by
  unfold serve; rw [hp]; simp only []; rw [ha]

/-! ## Instantiation fails only on unbound variables -/

theorem node_err (st : ESt) (a : PNode) (e : EErr) (h : st.node a = .error e) :
    ∃ v, e = .unbound v := by
  cases a with
  | term t => simp [ESt.node] at h
  | var v =>
      simp only [ESt.node] at h
      split at h
      · cases h
      · cases h; exact ⟨v, rfl⟩

theorem inst_err (st : ESt) (g : ArgGraph) (e : EErr) (h : st.inst g = .error e) :
    ∃ v, e = .unbound v := by
  unfold ESt.inst at h
  induction g with
  | nil => simp [List.mapM_nil, pure, Except.pure] at h
  | cons t ts ih =>
      simp only [List.mapM_cons, bind, Except.bind] at h
      split at h
      · rename_i e' h1
        split at h1
        · rename_i e'' h2; cases h1; cases h; exact node_err _ _ _ h2
        · split at h1
          · rename_i e'' h2; cases h1; cases h; exact node_err _ _ _ h2
          · cases h1
      · split at h
        · rename_i e' h1; cases h; exact ih h1
        · cases h

/-! ## 4.3.2 Add and 4.3.4 Delete -/

/-- 4.3.2: "If an argument graph contains one or more triples that already exist in the target
graph, the Add operation does not fail": Add never answers 422. -/
theorem add_not_422 (st : ESt) (g : ArgGraph) (e : EErr) (h : st.exec (.add g) = .error e) :
    e.code = 400 := by
  simp only [ESt.exec, bind, Except.bind] at h
  split at h
  · rename_i e' h1; cases h; obtain ⟨v, rfl⟩ := inst_err _ _ _ h1; rfl
  · cases h

/-- 4.3.4: Delete "does not fail if one of those triples did not exist in the target graph". -/
theorem delete_not_422 (st : ESt) (g : ArgGraph) (e : EErr) (h : st.exec (.delete g) = .error e) :
    e.code = 400 := by
  simp only [ESt.exec, bind, Except.bind] at h
  split at h
  · rename_i e' h1; cases h; obtain ⟨v, rfl⟩ := inst_err _ _ _ h1; rfl
  · cases h

/-- 4.3.2 "All triples in g must be added to the target graph" (and nothing else). -/
theorem add_effect (st st' : ESt) (g : ArgGraph) (h : st.exec (.add g) = .ok st') :
    ∃ gi, st.inst g = .ok gi ∧ ∀ t, t ∈ st'.G ↔ t ∈ st.G ∨ t ∈ gi := by
  simp only [ESt.exec, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i gi h1
    cases h
    exact ⟨gi, h1, fun t => mem_gUnion _ _ t⟩

/-- 4.3.4 "All triples in g must be removed from the target graph" (and nothing else). -/
theorem delete_effect (st st' : ESt) (g : ArgGraph) (h : st.exec (.delete g) = .ok st') :
    ∃ gi, st.inst g = .ok gi ∧ ∀ t, t ∈ st'.G ↔ t ∈ st.G ∧ t ∉ gi := by
  simp only [ESt.exec, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i gi h1
    cases h
    exact ⟨gi, h1, fun t => mem_gMinus _ _ t⟩

/-! ## 4.3.3 AddNew and 4.3.5 DeleteExisting -/

/-- 4.3.3: AddNew "fails when trying to add an already existing triple": if it succeeds, none
of its triples was in the graph, and the effect is that of Add. -/
theorem addNew_effect (st st' : ESt) (g : ArgGraph) (h : st.exec (.addNew g) = .ok st') :
    ∃ gi, st.inst g = .ok gi ∧ (∀ t, t ∈ gi → t ∉ st.G) ∧ ∀ t, t ∈ st'.G ↔ t ∈ st.G ∨ t ∈ gi := by
  simp only [ESt.exec, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i gi h1
    refine ⟨gi, h1, ?_, ?_⟩
    · intro t ht hG
      have : gi.any (fun t => decide (t ∈ st.G)) = true := List.any_eq_true.2 ⟨t, ht, by simp [hG]⟩
      simp [this] at h
    · split at h
      · cases h
      · cases h; exact fun t => mem_gUnion _ _ t

/-- 4.3.5: DeleteExisting "fails when trying to delete a non-existing triple": if it succeeds,
all its triples were in the graph, and the effect is that of Delete. -/
theorem deleteExisting_effect (st st' : ESt) (g : ArgGraph)
    (h : st.exec (.deleteExisting g) = .ok st') :
    ∃ gi, st.inst g = .ok gi ∧ (∀ t, t ∈ gi → t ∈ st.G) ∧ ∀ t, t ∈ st'.G ↔ t ∈ st.G ∧ t ∉ gi := by
  simp only [ESt.exec, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i gi h1
    split at h
    · rename_i hall
      cases h
      refine ⟨gi, h1, ?_, fun t => mem_gMinus _ _ t⟩
      intro t ht
      have := List.all_eq_true.1 hall t ht
      simpa using this
    · cases h

/-! ## 4.3.1 Bind -/

/-- 4.3.1: "The process results in the variable being bound to exactly one node": after a
successful Bind, the variable's value is the only node the path reaches from the value. -/
theorem bind_effect (st st' : ESt) (v : Text) (value : PNode) (path : Path)
    (h : st.exec (.bind v value path) = .ok st') :
    ∃ start N x, st.node value = .ok start ∧ evalPath st.G st.node path [start] = .ok N ∧
      dedup N = [x] ∧ st'.vars.lookup v = some x := by
  simp only [ESt.exec, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i start h1
    split at h
    · cases h
    · rename_i N h2
      split at h
      · rename_i x hx
        cases h
        exact ⟨start, N, x, h1, h2, hx, by simp [List.lookup]⟩
      · cases h

/-! ## 4.2 Unicity -/

/-- 4.2: "A Unicity constraint ... checks that the current node set contains exactly one
node." -/
theorem unicity_one (G : Graph) (val : PNode → Except EErr Term) (N N' : NodeSet)
    (h : evalElt G val .unicity N = .ok N') : N'.length = 1 := by
  simp only [evalElt] at h
  split at h
  · rename_i h1; cases h; exact h1
  · cases h

/-! ## 4.3.6 Cut -/

theorem mem_dedup_append_left {α : Type} [DecidableEq α] (S T : List α) (x : α) (h : x ∈ S) :
    x ∈ dedup (S ++ T) := (mem_dedup _ _).2 (List.mem_append.2 (Or.inl h))

theorem mem_repeat_cut (G : Graph) (b : Term) : ∀ (n : Nat) (S : NodeSet), b ∈ S →
    b ∈ Nat.repeat (fun S => dedup (S ++ G.filterMap fun t =>
      if decide (t.s ∈ S) && t.o.isBNode then some t.o else none)) n S := by
  intro n
  induction n with
  | zero => intro S h; exact h
  | succ n ih =>
      intro S h
      simp only [Nat.repeat]
      exact mem_dedup_append_left _ _ _ (ih S h)

theorem mem_cutSet (G : Graph) (b : Term) : b ∈ cutSet G b :=
  mem_repeat_cut G b _ _ (List.mem_singleton.2 rfl)

/-- 4.3.6: Cut "removes all the outgoing arcs for b ... Finally, it removes all incoming arcs
of b": afterwards no triple has `b` as subject or object. -/
theorem cut_isolates (G : Graph) (b : Term) (t : Triple) (h : t ∈ cutGraph G b) :
    t.s ≠ b ∧ t.o ≠ b := by
  unfold cutGraph at h
  rw [mem_gMinus] at h
  obtain ⟨hG, hn⟩ := h
  constructor
  · intro hs
    apply hn
    unfold cutRemoved
    simp only [List.mem_filter]
    refine ⟨hG, ?_⟩
    rw [hs]; simp [mem_cutSet]
  · intro ho
    apply hn
    unfold cutRemoved
    simp only [List.mem_filter]
    refine ⟨hG, ?_⟩
    simp [ho]

/-- Cut removes only triples of the graph (it never adds). -/
theorem cut_sub (G : Graph) (b : Term) (t : Triple) (h : t ∈ cutGraph G b) : t ∈ G :=
  ((mem_gMinus _ _ _).1 h).1

/-! ## 4.1 Fresh blank nodes -/

def freshStep (n : Nat) (b : BNode) : Nat := match b with | .fresh k => max n (k + 1) | _ => n

theorem freshStep_ge (n : Nat) (b : BNode) : n ≤ freshStep n b := by
  cases b <;> simp [freshStep] <;> omega

theorem foldl_freshStep_ge (l : List BNode) : ∀ n, n ≤ l.foldl freshStep n := by
  induction l with
  | nil => intro n; exact Nat.le_refl n
  | cons b bs ih => intro n; exact Nat.le_trans (freshStep_ge n b) (ih _)

theorem foldl_freshStep_mem (l : List BNode) : ∀ n j, BNode.fresh j ∈ l → j + 1 ≤ l.foldl freshStep n := by
  induction l with
  | nil => intro n j h; cases h
  | cons b bs ih =>
      intro n j h
      simp only [List.foldl_cons]
      cases h with
      | head =>
          refine Nat.le_trans ?_ (foldl_freshStep_ge bs _)
          simp [freshStep]; omega
      | tail _ h => exact ih _ j h

theorem freshBound_eq (G : Graph) : G.freshBound = G.bnodes.foldl freshStep 0 := by
  unfold Graph.freshBound
  congr

/-- 4.1: "any blank node identifier appearing in an LD Patch document is understood to denote a
fresh blank node, distinct from any node initially present in the target graph": the processor
numbers the patch's blank nodes from `G.freshBound` (`applyPatch`), and none of them is a blank
node of `G`. -/
theorem patch_bnode_fresh (G : Graph) (k : Nat) : BNode.fresh (G.freshBound + k) ∉ G.bnodes := by
  intro h
  have := foldl_freshStep_mem G.bnodes 0 _ h
  rw [← freshBound_eq] at this
  omega

/-- The same, for the term the processor substitutes for the parser's fresh node `k`. -/
theorem shift_fresh_not_in (G : Graph) (k : Nat) (t : Triple) (ht : t ∈ G) :
    t.s ≠ shiftTerm G.freshBound (.bnode (.fresh k)) ∧ t.o ≠ shiftTerm G.freshBound (.bnode (.fresh k)) := by
  have hb : ∀ x : Term, x ∈ [t.s, t.o] → x.bnodes ⊆ G.bnodes := by
    intro x hx b hbx
    unfold Graph.bnodes
    rw [mem_dedup]
    apply List.mem_flatMap.2
    refine ⟨t, ht, ?_⟩
    unfold Triple.bnodes
    simp at hx
    rcases hx with rfl | rfl
    · simp [hbx]
    · simp [hbx]
  simp only [shiftTerm]
  constructor
  · intro hs
    have := hb t.s (by simp) (show BNode.fresh (G.freshBound + k) ∈ t.s.bnodes by rw [hs]; simp [Term.bnodes])
    exact patch_bnode_fresh G k this
  · intro ho
    have := hb t.o (by simp) (show BNode.fresh (G.freshBound + k) ∈ t.o.bnodes by rw [ho]; simp [Term.bnodes])
    exact patch_bnode_fresh G k this

/-! ## Sequencing -/

/-- Statements are executed one after the other ([1] `statement*`, 4.3.1 "subsequent
statements"). -/
theorem run_append (st : ESt) (ss ss' : List Stmt) :
    st.run (ss ++ ss') = (st.run ss).bind (fun st' => st'.run ss') := by
  induction ss generalizing st with
  | nil => simp [ESt.run, Except.bind]
  | cons s ss ih =>
      simp only [List.cons_append, ESt.run, bind, Except.bind]
      split
      · rfl
      · exact ih _

/-! ## 4.3.7 Slices -/

theorem normIdx_le (len : Nat) (i : Option Int) (b : Nat) (h : normIdx len i = some b) : b ≤ len := by
  cases i with
  | none => simp [normIdx] at h; omega
  | some i =>
      simp only [normIdx] at h
      generalize (if i < 0 then (len : Int) + i else i) = j at h
      by_cases hc : 0 ≤ j ∧ j ≤ (len : Int)
      · obtain ⟨h1, h2⟩ := hc
        simp [h1, h2] at h
        omega
      · simp [hc] at h

/-- A normalised slice lies within the list: `imin ≤ imax ≤ length`. -/
theorem normSlice_range (len : Nat) (sl : Slice) (a b : Nat) (h : normSlice len sl = some (a, b)) :
    a ≤ b ∧ b ≤ len := by
  unfold normSlice at h
  split at h
  · rename_i a' b' ha hb
    split at h
    · rename_i hab
      cases h
      exact ⟨hab, normIdx_le _ _ _ hb⟩
    · cases h
  · cases h

/-- 4.3.7: the slice "being preceded by imin elements, and spanning over (imax - imin)
elements" is replaced: the new length. -/
theorem sliceReplace_length {α : Type} (xs ys : List α) (a b : Nat) (hab : a ≤ b) (hb : b ≤ xs.length) :
    (sliceReplace xs a b ys).length = xs.length - (b - a) + ys.length := by
  simp [sliceReplace, List.length_take, List.length_drop]
  omega

/-- 4.3.7: the elements before the slice are kept. -/
theorem sliceReplace_prefix {α : Type} (xs ys : List α) (a b : Nat) :
    (sliceReplace xs a b ys).take (min a xs.length) = xs.take a := by
  simp [sliceReplace, List.length_take]

/-! ## 4.3.9 A graph of blank nodes only -/

section AllBlank
variable (G : Graph) (hG : ∀ t ∈ G, t.s.isBNode = true ∧ t.o.isBNode = true)
include hG

/-- No node set of IRIs and literals has a forward step in such a graph. -/
theorem stepFwd_nil (p : Term) (N : NodeSet) (hN : ∀ x ∈ N, x.isBNode = false) :
    stepFwd G p N = [] := by
  unfold stepFwd
  have : G.filterMap (fun t => if decide (t.s ∈ N) && t.p == p then some t.o else none) = [] := by
    apply List.filterMap_eq_nil_iff.2
    intro t ht
    have h1 := (hG t ht).1
    by_cases hs : t.s ∈ N
    · have := hN _ hs; rw [h1] at this; cases this
    · simp [hs]
  rw [this]; rfl

theorem stepBwd_nil (p : Term) (N : NodeSet) (hN : ∀ x ∈ N, x.isBNode = false) :
    stepBwd G p N = [] := by
  unfold stepBwd
  have : G.filterMap (fun t => if decide (t.o ∈ N) && t.p == p then some t.s else none) = [] := by
    apply List.filterMap_eq_nil_iff.2
    intro t ht
    have h1 := (hG t ht).2
    by_cases hs : t.o ∈ N
    · have := hN _ hs; rw [h1] at this; cases this
    · simp [hs]
  rw [this]; rfl

theorem repeat_fwd_nonblank (p : Term) : ∀ (k : Nat) (N : NodeSet), (∀ x ∈ N, x.isBNode = false) →
    ∀ x ∈ Nat.repeat (stepFwd G p) k N, x.isBNode = false := by
  intro k
  induction k with
  | zero => intro N hN; exact hN
  | succ k ih =>
      intro N hN
      simp only [Nat.repeat]
      rw [stepFwd_nil G hG p _ (ih N hN)]
      intro x hx; cases hx

theorem listMembers_nonblank (x : Term) (hx : x.isBNode = false) (f : Nat) (ms : List Term)
    (h : listMembers G f x = some ms) : ms = [] := by
  cases f with
  | zero => simp [listMembers] at h
  | succ f =>
      simp only [listMembers] at h
      split at h
      · cases h; rfl
      · have : objects G x rdfFirst = [] := by
          unfold objects
          exact stepFwd_nil G hG _ _ (by intro y hy; simp at hy; subst hy; exact hx)
        rw [this] at h
        simp at h

theorem stepAt_nil (n : Int) (N : NodeSet) (hN : ∀ x ∈ N, x.isBNode = false) :
    stepAt G n N = [] := by
  unfold stepAt
  split
  · exact stepFwd_nil G hG _ _ (repeat_fwd_nonblank G hG _ _ _ hN)
  · dsimp only
    rw [List.filterMap_eq_nil_iff.2 ?_]
    · rfl
    · intro x hx
      split
      · rename_i ms hms
        have := listMembers_nonblank G hG x (hN x hx) _ ms hms
        subst this
        simp only [List.length_nil, Int.natCast_zero, Int.zero_add]
        split
        · omega
        · rfl
      · rfl

end AllBlank

theorem mem_filterMap_zip_fst {β : Type} (N : NodeSet) (rs : List β) (f : Term → β → Bool) (y : Term)
    (h : y ∈ (N.zip rs).filterMap (fun (x, r) => if f x r then some x else none)) : y ∈ N := by
  obtain ⟨⟨x, r⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only [] at he
  split at he
  · cases he; exact (List.of_mem_zip hm).1
  · cases he

/-- Each element keeps "only IRIs and literals" in a graph of blank nodes. -/
theorem evalElt_nonblank (G : Graph) (hG : ∀ t ∈ G, t.s.isBNode = true ∧ t.o.isBNode = true)
    (e : PathElt) (N N' : NodeSet) (hN : ∀ x ∈ N, x.isBNode = false)
    (h : evalElt G constNode e N = .ok N') : ∀ x ∈ N', x.isBNode = false := by
  cases e with
  | step s =>
      cases s with
      | fwd p => simp only [evalElt] at h; cases h; rw [stepFwd_nil G hG _ _ hN]; intro x hx; cases hx
      | bwd p => simp only [evalElt] at h; cases h; rw [stepBwd_nil G hG _ _ hN]; intro x hx; cases hx
      | «at» n => simp only [evalElt] at h; cases h; rw [stepAt_nil G hG _ _ hN]; intro x hx; cases hx
  | unicity =>
      simp only [evalElt] at h
      split at h
      · cases h; intro x hx; exact hN x ((mem_dedup _ _).1 hx)
      · cases h
  | filter p eq =>
      cases eq with
      | none =>
          simp only [evalElt, bind, Except.bind, pure, Except.pure] at h
          split at h
          · cases h
          · rename_i rs _
            cases h
            intro x hx
            apply hN x
            exact mem_filterMap_zip_fst N rs (fun _ r => !r.isEmpty) x (by simpa using hx)
      | some v =>
          cases v with
          | var w => simp [evalElt, bind, Except.bind, constNode, Except.map] at h
          | term t =>
              simp only [evalElt, bind, Except.bind, constNode, Except.map, pure, Except.pure] at h
              split at h
              · cases h
              · rename_i rs _
                cases h
                intro x hx
                apply hN x
                exact mem_filterMap_zip_fst N rs (fun _ r => decide (t ∈ r)) x (by simpa using hx)

theorem evalPath_nonblank (G : Graph) (hG : ∀ t ∈ G, t.s.isBNode = true ∧ t.o.isBNode = true) :
    ∀ (p : Path) (N N' : NodeSet), (∀ x ∈ N, x.isBNode = false) →
    evalPath G constNode p N = .ok N' → ∀ x ∈ N', x.isBNode = false
  | .nil, N, N', hN, h => by simp only [evalPath] at h; cases h; exact hN
  | .cons e rest, N, N', hN, h => by
      simp only [evalPath, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i M hM
        exact evalPath_nonblank G hG rest M N' (evalElt_nonblank G hG e N M hN hM) h

/-- 4.3.9: "Another example is a graph containing only blank nodes. All its nodes are
therefore ambiguous as they can not be reached from an IRI or a literal." -/
theorem allBlank_ambiguous (G : Graph) (hG : ∀ t ∈ G, t.s.isBNode = true ∧ t.o.isBNode = true)
    (b : Term) (hb : b.isBNode = true) : Ambiguous G b := by
  refine ⟨hb, ?_⟩
  intro ⟨n, p, hn, h⟩
  have hn' : ∀ x ∈ [n], x.isBNode = false := by
    intro x hx
    simp at hx; subst hx
    cases x <;> simp_all [Term.isIriOrLit, Term.isBNode]
  have := evalPath_nonblank G hG p [n] [b] hn' h b (by simp)
  rw [hb] at this; cases this

end Owl2Verify.SemWeb.Full.LdPatch
