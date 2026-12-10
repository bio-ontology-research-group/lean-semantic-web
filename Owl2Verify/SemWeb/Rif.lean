/-!
  Owl2Verify.SemWeb.Rif
  Audit of the W3C RIF rule layer (RIF-Core, RIF-BLD, RIF-PRD, 2nd edition 2013).

  Three certified observations:

  * RIF-1 (`Lit`): RIF-PRD Section 2.2.1 matches positional atoms syntactically
    (sigma(psi) ∈ Phi), while RIF-BLD interprets a datatype constant by its value.
    A safe, strongly safe, terminating RIF-Core document has a BLD entailment
    that is absent from the PRD final state, so RIF-Core Section 4 ("the
    semantics of RIF-Core is also identical to the semantics of RIF-PRD for that
    subset") is false on it. PRD's claimed equivalence of Sec. 2.2 with its
    Appendix 12 fails as well, *unless* Appendix 12's "Herbrand domain" sentence
    overrides its own datatype constraint (Appendix 12 is internally
    inconsistent); both readings are formalised below
    (`app12_closed_under_value` vs `app12_herbrand_reading_syntactic`).

  * RIF-2 (`Chain`, KNOWN): a *safe* RIF-Core rule set (the WG's own test case
    "Chaining strategy numeric-add") has no PRD final state at all, while BLD
    entails every p(n). Core Sec. 6's purpose sentence "so that ... coincide"
    holds only under a limit-of-the-run reading that PRD does not define.

  * RIF-3 (`Conf`): the RIF-PRD consumer conformance definition (Section 7.1)
    only requires F_L ⊆ F_R; a consumer that never reaches a final state is
    conformant for every rule set, contrary to the first clause of the stated
    intent ("must reach at least one of the final state of facts intended").
    The spec's own elaboration and the word "partially" already hedge this.

  Modelling gaps (stated, not proved): `bldEntails` quantifies over the
  restricted `Interp` record, not over full BLD semantic structures; every BLD
  model induces an `Interp` model (VS ⊆ D gives an injective `ofVal`), argued
  only. Refraction is modelled as "an instance fires at most once" (exact for
  assert-only, negation-free rule sets; argued in a comment). Only the empty
  initial fact base is considered.

  Self-contained; core Lean only; no sorry / axiom / native_decide.
-/

namespace Owl2Verify.SemWeb.Rif

/-! ## Shared: constants with lexical forms -/

/-- Constants of the fragment.
  `int lex` is the constant `"d1 d2 ..."^^xs:integer` whose lexical form is the
  digit list `lex` (we only use valid lexical forms, digits 0..9).
  `iri n` is a rif:iri constant.
  Simplification: only one datatype (xs:integer, non-negative values). -/
inductive Const where
  | int (lex : List Nat)
  | iri (n : Nat)
  deriving DecidableEq, Repr

/-- Lexical-to-value mapping L[xs:integer] restricted to digit strings. -/
def lexVal (l : List Nat) : Nat := l.foldl (fun a d => 10 * a + d) 0

/-- `"01"^^xs:integer` and `"1"^^xs:integer`: different constants, same value. -/
def c01 : Const := .int [0, 1]
def c1  : Const := .int [1]

theorem c01_ne_c1 : c01 ≠ c1 := by decide
theorem c01_c1_same_value : lexVal [0, 1] = lexVal [1] := by decide

/-! ## RIF-1: lexical forms. PRD matching (Sec. 2.2.1) vs BLD / PRD Appendix 12 -/

namespace Lit

/-- Ground atomic formulas: unary predicate `ex:p`, nullary `ex:q()`. -/
inductive GAtom where
  | p (c : Const)
  | q
  deriving DecidableEq, Repr

/-- Terms: a constant or the single variable `?x`. -/
inductive Term where
  | const (c : Const)
  | var
  deriving DecidableEq, Repr

/-- Condition formulas of the fragment: `ex:p(t)`, `ex:q()`, `t1 = t2`,
  binary `And`, and `Exists ?x (.)`. -/
inductive Cond where
  | atomP (t : Term)
  | atomQ
  | eq (t1 t2 : Term)
  | and (c1 c2 : Cond)
  | ex (c : Cond)
  deriving Repr

def subst (σ : Const) : Term → Const
  | .const c => c
  | .var => σ

def isDt : Const → Bool
  | .int _ => true
  | .iri _ => false

def dtVal : Const → Nat
  | .int l => lexVal l
  | .iri _ => 0

/-- RIF-PRD Section 2.2.1, Definition (Matching substitution), transcribed for
  the fragment:
  * atomic formula: `σ(ψ) ∈ Φ`;
  * equality: same ground term, or both datatype constants with the same value
    (the list case and the case `t1 = t2 ∈ Φ` are omitted: our fact bases
    contain no lists and no equality facts, which RIF-Core cannot assert);
  * `And`: every conjunct matches;
  * `Exists ?x f`: some extension of σ on `?x` matches `f`. -/
def pmatch (σ : Const) : Cond → List GAtom → Prop
  | .atomP t, Φ => GAtom.p (subst σ t) ∈ Φ
  | .atomQ, Φ => GAtom.q ∈ Φ
  | .eq t1 t2, _ =>
      subst σ t1 = subst σ t2 ∨
      (isDt (subst σ t1) = true ∧ isDt (subst σ t2) = true ∧
        dtVal (subst σ t1) = dtVal (subst σ t2))
  | .and c1 c2, Φ => pmatch σ c1 Φ ∧ pmatch σ c2 Φ
  | .ex c, Φ => ∃ σ', pmatch σ' c Φ

/-- RIF-BLD semantic structure (Section 3.2), restricted to what the fragment
  uses. `ofVal` embeds the value space of xs:integer into D[ind]
  ("VS[dt] ⊆ D[ind]"); `iriC` is I[C] on rif:iri constants (unrestricted);
  `P`, `Q` give I[truth] ∘ I of the atoms `ex:p(.)` and `ex:q()`.
  The same shape is RIF-PRD Appendix 12's semantic structure. -/
structure Interp (D : Type) where
  ofVal : Nat → D
  ofVal_inj : ∀ a b, ofVal a = ofVal b → a = b
  iriC : Nat → D
  P : D → Prop
  Q : Prop

/-- I[C]: "For each constant "lit"^^dt such that lit ∈ LS[dt],
  I[C]("lit"^^dt) = L[dt](lit)". -/
def Interp.C {D : Type} (I : Interp D) : Const → D
  | .int l => I.ofVal (lexVal l)
  | .iri n => I.iriC n

/-- TVal (BLD Sec. 3.4; PRD App. 12.2) for the fragment; `v` is I[V](?x). -/
def tval {D : Type} (I : Interp D) (v : D) : Cond → Prop
  | .atomP (.const c) => I.P (I.C c)
  | .atomP .var => I.P v
  | .atomQ => I.Q
  | .eq t1 t2 =>
      (match t1 with | .const c => I.C c | .var => v) =
      (match t2 with | .const c => I.C c | .var => v)
  | .and c1 c2 => tval I v c1 ∧ tval I v c2
  | .ex c => ∃ d, tval I d c

def holdsA {D : Type} (I : Interp D) : GAtom → Prop
  | .p c => I.P (I.C c)
  | .q => I.Q

/-- A RIF-Core document of ground facts and ground rules `head :- body`. -/
structure Doc where
  facts : List GAtom
  rules : List (Cond × GAtom)

def Interp.models {D : Type} (I : Interp D) (d : Doc) : Prop :=
  (∀ f ∈ d.facts, holdsA I f) ∧
  (∀ r ∈ d.rules, (∀ v, tval I v r.1) → holdsA I r.2)

/-- BLD logical entailment (Sec. 3.6) of a closed condition formula. -/
def bldEntails (d : Doc) (ψ : Cond) : Prop :=
  ∀ (D : Type) (I : Interp D), I.models d → ∀ v, tval I v ψ

/-- The witness document (safe, strongly safe: no variables, no functions):
      Document( Group(
        ex:p("01"^^xs:integer)
        ex:q() :- ex:p("1"^^xs:integer) ) ) -/
def witness : Doc :=
  { facts := [.p c01], rules := [(.atomP (.const c1), .q)] }

/-- BLD: the witness entails `ex:q()`. -/
theorem bld_entails_q : bldEntails witness .atomQ := by
  intro D I hI _
  have hf : holdsA I (.p c01) := hI.1 (.p c01) (by simp [witness])
  have hr := hI.2 (.atomP (.const c1), .q) (by simp [witness])
  apply hr
  intro _
  show I.P (I.C c1)
  have : I.C c01 = I.C c1 := by
    show I.ofVal (lexVal [0, 1]) = I.ofVal (lexVal [1])
    rw [c01_c1_same_value]
  rw [← this]; exact hf

/-! ### PRD operational semantics (Section 4.2) on ground Core rule sets.
  A RIF-Core fact is an unconditional action block `Do(Assert(f))`, a rule
  `h :- b` is `If b Then Do(Assert(h))` (PRD Sec. 7.3). Instances are indexed
  by position. Simplification of rif:forwardChaining: for monotone (assert-only,
  negation-free) rule sets an instance that matched keeps matching, so the
  refraction test `lastPicked < recency` holds exactly for already-fired
  instances; priority/recency/tie-break only choose the order and do not affect
  which states are final. -/

/-- Rule instances: `none` body = unconditional (a fact). -/
abbrev Inst := Option Cond × GAtom

def toInsts (d : Doc) : List Inst :=
  d.facts.map (fun f => (none, f)) ++ d.rules.map (fun r => (some r.1, r.2))

def enabled (Φ : List GAtom) : Option Cond → Prop
  | none => True
  | some b => pmatch c01 b Φ   -- ground bodies: σ is irrelevant

structure St where
  facts : List GAtom
  fired : List Nat

/-- One PRD cycle: fire an unfired instance whose condition matches;
  Assert: Φ' = Φ ∪ {φ} (Sec. 3.2, rule 1). -/
inductive Reach (is : List Inst) : St → Prop
  | init : Reach is ⟨[], []⟩
  | step (s : St) (i : Nat) (inst : Inst) (h : is[i]? = some inst) :
      Reach is s → i ∉ s.fired → enabled s.facts inst.1 →
      Reach is ⟨inst.2 :: s.facts, i :: s.fired⟩

/-- Halting test (Sec. 4.2.6): no instance left after refraction. -/
def Final (is : List Inst) (s : St) : Prop :=
  ∀ i (inst : Inst), is[i]? = some inst → i ∉ s.fired → ¬ enabled s.facts inst.1

theorem witness_insts :
    toInsts witness = [(none, .p c01), (some (.atomP (.const c1)), .q)] := rfl

/-- Invariant: every reachable PRD state of the witness contains only `ex:p("01")`. -/
theorem reach_only_p01 (s : St) (hs : Reach (toInsts witness) s) :
    ∀ a ∈ s.facts, a = .p c01 := by
  induction hs with
  | init => intro a ha; simp at ha
  | step s i inst h _ _ hen ih =>
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with ha | ha
    · rw [ha]
      rw [witness_insts] at h
      match i, h with
      | 0, h =>
        simp at h; subst h; rfl
      | 1, h =>
        simp at h; subst h
        exfalso
        have hm : GAtom.p c1 ∈ s.facts := hen
        have := ih _ hm
        exact absurd (GAtom.p.inj this) (by decide)
      | n + 2, h => simp at h
    · exact ih a ha

/-- PRD: no reachable state of the witness (final or not) contains `ex:q()`. -/
theorem prd_never_q (s : St) (hs : Reach (toInsts witness) s) : GAtom.q ∉ s.facts := by
  intro h
  have := reach_only_p01 s hs _ h
  cases this

/-- PRD: the witness does reach a final state, `{ex:p("01")}`. -/
theorem prd_final_exists :
    Reach (toInsts witness) ⟨[.p c01], [0]⟩ ∧ Final (toInsts witness) ⟨[.p c01], [0]⟩ := by
  refine ⟨?_, ?_⟩
  · exact Reach.step ⟨[], []⟩ 0 (none, .p c01) (by rw [witness_insts]; rfl)
      Reach.init (by simp) trivial
  · intro i inst h hnf
    rw [witness_insts] at h
    match i, h with
    | 0, _ => exact absurd (List.mem_singleton.mpr rfl) hnf
    | 1, h =>
      simp at h; subst h
      intro hen
      have hm : GAtom.p c1 ∈ [GAtom.p c01] := hen
      exact absurd hm (by decide)
    | n + 2, h => simp at h

/-- **Headline (RIF-1).** A safe RIF-Core document whose BLD semantics entails
  `ex:q()`, but whose PRD execution terminates in a final state without it
  (and no PRD state ever contains it). -/
theorem core_bld_prd_disagree :
    bldEntails witness .atomQ ∧
    (∃ s, Reach (toInsts witness) s ∧ Final (toInsts witness) s) ∧
    (∀ s, Reach (toInsts witness) s → GAtom.q ∉ s.facts) :=
  ⟨bld_entails_q, ⟨_, prd_final_exists⟩, prd_never_q⟩

/-- The two "equivalent and normative" PRD condition semantics disagree:
  Section 2.2.1 does not match `ex:p("1")` against `{ex:p("01")}`, but it does
  match the logically equivalent `Exists ?x And(ex:p(?x) ?x = "1")`. -/
theorem prd_match_not_value_invariant :
    ¬ pmatch c01 (.atomP (.const c1)) [.p c01] ∧
    pmatch c01 (.ex (.and (.atomP .var) (.eq .var (.const c1)))) [.p c01] := by
  refine ⟨?_, ?_⟩
  · show GAtom.p c1 ∉ [GAtom.p c01]
    decide
  · refine ⟨c01, ?_, ?_⟩
    · show GAtom.p c01 ∈ [GAtom.p c01]; simp
    · right; exact ⟨rfl, rfl, by decide⟩

/-- ... whereas in every BLD / PRD-Appendix-12 structure the two conditions
  have the same truth value. So no Appendix-12 state satisfies one and not the
  other, while Section 2.2.1 separates them on `{ex:p("01")}`. -/
theorem model_theory_value_invariant {D : Type} (I : Interp D) (v : D) :
    tval I v (.atomP (.const c1)) ↔
    tval I v (.ex (.and (.atomP .var) (.eq .var (.const c1)))) := by
  constructor
  · intro h; exact ⟨I.C c1, h, rfl⟩
  · rintro ⟨d, hd, he⟩
    have he' : d = I.C c1 := he
    show I.P (I.C c1); rw [← he']; exact hd

/-- Reading A of PRD Appendix 12 (datatype constraint `I[C]("lit"^^dt) = L[dt](lit)`
  applies): in every such structure `ex:p("01")` true implies `ex:p("1")` true;
  hence `{ex:p("01")}` is not the atom set `w[I]` of any Appendix-12 structure,
  but it is a state of the fact base under Section 2.2.2. -/
theorem app12_closed_under_value {D : Type} (I : Interp D) :
    holdsA I (.p c01) → holdsA I (.p c1) := by
  intro h
  have : I.C c01 = I.C c1 := by
    show I.ofVal (lexVal [0, 1]) = I.ofVal (lexVal [1])
    rw [c01_c1_same_value]
  show I.P (I.C c1); rw [← this]; exact h

/-- Reading B of PRD Appendix 12 (Sec. 12.3: D is "the Herbrand domain", so
  constants denote themselves and the datatype constraint is dropped): then the
  structure with domain `Const`, `I[C] = id` and `ex:p` true exactly of
  `"01"^^xs:integer` makes `ex:p("01")` true and `ex:p("1")` false, so Appendix
  12 agrees with Sec. 2.2.1 on the witness, and PRD (both parts) differs from
  BLD (`bld_entails_q`). Either reading leaves Core Sec. 4 false. -/
theorem app12_herbrand_reading_syntactic :
    let C : Const → Const := id
    let P : Const → Prop := fun c => c = c01
    P (C c01) ∧ ¬ P (C c1) := by
  refine ⟨rfl, ?_⟩
  show ¬ c1 = c01
  decide

end Lit

/-! ## RIF-2: a safe RIF-Core rule set without any PRD final state -/

namespace Chain

/-! The WG test case "Chaining strategy numeric-add" (approved, Core):
      ex:a(1)   (we use start value 0; any start works)
      Forall ?x ( ex:a(External(func:numeric-add(?x 1))) :- ex:a(?x) )
  Values are modelled by `Nat`; func:numeric-add on integers by `+`. -/

/-- Fragment syntax to check RIF-Core safeness (Sec. 6.1) for this rule. -/
inductive HTerm where
  | var (v : Nat)
  | lit (n : Nat)
  | add (a b : HTerm)        -- External(func:numeric-add(a b))
  deriving Repr

def HTerm.vars : HTerm → List Nat
  | .var v => [v]
  | .lit _ => []
  | .add a b => a.vars ++ b.vars

/-- A rule `ex:a(head) :- ex:a(?body)` with a single non-external,
  non-equality body atom. -/
structure Rule where
  head : HTerm
  bodyVar : Nat

/-- Safeness of Sec. 6.1 specialised to this rule shape: every head variable is
  safe in the body (occurs in an atomic formula that is not a var=var
  equality), and every body variable is bound (argument of an atom that is
  neither an equality nor external). Both reduce to "occurs as the argument of
  the body atom". -/
def Rule.safe (r : Rule) : Bool := r.head.vars.all (· == r.bodyVar)

def theRule : Rule := { head := .add (.var 0) (.lit 1), bodyVar := 0 }

theorem theRule_safe : theRule.safe = true := by decide

/-- BLD models (domain contains the naturals as xs:integer values;
  numeric-add is the DTB function): ex:a(0) and closure under the rule. -/
def bldModel (A : Nat → Prop) : Prop := A 0 ∧ ∀ x, A x → A (x + 1)

theorem bld_entails_all (n : Nat) : ∀ A, bldModel A → A n := by
  intro A ⟨h0, hs⟩
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

/-- PRD system state: facts ex:a(n) and fired instances
  (`none` = the fact, `some n` = rule instance with ?x := n). -/
structure St where
  facts : List Nat
  fired : List (Option Nat)

inductive Reach : St → Prop
  | init : Reach ⟨[], []⟩
  | fact (s : St) : Reach s → none ∉ s.fired → Reach ⟨0 :: s.facts, none :: s.fired⟩
  | rule (s : St) (n : Nat) : Reach s → some n ∉ s.fired → n ∈ s.facts →
      Reach ⟨(n + 1) :: s.facts, some n :: s.fired⟩

/-- Halting test with refraction (same simplification as in `Lit`): final iff
  no unfired instance matches. The fact instance always matches; rule instance
  `n` matches iff `ex:a(n)` is in the fact base. -/
def Final (s : St) : Prop :=
  none ∈ s.fired ∧ ∀ n ∈ s.facts, some n ∈ s.fired

theorem reach_inv (s : St) (h : Reach s) :
    (none ∈ s.fired → 0 ∈ s.facts) ∧ (∀ n, some n ∈ s.fired → n + 1 ∈ s.facts) := by
  induction h with
  | init => exact ⟨by simp, by simp⟩
  | fact s _ _ ih =>
    refine ⟨fun _ => by simp, fun n hn => ?_⟩
    simp only [List.mem_cons] at hn
    rcases hn with hn | hn
    · cases hn
    · exact List.mem_cons_of_mem _ (ih.2 n hn)
  | rule s m _ _ _ ih =>
    refine ⟨fun hn => ?_, fun n hn => ?_⟩
    · simp only [List.mem_cons] at hn
      rcases hn with hn | hn
      · cases hn
      · exact List.mem_cons_of_mem _ (ih.1 hn)
    · simp only [List.mem_cons] at hn
      rcases hn with hn | hn
      · cases hn; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.2 n hn)

def lmax : List Nat → Nat
  | [] => 0
  | a :: t => if a ≤ lmax t then lmax t else a

theorem le_lmax (l : List Nat) : ∀ n ∈ l, n ≤ lmax l := by
  induction l with
  | nil => intro n h; simp at h
  | cons a t ih =>
    intro n h
    simp only [List.mem_cons] at h
    simp only [lmax]
    split
    · rcases h with h | h
      · omega
      · exact ih n h
    · rcases h with h | h
      · omega
      · have := ih n h; omega

theorem lmax_mem (l : List Nat) (h : l ≠ []) : lmax l ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    simp only [lmax]
    split
    · cases t with
      | nil => simp [lmax] at *; omega
      | cons b u => exact List.mem_cons_of_mem _ (ih (by simp))
    · exact List.mem_cons_self

/-- A finite non-empty set of naturals is not closed under successor. -/
theorem no_finite_succ_closed (l : List Nat) (hne : l ≠ []) :
    ¬ ∀ n ∈ l, n + 1 ∈ l := by
  intro hc
  have hm := lmax_mem l hne
  have := le_lmax l _ (hc _ hm)
  omega

/-- **Headline (RIF-2).** The safe rule set has no reachable PRD final state,
  so its PRD semantics (set of final states, Sec. 4.2.4 / 7.1) is empty, while
  BLD entails `ex:a(n)` for every n. -/
theorem safe_core_no_prd_final :
    theRule.safe = true ∧
    (∀ s, Reach s → ¬ Final s) ∧
    (∀ n, ∀ A, bldModel A → A n) := by
  refine ⟨theRule_safe, ?_, bld_entails_all⟩
  intro s hs ⟨hf, hall⟩
  have inv := reach_inv s hs
  have h0 : 0 ∈ s.facts := inv.1 hf
  have hne : s.facts ≠ [] := by intro he; rw [he] at h0; simp at h0
  exact no_finite_succ_closed s.facts hne (fun n hn => inv.2 n (hall n hn))

/-- Every finite prefix is derivable in PRD (the run is unbounded): for each m
  there is a reachable state containing ex:a(0..m). -/
theorem prd_unbounded (m : Nat) :
    ∃ s, Reach s ∧ (∀ j, j ≤ m → j ∈ s.facts) ∧ (∀ j, some j ∈ s.fired → j < m) := by
  induction m with
  | zero =>
    refine ⟨_, Reach.fact _ Reach.init (by simp), ?_, ?_⟩
    · intro j hj; have : j = 0 := by omega
      subst this; simp
    · intro j hj; simp at hj
  | succ k ih =>
    obtain ⟨s, hs, hf, hb⟩ := ih
    have hk : k ∈ s.facts := hf k (Nat.le_refl _)
    have hnf : some k ∉ s.fired := fun h => by have := hb k h; omega
    refine ⟨_, Reach.rule s k hs hnf hk, ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k + 1
      · subst hjk; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hf j (by omega))
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with hj | hj
      · cases hj; omega
      · have := hb j hj; omega

end Chain

/-! ## RIF-3: PRD consumer conformance is satisfied by a non-halting consumer -/

namespace Conf

/-- RIF-PRD Sec. 7.1, Definition (Semantics preserving mapping), first bullet:
  a mapping from a RIF-PRD rule set R to an L rule set is semantics-preserving
  iff it maps each L formula in F[L,R_L,c,h,w] onto a set in F[R,w,c,h].
  Abstracted: `FR` = final states of R, `FL` = final states the L processor can
  reach, `m` maps L states to RIF-PRD fact sets. -/
def SemPreservingConsumer {S L : Type} (FR : S → Prop) (FL : L → Prop) (m : L → S) : Prop :=
  ∀ f, FL f → FR (m f)

/-- The stated intent (Sec. 7.1): "the conformant consumer ... must reach at
  least one of the final state of facts intended by the conformant producer ...
  and ... must never reach any final state of facts that was not intended". -/
def IntendedConsumer {S L : Type} (FR : S → Prop) (FL : L → Prop) (m : L → S) : Prop :=
  SemPreservingConsumer FR FL m ∧ ((∃ s, FR s) → ∃ f, FL f)

/-- A consumer whose translation never halts (no reachable final state)
  satisfies the formal definition for every rule set. -/
theorem nonhalting_conforms {S L : Type} (FR : S → Prop) (m : L → S) :
    SemPreservingConsumer FR (fun _ => False) m := fun _ h => h.elim

/-- **Headline (RIF-3).** On the RIF-1 witness document (which has a PRD final
  state), the non-halting consumer is semantics-preserving by the definition
  but violates the stated intent. -/
theorem conformance_gap :
    let FR : Rif.Lit.St → Prop := fun s =>
      Rif.Lit.Reach (Rif.Lit.toInsts Rif.Lit.witness) s ∧ Rif.Lit.Final (Rif.Lit.toInsts Rif.Lit.witness) s
    SemPreservingConsumer FR (fun (_ : Unit) => False) (fun _ => ⟨[], []⟩) ∧
    ¬ IntendedConsumer FR (fun (_ : Unit) => False) (fun _ => ⟨[], []⟩) := by
  intro FR
  refine ⟨nonhalting_conforms _ _, ?_⟩
  rintro ⟨_, h⟩
  obtain ⟨_, hf⟩ := h ⟨_, Rif.Lit.prd_final_exists⟩
  exact hf

end Conf

/-!
## Headline theorems
* `Owl2Verify.SemWeb.Rif.Lit.core_bld_prd_disagree`
* `Owl2Verify.SemWeb.Rif.Lit.prd_match_not_value_invariant`
* `Owl2Verify.SemWeb.Rif.Lit.model_theory_value_invariant`
* `Owl2Verify.SemWeb.Rif.Lit.app12_closed_under_value`  (Appendix 12, reading A)
* `Owl2Verify.SemWeb.Rif.Lit.app12_herbrand_reading_syntactic`  (Appendix 12, reading B)
* `Owl2Verify.SemWeb.Rif.Chain.safe_core_no_prd_final`
* `Owl2Verify.SemWeb.Rif.Chain.prd_unbounded`
* `Owl2Verify.SemWeb.Rif.Conf.conformance_gap`
-/

end Owl2Verify.SemWeb.Rif
