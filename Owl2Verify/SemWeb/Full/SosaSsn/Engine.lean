import Owl2Verify.SemWeb.Full.SosaSsn.Modules

/-!
# SOSA / SSN full translation, part 5: typing of data against the axioms (decidable fragment)

Examples of the specification are small RDF graphs.  "Typing against the axioms" is decidable in
the following forms, all computed here by one forward-chaining engine over the axioms of the
module library (not hand-coded rules):

* `closureF`: the facts forced by the axioms (class membership through subclass axioms and `ONLY`
  restrictions, property facts through inverse, subproperty and chain axioms, `hasValue`).
  Soundness: every derived fact holds in every model of the axioms that satisfies the input
  facts (`closureF_sound`).
* `informalViolations`: the schema.org-style reading of `domainIncludes` / `rangeIncludes`
  (Section 3: "an informal semantics"): the subject (object) of a property assertion should have
  one of the listed types, when it has any known type.
* `missingRequired`: `MIN n` / `EXACTLY n` restrictions whose number of known fillers is below `n`
  (not a logical inconsistency under the open-world reading; it shows what the graph leaves out).
* `forcedEqualities`: pairs of distinct individuals that `EXACTLY 1`, `MAX 1`, functional or
  inverse-functional axioms force to be the same individual.
* `unknownTerms`: SOSA/SSN-namespace names that no module of the closure declares.
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

/-- Facts about named individuals. -/
inductive Fact where
  | ty (a c : Nm)
  | rl (a r b : Nm)
  /-- data property assertion with a lexical form -/
  | dv (a p : Nm) (v : String)
  deriving DecidableEq, Repr

def Fact.holds (I : Interp) : Fact → Prop
  | .ty a c => I.cls c (I.ind a)
  | .rl a r b => I.rel r (I.ind a) (I.ind b)
  | .dv a p v => I.drel p (I.ind a) (I.lit v)

/-- Property assertion in the direction of a property expression. -/
def mkEdge : Role → Nm → Nm → Fact
  | .nm n, x, y => .rl x n y
  | .inv n, x, y => .rl y n x

/-- Known `r`-edges `(x, y)` (meaning `r(x,y)` for the expression `r`). -/
def edges (F : List Fact) (r : Role) : List (Nm × Nm) :=
  F.filterMap fun f =>
    match r, f with
    | .nm n, .rl x p y => if p == n then some (x, y) else none
    | .inv n, .rl x p y => if p == n then some (y, x) else none
    | _, _ => none

def succs (F : List Fact) (r : Role) (a : Nm) : List Nm :=
  ((edges F r).filterMap fun (x, y) => if x == a then some y else none)

/-- Composition of chains of known edges. -/
def paths (F : List Fact) : List Role → List (Nm × Nm)
  | [] => []
  | [r] => edges F r
  | r :: rs =>
    (edges F r).flatMap fun (x, y) =>
      (paths F rs).filterMap fun (y', z) => if y == y' then some (x, z) else none

/-- Facts forced by `a : d`. -/
def conseq (F : List Fact) (a : Nm) : CE → List Fact
  | .atom e => [.ty a e]
  | .inter x y => conseq F a x ++ conseq F a y
  | .allV r c => (succs F r a).flatMap fun b => conseq F b c
  | .hasValue r v => [mkEdge r a v]
  | _ => []

def members (F : List Fact) (c : Nm) : List Nm :=
  F.filterMap fun
    | .ty a c' => if c' == c then some a else none
    | _ => none

/-- Facts forced by one axiom from the current facts. -/
def fire (F : List Fact) : Ax → List Fact
  | .subClass (.atom c) d => (members F c).flatMap fun a => conseq F a d
  | .subRole r s => (edges F r).map fun (x, y) => mkEdge s x y
  | .equivRole r s => (edges F r).map (fun (x, y) => mkEdge s x y) ++
                      (edges F s).map (fun (x, y) => mkEdge r x y)
  | .inverseOf p q => (edges F (.nm p)).map (fun (x, y) => Fact.rl y q x) ++
                      (edges F (.nm q)).map (fun (x, y) => Fact.rl y p x)
  | .chain rs s => (paths F rs).map fun (x, y) => mkEdge s x y
  | .domain r c => (edges F r).flatMap fun (x, _) => conseq F x c
  | .range r c => (edges F r).flatMap fun (_, y) => conseq F y c
  | _ => []

def addNew (F new : List Fact) : List Fact :=
  new.foldl (fun acc g => if acc.contains g then acc else acc ++ [g]) F

def stepF (axs : List Ax) (F : List Fact) : List Fact :=
  addNew F (axs.flatMap (fire F))

/-- The forward closure (modelling note: fuel = number of rounds; the examples saturate well within
the fuel used). -/
def closureF (axs : List Ax) : Nat → List Fact → List Fact
  | 0, F => F
  | n + 1, F => closureF axs n (stepF axs F)

/-! ### Soundness -/

theorem edges_sound (I : Interp) (F : List Fact) (hF : ∀ f ∈ F, f.holds I) (r : Role) :
    ∀ p ∈ edges F r, I.rl r (I.ind p.1) (I.ind p.2) := by
  intro p hp
  unfold edges at hp
  rw [List.mem_filterMap] at hp
  obtain ⟨f, hf, h⟩ := hp
  have := hF f hf
  cases r with
  | nm n =>
    cases f with
    | rl x q y =>
      simp only at h
      split at h
      · next hq =>
        injection h with h; subst h
        have hq' : q = n := by simpa using hq
        subst hq'
        exact this
      · cases h
    | ty _ _ => cases h
    | dv _ _ _ => cases h
  | inv n =>
    cases f with
    | rl x q y =>
      simp only at h
      split at h
      · next hq =>
        injection h with h; subst h
        have hq' : q = n := by simpa using hq
        subst hq'
        exact this
      · cases h
    | ty _ _ => cases h
    | dv _ _ _ => cases h

theorem mkEdge_holds (I : Interp) (r : Role) (x y : Nm) (h : I.rl r (I.ind x) (I.ind y)) :
    (mkEdge r x y).holds I := by
  cases r <;> exact h

theorem succs_sound (I : Interp) (F : List Fact) (hF : ∀ f ∈ F, f.holds I) (r : Role) (a b : Nm)
    (h : b ∈ succs F r a) : I.rl r (I.ind a) (I.ind b) := by
  unfold succs at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨x, y⟩, hp, h⟩ := h
  have hs := edges_sound I F hF r (x, y) hp
  by_cases hx : (x == a) = true
  · dsimp only at h
    simp [hx] at h
    have hxa : x = a := by simpa using hx
    subst hxa; subst h
    exact hs
  · dsimp only at h
    simp [hx] at h

theorem paths_sound (I : Interp) (F : List Fact) (hF : ∀ f ∈ F, f.holds I) :
    ∀ (rs : List Role) (p : Nm × Nm), p ∈ paths F rs → I.chainRel rs (I.ind p.1) (I.ind p.2)
  | [], p, h => by simp [paths] at h
  | [r], p, h => by
    simp only [paths] at h
    have := edges_sound I F hF r p h
    exact ⟨I.ind p.2, this, rfl⟩
  | r :: r2 :: rs, p, h => by
    simp only [paths] at h
    rw [List.mem_flatMap] at h
    obtain ⟨e, he, h⟩ := h
    rw [List.mem_filterMap] at h
    obtain ⟨q, hq, h⟩ := h
    split at h
    · next hy =>
      injection h with h; subst h
      have hy' : e.2 = q.1 := by simpa using hy
      refine ⟨I.ind e.2, edges_sound I F hF r e he, ?_⟩
      rw [hy']
      exact paths_sound I F hF (r2 :: rs) q hq
    · cases h

theorem conseq_sound (I : Interp) (F : List Fact) (hF : ∀ f ∈ F, f.holds I) :
    ∀ (d : CE) (a : Nm), d.ev I (I.ind a) → ∀ g ∈ conseq F a d, g.holds I
  | .top, a, _, g, hg => by simp [conseq] at hg
  | .bot, a, _, g, hg => by simp [conseq] at hg
  | .atom e, a, h, g, hg => by
    simp only [conseq, List.mem_singleton] at hg; subst hg; exact h
  | .inter x y, a, h, g, hg => by
    simp only [conseq, List.mem_append] at hg
    rcases hg with hg | hg
    · exact conseq_sound I F hF x a h.1 g hg
    · exact conseq_sound I F hF y a h.2 g hg
  | .union _ _, a, _, g, hg => by simp [conseq] at hg
  | .compl _, a, _, g, hg => by simp [conseq] at hg
  | .allV r c, a, h, g, hg => by
    simp only [conseq, List.mem_flatMap] at hg
    obtain ⟨b, hb, hg⟩ := hg
    exact conseq_sound I F hF c b (h _ (succs_sound I F hF r a b hb)) g hg
  | .someV _ _, a, _, g, hg => by simp [conseq] at hg
  | .hasValue r v, a, h, g, hg => by
    simp only [conseq, List.mem_singleton] at hg; subst hg
    exact mkEdge_holds I r a v h
  | .minC _ _ _, a, _, g, hg => by simp [conseq] at hg
  | .maxC _ _ _, a, _, g, hg => by simp [conseq] at hg
  | .exactC _ _ _, a, _, g, hg => by simp [conseq] at hg
  | .dminC _ _, a, _, g, hg => by simp [conseq] at hg
  | .dmaxC _ _, a, _, g, hg => by simp [conseq] at hg
  | .dexactC _ _, a, _, g, hg => by simp [conseq] at hg

theorem members_sound (I : Interp) (F : List Fact) (hF : ∀ f ∈ F, f.holds I) (c a : Nm)
    (h : a ∈ members F c) : I.cls c (I.ind a) := by
  unfold members at h
  rw [List.mem_filterMap] at h
  obtain ⟨f, hf, h⟩ := h
  have := hF f hf
  cases f with
  | ty a' c' =>
    simp only at h
    split at h
    · next hc =>
      injection h with h; subst h
      have : c' = c := by simpa using hc
      subst this; exact hF _ hf
    · cases h
  | rl _ _ _ => cases h
  | dv _ _ _ => cases h

theorem fire_sound (I : Interp) (F : List Fact) (hF : ∀ f ∈ F, f.holds I) (ax : Ax)
    (hax : ax.sat I) : ∀ g ∈ fire F ax, g.holds I := by
  intro g hg
  cases ax with
  | subClass c d =>
    cases c with
    | atom c =>
      simp only [fire, List.mem_flatMap] at hg
      obtain ⟨a, ha, hg⟩ := hg
      exact conseq_sound I F hF d a (hax _ (members_sound I F hF c a ha)) g hg
    | _ => simp [fire] at hg
  | subRole r s =>
    simp only [fire, List.mem_map] at hg
    obtain ⟨e, he, rfl⟩ := hg
    exact mkEdge_holds I s _ _ (hax _ _ (edges_sound I F hF r e he))
  | equivRole r s =>
    simp only [fire, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact mkEdge_holds I s _ _ ((hax _ _).1 (edges_sound I F hF r e he))
    · exact mkEdge_holds I r _ _ ((hax _ _).2 (edges_sound I F hF s e he))
  | inverseOf p q =>
    simp only [fire, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (hax (I.ind e.1) (I.ind e.2)).1 (edges_sound I F hF (.nm p) e he)
    · exact (hax (I.ind e.2) (I.ind e.1)).2 (edges_sound I F hF (.nm q) e he)
  | chain rs s =>
    simp only [fire, List.mem_map] at hg
    obtain ⟨e, he, rfl⟩ := hg
    exact mkEdge_holds I s _ _ (hax _ _ (paths_sound I F hF rs e he))
  | domain r c =>
    simp only [fire, List.mem_flatMap] at hg
    obtain ⟨e, he, hg⟩ := hg
    exact conseq_sound I F hF c e.1 (hax _ _ (edges_sound I F hF r e he)) g hg
  | range r c =>
    simp only [fire, List.mem_flatMap] at hg
    obtain ⟨e, he, hg⟩ := hg
    exact conseq_sound I F hF c e.2 (hax _ _ (edges_sound I F hF r e he)) g hg
  | decl _ _ => simp [fire] at hg
  | equivClass _ _ => simp [fire] at hg
  | disjointWith _ _ => simp [fire] at hg
  | disjointUnion _ _ => simp [fire] at hg
  | functional _ => simp [fire] at hg
  | invFunctional _ => simp [fire] at hg
  | transitive _ => simp [fire] at hg
  | subData _ _ => simp [fire] at hg
  | equivData _ _ => simp [fire] at hg
  | dataRange _ _ => simp [fire] at hg
  | domainIncludes _ _ => simp [fire] at hg
  | rangeIncludes _ _ => simp [fire] at hg
  | annot _ _ _ => simp [fire] at hg

theorem addNew_sound (I : Interp) (F new : List Fact) (hF : ∀ f ∈ F, f.holds I)
    (hn : ∀ f ∈ new, f.holds I) : ∀ f ∈ addNew F new, f.holds I := by
  unfold addNew
  suffices H : ∀ (l acc : List Fact), (∀ f ∈ acc, f.holds I) → (∀ f ∈ l, f.holds I) →
      ∀ f ∈ l.foldl (fun acc g => if acc.contains g then acc else acc ++ [g]) acc, f.holds I from
    H new F hF hn
  intro l
  induction l with
  | nil => intro acc ha _; exact ha
  | cons g l ih =>
    intro acc ha hl
    simp only [List.foldl_cons]
    apply ih
    · split
      · exact ha
      · intro f hf
        rw [List.mem_append] at hf
        rcases hf with hf | hf
        · exact ha f hf
        · simp at hf; rw [hf]; exact hl g (by simp)
    · intro f hf; exact hl f (by simp [hf])

/-- The closure is sound: it only derives facts that hold in every model of the axioms in which
the input facts hold. -/
theorem closureF_sound (I : Interp) (axs : List Ax) (hI : I.Models axs) :
    ∀ (n : Nat) (F : List Fact), (∀ f ∈ F, f.holds I) → ∀ g ∈ closureF axs n F, g.holds I
  | 0, F, hF => hF
  | n + 1, F, hF => by
    apply closureF_sound I axs hI n
    unfold stepF
    apply addNew_sound I F _ hF
    intro g hg
    rw [List.mem_flatMap] at hg
    obtain ⟨ax, hax, hg⟩ := hg
    exact fire_sound I F hF ax (hI ax hax) g hg

/-- Entailment form: facts of the closure are entailed by axioms plus input facts. -/
theorem closureF_entailed (axs : List Ax) (F : List Fact) (n : Nat) (g : Fact)
    (hg : g ∈ closureF axs n F) :
    ∀ I : Interp, I.Models axs → (∀ f ∈ F, f.holds I) → g.holds I :=
  fun I hI hF => closureF_sound I axs hI n F hF g hg

/-! ### Checks -/

def typesOf (F : List Fact) (a : Nm) : List Nm :=
  F.filterMap fun
    | .ty x c => if x == a then some c else none
    | _ => none

def domInc (axs : List Ax) (p : Nm) : List Nm :=
  axs.filterMap fun
    | .domainIncludes q c => if q == p then some c else none
    | _ => none

def rngInc (axs : List Ax) (p : Nm) : List Nm :=
  axs.filterMap fun
    | .rangeIncludes q c => if q == p then some c else none
    | _ => none

/-- Informal (schema.org style) reading of `domainIncludes` / `rangeIncludes` against the closure of
the facts: reported only for individuals that have at least one known type. -/
def informalViolations (axs : List Ax) (asserted closed : List Fact) :
    List (Nm × Nm × String) :=
  (asserted.flatMap fun
    | .rl a p b =>
      (let d := domInc axs p
       if !d.isEmpty && !(typesOf closed a).isEmpty && !(d.any fun c => (typesOf closed a).contains c)
       then [(a, p, "domain")] else []) ++
      (let r := rngInc axs p
       if !r.isEmpty && !(typesOf closed b).isEmpty && !(r.any fun c => (typesOf closed b).contains c)
       then [(b, p, "range")] else [])
    | .dv a p _ =>
      (let d := domInc axs p
       if !d.isEmpty && !(typesOf closed a).isEmpty && !(d.any fun c => (typesOf closed a).contains c)
       then [(a, p, "domain")] else [])
    | .ty _ _ => []).eraseDups

/-- Lower bounds required by `MIN n` / `EXACTLY n` restrictions on the class `c`. -/
def minReqs (axs : List Ax) : List (Nm × Role × Nat) :=
  axs.flatMap fun
    | .subClass (.atom c) (.minC n r _) => if n > 0 then [(c, r, n)] else []
    | .subClass (.atom c) (.exactC n r _) => if n > 0 then [(c, r, n)] else []
    | _ => []

/-- Required-but-absent fillers: `(individual, role, required, known)`. -/
def missingRequired (axs : List Ax) (closed : List Fact) : List (Nm × Role × Nat × Nat) :=
  (minReqs axs).flatMap fun (c, r, n) =>
    (members closed c).filterMap fun a =>
      let k := (succs closed r a).eraseDups.length
      if k < n then some (a, r, n, k) else none

/-- Data-property lower bounds. -/
def dataReqs (axs : List Ax) : List (Nm × Nm × Nat) :=
  axs.flatMap fun
    | .subClass (.atom c) (.dminC n p) => if n > 0 then [(c, p, n)] else []
    | .subClass (.atom c) (.dexactC n p) => if n > 0 then [(c, p, n)] else []
    | _ => []

def dataVals (F : List Fact) (p a : Nm) : List String :=
  F.filterMap fun
    | .dv x q v => if x == a && q == p then some v else none
    | _ => none

def missingData (axs : List Ax) (closed : List Fact) : List (Nm × Nm × Nat × Nat) :=
  (dataReqs axs).flatMap fun (c, p, n) =>
    (members closed c).filterMap fun a =>
      let k := (dataVals closed p a).eraseDups.length
      if k < n then some (a, p, n, k) else none

/-- Roles with an upper bound of one on a class (`MAX 1` / `EXACTLY 1`). -/
def maxOneReqs (axs : List Ax) : List (Option Nm × Role) :=
  axs.flatMap fun
    | .subClass (.atom c) (.maxC 1 r _) => [(some c, r)]
    | .subClass (.atom c) (.exactC 1 r _) => [(some c, r)]
    | .functional r => [(none, r)]
    | _ => []

/-- Pairs of distinct individuals forced equal by an upper bound of one, or by functional /
inverse-functional properties. -/
def forcedEqualities (axs : List Ax) (closed : List Fact) : List (Nm × Nm) :=
  let fromMax := (maxOneReqs axs).flatMap fun (c, r) =>
    let subjects := match c with
      | some c => members closed c
      | none => (edges closed r).map (fun (p : Nm × Nm) => p.1)
    subjects.flatMap fun a =>
      let vs := (succs closed r a).eraseDups
      match vs with
      | v :: rest => rest.map fun w => (v, w)
      | [] => []
  let fromInv := (axs.flatMap fun
      | .invFunctional r => [r]
      | _ => []).flatMap fun r =>
    let objs := ((edges closed r).map (fun (p : Nm × Nm) => p.2)).eraseDups
    objs.flatMap fun o =>
      let ps := ((edges closed r).filterMap fun (x, y) => if y == o then some x else none).eraseDups
      match ps with
      | v :: rest => rest.map fun w => (v, w)
      | [] => []
  (fromMax ++ fromInv).eraseDups

/-- Names in the SOSA/SSN vocabulary namespaces (or in the near-miss `sosa#` namespace) that no
module of the closure declares. -/
def unknownTerms (declared : List Nm) (F : List Fact) : List Nm :=
  let used := F.flatMap fun
    | .ty _ c => [c]
    | .rl _ p _ => [p]
    | .dv _ p _ => [p]
  (used.filter fun n =>
    (n.ns == .sosa || n.ns == .ssn || n.ns == .ssnSystem || n.ns == .sampling || n.ns == .sosaHash) &&
    !declared.contains n).eraseDups

/-- Names declared by a set of axioms. -/
def declaredNames (axs : List Ax) : List Nm := axs.flatMap Ax.declared

/-- Section 4.3.2.3 `sosa:observedProperty`: "The ObservableProperty should be a property of the
FeatureOfInterest (linked by hasFeatureOfInterest) of this Observation."  Section 4.4.2.3
`sosa:actsOnProperty`: "the property of a FeatureOfInterest it is acting upon".  The prose
conditions as a check over the closure: observations (actuations) whose property is not
`ssn:hasProperty` of the feature of interest.  Reported as `(act, feature, property)`. -/
def propertyNotOfFeature (closed : List Fact) : List (Nm × Nm × Nm) :=
  let hasProp (f p : Nm) : Bool := (succs closed (.nm (ssn "hasProperty")) f).contains p
  (closed.flatMap fun
    | .rl o p pr =>
      if p == sosa "observedProperty" || p == sosa "actsOnProperty" then
        (succs closed (.nm (sosa "hasFeatureOfInterest")) o).filterMap fun f =>
          if hasProp f pr then none else some (o, f, pr)
      else []
    | _ => []).eraseDups

/-- The report of the checks on one example. -/
structure Report where
  /-- individuals typed by the axioms but not asserted, as (individual, class) -/
  inferredTypes : List (Nm × Nm)
  informal : List (Nm × Nm × String)
  missing : List (Nm × Role × Nat × Nat)
  missingD : List (Nm × Nm × Nat × Nat)
  forced : List (Nm × Nm)
  unknown : List Nm
  /-- prose conditions "should be a property of the feature of interest" -/
  notOfFeature : List (Nm × Nm × Nm)
  deriving Repr

/-- Typing report of an example against a set of axioms. -/
def report (axs : List Ax) (asserted : List Fact) : Report :=
  let closed := closureF axs 6 asserted
  { inferredTypes := (closed.filterMap fun
      | .ty a c => if asserted.contains (.ty a c) then none else some (a, c)
      | _ => none)
    informal := informalViolations axs asserted closed
    missing := missingRequired axs closed
    missingD := missingData axs closed
    forced := forcedEqualities axs closed
    unknown := unknownTerms (declaredNames axs) asserted
    notOfFeature := propertyNotOfFeature closed }

end Owl2Verify.SemWeb.Full.SosaSsn
