import Owl2Verify.SemWeb.Full.RifPrd.Safeness

/-!
# RIF-PRD Part 8: built-in actions (Section 6), conformance and interoperability (Section 7)
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false

/-! ### 6 Built-in actions -/

/-- §6.1.1 act:print. "Schema: (?arg; act:print(?arg))"; "Domains: The value space of the single
argument is xs:string"; "Mapping: When s belongs to its domain, I[truth] ο I[external]( ?arg;
act:print(?arg) )(s) = t. If an argument value is outside of its domain, the truth value of the
function is left unspecified"; "Side effects: The value of the argument MUST be printed to an
output stream" (side effects are outside the model). `actPrint` is the constant
http://www.w3.org/2007/rif-builtin-action#print, `isString` the domain test (PARAMETERS). -/
structure ActPrint (C : Type) where
  actPrint : C
  isString : GTerm C → Bool

/-- §6 "action built-ins behave like predicates that are always true, since action built-ins, in
RIF-PRD, MUST NOT affect the semantics of the rules": the built-in table extended with act:print
(arity 1, its argument in the domain). -/
def ActPrint.schemas {C : Type} [DecidableEq C] (A : ActPrint C) (E : ExtSchemas C) : ExtSchemas C :=
  { E with isAct := fun p n => E.isAct p n || (decide (p = A.actPrint) && n == 1) }

/-- Executing a built-in action leaves the fact base unchanged (§3.2 rule 5): a direct
consequence of the transition relation. -/
theorem execute_no_effect {C : Type} [DecidableEq C] (B : Builtins C) (Φ Φ' : List (GAtom C))
    (p : C) (args : List (GTerm C)) (h : Transition B Φ (.execute p args) Φ') :
    ∀ a, a ∈ Φ' ↔ a ∈ Φ := h.2.2.2

/-! ### 7.1 Semantics-preserving transformations -/

section Conf
variable {C : Type} [DecidableEq C]

/-- Constants of a rule with their contexts (§2.1.4), used to find the datatypes and externals a
rule uses. -/
def Rule.constOcc (r : Rule C) : List (C × Ctx) := r.occ

/-- §7.1 "We say that a rule r is a RIF-PRD[Τ,Ε] rule if and only if r is a well-formed RIF-PRD
rule, all the datatypes and symbol spaces used in r are in Τ, and all the externally defined
functions and predicates used in r are in Ε." `symSpace` maps a constant to its symbol space
(PARAMETER). -/
def IsPRDRuleTE {S : Type} (E : ExtSchemas C) (symSpace : C → S) (T : S → Prop) (Ex : C → Prop)
    (r : Rule C) : Prop :=
  r.wellFormed E = true ∧
  (∀ p ∈ r.constOcc, p.2 = .individual → T (symSpace p.1)) ∧
  (∀ p ∈ r.constOcc, (p.2 = .func ∨ p.2 = .extPred) → Ex p.1)

/-- §7.1 "a rule set, R, is a RIF-PRD[Τ,Ε,C,H] rule set if and only if R contains only
RIF-PRD[Τ,Ε] rules, the conflict resolution strategy that is associated to R is in C, and the
halting test that is associated to R is in H". -/
def IsPRDRuleSet {S Hs : Type} (E : ExtSchemas C) (symSpace : C → S) (T : S → Prop) (Ex : C → Prop)
    (Cs : C → Prop) (Hset : Hs → Prop) (R : List (RuleEntry C)) (strategy : C) (halting : Hs) : Prop :=
  (∀ e ∈ R, IsPRDRuleTE E symSpace T Ex e.rule) ∧ Cs strategy ∧ Hset halting

/-- A rule language L with its own final-state semantics: F[L, R[L], c, h, w] is `final`. -/
structure RuleLanguage (Rl Fm W Cs Hs : Type) where
  final : Rl → Cs → Hs → W → Fm → Prop

/-- §7.1 Definition (Semantics preserving mapping), first bullet (RIF-PRD to L, the consumer
direction): "for any initial state of the fact base, w, conflict resolution strategy, c, and
halting test, h, it also maps each L formula in F[L,R[L], c, h, w] onto a set of RIF-PRD ground
formulas in F[R,w,c,h]". `FR R w c h` is F[R,w,c,h]; `m` maps L formulas to fact sets. -/
def SemPreservingToL {RS Rl Fm W Cs Hs : Type} (FR : RS → W → Cs → Hs → List (GAtom C) → Prop)
    (L : RuleLanguage Rl Fm W Cs Hs) (tr : RS → Rl) (m : Fm → List (GAtom C)) (R : RS) : Prop :=
  ∀ w c h f, L.final (tr R) c h w f → FR R w c h (m f)

/-- §7.1 second bullet (L to RIF-PRD, the producer direction): "it also maps each set of ground
RIF-PRD atomic formulas in F[R,w,c,h] onto an L formula in F[L,R[L], c, h, w]". -/
def SemPreservingFromL {RS Rl Fm W Cs Hs : Type} (FR : RS → W → Cs → Hs → List (GAtom C) → Prop)
    (L : RuleLanguage Rl Fm W Cs Hs) (tr : Rl → RS) (m : List (GAtom C) → Fm) (RL : Rl) : Prop :=
  ∀ w c h f, FR (tr RL) w c h f → L.final RL c h w (m f)

/-- §7.2 Definition (RIF-PRD conformance), consumer: "it implements a semantics-preserving mapping
from the set of all safe RIF-PRD[Τ,Ε,C,H] rule sets to the language L of the processor"
(`admitted` describes the safe RIF-PRD[Τ,Ε,C,H] rule sets). -/
def ConformantConsumer {RS Rl Fm W Cs Hs : Type} (FR : RS → W → Cs → Hs → List (GAtom C) → Prop)
    (L : RuleLanguage Rl Fm W Cs Hs) (admitted : RS → Prop) (tr : RS → Rl)
    (m : Fm → List (GAtom C)) : Prop :=
  ∀ R, admitted R → SemPreservingToL FR L tr m R

/-- §7.2 producer: "it implements a semantics-preserving mapping from a subset of the language L
of the processor to a set of safe RIF-PRD[Τ,Ε,C,H] rule sets". -/
def ConformantProducer {RS Rl Fm W Cs Hs : Type} (FR : RS → W → Cs → Hs → List (GAtom C) → Prop)
    (L : RuleLanguage Rl Fm W Cs Hs) (subset : Rl → Prop) (admitted : RS → Prop) (tr : Rl → RS)
    (m : List (GAtom C) → Fm) : Prop :=
  ∀ RL, subset RL → admitted (tr RL) ∧ SemPreservingFromL FR L tr m RL

/-- §7.2 "A conformant RIF-PRD consumer must reject any document containing features it does not
support" (`supported`, `rejects`: PARAMETERS of the processor). -/
def RejectsUnsupported {Doc : Type} (supported rejects : Doc → Prop) : Prop :=
  ∀ d, ¬ supported d → rejects d

/-- §7.1, the stated intent (not formalised by the spec): "the conformant consumer ... must reach
at least one of the final state of facts intended by the conformant producer". -/
def ReachesIntended {RS Rl Fm W Cs Hs : Type} (FR : RS → W → Cs → Hs → List (GAtom C) → Prop)
    (L : RuleLanguage Rl Fm W Cs Hs) (tr : RS → Rl) (R : RS) : Prop :=
  ∀ w c h, (∃ f, FR R w c h f) → ∃ f, L.final (tr R) c h w f

/-- Reproduces finding RIF-3 of the earlier audit on this model: a consumer whose language never
reaches a final state is semantics-preserving for every rule set, hence conformant, although it
violates the stated intent whenever the rule set has a final state. -/
theorem nonhalting_consumer_conforms {RS Rl Fm W Cs Hs : Type}
    (FR : RS → W → Cs → Hs → List (GAtom C) → Prop) (admitted : RS → Prop) (tr : RS → Rl)
    (m : Fm → List (GAtom C)) :
    let L : RuleLanguage Rl Fm W Cs Hs := ⟨fun _ _ _ _ _ => False⟩
    ConformantConsumer FR L admitted tr m ∧
      ∀ R w c h, (∃ f, FR R w c h f) → ¬ ReachesIntended FR L tr R := by
  refine ⟨fun _ _ _ _ _ _ h => h.elim, fun R w c h hf hr => ?_⟩
  obtain ⟨_, hf'⟩ := hr w c h hf
  exact hf'

/-! ### 7.3 Interoperability: RIF-Core serialisation -/

/-- §7.3 the conditions under which "a conformant RIF-PRD producer SHOULD use only valid
[RIF-Core] XML syntax": "the conflict resolution strategy is effectively equivalent to ...
rif:forwardChaining, no condition formula contains a negation, ... no rule ... has an action block
that contains an action variable declaration, and ... the action block contains only assert atomic
actions". -/
def Rule.coreCompatible : Rule C → Bool
  | .uncond a => blockOK a
  | .cond c a => !c.hasNot && blockOK a
  | .forallR _ ps r => !(Formula.hasNotL ps) && r.coreCompatible
where
  /-- No action variable declaration, only Assert actions. -/
  blockOK (a : ActionBlock C) : Bool :=
    a.decls.isEmpty && a.actions.all (fun x => match x with | .assert _ => true | _ => false)

/-- A RIF-Core style rule: Forall vars (head :- body), the head a conjunction of atomic formulas. -/
structure CoreRule (C : Type) where
  vars : List Var
  body : Option (Formula C)
  head : List (Atomic C)

/-- §7.3 step 2 "Remove nested rule variable declarations ... If the names of some variables
declared in r[1] are the same as the names of some variables declared in r[2], the former names must
be changed prior to the transform", and step 3 "Remove patterns ... the formula that represents the
condition in r[2] should be replaced by the conjunction of that formula and the formula that
represents the pattern" (unconditional blocks become conditional with the pattern as condition).
Clashing outer names are renamed to fresh variables above `n`. -/
def coreify (n : Nat) : Rule C → List Var × List (Formula C) × Option (Formula C) × ActionBlock C
  | .uncond a => ([], [], none, a)
  | .cond c a => ([], [], some c, a)
  | .forallR vs ps r =>
      let (vs', ps', c, a) := coreify (n + vs.length) r
      -- rename the outer variables that clash with inner declarations (fresh names n, n+1, ...)
      let ren := (List.range vs.length).zip vs |>.map fun p =>
        if vs'.contains p.2 then (p.2, n + p.1) else (p.2, p.2)
      let ps1 := ps.map fun p => ren.foldl (fun f xy => f.rename xy.1 xy.2) p
      (ren.map Prod.snd ++ vs', ps1 ++ ps', c, a)

/-- §7.3 step 4 "Convert action blocks. The action block, in each rule, should be replaced by a
conjunction, and, inside the conjunction, each assert action should be replaced by its target
atomic formula", together with steps 2–3 and step 1 (dropping the behavior, i.e. strategy and
priority, which only exists in the XML). `none` if the rule is not core-compatible. Renaming an
outer variable (step 2) is applied to the outer patterns only: inside r[2] the clashing name refers
to the inner declaration. -/
def Rule.toCore (r : Rule C) : Option (CoreRule C) :=
  if r.coreCompatible then
    let (vs, ps, c, a) := coreify (r.vars.length + maxVarRule r + 1) r
    let body : Option (Formula C) := match c, ps with
      | none, [] => none
      | none, ps => some (.and ps)
      | some c, [] => some c
      | some c, ps => some (.and (c :: ps))
    some ⟨vs, body, a.actions.filterMap fun x => match x with | .assert φ => some φ | _ => none⟩
  else none
where
  /-- A bound on the variable names used in a rule (for fresh names). -/
  maxVarRule : Rule C → Nat
    | .uncond a => (actionsVars a.actions).foldl max 0
    | .cond c a => max (maxVar c) ((actionsVars a.actions).foldl max 0)
    | .forallR vs ps r => max (vs.foldl max 0) (max ((ps.map maxVar).foldl max 0) (maxVarRule r))

end Conf

end Owl2Verify.SemWeb.Full.RifPrd
