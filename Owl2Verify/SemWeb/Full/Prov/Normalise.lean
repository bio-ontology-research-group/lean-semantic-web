import Owl2Verify.SemWeb.Full.Prov.ConstraintsRules
import Owl2Verify.SemWeb.Full.Prov.Dm
/-!
  Owl2Verify.SemWeb.Full.Prov.Normalise

  PROV-CONSTRAINTS §2.4 (applying and checking rules), §6 (application of uniqueness and key
  constraints by unification and merging; checking of ordering, typing and impossibility
  constraints), §7.1 (normal form, validity, equivalence of instances), §7.2 (bundles and
  documents), Appendix A (weak acyclicity), and the bridge from PROV-DM descriptions to
  PROV-CONSTRAINTS statements.

  Modelling notes:
  * The normalisation loop of §7.1 is executed with explicit fuel (number of rounds, and a
    separate bound on uniqueness/key merging steps per round).  Running out of fuel is a third
    outcome, distinct from success and failure; no theorem depends on a fuel value being
    sufficient except the concrete examples, where it is checked.
  * Step 2 ("Apply all inferences") is executed sequentially: inferences in document order,
    each inference over the matches found at its start, a conclusion being added only if it does
    not already hold in the current instance.  The order of rules is a parameter
    (`Rules.inferences`), so other orders can be run (see the examples on order dependence).
  * The ordering check builds the precedes/strictly-precedes graph over terms and looks for a
    cycle through a strict edge, by reachability with fuel bounded by the number of edges.
-/

namespace Owl2Verify.SemWeb.Full.Prov.Constraints

/-- The full rule set used by normalisation and validation. -/
structure Rules (C : Type) where
  inferences : List (Inference C)
  uniqueness : List (Uniqueness C)
  keys : List Key
  orderings : List (Ordering C)
  typings : List (Typing C)
  typeImpossibilities : List (Impossibility C)
  impossibilities : List (Impossibility C)

/-- The rules of PROV-CONSTRAINTS (Inferences 5-21, Constraints 22-56), document order. -/
def provRules {C} (K : ProvConsts C) : Rules C :=
  { inferences := inferences K, uniqueness := uniqueness, keys := keys,
    orderings := orderings, typings := typing50 K, typeImpossibilities := typeImpossibilities,
    impossibilities := impossibilities }

section Norm
variable {C : Type} [DecidableEq C]

/-! ## §2.4 / §5 applying an inference -/

/-- Add statements not yet present. -/
def addNew (I : Instance C) (new : Instance C) : Instance C :=
  new.foldl (fun J s => if J.contains s then J else J ++ [s]) I

/-- §5 "Applying an inference to an instance means that if all of the provenance statements
matching hyp1... hypk can be found in the instance, then we check whether the conclusion
concl1 ... concln is satisfied for some values of existential variables. If so, application of
the inference has no effect on the instance. If not, then a copy the conclusion should be added
to the instance, after generating fresh identifiers a1,...,am for the existential variables."
All matches found at the start are processed in turn against the growing instance. -/
def applyInference (r : Inference C) (I : Instance C) : Instance C :=
  (matchAll I r.hyps Env.empty).foldl (fun J env =>
    if concludesB J r.concl env then J
    else addNew J (instAtoms env J.fresh r.concl).1) I

/-- §7.1 step 2 "Apply all inferences to I1 by adding the conclusion of each inference whose
hypotheses are satisfied and whose entire conclusion does not already hold". -/
def applyInferences (rs : List (Inference C)) (I : Instance C) : Instance C :=
  rs.foldl (fun J r => applyInference r J) I

/-- An inference is applicable: some match whose conclusion does not hold. -/
def inferenceApplicable (I : Instance C) (r : Inference C) : Bool :=
  (matchAll I r.hyps Env.empty).any (fun env => !concludesB I r.concl env)

/-! ## §6.1 applying uniqueness and key constraints -/

/-- Outcome of one attempted constraint application. -/
inductive Step (C : Type) where
  | none
  | changed (I : Instance C)
  | fail
deriving Repr

/-- The equated term pairs of a uniqueness constraint under a match. -/
def eqPairs (u : Uniqueness C) (env : Env C) : List (Term C × Term C) :=
  u.eqs.filterMap (fun (p, q) => match evalTerm env p, evalTerm env q with
    | some t, some t' => some (t, t')
    | _, _ => none)

/-- §6.1 "Such a constraint is enforced as follows: Suppose PROV instance I contains all of the
hypotheses ... Attempt to unify all of the equated terms in the conclusion ... If unification
fails, then the constraint is unsatisfiable, so application of the constraint to I fails ... If
unification succeeds with a substitution S, then S is applied to the instance I, yielding result
S(I)."  Only matches whose equated terms are not already equal are applications. -/
def uniquenessStep (u : Uniqueness C) (I : Instance C) : Step C :=
  match (matchAll I u.hyps Env.empty).find? (fun env => (eqPairs u env).any (fun (t, t') => t != t')) with
  | none => .none
  | some env =>
    let ps := eqPairs u env
    match unifyList (ps.map (·.1)) (ps.map (·.2)) [] with
    | some S => .changed (I.subst S)
    | none => .fail

/-- Two different statements of relation `k.rel` with equal key fields. -/
def keyPair (k : Key) (I : Instance C) : Option (Stmt C × Stmt C) :=
  let rs := I.filter (fun s => s.rel == k.rel)
  rs.findSome? (fun s1 => (rs.find? (fun s2 => s1 != s2 && s1.args[k.keyPos]? == s2.args[k.keyPos]?)).map
    (fun s2 => (s1, s2)))

/-- §6.1 key constraint enforcement: "Suppose r(a0; a1,...an,attrs1) and r(b0; b1,...bn,attrs2)
hold in PROV instance I, where the key fields ak = bk are equal.  Attempt to unify all of the
corresponding parameters a0 = b0 and ... and an = bn.  If unification fails, then the constraint
is unsatisfiable ... If unification succeeds with substitution S, then we remove r(a0;
a1,...an,attrs1) and r(b0; b1,...bn,attrs2) from I, obtaining instance I', and return instance
{r(S(a0); S(a1),...S(an),attrs1 ∪ attrs2)} ∪ S(I')." -/
def keyStep (k : Key) (I : Instance C) : Step C :=
  match keyPair k I with
  | none => .none
  | some (s1, s2) =>
    match unifyList s1.args s2.args [] with
    | none => .fail
    | some S =>
      let I' := I.filter (fun t => t != s1 && t != s2)
      let merged : Stmt C := ⟨s1.rel, s1.args.map (Term.subst S), dedup (s1.attrs ++ s2.attrs)⟩
      .changed (dedup (merged :: Instance.subst S I'))

/-- First applicable uniqueness or key constraint (uniqueness constraints first, then keys). -/
def firstConstraintStep (us : List (Uniqueness C)) (ks : List Key) (I : Instance C) : Step C :=
  let rec goU : List (Uniqueness C) → Step C
    | [] => goK ks
    | u :: us' => match uniquenessStep u I with
      | .none => goU us'
      | r => r
  goU us
where
  goK : List Key → Step C
    | [] => .none
    | k :: ks' => match keyStep k I with
      | .none => goK ks'
      | r => r

/-- Result of normalisation. -/
inductive NormResult (C : Type) where
  | ok (I : Instance C)
  | fail
  | outOfFuel
deriving Repr

/-- §7.1 step 3 "Apply all uniqueness constraints to I2 by unifying terms or merging statements
and applying the resulting substitution to the instance, yielding an instance I3. If some
uniqueness constraint cannot be applied, then normalization fails."  Repeated until none
applies (fuel = maximal number of merge/unification steps). -/
def applyConstraints (us : List (Uniqueness C)) (ks : List Key) : Nat → Instance C → NormResult C
  | 0, _ => .outOfFuel
  | n + 1, I => match firstConstraintStep us ks I with
    | .none => .ok I
    | .fail => .fail
    | .changed I' => applyConstraints us ks n I'

/-- No inference, uniqueness constraint or key constraint can be applied (§7.1 step 4 test). -/
def isNormalB (R : Rules C) (I : Instance C) : Bool :=
  !(R.inferences.any (inferenceApplicable I)) &&
  (match firstConstraintStep R.uniqueness R.keys I with
   | .none => true
   | _ => false)

/-- §7.1 normal form, steps 2-5 (step 1, the definitions, is `expandInstance`, applied once at
the start because "the inferences and constraints never introduce new defined statements",
Appendix A).  "If no definitions, inferences, or uniqueness constraints can be applied to
instance I3, then I3 is the normal form of I.  Otherwise, the normal form of I is the same as the
normal form of I3."  Fuel: `rounds` iterations, each with at most `merges` merge steps. -/
def normaliseRounds (R : Rules C) (merges : Nat) : Nat → Instance C → NormResult C
  | 0, I => if isNormalB R I then .ok I else .outOfFuel
  | n + 1, I =>
    if isNormalB R I then .ok I
    else match applyConstraints R.uniqueness R.keys merges (applyInferences R.inferences I) with
      | .ok I3 => normaliseRounds R merges n I3
      | .fail => .fail
      | .outOfFuel => .outOfFuel

/-- Normal form of a compact (PROV-N level) instance: Definitions 1-4, then the loop. -/
def normalise (R : Rules C) (rounds merges : Nat) (I : List (SurfaceStmt C)) : NormResult C :=
  normaliseRounds R merges rounds (expandInstance I)

/-- Soundness of the normaliser: what it returns is normal (no inference, uniqueness or key
constraint applies). -/
theorem normaliseRounds_normal (R : Rules C) (m n : Nat) (I J : Instance C)
    (h : normaliseRounds R m n I = .ok J) : isNormalB R J = true := by
  induction n generalizing I with
  | zero =>
    simp only [normaliseRounds] at h
    split at h
    · cases h; assumption
    · cases h
  | succ n ih =>
    simp only [normaliseRounds] at h
    split at h
    · cases h; assumption
    · split at h
      · exact ih _ h
      · cases h
      · cases h

/-! ## §6.2 ordering constraints: the precedes graph -/

/-- An edge `(t, ord, t')`: t precedes / strictly precedes t'. -/
abbrev Edge (C : Type) := Term C × Order × Term C

/-- §2.4 "An ordering constraint ... can be applied by searching for occurrences of A1 ∧ ... ∧
Ap and for each such match adding the atomic formula precedes(t,t') to the instance, and
similarly for strictly-precedes constraints." -/
def orderingEdges (os : List (Ordering C)) (I : Instance C) : List (Edge C) :=
  dedup (os.flatMap (fun o => (matchAll I o.hyps Env.empty).filterMap (fun env =>
    match evalTerm env o.lhs, evalTerm env o.rhs with
    | some t, some t' => some (t, o.ord, t')
    | _, _ => none)))

/-- Successors in the graph. -/
def succs (E : List (Edge C)) (u : Term C) : List (Term C) :=
  E.filterMap (fun (a, _, b) => if a = u then some b else none)

/-- Nodes reachable from the frontier (reflexively), with fuel. -/
def reachFrom (E : List (Edge C)) : Nat → List (Term C) → List (Term C) → List (Term C)
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | n + 1, x :: xs, vis =>
    if vis.contains x then reachFrom E n xs vis else reachFrom E n (xs ++ succs E x) (x :: vis)

/-- Fuel for reachability: every step pops a frontier element; at most `|E| + 1` pushes. -/
def reachFuel (E : List (Edge C)) : Nat := 2 * E.length + 2

def reaches (E : List (Edge C)) (u v : Term C) : Bool :=
  (reachFrom E (reachFuel E) [u] []).contains v

/-- §6.2 "check that there is no cycle containing a strictly precedes edge"; §7.1 step "Determine
whether there is a cycle in G that contains a 'strictly precedes' edge." -/
def strictCycleB (E : List (Edge C)) : Bool :=
  E.any (fun (u, o, v) => o == .strictlyPrecedes && reaches E v u)

/-! ## §6.3 typing, §6.4 impossibility -/

/-- §2.4 "For typing constraints, we check by constructing a function typeOf(id) mapping
identifiers to sets of possible types. We start with a function mapping each identifier to the
empty set ... adding 'type' to typeOf(id) for each conclusion".  As a list of pairs. -/
def typeOfTable (ts : List (Typing C)) (I : Instance C) : List (Term C × PType) :=
  dedup (ts.flatMap (fun t => (matchAll I t.hyps Env.empty).flatMap (fun env =>
    t.concl.filterMap (fun (p, ty) => (evalTerm env p).map (fun x => (x, ty))))))

/-- Match the typeOf hypotheses of an impossibility constraint against the table. -/
def matchTypes (tbl : List (Term C × PType)) : List (PTerm C × PType) → Env C → List (Env C)
  | [], env => [env]
  | (p, ty) :: rest, env =>
    (tbl.filterMap (fun (x, ty') => if ty' = ty then matchTerm env p x else none)).flatMap
      (fun env' => matchTypes tbl rest env')

/-- §6.4 "Checking an impossibility constraint on instance I means checking whether there is any
way of matching the pattern hyp1, ..., hypn. If there is, then checking the constraint on I
fails". -/
def violates (I : Instance C) (tbl : List (Term C × PType)) (c : Impossibility C) : Bool :=
  !((matchAll I c.hyps Env.empty).flatMap (fun env => matchTypes tbl c.typeHyps env)).isEmpty

/-! ## §7.1 validity -/

/-- Outcome of validation, naming the step of §7.1 at which an instance is rejected. -/
inductive Validity (C : Type) where
  | valid (nf : Instance C)
  | normalisationFails
  | orderingCycle
  | typeDisjointness
  | impossible
  | outOfFuel
deriving Repr

/-- §7.1 validity algorithm: "Normalize the instance I, obtaining normal form I'. If
normalization fails, then I is not valid.  Apply all event ordering constraints to I' to build a
graph G ...  Determine whether there is a cycle in G that contains a 'strictly precedes' edge.
If so, then I is not valid.  Apply the type constraints to determine whether there are any
violations of disjointness. If so, then I is not valid.  Check that none of the impossibility
constraints are violated. If any are violated, then I is not valid. Otherwise, I is valid." -/
def validateInstance (R : Rules C) (rounds merges : Nat) (I : Instance C) : Validity C :=
  match normaliseRounds R merges rounds I with
  | .fail => .normalisationFails
  | .outOfFuel => .outOfFuel
  | .ok nf =>
    if strictCycleB (orderingEdges R.orderings nf) then .orderingCycle
    else
      let tbl := typeOfTable R.typings nf
      if R.typeImpossibilities.any (violates nf tbl) then .typeDisjointness
      else if R.impossibilities.any (violates nf tbl) then .impossible
      else .valid nf

/-- Validity of a compact instance (definitions applied first). -/
def validate (R : Rules C) (rounds merges : Nat) (I : List (SurfaceStmt C)) : Validity C :=
  validateInstance R rounds merges (expandInstance I)

def Validity.isValid : Validity C → Bool
  | .valid _ => true
  | _ => false

def Validity.isInvalid : Validity C → Bool
  | .valid _ | .outOfFuel => false
  | _ => true

/-- "A PROV instance is valid if its normal form exists and all of the validity constraints
succeed on the normal form" (relative to the rule order of `R`; see the coverage notes on
order dependence). -/
def Valid (R : Rules C) (I : Instance C) : Prop :=
  ∃ n m, (validateInstance R n m I).isValid = true

/-- An instance is invalid when the procedure rejects it for some fuel. -/
def Invalid (R : Rules C) (I : Instance C) : Prop :=
  ∃ n m, (validateInstance R n m I).isInvalid = true

/-! ## §7.1 equivalence -/

/-- §7.1 "Two valid PROV instances are equivalent if they have isomorphic normal forms";
"If both are invalid, then equivalence can be implemented in any way provided it is reflexive,
symmetric, and transitive" (choice: §2.4's "each invalid instance is equivalent only to itself",
i.e. same set of statements); "If one instance is valid and the other is invalid, then the two
instances are not equivalent."  `none` = out of fuel. -/
def equivalentB (R : Rules C) (rounds merges : Nat) (I J : Instance C) : Option Bool :=
  match validateInstance R rounds merges I, validateInstance R rounds merges J with
  | .valid nI, .valid nJ => some (isoB nI nJ)
  | .outOfFuel, _ => none
  | _, .outOfFuel => none
  | .valid _, _ => some false
  | _, .valid _ => some false
  | _, _ => some (I.sameSet J)

/-- The specification's equivalence, parameterised by the relation chosen on invalid
instances (any equivalence relation is allowed). -/
def Equivalent (R : Rules C) (eqInvalid : Instance C → Instance C → Prop) (I J : Instance C) :
    Prop :=
  (∃ n m nI nJ, validateInstance R n m I = .valid nI ∧ validateInstance R n m J = .valid nJ ∧
     Isomorphic nI nJ) ∨
  (Invalid R I ∧ Invalid R J ∧ eqInvalid I J)

/-! ## §7.2 bundles and documents -/

/-- §7.2 "We model a general PROV document, containing n named bundles b1...bn, as a tuple
(I0,[b1=I1,...,bn=In])". -/
structure PDocument (C : Type) where
  toplevel : Instance C
  bundles : List (C × Instance C)

/-- §7.2 "The normal form of a PROV document (I0,[b1=I1,...,[bn=In]) is
(I'0,[b1=I'1,...,bn=I'n]) where I'i is the normal form of Ii". -/
def normaliseDoc (R : Rules C) (rounds merges : Nat) (D : PDocument C) :
    NormResult C × List (C × NormResult C) :=
  (normaliseRounds R merges rounds D.toplevel,
   D.bundles.map (fun (b, I) => (b, normaliseRounds R merges rounds I)))

/-- §7.2 "A PROV document is valid if each of the bundles I0, ..., In are valid and none of the
bundle identifiers bi are repeated." -/
def validDocB (R : Rules C) (rounds merges : Nat) (D : PDocument C) : Bool :=
  (validateInstance R rounds merges D.toplevel).isValid &&
  D.bundles.all (fun (_, I) => (validateInstance R rounds merges I).isValid) &&
  Dm.allDistinct (D.bundles.map (·.1))

/-- Remove the first bundle of `l` with name `b` whose instance is equivalent to `I`. -/
def takeMatch (R : Rules C) (rounds merges : Nat) (b : C) (I : Instance C) :
    List (C × Instance C) → Option (List (C × Instance C))
  | [] => none
  | (b', I') :: rest =>
    if b = b' && equivalentB R rounds merges I I' == some true then some rest
    else (takeMatch R rounds merges b I rest).map (fun r => (b', I') :: r)

def matchBundles (R : Rules C) (rounds merges : Nat) :
    List (C × Instance C) → List (C × Instance C) → Bool
  | [], [] => true
  | (b, I) :: rest, l => match takeMatch R rounds merges b I l with
    | some l' => matchBundles R rounds merges rest l'
    | none => false
  | _, _ => false

/-- §7.2 "Two (valid) PROV documents (I0,[b1=I1,...,bn=In]) and (I'0,[b1'=I'1,...,b'm=I'm]) are
equivalent if I0 is equivalent to I'0 and n = m and there exists a permutation P : {1..n} ->
{1..n} such that for each i, bi = b'P(i) and Ii is equivalent to I'P(i)."  Greedy matching,
exact when bundle names are distinct (as in valid documents). -/
def equivalentDocB (R : Rules C) (rounds merges : Nat) (D E : PDocument C) : Bool :=
  equivalentB R rounds merges D.toplevel E.toplevel == some true &&
  D.bundles.length == E.bundles.length && matchBundles R rounds merges D.bundles E.bundles

/-- Pointwise relation of two lists. -/
def Forall2 {α β} (P : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => P a b ∧ Forall2 P as bs
  | _, _ => False

/-- §7.2 document equivalence as a proposition (permutation of the bundle list). -/
def DocEquivalent (R : Rules C) (eqInvalid : Instance C → Instance C → Prop)
    (D E : PDocument C) : Prop :=
  Equivalent R eqInvalid D.toplevel E.toplevel ∧ D.bundles.length = E.bundles.length ∧
  ∃ l, List.Perm l E.bundles ∧
    Forall2 (fun x y => x.1 = y.1 ∧ Equivalent R eqInvalid x.2 y.2) D.bundles l

/-! ## Appendix A: weak acyclicity -/

/-- A position `r.i` of the dependency graph. -/
abbrev Pos := Rel × Nat

/-- Positions at which variable `x` occurs in a list of atoms. -/
def occurrences (as : List (Atom C)) (x : Nat) : List Pos :=
  as.flatMap (fun a => ((List.range a.args.length).zip a.args).filterMap (fun (i, p) =>
    if p.vars.contains x then some (a.rel, i) else none))

/-- Appendix A dependency graph of one rule φ ⇒ ∃ȳ. ψ: "For every x that occurs in ψ, and for
every occurrence of x in φ in position r.i: For every occurrence of x in position s.j, add an
edge from r.i to s.j ... In addition, for every existentially quantified variable y and for
every occurrence of y in ψ in position t.k, add a special edge from r.i to t.k".  `true` marks
special edges. -/
def depEdges (r : Inference C) : List (Pos × Bool × Pos) :=
  let hv := dedup (r.hyps.flatMap Atom.vars)
  let cv := dedup (r.concl.flatMap Atom.vars)
  let ex := cv.filter (fun y => !hv.contains y)
  (cv.filter hv.contains).flatMap (fun x => (occurrences r.hyps x).flatMap (fun p =>
    (occurrences r.concl x).map (fun q => (p, false, q)) ++
    ex.flatMap (fun y => (occurrences r.concl y).map (fun q => (p, true, q)))))

def posSuccs (E : List (Pos × Bool × Pos)) (u : Pos) : List Pos :=
  E.filterMap (fun (a, _, b) => if a = u then some b else none)

def posReachFrom (E : List (Pos × Bool × Pos)) : Nat → List Pos → List Pos → List Pos
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | n + 1, x :: xs, vis =>
    if vis.contains x then posReachFrom E n xs vis else posReachFrom E n (xs ++ posSuccs E x) (x :: vis)

/-- "Weak acyclicity means that there is no cycle involving a special edge in the resulting
graph." -/
def weaklyAcyclicB (rs : List (Inference C)) : Bool :=
  let E := dedup (rs.flatMap depEdges)
  !(E.any (fun (u, sp, v) => sp && (posReachFrom E (2 * E.length + 2) [v] []).contains u))

end Norm

/-! ## Bridge: PROV-DM descriptions as PROV-CONSTRAINTS statements -/

namespace Bridge
open Dm

/-- Constants of the bridged instance: identifiers (qualified names), values, and times. -/
inductive DmConst where
  | qname (q : QualifiedName)
  | value (v : Value)
  | time (t : Time)
deriving DecidableEq, Repr

/-- The constants used by the rules. -/
def dmK : ProvConsts DmConst :=
  ⟨.qname (qn "prov" "type"), .value (Value.qname (qn "prov" "Revision")),
   .value (Value.qname (qn "prov" "EmptyCollection"))⟩

def idT (q : QualifiedName) : Term DmConst := .const (.qname q)
def optT (q : Option QualifiedName) : Term DmConst := match q with
  | some q => .const (.qname q)
  | none => .ph
def timeT (t : Option Time) : Term DmConst := match t with
  | some t => .lit (.time t)
  | none => .ph
def attrsT (as : Dm.Attrs) : Constraints.Attrs DmConst := as.map (fun (a, v) => (.qname a, .value v))
def optId (q : Option QualifiedName) : Option (Term DmConst) := q.map idT

/-- PROV-DM description ↦ compact PROV-CONSTRAINTS statement (absent optional fields become the
placeholder `-`, an absent identifier is "omitted"; Definitions 1-4 then expand them). -/
def toSurface : Dm.Statement → SurfaceStmt DmConst
  | .entity x => ⟨.entity, none, [idT x.id], some (attrsT x.attributes)⟩
  | .activity x => ⟨.activity, none, [idT x.id, timeT x.startTime, timeT x.endTime],
      some (attrsT x.attributes)⟩
  | .agent x => ⟨.agent, none, [idT x.id], some (attrsT x.attributes)⟩
  | .generation x => ⟨.wasGeneratedBy, optId x.id, [idT x.entity, optT x.activity, timeT x.time],
      some (attrsT x.attributes)⟩
  | .usage x => ⟨.used, optId x.id, [idT x.activity, optT x.entity, timeT x.time],
      some (attrsT x.attributes)⟩
  | .communication x => ⟨.wasInformedBy, optId x.id, [idT x.informed, idT x.informant],
      some (attrsT x.attributes)⟩
  | .start x => ⟨.wasStartedBy, optId x.id, [idT x.activity, optT x.trigger, optT x.starter,
      timeT x.time], some (attrsT x.attributes)⟩
  | .end x => ⟨.wasEndedBy, optId x.id, [idT x.activity, optT x.trigger, optT x.ender,
      timeT x.time], some (attrsT x.attributes)⟩
  | .invalidation x => ⟨.wasInvalidatedBy, optId x.id, [idT x.entity, optT x.activity,
      timeT x.time], some (attrsT x.attributes)⟩
  | .derivation x => ⟨.wasDerivedFrom, optId x.id, [idT x.generatedEntity, idT x.usedEntity,
      optT x.activity, optT x.generation, optT x.usage], some (attrsT x.attributes)⟩
  | .attribution x => ⟨.wasAttributedTo, optId x.id, [idT x.entity, idT x.agent],
      some (attrsT x.attributes)⟩
  | .association x => ⟨.wasAssociatedWith, optId x.id, [idT x.activity, optT x.agent,
      optT x.plan], some (attrsT x.attributes)⟩
  | .delegation x => ⟨.actedOnBehalfOf, optId x.id, [idT x.delegate, idT x.responsible,
      optT x.activity], some (attrsT x.attributes)⟩
  | .influence x => ⟨.wasInfluencedBy, optId x.id, [idT x.influencee, idT x.influencer],
      some (attrsT x.attributes)⟩
  | .specialization x => ⟨.specializationOf, none, [idT x.specificEntity, idT x.generalEntity], none⟩
  | .alternate x => ⟨.alternateOf, none, [idT x.alternate1, idT x.alternate2], none⟩
  | .membership x => ⟨.hadMember, none, [idT x.collection, idT x.entity], none⟩

/-- §7 "Implementations should expand namespace prefixes and perform any appropriate reasoning
about co-reference of identifiers, and rewrite the instance ... before doing validation":
the co-reference rewriting is the parameter `canon`. -/
def canonSurface (canon : DmConst → DmConst) (s : SurfaceStmt DmConst) : SurfaceStmt DmConst :=
  let ct : Term DmConst → Term DmConst := fun t => match t with
    | .const c => .const (canon c)
    | .lit c => .lit (canon c)
    | t => t
  { s with id := s.id.map ct, args := s.args.map ct,
           attrs := s.attrs.map (·.map (fun (a, v) => (canon a, canon v))) }

/-- A PROV-DM document as a PROV-CONSTRAINTS document of expanded instances. -/
def toPDocument (canon : DmConst → DmConst) (d : Dm.Document) : PDocument DmConst :=
  { toplevel := expandInstance (d.statements.map (fun s => canonSurface canon (toSurface s))),
    bundles := d.bundles.map (fun b => (canon (.qname b.id),
      expandInstance (b.descriptions.map (fun s => canonSurface canon (toSurface s))))) }

end Bridge

end Owl2Verify.SemWeb.Full.Prov.Constraints
