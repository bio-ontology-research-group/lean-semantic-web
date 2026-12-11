import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Regimes

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Rif

  SPARQL 1.1 Entailment Regimes, Section 8 (RIF Core Entailment), Section 9
  (Entailment Regimes and Data Sets, informative) and Section 10 (Property
  Paths, informative; only the node set used in its example).

  RIF Core, RIF-RDF combinations and RIF-Simple entailment are defined in other
  specifications (RIF Core, RIF RDF and OWL Compatibility): they are PARAMETERS
  (`RifBackground`).  For the examples, a small concrete fragment (Horn rules
  over frames, forward chaining with fuel) is given in `RifFrag`.
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-- `rif:usedWithProfile` (§8.4; namespace as in §8.4.2.2). -/
def rifUsedWithProfile : IRI := rifNS ++ "usedWithProfile"
/-- The Simple import profile `<http://www.w3.org/ns/entailment/Simple>` (§8.1 example, §8.4.2.2). -/
def simpleProfile : IRI := "http://www.w3.org/ns/entailment/Simple"

/-! ## §8.4.1 Semantics of rif:usedWithProfile -/

/-- Import directives of a RIF document: `Imports(Ri')` (a RIF document by IRI)
  and `Imports(G' Pi)` (an RDF graph with a profile). -/
inductive RifImport where
  | doc (r : IRI)
  | graph (G : Graph) (profile : IRI)
  deriving DecidableEq, Repr

/-- "Let G' be the graph obtained from G by removing all triples with predicate
  rif:usedWithProfile." -/
def removeUsedWithProfile (G : Graph) : Graph := G.filter fun t => t.p != .iri rifUsedWithProfile

/-- "Ri and Pi are the subjects/objects respectively of triples of form: Ri
  rif:usedWithProfile Pi ." (IRI subjects and objects.) -/
def usedWithProfilePairs (G : Graph) : List (IRI × IRI) :=
  G.filterMap fun t =>
    if t.p = .iri rifUsedWithProfile then
      match t.s, t.o with
      | .iri r, .iri p => some (r, p)
      | _, _ => none
    else none

/-- §8.4.1 "G is to be treated by a RIF-aware processor as the ruleset R:
  Document ( Imports(R1') ... Imports(Rn') Imports(G' P1) ... Imports(G' Pn) )". -/
def treatAsRuleset (G : Graph) : List RifImport :=
  (usedWithProfilePairs G).map (fun p => .doc p.1) ++
  (usedWithProfilePairs G).map (fun p => .graph (removeUsedWithProfile G) p.2)

/-! ## §8.1 The (Simple) RIF Core Entailment Regime -/

/-- PARAMETERS for the RIF regime.
  * `Doc`: RIF Core documents;  `deref`: "Ri' is the RIF document corresponding
    to an IRI Reference Ri" (§8.4.2: "this specification does not define how an
    RDF store refers to or stores the RIF document");
  * `safe`: RIF Core safety; `badImport`: "includes a binary Import statement
    with a profile other than Simple"; `importedGraphs`: RDF graphs imported by
    the document, with their profiles;
  * `entails R G H`: H is RIF-Simple entailed by the RIF-RDF combination (R, {G}). -/
structure RifBackground where
  Doc : Type
  deref : IRI → Option Doc
  safe : Doc → Prop
  badImport : Doc → Prop
  importedGraphs : Doc → List (Graph × IRI)
  entails : Doc → Graph → Graph → Prop

namespace RifBackground
variable (W : RifBackground)

/-- The RIF Core document referenced from G (subject of the first
  `rif:usedWithProfile` triple). -/
def referencedDoc (G : Graph) : Option W.Doc :=
  match usedWithProfilePairs G with
  | (r, _) :: _ => W.deref r
  | [] => none

/-- §8.1 Legal Graphs: "RDF graphs containing a triple with rif:usedWithProfile
  as predicate (see 8.4) and where the imported RIF document is safe and does not
  include a binary Import statement with a profile other than Simple. If the RIF
  document imports RDF graphs, they must also use the Simple profile". -/
def legalGraph (G : Graph) : Prop :=
  G.wellFormed = true ∧ usedWithProfilePairs G ≠ [] ∧
  ∃ R, W.referencedDoc G = some R ∧ W.safe R ∧ ¬ W.badImport R ∧
    ∀ p ∈ W.importedGraphs R, p.2 = simpleProfile

/-- §8.1 Query Answers: "Let G be the merge of the queried RDF graph (without
  the rif:usedWithProfile statement) along with any RDF graphs included in the
  referenced RIF Core document" (merge = union; blank nodes assumed apart). -/
def answerGraph (Gq : Graph) : Graph :=
  removeUsedWithProfile Gq ++
    ((W.referencedDoc Gq).map fun R => (W.importedGraphs R).flatMap Prod.fst).getD []

/-- §8.1 "A solution mapping μ is a solution for BGP from G under RIF-Simple
  entailment if dom(μ) = V(BGP) and there is an RDF instance mapping σ from
  B(BGP) to RDF-T such that dom(σ)=B(BGP) and the pattern instance mapping
  P=(μ, σ) is such that sk(P(BGP)) are ground, well-formed RDF triples that are
  RIF-Simple entailed by the RIF-RDF combination formed with the safe RIF Core
  document referenced from SG via the object of the rif:usedWithProfile
  statement."  The combination's graph is sk(SG) (§8 "the Skolemization of the
  merge of the scoping graph and any graphs imported").  No (C2). -/
def Qualifies (R : W.Doc) (sk : SkolemMap) (SG : Graph) (B : BGP) (μ : SolMap) (σ : InstMap) : Prop :=
  DomEq μ B.vars ∧ InstDomEq σ B.bnodes ∧
  ∃ G', InstGraph μ σ B G' ∧ (G'.sk sk).ground = true ∧ (G'.sk sk).wellFormed = true ∧
    W.entails R (SG.sk sk) (G'.sk sk)

def Solution (R : W.Doc) (sk : SkolemMap) (SG : Graph) (B : BGP) (μ : SolMap) : Prop :=
  ∃ σ, W.Qualifies R sk SG B μ σ

def Multiplicity (R : W.Doc) (sk : SkolemMap) (SG : Graph) (B : BGP) (μ : SolMap) (n : Nat) : Prop :=
  IsMaxCount (W.Qualifies R sk SG B μ) n

/-- §8.1 regime table.  `E` is the RDF-graph entailment relation of the regime
  for the document at hand (an `EntailmentRelation` supplied by the caller). -/
def regime (R : W.Doc) (E : EntailmentRelation) : EntailmentRegime where
  name := "(Simple) RIF Core Entailment Regime"
  iri := "http://www.w3.org/ns/entailment/RIF"
  legalGraph := W.legalGraph
  legalQuery := anyLegalQuery
  illegalHandling := standardIllegalHandling
  entailment := E
  inconsistency := noInconsistencyHandling
  solution := fun SG B μ => ∃ sk, IsSkolemization sk SG B ∧ W.Solution R sk SG B μ
  multiplicity := fun SG B μ n => ∃ sk, IsSkolemization sk SG B ∧ W.Multiplicity R sk SG B μ n

end RifBackground

/-! ## A concrete RIF Core fragment for the examples: Horn rules over frames -/

namespace RifFrag

/-- Terms in rules: constants or variables. -/
inductive RTerm where
  | const (t : Term)
  | var (v : String)
  deriving DecidableEq, Repr

/-- A frame atom `o[k -> v]` (membership `o # C` is the frame `o[rdf:type -> C]`). -/
structure Frame where
  obj : RTerm
  key : RTerm
  val : RTerm
  deriving DecidableEq, Repr

/-- A rule `Forall ... (head :- And(body))`; built-in atoms are recorded only by
  name (`builtins`) and are not evaluated (treated as true). -/
structure Rule where
  head : Frame
  body : List Frame
  builtins : List String := []
  deriving Repr

abbrev Subst := List (String × Term)

def RTerm.matchT (θ : Subst) (r : RTerm) (t : Term) : Option Subst :=
  match r with
  | .const c => if c = t then some θ else none
  | .var v => match θ.lookup v with
    | some u => if u = t then some θ else none
    | none => some ((v, t) :: θ)

def Frame.matchT (θ : Subst) (f : Frame) (t : Triple) : Option Subst :=
  (f.obj.matchT θ t.s).bind fun θ => (f.key.matchT θ t.p).bind fun θ => f.val.matchT θ t.o

/-- All substitutions extending θ that map every body frame into G. -/
def matchBody (G : Graph) : List Frame → Subst → List Subst
  | [], θ => [θ]
  | f :: fs, θ => (G.filterMap fun t => f.matchT θ t).flatMap fun θ' => matchBody G fs θ'

def RTerm.inst (θ : Subst) : RTerm → Option Term
  | .const c => some c
  | .var v => θ.lookup v

def Frame.inst (θ : Subst) (f : Frame) : Option Triple :=
  match f.obj.inst θ, f.key.inst θ, f.val.inst θ with
  | some s, some p, some o => some ⟨s, p, o⟩
  | _, _, _ => none

/-- One round of forward chaining. -/
def step (R : List Rule) (G : Graph) : Graph :=
  G ++ (R.flatMap fun r => (matchBody G r.body []).filterMap fun θ => r.head.inst θ).filter
    fun t => !G.contains t

/-- Forward chaining for `fuel` rounds (the least model of a safe, function-free
  Horn program over a finite graph is reached after finitely many rounds; the
  fuel bound is a modelling choice). -/
def closure (R : List Rule) : Nat → Graph → Graph
  | 0, G => G
  | n + 1, G => closure R n (step R G)

/-- Variables of a rule term / frame. -/
def RTerm.vars : RTerm → List String
  | .const _ => []
  | .var v => [v]
def Frame.vars (f : Frame) : List String := f.obj.vars ++ f.key.vars ++ f.val.vars

/-- Safety of a Horn rule without built-ins (RIF Core §6.2 for this fragment):
  every variable of the head occurs in a body atom. -/
def Rule.safe (r : Rule) : Bool := r.head.vars.all fun v => (r.body.flatMap Frame.vars).contains v

/-- Entailment by the least model of the combination: H is simply entailed by
  the forward-chaining closure of G after some number of rounds.  For positive,
  function-free, equality-free rules without built-ins this is the RIF-Simple
  entailment of [RIF RDF] restricted to the fragment (the standard
  least-Herbrand-model property; not proved here). -/
def leastModelEntails (R : List Rule) (G H : Graph) : Prop := ∃ n, simpleEntails (closure R n G) H

theorem mem_step_of_mem (R : List Rule) (G : Graph) (t : Triple) (h : t ∈ G) : t ∈ step R G :=
  List.mem_append_left _ h

/-- Once a round adds nothing, the closure stays put. -/
theorem closure_fix (R : List Rule) (G : Graph) (h : step R G = G) : ∀ n, closure R n G = G
  | 0 => rfl
  | n + 1 => by simp only [closure, h]; exact closure_fix R G h n

/-- Every triple of any round is in the closure after two rounds, if that is a fixpoint. -/
theorem closure_sub_two (R : List Rule) (G : Graph) (hfix : step R (closure R 2 G) = closure R 2 G) :
    ∀ n, ∀ t ∈ closure R n G, t ∈ closure R 2 G
  | 0, t, ht => mem_step_of_mem R _ t (mem_step_of_mem R _ t ht)
  | 1, t, ht => mem_step_of_mem R _ t ht
  | n + 2, t, ht => by
    have : closure R (n + 2) G = closure R n (closure R 2 G) := by
      show closure R n (step R (step R G)) = closure R n (closure R 2 G); rfl
    rw [this, closure_fix R _ hfix n] at ht; exact ht

end RifFrag

/-- The RIF regime parameters instantiated with the Horn fragment: documents
  are rule lists found by IRI in `docs` (§8.4.2: how Ri' is obtained is not
  defined by the document), safety is `Rule.safe` without built-ins, there are
  no imported graphs, and entailment is `leastModelEntails`. -/
def hornRifBackground (docs : List (IRI × List RifFrag.Rule)) : RifBackground where
  Doc := List RifFrag.Rule
  deref := fun r => docs.lookup r
  safe := fun R => R.all RifFrag.Rule.safe = true ∧ ∀ r ∈ R, r.builtins = []
  badImport := fun _ => False
  importedGraphs := fun _ => []
  entails := RifFrag.leastModelEntails

/-! ## Merge of graphs (RDF Semantics 2004 §0.3), used by §8.1 and §9

  "the merge of a set of RDF graphs is defined as follows. If the graphs in the
  set have no blank nodes in common, then the union of the graphs is a merge; if
  they do share blank nodes, then it is the union of a set of graphs that is
  obtained by replacing the graphs in the set by equivalent graphs that share no
  blank nodes." -/

/-- The union of the graphs `Gs`, the i-th (counted from `i`) renamed by `fs i`. -/
def renameAll (fs : Nat → BNode → BNode) : Nat → List Graph → Graph
  | _, [] => []
  | i, G :: Gs => G.rename (fs i) ++ renameAll fs (i + 1) Gs

/-- `M` is a merge of `Gs`: the union of copies renamed by injective maps with
  pairwise disjoint ranges. -/
def IsMerge (M : Graph) (Gs : List Graph) : Prop :=
  ∃ fs : Nat → BNode → BNode, (∀ i b c, fs i b = fs i c → b = c) ∧
    (∀ i j b c, i ≠ j → fs i b ≠ fs j c) ∧ Graph.SetEq M (renameAll fs 0 Gs)

/-- Blank node `b` of the i-th graph becomes `#…#.b` (i hashes). -/
def mergeTag (i : Nat) (b : BNode) : BNode := String.ofList (List.replicate i '#' ++ '.' :: b.toList)

theorem replicate_dot_inj : ∀ (i j : Nat) (l m : List Char),
    List.replicate i '#' ++ '.' :: l = List.replicate j '#' ++ '.' :: m → i = j ∧ l = m
  | 0, 0, l, m, h => by simp at h; exact ⟨rfl, h⟩
  | 0, j + 1, l, m, h => by simp [List.replicate_succ] at h
  | i + 1, 0, l, m, h => by simp [List.replicate_succ] at h
  | i + 1, j + 1, l, m, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    have := replicate_dot_inj i j l m h
    exact ⟨by omega, this.2⟩

theorem mergeTag_inj {i j : Nat} {b c : BNode} (h : mergeTag i b = mergeTag j c) : i = j ∧ b = c := by
  have h2 := congrArg String.toList h
  simp only [mergeTag, String.toList_ofList] at h2
  have := replicate_dot_inj i j _ _ h2
  exact ⟨this.1, String.toList_inj.mp this.2⟩

/-- A concrete merge: rename the blank nodes of the i-th graph with `mergeTag i`. -/
def mergeTagged (Gs : List Graph) : Graph := renameAll mergeTag 0 Gs

theorem mergeTagged_isMerge (Gs : List Graph) : IsMerge (mergeTagged Gs) Gs :=
  ⟨mergeTag, fun _ _ _ h => (mergeTag_inj h).2, fun _ _ _ _ hij h => hij (mergeTag_inj h).1,
    fun _ => Iff.rfl⟩

theorem Triple.rename_ground (f : BNode → BNode) (t : Triple) (h : t.ground = true) : t.rename f = t := by
  obtain ⟨s, p, o⟩ := t
  simp only [Triple.ground, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  cases s <;> cases p <;> cases o <;> simp_all [Triple.rename, Term.rename, Term.isBNode]

theorem Graph.rename_ground (f : BNode → BNode) : ∀ G : Graph, G.ground = true → G.rename f = G
  | [], _ => rfl
  | t :: G, h => by
    simp only [Graph.ground, List.all_cons, Bool.and_eq_true] at h
    simp only [Graph.rename, List.map_cons] at *
    rw [Triple.rename_ground f t h.1]
    have := Graph.rename_ground f G h.2
    simp only [Graph.rename] at this
    rw [this]

theorem renameAll_ground (fs : Nat → BNode → BNode) : ∀ i (Gs : List Graph), (∀ G ∈ Gs, G.ground = true) →
    renameAll fs i Gs = Gs.flatten
  | _, [], _ => rfl
  | i, G :: Gs, h => by
    simp only [renameAll, List.flatten_cons]
    rw [Graph.rename_ground _ G (h G (List.mem_cons_self ..)),
      renameAll_ground fs (i + 1) Gs (fun G' hG' => h G' (List.mem_cons_of_mem _ hG'))]

/-- For graphs without blank nodes, the union is a merge. -/
theorem union_isMerge_of_ground (Gs : List Graph) (h : ∀ G ∈ Gs, G.ground = true) :
    IsMerge Gs.flatten Gs := by
  obtain ⟨fs, h1, h2, h3⟩ := mergeTagged_isMerge Gs
  refine ⟨fs, h1, h2, ?_⟩
  rw [renameAll_ground fs 0 Gs h]; exact fun _ => Iff.rfl

/-- §8.1 "Let G be the merge of the queried RDF graph (without the
  rif:usedWithProfile statement) along with any RDF graphs included in the
  referenced RIF Core document": the merge in the sense of RDF Semantics.
  (`RifBackground.answerGraph` is the plain union, which is a merge when the
  graphs share no blank nodes, e.g. when they are ground.) -/
def RifBackground.IsAnswerGraph (W : RifBackground) (Gq G : Graph) : Prop :=
  IsMerge G (removeUsedWithProfile Gq ::
    ((W.referencedDoc Gq).map fun R => (W.importedGraphs R).map Prod.fst).getD [])

/-! ## §9 Entailment Regimes and Data Sets (informative) -/

/-- An RDF Dataset: "one graph, the default graph, which does not have a name,
  and zero or more named graphs, where each named graph is identified by an IRI." -/
structure Dataset where
  default : Graph
  named : List (IRI × Graph)

/-- `GRAPH ?g { BGP }` under a regime: "The entailed triples must, however, be
  E-entailed by the active graph and not by a merge of the triples in all
  graphs."  Solutions pair a named graph IRI with a solution over that graph alone. -/
def GraphVarSolution (sol : Graph → BGP → SolMap → Prop) (DS : Dataset) (B : BGP) (g : IRI) (μ : SolMap) : Prop :=
  ∃ G, (g, G) ∈ DS.named ∧ sol G B μ

/-- `FROM <a> FROM <b>`: "result in the creation of a fresh default graph for the
  query that contains a merge of the triples".  The union; a merge in the sense
  of RDF Semantics when the graphs share no blank nodes (`union_isMerge_of_ground`);
  `mergeTagged` is the general merge. -/
def fromMerge (graphs : List Graph) : Graph := graphs.flatten

/-! ## §10 Property paths (informative): nodes of a graph -/

/-- Subjects and objects of a graph (the nodes over which a zero-length path
  with two unbound variables ranges in SPARQL 1.1 Query). -/
def Graph.nodes (G : Graph) : List Term := (G.flatMap fun t => [t.s, t.o]).eraseDups

/-! ### Property path evaluation (SPARQL 1.1 Query §18.4/§18.5), as used in §10

  §10: "systems that employ an entailment regime can either reject queries with
  property path expressions that cannot be eliminated or employ the evaluation as
  defined in the evaluation semantics of the SPARQL 1.1 Query specification".
  The path forms of the §10 example: link, sequence, ZeroOrMorePath,
  OneOrMorePath; evaluation on the active graph (simple entailment), with both
  ends variables, as sets of pairs (ALP).  The transitive closure uses fuel
  |edges| + 1 (a longest simple path has at most |edges| edges). -/

inductive PathE where
  | link (p : IRI)
  | seq (a b : PathE)
  | zeroOrMore (a : PathE)
  | oneOrMore (a : PathE)
  deriving Repr

/-- Composition of two relations. -/
def relComp (r s : List (Term × Term)) : List (Term × Term) :=
  r.flatMap fun p => s.filterMap fun q => if p.2 = q.1 then some (p.1, q.2) else none

def tcAux (base : List (Term × Term)) : Nat → List (Term × Term) → List (Term × Term)
  | 0, acc => acc
  | n + 1, acc =>
    let new := ((relComp acc base).filter fun p => !acc.contains p).eraseDups
    if new.isEmpty then acc else tcAux base n (acc ++ new)

/-- Transitive closure (pairs connected by a path of length ≥ 1). -/
def transClosure (base : List (Term × Term)) : List (Term × Term) :=
  tcAux base (base.length + 1) base.eraseDups

/-- Evaluation of a path with both ends variables over the graph `G`. -/
def evalPath (G : Graph) : PathE → List (Term × Term)
  | .link p => (G.filterMap fun t => if t.p = .iri p then some (t.s, t.o) else none).eraseDups
  | .seq a b => (relComp (evalPath G a) (evalPath G b)).eraseDups
  | .oneOrMore a => transClosure (evalPath G a)
  | .zeroOrMore a => (G.nodes.map (fun n => (n, n)) ++ transClosure (evalPath G a)).eraseDups

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
