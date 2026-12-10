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

end RifFrag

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
  query that contains a merge of the triples" (merge = union; blank nodes apart). -/
def fromMerge (graphs : List Graph) : Graph := graphs.flatten

/-! ## §10 Property paths (informative): nodes of a graph -/

/-- Subjects and objects of a graph (the nodes over which a zero-length path
  with two unbound variables ranges in SPARQL 1.1 Query). -/
def Graph.nodes (G : Graph) : List Term := (G.flatMap fun t => [t.s, t.o]).eraseDups

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
