/-!
# SPARQL 1.1 Update: complete Lean translation

Specification: W3C Recommendation 21 March 2013, <https://www.w3.org/TR/sparql11-update/>
(saved copy: `semweb-audit-scratch/full/sparql-update/src/update.html`).  The update
grammar lives in SPARQL 1.1 Query, Section 19.8 (productions [29]-[51]) and Section 19.6
(blank node labels); it is translated here because Update's Appendix C only points to it.

Layout (document order):

* Section 2/4.1   Graph Store, abstract update operation
* Section 4.2     Dataset-UNION, Dataset-DIFF, `Dataset(QuadPattern, mu, DS, GS)`,
                  `Dataset(QuadPattern, P, DS, GS)`
* Section 4.3/4.4 the eleven formal operations
* Section 3, App. C  abstract syntax of the update language, well-formedness
* Section 4.5     Table 1 (`Tr`), Table 2 (`TrDataset`), WITH elimination, request = sequence
* Section 3       failure / SILENT / store-policy behaviour (`Policy`, `execOp`, `execRequest`)
* Validation      the document's worked examples (Examples 1-15) on a small evaluator

Parameters (not defined by this document): the evaluation function `eval'` of the WHERE
pattern (`Params.evalPrime`), the pattern constructors needed for WITH and for the
COPY/MOVE/ADD shortcuts, `graph(documentIRI)` (`Policy.loadDoc`), the choice of the dataset
for USING clauses (`Params.trDataset`, default given), and the store policy flags.
Modelling notes: IRIs, literals and blank-node labels are natural-number codes; an RDF graph
is a duplicate-free list of triples compared as a set (`GEq`); a Graph Store is a `Dataset`
whose named-graph IRIs are distinct (`Dataset.WF`).
-/

namespace Owl2Verify.SemWeb.Full.SparqlUpdate

/-! ## RDF terms, triples, graphs -/

/-- RDF terms (RDF Concepts, used in Section 4.1).  `fresh r o k b` is the blank node that
`sk_mu` (Section 4.2.3) or the standardising-apart of LOAD (Section 4.3.4) generates for
request `r`, operation `o`, solution number `k`, template label `b`; it is distinct from every
stored `bnode`, which realises "different from any blank nodes used in DS or in GS". -/
inductive Term where
  | iri (n : Nat)
  | bnode (n : Nat)
  | lit (n : Nat)
  | fresh (req op k label : Nat)
  deriving DecidableEq, Repr

/-- Blank node (either a stored label or a generated one). -/
def Term.isBlank : Term → Bool
  | .bnode _ => true
  | .fresh .. => true
  | _ => false

/-- IRI test. -/
def Term.isIri : Term → Bool
  | .iri _ => true
  | _ => false

/-- An RDF triple. -/
abbrev Triple := Term × Term × Term

/-- "valid RDF triples" (4.2.3): subject IRI or blank node, predicate IRI, object any term. -/
def Triple.valid (t : Triple) : Bool :=
  (t.1.isIri || t.1.isBlank) && t.2.1.isIri

/-- An RDF graph: a set of triples, represented as a list read as a set. -/
abbrev Graph := List Triple

/-- "union between graphs is defined as set-union of triples" (4.2.1). -/
def unionG (g h : Graph) : Graph := g ++ h.filter (fun t => decide (t ∉ g))

/-- "Gi minus G'j is defined as set-difference over the sets of triples" (4.2.2). -/
def diffG (g h : Graph) : Graph := g.filter (fun t => decide (t ∉ h))

/-- Graph equality as sets of triples. -/
def GEq (g h : Graph) : Prop := ∀ t, t ∈ g ↔ t ∈ h

/-- Decidable check for `GEq`. -/
def GEqB (g h : Graph) : Bool :=
  g.all (fun t => decide (t ∈ h)) && h.all (fun t => decide (t ∈ g))

theorem GEqB_sound {g h : Graph} (e : GEqB g h = true) : GEq g h := by
  unfold GEqB at e
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at e
  intro t
  exact ⟨e.1 t, e.2 t⟩

theorem mem_unionG {g h : Graph} {t : Triple} : t ∈ unionG g h ↔ t ∈ g ∨ t ∈ h := by
  unfold unionG
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (a | ⟨b, _⟩)
    · exact Or.inl a
    · exact Or.inr b
  · rintro (a | b)
    · exact Or.inl a
    · by_cases c : t ∈ g
      · exact Or.inl c
      · exact Or.inr ⟨b, c⟩

theorem mem_diffG {g h : Graph} {t : Triple} : t ∈ diffG g h ↔ t ∈ g ∧ t ∉ h := by
  unfold diffG
  simp only [List.mem_filter, decide_eq_true_eq]

/-! ## Section 4.1.1 Graph Store -/

/-- Lookup of the graph in the named slot with IRI `i`. -/
def lookupG : List (Nat × Graph) → Nat → Option Graph
  | [], _ => none
  | (j, g) :: r, i => if j = i then some g else lookupG r i

/-- Section 4.1.1 Definition: Graph Store.  "GS = {DG, (iri1, G1), ..., (irin, Gn) }": a default
graph `dg` in the unnamed slot and named slots `(iri_i, G_i)`.  An RDF Dataset has the same
shape ("The Graph Store can be viewed as a mutable RDF Dataset"), so one type serves both. -/
structure Dataset where
  dg : Graph
  named : List (Nat × Graph)
  deriving DecidableEq, Repr

/-- Section 4.1.1: a Graph Store is a `Dataset` (the mutable RDF Dataset view). -/
abbrev GraphStore := Dataset

/-- `graphNames(DS) = { iri_i | 1 <= i <= n }` (4.2.1). -/
def Dataset.graphNames (ds : Dataset) : List Nat := ds.named.map Prod.fst

/-- 4.1.1 "all IRIs are distinct, i.e., i≠j implies iri_i≠iri_j". -/
def Dataset.WF (ds : Dataset) : Prop := ds.graphNames.Nodup

/-- The graph in the slot named `i`, if any. -/
def Dataset.get? (ds : Dataset) (i : Nat) : Option Graph := lookupG ds.named i

/-- "{{}}": the empty dataset consisting only of an empty default graph (4.2.3). -/
def Dataset.empty : Dataset := ⟨[], []⟩

/-- Equality of datasets: equivalent default graphs and, for every name, both absent or both
present with equivalent graphs (graphs as sets, slots unordered). -/
def Dataset.Equiv (a b : Dataset) : Prop :=
  GEq a.dg b.dg ∧ ∀ i, match a.get? i, b.get? i with
    | none, none => True
    | some g, some h => GEq g h
    | _, _ => False

/-- Decidable check for `Dataset.Equiv`. -/
def Dataset.equivB (a b : Dataset) : Bool :=
  GEqB a.dg b.dg &&
  a.named.all (fun p => match lookupG b.named p.1 with | some h => GEqB p.2 h | none => false) &&
  b.named.all (fun p => match lookupG a.named p.1 with | some h => GEqB p.2 h | none => false)

/-! ## Section 4.2.1 Dataset-UNION, Section 4.2.2 Dataset-DIFF -/

/-- Section 4.2.1 Definition: Dataset-UNION.
`Dataset-UNION(DS, DS') = {DG union DG'} union {(iri, G) | iri in graphNames(DS) union graphNames(DS')}`
with `G` = `Gi` if only in `DS`, `G'j` if only in `DS'` (the Errata item errata-update-2 writes
`G'j` for the second bullet's `Gj`), and `Gi union G'j` if in both. -/
def unionDS (a b : Dataset) : Dataset :=
  { dg := unionG a.dg b.dg
    named :=
      a.named.map (fun p => (p.1, match lookupG b.named p.1 with
        | some g' => unionG p.2 g'
        | none => p.2)) ++
      b.named.filter (fun p => (lookupG a.named p.1).isNone) }

/-- Section 4.2.2 Definition: Dataset-DIFF.
`Dataset-DIFF(DS, DS') = {DG minus DG'} union {(iri, G) | iri in graphNames(DS)}` with `G` = `Gi`
if the name is not in `DS'`, `Gi minus G'j` if it is. -/
def diffDS (a b : Dataset) : Dataset :=
  { dg := diffG a.dg b.dg
    named := a.named.map (fun p => (p.1, match lookupG b.named p.1 with
      | some g' => diffG p.2 g'
      | none => p.2)) }

/-- Section 4.2.1 Note: `Dataset-UNION(X)` for `X = {DS1,...,DSn}` abbreviates
`Dataset-UNION(DS1, Dataset-UNION(DS2, ... , Dataset-UNION(DSn,{})...))`. -/
def unionAll : List Dataset → Dataset
  | [] => Dataset.empty
  | d :: r => unionDS d (unionAll r)

/-! ### Cheap structural facts about Dataset-UNION / Dataset-DIFF -/

theorem unionDS_dg_mem {a b : Dataset} {t : Triple} :
    t ∈ (unionDS a b).dg ↔ t ∈ a.dg ∨ t ∈ b.dg := mem_unionG

theorem diffDS_dg_mem {a b : Dataset} {t : Triple} :
    t ∈ (diffDS a b).dg ↔ t ∈ a.dg ∧ t ∉ b.dg := mem_diffG

theorem unionG_nil_right (g : Graph) : unionG g [] = g := by simp [unionG]

theorem diffG_nil_right (g : Graph) : diffG g [] = g := by simp [diffG]

theorem unionDS_empty_right (a : Dataset) : unionDS a Dataset.empty = a := by
  cases a with
  | mk dg named =>
    simp only [unionDS, Dataset.empty, unionG_nil_right, lookupG, List.filter_nil, List.append_nil]
    congr 1
    induction named with
    | nil => rfl
    | cons p r ih => simp [ih]

theorem diffDS_empty_right (a : Dataset) : diffDS a Dataset.empty = a := by
  cases a with
  | mk dg named =>
    simp only [diffDS, Dataset.empty, diffG_nil_right, lookupG]
    congr 1
    induction named with
    | nil => rfl
    | cons p r ih => simp [ih]

/-- Graph names of a union: those of `a`, then the new ones of `b`. -/
theorem unionDS_graphNames (a b : Dataset) :
    (unionDS a b).graphNames = a.graphNames ++ (b.named.filter (fun p => (lookupG a.named p.1).isNone)).map Prod.fst := by
  simp [unionDS, Dataset.graphNames, List.map_append, Function.comp_def]

theorem diffDS_graphNames (a b : Dataset) : (diffDS a b).graphNames = a.graphNames := by
  simp [diffDS, Dataset.graphNames, Function.comp_def]

theorem lookupG_isNone_iff (l : List (Nat × Graph)) (i : Nat) :
    (lookupG l i).isNone = true ↔ i ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [lookupG]
  | cons p r ih =>
    obtain ⟨j, g⟩ := p
    by_cases h : j = i
    · simp [lookupG, h]
    · simp [lookupG, h, ih, Ne.symm h]

/-- Dataset-UNION preserves distinctness of the graph names. -/
theorem unionDS_wf {a b : Dataset} (ha : a.WF) (hb : b.WF) : (unionDS a b).WF := by
  unfold Dataset.WF at *
  rw [unionDS_graphNames]
  rw [List.nodup_append]
  refine ⟨ha, ?_, ?_⟩
  · -- the filtered names of b are distinct
    have : (b.named.filter (fun p => (lookupG a.named p.1).isNone)).map Prod.fst =
        b.graphNames.filter (fun i => (lookupG a.named i).isNone) := by
      simp [Dataset.graphNames, List.filter_map, Function.comp_def]
    rw [this]
    exact hb.sublist (List.filter_sublist)
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_map, List.mem_filter] at hy
    obtain ⟨⟨j, g⟩, ⟨_, hj⟩, rfl⟩ := hy
    have := (lookupG_isNone_iff a.named j).1 hj
    exact this hx

theorem diffDS_wf {a b : Dataset} (ha : a.WF) : (diffDS a b).WF := by
  unfold Dataset.WF
  rw [diffDS_graphNames]; exact ha

/-! ## Section 4.2.3 templates, solution mappings, `Dataset(QuadPattern, mu, DS, GS)` -/

/-- `VarOrTerm` in a triple template (SPARQL 1.1 Query grammar [106]): a variable or an RDF term.
Blank nodes in a template are `term (bnode b)`. -/
inductive VT where
  | var (n : Nat)
  | term (t : Term)
  deriving DecidableEq, Repr

/-- A triple pattern of a `TriplesTemplate` (grammar [52]). -/
abbrev TP := VT × VT × VT

/-- `VarOrIri` (grammar [107]). -/
inductive VarOrIri where
  | var (n : Nat)
  | iri (n : Nat)
  deriving DecidableEq, Repr

/-- Section 4.2.3: the four shapes of a `QuadPattern`:
`'{}'`, `'{' TriplesTemplate? '}'`, `'GRAPH' VarOrIri '{' TriplesTemplate? '}'`,
`'{' QuadPattern1 QuadPattern2 '}'`.  (`QuadPattern` and `QuadData` of grammar [48], [49] both
use `Quads` [50]; `Quads` is read into this tree by `Quads.toPattern` below.) -/
inductive QuadPattern where
  | empty
  | triples (ts : List TP)
  | graph (g : VarOrIri) (ts : List TP)
  | seq (a b : QuadPattern)
  deriving DecidableEq, Repr

/-- Section 1.1.2 Terminology: "QuadData - A QuadPattern without variables." (The restriction is
the well-formedness predicate `QuadPattern.noVars`.) -/
abbrev QuadData := QuadPattern

/-- Grammar [50] `Quads ::= TriplesTemplate? ( QuadsNotTriples '.'? TriplesTemplate? )*`, as a list
of elements: a block of default-graph triples or a `GRAPH` block [51]. -/
inductive QuadElem where
  | triples (ts : List TP)
  | graph (g : VarOrIri) (ts : List TP)
  deriving DecidableEq, Repr

/-- Reading `Quads` into the tree of Section 4.2.3 (right-nested `'{' QuadPattern1 QuadPattern2 '}'`). -/
def Quads.toPattern : List QuadElem → QuadPattern
  | [] => .empty
  | .triples ts :: r => .seq (.triples ts) (Quads.toPattern r)
  | .graph g ts :: r => .seq (.graph g ts) (Quads.toPattern r)

/-- A solution mapping `mu` (SPARQL Query 18.1.9, solution mapping), as a finite association list
variable to RDF term; the first binding of a variable counts. -/
abbrev Mu := List (Nat × Term)

/-- `mu(v)`. -/
def lookupMu : Mu → Nat → Option Term
  | [], _ => none
  | (j, t) :: r, v => if j = v then some t else lookupMu r v

/-- `sk_mu` (4.2.3): "replacing any blank nodes occurring in the TriplesTemplate with a new,
unique blank node (unique to the current update request and to each mu and different from any
blank nodes used in DS or in GS)".  `ctx = (request, operation)`, `k` = number of the solution. -/
def skTerm (ctx : Nat × Nat) (k : Nat) : Term → Term
  | .bnode b => .fresh ctx.1 ctx.2 k b
  | t => t

/-- Substitution of the variables of a template position according to `mu`, after `sk_mu`;
`none` for an unbound variable. -/
def instVT (ctx : Nat × Nat) (k : Nat) (μ : Mu) : VT → Option Term
  | .var v => lookupMu μ v
  | .term t => some (skTerm ctx k t)

/-- "all valid RDF triples obtained from substituting the variables in sk_mu(TriplesTemplate)
according to mu": the triples whose variables are bound and which are valid RDF triples. -/
def instTP (ctx : Nat × Nat) (k : Nat) (μ : Mu) (tp : TP) : Option Triple :=
  match instVT ctx k μ tp.1, instVT ctx k μ tp.2.1, instVT ctx k μ tp.2.2 with
  | some s, some p, some o => if Triple.valid (s, p, o) then some (s, p, o) else none
  | _, _, _ => none

/-- "combining these triples into a single RDF graph by set union". -/
def instTemplate (ctx : Nat × Nat) (k : Nat) (μ : Mu) (ts : List TP) : Graph :=
  (ts.filterMap (instTP ctx k μ)).foldl (fun g t => unionG g [t]) []

/-- `mu(VarOrIri)` "yields a valid IRI". -/
def resolveVI (μ : Mu) : VarOrIri → Option Nat
  | .iri n => some n
  | .var v => match lookupMu μ v with
    | some (.iri n) => some n
    | _ => none

/-- Section 4.2.3 Definition: `Dataset(QuadPattern, mu, DS, GS)`, one clause per shape.
`DS` and `GS` are arguments of the definition but are not used by any clause. -/
def datasetQP (ctx : Nat × Nat) (k : Nat) (μ : Mu) (DS GS : Dataset) : QuadPattern → Dataset
  | .empty => Dataset.empty
  | .triples ts => ⟨instTemplate ctx k μ ts, []⟩
  | .graph g ts => match resolveVI μ g with
    | some i => ⟨[], [(i, instTemplate ctx k μ ts)]⟩
    | none => Dataset.empty
  | .seq a b => unionDS (datasetQP ctx k μ DS GS a) (datasetQP ctx k μ DS GS b)

/-! ## Section 4.2.4 `Dataset(QuadPattern, P, DS, GS)` -/

/-- Grammar [44] `UsingClause ::= 'USING' ( iri | 'NAMED' iri )`. -/
inductive UsingClause where
  | using (iri : Nat)
  | usingNamed (iri : Nat)
  deriving DecidableEq, Repr

/-- Parameters of the formal model that the document delegates (Section 4.2.4, 4.5).
`Pat` is the type of `GroupGraphPattern`s of SPARQL 1.1 Query.
* `evalPrime ds ag P`: `eval'(D(G), P)` of SPARQL Query 18.6 modified by Section 4.2.4 ("the
  scoping graph SG used for BGP matching is equal to the active graph, i.e., blank nodes from
  the active graph are preserved in solutions"); `ds` is the dataset, `ag` the active graph; the
  result is the solution sequence (duplicates kept).  The requirement on blank nodes is a
  property of the supplied function, not stated as a field.
* `bgp`, `graphP`, `joinP`: pattern constructors needed for WITH (4.5), for DELETE WHERE
  (QuadPattern used as pattern) and for the COPY/MOVE/ADD shortcuts (3.2.3-3.2.5).
* `patLabels`: blank node labels occurring in a pattern (for the label rule of Query 19.6).
* `trDataset`: Table 2, `TrDataset(GS, UsingClause*)`; the Note says how the dataset is obtained
  "is implementation dependent", so it is a parameter with a default (`defaultTrDataset`). -/
structure Params (Pat : Type) where
  evalPrime : Dataset → Graph → Pat → List Mu
  bgp : List TP → Pat
  graphP : VarOrIri → Pat → Pat
  joinP : Pat → Pat → Pat
  patLabels : Pat → List Nat
  trDataset : Dataset → List UsingClause → Dataset

/-- How the unique blank node of `sk_mu` is chosen for duplicate solutions.  Section 4.2.4 writes
`{ Dataset(QuadPattern, mu, DS, GS) | mu in eval'(DS(DG),P) }` and calls the argument of
Dataset-UNION "a set of datasets": `perSolution` reads the comprehension over the solution
*sequence* (CONSTRUCT-aligned; one blank node per sequence element), `perDistinctMapping` reads it
over the *set* of distinct mappings (equal mappings share their blank nodes). -/
inductive BnodeReading where
  | perSolution
  | perDistinctMapping
  deriving DecidableEq, Repr

/-- Index used as the `k` of `sk_mu` for the `i`-th element `μ` of the solution list. -/
def solutionTag (mode : BnodeReading) (sols : List Mu) (i : Nat) (μ : Mu) : Nat :=
  match mode with
  | .perSolution => i
  | .perDistinctMapping => sols.idxOf μ

/-- Section 4.2.4 Definition: `Dataset(QuadPattern, P, DS, GS) = Dataset-UNION({ Dataset(QuadPattern,
mu, DS, GS) | mu in eval'(DS(DG), P) })`. -/
def datasetP {Pat : Type} (E : Params Pat) (ctx : Nat × Nat) (mode : BnodeReading)
    (qp : QuadPattern) (P : Pat) (DS GS : Dataset) : Dataset :=
  let sols := E.evalPrime DS DS.dg P
  unionAll (sols.zipIdx.map (fun ⟨μ, i⟩ => datasetQP ctx (solutionTag mode sols i μ) μ DS GS qp))

/-! ## Section 4.3 Graph Update Operations -/

/-- Section 4.3.1 Definition: `OpInsertData(GS, QuadPattern) = Dataset-UNION(GS, Dataset(QuadPattern,{},GS,GS))`. -/
def opInsertData (ctx : Nat × Nat) (gs : GraphStore) (qp : QuadData) : GraphStore :=
  unionDS gs (datasetQP ctx 0 [] gs gs qp)

/-- Section 4.3.2 Definition: `OpDeleteData(GS, QuadPattern) = Dataset-DIFF(GS, Dataset(QuadPattern,{},GS,GS))`. -/
def opDeleteData (ctx : Nat × Nat) (gs : GraphStore) (qp : QuadData) : GraphStore :=
  diffDS gs (datasetQP ctx 0 [] gs gs qp)

/-- Section 4.3.3 Definition: `OpDeleteInsert(GS, DS, QuadPatternDEL, QuadPatternINS, P) =
Dataset-UNION(Dataset-DIFF(GS, Dataset(QuadPatternDEL,P,DS,GS)), Dataset(QuadPatternINS, P,DS,GS))`. -/
def opDeleteInsert {Pat : Type} (E : Params Pat) (ctx : Nat × Nat) (mode : BnodeReading)
    (gs ds : GraphStore) (del ins : QuadPattern) (P : Pat) : GraphStore :=
  unionDS (diffDS gs (datasetP E ctx mode del P ds gs)) (datasetP E ctx mode ins P ds gs)

/-- Renaming of the blank nodes of a retrieved graph so that they are disjoint from those in `GS`
("blank nodes present in the retrieved graph are supposed to be 'standardized apart'"). -/
def standardiseApart (ctx : Nat × Nat) (g : Graph) : Graph :=
  let r : Term → Term := fun | .bnode b => .fresh ctx.1 ctx.2 0 b | t => t
  g.map (fun t => (r t.1, r t.2.1, r t.2.2))

/-- Section 4.3.4 Definition: `OpLoad(GS, documentIRI) = Dataset-UNION(GS, { graph(documentIRI) })`
and `OpLoad(GS, documentIRI, iri) = Dataset-UNION(GS, { {}, (iri,graph(documentIRI)) })`.
`graphOf` is `graph(documentIRI)` (parameter: retrieval and parsing are out of scope). -/
def opLoad (ctx : Nat × Nat) (graphOf : Graph) (gs : GraphStore) : Option Nat → GraphStore
  | none => unionDS gs ⟨standardiseApart ctx graphOf, []⟩
  | some i => unionDS gs ⟨[], [(i, standardiseApart ctx graphOf)]⟩

/-- Section 4.3.5: `OpClear(GS, iri)` clearing one named graph: "GS if iri not in graphNames(GS);
otherwise (GS minus {(iri_j, G_j)}) union {(iri_j,{})}". -/
def opClear (gs : GraphStore) (i : Nat) : GraphStore :=
  match lookupG gs.named i with
  | none => gs
  | some _ => ⟨gs.dg, gs.named.map (fun p => if p.1 = i then (p.1, []) else p)⟩

/-- Section 4.3.5: `OpCleardef(GS) = {{}} union {(iri_i, G_i)}`. -/
def opCleardef (gs : GraphStore) : GraphStore := ⟨[], gs.named⟩

/-- Section 4.3.5: `OpClearnamed(GS) = {DG} union {(iri_i, {})}`. -/
def opClearnamed (gs : GraphStore) : GraphStore := ⟨gs.dg, gs.named.map (fun p => (p.1, []))⟩

/-- Section 4.3.5: `OpClearall(GS) = {{}} union {(iri_i, {})}`. -/
def opClearall (gs : GraphStore) : GraphStore := ⟨[], gs.named.map (fun p => (p.1, []))⟩

/-! ## Section 4.4 Graph Management Operations -/

/-- Section 4.4.1: `OpCreate(GS, iri) = GS union {(iri, {})}` if `iri` is not in graphNames(GS),
otherwise `GS`. -/
def opCreate (gs : GraphStore) (i : Nat) : GraphStore :=
  match lookupG gs.named i with
  | none => ⟨gs.dg, gs.named ++ [(i, [])]⟩
  | some _ => gs

/-- Section 4.4.2: `OpDrop(GS, iri)`: `GS` if `iri` not in graphNames(GS), otherwise
`{DG} union {(iri_i, G_i) | i ≠ j}`. -/
def opDrop (gs : GraphStore) (i : Nat) : GraphStore :=
  match lookupG gs.named i with
  | none => gs
  | some _ => ⟨gs.dg, gs.named.filter (fun p => p.1 ≠ i)⟩

/-- Section 4.4.2: `OpDropdef(GS) = OpCleardef(GS)`. -/
def opDropdef (gs : GraphStore) : GraphStore := opCleardef gs

/-- Section 4.4.2: `OpDropnamed(GS) = {DG}`. -/
def opDropnamed (gs : GraphStore) : GraphStore := ⟨gs.dg, []⟩

/-- Section 4.4.2: `OpDropall(GS) = {{}}`. -/
def opDropall (_gs : GraphStore) : GraphStore := ⟨[], []⟩

/-! ### Structural facts stated by, or immediate from, Section 4.3 / 4.4 -/

/-- 4.4.2 "OpDropdef(GS) = OpCleardef(GS)". -/
theorem opDropdef_eq_opCleardef (gs : GraphStore) : opDropdef gs = opCleardef gs := rfl

theorem opCleardef_wf {gs : GraphStore} (h : gs.WF) : (opCleardef gs).WF := h

theorem opClearnamed_wf {gs : GraphStore} (h : gs.WF) : (opClearnamed gs).WF := by
  unfold Dataset.WF Dataset.graphNames opClearnamed at *
  simpa [Function.comp_def] using h

theorem opClearall_wf {gs : GraphStore} (h : gs.WF) : (opClearall gs).WF := by
  unfold Dataset.WF Dataset.graphNames opClearall at *
  simpa [Function.comp_def] using h

theorem opDropnamed_wf (gs : GraphStore) : (opDropnamed gs).WF := by
  simp [opDropnamed, Dataset.WF, Dataset.graphNames]

theorem opDropall_wf (gs : GraphStore) : (opDropall gs).WF := by
  simp [opDropall, Dataset.WF, Dataset.graphNames]

theorem opDrop_wf {gs : GraphStore} (h : gs.WF) (i : Nat) : (opDrop gs i).WF := by
  unfold opDrop
  split
  · exact h
  · unfold Dataset.WF Dataset.graphNames at *
    have : (gs.named.filter (fun p => p.1 ≠ i)).map Prod.fst =
        (gs.named.map Prod.fst).filter (fun j => j ≠ i) := by
      simp [List.filter_map, Function.comp_def]
    simp only [this]
    exact h.sublist List.filter_sublist

theorem opClear_wf {gs : GraphStore} (h : gs.WF) (i : Nat) : (opClear gs i).WF := by
  unfold opClear
  split
  · exact h
  · unfold Dataset.WF Dataset.graphNames at *
    have : (gs.named.map (fun p => if p.1 = i then (p.1, ([] : Graph)) else p)).map Prod.fst =
        gs.named.map Prod.fst := by
      simp only [List.map_map]
      congr 1
      funext p
      by_cases e : p.1 = i <;> simp [e]
    simp only [this]
    exact h

theorem opCreate_wf {gs : GraphStore} (h : gs.WF) (i : Nat) : (opCreate gs i).WF := by
  unfold opCreate
  split
  · rename_i hn
    unfold Dataset.WF Dataset.graphNames at *
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro x hx y hy hxy
    simp at hy
    subst hy; subst hxy
    have := (lookupG_isNone_iff gs.named x).1 (by simp [hn])
    exact this hx
  · exact h

/-- OpCreate leaves an existing graph unchanged (4.4.1 "otherwise, OpCreate(GS, iri) = GS"). -/
theorem opCreate_existing {gs : GraphStore} {i : Nat} {g : Graph} (h : lookupG gs.named i = some g) :
    opCreate gs i = gs := by
  simp [opCreate, h]

/-- OpClear of an absent graph is the identity (4.3.5). -/
theorem opClear_absent {gs : GraphStore} {i : Nat} (h : lookupG gs.named i = none) :
    opClear gs i = gs := by
  simp [opClear, h]

/-- OpDrop of an absent graph is the identity (4.4.2). -/
theorem opDrop_absent {gs : GraphStore} {i : Nat} (h : lookupG gs.named i = none) :
    opDrop gs i = gs := by
  simp [opDrop, h]

/-- After OpClearall every graph is empty. -/
theorem opClearall_empty (gs : GraphStore) :
    (opClearall gs).dg = [] ∧ ∀ p ∈ (opClearall gs).named, p.2 = [] := by
  refine ⟨rfl, ?_⟩
  intro p hp
  simp only [opClearall, List.mem_map] at hp
  obtain ⟨q, _, rfl⟩ := hp
  rfl

/-- INSERT DATA contains the inserted default-graph triples (4.3.1, default graph part). -/
theorem opInsertData_dg_mem (ctx : Nat × Nat) (gs : GraphStore) (qp : QuadData) (t : Triple)
    (h : t ∈ gs.dg) : t ∈ (opInsertData ctx gs qp).dg :=
  mem_unionG.2 (Or.inl h)

/-- DELETE DATA removes exactly the instantiated default-graph triples from `dg` (4.3.2). -/
theorem opDeleteData_dg_mem (ctx : Nat × Nat) (gs : GraphStore) (qp : QuadData) (t : Triple) :
    t ∈ (opDeleteData ctx gs qp).dg ↔ t ∈ gs.dg ∧ t ∉ (datasetQP ctx 0 [] gs gs qp).dg :=
  mem_diffG

/-- DELETE/INSERT, default graph: deleted triples are removed, then inserted triples added
(4.3.3: "the deletes performed ... the inserts performed"). -/
theorem opDeleteInsert_dg_mem {Pat : Type} (E : Params Pat) (ctx : Nat × Nat) (mode : BnodeReading)
    (gs ds : GraphStore) (del ins : QuadPattern) (P : Pat) (t : Triple) :
    t ∈ (opDeleteInsert E ctx mode gs ds del ins P).dg ↔
      (t ∈ gs.dg ∧ t ∉ (datasetP E ctx mode del P ds gs).dg) ∨ t ∈ (datasetP E ctx mode ins P ds gs).dg := by
  unfold opDeleteInsert
  rw [unionDS_dg_mem, diffDS_dg_mem]

/-- With no solution of the WHERE pattern, `Dataset(QuadPattern, P, DS, GS)` is the empty dataset. -/
theorem datasetP_no_solutions {Pat : Type} (E : Params Pat) (ctx : Nat × Nat) (mode : BnodeReading)
    (qp : QuadPattern) (P : Pat) (DS GS : Dataset) (h : E.evalPrime DS DS.dg P = []) :
    datasetP E ctx mode qp P DS GS = Dataset.empty := by
  simp [datasetP, h, unionAll]

/-- DELETE/INSERT with no solutions leaves the store unchanged (the combination of 4.3.3 and the
empty-union/empty-difference identities). -/
theorem opDeleteInsert_no_solutions {Pat : Type} (E : Params Pat) (ctx : Nat × Nat) (mode : BnodeReading)
    (gs ds : GraphStore) (del ins : QuadPattern) (P : Pat) (h : E.evalPrime ds ds.dg P = []) :
    opDeleteInsert E ctx mode gs ds del ins P = gs := by
  unfold opDeleteInsert
  rw [datasetP_no_solutions E ctx mode del P ds gs h, datasetP_no_solutions E ctx mode ins P ds gs h,
    diffDS_empty_right, unionDS_empty_right]

/-- INSERT DATA of ground default-graph triples inserts exactly those triples (valid ones). -/
theorem opInsertData_triples_dg (ctx : Nat × Nat) (gs : GraphStore) (ts : List TP) (t : Triple) :
    t ∈ (opInsertData ctx gs (.triples ts)).dg ↔
      t ∈ gs.dg ∨ t ∈ instTemplate ctx 0 [] ts := by
  unfold opInsertData
  rw [unionDS_dg_mem]
  simp [datasetQP]

/-! ## Section 3 and Appendix C: abstract syntax of the update language

The grammar of SPARQL 1.1 Update is productions [29]-[51] of SPARQL 1.1 Query, Section 19.8
(Update's Appendix C points there).  Prologue (`BASE`, `PREFIX`) is expanded away: Section 4.5
"assumes that in all Update requests, any PREFIXes have been expanded".  `iri` is a natural-number
code of an absolute IRI.  Keywords that are only surface variants (the optional `GRAPH` before
an IRI in `GraphOrDefault`, `INSERT DATA` white space) are not represented. -/

/-- Grammar [45] `GraphOrDefault ::= 'DEFAULT' | 'GRAPH'? iri`. -/
inductive GraphOrDefault where
  | default
  | graph (iri : Nat)
  deriving DecidableEq, Repr

/-- Grammar [46] `GraphRef ::= 'GRAPH' iri` is the IRI itself; grammar [47]
`GraphRefAll ::= GraphRef | 'DEFAULT' | 'NAMED' | 'ALL'`. -/
inductive GraphRefAll where
  | graph (iri : Nat)
  | default
  | named
  | all
  deriving DecidableEq, Repr

/-- Grammar [41] `( DeleteClause InsertClause? | InsertClause )`: "The grammar does not permit both
DELETE and INSERT to be omitted in the same operation" (3.1.3), enforced by the type. -/
inductive ModifyClauses where
  | delOnly (del : QuadPattern)
  | delIns (del ins : QuadPattern)
  | insOnly (ins : QuadPattern)
  deriving DecidableEq, Repr

/-- Grammar [30] `Update1`: the eleven productions
`Load | Clear | Drop | Add | Move | Copy | Create | InsertData | DeleteData | DeleteWhere | Modify`
([31]-[43]).  `silent` is the optional `SILENT`; `Pat` is `GroupGraphPattern`. -/
inductive Update1 (Pat : Type) where
  /-- [31] `LOAD SILENT? iri ( INTO GraphRef )?` -/
  | load (silent : Bool) (src : Nat) (into : Option Nat)
  /-- [32] `CLEAR SILENT? GraphRefAll` -/
  | clear (silent : Bool) (g : GraphRefAll)
  /-- [33] `DROP SILENT? GraphRefAll` -/
  | drop (silent : Bool) (g : GraphRefAll)
  /-- [34] `CREATE SILENT? GraphRef` -/
  | create (silent : Bool) (g : Nat)
  /-- [35] `ADD SILENT? GraphOrDefault TO GraphOrDefault` -/
  | add (silent : Bool) (src dst : GraphOrDefault)
  /-- [36] `MOVE SILENT? GraphOrDefault TO GraphOrDefault` -/
  | move (silent : Bool) (src dst : GraphOrDefault)
  /-- [37] `COPY SILENT? GraphOrDefault TO GraphOrDefault` -/
  | copy (silent : Bool) (src dst : GraphOrDefault)
  /-- [38] `INSERT DATA QuadData` -/
  | insertData (qd : QuadData)
  /-- [39] `DELETE DATA QuadData` -/
  | deleteData (qd : QuadData)
  /-- [40] `DELETE WHERE QuadPattern` -/
  | deleteWhere (qp : QuadPattern)
  /-- [41] `( WITH iri )? ( DeleteClause InsertClause? | InsertClause ) UsingClause* WHERE GroupGraphPattern` -/
  | modify (with_ : Option Nat) (cl : ModifyClauses) (usings : List UsingClause) (where_ : Pat)
  deriving DecidableEq

/-- Grammar [29] `Update ::= Prologue ( Update1 ( ';' Update )? )?`: a request is a sequence of zero
or more operations (1.1.2 Terminology: "Request - A sequence of zero or more operations"). -/
abbrev UpdateRequest (Pat : Type) := List (Update1 Pat)

/-! ### Restrictions stated in prose (grammar notes, Query 19.6, Section 3) -/

/-- A triple template contains no variable. -/
def TP.noVars : TP → Bool
  | (.term _, .term _, .term _) => true
  | _ => false

/-- A triple template position is blank node syntax. -/
def VT.isBnode : VT → Bool
  | .term (.bnode _) => true
  | .term (.fresh ..) => true
  | _ => false

/-- A triple template contains no blank node syntax. -/
def TP.noBnodes (tp : TP) : Bool := !(tp.1.isBnode || tp.2.1.isBnode || tp.2.2.isBnode)

/-- "QuadData ... must not allow variables in the quad patterns" (grammar note; also in the
graph-name position). -/
def QuadPattern.noVars : QuadPattern → Bool
  | .empty => true
  | .triples ts => ts.all TP.noVars
  | .graph (.iri _) ts => ts.all TP.noVars
  | .graph (.var _) _ => false
  | .seq a b => a.noVars && b.noVars

/-- "Blank node syntax is not allowed in DELETE WHERE, the DeleteClause for DELETE, nor in
DELETE DATA" (grammar note; 3.1.2, 3.1.3). -/
def QuadPattern.noBnodes : QuadPattern → Bool
  | .empty => true
  | .triples ts => ts.all TP.noBnodes
  | .graph _ ts => ts.all TP.noBnodes
  | .seq a b => a.noBnodes && b.noBnodes

/-- Blank node labels in a list of triple templates. -/
def TP.labels (ts : List TP) : List Nat :=
  (ts.flatMap (fun tp => [tp.1, tp.2.1, tp.2.2])).filterMap (fun | .term (.bnode b) => some b | _ => none)

/-- Blank node labels occurring in a quad pattern (for the label scoping rule of Query 19.6). -/
def QuadPattern.bnodeLabels : QuadPattern → List Nat
  | .empty => []
  | .triples ts => TP.labels ts
  | .graph _ ts => TP.labels ts
  | .seq a b => a.bnodeLabels ++ b.bnodeLabels

/-- Per-operation grammar restrictions: variables in INSERT DATA / DELETE DATA, blank nodes in
DELETE DATA, DELETE WHERE and the DELETE clause (Query grammar notes, Update 3.1.1, 3.1.2, 3.1.3). -/
def Update1.WF {Pat : Type} : Update1 Pat → Bool
  | .insertData qd => qd.noVars
  | .deleteData qd => qd.noVars && qd.noBnodes
  | .deleteWhere qp => qp.noBnodes
  | .modify _ (.delOnly d) _ _ => d.noBnodes
  | .modify _ (.delIns d _) _ _ => d.noBnodes
  | _ => true

/-- Query 19.6: "The same blank node label can not be used in: two basic graph patterns in a
SPARQL Query; two WHERE clauses within a single SPARQL Update request; two INSERT DATA
operations within a single SPARQL Update request.  Note that the same blank node label can occur in
different QuadPattern clauses in a SPARQL Update request."  `E.patLabels` gives the labels of a
WHERE pattern (the pattern syntax is not defined here). -/
def labelsOK {Pat : Type} (E : Params Pat) (req : UpdateRequest Pat) : Prop :=
  (req.filterMap (fun | .insertData q => some q.bnodeLabels | _ => none)).Pairwise
      (fun a b => ∀ x ∈ a, x ∉ b) ∧
  (req.filterMap (fun | .modify _ _ _ w => some (E.patLabels w) | _ => none)).Pairwise
      (fun a b => ∀ x ∈ a, x ∉ b)

/-- A well-formed update request: per-operation restrictions and the label rule. -/
def requestWF {Pat : Type} (E : Params Pat) (req : UpdateRequest Pat) : Prop :=
  (∀ o ∈ req, o.WF = true) ∧ labelsOK E req

/-! ## Section 4.5 Mapping Update Requests to the Formal Model -/

/-- 4.5: "WITH clauses have been replaced by wrapping both the QuadPatterns in subsequent DELETE
and INSERT clauses ... into GRAPH patterns": default-graph triple blocks of a QuadPattern move into
`GRAPH <w>`; explicit GRAPH blocks are kept ("explicit GRAPH clauses override a WITH clause"). -/
def QuadPattern.wrapWith (w : Nat) : QuadPattern → QuadPattern
  | .empty => .empty
  | .triples ts => .graph (.iri w) ts
  | .graph g ts => .graph g ts
  | .seq a b => .seq (a.wrapWith w) (b.wrapWith w)

/-- A `QuadPattern` read as a pattern, for DELETE WHERE ("The QuadPattern is used both as a pattern
for matching against triples and graphs, and as the template for deletion", 3.1.3.3). -/
def quadToPat {Pat : Type} (E : Params Pat) : QuadPattern → Pat
  | .empty => E.bgp []
  | .triples ts => E.bgp ts
  | .graph g ts => E.graphP g (E.bgp ts)
  | .seq a b => E.joinP (quadToPat E a) (quadToPat E b)

/-- 4.5 WITH elimination on one `Modify`: returns `(QuadPatternDEL, QuadPatternINS, P)` where an
omitted clause is `{}` (the Table 1 rows use `{}`), the templates are wrapped in `GRAPH <w>`, and
"in the absence of USING and USING NAMED clauses" the pattern is wrapped into `GRAPH <w>` as well
(`graphP`).  With USING clauses present the WITH only affects the templates, as in 3.1.3
("the WITH clause will be ignored while evaluating the WHERE clause"). -/
def elimWith {Pat : Type} (E : Params Pat) (w : Option Nat) (cl : ModifyClauses)
    (usings : List UsingClause) (P : Pat) : QuadPattern × QuadPattern × Pat :=
  let di : QuadPattern × QuadPattern := match cl with
    | .delOnly d => (d, .empty)
    | .delIns d i => (d, i)
    | .insOnly i => (.empty, i)
  match w with
  | none => (di.1, di.2, P)
  | some g => (di.1.wrapWith g, di.2.wrapWith g, if usings.isEmpty then E.graphP (.iri g) P else P)

/-- Table 2 `TrDataset(GS, UsingClause*)`, default instance of the parameter: "the RDF Dataset DS
described by the UsingClauses, if non-empty; the RDF Dataset corresponding to the current state of
GS, otherwise".  Here the dataset is obtained by picking the named graphs from the store: the
default graph is the union of the `USING` graphs, the named graphs are the `USING NAMED` graphs
(Query 13.2 for FROM / FROM NAMED).  Implementation dependent per the Note below Table 2. -/
def defaultTrDataset (gs : Dataset) (us : List UsingClause) : Dataset :=
  if us.isEmpty then gs else
  { dg := (us.filterMap (fun | .using i => lookupG gs.named i | _ => none)).foldl unionG []
    named := (us.filterMap (fun | .usingNamed i => (lookupG gs.named i).map (fun g => (i, g)) | _ => none)).foldl
      (fun acc p => if (lookupG acc p.1).isSome then acc else acc ++ [p]) [] }

/-! ## Shortcut operations COPY, MOVE, ADD (Sections 3.2.3 - 3.2.5) -/

/-- The triple pattern `?s ?p ?o` (variables 0, 1, 2). -/
def spo : TP := (.var 0, .var 1, .var 2)

/-- Template `( GRAPH IRIref_to )? { ?s ?p ?o }`. -/
def GraphOrDefault.template : GraphOrDefault → QuadPattern
  | .default => .triples [spo]
  | .graph i => .graph (.iri i) [spo]

/-- Pattern `( GRAPH IRIref_from )? { ?s ?p ?o }`. -/
def GraphOrDefault.pattern {Pat : Type} (E : Params Pat) : GraphOrDefault → Pat
  | .default => E.bgp [spo]
  | .graph i => E.graphP (.iri i) (E.bgp [spo])

/-- `GraphOrDefault` as the argument of DROP. -/
def GraphOrDefault.toRef : GraphOrDefault → GraphRefAll
  | .default => .default
  | .graph i => .graph i

/-- 3.2.5: `ADD ... ` "is equivalent to: INSERT { ( GRAPH IRIref_to )? { ?s ?p ?o } } WHERE
{ ( GRAPH IRIref_from )? { ?s ?p ?o } }". -/
def expandAdd {Pat : Type} (E : Params Pat) (src dst : GraphOrDefault) : Update1 Pat :=
  .modify none (.insOnly dst.template) [] (src.pattern E)

/-- 3.2.3: `COPY` "is similar in operation to: DROP SILENT (GRAPH IRIref_to | DEFAULT); INSERT ..."
(except that copying a graph onto itself does nothing; see `execOp`). -/
def expandCopy {Pat : Type} (E : Params Pat) (src dst : GraphOrDefault) : List (Update1 Pat) :=
  [.drop true dst.toRef, expandAdd E src dst]

/-- 3.2.4: `MOVE` "is similar in operation to: DROP SILENT (GRAPH IRIref_to | DEFAULT); INSERT ...;
DROP ( GRAPH IRIref_from | DEFAULT)" (the last DROP is not SILENT in the text). -/
def expandMove {Pat : Type} (E : Params Pat) (src dst : GraphOrDefault) : List (Update1 Pat) :=
  expandCopy E src dst ++ [.drop false src.toRef]

/-- The expansion of `MOVE SILENT?` as `execOp` runs it: the final `DROP` carries the `SILENT` flag
of the `MOVE` itself ("If SILENT is present, the result of the operation will always be success",
3.2.4), so that `MOVE SILENT` and `COPY SILENT` treat a missing source alike (review of NSUE-4:
the earlier asymmetry, where `MOVE SILENT` of a missing source left the destination untouched
and `COPY SILENT` dropped it, was an artefact of wrapping a non-SILENT `DROP`).  For `silent =
false` this is `expandMove`. -/
def expandMoveS {Pat : Type} (E : Params Pat) (silent : Bool) (src dst : GraphOrDefault) :
    List (Update1 Pat) :=
  expandCopy E src dst ++ [.drop silent src.toRef]

theorem expandMoveS_false {Pat : Type} (E : Params Pat) (src dst : GraphOrDefault) :
    expandMoveS E false src dst = expandMove E src dst := rfl

/-! ## Section 3: store behaviour (failure, SILENT, graph creation) -/

/-- Behaviour the document leaves to "implementations" (Sections 2, 3.1 - 3.2.5); these are the
parameters of the executable semantics.
* `recordsEmpty`: whether the store "record[s] the existence of empty graphs" (3.1.5, 3.2.1, 3.2.2).
  When false, empty named graphs are dropped after every operation (notes in 4.3.5, 4.4.1).
* `canCreate`: an update service "over a fixed set of graphs" cannot create other graphs
  (3.1, 3.1.1, 3.1.3, 3.1.4); inserting into a disallowed new graph "MUST return with failure".
* `loadDoc`: `graph(documentIRI)` of 4.3.4, `none` when "no RDF data can be retrieved".
* `failOnMissingSource`: 3.2.3-3.2.5 "By default, the service MAY return failure if the input graph
  does not exist".
* `proseEmptyGraphRule`: apply the sentence "INSERT DATA { GRAPH <g> {} } does not create <g>"
  (3.1.1, 3.1.3) by dropping empty graphs that are new to the store from an insertion; false is the
  literal formal model, which creates the empty graph (see Observations).
* `bnodeReading`: see `BnodeReading`. -/
structure Policy where
  recordsEmpty : Bool
  canCreate : Nat → Bool
  loadDoc : Nat → Option Graph
  failOnMissingSource : Bool
  proseEmptyGraphRule : Bool
  bnodeReading : BnodeReading

/-- The policy that reads Section 4 literally and allows everything: records empty graphs, every
graph can be created, and the literal formal model for empty GRAPH blocks. -/
def Policy.formal (loadDoc : Nat → Option Graph := fun _ => none) : Policy :=
  { recordsEmpty := true, canCreate := fun _ => true, loadDoc := loadDoc,
    failOnMissingSource := false, proseEmptyGraphRule := false, bnodeReading := .perSolution }

/-- Stores that do not record empty graphs drop them after each operation. -/
def Dataset.dropEmptyNamed (ds : Dataset) : Dataset :=
  { ds with named := ds.named.filter (fun p => !p.2.isEmpty) }

/-- Post-processing of a store according to the policy. -/
def Policy.norm (P : Policy) (ds : Dataset) : Dataset :=
  if P.recordsEmpty then ds else ds.dropEmptyNamed

/-- Result of an operation: "Operations all result either in success or failure" (3). -/
inductive Outcome where
  | ok (gs : GraphStore)
  | failure
  deriving DecidableEq, Repr

/-- SILENT: "in case the keyword SILENT is present, however, the operation will still return
success" (3.1.4; same wording in 3.1.5, 3.2.1-3.2.5); the store is left as it was before the
operation (the text leaves it unspecified for LOAD). -/
def Outcome.silently (silent : Bool) (before : GraphStore) : Outcome → Outcome
  | .ok g => .ok g
  | .failure => if silent then .ok before else .failure

/-- Remove from an insertion the empty graphs that are new to `gs` (`proseEmptyGraphRule`). -/
def pruneEmptyNew (gs ins : Dataset) : Dataset :=
  { ins with named := ins.named.filter (fun p => !(p.2.isEmpty && (lookupG gs.named p.1).isNone)) }

/-- "MUST return with failure if it fails to [create the graph] for any reason" (3.1): the insertion
names a graph that is new to the store and cannot be created. -/
def createsDisallowed (P : Policy) (gs ins : Dataset) : Bool :=
  ins.named.any (fun p => (lookupG gs.named p.1).isNone && !P.canCreate p.1)

/-- Insert a dataset into the store under the policy (INSERT DATA, INSERT part of DELETE/INSERT,
LOAD): `Dataset-UNION(GS, ins)` unless creation is not allowed. -/
def insertWith (P : Policy) (gs ins : Dataset) : Outcome :=
  let ins' := if P.proseEmptyGraphRule then pruneEmptyNew gs ins else ins
  if createsDisallowed P gs ins' then .failure else .ok (P.norm (unionDS gs ins'))

/-- Does a named graph slot exist? -/
def Dataset.hasGraph (gs : Dataset) (i : Nat) : Bool := (lookupG gs.named i).isSome

/-- The source of COPY/MOVE/ADD exists (the default graph "always exists", 3.2). -/
def GraphOrDefault.exists (gs : Dataset) : GraphOrDefault → Bool
  | .default => true
  | .graph i => gs.hasGraph i

/-- Operations other than COPY, MOVE and ADD: Table 1 of Section 4.5 together with the failure
behaviour of Section 3.  `ctx = (request number, operation index)` feeds `sk_mu`. -/
def execCore {Pat : Type} (E : Params Pat) (P : Policy) (ctx : Nat × Nat) (gs : GraphStore) :
    Update1 Pat → Outcome
  | .insertData qd => insertWith P gs (datasetQP ctx 0 [] gs gs qd)
  | .deleteData qd => .ok (P.norm (opDeleteData ctx gs qd))
  | .deleteWhere qp =>
      -- Table 1: OpDeleteInsert(GS, GS, QuadPattern, {}, QuadPattern)
      let p := quadToPat E qp
      .ok (P.norm (diffDS gs (datasetP E ctx P.bnodeReading qp p gs gs)))
  | .modify w cl us pat =>
      let t := elimWith E w cl us pat
      let ds := E.trDataset gs us
      let delDS := datasetP E ctx P.bnodeReading t.1 t.2.2 ds gs
      let insDS := datasetP E ctx P.bnodeReading t.2.1 t.2.2 ds gs
      let ins' := if P.proseEmptyGraphRule then pruneEmptyNew gs insDS else insDS
      if createsDisallowed P gs ins' then .failure
      else .ok (P.norm (unionDS (diffDS gs delDS) ins'))
  | .load silent src into =>
      match P.loadDoc src with
      | none => Outcome.silently silent gs .failure
      | some doc =>
          let ds : Dataset := match into with
            | none => ⟨standardiseApart ctx doc, []⟩
            | some i => ⟨[], [(i, standardiseApart ctx doc)]⟩
          Outcome.silently silent gs (insertWith P gs ds)
  | .clear silent g =>
      match g with
      | .graph i =>
          if P.recordsEmpty && !gs.hasGraph i then Outcome.silently silent gs .failure
          else .ok (P.norm (opClear gs i))
      | .default => .ok (P.norm (opCleardef gs))
      | .named => .ok (P.norm (opClearnamed gs))
      | .all => .ok (P.norm (opClearall gs))
  | .drop silent g =>
      match g with
      | .graph i =>
          if P.recordsEmpty && !gs.hasGraph i then Outcome.silently silent gs .failure
          else .ok (P.norm (opDrop gs i))
      | .default => .ok (P.norm (opDropdef gs))
      | .named => .ok (P.norm (opDropnamed gs))
      | .all => .ok (P.norm (opDropall gs))
  | .create silent i =>
      if P.recordsEmpty && (gs.hasGraph i || !P.canCreate i) then Outcome.silently silent gs .failure
      else .ok (P.norm (opCreate gs i))
  | .add .. => .ok gs   -- handled by `execOp` (shortcut)
  | .move .. => .ok gs  -- handled by `execOp` (shortcut)
  | .copy .. => .ok gs  -- handled by `execOp` (shortcut)

/-- Run a list of core operations in sequence (a failure aborts). -/
def execCoreList {Pat : Type} (E : Params Pat) (P : Policy) (ctx : Nat × Nat) :
    GraphStore → List (Update1 Pat) → Outcome
  | gs, [] => .ok gs
  | gs, o :: r => match execCore E P ctx gs o with
    | .ok g => execCoreList E P ctx g r
    | .failure => .failure

/-- One update operation: Table 1 for the eight core forms; ADD, MOVE, COPY "are understood as
shortcuts" and run as their expansions (MOVE through `expandMoveS`).  COPY/MOVE of a graph onto
itself performs no operation (3.2.3, 3.2.4); a missing source graph fails when
`failOnMissingSource` is set; with SILENT any failure leaves the store unchanged and succeeds. -/
def execOp {Pat : Type} (E : Params Pat) (P : Policy) (ctx : Nat × Nat) (gs : GraphStore) :
    Update1 Pat → Outcome
  | .add silent src dst =>
      if P.failOnMissingSource && !src.exists gs then Outcome.silently silent gs .failure
      else Outcome.silently silent gs (execCoreList E P ctx gs [expandAdd E src dst])
  | .copy silent src dst =>
      if P.failOnMissingSource && !src.exists gs then Outcome.silently silent gs .failure
      else if src = dst then .ok gs
      else Outcome.silently silent gs (execCoreList E P ctx gs (expandCopy E src dst))
  | .move silent src dst =>
      if P.failOnMissingSource && !src.exists gs then Outcome.silently silent gs .failure
      else if src = dst then .ok gs
      else Outcome.silently silent gs (execCoreList E P ctx gs (expandMoveS E silent src dst))
  | o => execCore E P ctx gs o

/-- Section 4.5 Table 1, first row, `Tr(GS, R1 ; R2) = Tr(Tr(GS, R1), R2)`, with the abort rule of
Section 3 ("a result of failure from any operation MUST abort the sequence of operations, causing
the subsequent operations to be ignored").  `i` is the index of the first operation of the list
within the request. -/
def execFrom {Pat : Type} (E : Params Pat) (P : Policy) (req : Nat) :
    Nat → GraphStore → UpdateRequest Pat → Outcome
  | _, gs, [] => .ok gs
  | i, gs, o :: r => match execOp E P (req, i) gs o with
    | .ok g => execFrom E P req (i + 1) g r
    | .failure => .failure

/-- A whole request `Tr(GS, R)` starting at operation number 0. -/
def execRequest {Pat : Type} (E : Params Pat) (P : Policy) (req : Nat) (gs : GraphStore)
    (r : UpdateRequest Pat) : Outcome :=
  execFrom E P req 0 gs r

/-- Atomic treatment of a request (2.2 "Each request SHOULD be treated atomically ... either no
effect or a complete effect"; 4.1.2 "the result is either GS' or GS (in case of error)"). -/
def applyAtomic {Pat : Type} (E : Params Pat) (P : Policy) (req : Nat) (gs : GraphStore)
    (r : UpdateRequest Pat) : GraphStore :=
  match execRequest E P req gs r with
  | .ok g => g
  | .failure => gs

/-- Non-atomic treatment: the store after the longest successful prefix, and the index of the
failing operation if any (3: "A failure result MAY be accompanied by extra information, indicating
that some portion of the operations in the request were successful"). -/
def runPrefix {Pat : Type} (E : Params Pat) (P : Policy) (req : Nat) :
    Nat → GraphStore → UpdateRequest Pat → GraphStore × Option Nat
  | _, gs, [] => (gs, none)
  | i, gs, o :: r => match execOp E P (req, i) gs o with
    | .ok g => runPrefix E P req (i + 1) g r
    | .failure => (gs, some i)

/-- The empty request is the identity (Update ::= Prologue with no operation). -/
theorem execRequest_nil {Pat : Type} (E : Params Pat) (P : Policy) (req : Nat) (gs : GraphStore) :
    execRequest E P req gs [] = .ok gs := rfl

/-- Request-as-sequence: `Tr(GS, R1 ; R2) = Tr(Tr(GS,R1), R2)` (Table 1, first row, with the
operation numbering continued). -/
theorem execFrom_append {Pat : Type} (E : Params Pat) (P : Policy) (req : Nat)
    (a b : UpdateRequest Pat) : ∀ (i : Nat) (gs : GraphStore),
    execFrom E P req i gs (a ++ b) =
      match execFrom E P req i gs a with
      | .ok g => execFrom E P req (i + a.length) g b
      | .failure => .failure := by
  induction a with
  | nil => intro i gs; simp [execFrom]
  | cons o r ih =>
    intro i gs
    simp only [List.cons_append, execFrom, List.length_cons]
    cases execOp E P (req, i) gs o with
    | failure => rfl
    | ok g =>
      simp only
      rw [ih]
      have : i + 1 + r.length = i + (r.length + 1) := by omega
      rw [this]

/-- A failing operation aborts the request: later operations are ignored (Section 3). -/
theorem execFrom_abort {Pat : Type} (E : Params Pat) (P : Policy) (req i : Nat) (gs : GraphStore)
    (o : Update1 Pat) (r : UpdateRequest Pat) (h : execOp E P (req, i) gs o = .failure) :
    execFrom E P req i gs (o :: r) = .failure := by
  simp [execFrom, h]

/-- The atomic result is the original store or the final store (4.1.2). -/
theorem applyAtomic_cases {Pat : Type} (E : Params Pat) (P : Policy) (req : Nat) (gs : GraphStore)
    (r : UpdateRequest Pat) :
    applyAtomic E P req gs r = gs ∨ execRequest E P req gs r = .ok (applyAtomic E P req gs r) := by
  unfold applyAtomic
  cases h : execRequest E P req gs r with
  | ok g => exact Or.inr rfl
  | failure => exact Or.inl rfl

/-- Under the literal formal policy, INSERT DATA is exactly `OpInsertData` (Table 1 row 2). -/
theorem execOp_insertData_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph)
    (ctx : Nat × Nat) (gs : GraphStore) (qd : QuadData) :
    execOp E (Policy.formal ld) ctx gs (.insertData qd) = .ok (opInsertData ctx gs qd) := by
  simp [execOp, execCore, insertWith, Policy.formal, createsDisallowed, Policy.norm, opInsertData]

/-- Under the literal formal policy, DELETE DATA is exactly `OpDeleteData` (Table 1 row 3). -/
theorem execOp_deleteData_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph)
    (ctx : Nat × Nat) (gs : GraphStore) (qd : QuadData) :
    execOp E (Policy.formal ld) ctx gs (.deleteData qd) = .ok (opDeleteData ctx gs qd) := by
  simp [execOp, execCore, Policy.formal, Policy.norm]

/-- Under the literal formal policy, DROP DEFAULT is CLEAR DEFAULT (3.2.2: "DROP DEFAULT is
equivalent to CLEAR DEFAULT"). -/
theorem execOp_dropDefault_eq_clearDefault {Pat : Type} (E : Params Pat) (P : Policy) (ctx : Nat × Nat)
    (gs : GraphStore) (s1 s2 : Bool) :
    execOp E P ctx gs (.drop s1 .default) = execOp E P ctx gs (.clear s2 .default) := rfl

end Owl2Verify.SemWeb.Full.SparqlUpdate
