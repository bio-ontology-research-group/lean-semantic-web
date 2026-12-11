import Owl2Verify.SemWeb.Full.SparqlUpdate.Model
import Owl2Verify.SemWeb.Full.SparqlUpdate.Syntax

/-!
# SPARQL 1.1 Update: validation

The worked examples of the specification (Examples 1-15 and the example of Section 4.2.4), checks of
every formal operation, failure behaviour, blank node handling, and the observations of the coverage
file stated as Lean theorems.  Contains a small WHERE-pattern evaluator that is an instance of the
parameter `eval'` and is not part of the specification.
-/

namespace Owl2Verify.SemWeb.Full.SparqlUpdate

/-! ## A small WHERE-pattern evaluator (an instance of the parameter `eval'`)

NOT part of the specification: SPARQL 1.1 Query's `eval` is delegated to the Query document.  This
is a minimal instance, enough to run the examples of Section 3: BGP (variables and ground terms;
blank-node syntax inside a WHERE pattern is not supported, stored blank nodes are matched as
ordinary terms, which is the `eval'` requirement of 4.2.4), group (join), OPTIONAL, UNION, GRAPH
with an IRI or a variable, and a FILTER with three conditions.  Solution sequences keep duplicates. -/

/-- Filter conditions of the small evaluator. -/
inductive FCond where
  | isBlank (v : Nat)
  | ltConst (v n : Nat)
  | gtConst (v n : Nat)
  deriving DecidableEq, Repr

/-- Patterns of the small evaluator. -/
inductive SPat where
  | bgp (tps : List TP)
  | join (a b : SPat)
  | opt (a b : SPat)
  | union (a b : SPat)
  | graph (g : VarOrIri) (p : SPat)
  | filter (c : FCond) (p : SPat)
  deriving DecidableEq, Repr

/-- Blank node syntax in a WHERE pattern acts as a variable (SPARQL Query 4.1.4, "Blank nodes in
Graph Patterns"): the label `b` is read as the variable `bnVar b`, which no template mentions. -/
def bnVar (b : Nat) : Nat := 1000000 + b

/-- Match a template position against a term, extending the mapping. -/
def matchVT (μ : Mu) : VT → Term → Option Mu
  | .term (.bnode b), u => match lookupMu μ (bnVar b) with
    | some w => if w = u then some μ else none
    | none => some ((bnVar b, u) :: μ)
  | .term t, u => if t = u then some μ else none
  | .var v, u => match lookupMu μ v with
    | some w => if w = u then some μ else none
    | none => some ((v, u) :: μ)

/-- Match a triple pattern against a triple. -/
def matchTP (μ : Mu) (tp : TP) (t : Triple) : Option Mu :=
  match matchVT μ tp.1 t.1 with
  | none => none
  | some μ1 => match matchVT μ1 tp.2.1 t.2.1 with
    | none => none
    | some μ2 => matchVT μ2 tp.2.2 t.2.2

/-- Basic graph pattern over a graph, extending `μ`. -/
def bgpFrom (g : Graph) : Mu → List TP → List Mu
  | μ, [] => [μ]
  | μ, tp :: r => (g.filterMap (matchTP μ tp)).flatMap (fun μ' => bgpFrom g μ' r)

/-- Compatible mappings. -/
def compatMu (a b : Mu) : Bool :=
  a.all (fun p => match lookupMu b p.1 with | some t => decide (t = p.2) | none => true)

/-- Union of compatible mappings. -/
def mergeMu (a b : Mu) : Mu := a ++ b.filter (fun p => (lookupMu a p.1).isNone)

/-- Join of solution sequences. -/
def joinMu (A B : List Mu) : List Mu :=
  A.flatMap (fun a => B.filterMap (fun b => if compatMu a b then some (mergeMu a b) else none))

/-- Left join (OPTIONAL without filter). -/
def optMu (A B : List Mu) : List Mu :=
  A.flatMap (fun a =>
    let js := B.filterMap (fun b => if compatMu a b then some (mergeMu a b) else none)
    if js.isEmpty then [a] else js)

/-- Filter condition. -/
def FCond.holds (μ : Mu) : FCond → Bool
  | .isBlank v => match lookupMu μ v with | some t => t.isBlank | none => false
  | .ltConst v n => match lookupMu μ v with | some (.lit m) => decide (m < n) | _ => false
  | .gtConst v n => match lookupMu μ v with | some (.lit m) => decide (m > n) | _ => false

/-- The small evaluator `eval'(D(G), P)`: dataset, active graph, pattern. -/
def evalS (ds : Dataset) : Graph → SPat → List Mu
  | ag, .bgp tps => bgpFrom ag [] tps
  | ag, .join a b => joinMu (evalS ds ag a) (evalS ds ag b)
  | ag, .opt a b => optMu (evalS ds ag a) (evalS ds ag b)
  | ag, .union a b => evalS ds ag a ++ evalS ds ag b
  | _, .graph (.iri i) p => match lookupG ds.named i with
    | some g => evalS ds g p
    | none => []
  | _, .graph (.var v) p => ds.named.flatMap (fun q =>
      (evalS ds q.2 p).filterMap (fun μ =>
        if compatMu μ [(v, .iri q.1)] then some (mergeMu μ [(v, .iri q.1)]) else none))
  | ag, .filter c p => (evalS ds ag p).filter (fun μ => c.holds μ)

/-- Blank node labels occurring in a pattern of the small evaluator (Query 19.6). -/
def SPat.labels : SPat → List Nat
  | .bgp tps => TP.labels tps
  | .join a b => a.labels ++ b.labels
  | .opt a b => a.labels ++ b.labels
  | .union a b => a.labels ++ b.labels
  | .graph _ p => p.labels
  | .filter _ p => p.labels

/-- The small evaluator as an instance of the parameters of the model. -/
def miniE : Params SPat where
  evalPrime := fun ds ag p => evalS ds ag p
  bgp := SPat.bgp
  graphP := SPat.graph
  joinP := SPat.join
  patLabels := SPat.labels
  trDataset := defaultTrDataset

/-- Run a request on a store under the literal formal policy and compare with the expected store. -/
def runEq (before : GraphStore) (req : UpdateRequest SPat) (after : GraphStore) : Bool :=
  match execRequest miniE (Policy.formal) 0 before req with
  | .ok g => g.equivB after
  | .failure => false

/-! ### Vocabulary for the examples (all IRIs and literals are codes) -/

def I (n : Nat) : Term := .iri n
def L (n : Nat) : Term := .lit n
def T (s p o : Term) : TP := (.term s, .term p, .term o)
def tr (s p o : Term) : Triple := (s, p, o)
def V (n : Nat) : VT := .var n
def Tm (t : Term) : VT := .term t

def book1 := I 1
def book2 := I 2
def book3 := I 3
def book4 := I 4
def dcTitle := I 10
def dcCreator := I 11
def dcDate := I 12
def nsPrice := I 13
def givenName := I 14
def familyName := I 15
def rdfType := I 16
def foafPerson := I 17
def foafMbox := I 18
def foafName := I 19
def bookStore : Nat := 30
def bookStore2 : Nat := 31
def addresses : Nat := 32
def people : Nat := 33
def named : Nat := 34
def names : Nat := 35

/-! ## Validation: the worked examples of Section 3 and 4.2.4 -/

/-- Example 1: INSERT DATA into the default graph. -/
example : runEq ⟨[tr book1 nsPrice (L 42)], []⟩
    [.insertData (.triples [T book1 dcTitle (L 101), T book1 dcCreator (L 102)])]
    ⟨[tr book1 nsPrice (L 42), tr book1 dcTitle (L 101), tr book1 dcCreator (L 102)], []⟩ = true := by
  decide

/-- Example 2: INSERT DATA into a named graph. -/
example : runEq ⟨[], [(bookStore, [tr book1 dcTitle (L 103)])]⟩
    [.insertData (.graph (.iri bookStore) [T book1 nsPrice (L 42)])]
    ⟨[], [(bookStore, [tr book1 dcTitle (L 103), tr book1 nsPrice (L 42)])]⟩ = true := by
  decide

/-- Example 3: DELETE DATA from the default graph. -/
example : runEq ⟨[tr book2 nsPrice (L 42), tr book2 dcTitle (L 104), tr book2 dcCreator (L 105)], []⟩
    [.deleteData (.triples [T book2 dcTitle (L 104), T book2 dcCreator (L 105)])]
    ⟨[tr book2 nsPrice (L 42)], []⟩ = true := by
  decide

/-- Example 4: a request of two operations, DELETE DATA then INSERT DATA (Table 1, `R1 ; R2`). -/
example : runEq ⟨[], [(bookStore, [tr book1 dcTitle (L 106)])]⟩
    [.deleteData (.graph (.iri bookStore) [T book1 dcTitle (L 106)]),
     .insertData (.graph (.iri bookStore) [T book1 dcTitle (L 107)])]
    ⟨[], [(bookStore, [tr book1 dcTitle (L 107)])]⟩ = true := by
  decide

/-- Example 5: `WITH <addresses> DELETE { ?person givenName 'Bill' } INSERT { ?person givenName
'William' } WHERE { ?person givenName 'Bill' }` (the WHERE clause is evaluated once, before the
delete). -/
example : runEq
    ⟨[], [(addresses, [tr (I 42) givenName (L 110), tr (I 42) familyName (L 111),
                        tr (I 43) givenName (L 110), tr (I 43) familyName (L 112)])]⟩
    [.modify (some addresses)
      (.delIns (.triples [(.var 0, Tm givenName, Tm (L 110))]) (.triples [(.var 0, Tm givenName, Tm (L 113))]))
      [] (.bgp [(.var 0, Tm givenName, Tm (L 110))])]
    ⟨[], [(addresses, [tr (I 42) givenName (L 113), tr (I 42) familyName (L 111),
                        tr (I 43) givenName (L 113), tr (I 43) familyName (L 112)])]⟩ = true := by
  decide

/-- Data of Example 6 (dates encoded by year; the threshold 1970). -/
def ex6before : GraphStore :=
  ⟨[tr book1 dcTitle (L 120), tr book1 dcDate (L 1977), tr book2 nsPrice (L 42),
    tr book2 dcTitle (L 121), tr book2 dcCreator (L 122), tr book2 dcDate (L 1948),
    tr book3 dcTitle (L 123)], []⟩

/-- The "Data after" of Example 6 as printed in the document: the 1977 book is gone. -/
def ex6after : GraphStore :=
  ⟨[tr book2 nsPrice (L 42), tr book2 dcTitle (L 121), tr book2 dcCreator (L 122),
    tr book2 dcDate (L 1948), tr book3 dcTitle (L 123)], []⟩

/-- Example 6 with the filter exactly as printed (`?date > "1970-..."`): the printed "Data after"
is reproduced. -/
example : runEq ex6before
    [.modify none (.delOnly (.triples [(.var 0, .var 1, .var 2)])) []
      (.filter (.gtConst 3 1970) (.bgp [(.var 0, Tm dcDate, .var 3), (.var 0, .var 1, .var 2)]))]
    ex6after = true := by
  decide

/-- Example 6 with the filter corrected as errata-update-1 prescribes (`<`): the result is NOT the
printed "Data after" (the 1948 book is deleted instead).  The erratum's claim "The text above and
example data are correct" is therefore not true of the data after the correction (see Observations). -/
example : runEq ex6before
    [.modify none (.delOnly (.triples [(.var 0, .var 1, .var 2)])) []
      (.filter (.ltConst 3 1970) (.bgp [(.var 0, Tm dcDate, .var 3), (.var 0, .var 1, .var 2)]))]
    ex6after = false := by
  decide

/-- Example 7: `WITH <addresses> DELETE { ?person ?property ?value } WHERE { ?person ?property ?value ;
givenName 'Fred' }`. -/
example : runEq
    ⟨[], [(addresses, [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130),
                        tr (I 51) rdfType foafPerson, tr (I 51) givenName (L 131)])]⟩
    [.modify (some addresses) (.delOnly (.triples [(.var 0, .var 1, .var 2)])) []
      (.bgp [(.var 0, .var 1, .var 2), (.var 0, Tm givenName, Tm (L 131))])]
    ⟨[], [(addresses, [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130)])]⟩ = true := by
  decide

/-- Example 8: INSERT into one named graph from a pattern over another (FILTER date > 1970). -/
example : runEq
    ⟨[], [(bookStore, [tr book1 dcTitle (L 120), tr book1 dcDate (L 1977), tr book2 dcDate (L 1948),
                       tr book2 dcTitle (L 121)]),
          (bookStore2, [tr book4 dcTitle (L 124)])]⟩
    [.modify none (.insOnly (.graph (.iri bookStore2) [(.var 0, .var 1, .var 2)])) []
      (.graph (.iri bookStore)
        (.filter (.gtConst 3 1970) (.bgp [(.var 0, Tm dcDate, .var 3), (.var 0, .var 1, .var 2)])))]
    ⟨[], [(bookStore, [tr book1 dcTitle (L 120), tr book1 dcDate (L 1977), tr book2 dcDate (L 1948),
                       tr book2 dcTitle (L 121)]),
          (bookStore2, [tr book4 dcTitle (L 124), tr book1 dcTitle (L 120), tr book1 dcDate (L 1977)])]⟩
    = true := by
  decide

/-- Example 9: INSERT with OPTIONAL; stored blank nodes are matched and copied (4.2.4 `eval'`
preserves blank nodes); a template triple with an unbound variable is dropped for Bob. -/
example : runEq
    ⟨[], [(people, [tr (.bnode 1) rdfType foafPerson, tr (.bnode 1) foafName (L 140),
                    tr (.bnode 1) foafMbox (I 60), tr (.bnode 2) rdfType foafPerson,
                    tr (.bnode 2) foafName (L 141)])]⟩
    [.modify none
      (.insOnly (.graph (.iri addresses) [(.var 0, Tm foafName, .var 1), (.var 0, Tm foafMbox, .var 2)])) []
      (.graph (.iri people) (.opt (.bgp [(.var 0, Tm foafName, .var 1)]) (.bgp [(.var 0, Tm foafMbox, .var 2)])))]
    ⟨[], [(people, [tr (.bnode 1) rdfType foafPerson, tr (.bnode 1) foafName (L 140),
                    tr (.bnode 1) foafMbox (I 60), tr (.bnode 2) rdfType foafPerson,
                    tr (.bnode 2) foafName (L 141)]),
          (addresses, [tr (.bnode 1) foafName (L 140), tr (.bnode 1) foafMbox (I 60),
                       tr (.bnode 2) foafName (L 141)])]⟩ = true := by
  decide

/-- Example 10: a request with an INSERT followed by a WITH ... DELETE (two operations). -/
example : runEq
    ⟨[], [(bookStore, [tr book1 dcTitle (L 120), tr book1 dcDate (L 1996), tr book1 rdfType (I 70),
                       tr book3 dcTitle (L 123)]),
          (bookStore2, [tr book4 dcTitle (L 124)])]⟩
    [.modify none (.insOnly (.graph (.iri bookStore2) [(.var 0, .var 1, .var 2)])) []
        (.graph (.iri bookStore)
          (.filter (.ltConst 3 2000) (.bgp [(.var 0, Tm dcDate, .var 3), (.var 0, .var 1, .var 2)]))),
     .modify (some bookStore) (.delOnly (.triples [(.var 0, .var 1, .var 2)])) []
        (.filter (.ltConst 3 2000)
          (.bgp [(.var 0, Tm dcDate, .var 3), (.var 0, Tm rdfType, Tm (I 70)), (.var 0, .var 1, .var 2)]))]
    ⟨[], [(bookStore, [tr book3 dcTitle (L 123)]),
          (bookStore2, [tr book4 dcTitle (L 124), tr book1 dcTitle (L 120), tr book1 dcDate (L 1996),
                        tr book1 rdfType (I 70)])]⟩ = true := by
  decide

/-- Example 11: DELETE WHERE on the default graph. -/
example : runEq
    ⟨[tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130), tr (I 51) rdfType foafPerson,
      tr (I 51) givenName (L 131), tr (I 51) foafMbox (I 61)], []⟩
    [.deleteWhere (.triples [(.var 0, Tm givenName, Tm (L 131)), (.var 0, .var 1, .var 2)])]
    ⟨[tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130)], []⟩ = true := by
  decide

/-- Example 12: DELETE WHERE with two GRAPH blocks (removes from both graphs). -/
example : runEq
    ⟨[], [(names, [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130),
                   tr (I 51) rdfType foafPerson, tr (I 51) givenName (L 131)]),
          (addresses, [tr (I 50) foafMbox (I 61), tr (I 51) foafMbox (I 62)])]⟩
    [.deleteWhere (.seq (.graph (.iri names) [(.var 0, Tm givenName, Tm (L 131)), (.var 0, .var 1, .var 2)])
                        (.graph (.iri addresses) [(.var 0, .var 3, .var 4)]))]
    ⟨[], [(names, [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130)]),
          (addresses, [tr (I 50) foafMbox (I 61)])]⟩ = true := by
  decide

/-- Data for Examples 13-15: default graph with two people. -/
def dg1 : Graph := [tr (I 50) rdfType foafPerson, tr (I 50) givenName (L 130), tr (I 51) givenName (L 131)]
def old1 : Graph := [tr (I 70) givenName (L 150)]

/-- Example 13: `COPY DEFAULT TO <named>` replaces the content of the destination ("the original content in
named is lost"). -/
example : runEq ⟨dg1, [(named, old1)]⟩ [.copy false .default (.graph named)] ⟨dg1, [(named, dg1)]⟩ = true := by
  decide

/-- Example 14: `MOVE DEFAULT TO <named>`: the default graph is emptied (not removed). -/
example : runEq ⟨dg1, [(named, old1)]⟩ [.move false .default (.graph named)] ⟨[], [(named, dg1)]⟩ = true := by
  decide

/-- Example 15: `ADD DEFAULT TO <named>` keeps the old content of the destination. -/
example : runEq ⟨dg1, [(named, old1)]⟩ [.add false .default (.graph named)]
    ⟨dg1, [(named, old1 ++ dg1)]⟩ = true := by
  decide

/-- 4.2.4 example: `DELETE { ?S ?P ?O } WHERE { ?S ?P ?O . FILTER ( isBlank(?S)) }` removes the triple
with a blank-node subject, which `eval'` can match. -/
example : runEq ⟨[tr (.bnode 7) rdfType foafPerson, tr (I 80) rdfType foafPerson], []⟩
    [.modify none (.delOnly (.triples [(.var 0, .var 1, .var 2)])) []
      (.filter (.isBlank 0) (.bgp [(.var 0, .var 1, .var 2)]))]
    ⟨[tr (I 80) rdfType foafPerson], []⟩ = true := by
  decide

/-! ## Validation, part 2: other operations, failure behaviour, blank nodes -/

theorem lookupG_some_mem {l : List (Nat × Graph)} {i : Nat} {g : Graph}
    (h : lookupG l i = some g) : (i, g) ∈ l := by
  induction l with
  | nil => simp [lookupG] at h
  | cons p r ih =>
    obtain ⟨j, g'⟩ := p
    by_cases e : j = i
    · subst e; simp [lookupG] at h; simp [h]
    · simp [lookupG, e] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Soundness of the decidable store comparison used by the examples. -/
theorem equivB_sound {a b : Dataset} (e : a.equivB b = true) : a.Equiv b := by
  unfold Dataset.equivB at e
  simp only [Bool.and_eq_true, List.all_eq_true] at e
  obtain ⟨⟨hdg, ha⟩, hb⟩ := e
  refine ⟨GEqB_sound hdg, ?_⟩
  intro i
  unfold Dataset.get?
  cases h1 : lookupG a.named i with
  | none =>
    cases h2 : lookupG b.named i with
    | none => trivial
    | some h =>
      have := hb _ (lookupG_some_mem h2)
      simp [h1] at this
  | some g =>
    have := ha _ (lookupG_some_mem h1)
    simp only at this
    cases h2 : lookupG b.named i with
    | none => simp [h2] at this
    | some h =>
      simp only [h2] at this
      exact GEqB_sound this

/-- `Quads` of grammar [50] is read into the tree of 4.2.3. -/
example : Quads.toPattern [.triples [spo], .graph (.iri 5) [spo]] =
    .seq (.triples [spo]) (.seq (.graph (.iri 5) [spo]) .empty) := rfl

/-! ### Dataset-UNION and Dataset-DIFF on an example (4.2.1, 4.2.2) -/

def dsA : Dataset := ⟨[tr book1 dcTitle (L 1)], [(30, [tr book1 dcTitle (L 2)]), (31, [tr book2 dcTitle (L 3)])]⟩
def dsB : Dataset := ⟨[tr book1 dcTitle (L 4)], [(31, [tr book3 dcTitle (L 5)]), (32, [tr book4 dcTitle (L 6)])]⟩

/-- `Dataset-UNION`: default graphs unite, graphs of the same name unite, others are kept. -/
example : (unionDS dsA dsB).equivB
    ⟨[tr book1 dcTitle (L 1), tr book1 dcTitle (L 4)],
     [(30, [tr book1 dcTitle (L 2)]), (31, [tr book2 dcTitle (L 3), tr book3 dcTitle (L 5)]),
      (32, [tr book4 dcTitle (L 6)])]⟩ = true := by decide

/-- `Dataset-DIFF`: only names of the first dataset survive; shared names subtract. -/
example : (diffDS dsA ⟨[tr book1 dcTitle (L 1)], [(31, [tr book2 dcTitle (L 3)]), (99, [])]⟩).equivB
    ⟨[], [(30, [tr book1 dcTitle (L 2)]), (31, [])]⟩ = true := by decide

/-- 4.2.1 Note: `Dataset-UNION(X)` of a list of datasets folds to the right and ends in `{}`. -/
example : (unionAll [dsA, dsB]).equivB (unionDS dsA (unionDS dsB Dataset.empty)) = true := by decide

/-! ### Graph management operations on a store (4.3.5, 4.4) -/

def gsM : Dataset := ⟨[tr book1 dcTitle (L 1)], [(30, [tr book2 dcTitle (L 2)]), (31, [tr book3 dcTitle (L 3)])]⟩

example : (opClear gsM 30).equivB ⟨[tr book1 dcTitle (L 1)], [(30, []), (31, [tr book3 dcTitle (L 3)])]⟩ = true := by decide
example : (opClear gsM 99).equivB gsM = true := by decide
example : (opCleardef gsM).equivB ⟨[], gsM.named⟩ = true := by decide
example : (opClearnamed gsM).equivB ⟨gsM.dg, [(30, []), (31, [])]⟩ = true := by decide
example : (opClearall gsM).equivB ⟨[], [(30, []), (31, [])]⟩ = true := by decide
example : (opCreate gsM 32).equivB ⟨gsM.dg, gsM.named ++ [(32, [])]⟩ = true := by decide
example : (opCreate gsM 30).equivB gsM = true := by decide
example : (opDrop gsM 30).equivB ⟨gsM.dg, [(31, [tr book3 dcTitle (L 3)])]⟩ = true := by decide
example : (opDropdef gsM).equivB ⟨[], gsM.named⟩ = true := by decide
example : (opDropnamed gsM).equivB ⟨gsM.dg, []⟩ = true := by decide
example : (opDropall gsM).equivB ⟨[], []⟩ = true := by decide

/-! ### LOAD with a retrieved document (parameter `graph(documentIRI)`) -/

/-- The document at IRI 900 (parameter); it contains a blank node. -/
def docs : Nat → Option Graph
  | 900 => some [tr (.bnode 1) rdfType foafPerson, tr (.bnode 1) givenName (L 7)]
  | _ => none

def Pdoc : Policy := Policy.formal docs

/-- LOAD into the default graph: the blank node of the document is standardised apart from the
blank node 1 already in the store (4.3.4). -/
example : (match execRequest miniE Pdoc 3 ⟨[tr (.bnode 1) givenName (L 8)], []⟩ [.load false 900 none] with
    | .ok g => g.equivB ⟨[tr (.bnode 1) givenName (L 8),
                          tr (.fresh 3 0 0 1) rdfType foafPerson, tr (.fresh 3 0 0 1) givenName (L 7)], []⟩
    | .failure => false) = true := by decide

/-- LOAD ... INTO GRAPH keeps existing content of the graph ("no data in that graph will be removed"). -/
example : (match execRequest miniE Pdoc 3 ⟨[], [(30, [tr book1 dcTitle (L 1)])]⟩ [.load false 900 (some 30)] with
    | .ok g => g.equivB ⟨[], [(30, [tr book1 dcTitle (L 1), tr (.fresh 3 0 0 1) rdfType foafPerson,
                                     tr (.fresh 3 0 0 1) givenName (L 7)])]⟩
    | .failure => false) = true := by decide

/-- LOAD of an unretrievable document fails, and LOAD SILENT succeeds with the store unchanged. -/
example : execRequest miniE Pdoc 0 gsM [.load false 901 none] = .failure := by decide
example : execRequest miniE Pdoc 0 gsM [.load true 901 none] = .ok gsM := by decide

/-! ### Failure, SILENT, atomicity (Section 3) -/

/-- CREATE of an existing graph fails (on a store that records empty graphs), SILENT succeeds. -/
example : execRequest miniE (Policy.formal) 0 gsM [.create false 30] = .failure := by decide
example : execRequest miniE (Policy.formal) 0 gsM [.create true 30] = .ok gsM := by decide
/-- CREATE of a new graph adds an empty slot. -/
example : (match execRequest miniE (Policy.formal) 0 gsM [.create false 40] with
    | .ok g => g.equivB ⟨gsM.dg, gsM.named ++ [(40, [])]⟩ | .failure => false) = true := by decide
/-- CLEAR / DROP of a missing graph fails unless SILENT. -/
example : execRequest miniE (Policy.formal) 0 gsM [.clear false (.graph 99)] = .failure := by decide
example : execRequest miniE (Policy.formal) 0 gsM [.drop false (.graph 99)] = .failure := by decide
example : execRequest miniE (Policy.formal) 0 gsM [.drop true (.graph 99)] = .ok gsM := by decide
/-- CLEAR DEFAULT / NAMED / ALL, DROP NAMED never fail. -/
example : (match execRequest miniE (Policy.formal) 0 gsM [.clear false .all] with
    | .ok g => g.equivB ⟨[], [(30, []), (31, [])]⟩ | .failure => false) = true := by decide

/-- A failure aborts the request: later operations are ignored (3), the atomic result is the
original store, the prefix result keeps the first operation. -/
example : execRequest miniE (Policy.formal) 0 gsM [.create false 40, .create false 40, .clear false .all] = .failure := by
  decide
example : applyAtomic miniE (Policy.formal) 0 gsM [.create false 40, .create false 40] = gsM := by decide
example : (runPrefix miniE (Policy.formal) 0 0 gsM [.create false 40, .create false 40]).2 = some 1 := by decide
example : (runPrefix miniE (Policy.formal) 0 0 gsM [.create false 40, .create false 40]).1.equivB
    ⟨gsM.dg, gsM.named ++ [(40, [])]⟩ = true := by decide

/-- A service over a fixed set of graphs: insertion into a graph that cannot be created fails (3.1.1). -/
def Pfixed : Policy := { Policy.formal with canCreate := fun i => decide (i = 30 ∨ i = 31) }

example : execRequest miniE Pfixed 0 gsM [.insertData (.graph (.iri 77) [T book1 dcTitle (L 1)])] = .failure := by
  decide
example : (match execRequest miniE Pfixed 0 gsM [.insertData (.graph (.iri 30) [T book1 dcTitle (L 1)])] with
    | .ok _ => true | .failure => false) = true := by decide

/-- A store that does not record empty graphs always succeeds on CREATE and drops emptied graphs. -/
def Pnonrec : Policy := { Policy.formal with recordsEmpty := false }

example : execRequest miniE Pnonrec 0 gsM [.create false 30] = .ok gsM := by decide
example : (match execRequest miniE Pnonrec 0 gsM [.clear false (.graph 30)] with
    | .ok g => g.equivB ⟨gsM.dg, [(31, [tr book3 dcTitle (L 3)])]⟩ | .failure => false) = true := by decide

/-! ### Blank nodes in INSERT templates (4.2.3, SE-4 of the earlier audit) -/

/-- INSERT DATA with a blank node: the new blank node is distinct from the stored `bnode 1`. -/
example : (match execRequest miniE (Policy.formal) 5 ⟨[tr (.bnode 1) rdfType foafPerson], []⟩
      [.insertData (.triples [T (.bnode 1) foafName (L 9)])] with
    | .ok g => g.equivB ⟨[tr (.bnode 1) rdfType foafPerson, tr (.fresh 5 0 0 1) foafName (L 9)], []⟩
    | .failure => false) = true := by decide

/-- A template `INSERT { _:x ex:q ?v } WHERE { {?s ex:p ?v} UNION {?s ex:p ?v} }` over one data triple
has two identical solutions.  Under the sequence reading (`perSolution`, CONSTRUCT-aligned) each
solution gets its own blank node; under the set reading (`perDistinctMapping`) they share one.
This is finding SE-4 of the earlier audit, here stated against the full model. -/
def dupReq : UpdateRequest SPat :=
  [.modify none (.insOnly (.triples [(Tm (.bnode 1), Tm (I 90), .var 1)])) []
    (.union (.bgp [(.var 0, Tm (I 91), .var 1)]) (.bgp [(.var 0, Tm (I 91), .var 1)]))]

def dupStore : Dataset := ⟨[tr (I 92) (I 91) (L 1)], []⟩

example : (match execRequest miniE (Policy.formal) 0 dupStore dupReq with
    | .ok g => g.dg.length == 3 | .failure => false) = true := by decide

example : (match execRequest miniE { Policy.formal with bnodeReading := .perDistinctMapping } 0 dupStore dupReq with
    | .ok g => g.dg.length == 2 | .failure => false) = true := by decide

/-- SE-4 restated: the two readings give different stores (sizes 3 and 2) for the same request. -/
theorem se4_readings_differ :
    execRequest miniE (Policy.formal) 0 dupStore dupReq ≠
    execRequest miniE { Policy.formal with bnodeReading := .perDistinctMapping } 0 dupStore dupReq := by
  decide

/-! ### USING (Table 2) -/

/-- `INSERT { ?s q ?v } USING <g2> WHERE { ?s p ?v }`: the pattern is matched against the graph
named by USING, not against the default graph. -/
example : (match execRequest miniE (Policy.formal) 0
      ⟨[tr (I 92) (I 91) (L 1)], [(31, [tr (I 93) (I 91) (L 2)])]⟩
      [.modify none (.insOnly (.triples [(.var 0, Tm (I 90), .var 1)])) [.using 31]
        (.bgp [(.var 0, Tm (I 91), .var 1)])] with
    | .ok g => g.equivB ⟨[tr (I 92) (I 91) (L 1), tr (I 93) (I 90) (L 2)], [(31, [tr (I 93) (I 91) (L 2)])]⟩
    | .failure => false) = true := by decide

/-! ### Grammar restrictions (grammar notes, Query 19.6) -/

example : (Update1.insertData (Pat := SPat) (.triples [(.var 0, Tm (I 1), Tm (I 2))])).WF = false := by decide
example : (Update1.deleteData (Pat := SPat) (.triples [T (.bnode 1) (I 1) (I 2)])).WF = false := by decide
example : (Update1.deleteData (Pat := SPat) (.triples [T (I 5) (I 1) (I 2)])).WF = true := by decide
example : (Update1.deleteWhere (Pat := SPat) (.triples [T (.bnode 1) (I 1) (I 2)])).WF = false := by decide
example : (Update1.modify (Pat := SPat) none (.delOnly (.triples [T (.bnode 1) (I 1) (I 2)])) [] (.bgp [])).WF = false := by
  decide
/-- Blank nodes are allowed in an INSERT clause. -/
example : (Update1.modify (Pat := SPat) none (.insOnly (.triples [T (.bnode 1) (I 1) (I 2)])) [] (.bgp [])).WF = true := by
  decide
/-- Two INSERT DATA operations in one request must not share a blank node label (Query 19.6). -/
example : ¬ labelsOK miniE [.insertData (.triples [T (.bnode 1) (I 1) (I 2)]),
                            .insertData (.triples [T (.bnode 1) (I 1) (I 3)])] := by
  unfold labelsOK; decide
example : labelsOK miniE [.insertData (.triples [T (.bnode 1) (I 1) (I 2)]),
                          .insertData (.triples [T (.bnode 2) (I 1) (I 3)])] := by
  unfold labelsOK; decide

/-! ## Observations demonstrated in Lean -/

/-- OBS-1 (3.1.1 vs 4.2.3): the prose says `INSERT DATA { GRAPH <g> {} }` "does not create <g>"; the formal
clause for `'GRAPH' VarOrIri '{' TriplesTemplate? '}'` yields "a named graph (mu(VarOrIri), G)" with an
empty `G`, and Dataset-UNION adds that slot, so `OpInsertData` DOES create `<g>`. -/
theorem obs_empty_graph_block_creates_graph :
    (opInsertData (0, 0) Dataset.empty (.graph (.iri 5) [])).get? 5 = some [] := by decide

/-- ... while the policy that follows the prose leaves the store unchanged. -/
theorem obs_empty_graph_block_prose :
    execRequest miniE { Policy.formal with proseEmptyGraphRule := true } 0 Dataset.empty
      [.insertData (.graph (.iri 5) [])] = .ok Dataset.empty := by decide

/-- OBS-2 (3.1.3 vs 4.5): 3.1.3 says `WITH <g1> ...` "is considered equivalent to ... USING <g1> WHERE",
4.5 wraps the pattern in `GRAPH <g1>` instead.  For a pattern that itself uses `GRAPH ?g` the two differ:
wrapping evaluates over the whole store (inner GRAPH sees the named graphs), USING <g1> makes a dataset
without named graphs, so there is no solution. -/
def withStore : Dataset := ⟨[], [(1, []), (2, [tr (I 93) (I 91) (L 2)])]⟩

def withPat : SPat := .graph (.var 5) (.bgp [(.var 0, Tm (I 91), .var 1)])

/-- Reading by 4.5 (WITH wraps template and pattern into GRAPH <g1>). -/
def withReq45 : UpdateRequest SPat :=
  [.modify (some 1) (.insOnly (.triples [(.var 0, Tm (I 90), .var 1)])) [] withPat]

/-- Reading by 3.1.3 (WITH = GRAPH in the template and USING <g1>). -/
def withReq313 : UpdateRequest SPat :=
  [.modify none (.insOnly (.graph (.iri 1) [(.var 0, Tm (I 90), .var 1)])) [.using 1] withPat]

theorem obs_with_vs_using_differ :
    (match execRequest miniE (Policy.formal) 0 withStore withReq45,
           execRequest miniE (Policy.formal) 0 withStore withReq313 with
     | .ok a, .ok b => a.equivB b == false
     | _, _ => false) = true := by decide

/-- OBS-3 (3.2.3): "If the destination graph does not exist, it will be created" but the expansion
`DROP SILENT <to>; INSERT ... WHERE { GRAPH <from> {...} }` creates nothing when the source graph is
empty. -/
theorem obs_copy_empty_source_creates_nothing :
    (match execRequest miniE (Policy.formal) 0 ⟨[], [(1, [])]⟩ [.copy false (.graph 1) (.graph 2)] with
     | .ok g => g.hasGraph 2 == false
     | .failure => false) = true := by decide

/-- OBS-4 (3.2.4, NSUE-4): the expansion of MOVE ends in a `DROP` without SILENT.  The earlier version
of this model wrapped that literal `DROP`, so `MOVE SILENT` of a missing source left the destination
untouched while `COPY SILENT` dropped it; the review of NSUE-4 calls that asymmetry a modelling
artefact.  Now the final `DROP` of a `MOVE SILENT` is silent (`expandMoveS`): the destination is
dropped, as for COPY SILENT. -/
theorem obs_move_silent_missing_source :
    (match execRequest miniE (Policy.formal) 0 ⟨[], [(2, [tr (I 93) (I 91) (L 2)])]⟩
        [.move true (.graph 1) (.graph 2)] with
     | .ok g => g.equivB ⟨[], []⟩
     | .failure => false) = true := by decide

theorem obs_copy_silent_missing_source :
    (match execRequest miniE (Policy.formal) 0 ⟨[], [(2, [tr (I 93) (I 91) (L 2)])]⟩
        [.copy true (.graph 1) (.graph 2)] with
     | .ok g => g.equivB ⟨[], []⟩
     | .failure => false) = true := by decide

/-- ... and without SILENT both fail when the source is missing (the final DROP of MOVE fails; COPY
fails only if the policy says "MAY return failure if the input graph does not exist"). -/
theorem obs_move_missing_source_fails :
    execRequest miniE (Policy.formal) 0 ⟨[], [(2, [tr (I 93) (I 91) (L 2)])]⟩
      [.move false (.graph 1) (.graph 2)] = .failure := by decide

/-- COPY of a graph onto itself performs no operation (3.2.3), whereas the DROP/INSERT expansion
empties it ("Using DROP/INSERT in this situation would result in an empty graph"). -/
theorem copy_self_noop (E : Params SPat) (P : Policy) (ctx : Nat × Nat) (gs : GraphStore)
    (g : GraphOrDefault) (h : P.failOnMissingSource = false) :
    execOp E P ctx gs (.copy false g g) = .ok gs := by
  simp [execOp, h]

example : (match execCoreList miniE (Policy.formal) (0, 0) ⟨dg1, []⟩ (expandCopy miniE .default .default) with
    | .ok g => g.dg.isEmpty | .failure => false) = true := by decide

/-- ADD of a graph onto itself changes nothing (3.2.5, as an INSERT of the same triples). -/
example : (match execRequest miniE (Policy.formal) 0 ⟨dg1, []⟩ [.add false .default .default] with
    | .ok g => g.equivB ⟨dg1, []⟩ | .failure => false) = true := by decide

/-- The WHERE clause is evaluated once, on the state before the deletion (3.1.3, 4.3.3): deleting and
re-inserting the same matched triple keeps it (the insertion is computed from the pre-state). -/
example : runEq ⟨[tr (I 1) (I 2) (I 3)], []⟩
    [.modify none (.delIns (.triples [(.var 0, .var 1, .var 2)]) (.triples [(.var 0, .var 1, .var 2)])) []
      (.bgp [(.var 0, .var 1, .var 2)])]
    ⟨[tr (I 1) (I 2) (I 3)], []⟩ = true := by decide

/-- A triple with an unbound variable or an illegal position (literal subject) is skipped (3.1.3):
`INSERT { ?s ?p ?o . ?o ?p ?s } WHERE { ?s ?p ?o }` over a literal-valued object drops the reversed triple. -/
example : runEq ⟨[tr (I 1) (I 2) (L 3)], []⟩
    [.modify none (.insOnly (.triples [(.var 0, .var 1, .var 2), (.var 2, .var 1, .var 0)])) []
      (.bgp [(.var 0, .var 1, .var 2)])]
    ⟨[tr (I 1) (I 2) (L 3)], []⟩ = true := by decide

/-- 3.1.3: a template with a ground triple inserts it only if the solution sequence is non-empty. -/
example : runEq ⟨[], []⟩
    [.modify none (.insOnly (.triples [T (I 1) (I 2) (I 3)])) [] (.bgp [(.var 0, Tm (I 9), .var 1)])]
    ⟨[], []⟩ = true := by decide

/-! ## Table 1 as theorems -/

/-- Table 2, first row hypothesis: with no USING clause the dataset is the store. -/
theorem defaultTrDataset_nil (gs : Dataset) : defaultTrDataset gs [] = gs := by
  simp [defaultTrDataset]

theorem unionAll_map_empty {α : Type} (l : List α) (f : α → Dataset) (hf : ∀ a, f a = Dataset.empty) :
    unionAll (l.map f) = Dataset.empty := by
  induction l with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, unionAll, hf, ih]; rfl

/-- `Dataset(QuadPattern='{}', P, DS, GS)` is the empty dataset. -/
theorem datasetP_empty {Pat : Type} (E : Params Pat) (ctx : Nat × Nat) (mode : BnodeReading)
    (P : Pat) (DS GS : Dataset) : datasetP E ctx mode .empty P DS GS = Dataset.empty := by
  unfold datasetP
  exact unionAll_map_empty _ _ (fun _ => rfl)

/-- Table 1, rows 4-6 with no WITH clause and no USING clause, under the literal policy:
`DELETE QuadPatternDEL INSERT QuadPatternINS WHERE P` is `OpDeleteInsert(GS, GS, DEL, INS, P)`. -/
theorem execOp_modify_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore)
    (d i : QuadPattern) (P : Pat) :
    execOp E (Policy.formal ld) ctx gs (.modify none (.delIns d i) [] P) =
      .ok (opDeleteInsert E ctx .perSolution gs gs d i P) := by
  simp [execOp, execCore, elimWith, hTr, Policy.formal, Policy.norm, createsDisallowed, opDeleteInsert]

/-- Table 1, row 5: DELETE only is `OpDeleteInsert(GS, DS, DEL, {}, P)`. -/
theorem execOp_modify_delOnly_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore)
    (d : QuadPattern) (P : Pat) :
    execOp E (Policy.formal ld) ctx gs (.modify none (.delOnly d) [] P) =
      .ok (opDeleteInsert E ctx .perSolution gs gs d .empty P) := by
  simp [execOp, execCore, elimWith, hTr, Policy.formal, Policy.norm, createsDisallowed, opDeleteInsert]

/-- Table 1, row 6: INSERT only is `OpDeleteInsert(GS, DS, {}, INS, P)`. -/
theorem execOp_modify_insOnly_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph)
    (hTr : ∀ gs, E.trDataset gs [] = gs) (ctx : Nat × Nat) (gs : GraphStore)
    (i : QuadPattern) (P : Pat) :
    execOp E (Policy.formal ld) ctx gs (.modify none (.insOnly i) [] P) =
      .ok (opDeleteInsert E ctx .perSolution gs gs .empty i P) := by
  simp [execOp, execCore, elimWith, hTr, Policy.formal, Policy.norm, createsDisallowed, opDeleteInsert]

/-- Table 1, row 7: `DELETE WHERE QP` is `OpDeleteInsert(GS, GS, QP, {}, QP)`. -/
theorem execOp_deleteWhere_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph)
    (ctx : Nat × Nat) (gs : GraphStore) (qp : QuadPattern) :
    execOp E (Policy.formal ld) ctx gs (.deleteWhere qp) =
      .ok (opDeleteInsert E ctx .perSolution gs gs qp .empty (quadToPat E qp)) := by
  simp [execOp, execCore, Policy.formal, Policy.norm, opDeleteInsert, datasetP_empty, unionDS_empty_right]

/-- Table 1, LOAD rows: `OpLoad(GS, IRIref)` and `OpLoad(GS, IRIref_from, IRIref_to)` when the document
can be retrieved. -/
theorem execOp_load_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph) (ctx : Nat × Nat)
    (gs : GraphStore) (src : Nat) (doc : Graph) (h : ld src = some doc) (into : Option Nat) :
    execOp E (Policy.formal ld) ctx gs (.load false src into) = .ok (opLoad ctx doc gs into) := by
  cases into <;> simp [execOp, execCore, h, Policy.formal, insertWith, createsDisallowed, Policy.norm,
    Outcome.silently, opLoad]

/-- Table 1, CLEAR/DROP/CREATE rows, on an existing graph / always-defined forms. -/
theorem execOp_clear_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph) (ctx : Nat × Nat)
    (gs : GraphStore) (s : Bool) :
    execOp E (Policy.formal ld) ctx gs (.clear s .default) = .ok (opCleardef gs) ∧
    execOp E (Policy.formal ld) ctx gs (.clear s .named) = .ok (opClearnamed gs) ∧
    execOp E (Policy.formal ld) ctx gs (.clear s .all) = .ok (opClearall gs) ∧
    execOp E (Policy.formal ld) ctx gs (.drop s .named) = .ok (opDropnamed gs) ∧
    execOp E (Policy.formal ld) ctx gs (.drop s .all) = .ok (opDropall gs) := by
  simp [execOp, execCore, Policy.formal, Policy.norm]

theorem execOp_create_formal {Pat : Type} (E : Params Pat) (ld : Nat → Option Graph) (ctx : Nat × Nat)
    (gs : GraphStore) (i : Nat) (h : gs.hasGraph i = false) :
    execOp E (Policy.formal ld) ctx gs (.create false i) = .ok (opCreate gs i) := by
  simp [execOp, execCore, Policy.formal, Policy.norm, h]

/-- WITH elimination: no WITH clause leaves the clauses and the pattern alone. -/
theorem elimWith_none {Pat : Type} (E : Params Pat) (d i : QuadPattern) (us : List UsingClause) (P : Pat) :
    elimWith E none (.delIns d i) us P = (d, i, P) := rfl

/-- WITH elimination on an INSERT with a WITH clause and no USING (4.5). -/
theorem elimWith_some {Pat : Type} (E : Params Pat) (g : Nat) (d i : QuadPattern) (P : Pat) :
    elimWith E (some g) (.delIns d i) [] P = (d.wrapWith g, i.wrapWith g, E.graphP (.iri g) P) := rfl

/-- With USING clauses the WITH clause does not wrap the pattern (3.1.3). -/
theorem elimWith_using {Pat : Type} (E : Params Pat) (g : Nat) (d i : QuadPattern) (u : UsingClause)
    (us : List UsingClause) (P : Pat) :
    elimWith E (some g) (.delIns d i) (u :: us) P = (d.wrapWith g, i.wrapWith g, P) := rfl

/-! ## Small facts about freshness and SILENT -/

/-- `sk_mu` blank nodes are never stored blank nodes (4.2.3 "different from any blank nodes used in DS
or in GS", as long as stores contain only `bnode` labels or fresh nodes of other requests/operations). -/
theorem skTerm_ne_bnode (ctx : Nat × Nat) (k b b' : Nat) : skTerm ctx k (.bnode b) ≠ .bnode b' := by
  simp [skTerm]

/-- `sk_mu` is injective in the solution number and the label: different solutions get different
blank nodes ("unique ... to each mu"). -/
theorem skTerm_inj (ctx : Nat × Nat) (k k' b b' : Nat)
    (h : skTerm ctx k (.bnode b) = skTerm ctx k' (.bnode b')) : k = k' ∧ b = b' := by
  simp [skTerm] at h
  exact ⟨h.1, h.2⟩

/-- Different operations or requests get different blank nodes. -/
theorem skTerm_ctx_inj (ctx ctx' : Nat × Nat) (k k' b b' : Nat)
    (h : skTerm ctx k (.bnode b) = skTerm ctx' k' (.bnode b')) : ctx = ctx' := by
  simp [skTerm] at h
  exact Prod.ext h.1 h.2.1

theorem Outcome.silently_false (gs : GraphStore) (o : Outcome) : Outcome.silently false gs o = o := by
  cases o <;> rfl

/-- With SILENT the result is never a failure (3.1.4 ... 3.2.5). -/
theorem Outcome.silently_true_ne_failure (gs : GraphStore) (o : Outcome) :
    Outcome.silently true gs o ≠ .failure := by
  cases o <;> simp [Outcome.silently]

/-- Every `LOAD SILENT`, `CLEAR SILENT`, `DROP SILENT`, `CREATE SILENT` succeeds. -/
theorem execCore_silent_succeeds {Pat : Type} (E : Params Pat) (P : Policy) (ctx : Nat × Nat)
    (gs : GraphStore) (src : Nat) (into : Option Nat) (g : GraphRefAll) (i : Nat) :
    execCore E P ctx gs (.load true src into) ≠ .failure ∧
    execCore E P ctx gs (.clear true g) ≠ .failure ∧ execCore E P ctx gs (.drop true g) ≠ .failure ∧
    execCore E P ctx gs (.create true i) ≠ .failure := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [execCore]
    split
    · exact Outcome.silently_true_ne_failure _ _
    · exact Outcome.silently_true_ne_failure _ _
  · cases g <;> simp [execCore] <;> split <;> simp [Outcome.silently]
  · cases g <;> simp [execCore] <;> split <;> simp [Outcome.silently]
  · simp [execCore]; split <;> simp [Outcome.silently]

/-- 3.1.5: `CLEAR GRAPH <g>` "in principle has the same effect as DELETE { GRAPH <g> { ?s ?p ?o } } WHERE
{ GRAPH <g> { ?s ?p ?o } }" (checked on an example: same store, the slot of `<g>` stays, empty). -/
example : (match execRequest miniE (Policy.formal) 0 gsM [.clear false (.graph 30)],
                 execRequest miniE (Policy.formal) 0 gsM
                   [.modify none (.delOnly (.graph (.iri 30) [spo])) [] (.graph (.iri 30) (.bgp [spo]))] with
    | .ok a, .ok b => a.equivB b
    | _, _ => false) = true := by decide

end Owl2Verify.SemWeb.Full.SparqlUpdate
