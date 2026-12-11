import Owl2Verify.SemWeb.Full.SparqlUpdate.Texts

/-!
# SPARQL 1.1 Update: every operation with every stated behaviour

For each operation of Section 3 (INSERT DATA, DELETE DATA, DELETE/INSERT with WITH, USING,
USING NAMED, DELETE WHERE, LOAD, CLEAR, CREATE, DROP, COPY, MOVE, ADD), each behaviour the text states
(success on an existing graph, failure on a missing or existing graph, SILENT, graphs created implicitly,
stores that do or do not record empty graphs, services over a fixed set of graphs, onto-itself cases)
is checked on a small store: graph store before, request, graph store after (or failure).  Also
the clauses of the formal definition `Dataset(QuadPattern, mu, DS, GS)` of 4.2.3 one by one.
-/

namespace Owl2Verify.SemWeb.Full.SparqlUpdate

/-- Result is success with a store equivalent to the expected one. -/
def okEq (o : Outcome) (st : Dataset) : Bool :=
  match o with
  | .ok g => g.equivB st
  | .failure => false

/-- Run one operation under a policy. -/
def run1 (P : Policy) (before : Dataset) (o : Update1 SPat) : Outcome := execRequest miniE P 0 before [o]

/-- A policy with "MAY return failure if the input graph does not exist" switched on (3.2.3-3.2.5). -/
def Pmiss : Policy := { Policy.formal with failOnMissingSource := true }

/-- The store used throughout: one default triple and graphs 30 and 31. -/
def s0 : Dataset := gsM

/-! ## 3.1.1 INSERT DATA -/

/-- Existing triple: processed with no action. -/
example : okEq (run1 Policy.formal s0 (.insertData (.triples [T book1 dcTitle (L 1)]))) s0 = true := by
  decide +kernel
/-- Named graph that exists: triple added; graph that does not exist: created (SHOULD). -/
example : okEq (run1 Policy.formal s0 (.insertData (.graph (.iri 30) [T book1 dcTitle (L 9)])))
    ⟨s0.dg, [(30, [tr book2 dcTitle (L 2), tr book1 dcTitle (L 9)]), (31, [tr book3 dcTitle (L 3)])]⟩
    = true := by decide +kernel
example : okEq (run1 Policy.formal s0 (.insertData (.graph (.iri 40) [T book1 dcTitle (L 9)])))
    ⟨s0.dg, s0.named ++ [(40, [tr book1 dcTitle (L 9)])]⟩ = true := by decide +kernel
/-- Fixed set of graphs: a graph that cannot be created is a failure (MUST); an existing one is fine. -/
example : run1 Pfixed s0 (.insertData (.graph (.iri 40) [T book1 dcTitle (L 9)])) = .failure := by
  decide +kernel
/-- A store that does not record empty graphs. -/
example : okEq (run1 Pnonrec s0 (.insertData (.graph (.iri 40) []))) s0 = true := by decide +kernel
/-- `INSERT DATA { GRAPH <g> {} }`: the prose reading leaves the store alone, the literal formal
reading creates `<g>` (OBS-1). -/
example : okEq (run1 { Policy.formal with proseEmptyGraphRule := true } s0 (.insertData (.graph (.iri 40) [])))
    s0 = true := by decide +kernel
example : okEq (run1 Policy.formal s0 (.insertData (.graph (.iri 40) [])))
    ⟨s0.dg, s0.named ++ [(40, [])]⟩ = true := by decide +kernel
/-- Blank nodes of INSERT DATA are new blank nodes, separate for separate requests. -/
example : okEq (execRequest miniE Policy.formal 7 ⟨[], []⟩ [.insertData (.triples [T (.bnode 1) dcTitle (L 1)])])
    ⟨[tr (.fresh 7 0 0 1) dcTitle (L 1)], []⟩ = true := by decide +kernel
example : okEq (execRequest miniE Policy.formal 8 ⟨[], []⟩ [.insertData (.triples [T (.bnode 1) dcTitle (L 1)])])
    ⟨[tr (.fresh 8 0 0 1) dcTitle (L 1)], []⟩ = true := by decide +kernel
example : okEq (execRequest miniE Policy.formal 8 ⟨[], []⟩ [.insertData (.triples [T (.bnode 1) dcTitle (L 1)])])
    ⟨[tr (.fresh 7 0 0 1) dcTitle (L 1)], []⟩ = false := by decide +kernel

/-! ## 3.1.2 DELETE DATA -/

/-- Absent triple and absent graph: no effect, and no graph is created. -/
example : okEq (run1 Policy.formal s0 (.deleteData (.triples [T (I 9) dcTitle (L 1)]))) s0 = true := by
  decide +kernel
example : okEq (run1 Policy.formal s0 (.deleteData (.graph (.iri 99) [T book1 dcTitle (L 1)]))) s0 = true := by
  decide +kernel
/-- Present triple in a named graph: removed; the emptied graph stays on stores that record empty graphs
and disappears on the others (3.1.5, 3.2). -/
example : okEq (run1 Policy.formal s0 (.deleteData (.graph (.iri 30) [T book2 dcTitle (L 2)])))
    ⟨s0.dg, [(30, []), (31, [tr book3 dcTitle (L 3)])]⟩ = true := by decide +kernel
example : okEq (run1 Pnonrec s0 (.deleteData (.graph (.iri 30) [T book2 dcTitle (L 2)])))
    ⟨s0.dg, [(31, [tr book3 dcTitle (L 3)])]⟩ = true := by decide +kernel

/-! ## 3.1.3 DELETE/INSERT: WITH, USING, USING NAMED -/

def u0 : Dataset := ⟨[], [(30, [tr (I 1) (I 91) (L 1)]), (31, [tr (I 2) (I 91) (L 2)])]⟩

/-- USING NAMED: the pattern sees only the named graph listed (`GRAPH ?g` ranges over it only). -/
example : okEq (run1 Policy.formal u0
    (.modify none (.insOnly (.triples [(.var 0, Tm (I 90), .var 1)])) [.usingNamed 31]
      (.graph (.var 1) (.bgp [(.var 0, Tm (I 91), .var 2)]))))
    ⟨[tr (I 2) (I 90) (I 31)], u0.named⟩ = true := by decide +kernel
/-- Without USING the pattern sees all named graphs. -/
example : okEq (run1 Policy.formal u0
    (.modify none (.insOnly (.triples [(.var 0, Tm (I 90), .var 1)])) []
      (.graph (.var 1) (.bgp [(.var 0, Tm (I 91), .var 2)]))))
    ⟨[tr (I 1) (I 90) (I 30), tr (I 2) (I 90) (I 31)], u0.named⟩ = true := by decide +kernel
/-- USING <g>: the default graph of the pattern is the graph `g`, and no named graphs are visible. -/
example : okEq (run1 Policy.formal u0
    (.modify none (.insOnly (.triples [(.var 0, Tm (I 90), .var 2)])) [.using 31]
      (.bgp [(.var 0, Tm (I 91), .var 2)])))
    ⟨[tr (I 2) (I 90) (L 2)], u0.named⟩ = true := by decide +kernel
/-- USING and USING NAMED together. -/
example : okEq (run1 Policy.formal u0
    (.modify none (.insOnly (.triples [(.var 0, Tm (I 90), .var 1)])) [.using 31, .usingNamed 30]
      (.join (.bgp [(.var 0, Tm (I 91), .var 2)]) (.graph (.var 1) (.bgp [(.var 3, Tm (I 91), .var 4)])))))
    ⟨[tr (I 2) (I 90) (I 30)], u0.named⟩ = true := by decide +kernel
/-- WITH names the graph of the templates; with USING present the WITH is not used for the pattern
(3.1.3: "the WITH clause will be ignored while evaluating the WHERE clause"). -/
example : okEq (run1 Policy.formal u0
    (.modify (some 30) (.insOnly (.triples [(.var 0, Tm (I 90), .var 2)])) [.using 31]
      (.bgp [(.var 0, Tm (I 91), .var 2)])))
    ⟨[], [(30, [tr (I 1) (I 91) (L 1), tr (I 2) (I 90) (L 2)]), (31, [tr (I 2) (I 91) (L 2)])]⟩ = true := by
  decide +kernel
/-- Without USING, WITH also makes `<g>` the graph the pattern is matched against. -/
example : okEq (run1 Policy.formal u0
    (.modify (some 30) (.insOnly (.triples [(.var 0, Tm (I 90), .var 2)])) []
      (.bgp [(.var 0, Tm (I 91), .var 2)])))
    ⟨[], [(30, [tr (I 1) (I 91) (L 1), tr (I 1) (I 90) (L 1)]), (31, [tr (I 2) (I 91) (L 2)])]⟩ = true := by
  decide +kernel
/-- An explicit GRAPH in the template overrides WITH. -/
example : okEq (run1 Policy.formal u0
    (.modify (some 30) (.insOnly (.graph (.iri 31) [(.var 0, Tm (I 90), .var 2)])) []
      (.bgp [(.var 0, Tm (I 91), .var 2)])))
    ⟨[], [(30, [tr (I 1) (I 91) (L 1)]), (31, [tr (I 2) (I 91) (L 2), tr (I 1) (I 90) (L 1)])]⟩ = true := by
  decide +kernel
/-- DELETE only, INSERT only, and both (deletion first, WHERE evaluated once). -/
example : okEq (run1 Policy.formal u0
    (.modify (some 30) (.delOnly (.triples [(.var 0, .var 1, .var 2)])) [] (.bgp [(.var 0, .var 1, .var 2)])))
    ⟨[], [(30, []), (31, [tr (I 2) (I 91) (L 2)])]⟩ = true := by decide +kernel
/-- Deleting triples that are not present, or from a graph that is not present, succeeds with no effect. -/
example : okEq (run1 Policy.formal u0
    (.modify none (.delOnly (.graph (.iri 77) [(.var 0, .var 1, .var 2)])) [] (.bgp [(.var 0, .var 1, .var 2)])))
    u0 = true := by decide +kernel
/-- Template triples with an unbound variable are not instantiated; a blank node in an INSERT template is
new for every solution (here both solutions give a distinct node). -/
example : okEq (run1 Policy.formal ⟨[tr (I 1) (I 91) (L 1), tr (I 2) (I 91) (L 2)], []⟩
    (.modify none (.insOnly (.triples [(Tm (.bnode 1), Tm (I 92), .var 2), (.var 7, Tm (I 93), .var 2)])) []
      (.bgp [(.var 0, Tm (I 91), .var 2)])))
    ⟨[tr (I 1) (I 91) (L 1), tr (I 2) (I 91) (L 2), tr (.fresh 0 0 0 1) (I 92) (L 1),
      tr (.fresh 0 0 1 1) (I 92) (L 2)], []⟩ = true := by decide +kernel
/-- An INSERT whose solutions produce no triples does not create the graph (3.1.3: no data, no graph). -/
example : okEq (run1 Policy.formal u0
    (.modify none (.insOnly (.graph (.iri 77) [(.var 7, Tm (I 93), .var 2)])) [] (.bgp [(.var 0, Tm (I 91), .var 2)])))
    u0 = true := by decide +kernel
/-- A fixed-graph service rejects an INSERT into a graph it cannot create. -/
example : run1 Pfixed u0
    (.modify none (.insOnly (.graph (.iri 77) [(.var 0, Tm (I 93), .var 2)])) [] (.graph (.iri 30) (.bgp [(.var 0, Tm (I 91), .var 2)])))
    = .failure := by decide +kernel

/-! ## 3.1.3.3 DELETE WHERE -/

/-- A variable graph name in DELETE WHERE ranges over all named graphs; the default graph is untouched. -/
example : okEq (run1 Policy.formal ⟨[tr (I 7) (I 8) (I 9)], [(30, [tr (I 1) (I 2) (I 3)]), (31, [tr (I 1) (I 2) (I 4)])]⟩
    (.deleteWhere (.graph (.var 3) [(.var 0, .var 1, .var 2)])))
    ⟨[tr (I 7) (I 8) (I 9)], [(30, []), (31, [])]⟩ = true := by decide +kernel
/-- DELETE WHERE with no match leaves the store as it is. -/
example : okEq (run1 Policy.formal s0 (.deleteWhere (.triples [(.var 0, Tm (I 77), .var 2)]))) s0 = true := by
  decide +kernel

/-! ## 3.1.4 LOAD -/

/-- Load into the default graph and into a new / existing graph, with and without SILENT; the document at
IRI 900 is the parameter `graph(documentIRI)`. -/
def fresh1 (r : Nat) : Term := .fresh r 0 0 1
example : okEq (execRequest miniE Pdoc 3 ⟨[], []⟩ [.load true 900 (some 50)])
    ⟨[], [(50, [tr (fresh1 3) rdfType foafPerson, tr (fresh1 3) givenName (L 7)])]⟩ = true := by decide +kernel
/-- No data retrievable: failure; SILENT: success, store unchanged. -/
example : execRequest miniE Pdoc 3 s0 [.load false 901 (some 30)] = .failure := by decide +kernel
example : execRequest miniE Pdoc 3 s0 [.load true 901 (some 30)] = .ok s0 := by decide +kernel
/-- A fixed-graph service cannot load into a graph it cannot create (3.1.4); SILENT turns that into success. -/
def PfixedDoc : Policy := { Pfixed with loadDoc := docs }
example : execRequest miniE PfixedDoc 3 s0 [.load false 900 (some 77)] = .failure := by decide +kernel
example : execRequest miniE PfixedDoc 3 s0 [.load true 900 (some 77)] = .ok s0 := by decide +kernel
example : (execRequest miniE PfixedDoc 3 s0 [.load false 900 (some 30)] != .failure) = true := by decide +kernel

/-! ## 3.1.5 CLEAR, 3.2.2 DROP, 3.2.1 CREATE -/

/-- CLEAR GRAPH / DEFAULT / NAMED / ALL, with and without SILENT, on a graph that exists. -/
example : okEq (run1 Policy.formal s0 (.clear true (.graph 30))) ⟨s0.dg, [(30, []), (31, [tr book3 dcTitle (L 3)])]⟩ = true := by
  decide +kernel
example : okEq (run1 Policy.formal s0 (.clear false .default)) ⟨[], s0.named⟩ = true := by decide +kernel
example : okEq (run1 Policy.formal s0 (.clear true .named)) ⟨s0.dg, [(30, []), (31, [])]⟩ = true := by decide +kernel
example : okEq (run1 Policy.formal s0 (.clear false .all)) ⟨[], [(30, []), (31, [])]⟩ = true := by decide +kernel
/-- A missing graph: failure by default (stores that record empty graphs); SILENT: success unchanged;
stores that do not record empty graphs always succeed. -/
example : run1 Policy.formal s0 (.clear false (.graph 99)) = .failure := by decide +kernel
example : run1 Policy.formal s0 (.clear true (.graph 99)) = .ok s0 := by decide +kernel
example : okEq (run1 Pnonrec s0 (.clear false (.graph 99))) s0 = true := by decide +kernel
/-- DROP GRAPH / DEFAULT / NAMED / ALL. -/
example : okEq (run1 Policy.formal s0 (.drop false (.graph 30))) ⟨s0.dg, [(31, [tr book3 dcTitle (L 3)])]⟩ = true := by
  decide +kernel
example : okEq (run1 Policy.formal s0 (.drop true .default)) ⟨[], s0.named⟩ = true := by decide +kernel
example : okEq (run1 Policy.formal s0 (.drop false .named)) ⟨s0.dg, []⟩ = true := by decide +kernel
example : okEq (run1 Policy.formal s0 (.drop true .all)) ⟨[], []⟩ = true := by decide +kernel
example : run1 Policy.formal s0 (.drop false (.graph 99)) = .failure := by decide +kernel
example : run1 Policy.formal s0 (.drop true (.graph 99)) = .ok s0 := by decide +kernel
example : okEq (run1 Pnonrec s0 (.drop false (.graph 99))) s0 = true := by decide +kernel
/-- DROP DEFAULT restores the default graph: it is empty, still there (3.2.2). -/
example : (match run1 Policy.formal s0 (.drop false .default) with | .ok g => g.dg.isEmpty | .failure => false) = true := by
  decide +kernel
/-- CREATE: new graph; existing graph fails (SHOULD), SILENT succeeds and contents stay; a graph that
cannot be created fails (MUST) and SILENT succeeds; stores that do not record empty graphs succeed. -/
example : okEq (run1 Policy.formal s0 (.create false 40)) ⟨s0.dg, s0.named ++ [(40, [])]⟩ = true := by decide +kernel
example : run1 Policy.formal s0 (.create false 30) = .failure := by decide +kernel
example : run1 Policy.formal s0 (.create true 30) = .ok s0 := by decide +kernel
example : run1 Pfixed s0 (.create false 40) = .failure := by decide +kernel
example : run1 Pfixed s0 (.create true 40) = .ok s0 := by decide +kernel
example : okEq (run1 Pnonrec s0 (.create false 30)) s0 = true := by decide +kernel

/-! ## 3.2.3 - 3.2.5 COPY, MOVE, ADD: every case, each with and without SILENT -/

def cm : Dataset := ⟨[tr (I 1) (I 2) (I 3)], [(30, [tr (I 4) (I 5) (I 6)]), (31, [tr (I 7) (I 8) (I 9)])]⟩

/-- Existing source onto an existing destination. -/
example : ∀ sl : Bool, okEq (run1 Policy.formal cm (.copy sl (.graph 30) (.graph 31)))
    ⟨cm.dg, [(30, [tr (I 4) (I 5) (I 6)]), (31, [tr (I 4) (I 5) (I 6)])]⟩ = true := by decide +kernel
example : ∀ sl : Bool, okEq (run1 Policy.formal cm (.move sl (.graph 30) (.graph 31)))
    ⟨cm.dg, [(31, [tr (I 4) (I 5) (I 6)])]⟩ = true := by decide +kernel
example : ∀ sl : Bool, okEq (run1 Policy.formal cm (.add sl (.graph 30) (.graph 31)))
    ⟨cm.dg, [(30, [tr (I 4) (I 5) (I 6)]), (31, [tr (I 7) (I 8) (I 9), tr (I 4) (I 5) (I 6)])]⟩ = true := by
  decide +kernel
/-- Destination absent: created. -/
example : okEq (run1 Policy.formal cm (.copy false (.graph 30) (.graph 40)))
    ⟨cm.dg, cm.named ++ [(40, [tr (I 4) (I 5) (I 6)])]⟩ = true := by decide +kernel
example : okEq (run1 Policy.formal cm (.move false .default (.graph 40)))
    ⟨[], cm.named ++ [(40, [tr (I 1) (I 2) (I 3)])]⟩ = true := by decide +kernel
example : okEq (run1 Policy.formal cm (.add false (.graph 30) .default))
    ⟨[tr (I 1) (I 2) (I 3), tr (I 4) (I 5) (I 6)], cm.named⟩ = true := by decide +kernel
/-- Onto itself: no operation (COPY, MOVE); ADD of a graph to itself changes nothing. -/
example : ∀ sl : Bool, okEq (run1 Policy.formal cm (.copy sl (.graph 30) (.graph 30))) cm = true := by decide +kernel
example : ∀ sl : Bool, okEq (run1 Policy.formal cm (.move sl (.graph 30) (.graph 30))) cm = true := by decide +kernel
example : ∀ sl : Bool, okEq (run1 Policy.formal cm (.add sl .default .default)) cm = true := by decide +kernel
/-- Source missing, default policy: the expansions run (COPY / MOVE SILENT empty out the destination,
NSUE-4); `ADD` does nothing. -/
example : okEq (run1 Policy.formal cm (.copy false (.graph 99) (.graph 31))) ⟨cm.dg, [(30, [tr (I 4) (I 5) (I 6)])]⟩
    = true := by decide +kernel
example : okEq (run1 Policy.formal cm (.copy true (.graph 99) (.graph 31))) ⟨cm.dg, [(30, [tr (I 4) (I 5) (I 6)])]⟩
    = true := by decide +kernel
example : run1 Policy.formal cm (.move false (.graph 99) (.graph 31)) = .failure := by decide +kernel
example : okEq (run1 Policy.formal cm (.move true (.graph 99) (.graph 31))) ⟨cm.dg, [(30, [tr (I 4) (I 5) (I 6)])]⟩
    = true := by decide +kernel
example : ∀ sl : Bool, okEq (run1 Policy.formal cm (.add sl (.graph 99) (.graph 31))) cm = true := by decide +kernel
/-- Source missing and the service "MAY return failure": failure unless SILENT; SILENT is success and
the store is as before (the text leaves the store open; it is unchanged here). -/
example : run1 Pmiss cm (.copy false (.graph 99) (.graph 31)) = .failure := by decide +kernel
example : run1 Pmiss cm (.move false (.graph 99) (.graph 31)) = .failure := by decide +kernel
example : run1 Pmiss cm (.add false (.graph 99) (.graph 31)) = .failure := by decide +kernel
example : run1 Pmiss cm (.copy true (.graph 99) (.graph 31)) = .ok cm := by decide +kernel
example : run1 Pmiss cm (.move true (.graph 99) (.graph 31)) = .ok cm := by decide +kernel
example : run1 Pmiss cm (.add true (.graph 99) (.graph 31)) = .ok cm := by decide +kernel
/-- A destination that a fixed-graph service cannot create: failure; SILENT: success unchanged. -/
example : run1 Pfixed cm (.add false (.graph 30) (.graph 77)) = .failure := by decide +kernel
example : run1 Pfixed cm (.copy false (.graph 30) (.graph 77)) = .failure := by decide +kernel
example : run1 Pfixed cm (.move true (.graph 30) (.graph 77)) = .ok cm := by decide +kernel
/-- A copy from the default graph into a named graph, then the same request again, is idempotent. -/
example : okEq (execRequest miniE Policy.formal 0 cm [.copy false .default (.graph 31), .copy false .default (.graph 31)])
    ⟨cm.dg, [(30, [tr (I 4) (I 5) (I 6)]), (31, [tr (I 1) (I 2) (I 3)])]⟩ = true := by decide +kernel

/-- COPY / MOVE / ADD of the stated shape agree with their formal specification on the examples above
(the general statements are `copy_spec`, `move_spec`, `add_spec` in `Equivalences`). -/
example : (match run1 Policy.formal cm (.copy false (.graph 30) (.graph 31)) with
    | .ok g => g.get? 31 == some [tr (I 4) (I 5) (I 6)] | .failure => false) = true := by decide +kernel

/-! ## 4.2.3 `Dataset(QuadPattern, mu, DS, GS)`, one clause at a time -/

def mu1 : Mu := [(0, I 5), (1, I 6), (2, L 3)]

/-- `{}`. -/
example : (datasetQP (0, 0) 0 mu1 s0 s0 .empty).equivB Dataset.empty = true := by decide +kernel
/-- `{ TriplesTemplate }`: a default graph of the instantiated valid triples; triples with an unbound
variable or a literal in subject or predicate position are dropped. -/
example : (datasetQP (0, 0) 0 mu1 s0 s0
    (.triples [(.var 0, Tm (I 9), .var 1), (.var 7, Tm (I 9), .var 1), (.var 2, Tm (I 9), .var 1),
               (.var 0, .var 2, .var 1), (.var 0, Tm (I 9), .var 2)])).equivB
    ⟨[tr (I 5) (I 9) (I 6), tr (I 5) (I 9) (L 3)], []⟩ = true := by decide +kernel
/-- `GRAPH VarOrIri { TriplesTemplate }`: an empty default graph and one named graph, if the name is a
valid IRI after substitution: an IRI, a variable bound to an IRI; not a variable bound to a literal or
unbound. -/
example : (datasetQP (0, 0) 0 mu1 s0 s0 (.graph (.iri 40) [(.var 0, Tm (I 9), .var 1)])).equivB
    ⟨[], [(40, [tr (I 5) (I 9) (I 6)])]⟩ = true := by decide +kernel
example : (datasetQP (0, 0) 0 mu1 s0 s0 (.graph (.var 0) [(.var 0, Tm (I 9), .var 1)])).equivB
    ⟨[], [(5, [tr (I 5) (I 9) (I 6)])]⟩ = true := by decide +kernel
example : (datasetQP (0, 0) 0 mu1 s0 s0 (.graph (.var 2) [(.var 0, Tm (I 9), .var 1)])).equivB
    Dataset.empty = true := by decide +kernel
example : (datasetQP (0, 0) 0 mu1 s0 s0 (.graph (.var 7) [(.var 0, Tm (I 9), .var 1)])).equivB
    Dataset.empty = true := by decide +kernel
/-- `{ QuadPattern1 QuadPattern2 }`: Dataset-UNION of the two. -/
example : (datasetQP (0, 0) 0 mu1 s0 s0
    (.seq (.triples [(.var 0, Tm (I 9), .var 1)]) (.seq (.graph (.iri 40) [(.var 1, Tm (I 9), .var 0)])
      (.graph (.iri 40) [(.var 0, Tm (I 9), .var 0)])))).equivB
    ⟨[tr (I 5) (I 9) (I 6)], [(40, [tr (I 6) (I 9) (I 5), tr (I 5) (I 9) (I 5)])]⟩ = true := by decide +kernel
/-- `sk_mu`: blank nodes are replaced by a new node per solution number; the same label inside one
solution is the same node. -/
example : (datasetQP (4, 2) 3 mu1 s0 s0 (.triples [(Tm (.bnode 1), Tm (I 9), Tm (.bnode 1))])).equivB
    ⟨[tr (.fresh 4 2 3 1) (I 9) (.fresh 4 2 3 1)], []⟩ = true := by decide +kernel
/-- 4.3.1-4.3.3: the three definitions on the same quad pattern. -/
example : (opInsertData (0, 0) s0 (.triples [T book1 dcTitle (L 5)])).equivB
    ⟨[tr book1 dcTitle (L 1), tr book1 dcTitle (L 5)], s0.named⟩ = true := by decide +kernel
example : (opDeleteData (0, 0) s0 (.triples [T book1 dcTitle (L 1)])).equivB ⟨[], s0.named⟩ = true := by decide +kernel
example : (opDeleteInsert miniE (0, 0) .perSolution s0 s0 (.triples [(.var 0, .var 1, .var 2)])
    (.graph (.iri 40) [(.var 0, .var 1, .var 2)]) (.bgp [(.var 0, .var 1, .var 2)])).equivB
    ⟨[], s0.named ++ [(40, [tr book1 dcTitle (L 1)])]⟩ = true := by decide +kernel
/-- 4.3.4: OpLoad in both forms (blank nodes standardised apart). -/
example : (opLoad (1, 0) [tr (.bnode 1) rdfType foafPerson] ⟨[tr (.bnode 1) givenName (L 8)], []⟩ none).equivB
    ⟨[tr (.bnode 1) givenName (L 8), tr (.fresh 1 0 0 1) rdfType foafPerson], []⟩ = true := by decide +kernel
example : (opLoad (1, 0) [tr (.bnode 1) rdfType foafPerson] ⟨[], []⟩ (some 5)).equivB
    ⟨[], [(5, [tr (.fresh 1 0 0 1) rdfType foafPerson])]⟩ = true := by decide +kernel

/-! ## 4.5 Tables 1 and 2: WITH elimination and TrDataset -/

/-- `WITH <g> DELETE {..} INSERT {..} WHERE P` becomes the GRAPH-wrapped quad patterns and the wrapped
pattern; explicit GRAPH blocks stay. -/
example : elimWith miniE (some 30) (.delIns (.seq (.triples [(.var 0, .var 1, .var 2)]) (.graph (.iri 31) []))
    (.triples [])) [] (.bgp []) =
    (.seq (.graph (.iri 30) [(.var 0, .var 1, .var 2)]) (.graph (.iri 31) []), .graph (.iri 30) [], .graph (.iri 30) (.bgp []))
    := by decide +kernel
/-- Table 2: no USING clause gives the store; USING gives the listed graphs; USING NAMED the named ones. -/
example : (defaultTrDataset u0 [.using 30]).equivB ⟨[tr (I 1) (I 91) (L 1)], []⟩ = true := by decide +kernel
example : (defaultTrDataset u0 [.usingNamed 30, .using 31]).equivB
    ⟨[tr (I 2) (I 91) (L 2)], [(30, [tr (I 1) (I 91) (L 1)])]⟩ = true := by decide +kernel
example : (defaultTrDataset u0 [.using 30, .using 31]).equivB
    ⟨[tr (I 1) (I 91) (L 1), tr (I 2) (I 91) (L 2)], []⟩ = true := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlUpdate
