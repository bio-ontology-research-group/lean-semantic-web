import LeanSemanticWeb.Specs.OboGraphs.Examples
/-!
  LeanSemanticWeb.Specs.OboGraphs.DefectProofs

  Statements of specification defects of OBO Graphs (batch d12): OBO-GRAPHS-O4, O7, O15, OBOG-X1.
  Each theorem is over the existing translation (`Model`, `Owl`, `Examples`).  Where a theorem
  uses a reading or helper defined here, its doc comment says so.
-/

namespace LeanSemanticWeb.Specs.OboGraphs.DefectProofs

open LeanSemanticWeb.Specs.OboGraphs
open LeanSemanticWeb.Specs.OboGraphs.Examples

/-! ## OBO-GRAPHS-O4: how a graph-level context combines with the document's -/

/-- Reading B of "Context objects may be at the level of the graph document or an individual
graph" (helper defined here, not in the module): the graph's context entries are added to the
document's, the graph's winning on a clash (first entries win in the list, as in `Json.lookup`).
The module's own reading (`effectiveContext`) is reading A: the graph's context replaces the
document's. -/
def mergedContext (d : GraphDocument) (g : Graph) : Option Json :=
  match g.context, d.context with
  | some (.obj gs), some (.obj ds) => some (.obj (gs ++ ds))
  | some c, _ => some c
  | none, c => c

/-- Expansion of a document's graphs under reading B (helper defined here). -/
def expandMerged (env : CurieEnv) (d : GraphDocument) : List Graph :=
  d.graphs.map (fun g => g.expandIds env (mergedContext d g))

/-- A document whose context defines `a`, with one graph whose own context defines `b`, and an
edge `a is_a b`. -/
def o4Doc : GraphDocument :=
  ⟨some (.obj [("a", .str "http://x/A")]), none,
   [{ Graph.empty with
      context := some (.obj [("b", .str "http://x/B")])
      edges := [⟨some "a", some "is_a", some "b", none⟩] }]⟩

/-- OBO-GRAPHS-O4 (README-owlmapping.md, "URIs and Context objects"): the two readings of the
sentence (replace, as in the module's `effectiveContext`; merge, defined here) both agree with
the text and with each other when only one level has a context, but on a document with both they
expand the same edge differently: the text leaves the combination open. -/
theorem obo_graphs_o4_context_combination :
    -- only one level present: the readings agree
    (∀ (d : GraphDocument) (g : Graph), g.context = none →
        mergedContext d g = effectiveContext d g) ∧
    -- both present: the same edge gets two different subjects
    (triples (o4Doc.expandIds toyEnv).graphs.head!.edges =
      [(some "a", some "is_a", some "http://x/B")]) ∧
    (triples (expandMerged toyEnv o4Doc).head!.edges =
      [(some "http://x/A", some "is_a", some "http://x/B")]) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro d g h
  simp [mergedContext, effectiveContext, h]

/-! ## OBO-GRAPHS-O7: equivalence sets, name and representative -/

/-- The representative of an equivalence set left unset, as the reference converter does
("not set in the production code"); a `Config` defined here. The module's default configuration
(`defaultConfig`) takes the first node, as the example file equivNodeSetTest.json does. -/
def unsetRepresentative : Config := ⟨fun _ => none, true⟩

/-- OBO-GRAPHS-O7 (README, "Expressive OBO Graphs"): two configurations consistent with the
text (representative the first node, or none) translate the same ontology (the equivNodeSetTest
example) to equivalence sets that differ in `representativeNodeId`; the nodes are the same.  The
second configuration is a helper defined here. -/
theorem obo_graphs_o7_representative :
    ((fromOwl oboVocab defaultConfig ensOnt).1.equivalentNodesSets.map
        (fun s => (s.representativeNodeId, s.nodeIds)) =
      [(some (obo "DOID_0001816"), [obo "DOID_0001816", obo "NCIT_C3088"]),
       (some (obo "DOID_0001816"), [obo "DOID_0001816", obo "Orphanet_263413"])]) ∧
    ((fromOwl oboVocab unsetRepresentative ensOnt).1.equivalentNodesSets.map
        (fun s => (s.representativeNodeId, s.nodeIds)) =
      [(none, [obo "DOID_0001816", obo "NCIT_C3088"]),
       (none, [obo "DOID_0001816", obo "Orphanet_263413"])]) := by
  constructor <;> decide +kernel

/-- Names of the members of the schema's Graph object (from the transcribed schema file). -/
def graphMembers : List String :=
  match graphSubschema with
  | .object _ props => props.map (·.1)
  | _ => []

/-- The two pattern names of the README sentence "Currently two axiom patterns are defined:
equivalenceSet, logicalDefinitionAxiom" (helper defined here, transcribing that sentence). -/
def readmePatternNames : List String := ["equivalenceSet", "logicalDefinitionAxiom"]

/-- OBO-GRAPHS-O7 (README, "Expressive OBO Graphs"): the first pattern name the README gives,
`equivalenceSet`, is not a member of the schema's Graph object (which calls it
`equivalentNodesSets`).  The README's second name is a schema member only in the plural form
`logicalDefinitionAxioms`.  Uses the helpers `graphMembers` and `readmePatternNames`. -/
theorem obo_graphs_o7_name_mismatch :
    ("equivalenceSet" ∈ readmePatternNames) ∧ ("equivalenceSet" ∉ graphMembers) ∧
    ("equivalentNodesSets" ∈ graphMembers) ∧
    ("logicalDefinitionAxiom" ∉ graphMembers) ∧ ("logicalDefinitionAxioms" ∈ graphMembers) := by
  decide +kernel

/-! ## OBO-GRAPHS-O15: only two patterns named, four defined -/

/-- OBO-GRAPHS-O15 (README, "Expressive OBO Graphs"): the schema's Graph has four expressive
members, two of which (`domainRangeAxioms`, `propertyChainAxioms`) the README sentence "Currently
two axiom patterns are defined" does not name, and the mapping translates ontologies into
non-empty values of both (existing `abox_domains`, `abox_chains`).  Uses the helper
`graphMembers`. -/
theorem obo_graphs_o15_four_patterns :
    (graphMembers.drop 5 =
      ["equivalentNodesSets", "logicalDefinitionAxioms", "domainRangeAxioms",
       "propertyChainAxioms"]) ∧
    aboxGraph.domainRangeAxioms.length = 2 ∧ aboxGraph.propertyChainAxioms.length = 2 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · have := abox_domains; simpa using congrArg List.length this
  · have := abox_chains; simpa using congrArg List.length this

/-! ## OBOG-X1: `sub` in allValuesFromEdges, `subj` elsewhere -/

/-- OBOG-X1 (README-owlmapping.md, "Handling of universal axioms" against "Edges"): the same
Edge object written the way the allValuesFromEdges example writes it (`sub: C`) keeps its
subject on decoding, written the way every other example of the document writes it (`subj: C`)
it loses it: the document's two forms of an edge are not both right.  Uses `Examples.edgeJ`
(a JSON builder of the module's examples). -/
theorem obog_x1_sub_vs_subj :
    (decodeEdge (edgeJ "sub" "C" "P" "D")).sub = some "C" ∧
    (decodeEdge (edgeJ "subj" "C" "P" "D")).sub = none ∧
    (decodeEdge (edgeJ "sub" "C" "P" "D")).pred = (decodeEdge (edgeJ "subj" "C" "P" "D")).pred := by
  decide +kernel

end LeanSemanticWeb.Specs.OboGraphs.DefectProofs
