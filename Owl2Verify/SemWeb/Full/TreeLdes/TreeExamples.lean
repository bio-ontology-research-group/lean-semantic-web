import Owl2Verify.SemWeb.Full.TreeLdes.Tree
import Owl2Verify.SemWeb.Full.TreeLdes.Search
/-!
  Owl2Verify.SemWeb.Full.TreeLdes.TreeExamples

  The TREE document's own examples, checked against the translation.  Pages are written as
  quad lists by hand from the Turtle in the document (no Turtle parser); servers are small
  `Deref` tables.  Expected values are read from the document's text.
-/

namespace Owl2Verify.SemWeb.Full.TreeLdes.TreeExamples
open Owl2Verify.SemWeb.Full.TreeLdes
open Owl2Verify.SemWeb.Full.TreeLdes.Tree
open Owl2Verify.SemWeb.Full.TreeLdes.Search

def exNs : String := "https://example.org/"
def ex (l : String) : Term := .iri (exNs ++ l)
def rdfsLabel : Term := .iri "http://www.w3.org/2000/01/rdf-schema#label"
def rdfsComment : Term := .iri "http://www.w3.org/2000/01/rdf-schema#comment"
def q (s p o : Term) : Quad := ⟨s, p, o, none⟩
def qg (s p o g : Term) : Quad := ⟨s, p, o, some g⟩
def plain (s : String) : Term := strLit s

/-! ## 1 Overview, first example: a simple collection -/

def overview1 : Dataset :=
  [ q (ex "Collection1") rdfType (tree "Collection"),
    q (ex "Collection1") rdfsLabel (.lit "A Collection of subjects" (rdfNs ++ "langString") (some "en")),
    q (ex "Collection1") (tree "member") (ex "Subject1"),
    q (ex "Collection1") (tree "member") (ex "Subject2"),
    q (ex "Subject1") rdfType (ex "Subject"),
    q (ex "Subject1") rdfsLabel (plain "Subject 1"),
    q (ex "Subject1") (ex "value") (intLit 1),
    q (ex "Subject2") rdfType (ex "Subject"),
    q (ex "Subject2") rdfsLabel (plain "Subject 2"),
    q (ex "Subject2") (ex "value") (intLit 2) ]

/-- No shape: nothing extra, nothing excluded. -/
def noShape : ExtractEnv := ⟨fun _ _ => [], fun _ => false⟩

theorem overview1_members : memberFocus overview1 (ex "Collection1") = [ex "Subject1", ex "Subject2"] := by
  decide +kernel

/-- 4 item 1: the member `ex:Subject1` is its three quads. -/
theorem overview1_subject1 :
    inBandQuads noShape overview1 (ex "Subject1") =
      [ q (ex "Subject1") rdfType (ex "Subject"),
        q (ex "Subject1") rdfsLabel (plain "Subject 1"),
        q (ex "Subject1") (ex "value") (intLit 1) ] := by
  decide +kernel

/-! ## 1 Overview, second example: a paginated collection -/

def node1Page : Dataset :=
  [ q (ex "Collection1") rdfType (tree "Collection"),
    q (ex "Collection1") (tree "view") (ex "Node1"),
    q (ex "Collection1") (tree "member") (ex "Subject1"),
    q (ex "Collection1") (tree "member") (ex "Subject2"),
    q (ex "Node1") rdfType (tree "Node"),
    q (ex "Node1") (tree "relation") (ex "R1"),
    q (ex "Node1") (tree "relation") (ex "R2"),
    q (ex "Node1") (tree "relation") (ex "R3"),
    q (ex "R1") rdfType (tree "GreaterThanOrEqualToRelation"),
    q (ex "R1") (tree "node") (ex "Node3"),
    q (ex "R1") (tree "value") (intLit 3),
    q (ex "R1") (tree "path") (ex "value"),
    q (ex "R2") rdfType (tree "LessThanRelation"),
    q (ex "R2") (tree "node") (ex "Node3"),
    q (ex "R2") (tree "value") (intLit 10),
    q (ex "R2") (tree "remainingItems") (intLit 7),
    q (ex "R2") (tree "path") (ex "value"),
    q (ex "R3") rdfType (tree "GreaterThanOrEqualToRelation"),
    q (ex "R3") (tree "node") (ex "Node4"),
    q (ex "R3") (tree "value") (intLit 10),
    q (ex "R3") (tree "remainingItems") (intLit 10),
    q (ex "R3") (tree "path") (ex "value"),
    q (ex "Subject1") rdfType (ex "Subject"),
    q (ex "Subject1") rdfsLabel (plain "Subject 1"),
    q (ex "Subject1") (ex "value") (intLit 1),
    q (ex "Subject2") rdfType (ex "Subject"),
    q (ex "Subject2") rdfsLabel (plain "Subject 2"),
    q (ex "Subject2") (ex "value") (intLit 2) ]

/-- A small server: `Node1` serves the page above, `Node3` and `Node4` are empty pages. -/
def server1 : Deref := fun u =>
  if u = exNs ++ "Node1" then ⟨u, 200, [], node1Page⟩ else ⟨u, 200, [], []⟩

def resp1 : Response := server1 (exNs ++ "Node1")

/-- 5: three relations are extracted from the page. -/
theorem node1_relations :
    (relationsOf resp1).map (·.id) = [ex "R1", ex "R2", ex "R3"] := by decide +kernel

theorem node1_kinds :
    (relationsOf resp1).map (·.kind) = [some .gte, some .lt, some .gte] := by decide +kernel

/-- 5, 8.2.2: `tree:remainingItems` of R2 and R3. -/
theorem node1_remaining :
    (relationsOf resp1).map remainingItems = [none, some 7, some 10] := by decide +kernel

theorem node1_paths :
    (relationsOf resp1).map (·.path) = [some (.pred (ex "value")), some (.pred (ex "value")),
      some (.pred (ex "value"))] := by decide +kernel

/-- 3 (root node case): starting from `ex:Node1`, the page links the collection with
`tree:view`, so `ex:Node1` is the root and `ex:Collection1` the collection. -/
theorem node1_init :
    (match initTree server1 2 (exNs ++ "Node1") with
     | .ok r => some (r.collection, r.root) | .error _ => none) =
      some (ex "Collection1", exNs ++ "Node1") := by decide +kernel

/-- 5: without pruning, the client visits Node1, then Node3 and Node4 (each once). -/
theorem node1_traverse_all :
    (traverse server1 (fun _ _ => false) 10 [] [exNs ++ "Node1"]).map Prod.fst =
      [exNs ++ "Node1", exNs ++ "Node3", exNs ++ "Node4"] := by decide +kernel

/-- Comparison for the examples: the reference order with identity normalisation and a small
date-time table (the lexical forms of the examples, read as UTC seconds since 2024-01-01). -/
def dtTable : String → Option (Int × Bool)
  | "2024-12-16T12:00:00Z" => some (30024000, true)
  | "2025-01-01T00:00:00Z" => some (31622400, true)
  | "2024-12-16T12:00:00" => some (30024000, false)
  | "2024-12-17T00:00:00Z" => some (30067200, true)
  | "2024-12-17T12:00:00Z" => some (30110400, true)
  | _ => none

def cmpEx : Cmp := ⟨id, refOrder id dtTable, fun _ _ => false, fun _ _ => false⟩

/-- "ex:R2 ... This is useful for a client that is looking for a value 10 or greater": a client
that wants values ≥ 10 prunes the node whose relations (R1 AND R2) admit only values < 10, and
follows R3 to Node4. -/
def pruneGe10 (_n : String) (rels : List Rel) : Bool :=
  rels.any fun r => r.kind == some .lt && r.values.any fun v => cmpEx.order v (intLit 10) != some .gt

theorem node1_traverse_ge10 :
    (traverse server1 pruneGe10 10 [] [exNs ++ "Node1"]).map Prod.fst =
      [exNs ++ "Node1", exNs ++ "Node4"] := by decide +kernel

/-- 6: AND of R1 (≥ 3) and R2 (< 10) on values 5, 12 and 2. -/
theorem node3_and :
    (sat cmpEx .gte (intLit 5) (intLit 3) && sat cmpEx .lt (intLit 5) (intLit 10)) = true ∧
    (sat cmpEx .gte (intLit 12) (intLit 3) && sat cmpEx .lt (intLit 12) (intLit 10)) = false ∧
    (sat cmpEx .gte (intLit 2) (intLit 3) && sat cmpEx .lt (intLit 2) (intLit 10)) = false := by
  decide +kernel

/-! ## 6 The pruning example -/

def dctCreated : Term := .iri "http://purl.org/dc/terms/created"
def dctTitle : Term := .iri "http://purl.org/dc/terms/title"

def prunePage : Dataset :=
  [ q (ex "page") (tree "relation") (.bnode "r1"),
    q (ex "page") (tree "relation") (.bnode "r2"),
    q (.bnode "r1") rdfType (tree "GreaterThanRelation"),
    q (.bnode "r1") (tree "node") (ex "Node2"),
    q (.bnode "r1") (tree "path") dctCreated,
    q (.bnode "r1") (tree "value") (dtLit "2024-12-16T12:00:00Z"),
    q (.bnode "r2") rdfType (tree "SubstringRelation"),
    q (.bnode "r2") (tree "node") (ex "Node2"),
    q (.bnode "r2") (tree "path") dctTitle,
    q (.bnode "r2") (tree "value") (plain "osa") ]

def pruneResp : Response := ⟨exNs ++ "page", 200, [], prunePage⟩
def r1 : Rel := readRel prunePage (.bnode "r1")
def r2 : Rel := readRel prunePage (.bnode "r2")

theorem prune_kinds : (relationsOf pruneResp).map (·.kind) = [some .gt, some .substring] := by
  decide +kernel

/-- "later in time than the given timestamp and will have the provided substring in the title":
a member created 2025-01-01 titled "Mimosa" satisfies both relations; the same timestamp without
timezone ("2024-12-16T12:00:00", a 28-hour period) is neither greater nor less-or-equal; an
instant 12 hours later is still inside the period (indeterminate), one 24 hours later is
greater. -/
theorem prune_sat :
    sat cmpEx .gt (dtLit "2025-01-01T00:00:00Z") (dtLit "2024-12-16T12:00:00Z") = true ∧
    sat cmpEx .substring (plain "Mimosa") (plain "osa") = true ∧
    sat cmpEx .gt (dtLit "2024-12-16T12:00:00") (dtLit "2024-12-16T12:00:00Z") = false ∧
    sat cmpEx .lte (dtLit "2024-12-16T12:00:00") (dtLit "2024-12-16T12:00:00Z") = false ∧
    sat cmpEx .gt (dtLit "2024-12-17T00:00:00Z") (dtLit "2024-12-16T12:00:00") = false ∧
    sat cmpEx .gt (dtLit "2024-12-17T12:00:00Z") (dtLit "2024-12-16T12:00:00") = true := by
  decide +kernel

/-- Member values for the readings: a member `m2` with two titles, one with the substring and one
without. -/
def valsEx : Vals := fun m r =>
  if m = ex "m2" ∧ r.pathNode = some dctTitle then [plain "Mimosa", plain "Rose"] else []

/-- Observation 1: the two sentences of section 6 give different conditions: with two titles,
"each term MUST satisfy" fails while "at least one ... will fulfill" holds. -/
theorem readings_differ :
    HoldsSome cmpEx valsEx r2 (ex "m2") ∧ ¬ HoldsEach cmpEx valsEx r2 (ex "m2") := by
  have hk : r2.kind = some .substring := by decide +kernel
  have hv : r2.values = [plain "osa"] := by decide +kernel
  have hm : valsEx (ex "m2") r2 = [plain "Mimosa", plain "Rose"] := by
    simp only [valsEx]; decide +kernel
  constructor
  · refine ⟨.substring, hk, plain "Mimosa", by rw [hm]; simp, ?_⟩
    intro ref href; rw [hv] at href; simp at href; subst href; decide +kernel
  · intro ⟨k, hk', hall⟩
    rw [hk] at hk'; cases hk'
    have := hall (plain "Rose") (by rw [hm]; simp) (plain "osa") (by rw [hv]; simp)
    revert this; decide +kernel

/-- 6, the path-matching example: "a tree:path on (rdfs:label [sh:alternativePath rdfs:comment])
will be useful when the client is tasked to filter on rdfs:comment".  As written, the
alternative path has a single IRI instead of a list of at least two paths, so it is not a
well-formed SHACL path (Observation 4); the intended alternative `[sh:alternativePath
(rdfs:label rdfs:comment)]` is relevant to `rdfs:comment`. -/
def pathAsWritten : Dataset :=
  [ q (.bnode "l1") (rdf "first") rdfsLabel, q (.bnode "l1") (rdf "rest") (.bnode "l2"),
    q (.bnode "l2") (rdf "first") (.bnode "a"), q (.bnode "l2") (rdf "rest") (rdf "nil"),
    q (.bnode "a") (sh "alternativePath") rdfsComment ]

def pathIntended : Dataset :=
  [ q (.bnode "a") (sh "alternativePath") (.bnode "l1"),
    q (.bnode "l1") (rdf "first") rdfsLabel, q (.bnode "l1") (rdf "rest") (.bnode "l2"),
    q (.bnode "l2") (rdf "first") rdfsComment, q (.bnode "l2") (rdf "rest") (rdf "nil") ]

theorem path_as_written_malformed : readPath pathAsWritten 10 (.bnode "l1") = none := by
  decide +kernel

theorem path_intended :
    readPath pathIntended 10 (.bnode "a") = some (.alt (.pred rdfsLabel) (.pred rdfsComment)) ∧
    pathMentions rdfsComment (.alt (.pred rdfsLabel) (.pred rdfsComment)) = true := by
  decide +kernel

/-- SHACL path evaluation on a small graph: inverse, sequence and closure. -/
def chain : List (Term × Term × Term) :=
  [(ex "a", ex "p", ex "b"), (ex "b", ex "p", ex "c"), (ex "c", ex "q", ex "d")]

theorem evalPath_checks :
    evalPath chain (.seq (.pred (ex "p")) (.pred (ex "p"))) (ex "a") = [ex "c"] ∧
    evalPath chain (.inv (.pred (ex "p"))) (ex "b") = [ex "a"] ∧
    evalPath chain (.oneOrMore (.pred (ex "p"))) (ex "a") = [ex "b", ex "c"] ∧
    evalPath chain (.zeroOrMore (.pred (ex "p"))) (ex "a") = [ex "a", ex "b", ex "c"] := by
  decide +kernel

/-! ## 3 Initialization from a collection IRI (7.2 example) -/

def colIri : String := "https://example.org/#Collection"
def n1Iri : String := "https://example.org/Node1"

def timeColPage : Dataset :=
  [ q (.iri colIri) rdfType (tree "Collection"),
    q (.iri colIri) (tree "view") (.iri n1Iri) ]

def timeNodePage : Dataset :=
  [ q (.iri colIri) (tree "view") (.iri n1Iri),
    q (.iri n1Iri) rdfType (tree "Node") ]

/-- The collection IRI dereferences (fragment dropped) to `https://example.org/`. -/
def server2 : Deref := fun u =>
  if u = colIri then ⟨"https://example.org/", 200, [], timeColPage⟩
  else if u = n1Iri then ⟨n1Iri, 200, [], timeNodePage⟩
  else ⟨u, 404, [], []⟩

/-- 3 step 1: the page IRI differs from the root, so the client dereferences the root and
restarts; step 2 then confirms the root. -/
theorem init_from_collection :
    (match initTree server2 3 colIri with
     | .ok r => some (r.collection, r.root) | .error _ => none) =
      some (.iri colIri, n1Iri) := by decide +kernel

theorem init_from_root :
    (match initTree server2 3 n1Iri with
     | .ok r => some (r.collection, r.root) | .error _ => none) =
      some (.iri colIri, n1Iri) := by decide +kernel

theorem init_unknown :
    (match initTree server2 3 "https://example.org/other" with
     | .ok _ => false | .error e => e == .noEntryPoint) = true := by decide +kernel

/-! ## 7 Search forms -/

def tilesTemplate : String := "https://tiles.openplanner.team/planet/20201103-095900/{z}/{x}/{y}"

def tilesPage : Dataset :=
  let n := Term.iri "https://tiles.openplanner.team/planet/"
  [ q n rdfType (tree "Node"),
    q n (tree "search") (.bnode "f"),
    q (.bnode "f") rdfType (hydra "IriTemplate"),
    q (.bnode "f") (hydra "template") (plain tilesTemplate),
    q (.bnode "f") (hydra "variableRepresentation") (hydra "BasicRepresentation"),
    q (.bnode "f") (hydra "mapping") (.bnode "mx"),
    q (.bnode "f") (hydra "mapping") (.bnode "my"),
    q (.bnode "f") (hydra "mapping") (.bnode "mz"),
    q (.bnode "mx") (hydra "variable") (plain "x"),
    q (.bnode "mx") (hydra "property") longitudeTile,
    q (.bnode "mx") (hydra "required") (boolLit true),
    q (.bnode "my") (hydra "variable") (plain "y"),
    q (.bnode "my") (hydra "property") latitudeTile,
    q (.bnode "my") (hydra "required") (boolLit true),
    q (.bnode "mz") (hydra "variable") (plain "z"),
    q (.bnode "mz") (hydra "property") zoom,
    q (.bnode "mz") (hydra "required") (boolLit true) ]

def tileVals (x y z : String) : Term → Option String := fun p =>
  if p = longitudeTile then some x else if p = latitudeTile then some y
  else if p = zoom then some z else none

/-- 7.1: the form is read from the page and filled with x = 1, y = 2, z = 3. -/
theorem tiles_fill :
    ((searchForms tilesPage (.iri "https://tiles.openplanner.team/planet/")).map fun f =>
      fillForm id f (tileVals "1" "2" "3")) =
      [some "https://tiles.openplanner.team/planet/20201103-095900/3/1/2"] := by decide +kernel

/-- `hydra:required`: a missing zoom value makes filling fail. -/
theorem tiles_required :
    ((searchForms tilesPage (.iri "https://tiles.openplanner.team/planet/")).map fun f =>
      fillForm id f (fun p => if p = zoom then none else tileVals "1" "2" "3" p)) = [none] := by
  decide +kernel

/-- 7.1: "on zoom level 0, there's 1 tile, on zoom level 1, there are 4 tiles". -/
theorem tiles_counts : tilesAtZoom 0 = 1 ∧ tilesAtZoom 1 = 4 := by decide

/-- Observation 8: the only tile of zoom level 0 is valid but its parameters are not positive. -/
theorem tiles_zero : ValidTile 0 0 0 ∧ ¬ PositiveParams 0 0 0 := by
  unfold ValidTile PositiveParams; decide

/-- 7.2: the time search form (template `https://example.org/{generatedAt}`). -/
def timeForm : SearchForm :=
  { template := "https://example.org/{generatedAt}", representation := some (hydra "BasicRepresentation")
    mappings := [⟨"generatedAt", timeQuery, true,
                  some (.iri "http://www.w3.org/ns/prov#generatedAtTime")⟩] }

theorem time_fill :
    fillForm id timeForm (fun p => if p = timeQuery then some "2020-01-01T00:00:00Z" else none) =
      some "https://example.org/2020-01-01T00:00:00Z" := by decide +kernel

/-- RFC 6570 form-style query expansion (used by TPF): `{?s,p,o}` with only `s` set. -/
theorem query_expand :
    expand id [("s", "http://example.org/topic")] "http://example.org/example{?s,p,o}" =
      "http://example.org/example?s=http://example.org/topic" := by decide +kernel

/-! ## 8 Vocabulary -/

theorem relation_subclasses : relationSubclasses.length = 10 := by decide

/-- Observation 9 (vocabulary file vs document): the properties whose domain or range differ. -/
theorem vocab_diffs :
    vocabDiffs = ["remainingItems", "value", "path", "search", "conditionalImport", "zoom",
      "longitudeTile", "latitudeTile", "timeQuery"] := by decide +kernel

/-- Read as constraints, the document's domain/range declarations flag its own overview example:
the three `tree:node` objects (`ex:Node3`, `ex:Node4`) are not typed `tree:Node` on the page. -/
theorem overview2_domain_range :
    (domainRangeViolations specProps node1Page).map (·.s) = [ex "R1", ex "R2", ex "R3"] := by
  decide +kernel


/-! ## 2 Definitions: a search tree built from the overview's second example -/

/-- Node1 (root, members Subject1 and Subject2) links Node3 (by R1 and R2) and Node4 (by R3);
Node3 and Node4 are given one member each (the document does not show their pages). -/
def tree1 : SearchTree :=
  { root := exNs ++ "Node1"
    nodes := [exNs ++ "Node1", exNs ++ "Node3", exNs ++ "Node4"]
    membersAt := fun n => if n = exNs ++ "Node1" then [ex "Subject1", ex "Subject2"]
      else if n = exNs ++ "Node3" then [ex "Subject5"] else if n = exNs ++ "Node4" then [ex "Subject12"]
      else []
    relsAt := fun n => if n = exNs ++ "Node1" then relationsOf resp1 else [] }

def col1 : Collection := ⟨ex "Collection1", [ex "Subject1", ex "Subject2", ex "Subject5", ex "Subject12"]⟩

/-- 2: every non-root node has exactly one parent ("through one or more relations": Node3 has two
relations from Node1 but one parent), and the tree is complete for the collection. -/
theorem tree1_wf :
    tree1.parents (exNs ++ "Node3") = [exNs ++ "Node1"] ∧
    (∀ n ∈ tree1.nodes, n ≠ tree1.root → (tree1.parents n).length = 1) ∧
    (∀ m ∈ col1.members, m ∈ tree1.subtreeMembers tree1.root) ∧
    tree1.subtreeMembers (exNs ++ "Node3") = [ex "Subject5"] := by
  decide +kernel

/-- A second parent breaks the one-parent rule. -/
def r9 : Rel := ⟨ex "R9", [], [exNs ++ "Node3"], none, none, [], none⟩

def tree2 : SearchTree :=
  { root := tree1.root, nodes := tree1.nodes, membersAt := tree1.membersAt
    relsAt := fun n => if n = exNs ++ "Node1" then relationsOf resp1
      else if n = exNs ++ "Node4" then [r9] else [] }

theorem tree2_not_one_parent : (tree2.parents (exNs ++ "Node3")).length = 2 := by decide +kernel

end Owl2Verify.SemWeb.Full.TreeLdes.TreeExamples
