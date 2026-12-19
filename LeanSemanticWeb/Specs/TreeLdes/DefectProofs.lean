import LeanSemanticWeb.Specs.TreeLdes.Ldes
import LeanSemanticWeb.Specs.TreeLdes.Tree
/-!
  Defect statements for TREE/LDES (batch d13): TREE-LDES-O10, TREE-LDES-O12.
  (TREE-LDES-O9 is the existing theorem `TreeExamples.vocab_diffs`.)
-/

namespace LeanSemanticWeb.Specs.TreeLdes.DefectProofs

open LeanSemanticWeb.Specs.TreeLdes
open LeanSemanticWeb.Specs.TreeLdes.Tree
open LeanSemanticWeb.Specs.TreeLdes.Ldes

def esT : Term := .iri "https://ex.org/stream"
def sh1 : Term := .iri "https://ex.org/shape1"
def sh2 : Term := .iri "https://ex.org/shape2"

/-- A collection with two `tree:shape` statements (own example data). -/
def twoShapes : Dataset :=
  [⟨esT, tree "shape", sh1, none⟩, ⟨esT, tree "shape", sh2, none⟩]

/-- TREE-LDES-O10, TREE 1 vs LDES 4.2: on a collection with two `tree:shape` statements, TREE's
"exactly one" check fails, while LDES gives the two shapes a meaning (their conjunction): the
context has both shapes, a member valid only for the first shape does not conform, and a member
valid for both does.  Depends on the own example dataset `twoShapes` and the abstract validator
chosen in the statement (a parameter in the translation). -/
theorem tree_ldes_o10_shape_exactly_one_vs_and :
    shapeExactlyOne twoShapes esT = false ∧
    (extractContext twoShapes esT "https://ex.org/root").shapes = [sh1, sh2] ∧
    conformsShapes (fun s _ _ => s == sh1) (extractContext twoShapes esT "https://ex.org/root")
      (.iri "https://ex.org/m") [] = false ∧
    conformsShapes (fun _ _ _ => true) (extractContext twoShapes esT "https://ex.org/root")
      (.iri "https://ex.org/m") [] = true := by
  decide +kernel

def collA : Term := .iri "https://ex.org/collA"
def collB : Term := .iri "https://ex.org/collB"
def pageN : String := "https://ex.org/N"

/-- A server whose page `N` has two collections pointing to it with `tree:view` (own data). -/
def serverTwo : Deref := fun u =>
  ⟨u, 200, [], [⟨collA, tree "view", .iri pageN, none⟩, ⟨collB, tree "view", .iri pageN, none⟩]⟩

/-- A server where the collection `C` links `N` by `tree:view` but `N` carries no `tree:view`
triple at all (own data). -/
def serverNoRoot : Deref := fun u =>
  if u = "https://ex.org/C" then ⟨u, 200, [], [⟨.iri "https://ex.org/C", tree "view", .iri pageN, none⟩]⟩
  else ⟨u, 200, [], []⟩

/-- TREE-LDES-O12, LDES 3.1 vs TREE 3: on the same start IRI the two initialisations disagree.
(a) a page matched by two `?s tree:view <>` collections: LDES errors (`ambiguousView`), TREE
silently takes the first collection; (b) start `C` with `C tree:view N` where the page `N` has no
`tree:view` triple: LDES dereferences `N` and succeeds without the root check, TREE restarts at
`N` and fails with `noEntryPoint`.  Depends on the own server data `serverTwo`, `serverNoRoot`. -/
theorem tree_ldes_o12_init_differs :
    (match initRun serverTwo .unordered pageN with
      | .error .ambiguousView => true | _ => false) = true ∧
    (match initTree serverTwo 3 pageN with
      | .ok r => r.collection == collA | _ => false) = true ∧
    (match initRun serverNoRoot .unordered "https://ex.org/C" with
      | .ok _ => true | _ => false) = true ∧
    (match initTree serverNoRoot 3 "https://ex.org/C" with
      | .error .noEntryPoint => true | _ => false) = true := by
  decide +kernel

end LeanSemanticWeb.Specs.TreeLdes.DefectProofs
