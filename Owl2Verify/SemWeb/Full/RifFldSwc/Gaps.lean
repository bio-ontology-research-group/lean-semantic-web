import Owl2Verify.SemWeb.Full.RifFldSwc.Swc
/-!
# RIF-FLD and RIF RDF/OWL Compatibility: gap closing

* FLD 2.2: the alphabet's symbols are tagged by their kind, so that the pairwise disjointness of
  `Const`, `Var` and `ArgNames` is a statement about symbols and not only a fact about three
  separate Lean types.
* SWC 4.1: the RIF-OWL DL-combination with the OWL 2 ontologies as an explicit argument.
-/
namespace Owl2Verify.SemWeb.Full.RifFldSwc

namespace Fld

/-- FLD 2.2: a symbol of the alphabet, tagged with the set (Const, Var, ArgNames) it comes from. -/
inductive Symbol (A : Alphabet) where
  | const (c : A.Const)
  | var (v : A.Var)
  | arg (a : A.ArgName)

/-- FLD 2.2: "Const, Var, ArgNames ... pairwise disjoint": no symbol is in two of the sets. -/
theorem symbols_pairwise_disjoint {A : Alphabet} :
    (∀ (c : A.Const) (v : A.Var), Symbol.const c ≠ Symbol.var v) ∧
    (∀ (c : A.Const) (a : A.ArgName), Symbol.const c ≠ Symbol.arg a) ∧
    (∀ (v : A.Var) (a : A.ArgName), Symbol.var v ≠ Symbol.arg a) :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

end Fld

namespace Swc

/-- SWC 4.1 Definition: "A RIF-OWL DL-combination is a pair <R, O>, where R is a RIF-BLD
DL-document formula and O is a set of OWL 2 DL ontologies". The ontologies are a type `Ont` of
OWL 2 ontologies and the predicate `isDLOntology` (OWL 2 Structural Specification, the DL
restrictions) are the arguments. -/
structure DLCombinationP (Ont : Type) (isDLOntology : Ont → Prop) where
  R : RDoc
  O : Ont → Prop
  isDL : isDLDocument R = true
  ontologiesDL : ∀ o, O o → isDLOntology o

/-- The combination of `Swc` is the instance with the placeholder ontologies. -/
def DLCombination.toP (C : DLCombination) : DLCombinationP OWLOntology (fun _ => True) :=
  ⟨C.R, C.O, C.isDL, fun _ _ => trivial⟩

theorem DLCombination.toP_R (C : DLCombination) : C.toP.R = C.R := rfl

end Swc
end Owl2Verify.SemWeb.Full.RifFldSwc
