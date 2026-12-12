import Owl2Verify.SemWeb.Full.Bfo.OwlAxioms

/-!
# BFO 2020: the whole first-order theory

The thirteen CLIF modules of `21838-2/common-logic/` together form the first-order
axiomatisation of BFO 2020 (the README of that directory lists exactly these thirteen
sub-theories). `BFO2020 M` says that `M` satisfies all of them. The temporalized-relations
profile (`temporalized-relations.cl`, present both in `common-logic/` and in
`common-logic/profiles/`, byte-identical) is the bridge to the binary relations of the OWL
version; `BFO2020T M` adds it.

Several axioms occur in more than one module (14 labels, 342 occurrences, 328 distinct
axioms). Each is defined once, in the first module of the import chain that contains it.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- `M` is a model of the thirteen core CLIF modules of BFO 2020. -/
structure BFO2020 (M : Interp D) : Prop where
  /-- `universal-declaration.cl` -/
  ud : UniversalDeclaration M
  /-- `existence-instantiation.cl` -/
  ei : ExistenceInstantiation M
  /-- `continuant-mereology.cl` -/
  cm : ContinuantMereology M
  /-- `occurrent-mereology.cl` -/
  om : OccurrentMereology M
  /-- `temporal-region.cl` -/
  tr : TemporalRegion M
  /-- `order.cl` -/
  ord : Order M
  /-- `spatial.cl` -/
  sp : Spatial M
  /-- `spatiotemporal.cl` -/
  st : Spatiotemporal M
  /-- `material-entity.cl` -/
  me : MaterialEntity M
  /-- `specific-dependency.cl` -/
  sd : SpecificDependency M
  /-- `generic-dependence.cl` -/
  gd : GenericDependence M
  /-- `participation.cl` -/
  pa : Participation M
  /-- `history.cl` -/
  hi : History M

/-- `M` is a model of the core theory and of the temporalized-relations profile. -/
structure BFO2020T (M : TInterp D) : Prop where
  /-- the thirteen core modules -/
  core : BFO2020 M.toInterp
  /-- `temporalized-relations.cl` -/
  temporalized : Temporalized M

/-- The core modules with their axiom labels, in file order. -/
def coreModuleLabels : List (String × List String) :=
  [("universal-declaration.cl", UniversalDeclaration.labels),
   ("existence-instantiation.cl", ExistenceInstantiation.labels),
   ("continuant-mereology.cl", ContinuantMereology.labels),
   ("occurrent-mereology.cl", OccurrentMereology.labels),
   ("temporal-region.cl", TemporalRegion.labels),
   ("order.cl", Order.labels),
   ("spatial.cl", Spatial.labels),
   ("spatiotemporal.cl", Spatiotemporal.labels),
   ("material-entity.cl", MaterialEntity.labels),
   ("specific-dependency.cl", SpecificDependency.labels),
   ("generic-dependence.cl", GenericDependence.labels),
   ("participation.cl", Participation.labels),
   ("history.cl", History.labels)]

/-- All axiom occurrences of the core modules. -/
def allCoreLabels : List String := (coreModuleLabels.map (·.2)).flatten

theorem allCoreLabels_length : allCoreLabels.length = 342 := by decide +kernel

/-- The labels that occur in more than one core module (the shared axioms), as stated by the
    files themselves. -/
def sharedLabels : List String :=
  ["acg-1", "adm-1", "cgn-1", "fmm-1", "miz-1", "njq-1", "owb-1", "qaf-1", "qga-1", "qnf-1",
   "qqv-1", "rzv-1", "suk-1", "uns-1"]

/-- Each shared label occurs exactly twice. -/
theorem sharedLabels_twice :
    sharedLabels.all (fun l => allCoreLabels.count l == 2) = true := by decide +kernel

/-- Every other label occurs exactly once. -/
theorem other_labels_once :
    allCoreLabels.all (fun l => sharedLabels.contains l || allCoreLabels.count l == 1) = true := by
  decide +kernel

/-- Hence the core theory has 342 - 14 = 328 distinct axioms. -/
theorem distinct_core_axioms : allCoreLabels.eraseDups.length = 328 := by decide +kernel

/-- The temporalized profile has 37 axioms, none shared with the core modules. -/
theorem temporalized_disjoint :
    Temporalized.labels.all (fun l => !allCoreLabels.contains l) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Bfo
