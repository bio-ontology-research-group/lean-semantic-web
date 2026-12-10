import Lean
import Owl2Verify

/-!
  Axiom audit for the Semantic Web extension modules (`Owl2Verify.SemWeb.*`).
  Checks EVERY theorem in each module namespace and fails with an error if any
  depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`
  (so no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`).
  Run: `lake env lean AuditAxiomsSemWeb.lean`
-/

open Lean Elab Command in
elab "#audit_ns " ns:ident : command => do
  let env ← getEnv
  let pre := ns.getId
  let mut n := 0
  let mut bad := 0
  for (name, ci) in env.constants.toList do
    if pre.isPrefixOf name && !name.isInternal && (ci matches .thmInfo _) then
      let axs ← liftCoreM (Lean.collectAxioms name)
      n := n + 1
      for a in axs do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
          bad := bad + 1
          logError m!"forbidden axiom {a} in {name}"
  if n == 0 then throwError "no theorems found in {pre}"
  logInfo m!"{pre}: {n} theorems checked, {bad} forbidden axiom uses"

#audit_ns Owl2Verify.SemWeb.OwlProfiles
#audit_ns Owl2Verify.SemWeb.OwlRdfBased
#audit_ns Owl2Verify.SemWeb.OwlStructural
#audit_ns Owl2Verify.SemWeb.RdfModel
#audit_ns Owl2Verify.SemWeb.RdfSemantics
#audit_ns Owl2Verify.SemWeb.Rif
#audit_ns Owl2Verify.SemWeb.Shacl
#audit_ns Owl2Verify.SemWeb.SparqlEntailment
#audit_ns Owl2Verify.SemWeb.SparqlQuery
#audit_ns Owl2Verify.SemWeb.Vocabularies
