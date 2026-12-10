import Lean
import Owl2Verify.SemWeb.Full

/-!
  Axiom audit for the full specification translations (`Owl2Verify.SemWeb.Full.*`).
  Checks EVERY theorem in each module namespace and fails with an error if any
  depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`
  (so no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`).
  Run: `lake env lean AuditAxiomsSemWebFull.lean`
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

#audit_ns Owl2Verify.SemWeb.Full.DirectMapping
#audit_ns Owl2Verify.SemWeb.Full.JsonLdExpand
#audit_ns Owl2Verify.SemWeb.Full.JsonLdRdf
#audit_ns Owl2Verify.SemWeb.Full.OrgDcat
#audit_ns Owl2Verify.SemWeb.Full.OwlDatatypes
#audit_ns Owl2Verify.SemWeb.Full.OwlDirectSemantics
#audit_ns Owl2Verify.SemWeb.Full.OwlMappingRdf
#audit_ns Owl2Verify.SemWeb.Full.OwlProfilesFull
#audit_ns Owl2Verify.SemWeb.Full.OwlRdfBasedFull
#audit_ns Owl2Verify.SemWeb.Full.OwlStructuralFull
#audit_ns Owl2Verify.SemWeb.Full.OwlTime
#audit_ns Owl2Verify.SemWeb.Full.Prov
#audit_ns Owl2Verify.SemWeb.Full.R2rml
#audit_ns Owl2Verify.SemWeb.Full.Rdf12
#audit_ns Owl2Verify.SemWeb.Full.Rdfa
#audit_ns Owl2Verify.SemWeb.Full.Rdfc10
#audit_ns Owl2Verify.SemWeb.Full.RdfConcepts
#audit_ns Owl2Verify.SemWeb.Full.RdfSemanticsFull
#audit_ns Owl2Verify.SemWeb.Full.RifBldCore
#audit_ns Owl2Verify.SemWeb.Full.RifDtb
#audit_ns Owl2Verify.SemWeb.Full.RifFldSwc
#audit_ns Owl2Verify.SemWeb.Full.RifPrd
#audit_ns Owl2Verify.SemWeb.Full.ShaclFull
#audit_ns Owl2Verify.SemWeb.Full.Shex
#audit_ns Owl2Verify.SemWeb.Full.Skos
#audit_ns Owl2Verify.SemWeb.Full.SosaSsn
#audit_ns Owl2Verify.SemWeb.Full.SparqlAlgebra
#audit_ns Owl2Verify.SemWeb.Full.SparqlEntailmentFull
#audit_ns Owl2Verify.SemWeb.Full.SparqlExpressions
#audit_ns Owl2Verify.SemWeb.Full.SparqlUpdate
#audit_ns Owl2Verify.SemWeb.Full.Swrl
#audit_ns Owl2Verify.SemWeb.Full.TurtleFamily
