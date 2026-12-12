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

#audit_ns Owl2Verify.SemWeb.Full.ActivityPub
#audit_ns Owl2Verify.SemWeb.Full.ActivityStreams
#audit_ns Owl2Verify.SemWeb.Full.Csvw
#audit_ns Owl2Verify.SemWeb.Full.DataCube
#audit_ns Owl2Verify.SemWeb.Full.DcTerms
#audit_ns Owl2Verify.SemWeb.Full.DidCore
#audit_ns Owl2Verify.SemWeb.Full.DirectMapping
#audit_ns Owl2Verify.SemWeb.Full.GeoSparql
#audit_ns Owl2Verify.SemWeb.Full.Grddl
#audit_ns Owl2Verify.SemWeb.Full.HtmlRdfa
#audit_ns Owl2Verify.SemWeb.Full.IriLang
#audit_ns Owl2Verify.SemWeb.Full.JsonLdExpand
#audit_ns Owl2Verify.SemWeb.Full.JsonLdExtras
#audit_ns Owl2Verify.SemWeb.Full.JsonLdFraming
#audit_ns Owl2Verify.SemWeb.Full.JsonLdRdf
#audit_ns Owl2Verify.SemWeb.Full.Ldn
#audit_ns Owl2Verify.SemWeb.Full.Ldp
#audit_ns Owl2Verify.SemWeb.Full.N3
#audit_ns Owl2Verify.SemWeb.Full.OboFormat
#audit_ns Owl2Verify.SemWeb.Full.Odrl
#audit_ns Owl2Verify.SemWeb.Full.OrgDcat
#audit_ns Owl2Verify.SemWeb.Full.OwlConformance
#audit_ns Owl2Verify.SemWeb.Full.OwlDatatypes
#audit_ns Owl2Verify.SemWeb.Full.OwlDirectSemantics
#audit_ns Owl2Verify.SemWeb.Full.OwlManchester
#audit_ns Owl2Verify.SemWeb.Full.OwlMappingRdf
#audit_ns Owl2Verify.SemWeb.Full.OwlProfilesFull
#audit_ns Owl2Verify.SemWeb.Full.OwlRdfBasedFull
#audit_ns Owl2Verify.SemWeb.Full.OwlRlRif
#audit_ns Owl2Verify.SemWeb.Full.OwlStructuralFull
#audit_ns Owl2Verify.SemWeb.Full.OwlTime
#audit_ns Owl2Verify.SemWeb.Full.OwlXml
#audit_ns Owl2Verify.SemWeb.Full.Powder
#audit_ns Owl2Verify.SemWeb.Full.Prov
#audit_ns Owl2Verify.SemWeb.Full.ProvN
#audit_ns Owl2Verify.SemWeb.Full.R2rml
#audit_ns Owl2Verify.SemWeb.Full.Rdf12
#audit_ns Owl2Verify.SemWeb.Full.Rdf12Syntax
#audit_ns Owl2Verify.SemWeb.Full.RdfConcepts
#audit_ns Owl2Verify.SemWeb.Full.RdfMisc
#audit_ns Owl2Verify.SemWeb.Full.RdfSchema
#audit_ns Owl2Verify.SemWeb.Full.RdfSemanticsFull
#audit_ns Owl2Verify.SemWeb.Full.RdfXml
#audit_ns Owl2Verify.SemWeb.Full.Rdfa
#audit_ns Owl2Verify.SemWeb.Full.Rdfc10
#audit_ns Owl2Verify.SemWeb.Full.RifBldCore
#audit_ns Owl2Verify.SemWeb.Full.RifDtb
#audit_ns Owl2Verify.SemWeb.Full.RifFldSwc
#audit_ns Owl2Verify.SemWeb.Full.RifPrd
#audit_ns Owl2Verify.SemWeb.Full.Rml
#audit_ns Owl2Verify.SemWeb.Full.Shacl12
#audit_ns Owl2Verify.SemWeb.Full.ShaclAf
#audit_ns Owl2Verify.SemWeb.Full.ShaclFull
#audit_ns Owl2Verify.SemWeb.Full.ShapeSyntax
#audit_ns Owl2Verify.SemWeb.Full.Shex
#audit_ns Owl2Verify.SemWeb.Full.Skos
#audit_ns Owl2Verify.SemWeb.Full.SolidWac
#audit_ns Owl2Verify.SemWeb.Full.SosaSsn
#audit_ns Owl2Verify.SemWeb.Full.Sparql12
#audit_ns Owl2Verify.SemWeb.Full.SparqlAlgebra
#audit_ns Owl2Verify.SemWeb.Full.SparqlEntailmentFull
#audit_ns Owl2Verify.SemWeb.Full.SparqlExpressions
#audit_ns Owl2Verify.SemWeb.Full.SparqlFederated
#audit_ns Owl2Verify.SemWeb.Full.SparqlProtocol
#audit_ns Owl2Verify.SemWeb.Full.SparqlQueryForms
#audit_ns Owl2Verify.SemWeb.Full.SparqlResults
#audit_ns Owl2Verify.SemWeb.Full.SparqlRl
#audit_ns Owl2Verify.SemWeb.Full.SparqlServiceDescription
#audit_ns Owl2Verify.SemWeb.Full.SparqlUpdate
#audit_ns Owl2Verify.SemWeb.Full.Sssom
#audit_ns Owl2Verify.SemWeb.Full.Swrl
#audit_ns Owl2Verify.SemWeb.Full.TurtleFamily
#audit_ns Owl2Verify.SemWeb.Full.VcDataIntegrity
#audit_ns Owl2Verify.SemWeb.Full.VcExtras
#audit_ns Owl2Verify.SemWeb.Full.VerifiableCredentials
#audit_ns Owl2Verify.SemWeb.Full.VoidDqv
#audit_ns Owl2Verify.SemWeb.Full.WebAnnotation
#audit_ns Owl2Verify.SemWeb.Full.WebRfcs
#audit_ns Owl2Verify.SemWeb.Full.XpathFunctions
#audit_ns Owl2Verify.SemWeb.Full.XsdDatatypes
