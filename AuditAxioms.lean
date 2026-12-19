import Lean
import LeanSemanticWeb

/-!
  Axiom audit for all modules of `LeanSemanticWeb`.
  Checks EVERY theorem in each module namespace and fails with an error if any
  depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`
  (so no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`).
  Run: `lake env lean AuditAxioms.lean`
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

#audit_ns LeanSemanticWeb.Specs.ActivityPub
#audit_ns LeanSemanticWeb.Specs.ActivityStreams
#audit_ns LeanSemanticWeb.Specs.Bfo
#audit_ns LeanSemanticWeb.Specs.ConnegProfile
#audit_ns LeanSemanticWeb.Specs.ControlledIds
#audit_ns LeanSemanticWeb.Specs.Csvw
#audit_ns LeanSemanticWeb.Specs.DataCube
#audit_ns LeanSemanticWeb.Specs.DcTerms
#audit_ns LeanSemanticWeb.Specs.DcatAp
#audit_ns LeanSemanticWeb.Specs.Did11
#audit_ns LeanSemanticWeb.Specs.DidCore
#audit_ns LeanSemanticWeb.Specs.DirectMapping
#audit_ns LeanSemanticWeb.Specs.Dol
#audit_ns LeanSemanticWeb.Specs.FhirRdf
#audit_ns LeanSemanticWeb.Specs.GeoSparql
#audit_ns LeanSemanticWeb.Specs.Grddl
#audit_ns LeanSemanticWeb.Specs.Hdt
#audit_ns LeanSemanticWeb.Specs.HtmlRdfa
#audit_ns LeanSemanticWeb.Specs.IriLang
#audit_ns LeanSemanticWeb.Specs.JsonLdExpand
#audit_ns LeanSemanticWeb.Specs.JsonLdExtras
#audit_ns LeanSemanticWeb.Specs.JsonLdFraming
#audit_ns LeanSemanticWeb.Specs.JsonLdRdf
#audit_ns LeanSemanticWeb.Specs.LabOp
#audit_ns LeanSemanticWeb.Specs.LdPatch
#audit_ns LeanSemanticWeb.Specs.Ldn
#audit_ns LeanSemanticWeb.Specs.Ldp
#audit_ns LeanSemanticWeb.Specs.LinkMl
#audit_ns LeanSemanticWeb.Specs.Lws
#audit_ns LeanSemanticWeb.Specs.Multibase
#audit_ns LeanSemanticWeb.Specs.N3
#audit_ns LeanSemanticWeb.Specs.Nanopub
#audit_ns LeanSemanticWeb.Specs.OboFormat
#audit_ns LeanSemanticWeb.Specs.OboGraphs
#audit_ns LeanSemanticWeb.Specs.Odrl
#audit_ns LeanSemanticWeb.Specs.OdrlSemantics
#audit_ns LeanSemanticWeb.Specs.Ontolex
#audit_ns LeanSemanticWeb.Specs.OrgDcat
#audit_ns LeanSemanticWeb.Specs.OwlConformance
#audit_ns LeanSemanticWeb.Specs.OwlDatatypes
#audit_ns LeanSemanticWeb.Specs.OwlDirectSemantics
#audit_ns LeanSemanticWeb.Specs.OwlManchester
#audit_ns LeanSemanticWeb.Specs.OwlMappingRdf
#audit_ns LeanSemanticWeb.Specs.OwlProfilesFull
#audit_ns LeanSemanticWeb.Specs.OwlRdfBasedFull
#audit_ns LeanSemanticWeb.Specs.OwlRlRif
#audit_ns LeanSemanticWeb.Specs.OwlStructuralFull
#audit_ns LeanSemanticWeb.Specs.OwlTime
#audit_ns LeanSemanticWeb.Specs.OwlXml
#audit_ns LeanSemanticWeb.Specs.Powder
#audit_ns LeanSemanticWeb.Specs.Prov
#audit_ns LeanSemanticWeb.Specs.ProvDc
#audit_ns LeanSemanticWeb.Specs.ProvN
#audit_ns LeanSemanticWeb.Specs.R2rml
#audit_ns LeanSemanticWeb.Specs.Rdf12
#audit_ns LeanSemanticWeb.Specs.Rdf12Syntax
#audit_ns LeanSemanticWeb.Specs.RdfConcepts
#audit_ns LeanSemanticWeb.Specs.RdfMisc
#audit_ns LeanSemanticWeb.Specs.RdfSchema
#audit_ns LeanSemanticWeb.Specs.RdfSemanticsFull
#audit_ns LeanSemanticWeb.Specs.RdfXml
#audit_ns LeanSemanticWeb.Specs.Rdfa
#audit_ns LeanSemanticWeb.Specs.Rdfc10
#audit_ns LeanSemanticWeb.Specs.RifBldCore
#audit_ns LeanSemanticWeb.Specs.RifDtb
#audit_ns LeanSemanticWeb.Specs.RifFldSwc
#audit_ns LeanSemanticWeb.Specs.RifPrd
#audit_ns LeanSemanticWeb.Specs.Rml
#audit_ns LeanSemanticWeb.Specs.RoCrate
#audit_ns LeanSemanticWeb.Specs.SchemaOrg
#audit_ns LeanSemanticWeb.Specs.Shacl12
#audit_ns LeanSemanticWeb.Specs.ShaclAf
#audit_ns LeanSemanticWeb.Specs.ShaclFull
#audit_ns LeanSemanticWeb.Specs.ShapeSyntax
#audit_ns LeanSemanticWeb.Specs.ShapeTrees
#audit_ns LeanSemanticWeb.Specs.Shex
#audit_ns LeanSemanticWeb.Specs.Skos
#audit_ns LeanSemanticWeb.Specs.SolidAuth
#audit_ns LeanSemanticWeb.Specs.SolidWac
#audit_ns LeanSemanticWeb.Specs.SosaSsn
#audit_ns LeanSemanticWeb.Specs.Sparql12
#audit_ns LeanSemanticWeb.Specs.SparqlAlgebra
#audit_ns LeanSemanticWeb.Specs.SparqlEntailmentFull
#audit_ns LeanSemanticWeb.Specs.SparqlExpressions
#audit_ns LeanSemanticWeb.Specs.SparqlFederated
#audit_ns LeanSemanticWeb.Specs.SparqlProtocol
#audit_ns LeanSemanticWeb.Specs.SparqlQueryForms
#audit_ns LeanSemanticWeb.Specs.SparqlResults
#audit_ns LeanSemanticWeb.Specs.SparqlRl
#audit_ns LeanSemanticWeb.Specs.SparqlServiceDescription
#audit_ns LeanSemanticWeb.Specs.SparqlUpdate
#audit_ns LeanSemanticWeb.Specs.Sssom
#audit_ns LeanSemanticWeb.Specs.Swrl
#audit_ns LeanSemanticWeb.Specs.TreeLdes
#audit_ns LeanSemanticWeb.Specs.TurtleFamily
#audit_ns LeanSemanticWeb.Specs.VcDataIntegrity
#audit_ns LeanSemanticWeb.Specs.VcExtras
#audit_ns LeanSemanticWeb.Specs.VcSchemaBarcodes
#audit_ns LeanSemanticWeb.Specs.Vcalm
#audit_ns LeanSemanticWeb.Specs.VerifiableCredentials
#audit_ns LeanSemanticWeb.Specs.VoidDqv
#audit_ns LeanSemanticWeb.Specs.WebAnnotation
#audit_ns LeanSemanticWeb.Specs.WebRfcs
#audit_ns LeanSemanticWeb.Specs.WotTd
#audit_ns LeanSemanticWeb.Specs.XpathFunctions
#audit_ns LeanSemanticWeb.Specs.XsdDatatypes

-- Logic-layer modules and the OWL semantics core
#audit_ns LeanSemanticWeb.Logic.OwlProfiles
#audit_ns LeanSemanticWeb.Logic.OwlRdfBased
#audit_ns LeanSemanticWeb.Logic.OwlStructural
#audit_ns LeanSemanticWeb.Logic.RdfModel
#audit_ns LeanSemanticWeb.Logic.RdfSemantics
#audit_ns LeanSemanticWeb.Logic.Rif
#audit_ns LeanSemanticWeb.Logic.Shacl
#audit_ns LeanSemanticWeb.Logic.SparqlEntailment
#audit_ns LeanSemanticWeb.Logic.SparqlQuery
#audit_ns LeanSemanticWeb.Logic.Vocabularies
#audit_ns LeanSemanticWeb.Certify
