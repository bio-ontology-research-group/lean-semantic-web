import LeanSemanticWeb.Specs.Shacl12.Rdf
import LeanSemanticWeb.Specs.Shacl12.Syntax
import LeanSemanticWeb.Specs.Shacl12.NodeExpr
import LeanSemanticWeb.Specs.Shacl12.Validate
import LeanSemanticWeb.Specs.Shacl12.Sparql
import LeanSemanticWeb.Specs.Shacl12.Rules
import LeanSemanticWeb.Specs.Shacl12.WellFormed
import LeanSemanticWeb.Specs.Shacl12.Report
import LeanSemanticWeb.Specs.Shacl12.ExamplesCore
import LeanSemanticWeb.Specs.Shacl12.ExamplesExpr
import LeanSemanticWeb.Specs.Shacl12.ExamplesRules
import LeanSemanticWeb.Specs.Shacl12.Facts

/-!
  LeanSemanticWeb.Specs.Shacl12

  Translation into Lean of what is new or changed in SHACL 1.2 relative to SHACL 1.0:
  SHACL 1.2 Core (W3C Working Draft 4 December 2026), SHACL 1.2 SPARQL-Related Features
  (WD 19 November 2026), SHACL 1.2 Node Expressions (WD 16 November 2026) and SHACL 1.2
  Inference Rules (WD 9 December 2026).  Coverage, limits and observations:
  coverage/shacl12.md.

  Parts:
  * Rdf: RDF 1.2 terms (triple terms, base direction), SHACL lists, SHACL types (copied in part
    from ShaclFull/Rdf.lean).
  * Syntax: vocabulary axioms, property paths, constraint components and parameters, shapes,
    constraints, imports and version IRIs, SPARQL prefix declarations.
  * NodeExpr: node expressions and evalExpr (Node Expressions 3-7).
  * Validate: targets, value nodes, deactivation, conditions, severities and messages,
    validators of all Core components, sh:expression, sh:nodeByExpression, Dynamic SHACL,
    SPARQL constraints and SPARQL-based components.
  * Sparql: pre-binding, Values Insertion, custom SPARQL functions.
  * Rules: inference rules engine.
  * WellFormed: syntax rules of all four documents.
  * Report: validation report, graph links, incomplete data, validation with rules.
  * ExamplesCore / ExamplesExpr / ExamplesRules / Facts: checks and theorems.
-/

namespace LeanSemanticWeb.Specs.Shacl12

/-- Headline: validation of a data graph against a shapes graph, as a report (Core 6.7, 6.9). -/
abbrev validate := validationReport

/-- Headline: the data graph after rule entailment, then validated (Inference Rules 6). -/
abbrev validateRules := validateWithRules

/-- Headline: a well-formed shapes graph (Core 1.3). -/
abbrev wellFormed := wellFormedShapesGraph

end LeanSemanticWeb.Specs.Shacl12
