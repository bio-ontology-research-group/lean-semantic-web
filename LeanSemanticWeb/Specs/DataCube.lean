import LeanSemanticWeb.Specs.DataCube.Sparql
import LeanSemanticWeb.Specs.DataCube.Vocab
import LeanSemanticWeb.Specs.DataCube.Normalize
import LeanSemanticWeb.Specs.DataCube.Constraints
import LeanSemanticWeb.Specs.DataCube.Example
import LeanSemanticWeb.Specs.DataCube.Violations
import LeanSemanticWeb.Specs.DataCube.DocExamples
import LeanSemanticWeb.Specs.DataCube.ValidationVocab
import LeanSemanticWeb.Specs.DataCube.ValidationIc
import LeanSemanticWeb.Specs.DataCube.ValidationNorm
import LeanSemanticWeb.Specs.DataCube.ValidationObs
import LeanSemanticWeb.Specs.DataCube.Completion
import LeanSemanticWeb.Specs.DataCube.Closure

/-!
  LeanSemanticWeb.Specs.DataCube

  Lean translation of **The RDF Data Cube Vocabulary** (W3C Recommendation, 16 January 2014,
  https://www.w3.org/TR/vocab-data-cube/), with the published vocabulary file
  `http://purl.org/linked-data/cube`.

  * `Sparql`: RDF terms and graphs, and an evaluator for the SPARQL 1.1 fragment that the document
    uses (triple patterns, property paths, `FILTER NOT EXISTS`, `UNION`, `BIND`, sub-selects with
    `GROUP BY`/`COUNT`/`MIN`/`HAVING`, `INSERT ... WHERE`).
  * `Vocab`: section 1.1 (index) and section 12 (vocabulary reference) as data, the Turtle file
    transcribed as a graph, their term-by-term comparison, and the RDFS rules the vocabulary
    relies on.
  * `Normalize`: section 10.1, the two phases of the normalization algorithm as the nine SPARQL
    Update statements of the document.
  * `Constraints`: section 11, IC-0 to IC-21 as the document's `ASK` queries (and the templated
    IC-20 and IC-21), well-formed and well-formed abbreviated cubes, accessors for slices, measure
    dimensions, hierarchical code lists and DSDs, and stated requirements without a constraint.
  * `Example`, `DocExamples`: the running example (Appendix C) and the numbered examples.
  * `Violations`: small good cubes and one minimal violating graph per constraint.
  * `ValidationVocab`, `ValidationIc`, `ValidationNorm`, `ValidationObs`: the checks.
  * `Completion`: the completion pass of December 2026 (namespace table, conformance, attachment
    levels, `qb:order`, the two measure approaches, Example 13, SKOS hierarchies, metadata
    Examples 18 and 19, SKOS S36 for IC-19, the full RDFS closure of 10.1, checks for the second
    review).
  * `Closure`: rule rdf2 with the XML well-typedness as a parameter, the OWL consequences of
    `owl:equivalentClass`, `owl:equivalentProperty` and `owl:unionOf`, the full closure of 10.1
    with them, and the conformance clause on terms of other vocabularies with the judgement as a
    parameter.

  Core Lean 4 only.  See coverage/data-cube.md for the coverage table.
-/
