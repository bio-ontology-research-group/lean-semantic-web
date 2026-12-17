import LeanSemanticWeb.Specs.Odrl.Core
import LeanSemanticWeb.Specs.Odrl.Normalise
import LeanSemanticWeb.Specs.Odrl.Validity
import LeanSemanticWeb.Specs.Odrl.Semantics
import LeanSemanticWeb.Specs.Odrl.OntologyData
import LeanSemanticWeb.Specs.Odrl.DocTerms
import LeanSemanticWeb.Specs.Odrl.Vocab
import LeanSemanticWeb.Specs.Odrl.VocabCheck1
import LeanSemanticWeb.Specs.Odrl.VocabCheck2
import LeanSemanticWeb.Specs.Odrl.Profile
import LeanSemanticWeb.Specs.Odrl.JsonLd
import LeanSemanticWeb.Specs.Odrl.Examples
import LeanSemanticWeb.Specs.Odrl.Examples2
import LeanSemanticWeb.Specs.Odrl.Checks2
import LeanSemanticWeb.Specs.Odrl.SkosData
import LeanSemanticWeb.Specs.Odrl.Xml

/-!
# ODRL Information Model 2.2 and ODRL Vocabulary and Expression 2.2

Lean translation of https://www.w3.org/TR/odrl-model/ and https://www.w3.org/TR/odrl-vocab/
(both W3C Recommendations of 15 February 2018, the versions called 2.2).  The parts are:

* `Odrl.Core`: the information model as data (Policy, Rule, Constraint, Entity, Action) and the
  vocabulary data of VOC sections 3 and 4.
* `Odrl.Normalise`: compact-policy expansion (IM 2.7), inheritance (IM 2.9), external statements.
* `Odrl.Validity`: every MUST and SHOULD of the model as a decidable check.
* `Odrl.Semantics`: evaluation over a parameterised world (IM 2.5, 2.6, 2.10).
* `Odrl.OntologyData`, `Odrl.DocTerms`, `Odrl.Vocab`, `Odrl.VocabCheck1`, `Odrl.VocabCheck2`:
  the published ontology and the vocabulary document as data, and their comparison.
* `Odrl.Profile`: the profile mechanism (IM 3).
* `Odrl.JsonLd`: the JSON-LD context mapping.
* `Odrl.Examples`, `Odrl.Examples2`: the 35 numbered examples of the model.
* `Odrl.Checks2`: checks added in the second completion pass (duty relaxation, obligated party,
  Offers grant nothing, andSequence order, normative validity).
* `Odrl.SkosData`: the SKOS collections of the ontology.
* `Odrl.Xml`: the XML encoding of VOC 5.3 (non-normative) and its three examples.
-/
