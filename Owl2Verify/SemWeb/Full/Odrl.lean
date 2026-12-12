import Owl2Verify.SemWeb.Full.Odrl.Core
import Owl2Verify.SemWeb.Full.Odrl.Normalise
import Owl2Verify.SemWeb.Full.Odrl.Validity
import Owl2Verify.SemWeb.Full.Odrl.Semantics
import Owl2Verify.SemWeb.Full.Odrl.OntologyData
import Owl2Verify.SemWeb.Full.Odrl.DocTerms
import Owl2Verify.SemWeb.Full.Odrl.Vocab
import Owl2Verify.SemWeb.Full.Odrl.VocabCheck1
import Owl2Verify.SemWeb.Full.Odrl.VocabCheck2
import Owl2Verify.SemWeb.Full.Odrl.Profile
import Owl2Verify.SemWeb.Full.Odrl.JsonLd
import Owl2Verify.SemWeb.Full.Odrl.Examples
import Owl2Verify.SemWeb.Full.Odrl.Examples2
import Owl2Verify.SemWeb.Full.Odrl.Checks2
import Owl2Verify.SemWeb.Full.Odrl.SkosData
import Owl2Verify.SemWeb.Full.Odrl.Xml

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
