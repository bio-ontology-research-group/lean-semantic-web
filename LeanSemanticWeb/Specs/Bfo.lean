import LeanSemanticWeb.Specs.Bfo.Signature
import LeanSemanticWeb.Specs.Bfo.UniversalDeclaration
import LeanSemanticWeb.Specs.Bfo.ExistenceInstantiation
import LeanSemanticWeb.Specs.Bfo.ContinuantMereology
import LeanSemanticWeb.Specs.Bfo.OccurrentMereology
import LeanSemanticWeb.Specs.Bfo.TemporalRegion
import LeanSemanticWeb.Specs.Bfo.Order
import LeanSemanticWeb.Specs.Bfo.Spatial
import LeanSemanticWeb.Specs.Bfo.Spatiotemporal
import LeanSemanticWeb.Specs.Bfo.MaterialEntity
import LeanSemanticWeb.Specs.Bfo.SpecificDependency
import LeanSemanticWeb.Specs.Bfo.GenericDependence
import LeanSemanticWeb.Specs.Bfo.Participation
import LeanSemanticWeb.Specs.Bfo.History
import LeanSemanticWeb.Specs.Bfo.Temporalized
import LeanSemanticWeb.Specs.Bfo.OwlSyntax
import LeanSemanticWeb.Specs.Bfo.OwlAxioms
import LeanSemanticWeb.Specs.Bfo.Theory
import LeanSemanticWeb.Specs.Bfo.Models
import LeanSemanticWeb.Specs.Bfo.Bridge
import LeanSemanticWeb.Specs.Bfo.OwlEntailProps
import LeanSemanticWeb.Specs.Bfo.OwlEntailClasses
import LeanSemanticWeb.Specs.Bfo.Checks
import LeanSemanticWeb.Specs.Bfo.OwlSummary
import LeanSemanticWeb.Specs.Bfo.Profile
import LeanSemanticWeb.Specs.Bfo.RelationsTable

/-!
# Basic Formal Ontology (BFO) 2020: full Lean translation

Source: the official BFO 2020 artefacts in the repository `https://github.com/BFO-ontology/BFO-2020`,
commit `bd1fb61c5fa4e358fc9690f0d214b1ac63fae594` (6 October 2026). BFO 2020 is standardised as
ISO/IEC 21838-2:2021; the ISO text itself was not read (it is not freely available).

Namespace `LeanSemanticWeb.Specs.Bfo`. Parts:

* `Bfo.Signature`: the untyped first-order signature (35 universal constants, 50 predicate
  symbols with the arity they have in the files; 37 more for the temporalized profile);
* `Bfo.UniversalDeclaration` ... `Bfo.History`: the thirteen CLIF modules of
  `21838-2/common-logic/`, every axiom transcribed literally (342 axiom occurrences, 328
  distinct axioms), generated mechanically from the saved files;
* `Bfo.Temporalized`: the 37 definitions of `temporalized-relations.cl` (`-at-some-time`,
  `-at-all-times`, `rdf-type`), the bridge to the binary relations of the OWL version;
* `Bfo.OwlSyntax`, `Bfo.OwlAxioms`: `bfo-core.ofn` (36 classes, 40 object properties, 192 logical
  axioms) as data, with OWL 2 direct semantics for its constructors;
* `Bfo.Theory`: the whole theory `BFO2020` and label counts;
* `Bfo.Models`: the definitional extension for the profile, and a degenerate model showing that
  every core module except existence-instantiation is satisfiable on its own;
* `Bfo.Bridge`, `Bfo.OwlEntailProps`, `Bfo.OwlEntailClasses`, `Bfo.OwlSummary`: the stated relation
  between the versions; 191 of the 192 OWL axioms are proved to follow from the first-order theory;
* `Bfo.Checks`, `Bfo.Profile`: validation (README hierarchy, [xtf-1], stated consequences, the
  reverse-versus-inverse explanation of the profile documentation);
* `Bfo.RelationsTable`: the relations table of the profile documentation as data, with checks.
-/
