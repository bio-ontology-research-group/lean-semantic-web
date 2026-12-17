import LeanSemanticWeb.Specs.DcatAp.Core
import LeanSemanticWeb.Specs.DcatAp.Profile
import LeanSemanticWeb.Specs.DcatAp.Conformance
import LeanSemanticWeb.Specs.DcatAp.Examples
import LeanSemanticWeb.Specs.DcatAp.ShaclNew
import LeanSemanticWeb.Specs.DcatAp.ShaclSplit
import LeanSemanticWeb.Specs.DcatAp.Checks
/-!
  LeanSemanticWeb.Specs.DcatAp

  Lean translation of **DCAT-AP 3.0** (SEMIC Recommendation published 2024-06-14, SEMIC action of
  Interoperable Europe, https://semiceu.github.io/DCAT-AP/releases/3.0.0/) and of its published
  SHACL shapes.  DCAT itself is translated in `LeanSemanticWeb.Specs.OrgDcat` and is not
  imported here.

  * `Core`: RDF graphs, the prefix table, a regular-expression subset, lexical forms (parameter),
    and the SHACL Core fragment used by the shapes with an executable validator.
  * `Profile`: the class entries, property tables, datatypes and Quick Reference as data
    (generated from the saved HTML), cardinality parsing, the meaning of the property types,
    and facts about the tables (Quick Reference agrees with the tables, reuse codes, lists).
  * `Conformance`: the profile as a filter, the tables as constraints (two readings of class
    ranges), provider and receiver conformance, controlled vocabularies (registries as
    parameters), the formal content of the usage notes and guideline sections, inverse
    properties and deprecated URIs.
  * `Examples`: the 14 Turtle examples of the appendix "Example Dataset Series" and checks of
    what the text says about them; a constructed conforming catalogue.
  * `ShaclNew`, `ShaclSplit`: the published shapes as data (generated from the saved files).
  * `Checks`: the document against the shapes, and the behaviour of the shapes on the examples.

  Core Lean 4 only.  See coverage/dcat-ap.md for the coverage table.
-/
