import Owl2Verify.SemWeb.Full.WebRfcs.Common
import Owl2Verify.SemWeb.Full.WebRfcs.UriTemplate
import Owl2Verify.SemWeb.Full.WebRfcs.UriTemplateExamples
import Owl2Verify.SemWeb.Full.WebRfcs.JcsNumber
import Owl2Verify.SemWeb.Full.WebRfcs.Jcs
import Owl2Verify.SemWeb.Full.WebRfcs.JcsExamples
import Owl2Verify.SemWeb.Full.WebRfcs.Linking
import Owl2Verify.SemWeb.Full.WebRfcs.LinkingExamples
import Owl2Verify.SemWeb.Full.WebRfcs.Prefer
import Owl2Verify.SemWeb.Full.WebRfcs.Patch
import Owl2Verify.SemWeb.Full.WebRfcs.Gap
/-!
  Owl2Verify.SemWeb.Full.WebRfcs

  Four small IETF documents that Linked Data specifications depend on, translated in full:

  * RFC 6570 URI Template (with verified erratum 6937): `UriTemplate` (complete Level 4 ABNF,
    levels, values, literal and variable expansion, one expansion process per operator, the
    Appendix A algorithm with Section 3 error handling) and `UriTemplateExamples` (every example
    of sections 1.1, 1.2, 2.4.1, 2.4.2 and 3.2.1 - 3.2.9, checked against both the normative
    expansion and Appendix A).
  * RFC 8785 JSON Canonicalization Scheme (with verified errata 7920 and 6292): `JcsNumber`
    (exact IEEE 754 binary64 decoding, ECMAScript "the Number value for", ECMA-262 7.1.12.1
    NumberToString with Note 2, on natural numbers), `Jcs` (I-JSON input, literals, strings with
    the escape table, sorting by UTF-16 code units, UTF-8, a reference JSON parser) and
    `JcsExamples` (all Appendix B rows, the 3.2.2 / 3.2.3 / 3.2.4 samples, the sorting test,
    Appendices C, D, E).
  * RFC 8288 Web Linking (with verified errata 5878 and 5319, and held erratum 9381 as an
    option): `Linking` (link model, relation types, the Link field ABNF as an exact parser, the
    normative reading of link-values, sender rules, Appendix B algorithms) and
    `LinkingExamples` (every example of 3.5).
  * RFC 7240 Prefer (with verified errata 4439 and 4316): `Prefer`.
  * RFC 5789 PATCH (with verified errata 3169, 5521, 7513): `Patch`.

  `Gap` holds the predicates and arguments for the items that the five parts above leave
  to the reader's side (expansion before resolution, level-limited processors, subtypes as
  immutable strings, relation type definitions, client conditional requests and so on).

  Shared character classes, UTF-8 and percent-encoding are in `Common`.  No other `Owl2Verify`
  module is imported.
-/
