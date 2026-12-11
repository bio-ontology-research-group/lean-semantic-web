import Owl2Verify.SemWeb.Full.Rdfc10.Core
import Owl2Verify.SemWeb.Full.Rdfc10.Validation
import Owl2Verify.SemWeb.Full.Rdfc10.NQuads
import Owl2Verify.SemWeb.Full.Rdfc10.Utf8
import Owl2Verify.SemWeb.Full.Rdfc10.Urgna2012
import Owl2Verify.SemWeb.Full.Rdfc10.Checks

/-!
  Owl2Verify.SemWeb.Full.Rdfc10

  Complete Lean translation of **RDF Dataset Canonicalization: A Standard RDF Dataset
  Canonicalization Algorithm** (RDFC-1.0), W3C Recommendation 21 May 2024
  (https://www.w3.org/TR/rdf-canon/).  All declarations live in the namespace
  `Owl2Verify.SemWeb.Full.Rdfc10`; the parts are:
  * `Core`: §3 terminology, §4 the algorithm (steps 1-7, Issue Identifier, Hash First Degree
    Quads, Hash Related Blank Node, Hash N-Degree Quads, the poison guard), §5 serialization,
    Appendix A canonical N-Quads, and the specification's examples;
  * `Validation`: the earlier audit's RDFMODEL-4 witness, results for every hash algorithm,
    early exits, a sample of the official test suite (inputs as Lean values);
  * `NQuads`: §4.4.3 step 1, the N-Quads grammar ([N-QUADS]) and `canonicalizeDoc`;
  * `Utf8`: the §3.2 note on UTF-8 byte order, proved;
  * `Urgna2012`: Appendix C, the URGNA2012 variant;
  * `Checks`: the verbatim test files through the whole algorithm, map tests, Example 9,
    §4.8.1 "shortest".
  See audit/semweb/coverage/rdfc10.md for the coverage table.
-/
