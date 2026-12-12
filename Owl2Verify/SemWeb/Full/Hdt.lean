import Owl2Verify.SemWeb.Full.Hdt.Control
import Owl2Verify.SemWeb.Full.Hdt.Dictionary
import Owl2Verify.SemWeb.Full.Hdt.Triples
import Owl2Verify.SemWeb.Full.Hdt.Operations
import Owl2Verify.SemWeb.Full.Hdt.Examples
/-!
  Owl2Verify.SemWeb.Full.Hdt

  Binary RDF Representation for Publication and Exchange (HDT), W3C Member Submission
  30 March 2011, translated in full:

  * `Hdt.Control` — 2 (processors, core data, body), 3.1 (Header, abstract), 3.2 (Control
    Information: cookie, format version, component distinguishing bits, presence bit, HDT
    Options with `$END`, defaults, precedence, naming rules; bit-level writer and reader),
    4 (identifiers), 5 (media types).
  * `Hdt.Dictionary` — 3.3: RDF terms and their N3-like text form, escapes, predefined
    prefixes, bare numbers and booleans; the default dictionary (four subsets and their IDs,
    physical form with the `\2` separator, user defined properties, chunks).
  * `Hdt.Triples` — 3.4: ID replacement; Plain, Compact and Bitmap Triples with encoders,
    decoders, the six stream orders, stream and bitmap functions; whole-graph encoder and
    decoder.
  * `Hdt.Operations` — 6: rank/select, Algorithm 1 as printed and with the arithmetic its
    explanation describes; 7: ASK and CONSTRUCT for the three patterns.
  * `Hdt.Examples` — Examples 1 to 6, Algorithm 1 on Example 6, control information round
    trips.

  No other `Owl2Verify` module is imported. Coverage, limits and observations:
  audit/semweb/coverage/hdt.md.
-/

namespace Owl2Verify.SemWeb.Full.Hdt
end Owl2Verify.SemWeb.Full.Hdt
