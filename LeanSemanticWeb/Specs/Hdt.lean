import LeanSemanticWeb.Specs.Hdt.Control
import LeanSemanticWeb.Specs.Hdt.Dictionary
import LeanSemanticWeb.Specs.Hdt.Triples
import LeanSemanticWeb.Specs.Hdt.Operations
import LeanSemanticWeb.Specs.Hdt.Examples
/-!
  LeanSemanticWeb.Specs.Hdt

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

  No other `LeanSemanticWeb` module is imported. Coverage, limits and observations:
  coverage/hdt.md.
-/

namespace LeanSemanticWeb.Specs.Hdt
end LeanSemanticWeb.Specs.Hdt
