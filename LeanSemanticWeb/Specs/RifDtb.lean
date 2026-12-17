import LeanSemanticWeb.Specs.RifDtb.Q
import LeanSemanticWeb.Specs.RifDtb.Values
import LeanSemanticWeb.Specs.RifDtb.Grammars
import LeanSemanticWeb.Specs.RifDtb.Lexical
import LeanSemanticWeb.Specs.RifDtb.Syntax
import LeanSemanticWeb.Specs.RifDtb.Semantics
import LeanSemanticWeb.Specs.RifDtb.Builtins1
import LeanSemanticWeb.Specs.RifDtb.Builtins2
import LeanSemanticWeb.Specs.RifDtb.Builtins3
import LeanSemanticWeb.Specs.RifDtb.Validation
import LeanSemanticWeb.Specs.RifDtb.CheckGuards
import LeanSemanticWeb.Specs.RifDtb.CheckNumeric
import LeanSemanticWeb.Specs.RifDtb.CheckStrings
import LeanSemanticWeb.Specs.RifDtb.CheckDateTime
import LeanSemanticWeb.Specs.RifDtb.CheckPlainXml
import LeanSemanticWeb.Specs.RifDtb.CheckLists
import LeanSemanticWeb.Specs.RifDtb.Complete
import LeanSemanticWeb.Specs.RifDtb.CheckComplete

/-!
  # RIF Datatypes and Built-Ins 1.0 (Second Edition) -- full translation

  Aggregator for the parts under `LeanSemanticWeb/Specs/RifDtb/`:
  `Q` (rationals), `Values` (value spaces, calendar), `Grammars` (RFC 3987 IRIs, RFC 5646
  language tags, RFC 3986 resolution, RFC 4647 extended filtering), `Lexical` (parameters,
  lexical mappings, symbol spaces), `Syntax` (constants, directives, external schemas, coherence),
  `Semantics` (built-in interpretation, outside-domain treatment), `Builtins1..3`
  (every built-in of Section 4, executable), `Complete` (text-level constant grammar, RIF
  equality, XSD float formats; completion pass), `Validation` and `Check*` (examples and
  theorems).
  See `coverage/rif-dtb.md`.
-/
