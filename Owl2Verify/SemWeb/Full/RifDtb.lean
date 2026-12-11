import Owl2Verify.SemWeb.Full.RifDtb.Q
import Owl2Verify.SemWeb.Full.RifDtb.Values
import Owl2Verify.SemWeb.Full.RifDtb.Grammars
import Owl2Verify.SemWeb.Full.RifDtb.Lexical
import Owl2Verify.SemWeb.Full.RifDtb.Syntax
import Owl2Verify.SemWeb.Full.RifDtb.Semantics
import Owl2Verify.SemWeb.Full.RifDtb.Builtins1
import Owl2Verify.SemWeb.Full.RifDtb.Builtins2
import Owl2Verify.SemWeb.Full.RifDtb.Builtins3
import Owl2Verify.SemWeb.Full.RifDtb.Validation
import Owl2Verify.SemWeb.Full.RifDtb.CheckGuards
import Owl2Verify.SemWeb.Full.RifDtb.CheckNumeric
import Owl2Verify.SemWeb.Full.RifDtb.CheckStrings
import Owl2Verify.SemWeb.Full.RifDtb.CheckDateTime
import Owl2Verify.SemWeb.Full.RifDtb.CheckPlainXml
import Owl2Verify.SemWeb.Full.RifDtb.CheckLists
import Owl2Verify.SemWeb.Full.RifDtb.Complete
import Owl2Verify.SemWeb.Full.RifDtb.CheckComplete

/-!
  # RIF Datatypes and Built-Ins 1.0 (Second Edition) -- full translation

  Aggregator for the parts under `Owl2Verify/SemWeb/Full/RifDtb/`:
  `Q` (rationals), `Values` (value spaces, calendar), `Grammars` (RFC 3987 IRIs, RFC 5646
  language tags, RFC 3986 resolution, RFC 4647 extended filtering), `Lexical` (parameters,
  lexical mappings, symbol spaces), `Syntax` (constants, directives, external schemas, coherence),
  `Semantics` (built-in interpretation, outside-domain treatment), `Builtins1..3`
  (every built-in of Section 4, executable), `Complete` (text-level constant grammar, RIF
  equality, XSD float formats; completion pass), `Validation` and `Check*` (examples and
  theorems).
  See `audit/semweb/coverage/rif-dtb.md`.
-/
