import Owl2Verify.SemWeb.Full.XpathFunctions.Core
import Owl2Verify.SemWeb.Full.XpathFunctions.Numeric
import Owl2Verify.SemWeb.Full.XpathFunctions.Lexical
import Owl2Verify.SemWeb.Full.XpathFunctions.DateTime
import Owl2Verify.SemWeb.Full.XpathFunctions.ToString
import Owl2Verify.SemWeb.Full.XpathFunctions.Strings
import Owl2Verify.SemWeb.Full.XpathFunctions.Regex
import Owl2Verify.SemWeb.Full.XpathFunctions.RegexEngine
import Owl2Verify.SemWeb.Full.XpathFunctions.Sequences
import Owl2Verify.SemWeb.Full.XpathFunctions.Casting
import Owl2Verify.SemWeb.Full.XpathFunctions.CastingExamples
import Owl2Verify.SemWeb.Full.XpathFunctions.Gaps

/-!
# XPath and XQuery Functions and Operators 3.1 (W3C Recommendation, 21 March 2017)

Translation of the functions and operators that SPARQL 1.1 / 1.2, RIF-DTB, SHACL and the SWRL
built-ins refer to. Coverage, scope, parameters and observations:
`audit/semweb/coverage/xpath-functions.md`.

Parts:
* `Core`: errors, results, floating-point values and the float/double PARAMETER, the type
  hierarchy, durations, the seven-property date/time model with XSD 1.0 Appendix E and the
  §3.2.7.4 order, atomic values.
* `Numeric`: §4.2–4.4 and §4.8.6–4.8.10 (exact integer/decimal arithmetic, promotion,
  comparison, rounding; decimal-division precision PARAMETER).
* `Lexical`: the XSD lexical mappings used by casting and the examples.
* `DateTime`: §8 and §9.
* `ToString`: §19.1.1 and the §19.1.4 helper functions.
* `Strings`: §5.2–5.5 (collation and case-mapping PARAMETERS) and §6.
* `Regex`: §5.6 with the regular-expression engine PARAMETER; `RegexEngine`: a test instance.
* `Sequences`: §7 and the sequence functions of §14 in scope.
* `Casting`, `CastingExamples`: §19.
* `Gaps`: HTML collation, relative collation URIs, zero-argument forms, limits, atomization.
-/
