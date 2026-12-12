import Owl2Verify.SemWeb.Full.XsdDatatypes.Core
import Owl2Verify.SemWeb.Full.XsdDatatypes.Numerals
import Owl2Verify.SemWeb.Full.XsdDatatypes.FloatingPoint
import Owl2Verify.SemWeb.Full.XsdDatatypes.DateTime
import Owl2Verify.SemWeb.Full.XsdDatatypes.Duration
import Owl2Verify.SemWeb.Full.XsdDatatypes.Binary
import Owl2Verify.SemWeb.Full.XsdDatatypes.Regex
import Owl2Verify.SemWeb.Full.XsdDatatypes.Strings
import Owl2Verify.SemWeb.Full.XsdDatatypes.Values
import Owl2Verify.SemWeb.Full.XsdDatatypes.Facets
import Owl2Verify.SemWeb.Full.XsdDatatypes.Builtins
import Owl2Verify.SemWeb.Full.XsdDatatypes.Components
import Owl2Verify.SemWeb.Full.XsdDatatypes.XmlRepresentation
import Owl2Verify.SemWeb.Full.XsdDatatypes.Checks

/-!
# W3C XSD 1.1 Part 2: Datatypes — Lean translation

Source: https://www.w3.org/TR/xmlschema11-2/ (W3C Recommendation, 5 April 2012).
Coverage, validation and observations: `audit/semweb/coverage/xsd-datatypes.md`.

Parts, in document order:
* `Core` — section 2 (datatype, identity/equality/order, lexical and canonical mappings),
  grammar combinators, whitespace processing (4.3.6), the auxiliary arithmetic of E.1;
* `Numerals` — string, boolean, decimal (3.3.1–3.3.3), productions [1]–[5], [45]–[55], E.1;
* `FloatingPoint` — float and double (3.3.4, 3.3.5): m × 2^e value spaces with the special
  values, ·floatingPointRound· and the lexical / canonical mappings of E.1;
* `DateTime` — the seven-property model (D.2, E.3), ·timeOnTimeline·, the order, the eight
  date/time primitives and dateTimeStamp, productions [16]–[23], [44], [56]–[63];
* `Duration` — duration, yearMonthDuration, dayTimeDuration (3.3.6, 3.4.26, 3.4.27), E.2, and
  ·dateTimePlusDuration· (E.3.3);
* `Binary` — hexBinary and base64Binary (3.3.15, 3.3.16, E.4);
* `Regex` — Appendix G: abstract syntax, parser, set semantics, executable matcher;
* `Strings` — the string-derived built-ins, anyURI, QName, NOTATION, lists (2.4.1.2);
* `Values` — the universe of values and the single identity / equality / order (2.2);
* `Facets` — section 4: Simple Type Definitions, Datatype Valid, every constraining facet, the
  fundamental facets;
* `Builtins` — the 49 built-in definitions, the hierarchy, and the check against F.1;
* `Components` — constraints added in the completion pass: 4.1.1 property constraints, union
  cycles and transitive membership (2.4.1.3), length history (4.3.1.4), enumeration valid
  restriction (4.3.5.5), NOTATION enumeration (3.3.19), nearest built-in and XDM dynamic types
  (4.3.13.3), unrecognised block names (G.4.2.4);
* `XmlRepresentation` — the XML representation of Simple Type Definitions and facets (4.1.2,
  4.1.3, 4.3.x.2–3) and its mapping to components;
* `Checks` — RFC 3548 Base64, the section 4 examples, and a sample of the W3C test suite.
-/
