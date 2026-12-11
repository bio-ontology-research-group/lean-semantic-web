import Owl2Verify.SemWeb.Full.Swrl.Numeric
import Owl2Verify.SemWeb.Full.Swrl.Calendar
import Owl2Verify.SemWeb.Full.Swrl.Uri
import Owl2Verify.SemWeb.Full.Swrl.Builtins
import Owl2Verify.SemWeb.Full.Swrl.BuiltinChecks
import Owl2Verify.SemWeb.Full.Swrl.Core
import Owl2Verify.SemWeb.Full.Swrl.Concrete
import Owl2Verify.SemWeb.Full.Swrl.XmlSyntax
import Owl2Verify.SemWeb.Full.Swrl.RdfSyntax

/-!
  Owl2Verify.SemWeb.Full.Swrl: complete Lean translation of
  "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
  (W3C Member Submission, 21 May 2004).

  * `Swrl.Numeric`, `Swrl.Calendar`, `Swrl.Uri`: the XQuery/XPath functions and
    XML Schema / RFC 3986 algorithms that Section 8 cites (exact rationals,
    date/time/duration arithmetic, URI resolution).
  * `Swrl.Builtins`, `Swrl.BuiltinChecks`: Section 8 (the 79 built-ins) and its
    checks against the worked examples of the cited definitions.
  * `Swrl.Core`: Sections 2, 3 and 4 (abstract syntax, model-theoretic
    semantics, examples).
  * `Swrl.Concrete`: Sections 5 and 6 (XML and RDF concrete syntax as data
    types, with their examples).
  * `Swrl.XmlSyntax`: Section 5 as a recogniser and translator on XML trees.
  * `Swrl.RdfSyntax`: Section 6 as a reader on RDF graphs with the vocabulary
    of `swrl.owl`.
-/
