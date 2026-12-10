import Owl2Verify.SemWeb.Full.OwlDatatypes.Core
import Owl2Verify.SemWeb.Full.OwlDatatypes.Numbers
import Owl2Verify.SemWeb.Full.OwlDatatypes.Strings
import Owl2Verify.SemWeb.Full.OwlDatatypes.Others
import Owl2Verify.SemWeb.Full.OwlDatatypes.Time
import Owl2Verify.SemWeb.Full.OwlDatatypes.Map

/-!
# OWL 2 Datatype Maps (complete translation)

Umbrella module for the Lean translation of Section 4 ("Datatype Maps") of the OWL 2
Structural Specification and Functional-Style Syntax (Second Edition) and of the definitions of
"rdf:PlainLiteral: A Datatype for RDF Plain Literals". Parts:

* `Core`: datatype, datatype map, parameters, floating-point and time values (Section 4 intro)
* `Numbers`: 4.1 and 4.2
* `Strings`: 4.3 and rdf:PlainLiteral
* `Others`: 4.4, 4.5, 4.6, 4.8
* `Time`: 4.7
* `Map`: the OWL 2 datatype map, facet table, value-space relations, checks against the earlier
  fragment `Owl2Verify.SemWeb.OwlStructural`.

Coverage table: `audit/semweb/coverage/owl-datatypes.md`.
-/
