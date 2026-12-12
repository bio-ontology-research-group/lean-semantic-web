import Owl2Verify.SemWeb.Full.WotTd.Json
import Owl2Verify.SemWeb.Full.WotTd.InfoModel
import Owl2Verify.SemWeb.Full.WotTd.Classes
import Owl2Verify.SemWeb.Full.WotTd.Constraints
import Owl2Verify.SemWeb.Full.WotTd.DataSchema
import Owl2Verify.SemWeb.Full.WotTd.Security
import Owl2Verify.SemWeb.Full.WotTd.Defaults
import Owl2Verify.SemWeb.Full.WotTd.ThingModel
import Owl2Verify.SemWeb.Full.WotTd.Behaviour
import Owl2Verify.SemWeb.Full.WotTd.Compat
import Owl2Verify.SemWeb.Full.WotTd.ExampleData1
import Owl2Verify.SemWeb.Full.WotTd.ExampleData2
import Owl2Verify.SemWeb.Full.WotTd.Examples1
import Owl2Verify.SemWeb.Full.WotTd.Examples2
/-!
  Owl2Verify.SemWeb.Full.WotTd

  Web of Things (WoT) Thing Description 1.1, W3C Recommendation 5 December 2023
  (https://www.w3.org/TR/wot-thing-description11/), translated section by section.  The errata
  page (5 editorial entries, none changing the Recommendation's text) has no formal content.

  * `Json` -- what the document delegates and the translation needs in executable form: JSON
    (exact decimal numbers), JSON Pointer (RFC 6901), JSON Merge Patch (RFC 7396), UTF-8 and the
    byte order mark, URI Template variables and a simple expansion (RFC 6570).
  * `InfoModel` -- 5.2 Preliminaries (Objects, Terms, Arrays, Maps, Classes with Signature,
    Assignment and Type Functions, the Instance Relation, Simple Types, Parameterized Classes,
    Subclasses, Default Values) as a generic interpreter, and the 6.1 mapping to JSON.
  * `Classes` -- 4 Namespaces and every Class table of 5.3 (Tables 3-30) as data, with Tables 9,
    25, 27 and the (Class, Term) pairs of Table 31.
  * `Constraints` -- the prose constraints of 5.3 and 6 as decidable checks; Minimal Validation
    (6.5.1) and the checkable recommendations.
  * `DataSchema` -- data validation for the JSON Schema subset (5.3.2, 8.2), readOnly /
    writeOnly views (Table 28), the body security location (5.3.3.1).
  * `Security` -- satisfaction of security configurations, combos, the AND / OR laws.
  * `Defaults` -- Table 31 and the assignment of Default Values (5.4, 6.2), response content
    types (5.3.4.2.2), HTTP defaults and multi-op expansion (8.3.1), Appendix C.
  * `ThingModel` -- 9: declaration, validity, versioning, tm:extends / tm:ref resolution with
    JSON Merge Patch, composition, tm:optional, placeholders, TM-to-TD derivation.
  * `Compat` -- clauses that need outside knowledge (TD 1.0, compatible mechanisms, ...).
  * `Behaviour` -- processor clauses, behavioural assertions (8), Basic / Full Validation,
    security and privacy considerations (10, 11), IANA data (6.4, 12).
  * `ExampleData1`, `ExampleData2`, `Examples1`, `Examples2` -- the document's examples as data,
    checked by `decide +kernel`, and the theorems behind the Observations.

  Coverage, limits and observations: audit/semweb/coverage/wot-td.md.
-/

namespace Owl2Verify.SemWeb.Full.WotTd
end Owl2Verify.SemWeb.Full.WotTd
