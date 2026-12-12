import Owl2Verify.SemWeb.Full.OboFormat.Base
import Owl2Verify.SemWeb.Full.OboFormat.Grammar
import Owl2Verify.SemWeb.Full.OboFormat.Syntax
import Owl2Verify.SemWeb.Full.OboFormat.Parser
import Owl2Verify.SemWeb.Full.OboFormat.Structure
import Owl2Verify.SemWeb.Full.OboFormat.Owl
import Owl2Verify.SemWeb.Full.OboFormat.Translate
import Owl2Verify.SemWeb.Full.OboFormat.Sublanguages
import Owl2Verify.SemWeb.Full.OboFormat.Macros
import Owl2Verify.SemWeb.Full.OboFormat.Serializer
import Owl2Verify.SemWeb.Full.OboFormat.ExamplesSpec
import Owl2Verify.SemWeb.Full.OboFormat.ExamplesGuide
import Owl2Verify.SemWeb.Full.OboFormat.ExamplesMore
import Owl2Verify.SemWeb.Full.OboFormat.Synonyms

/-!
# OBO Flat File Format 1.4 Syntax and Semantics: complete Lean translation

Source: "OBO Flat File Format 1.4 Syntax and Semantics [WORKING DRAFT]", Editor's Draft May 2012
(Mungall, Ruttenberg, Horrocks, Osumi-Sutherland), `https://owlcollab.github.io/oboformat/doc/obo-syntax.html`;
secondary: "The OBO Flat File Format Guide, version 1.4" (Mungall, Ireland; draft),
`https://owlcollab.github.io/oboformat/doc/GO.format.obo-1_4.html`.

Parts:
* `Base`: texts, character classes, `OBOChar` and escapes (§2.1, §2.2);
* `Grammar`: every BNF production of §2-§3 as an exact recogniser, printed and repaired readings;
* `Syntax`: the abstract syntax (§3.1) and identifier categories (§2.5);
* `Parser`: a total deterministic parser to the abstract syntax;
* `Structure`: §4 (frame identifiers, merging, Typedef constraint, namespaces, implicit and
  explicit header macros with the bridge ontology, cardinality table, genus-differentia);
* `Owl`: the target OWL 2 axiom datatype, its functional-syntax printer, the §5.8 vocabulary;
* `Translate`: §5 (T, all tables, identifiers, relation substitution, post-processing);
* `Sublanguages`: §5.4 inferred axioms (relational proofs), §5.11 OWL to OBO, §6;
* `Macros`: §7; `Serializer`: §8 and the guide's serializer conventions;
* `Synonyms`: §5.8.1; `ExamplesSpec`, `ExamplesGuide`, `ExamplesMore`: the checks.

Coverage: `audit/semweb/coverage/obo-format.md`.
-/
