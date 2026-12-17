import LeanSemanticWeb.Specs.OwlManchester.Structural
import LeanSemanticWeb.Specs.OwlManchester.Lexical
import LeanSemanticWeb.Specs.OwlManchester.Syntax
import LeanSemanticWeb.Specs.OwlManchester.Parser
import LeanSemanticWeb.Specs.OwlManchester.Translate
import LeanSemanticWeb.Specs.OwlManchester.Global
import LeanSemanticWeb.Specs.OwlManchester.Reverse
import LeanSemanticWeb.Specs.OwlManchester.Documents
import LeanSemanticWeb.Specs.OwlManchester.Examples
import LeanSemanticWeb.Specs.OwlManchester.Completion
import LeanSemanticWeb.Specs.OwlManchester.Gaps

/-!
# OWL 2 Web Ontology Language Manchester Syntax (Second Edition): full Lean translation

W3C Working Group Note 11 December 2012, https://www.w3.org/TR/owl2-manchester-syntax/ .
Coverage table: `coverage/owl-manchester.md`.

Parts, in the order of the document:
* `Structural` — the OWL 2 structural objects the Note maps to (defined locally) and a printer to
  functional-style text;
* `Lexical` — §2 white space and comments, §2.1 terminals (with the SPARQL 2008 productions they
  cite), keyword terminals, tokenizer, and the transcribed delegated definitions (RFC 3629
  UTF-8, RFC 4646 `langtag`, RFC 3987 `IRI`);
* `Syntax` — §2.1-§2.5 abstract syntax, one type per nonterminal;
* `Parser` — §2 parser (total, with fuel), literal and intended readings, typing from frames
  (§2.6) and imports (§4.2);
* `Translate` — §4.1-§4.2 translation to structural axioms: declarations, three splitting stages,
  the transformation table; §2.2 prefix conditions; §2.6 typing constraints;
* `Global` — §2.1 lower-case prefix recommendation, §2.3 facet validity (a parameter);
* `Reverse` — §4.3 mapping back to frames (fresh names, trivial frames, collapse) and a
  Manchester printer;
* `Documents` — §3 Quick Reference (verbatim and filled in), the OWL 2 Primer example, a
  document covering the remaining table rows;
* `Examples` — validation theorems and §5 constants;
* `Completion` — the completion pass of December 2026: documents as UTF-8 octets, the
  delegated terminals inside documents, the exact §2.2 prefix condition, and checks for the
  corrections made after review;
* `Gaps` — §2 "white space is required ... if its removal could cause ambiguity" as a predicate
  over all readings, and §4.3 step 1 as written (trivial frames for every named entity).
-/
