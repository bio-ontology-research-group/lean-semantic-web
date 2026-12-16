import Owl2Verify.SemWeb.Full.ShapeSyntax.Lex
import Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMap
import Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMapGrammar
import Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMapExamples
import Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcSyntax
import Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcTranslate
import Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcExamples
import Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcChecks
import Owl2Verify.SemWeb.Full.ShapeSyntax.Gap

/-!
  Owl2Verify.SemWeb.Full.ShapeSyntax

  Two community-group shape-language syntaxes, translated in full:

  * ShapeMap Structure and Language (ShEx Community Group, Draft CG Report 13 July 2017,
    http://shex.io/shape-map/):
    - `ShapeSyntax.ShapeMap` — Sec. 1, 3, 4: shape associations, node selectors, triple
      patterns, query / fixed / result ShapeMaps, the uniqueness rule, and the resolution of a
      query ShapeMap against a graph (`resolve`, `resolveSet`, `resolve_isFixed`);
    - `ShapeSyntax.ShapeMapGrammar` — Sec. 2, 5, 6: the complete grammar and terminals, a
      total parser (2017 grammar and the editor's-draft grammar as a `Dialect`), and the JSON
      form of Example 1;
    - `ShapeSyntax.ShapeMapExamples` — Examples 1 to 3 and checks of Sec. 3 and 4;
    - `ShapeSyntax.Gap` — `appInfo` as a JSON-LD structure (argument) and the proof that the
      printed Sec. 4 rule for the object of P is inconsistent.
  * SHACL Compact Syntax (SHACL Community Group draft, 9 January 2018,
    https://w3c.github.io/shacl/shacl-compact-syntax/):
    - `ShapeSyntax.ShaclcSyntax` — the ANTLR grammar: lexer rules, parser rules as abstract
      syntax, a total parser;
    - `ShapeSyntax.ShaclcTranslate` — every production rule as a function to SHACL RDF
      triples, with IRI resolution, the SPARQL datatype list and well-formedness as
      parameters; `translate_preds` states the "subset of SHACL Core" limit;
    - `ShapeSyntax.ShaclcExamples`, `ShapeSyntax.ShaclcChecks` — the Person example and its
      Turtle graph (up to isomorphism), the shapeClass snippet, one check per rule, IANA data.
  * `ShapeSyntax.Lex` — local RDF model, graph isomorphism by a blank-node mapping, and the
    Turtle / SPARQL terminals both grammars share.

  Coverage, limits and observations: audit/semweb/coverage/shape-syntax.md.
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
end Owl2Verify.SemWeb.Full.ShapeSyntax
