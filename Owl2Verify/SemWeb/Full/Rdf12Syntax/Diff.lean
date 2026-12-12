import Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples
import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleEval

/-!
# Differences between the RDF 1.1 and RDF 1.2 concrete syntaxes, as checks

The full diff list (every production, state item and rule that is new or changed) is in the
coverage file; this file checks the changes that can be stated on strings: what the 1.1 rule
accepted and the 1.2 rule rejects, or the other way round.  The 1.1 forms are in `Base`
(`LANGTAG11`, `PN_CHARS_U_NT11`, `BLANK_NODE_LABEL_NT11`, `DOUBLE_TRIG`, which is also the
RDF 1.1 Turtle [21]) and below (`canonChar11`).
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.Diff

open Owl2Verify.SemWeb.Full.Rdf12Syntax

/-- N-Triples / N-Quads: RDF 1.1 `PN_CHARS_U` contained `':'`, RDF 1.2 does not.  `_:a:b` was a
blank node label in 1.1 N-Triples and is not one in 1.2, so a 1.1 document using it is not a
1.2 document (Observation 2: against N-Triples Appendix E "any document complying with the old
version complies with the new version").  Labels without `:` are unchanged. -/
theorem bnode_colon_removed :
    BLANK_NODE_LABEL_NT11.accepts (cps! "_:a:b") = true ∧
    BLANK_NODE_LABEL.accepts (cps! "_:a:b") = false ∧
    BLANK_NODE_LABEL_NT11.accepts (cps! "_:a.b") = true ∧
    BLANK_NODE_LABEL.accepts (cps! "_:a.b") = true ∧
    NTriples.conforms testParams (cps! "_:a:b <http://a/p> <http://a/o> .\n") = false ∧
    NTriples.conforms testParams (cps! "_:ab <http://a/p> <http://a/o> .\n") = true := by
  decide +kernel

/-- `LANGTAG` became `LANG_DIR`: every 1.1 tag token is still a token, and `--ltr`/`--rtl` are
new. -/
theorem langtag_to_lang_dir :
    LANGTAG11.accepts (cps! "@en-US") = true ∧ LANG_DIR.accepts (cps! "@en-US") = true ∧
    LANGTAG11.accepts (cps! "@en--ltr") = false ∧ LANG_DIR.accepts (cps! "@en--ltr") = true ∧
    LANGTAG11.accepts (cps! "@ar--rtl") = false ∧ LANG_DIR.accepts (cps! "@ar--rtl") = true := by
  decide +kernel

/-- New in 1.2: the language tag must be well-formed BCP 47 and the direction `ltr` or `rtl`
(1.1 only had the token).  `@cantbethislong` (test `ntriples-langdir-bad-4`) is a 1.1 token. -/
theorem lang_wellformedness_new :
    LANGTAG11.accepts (cps! "@cantbethislong") = true ∧
    NTriples.conforms testParams (cps! "<http://a/s> <http://a/p> \"x\"@cantbethislong .") = false ∧
    NTriples.conforms testParams (cps! "<http://a/s> <http://a/p> \"x\"@en--up .") = false := by
  decide +kernel

/-- Turtle [45] was rewritten in 1.2; it denotes the same set as RDF 1.1 Turtle [21], which TriG
1.2 [50] still uses.  Checked on the forms that distinguish the alternatives. -/
def doubleSamples : List Text :=
  [cps! "1.5e3", cps! "1.e3", cps! "1E3", cps! ".5e-3", cps! "+1.0E+3", cps! "-.1e1",
   cps! "1.5", cps! "1.", cps! ".e3", cps! "e3", cps! "1e", cps! ".5", cps! "1..5e3", cps! "+-1e3"]

theorem double_rewritten_same :
    doubleSamples.all (fun s => TurtleSyntax.DOUBLE.accepts s == TurtleSyntax.DOUBLE_TRIG.accepts s) = true ∧
    (doubleSamples.filter TurtleSyntax.DOUBLE.accepts).length = 6 := by
  decide +kernel

/-- RDF 1.1 Canonical N-Triples: "Characters MUST NOT be represented by UCHAR", and ECHAR only
for U+0022, U+005C, U+000A, U+000D. -/
def canonChar11 (c : Nat) : Text :=
  if c = 0x22 then cps! "\\\"" else if c = 0x5C then cps! "\\\\"
  else if c = 0x0A then cps! "\\n" else if c = 0x0D then cps! "\\r" else [c]

/-- Canonical form changed: 1.2 writes TAB as `\t`, BACKSPACE as `\b` and other control
characters and U+007F as `UCHAR`; 1.1 wrote them natively.  Printable characters are unchanged. -/
theorem canonical_chars_changed :
    canonChar11 0x09 = [0x09] ∧ NTriples.canonChar 0x09 = cps! "\\t" ∧
    canonChar11 0x07 = [0x07] ∧ NTriples.canonChar 0x07 = cps! "\\u0007" ∧
    canonChar11 0x7F = [0x7F] ∧ NTriples.canonChar 0x7F = cps! "\\u007F" ∧
    ([0x41, 0xE9, 0x22, 0x5C, 0x0A, 0x0D].all fun c => canonChar11 c == NTriples.canonChar c) = true := by
  decide +kernel

/-- New in 1.2: numeric escapes for surrogates are errors (1.1 was silent, see Observation TTL-5
of the RDF 1.1 translation). -/
theorem surrogate_escapes_rejected :
    NTriples.conforms testParams (cps! "<http://a/s> <http://a/p> \"\\uD800\" .") = false ∧
    TurtleEval.conformsTurtle testParams (cps! "<http://a/s> <http://a/p> \"\\uD800\" .") = false ∧
    NTriples.conforms testParams (cps! "<http://a/s> <http://a/p> \"\\uD7FF\" .") = true := by
  decide +kernel

/-- New tokens and statements: a 1.1 document (no triple terms, no `VERSION`) parses unchanged;
a 1.2 document using the new forms is not derivable from 1.1 tokens (`<<` cannot start an
`IRIREF`, which excludes `<`). -/
theorem new_forms :
    IRIREF.accepts (cps! "<<a>") = false ∧
    NTriples.conforms testParams (cps! "VERSION \"1.2\"\n<http://a/s> <http://a/p> <<( <http://a/s> <http://a/p> <http://a/o> )>> .") = true ∧
    TurtleEval.conformsTurtle testParams (cps! "@version \"1.2\" .\n<http://a/s> <http://a/p> <http://a/o> {| <http://a/q> 1 |} .") = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12Syntax.Diff
