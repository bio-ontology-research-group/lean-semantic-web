import LeanSemanticWeb.Specs.TurtleFamily

/-!
  Defect statements for the Turtle family module (batch d9).

  * NSYN-6: Turtle 2.5.2 prose for `xsd:double` against grammar production [21].
  * NSYN-11 (the NIL part): TriG production [160s] is never referenced.
  * NSYN-2 and NSYN-10 are covered by existing theorems (`TriG.ex3_as_printed_not_trig`,
    `Turtle.ex24_as_printed_undefined_prefix`, `Turtle.ex25_vs_ex26`).
-/

namespace LeanSemanticWeb.Specs.TurtleFamily.DefectProofs

open LeanSemanticWeb.Specs.TurtleFamily

/-! ### NSYN-6 -/

/-- Turtle 2.5.2 prose (non-normative), transcribed here: a double is a mantissa, the letter "e"
or "E", and an exponent; "The exponent matches the regular expression `[+-]?[0-9]+` and the
mantissa one of these regular expressions: `[+-]?[0-9]+\.[0-9]+`, `[+-]?\.[0-9]+` or
`[+-]?[0-9]`" (the last one has no `+`, as printed). -/
def proseDouble : Re :=
  let sign : Re := .opt (.cls [(0x2B, 0x2B), (0x2D, 0x2D)])
  let digit : Re := .cls [rDigit]
  let mantissa : Re :=
    .alt (.seq sign (.seq (.plus digit) (.seq (.chr 0x2E) (.plus digit))))
      (.alt (.seq sign (.seq (.chr 0x2E) (.plus digit))) (.seq sign digit))
  .seq mantissa (.seq (.cls [(0x45, 0x45), (0x65, 0x65)]) (.seq sign (.plus digit)))

/-- NSYN-6 (Turtle 2.5.2 against grammar [21] `DOUBLE`): the prose agrees with the grammar on the
document's own example `4.2E9`, but the grammar accepts `1.e5` and `12e3` (and `.5e1` is accepted
by both), which the prose regular expressions reject. Depends on `proseDouble`, the prose
transcribed here. -/
theorem nsyn_6_prose_double_vs_grammar :
    proseDouble.accepts (cps! "4.2E9") = true ∧ Turtle.DOUBLE.accepts (cps! "4.2E9") = true ∧
    proseDouble.accepts (cps! "1.e5") = false ∧ Turtle.DOUBLE.accepts (cps! "1.e5") = true ∧
    proseDouble.accepts (cps! "12e3") = false ∧ Turtle.DOUBLE.accepts (cps! "12e3") = true ∧
    proseDouble.accepts (cps! ".5e1") = true ∧ Turtle.DOUBLE.accepts (cps! ".5e1") = true := by
  decide +kernel

/-! ### NSYN-11: TriG `NIL` -/

/-- TriG section 4.5, productions [1g]-[172s] as (label, name, nonterminals occurring in the
right-hand side outside quotes and character classes), generated from the saved text of the
grammar (helper transcription made here). -/
def trigProductions : List (String × String × List String) :=
  [
  ("1g", "trigDoc", ["block", "directive"]),
  ("2g", "block", ["labelOrSubject", "triples2", "triplesOrGraph", "wrappedGraph"]),
  ("3g", "triplesOrGraph", ["labelOrSubject", "predicateObjectList", "wrappedGraph"]),
  ("4g", "triples2", ["blankNodePropertyList", "collection", "predicateObjectList"]),
  ("5g", "wrappedGraph", ["triplesBlock"]),
  ("6g", "triplesBlock", ["triples", "triplesBlock"]),
  ("7g", "labelOrSubject", ["BlankNode", "iri"]),
  ("3", "directive", ["base", "prefixID", "sparqlBase", "sparqlPrefix"]),
  ("4", "prefixID", ["IRIREF", "PNAME_NS"]),
  ("5", "base", ["IRIREF"]),
  ("5s", "sparqlPrefix", ["IRIREF", "PNAME_NS"]),
  ("6s", "sparqlBase", ["IRIREF"]),
  ("6", "triples", ["blankNodePropertyList", "predicateObjectList", "subject"]),
  ("7", "predicateObjectList", ["objectList", "verb"]),
  ("8", "objectList", ["object"]),
  ("9", "verb", ["predicate"]),
  ("10", "subject", ["blank", "iri"]),
  ("11", "predicate", ["iri"]),
  ("12", "object", ["blank", "blankNodePropertyList", "iri", "literal"]),
  ("13", "literal", ["BooleanLiteral", "NumericLiteral", "RDFLiteral"]),
  ("14", "blank", ["BlankNode", "collection"]),
  ("15", "blankNodePropertyList", ["predicateObjectList"]),
  ("16", "collection", ["object"]),
  ("17", "NumericLiteral", ["DECIMAL", "DOUBLE", "INTEGER"]),
  ("128s", "RDFLiteral", ["LANGTAG", "String", "iri"]),
  ("133s", "BooleanLiteral", []),
  ("18", "String", ["STRING_LITERAL_LONG_QUOTE", "STRING_LITERAL_LONG_SINGLE_QUOTE", "STRING_LITERAL_QUOTE", "STRING_LITERAL_SINGLE_QUOTE"]),
  ("135s", "iri", ["IRIREF", "PrefixedName"]),
  ("136s", "PrefixedName", ["PNAME_LN", "PNAME_NS"]),
  ("137s", "BlankNode", ["ANON", "BLANK_NODE_LABEL"]),
  ("19", "IRIREF", ["UCHAR"]),
  ("139s", "PNAME_NS", ["PN_PREFIX"]),
  ("140s", "PNAME_LN", ["PNAME_NS", "PN_LOCAL"]),
  ("141s", "BLANK_NODE_LABEL", ["PN_CHARS", "PN_CHARS_U"]),
  ("144s", "LANGTAG", []),
  ("20", "INTEGER", []),
  ("21", "DECIMAL", []),
  ("22", "DOUBLE", ["EXPONENT"]),
  ("154s", "EXPONENT", []),
  ("23", "STRING_LITERAL_QUOTE", ["ECHAR", "UCHAR"]),
  ("24", "STRING_LITERAL_SINGLE_QUOTE", ["ECHAR", "UCHAR"]),
  ("25", "STRING_LITERAL_LONG_SINGLE_QUOTE", ["ECHAR", "UCHAR"]),
  ("26", "STRING_LITERAL_LONG_QUOTE", ["ECHAR", "UCHAR"]),
  ("27", "UCHAR", ["HEX"]),
  ("159s", "ECHAR", []),
  ("160s", "NIL", ["WS"]),
  ("161s", "WS", []),
  ("162s", "ANON", ["WS"]),
  ("163s", "PN_CHARS_BASE", []),
  ("164s", "PN_CHARS_U", ["PN_CHARS_BASE"]),
  ("166s", "PN_CHARS", ["PN_CHARS_U"]),
  ("167s", "PN_PREFIX", ["PN_CHARS", "PN_CHARS_BASE"]),
  ("168s", "PN_LOCAL", ["PLX", "PN_CHARS", "PN_CHARS_U"]),
  ("169s", "PLX", ["PERCENT", "PN_LOCAL_ESC"]),
  ("170s", "PERCENT", ["HEX"]),
  ("171s", "HEX", []),
  ("172s", "PN_LOCAL_ESC", [])
  ]

/-- Productions that no production refers to. -/
def unreferenced : List String :=
  (trigProductions.map (·.2.1)).filter fun n =>
    !(trigProductions.any fun p => p.2.2.contains n)

/-- NSYN-11 (TriG [160s], NIL part only): the only productions of the TriG grammar that no other
production uses are the start symbol `trigDoc` and `NIL`; `NIL` is defined (and the module's
`TriG.nil_production` shows what it matches) but unused, since `collection` is
`'(' object* ')'`.  Depends on `trigProductions` (transcribed here).  The "five" against "six"
state items and the N-Triples non-normative marking are not stated: the TriG list does have six
items, and the marking is prose. -/
theorem nsyn_11_trig_nil_unused :
    trigProductions.length = 57 ∧ unreferenced = ["trigDoc", "NIL"] := by
  decide +kernel

end LeanSemanticWeb.Specs.TurtleFamily.DefectProofs
