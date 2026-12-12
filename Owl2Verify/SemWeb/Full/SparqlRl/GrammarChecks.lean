import Owl2Verify.SemWeb.Full.SparqlRl.Grammar
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.GrammarChecks

  The grammar of SPARQL 1.2 RL 7.6 run on the notes of 7.6, on non-sentences and on single
  terminals; the escape rules of 7.5. The example texts are in `GrammarExamples1`-`3`.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.GrammarChecks
open Owl2Verify.SemWeb.Full.SparqlRl.Ebnf Owl2Verify.SemWeb.Full.SparqlRl.Grammar

def rec (s : String) : Bool := recognize grammar 100 s
def term (nt s : String) : Bool := recognizeAs grammar 60 nt s

/-! ## Grammar notes and non-sentences -/

/-- Note 2: keywords are case-insensitive. -/
theorem grammar_keywords_ci : rec "rule { ?x :p ?y } where { ?x :q ?y }" = true := by decide +kernel

/-- Note 2: ... "except for 'a', which is case-sensitive". -/
theorem grammar_a_cs :
    rec "RULE { ?x a :C } WHERE { ?x :q ?y }" = true ∧
    rec "RULE { ?x A :C } WHERE { ?x :q ?y }" = false := by decide +kernel

/-- Note 4: "Variables are not allowed in a DATA block." -/
theorem grammar_data_no_vars :
    rec "DATA { :s :p :o }" = true ∧ rec "DATA { ?x :p :o }" = false := by decide +kernel

/-- [11]: a rule needs WHERE; [14]: NOT inside a NOT is not allowed ([19], [20]). -/
theorem grammar_non_sentences :
    rec "RULE { ?x :p ?y }" = false ∧
    rec "RULE { } WHERE { NOT { NOT { ?x :p ?y } } }" = false := by decide +kernel

/-! ## Terminals -/

theorem terminals_ok :
    term "VAR1" "?x" = true ∧ term "VAR2" "$x1" = true ∧ term "PNAME_LN" ":db" = true ∧
    term "PNAME_NS" "rdf:" = true ∧ term "IRIREF" "<http://example/>" = true ∧
    term "INTEGER" "42" = true ∧ term "DECIMAL" "9.0" = true ∧ term "DOUBLE" "1e5" = true ∧
    term "LANG_DIR" "@en--ltr" = true ∧ term "STRING_LITERAL2" "\"abc\"" = true ∧
    term "STRING_LITERAL_LONG1" "'''a'b'''" = true ∧ term "BLANK_NODE_LABEL" "_:b1" = true ∧
    term "NIL" "( )" = true ∧ term "ANON" "[ ]" = true := by
  decide +kernel

theorem terminals_bad :
    term "BLANK_NODE_LABEL" "_:b." = false ∧ term "IRIREF" "<a b>" = false ∧
    term "VAR1" "?" = false ∧ term "STRING_LITERAL1" "'a\nb'" = false ∧
    term "DECIMAL" "9." = false := by
  decide +kernel

/-! ## 7.5 Escape sequences -/

theorem escapes :
    unescape .string "a\\tb".toList = some ['a', Char.ofNat 9, 'b'] ∧
    unescape .string "\\u0041".toList = some ['A'] ∧
    unescape .string "\\uD800".toList = none ∧
    unescape .iri "\\U0001F600".toList = some [Char.ofNat 0x1F600] ∧
    unescape .iri "\\n".toList = none ∧
    unescape .localName "a\\~b".toList = some ['a', '~', 'b'] ∧
    unescape .localName "\\u0041".toList = none := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl.GrammarChecks
