import Owl2Verify.SemWeb.Full.Shex.ShExCChecks

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCChecks3

  Continuation of `ShExCChecks.lean`: the terminal productions, rejections, and RFC 3986 resolution.  (Split because the kernel evaluation of the
  checks needs several gigabytes of memory per file.)
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-! ## Tokens: the terminal productions -/

/-- [67] CODE and [68] REPEAT_RANGE; the same `{` opens a shape and a repeat range. -/
theorem t67_68 :
    lex "{ a\\%b %}" = some [.code " a%b "] ∧
    lex "{2}" = some [.repeatRange 2 .same] ∧ lex "{2,}" = some [.repeatRange 2 .unbounded] ∧
    lex "{2,*}" = some [.repeatRange 2 .unbounded] ∧ lex "{2,3}" = some [.repeatRange 2 (.upto 3)] ∧
    lex "{ 2 }" = some [.punct "{", .integer "2", .punct "}"] := by decide +kernel

/-- [69] RDF_TYPE is the word `a` only; other words must be keywords (case-insensitive). -/
theorem t69 :
    lex "a" = some [.rdfType] ∧ lex "a:b" = some [.pnameLn "a" "b"] ∧ lex "ab" = none ∧
    lex "iri Literal" = some [.kw "IRI", .kw "LITERAL"] ∧ lex "true false" = some [.boolean true, .boolean false] ∧
    lex "TRUE" = none := by decide +kernel

/-- [18t] IRIREF with UCHAR; forbidden characters. -/
theorem t18t :
    lex "<a\\u0062c>" = some [.iriref "abc"] ∧ lex "<a b>" = none ∧ lex "<a\\b>" = none ∧
    lex "<a{b>" = none ∧ lex "<>" = some [.iriref ""] := by decide +kernel

/-- [140s] PNAME_NS, [141s] PNAME_LN, [168s] PN_PREFIX, [77] PN_LOCAL, [170s] PLX,
    [171s] PERCENT, [172s] HEX, [173s] PN_LOCAL_ESC; as printed a local name may end in `.`
    (Observation 33). -/
theorem t140_173 :
    lex "ex:" = some [.pnameNs "ex"] ∧ lex ":" = some [.pnameNs ""] ∧
    lex "ex:a\\.b" = some [.pnameLn "ex" "a.b"] ∧ lex "ex:%4a" = some [.pnameLn "ex" "%4a"] ∧
    lex "ex:%4" = some [.pnameNs "ex", .punct "%", .integer "4"] ∧
    lex "e.x:1a:b" = some [.pnameLn "e.x" "1a:b"] ∧ lex "ex:\\q" = none ∧
    lex "ex:a." = some [.pnameLn "ex" "a."] ∧ lex "e.:x" = none := by
  decide +kernel

/-- [164s] PN_CHARS_BASE, [165s] PN_CHARS_U, [167s] PN_CHARS: non-ASCII name characters. -/
theorem t164_167 :
    lex "ex:é" = some [.pnameLn "ex" "é"] ∧ lex "é:x" = some [.pnameLn "é" "x"] ∧
    lex "ex:a·b" = some [.pnameLn "ex" "a·b"] ∧ lex "ex:·b" = none := by
  decide +kernel

/-- [70] ATPNAME_NS, [71] ATPNAME_LN, [145s] LANGTAG, and `@` alone. -/
theorem t70_145 :
    lex "@ex:" = some [.atPnameNs "ex"] ∧ lex "@ex:S" = some [.atPnameLn "ex" "S"] ∧
    lex "@en-US" = some [.langtag "en-US"] ∧ lex "@<a>" = some [.punct "@", .iriref "a"] ∧
    lex "@~" = some [.punct "@", .punct "~"] ∧ lex "@en-" = some [.langtag "en", .punct "-"] := by
  decide +kernel

/-- [72] REGEXP: the pattern with `\/` and UCHAR unescaped, the other escapes verbatim,
    flags `[smix]*`. -/
theorem t72 :
    lex "/a\\/b\\t\\U0001D4B8/smix" = some [.regexp ("a/b\\t" ++ String.singleton (Char.ofNat 0x1D4B8)) "smix"] ∧
    lex "/ab\\q/" = none ∧ lex "//" = some [.punct "//"] ∧ lex "/a\nb/" = none := by decide +kernel

/-- [142s] BLANK_NODE_LABEL. -/
theorem t142 :
    lex "_:b1" = some [.blank "b1"] ∧ lex "_:b.c" = some [.blank "b.c"] ∧
    lex "_:b." = some [.blank "b", .punct "."] ∧ lex "_:-" = none := by decide +kernel

/-- [19t] INTEGER, [20t] DECIMAL, [21t] DOUBLE, [155s] EXPONENT. -/
theorem t19_21 :
    lex "1 -2 +3" = some [.integer "1", .integer "-2", .integer "+3"] ∧
    lex "1.5 .5 -.5" = some [.decimal "1.5", .decimal ".5", .decimal "-.5"] ∧
    lex "1e3 1.e3 1.5E-2 .5e+1" = some [.double "1e3", .double "1.e3", .double "1.5E-2", .double ".5e+1"] ∧
    lex "1." = some [.integer "1", .punct "."] ∧ lex "+ - ." = some [.punct "+", .punct "-", .punct "."] := by
  decide +kernel

/-- [156s]-[159s] the four string literals and [73]-[76] the four language-tagged ones, with
    [160s] ECHAR and [26t] UCHAR unescaped. -/
theorem t156_76 :
    lex "'a\\n\\u0041'" = some [.str "a\nA"] ∧ lex "\"a'\\\"\"" = some [.str "a'\""] ∧
    lex "'''a''b\n'''" = some [.str "a''b\n"] ∧ lex "\"\"\"a\"b\"\"\"" = some [.str "a\"b"] ∧
    lex "'a'@en" = some [.langStr "a" "en"] ∧ lex "\"a\"@en-US" = some [.langStr "a" "en-US"] ∧
    lex "'''a'''@fr" = some [.langStr "a" "fr"] ∧ lex "\"\"\"a\"\"\"@fr" = some [.langStr "a" "fr"] ∧
    lex "'a" = none ∧ lex "'a\nb'" = none ∧ lex "'\\q'" = none ∧
    lex "'a' @en" = some [.str "a", .langtag "en"] := by
  decide +kernel

/-- [98] PASSED TOKENS: white space, `#` comments and block comments; Observation 32 on
    `**/`. -/
theorem t98 :
    lex " \t\r\n IRI # c\n BNODE /* x */ LITERAL /* * y */ NONLITERAL" =
      some [.kw "IRI", .kw "BNODE", .kw "LITERAL", .kw "NONLITERAL"] ∧
    lex "IRI#c" = some [.kw "IRI"] ∧ lex "/* a **/ IRI" = none ∧ lex "/* a */ IRI" = some [.kw "IRI"] ∧
    lex "/* a" = none := by
  decide +kernel

/-- Trailing context-free failures: a triple constraint needs a value expression, a shape
    needs its braces, trailing tokens are rejected. -/
theorem p_rejects :
    parseShExC "<http://a/S> { <http://a/p> }" = none ∧ parseShExC "<http://a/S> { <http://a/p> ." = none ∧
    parseShExC "<http://a/S> { } }" = none ∧ parseShExC "p:S { }" = none ∧
    parseShExC "<http://a/S> { <http://a/p> .{3,2} }" ≠ none := by
  decide +kernel

/-- [18t] IRIREF delegates relative IRI resolution to RFC 3986 Sec. 5.2; the normal examples
    of RFC 3986 Sec. 5.4.1 against the base `http://a/b/c/d;p?q`. -/
theorem resolve_rfc3986 :
    resolveIRI "http://a/b/c/d;p?q" "g:h" = "g:h" ∧ resolveIRI "http://a/b/c/d;p?q" "g" = "http://a/b/c/g" ∧
    resolveIRI "http://a/b/c/d;p?q" "./g" = "http://a/b/c/g" ∧
    resolveIRI "http://a/b/c/d;p?q" "g/" = "http://a/b/c/g/" ∧
    resolveIRI "http://a/b/c/d;p?q" "/g" = "http://a/g" ∧
    resolveIRI "http://a/b/c/d;p?q" "//g" = "http://g" ∧
    resolveIRI "http://a/b/c/d;p?q" "?y" = "http://a/b/c/d;p?y" ∧
    resolveIRI "http://a/b/c/d;p?q" "g?y" = "http://a/b/c/g?y" ∧
    resolveIRI "http://a/b/c/d;p?q" "#s" = "http://a/b/c/d;p?q#s" ∧
    resolveIRI "http://a/b/c/d;p?q" "g#s" = "http://a/b/c/g#s" ∧
    resolveIRI "http://a/b/c/d;p?q" "" = "http://a/b/c/d;p?q" ∧
    resolveIRI "http://a/b/c/d;p?q" "." = "http://a/b/c/" ∧
    resolveIRI "http://a/b/c/d;p?q" "./" = "http://a/b/c/" ∧
    resolveIRI "http://a/b/c/d;p?q" ".." = "http://a/b/" ∧
    resolveIRI "http://a/b/c/d;p?q" "../" = "http://a/b/" ∧
    resolveIRI "http://a/b/c/d;p?q" "../g" = "http://a/b/g" ∧
    resolveIRI "http://a/b/c/d;p?q" "../.." = "http://a/" ∧
    resolveIRI "http://a/b/c/d;p?q" "../../g" = "http://a/g" ∧
    resolveIRI "http://a/b/c/d;p?q" "../../../g" = "http://a/g" ∧
    resolveIRI "http://a/b/c/d;p?q" "g/./h" = "http://a/b/c/g/h" ∧
    resolveIRI "http://a/b/c/d;p?q" "g/../h" = "http://a/b/c/h" ∧
    resolveIRI "http://www.w3.org/ns/shex#" "Schema" = "http://www.w3.org/ns/Schema" := by
  decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
