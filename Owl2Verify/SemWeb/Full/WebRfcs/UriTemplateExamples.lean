import Owl2Verify.SemWeb.Full.WebRfcs.UriTemplate
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.UriTemplateExamples

  Every example of RFC 6570 sections 1.1, 1.2 (Levels 1 to 4), 2.4.1, 2.4.2 and 3.2.1 - 3.2.9,
  as checks of both the normative expansion (`expand`, Section 3) and the non-normative
  Appendix A algorithm (`appendixA`).  Expected strings are copied from the RFC text.
  Further checks: the grammar (valid and invalid templates, the erratum), the levels, the
  error behaviour of Section 3, and two places where Appendix A and Section 3.2.1 differ.
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.UriTemplate

/-- Shorthand: a string value. -/
def s (x : String) : Value := .str x.toList
/-- Shorthand: a list value with all members defined. -/
def l (xs : List String) : Value := .list (xs.map fun x => some x.toList)
/-- Shorthand: an associative array with all values defined. -/
def a (xs : List (String × String)) : Value := .assoc (xs.map fun p => (p.1.toList, some p.2.toList))

/-- 3.2: "The examples in the subsections below use the following definitions for variable
values" (`undef := null` is the absence of a binding).  The Level 1-4 tables of 1.2 use the
same values for the same names. -/
def vars32 : Vars :=
  [("count".toList, l ["one", "two", "three"]),
   ("dom".toList, l ["example", "com"]),
   ("dub".toList, s "me/too"),
   ("hello".toList, s "Hello World!"),
   ("half".toList, s "50%"),
   ("var".toList, s "value"),
   ("who".toList, s "fred"),
   ("base".toList, s "http://example.com/home/"),
   ("path".toList, s "/foo/bar"),
   ("list".toList, l ["red", "green", "blue"]),
   ("keys".toList, a [("semi", ";"), ("dot", "."), ("comma", ",")]),
   ("v".toList, s "6"),
   ("x".toList, s "1024"),
   ("y".toList, s "768"),
   ("empty".toList, s ""),
   ("empty_keys".toList, .assoc [])]

/-- A check succeeds when both the Section 3 expansion and Appendix A give the expected
string, and Appendix A reports no error. -/
def checkBoth (vs : Vars) (cases : List (String × String)) : Bool :=
  cases.all fun c =>
    expand vs c.1.toList == some c.2.toList &&
    appendixA implAll vs c.1.toList == (c.2.toList, [])

/-! ## 1.1 Overview -/

/-- 1.1: `query := "mycelium"`, `number := 100`; then without `query`; then with neither. -/
theorem ex_1_1 :
    checkBoth [("query".toList, s "mycelium"), ("number".toList, s "100")]
      [("http://www.example.com/foo{?query,number}", "http://www.example.com/foo?query=mycelium&number=100")] = true ∧
    checkBoth [("number".toList, s "100")]
      [("http://www.example.com/foo{?query,number}", "http://www.example.com/foo?number=100")] = true ∧
    checkBoth []
      [("http://www.example.com/foo{?query,number}", "http://www.example.com/foo")] = true := by
  decide +kernel

/-- 1.1: the three templates of the overview are templates (Level 1, 4 and 3). -/
theorem ex_1_1_levels :
    ((parseTemplate "http://example.com/~{username}/".toList).map templateLevel) = some 1 ∧
    ((parseTemplate "http://example.com/dictionary/{term:1}/{term}".toList).map templateLevel) = some 4 ∧
    ((parseTemplate "http://example.com/search{?q,lang}".toList).map templateLevel) = some 3 := by
  decide +kernel

/-! ## 1.2 Levels and Expression Types (every row of the four tables) -/

/-- 1.2 Level 1 examples. -/
theorem ex_1_2_level1 : checkBoth vars32
    [("{var}", "value"), ("{hello}", "Hello%20World%21")] = true := by decide +kernel

/-- 1.2 Level 2 examples. -/
theorem ex_1_2_level2 : checkBoth vars32
    [("{+var}", "value"), ("{+hello}", "Hello%20World!"), ("{+path}/here", "/foo/bar/here"),
     ("here?ref={+path}", "here?ref=/foo/bar"),
     ("X{#var}", "X#value"), ("X{#hello}", "X#Hello%20World!")] = true := by decide +kernel

/-- 1.2 Level 3 examples. -/
theorem ex_1_2_level3 : checkBoth vars32
    [("map?{x,y}", "map?1024,768"), ("{x,hello,y}", "1024,Hello%20World%21,768"),
     ("{+x,hello,y}", "1024,Hello%20World!,768"), ("{+path,x}/here", "/foo/bar,1024/here"),
     ("{#x,hello,y}", "#1024,Hello%20World!,768"), ("{#path,x}/here", "#/foo/bar,1024/here"),
     ("X{.var}", "X.value"), ("X{.x,y}", "X.1024.768"),
     ("{/var}", "/value"), ("{/var,x}/here", "/value/1024/here"),
     ("{;x,y}", ";x=1024;y=768"), ("{;x,y,empty}", ";x=1024;y=768;empty"),
     ("{?x,y}", "?x=1024&y=768"), ("{?x,y,empty}", "?x=1024&y=768&empty="),
     ("?fixed=yes{&x}", "?fixed=yes&x=1024"), ("{&x,y,empty}", "&x=1024&y=768&empty=")] = true := by
  decide +kernel

/-- 1.2 Level 4 examples: simple, `+`, `#`. -/
theorem ex_1_2_level4a : checkBoth vars32
    [("{var:3}", "val"), ("{var:30}", "value"), ("{list}", "red,green,blue"),
     ("{list*}", "red,green,blue"), ("{keys}", "semi,%3B,dot,.,comma,%2C"),
     ("{keys*}", "semi=%3B,dot=.,comma=%2C"),
     ("{+path:6}/here", "/foo/b/here"), ("{+list}", "red,green,blue"),
     ("{+list*}", "red,green,blue"), ("{+keys}", "semi,;,dot,.,comma,,"),
     ("{+keys*}", "semi=;,dot=.,comma=,"),
     ("{#path:6}/here", "#/foo/b/here"), ("{#list}", "#red,green,blue"),
     ("{#list*}", "#red,green,blue"), ("{#keys}", "#semi,;,dot,.,comma,,"),
     ("{#keys*}", "#semi=;,dot=.,comma=,")] = true := by decide +kernel

/-- 1.2 Level 4 examples: `.`, `/`, `;`. -/
theorem ex_1_2_level4b : checkBoth vars32
    [("X{.var:3}", "X.val"), ("X{.list}", "X.red,green,blue"), ("X{.list*}", "X.red.green.blue"),
     ("X{.keys}", "X.semi,%3B,dot,.,comma,%2C"), ("X{.keys*}", "X.semi=%3B.dot=..comma=%2C"),
     ("{/var:1,var}", "/v/value"), ("{/list}", "/red,green,blue"), ("{/list*}", "/red/green/blue"),
     ("{/list*,path:4}", "/red/green/blue/%2Ffoo"), ("{/keys}", "/semi,%3B,dot,.,comma,%2C"),
     ("{/keys*}", "/semi=%3B/dot=./comma=%2C"),
     ("{;hello:5}", ";hello=Hello"), ("{;list}", ";list=red,green,blue"),
     ("{;list*}", ";list=red;list=green;list=blue"), ("{;keys}", ";keys=semi,%3B,dot,.,comma,%2C"),
     ("{;keys*}", ";semi=%3B;dot=.;comma=%2C")] = true := by decide +kernel

/-- 1.2 Level 4 examples: `?`, `&`. -/
theorem ex_1_2_level4c : checkBoth vars32
    [("{?var:3}", "?var=val"), ("{?list}", "?list=red,green,blue"),
     ("{?list*}", "?list=red&list=green&list=blue"), ("{?keys}", "?keys=semi,%3B,dot,.,comma,%2C"),
     ("{?keys*}", "?semi=%3B&dot=.&comma=%2C"),
     ("{&var:3}", "&var=val"), ("{&list}", "&list=red,green,blue"),
     ("{&list*}", "&list=red&list=green&list=blue"), ("{&keys}", "&keys=semi,%3B,dot,.,comma,%2C"),
     ("{&keys*}", "&semi=%3B&dot=.&comma=%2C")] = true := by decide +kernel

/-! ## 2.4 Value modifiers -/

/-- 2.4.1: `var := "value"`, `semi := ";"`. -/
theorem ex_2_4_1 : checkBoth [("var".toList, s "value"), ("semi".toList, s ";")]
    [("{var}", "value"), ("{var:20}", "value"), ("{var:3}", "val"), ("{semi}", "%3B"),
     ("{semi:2}", "%3B")] = true := by decide +kernel

/-- 2.4.2: `year := ("1965", "2000", "2012")`, `dom := ("example", "com")`, and the
`/mapper{?address*}` example with an address record. -/
theorem ex_2_4_2 :
    checkBoth [("year".toList, l ["1965", "2000", "2012"]), ("dom".toList, l ["example", "com"])]
      [("find{?year*}", "find?year=1965&year=2000&year=2012"), ("www{.dom*}", "www.example.com")] = true ∧
    checkBoth [("address".toList, a [("city", "Newport Beach"), ("state", "CA")])]
      [("/mapper{?address*}", "/mapper?city=Newport%20Beach&state=CA")] = true := by
  decide +kernel

/-! ## 3.2 Expression expansion (every row of 3.2.1 - 3.2.9) -/

/-- 3.2.1 Variable expansion. -/
theorem ex_3_2_1 : checkBoth vars32
    [("{count}", "one,two,three"), ("{count*}", "one,two,three"), ("{/count}", "/one,two,three"),
     ("{/count*}", "/one/two/three"), ("{;count}", ";count=one,two,three"),
     ("{;count*}", ";count=one;count=two;count=three"), ("{?count}", "?count=one,two,three"),
     ("{?count*}", "?count=one&count=two&count=three"),
     ("{&count*}", "&count=one&count=two&count=three")] = true := by decide +kernel

/-- 3.2.2 Simple string expansion. -/
theorem ex_3_2_2 : checkBoth vars32
    [("{var}", "value"), ("{hello}", "Hello%20World%21"), ("{half}", "50%25"), ("O{empty}X", "OX"),
     ("O{undef}X", "OX"), ("{x,y}", "1024,768"), ("{x,hello,y}", "1024,Hello%20World%21,768"),
     ("?{x,empty}", "?1024,"), ("?{x,undef}", "?1024"), ("?{undef,y}", "?768"),
     ("{var:3}", "val"), ("{var:30}", "value"), ("{list}", "red,green,blue"),
     ("{list*}", "red,green,blue"), ("{keys}", "semi,%3B,dot,.,comma,%2C"),
     ("{keys*}", "semi=%3B,dot=.,comma=%2C")] = true := by decide +kernel

/-- 3.2.3 Reserved expansion. -/
theorem ex_3_2_3 : checkBoth vars32
    [("{+var}", "value"), ("{+hello}", "Hello%20World!"), ("{+half}", "50%25"),
     ("{base}index", "http%3A%2F%2Fexample.com%2Fhome%2Findex"),
     ("{+base}index", "http://example.com/home/index"), ("O{+empty}X", "OX"), ("O{+undef}X", "OX"),
     ("{+path}/here", "/foo/bar/here"), ("here?ref={+path}", "here?ref=/foo/bar"),
     ("up{+path}{var}/here", "up/foo/barvalue/here"), ("{+x,hello,y}", "1024,Hello%20World!,768"),
     ("{+path,x}/here", "/foo/bar,1024/here"), ("{+path:6}/here", "/foo/b/here"),
     ("{+list}", "red,green,blue"), ("{+list*}", "red,green,blue"),
     ("{+keys}", "semi,;,dot,.,comma,,"), ("{+keys*}", "semi=;,dot=.,comma=,")] = true := by
  decide +kernel

/-- 3.2.4 Fragment expansion. -/
theorem ex_3_2_4 : checkBoth vars32
    [("{#var}", "#value"), ("{#hello}", "#Hello%20World!"), ("{#half}", "#50%25"),
     ("foo{#empty}", "foo#"), ("foo{#undef}", "foo"), ("{#x,hello,y}", "#1024,Hello%20World!,768"),
     ("{#path,x}/here", "#/foo/bar,1024/here"), ("{#path:6}/here", "#/foo/b/here"),
     ("{#list}", "#red,green,blue"), ("{#list*}", "#red,green,blue"),
     ("{#keys}", "#semi,;,dot,.,comma,,"), ("{#keys*}", "#semi=;,dot=.,comma=,")] = true := by
  decide +kernel

/-- 3.2.5 Label expansion with dot-prefix. -/
theorem ex_3_2_5 : checkBoth vars32
    [("{.who}", ".fred"), ("{.who,who}", ".fred.fred"), ("{.half,who}", ".50%25.fred"),
     ("www{.dom*}", "www.example.com"), ("X{.var}", "X.value"), ("X{.empty}", "X."),
     ("X{.undef}", "X"), ("X{.var:3}", "X.val"), ("X{.list}", "X.red,green,blue"),
     ("X{.list*}", "X.red.green.blue"), ("X{.keys}", "X.semi,%3B,dot,.,comma,%2C"),
     ("X{.keys*}", "X.semi=%3B.dot=..comma=%2C"), ("X{.empty_keys}", "X"),
     ("X{.empty_keys*}", "X")] = true := by decide +kernel

/-- 3.2.6 Path segment expansion. -/
theorem ex_3_2_6 : checkBoth vars32
    [("{/who}", "/fred"), ("{/who,who}", "/fred/fred"), ("{/half,who}", "/50%25/fred"),
     ("{/who,dub}", "/fred/me%2Ftoo"), ("{/var}", "/value"), ("{/var,empty}", "/value/"),
     ("{/var,undef}", "/value"), ("{/var,x}/here", "/value/1024/here"), ("{/var:1,var}", "/v/value"),
     ("{/list}", "/red,green,blue"), ("{/list*}", "/red/green/blue"),
     ("{/list*,path:4}", "/red/green/blue/%2Ffoo"), ("{/keys}", "/semi,%3B,dot,.,comma,%2C"),
     ("{/keys*}", "/semi=%3B/dot=./comma=%2C")] = true := by decide +kernel

/-- 3.2.7 Path-style parameter expansion. -/
theorem ex_3_2_7 : checkBoth vars32
    [("{;who}", ";who=fred"), ("{;half}", ";half=50%25"), ("{;empty}", ";empty"),
     ("{;v,empty,who}", ";v=6;empty;who=fred"), ("{;v,bar,who}", ";v=6;who=fred"),
     ("{;x,y}", ";x=1024;y=768"), ("{;x,y,empty}", ";x=1024;y=768;empty"),
     ("{;x,y,undef}", ";x=1024;y=768"), ("{;hello:5}", ";hello=Hello"),
     ("{;list}", ";list=red,green,blue"), ("{;list*}", ";list=red;list=green;list=blue"),
     ("{;keys}", ";keys=semi,%3B,dot,.,comma,%2C"), ("{;keys*}", ";semi=%3B;dot=.;comma=%2C")] = true := by
  decide +kernel

/-- 3.2.8 Form-style query expansion. -/
theorem ex_3_2_8 : checkBoth vars32
    [("{?who}", "?who=fred"), ("{?half}", "?half=50%25"), ("{?x,y}", "?x=1024&y=768"),
     ("{?x,y,empty}", "?x=1024&y=768&empty="), ("{?x,y,undef}", "?x=1024&y=768"),
     ("{?var:3}", "?var=val"), ("{?list}", "?list=red,green,blue"),
     ("{?list*}", "?list=red&list=green&list=blue"), ("{?keys}", "?keys=semi,%3B,dot,.,comma,%2C"),
     ("{?keys*}", "?semi=%3B&dot=.&comma=%2C")] = true := by decide +kernel

/-- 3.2.9 Form-style query continuation. -/
theorem ex_3_2_9 : checkBoth vars32
    [("{&who}", "&who=fred"), ("{&half}", "&half=50%25"), ("?fixed=yes{&x}", "?fixed=yes&x=1024"),
     ("{&x,y,empty}", "&x=1024&y=768&empty="), ("{&x,y,undef}", "&x=1024&y=768"),
     ("{&var:3}", "&var=val"), ("{&list}", "&list=red,green,blue"),
     ("{&list*}", "&list=red&list=green&list=blue"), ("{&keys}", "&keys=semi,%3B,dot,.,comma,%2C"),
     ("{&keys*}", "&semi=%3B&dot=.&comma=%2C")] = true := by decide +kernel

/-! ## Grammar, levels, encoding -/

/-- 2: grammar checks.  Valid: dotted and pct-encoded varnames, max-length 9999.  Invalid:
leading/double dot in a varname, max-length 0 or 10000, `$` and `(` in an expression (2.2: "The
expression syntax specifically excludes use of the dollar ... and parentheses"), an
unclosed brace, a space or a stray `}` outside an expression. -/
theorem grammar_checks :
    isURITemplate "{a.b.c}{a%20b}{x:9999}{?x,y*}".toList = true ∧
    isURITemplate "{.a}{=x}".toList = true ∧
    isURITemplate "{..a}".toList = false ∧ isURITemplate "{a..b}".toList = false ∧
    isURITemplate "{a.}".toList = false ∧
    isURITemplate "{x:0}".toList = false ∧ isURITemplate "{x:10000}".toList = false ∧
    isURITemplate "{$x}".toList = false ∧ isURITemplate "{(x)}".toList = false ∧
    isURITemplate "{x".toList = false ∧ isURITemplate "a b".toList = false ∧
    isURITemplate "a}b".toList = false ∧ isURITemplate "{}".toList = false ∧
    isURITemplate "%zz".toList = false := by decide +kernel

/-- Erratum 6937: `'` is a literal.  Before the erratum the template `it's` was not a
template. -/
theorem erratum_6937 : isURITemplate "it's{x}".toList = true ∧
    checkBoth [("x".toList, s "1")] [("it's{x}", "it's1")] = true := by decide +kernel

/-- 2.2: op-reserve operators parse but have no expansion; Appendix A reports an error and
copies the expression. -/
theorem reserved_operator :
    (parseTemplate "{=x}".toList).isSome = true ∧ expand vars32 "{=x}".toList = none ∧
    appendixA implAll vars32 "a{=x}b".toList = ("a{=x}b".toList, [.badOperator 1]) := by
  decide +kernel

/-- 2.3: a pct-encoded varname is a different variable from its decoded form. -/
theorem varname_pct_distinct :
    expand [("a b".toList, s "1")] "{a%20b}".toList = some [] ∧
    expand [("a%20b".toList, s "1")] "{a%20b}".toList = some ['1'] := by decide +kernel

/-- 3.1 / 1.6: non-ASCII literal and value characters are UTF-8 pct-encoded ("€" is
E2 82 AC); `ucschar` literals are allowed by the grammar. -/
theorem utf8_encoding :
    expand [("v".toList, s "€")] "€{v}".toList = some "%E2%82%AC%E2%82%AC".toList := by
  decide +kernel

/-- 3.2: levels of expressions. -/
theorem levels :
    (parseTemplate "{var}".toList).map templateLevel = some 1 ∧
    (parseTemplate "{+var}{#x}".toList).map templateLevel = some 2 ∧
    (parseTemplate "{x,y}".toList).map templateLevel = some 3 ∧
    (parseTemplate "{.x}".toList).map templateLevel = some 3 ∧
    (parseTemplate "{x*}".toList).map templateLevel = some 4 := by decide +kernel

/-! ## Section 3 error handling (Appendix A) -/

/-- Section 3: outside an expression, "processing of the template SHOULD cease, the URI reference
result SHOULD contain the expanded part of the template followed by the remainder unexpanded";
inside an expression "the unprocessed parts of the expression SHOULD be copied to the result
unexpanded, processing of the remainder of the template SHOULD continue". -/
theorem error_handling :
    appendixA implAll vars32 "{var} {var}".toList = ("value {var}".toList, [.badLiteral 5]) ∧
    appendixA implAll vars32 "{var}{x$}{y}".toList = ("value{x$}768".toList, [.badVarspec 5]) ∧
    appendixA implAll vars32 "{var}{}{y}".toList = ("value{}768".toList, [.emptyExpr 5]) ∧
    appendixA implAll vars32 "{x}{var".toList = ("1024{var".toList, [.unclosed 3]) ∧
    appendixA implAll vars32 "{x,y:0}".toList = ("1024{y:0}".toList, [.badVarspec 0]) := by
  decide +kernel

/-- Appendix A with a Level 2 processor: a Level 3 operator is "unknown or unimplemented". -/
theorem level2_processor :
    appendixA implLevel2 vars32 "{+path}{?x}".toList = ("/foo/bar{?x}".toList, [.badOperator 7]) := by
  decide +kernel

/-! ## Two differences between Appendix A and Section 3.2.1 (Observations 4 and 5) -/

/-- Section 3.2.1 expands an exploded associative-array member with an empty value as "name"
for the `.` and `/` types; Appendix A (named = false) always writes "name=value". -/
theorem appendixA_differs_empty_member :
    expand [("k".toList, a [("p", "")])] "X{.k*}".toList = some "X.p".toList ∧
    (appendixA implAll [("k".toList, a [("p", "")])] "X{.k*}".toList).1 = "X.p=".toList := by
  decide +kernel

/-- Section 3.2.1 encodes exploded pair names "in the same way as simple string values"
(allowed set U for `?`); Appendix A encodes them "using the same encoding process as for
literals", which keeps reserved characters. -/
theorem appendixA_differs_name_encoding :
    expand [("k".toList, a [("a/b", "1")])] "{?k*}".toList = some "?a%2Fb=1".toList ∧
    (appendixA implAll [("k".toList, a [("a/b", "1")])] "{?k*}".toList).1 = "?a/b=1".toList := by
  decide +kernel

/-- Prefix of a value containing a pct-encoded triplet under `+`: the code-point count splits
the triplet and the stray `%` is encoded (Observation 2). -/
theorem prefix_splits_triplet :
    expand [("v".toList, s "%3Bx")] "{+v:2}".toList = some "%253".toList := by decide +kernel

/-- Appendix A is more permissive than the grammar: an empty varspec after a comma is skipped
without an error (Observation 6). -/
theorem appendixA_lenient_empty_varspec :
    isURITemplate "{x,}".toList = false ∧ appendixA implAll vars32 "{x,}".toList = ("1024".toList, []) ∧
    isURITemplate "{x,,y}".toList = false ∧
    appendixA implAll vars32 "{x,,y}".toList = ("1024,768".toList, []) := by decide +kernel

end Owl2Verify.SemWeb.Full.WebRfcs.UriTemplate
