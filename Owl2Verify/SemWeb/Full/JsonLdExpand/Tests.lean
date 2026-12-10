import Owl2Verify.SemWeb.Full.JsonLdExpand.Expansion
import Owl2Verify.SemWeb.Full.JsonLdExpand.Grammar

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Tests

  Part 5 of the JSON-LD 1.1 translation: validation.

  * A test instance of the delegated parameters (`testEnv`): a scheme-based IRI test and an
    RFC 3986 §5.2 reference resolver (with remove_dot_segments).  These are TEST FIXTURES,
    not part of the specification: the specification delegates both to RFC 3986/3987.
  * Unit checks of IRI Expansion, Create Term Definition, Context Processing and Value
    Expansion against statements of the algorithm text.
  * Examples 123/124, 76 and 150 of JSON-LD 1.1 (Syntax).
  * A hand-transcribed sample of the official expansion test suite
    (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld): every check runs the
    whole `expand()` pipeline in the kernel (`decide`) and compares the result with the
    expected output up to the order of map entries.  Tests are run with `ordered := true`.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Tests

open Owl2Verify.SemWeb.Full.JsonLdExpand

/-! ## Test fixtures for the delegated parameters -/

/-- RFC 3986 scheme character. -/
def isSchemeChar (c : Char) : Bool :=
  isAlphaChar c || isDigitChar c || c == '+' || c == '-' || c == '.'

/-- Split off a scheme: `scheme ":" rest`, where the scheme is ALPHA followed by letters, digits, plus, minus or dot. -/
def splitScheme (s : List Char) : Option (List Char × List Char) :=
  match splitAtFirst ':' s with
  | some (c :: cs, rest) => if isAlphaChar c && cs.all isSchemeChar then some (c :: cs, rest) else none
  | _ => none

/-- Test fixture for "is an IRI": has a scheme and no space, `<`, `>` or `"`. -/
def toyIsIRI (s : String) : Bool :=
  (splitScheme s.toList).isSome &&
  !s.toList.any (fun c => c == ' ' || c == '<' || c == '>' || c == '"')

/-- RFC 3986 §5.3 parts of a reference. -/
structure RefParts where
  scheme : Option (List Char)
  authority : Option (List Char)
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)

/-- Take characters up to the first one satisfying `stop`. -/
def spanUntil (stop : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if stop c then ([], c :: cs) else
      let (a, b) := spanUntil stop cs
      (c :: a, b)

/-- RFC 3986 Appendix B parse of a reference. -/
def parseRef (s : List Char) : RefParts :=
  let (scheme, rest) := match splitScheme s with
    | some (sc, r) =>
      -- a scheme only if the colon comes before any '/', '?', '#'
      if sc.any (fun c => c == '/' || c == '?' || c == '#') then (none, s) else (some sc, r)
    | none => (none, s)
  let (authority, rest) := match rest with
    | '/' :: '/' :: r =>
      let (a, b) := spanUntil (fun c => c == '/' || c == '?' || c == '#') r
      (some a, b)
    | r => (none, r)
  let (path, rest) := spanUntil (fun c => c == '?' || c == '#') rest
  let (query, rest) := match rest with
    | '?' :: r =>
      let (q, b) := spanUntil (fun c => c == '#') r
      (some q, b)
    | r => (none, r)
  let fragment := match rest with
    | '#' :: f => some f
    | _ => none
  { scheme, authority, path, query, fragment }

/-- Drop the last segment of the output buffer (RFC 3986 §5.2.4 step 2C). -/
def dropLastSegment (out : List Char) : List Char :=
  (out.reverse.dropWhile (· != '/')).drop 1 |>.reverse

/-- RFC 3986 §5.2.4 remove_dot_segments (fuel = input length). -/
def removeDots : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | n + 1, inp, out =>
    match inp with
    | [] => out
    | '.' :: '.' :: '/' :: r => removeDots n r out
    | '.' :: '/' :: r => removeDots n r out
    | '/' :: '.' :: '/' :: r => removeDots n ('/' :: r) out
    | ['/', '.'] => removeDots n ['/'] out
    | '/' :: '.' :: '.' :: '/' :: r => removeDots n ('/' :: r) (dropLastSegment out)
    | ['/', '.', '.'] => removeDots n ['/'] (dropLastSegment out)
    | ['.'] => out
    | ['.', '.'] => out
    | c :: r =>
      let (seg, rest) := spanUntil (· == '/') r
      removeDots n rest (out ++ c :: seg)

/-- remove_dot_segments. -/
def removeDotSegments (p : List Char) : List Char := removeDots (p.length + 1) p []

/-- RFC 3986 §5.2.3 merge. -/
def mergePaths (base : RefParts) (r : List Char) : List Char :=
  if base.authority.isSome && base.path.isEmpty then '/' :: r
  else (base.path.reverse.dropWhile (· != '/')).reverse ++ r

/-- RFC 3986 §5.3 recomposition. -/
def recompose (t : RefParts) : List Char :=
  (match t.scheme with | some s => s ++ [':'] | none => []) ++
  (match t.authority with | some a => ['/', '/'] ++ a | none => []) ++ t.path ++
  (match t.query with | some q => '?' :: q | none => []) ++
  (match t.fragment with | some f => '#' :: f | none => [])

/-- Test fixture for "resolving r against b": RFC 3986 §5.2.2 (strict). -/
def toyResolve (r b : String) : String :=
  let R := parseRef r.toList
  let B := parseRef b.toList
  let T : RefParts :=
    if R.scheme.isSome then { R with path := removeDotSegments R.path }
    else if R.authority.isSome then
      { R with scheme := B.scheme, path := removeDotSegments R.path }
    else if R.path.isEmpty then
      { scheme := B.scheme, authority := B.authority, path := B.path,
        query := if R.query.isSome then R.query else B.query, fragment := R.fragment }
    else if R.path.head? == some '/' then
      { scheme := B.scheme, authority := B.authority, path := removeDotSegments R.path,
        query := R.query, fragment := R.fragment }
    else
      { scheme := B.scheme, authority := B.authority,
        path := removeDotSegments (mergePaths B R.path), query := R.query, fragment := R.fragment }
  String.ofList (recompose T)

/-- A stand-in for the remote context "http://schema.org/" used by Example 150 (only the
vocabulary mapping matters for the example).  TEST FIXTURE. -/
def toyLoader (url : String) : Option RemoteDocument :=
  if url == "http://schema.org/" then
    some { documentUrl := "http://schema.org/",
           document := .obj [("@context", .obj [("@vocab", .str "http://schema.org/")])] }
  else none

/-- The test instance of the parameters. -/
def testEnv : Env where
  isIRI := toyIsIRI
  isIRIReference := fun s => !s.toList.any (fun c => c == ' ' || c == '<' || c == '>')
  resolve := toyResolve
  loadDocument := toyLoader
  isWellFormedLanguageTag := fun s => s != ""
  maxRemoteContexts := 32

/-- The same in processing mode json-ld-1.0. -/
def testEnv10 : Env := { testEnv with processingMode := .jsonLd10 }

theorem resolve_fragment :
    toyResolve "#me" "https://w3c.github.io/json-ld-api/tests/expand/0005-in.jsonld" =
      "https://w3c.github.io/json-ld-api/tests/expand/0005-in.jsonld#me" := by decide +kernel

theorem resolve_parent :
    toyResolve "../parent-node" "https://w3c.github.io/json-ld-api/tests/expand/0048-in.jsonld" =
      "https://w3c.github.io/json-ld-api/tests/parent-node" := by decide +kernel

/-- RFC 3986 §5.4.1 normal example `g;x?y#s`, `../g` and `../../g` against
`http://a/b/c/d;p?q`. -/
theorem resolve_rfc3986_examples :
    toyResolve "g;x?y#s" "http://a/b/c/d;p?q" = "http://a/b/c/g;x?y#s" ∧
    toyResolve "../g" "http://a/b/c/d;p?q" = "http://a/b/g" ∧
    toyResolve "../../g" "http://a/b/c/d;p?q" = "http://a/g" ∧
    toyResolve "?y" "http://a/b/c/d;p?q" = "http://a/b/c/d;p?y" ∧
    toyResolve "//g" "http://a/b/c/d;p?q" = "http://g" := by decide +kernel

/-! ## JSON construction shorthands -/

/-- string -/
abbrev js (x : String) : JValue := .str x
/-- integer -/
abbrev ji (x : Int) : JValue := .num (JNum.ofInt x)
/-- array -/
abbrev ja (xs : List JValue) : JValue := .arr xs
/-- map -/
abbrev jo (kvs : List (String × JValue)) : JValue := .obj kvs

/-- Fuel used by all checks (bounds nesting depth only). -/
def fuel : Nat := 100

/-- Expand with base `base` (the test's documentUrl), ordered, and compare with `expected`
up to map-entry order. -/
def checkExpand (env : Env) (base : String) (input expected : JValue) : Bool :=
  match jsonLdExpand fuel env input (some base) none { ordered := true } with
  | .ok v => v.eqUpToKeyOrder expected
  | .error _ => false

/-- Expand and check that the given error is raised. -/
def checkError (env : Env) (base : String) (input : JValue) (c : JsonLdErrorCode) : Bool :=
  match jsonLdExpand fuel env input (some base) none { ordered := true } with
  | .error (.code c') => c' == c
  | _ => false

/-- The test-suite document URL of test `t`. -/
def tb (t : String) : String := "https://w3c.github.io/json-ld-api/tests/expand/" ++ t ++ "-in.jsonld"

/-! ## Unit checks: IRI Expansion (API §5.2.2) -/

/-- An active context with `ex` as a prefix, `@vocab`, an alias and a null-mapped term. -/
def ctxA : JValue := jo [
  ("@vocab", js "http://vocab.example/"),
  ("ex", js "http://example.org/ns#"),
  ("id", js "@id"),
  ("nothing", .null)]

/-- The processed context. -/
def acA : M ActiveContext :=
  processContextDefault fuel testEnv (ActiveContext.initial (some "http://base.example/doc")) ctxA
    (some "http://base.example/doc")

/-- IRI expansion of `v` in `acA` (document relative, vocab). -/
def ie (v : String) (docRel vocab : Bool) : Option String :=
  match acA with
  | .ok ac => match iriExpand fuel testEnv ac v docRel vocab with
    | .ok r => r
    | .error _ => some "ERROR"
  | .error _ => some "ERROR"

/-- Step 4: a keyword alias expands to its keyword; step 6.4: a compact IRI with a prefix;
step 6.2: blank node identifiers and `prefix://` stay; step 7: vocabulary mapping; step 8:
document-relative resolution; step 2: keyword-form strings expand to null; step 5: a term
mapped to null expands to null when vocab is true. -/
theorem iriExpansion_cases :
    ie "id" false true = some "@id" ∧
    ie "ex:foo" false true = some "http://example.org/ns#foo" ∧
    ie "_:b0" false true = some "_:b0" ∧
    ie "ex://x" false true = some "ex://x" ∧
    ie "name" false true = some "http://vocab.example/name" ∧
    ie "name" true false = some "http://base.example/name" ∧
    ie "@foo" false true = none ∧
    ie "nothing" false true = none ∧
    ie "@type" false true = some "@type" := by decide +kernel

/-! ## Unit checks: Context Processing and Create Term Definition -/

/-- Process a local context on the initial context with base `http://base.example/`. -/
def pc (env : Env) (lc : JValue) : M ActiveContext :=
  processContextDefault fuel env (ActiveContext.initial (some "http://base.example/")) lc
    (some "http://base.example/")

/-- The error raised, if any. -/
def pcErr (env : Env) (lc : JValue) : Option JsonLdErrorCode :=
  match pc env lc with
  | .error (.code c) => some c
  | _ => none

/-- The IRI mapping of `t` after processing. -/
def pcIri (lc : JValue) (t : String) : Option String :=
  match pc testEnv lc with
  | .ok ac => (ac.termDef? t).bind (·.iri)
  | .error _ => some "ERROR"

/-- API §4.2.2 errors, each from the step that states it. -/
theorem createTermDefinition_errors :
    -- step 1: "a cyclic IRI mapping error"
    pcErr testEnv (jo [("a", js "b:x"), ("b", js "a:y")]) = some .cyclicIRIMapping ∧
    -- step 2: "If term is the empty string (""), an invalid term definition error"
    pcErr testEnv (jo [("", js "http://x/")]) = some .invalidTermDefinition ∧
    -- step 5: "term MUST NOT be a keyword and a keyword redefinition error"
    pcErr testEnv (jo [("@id", js "http://x/")]) = some .keywordRedefinition ∧
    -- step 4: @type may only carry @container: @set and @protected
    pcErr testEnv (jo [("@type", jo [("@container", js "@list")])]) = some .keywordRedefinition ∧
    -- step 9: "value MUST be a map, if not, an invalid term definition error"
    pcErr testEnv (jo [("t", ji 5)]) = some .invalidTermDefinition ∧
    -- step 14.2.3: "if it equals @context, an invalid keyword alias error"
    pcErr testEnv (jo [("ctx", js "@context")]) = some .invalidKeywordAlias ∧
    -- step 18: no vocabulary mapping for a term without @id
    pcErr testEnv (jo [("t", jo [("@type", js "@id")])]) = some .invalidIRIMapping ∧
    -- step 19.1: "an invalid container mapping"
    pcErr testEnv (jo [("t", jo [("@id", js "http://x/t"), ("@container", js "@foo")])]) =
      some .invalidContainerMapping ∧
    -- step 26: unknown entry
    pcErr testEnv (jo [("t", jo [("@id", js "http://x/t"), ("@foo", js "x")])]) =
      some .invalidTermDefinition ∧
    -- step 27.1: "a protected term redefinition error"
    pcErr testEnv (ja [jo [("@protected", .bool true), ("t", js "http://x/t")],
      jo [("t", js "http://x/other")]]) = some .protectedTermRedefinition := by decide +kernel

/-- API §4.1.2 errors and checks. -/
theorem contextProcessing_errors :
    -- 5.5.1 "If the associated value is not 1.1, an invalid @version value"
    pcErr testEnv (jo [("@version", .num ⟨10, -1⟩)]) = some .invalidVersionValue ∧
    -- 5.5.2 "If processing mode is set to json-ld-1.0, a processing mode conflict"
    pcErr testEnv10 (jo [("@version", .num ⟨11, -1⟩)]) = some .processingModeConflict ∧
    -- 5.3 "If context is not a map, an invalid local context error"
    pcErr testEnv (ji 3) = some .invalidLocalContext ∧
    -- 5.10.4 "If it is not null, "ltr", or "rtl", an invalid base direction error"
    pcErr testEnv (jo [("@direction", js "up")]) = some .invalidBaseDirection ∧
    -- 5.2.5.1 "a loading remote context failed error"
    pcErr testEnv (js "http://unknown.example/ctx") = some .loadingRemoteContextFailed ∧
    -- 5.9.3 "If it is not a string, an invalid default language error"
    pcErr testEnv (jo [("@language", ji 1)]) = some .invalidDefaultLanguage := by decide +kernel

/-- API §4.1.2 step 5.1.1 checks the *input* active context ("active context contains any
protected term definitions"), not `result`: a protected term defined by an earlier item of
the same array does not block a later `null` (literal reading; Observation O24). -/
theorem nullification_same_array_literal :
    pcErr testEnv (ja [jo [("@protected", .bool true), ("t", js "http://x/t")], .null]) = none := by
  decide +kernel

/-- #tpr05 "Clear active context with protected terms from an embedded context": API §4.1.2
step 5.1.1 raises invalid context nullification when the input active context has protected
terms. -/
theorem tpr05 : checkError testEnv (tb "pr05")
    (jo [("@context", jo [("@vocab", js "http://example.com/"), ("@version", .num ⟨11, -1⟩),
            ("@protected", .bool true), ("protected", jo [("@language", .null)])]),
         ("protected", jo [
           ("@context", ja [.null, jo [("@vocab", js "http://something-else/")]]),
           ("protected", js "error / property http://example.com/protected")])])
    .invalidContextNullification = true := by decide +kernel

/-- API §4.2.2 steps 14.2.5 and 15: a simple term whose IRI ends with a gen-delim becomes a
prefix; a compact-IRI term takes its IRI from its prefix (dependency resolved through step
15.1 regardless of entry order). -/
theorem createTermDefinition_prefix :
    (match pc testEnv (jo [("ex:a", jo [("@type", js "@id")]), ("ex", js "http://e.org/")]) with
      | .ok ac => ((ac.termDef? "ex").map (·.prefixFlag), (ac.termDef? "ex:a").bind (·.iri))
      | .error _ => (none, none)) = (some true, some "http://e.org/a") := by decide +kernel

/-- API §4.2.2 step 14.2.5: a term whose IRI does not end with a gen-delim is not a prefix,
so (IRI Expansion step 6.4) it is not used for compact IRIs. -/
theorem notPrefix_not_used :
    (match pc testEnv (jo [("ex", js "http://e.org/x")]) with
      | .ok ac => (match iriExpand fuel testEnv ac "ex:a" with
        | .ok r => r == some "ex:a"
        | .error _ => false)
      | .error _ => false) = true := by decide +kernel

/-- Context Processing step 5.2: a remote context is dereferenced through the
LoadDocumentCallback parameter (here the schema.org stand-in). -/
theorem remoteContext_loaded :
    (match pc testEnv (js "http://schema.org/") with
      | .ok ac => ac.core.vocab
      | .error _ => none) = some "http://schema.org/" := by decide +kernel

/-! ## Unit checks: Value Expansion (API §5.3.2) -/

/-- A context with coercions, a default language and a direction. -/
def ctxV : JValue := jo [
  ("@language", js "de"),
  ("@direction", js "ltr"),
  ("link", jo [("@id", js "http://x/link"), ("@type", js "@id")]),
  ("date", jo [("@id", js "http://x/date"), ("@type", js "http://www.w3.org/2001/XMLSchema#date")]),
  ("plain", jo [("@id", js "http://x/plain"), ("@language", .null), ("@direction", .null)])]

/-- Value expansion of `v` for active property `p`. -/
def ve (p : String) (v : JValue) : JValue :=
  match pc testEnv ctxV with
  | .ok ac => match valueExpansion fuel testEnv ac (some p) v with
    | .ok r => r
    | .error _ => js "ERROR"
  | .error _ => js "ERROR"

/-- Steps 1, 4, 5 of API §5.3.2. -/
theorem valueExpansion_cases :
    ve "link" (js "rel") == jo [("@id", js "http://base.example/rel")] ∧
    ve "date" (js "2020-01-01") ==
      jo [("@value", js "2020-01-01"), ("@type", js "http://www.w3.org/2001/XMLSchema#date")] ∧
    ve "other" (js "x") == jo [("@value", js "x"), ("@language", js "de"), ("@direction", js "ltr")] ∧
    ve "plain" (js "x") == jo [("@value", js "x")] ∧
    ve "other" (ji 3) == jo [("@value", ji 3)] := by decide +kernel

/-! ## Examples from JSON-LD 1.1 (Syntax) -/

/-- Syntax Example 123 (input). -/
def ex123 : JValue := jo [
  ("@context", jo [
    ("name", js "http://xmlns.com/foaf/0.1/name"),
    ("homepage", jo [("@id", js "http://xmlns.com/foaf/0.1/homepage"), ("@type", js "@id")])]),
  ("name", js "Manu Sporny"),
  ("homepage", js "http://manu.sporny.org/")]

/-- Syntax Example 124 (expanded form of Example 123). -/
def ex124 : JValue := ja [jo [
  ("http://xmlns.com/foaf/0.1/name", ja [jo [("@value", js "Manu Sporny")]]),
  ("http://xmlns.com/foaf/0.1/homepage", ja [jo [("@id", js "http://manu.sporny.org/")]])]]

theorem example_123_124 : checkExpand testEnv "http://example.org/doc" ex123 ex124 = true := by decide +kernel

/-- Syntax Example 76 ("..." in the context dropped). -/
def ex76 : JValue := jo [
  ("@context", jo [
    ("@version", .num ⟨11, -1⟩),
    ("@language", js "ar-EG"),
    ("@direction", js "rtl"),
    ("ex", js "http://example.com/vocab/"),
    ("publisher", jo [("@id", js "ex:publisher"), ("@direction", .null)]),
    ("title", jo [("@id", js "ex:title")]),
    ("title_en", jo [("@id", js "ex:title"), ("@language", js "en"), ("@direction", js "ltr")])]),
  ("publisher", js "مكتبة"),
  ("title", js "HTML و CSS: تصميم و إنشاء مواقع الويب"),
  ("title_en", js "HTML and CSS: Design and Build Websites")]

/-- The three statements listed after Syntax Example 76, as expanded JSON-LD. -/
def ex76out : JValue := ja [jo [
  ("http://example.com/vocab/publisher", ja [jo [("@value", js "مكتبة"), ("@language", js "ar-EG")]]),
  ("http://example.com/vocab/title", ja [
    jo [("@value", js "HTML و CSS: تصميم و إنشاء مواقع الويب"), ("@language", js "ar-EG"),
      ("@direction", js "rtl")],
    jo [("@value", js "HTML and CSS: Design and Build Websites"), ("@language", js "en"),
      ("@direction", js "ltr")]])]]

theorem example_76 : checkExpand testEnv "http://example.org/doc" ex76 ex76out = true := by decide +kernel

/-- Syntax Example 150 (Linked Data Dataset), with the remote context `http://schema.org/`
served by the stand-in loader. -/
def ex150 : JValue := jo [
  ("@context", ja [js "http://schema.org/", jo [("@base", js "http://example.com/")]]),
  ("@graph", ja [
    jo [("@id", js "people/alice"),
        ("gender", ja [jo [("@value", js "weiblich"), ("@language", js "de")],
                       jo [("@value", js "female"), ("@language", js "en")]]),
        ("knows", jo [("@id", js "people/bob")]),
        ("name", js "Alice")],
    jo [("@id", js "graphs/1"),
        ("@graph", jo [("@id", js "people/alice"),
          ("parent", jo [("@id", js "people/bob"), ("name", js "Bob")])])],
    jo [("@id", js "graphs/2"),
        ("@graph", jo [("@id", js "people/bob"),
          ("sibling", jo [("name", js "Mary"), ("sibling", jo [("@id", js "people/bob")])])])]])]

/-- Syntax Example 150, expanded result. -/
def ex150out : JValue := ja [
  jo [("@id", js "http://example.com/people/alice"),
      ("http://schema.org/name", ja [jo [("@value", js "Alice")]]),
      ("http://schema.org/gender", ja [jo [("@value", js "weiblich"), ("@language", js "de")],
                                       jo [("@value", js "female"), ("@language", js "en")]]),
      ("http://schema.org/knows", ja [jo [("@id", js "http://example.com/people/bob")]])],
  jo [("@id", js "http://example.com/graphs/1"),
      ("@graph", ja [jo [("@id", js "http://example.com/people/alice"),
        ("http://schema.org/parent", ja [jo [("@id", js "http://example.com/people/bob"),
          ("http://schema.org/name", ja [jo [("@value", js "Bob")]])]])]])],
  jo [("@id", js "http://example.com/graphs/2"),
      ("@graph", ja [jo [("@id", js "http://example.com/people/bob"),
        ("http://schema.org/sibling", ja [jo [
          ("http://schema.org/name", ja [jo [("@value", js "Mary")]]),
          ("http://schema.org/sibling", ja [jo [("@id", js "http://example.com/people/bob")]])]])]])]]

/-- Syntax Example 150 under the literal reading of API §4.1.2 step 5.2.3: after the remote
context `http://schema.org/` has been added to remote contexts, step 5.7 ignores the `@base`
of the next item of the same array, so the published expansion is NOT obtained (Observation
O25). -/
theorem example_150_literal :
    checkExpand testEnv "http://example.org/doc" ex150 ex150out = false := by decide +kernel

/-- Syntax Example 150 is reproduced when the addition of step 5.2.3 is visible only to the
recursive call of step 5.2.6 (`remoteContextsPerItem := true`). -/
theorem example_150 :
    checkExpand { testEnv with remoteContextsPerItem := true } "http://example.org/doc" ex150
      ex150out = true := by decide +kernel

/-! ## Sample of the official expansion test suite

Each test: `expand/NNNN-in.jsonld` transcribed by hand as `tNNNNin`, `expand/NNNN-out.jsonld`
as `tNNNNout`, run with documentUrl `https://w3c.github.io/json-ld-api/tests/expand/NNNN-in.jsonld`.
-/

/-- #t0001 "drop free-floating nodes". -/
theorem t0001 : checkExpand testEnv (tb "0001") (jo [("@id", js "http://example.org/test#example")])
    (ja []) = true := by decide +kernel

/-- expand/0002-in.jsonld -/
def t0002in : JValue := jo [
  ("@context", jo [
    ("t1", js "http://example.com/t1"), ("t2", js "http://example.com/t2"),
    ("term1", js "http://example.com/term1"), ("term2", js "http://example.com/term2"),
    ("term3", js "http://example.com/term3"), ("term4", js "http://example.com/term4"),
    ("term5", js "http://example.com/term5")]),
  ("@id", js "http://example.com/id1"),
  ("@type", js "t1"),
  ("term1", js "v1"),
  ("term2", jo [("@value", js "v2"), ("@type", js "t2")]),
  ("term3", jo [("@value", js "v3"), ("@language", js "en")]),
  ("term4", ji 4),
  ("term5", ja [ji 50, ji 51])]

/-- expand/0002-out.jsonld -/
def t0002out : JValue := ja [jo [
  ("@id", js "http://example.com/id1"),
  ("@type", ja [js "http://example.com/t1"]),
  ("http://example.com/term1", ja [jo [("@value", js "v1")]]),
  ("http://example.com/term2", ja [jo [("@value", js "v2"), ("@type", js "http://example.com/t2")]]),
  ("http://example.com/term3", ja [jo [("@value", js "v3"), ("@language", js "en")]]),
  ("http://example.com/term4", ja [jo [("@value", ji 4)]]),
  ("http://example.com/term5", ja [jo [("@value", ji 50)], jo [("@value", ji 51)]])]]

/-- #t0002 "basic". -/
theorem t0002 : checkExpand testEnv (tb "0002") t0002in t0002out = true := by decide +kernel

/-- #t0003 "drop null and unmapped properties". -/
theorem t0003 : checkExpand testEnv (tb "0003")
    (jo [("@id", js "http://example.org/id"), ("http://example.org/property", .null),
         ("regularJson", jo [("nonJsonLd", js "property"),
            ("deep", ja [jo [("foo", js "bar")], jo [("bar", js "foo")]])])])
    (ja []) = true := by decide +kernel

/-- expand/0004-in.jsonld -/
def t0004in : JValue := jo [
  ("@context", jo [
    ("mylist1", jo [("@id", js "http://example.com/mylist1"), ("@container", js "@list")]),
    ("mylist2", jo [("@id", js "http://example.com/mylist2"), ("@container", js "@list")]),
    ("myset2", jo [("@id", js "http://example.com/myset2"), ("@container", js "@set")]),
    ("myset3", jo [("@id", js "http://example.com/myset3"), ("@container", js "@set")])]),
  ("@id", js "http://example.org/id"),
  ("mylist1", jo [("@list", ja [])]),
  ("mylist2", js "one item"),
  ("myset2", jo [("@set", ja [])]),
  ("myset3", ja [js "v1"]),
  ("http://example.org/list1", jo [("@list", ja [.null])]),
  ("http://example.org/list2", jo [("@list", ja [jo [("@value", .null)]])]),
  ("http://example.org/set1", jo [("@set", ja [])]),
  ("http://example.org/set2", jo [("@set", ja [.null])]),
  ("http://example.org/set3", ja []),
  ("http://example.org/set4", ja [.null]),
  ("http://example.org/set5", js "one item"),
  ("http://example.org/property", jo [("@list", js "one item")])]

/-- expand/0004-out.jsonld -/
def t0004out : JValue := ja [jo [
  ("@id", js "http://example.org/id"),
  ("http://example.com/mylist1", ja [jo [("@list", ja [])]]),
  ("http://example.com/mylist2", ja [jo [("@list", ja [jo [("@value", js "one item")]])]]),
  ("http://example.com/myset2", ja []),
  ("http://example.com/myset3", ja [jo [("@value", js "v1")]]),
  ("http://example.org/list1", ja [jo [("@list", ja [])]]),
  ("http://example.org/list2", ja [jo [("@list", ja [])]]),
  ("http://example.org/set1", ja []),
  ("http://example.org/set2", ja []),
  ("http://example.org/set3", ja []),
  ("http://example.org/set4", ja []),
  ("http://example.org/set5", ja [jo [("@value", js "one item")]]),
  ("http://example.org/property", ja [jo [("@list", ja [jo [("@value", js "one item")]])]])]]

/-- #t0004 "optimize @set, keep empty arrays". -/
theorem t0004 : checkExpand testEnv (tb "0004") t0004in t0004out = true := by decide +kernel

/-- expand/0005-in.jsonld -/
def t0005in : JValue := jo [
  ("@context", jo [
    ("name", js "http://xmlns.com/foaf/0.1/name"),
    ("homepage", jo [("@id", js "http://xmlns.com/foaf/0.1/homepage"), ("@type", js "@id")]),
    ("know", js "http://xmlns.com/foaf/0.1/knows"),
    ("@iri", js "@id")]),
  ("@id", js "#me"),
  ("know", ja [
    jo [("@id", js "http://example.com/bob#me"), ("name", js "Bob"),
        ("homepage", js "http://example.com/bob")],
    jo [("@id", js "http://example.com/alice#me"), ("name", js "Alice"),
        ("homepage", js "http://example.com/alice")]])]

/-- expand/0005-out.jsonld -/
def t0005out : JValue := ja [jo [
  ("@id", js "https://w3c.github.io/json-ld-api/tests/expand/0005-in.jsonld#me"),
  ("http://xmlns.com/foaf/0.1/knows", ja [
    jo [("@id", js "http://example.com/bob#me"),
        ("http://xmlns.com/foaf/0.1/name", ja [jo [("@value", js "Bob")]]),
        ("http://xmlns.com/foaf/0.1/homepage", ja [jo [("@id", js "http://example.com/bob")]])],
    jo [("@id", js "http://example.com/alice#me"),
        ("http://xmlns.com/foaf/0.1/name", ja [jo [("@value", js "Alice")]]),
        ("http://xmlns.com/foaf/0.1/homepage", ja [jo [("@id", js "http://example.com/alice")]])]])]]

/-- #t0005 "do not expand aliased @id/@type" (the keyword-form term `@iri` is ignored, API
§4.2.2 step 5). -/
theorem t0005 : checkExpand testEnv (tb "0005") t0005in t0005out = true := by decide +kernel

/-- expand/0006-in.jsonld -/
def t0006in : JValue := jo [
  ("@context", jo [
    ("http://example.org/test#property1", jo [("@type", js "@id")]),
    ("http://example.org/test#property2", jo [("@type", js "@id")]),
    ("uri", js "@id")]),
  ("http://example.org/test#property1", jo [
    ("http://example.org/test#property4", js "foo"),
    ("uri", js "http://example.org/test#example2")]),
  ("http://example.org/test#property2", js "http://example.org/test#example3"),
  ("http://example.org/test#property3", jo [("uri", js "http://example.org/test#example4")]),
  ("uri", js "http://example.org/test#example1")]

/-- expand/0006-out.jsonld -/
def t0006out : JValue := ja [jo [
  ("@id", js "http://example.org/test#example1"),
  ("http://example.org/test#property1", ja [jo [
    ("@id", js "http://example.org/test#example2"),
    ("http://example.org/test#property4", ja [jo [("@value", js "foo")]])]]),
  ("http://example.org/test#property2", ja [jo [("@id", js "http://example.org/test#example3")]]),
  ("http://example.org/test#property3", ja [jo [("@id", js "http://example.org/test#example4")]])]]

/-- #t0006 "alias keywords". -/
theorem t0006 : checkExpand testEnv (tb "0006") t0006in t0006out = true := by decide +kernel

/-- expand/0007-in.jsonld -/
def t0007in : JValue := jo [
  ("@context", jo [
    ("ex", js "http://example.org/vocab#"),
    ("ex:date", jo [("@type", js "xsd:dateTime")]),
    ("ex:parent", jo [("@type", js "@id")]),
    ("xsd", js "http://www.w3.org/2001/XMLSchema#")]),
  ("@id", js "http://example.org/test#example1"),
  ("ex:date", js "2011-01-25T00:00:00Z"),
  ("ex:embed", jo [("@id", js "http://example.org/test#example2"),
                   ("ex:parent", js "http://example.org/test#example1")])]

/-- expand/0007-out.jsonld -/
def t0007out : JValue := ja [jo [
  ("@id", js "http://example.org/test#example1"),
  ("http://example.org/vocab#date", ja [jo [("@value", js "2011-01-25T00:00:00Z"),
    ("@type", js "http://www.w3.org/2001/XMLSchema#dateTime")]]),
  ("http://example.org/vocab#embed", ja [jo [
    ("@id", js "http://example.org/test#example2"),
    ("http://example.org/vocab#parent", ja [jo [("@id", js "http://example.org/test#example1")]])]])]]

/-- #t0007 "date type-coercion" (term dependencies resolved out of order, API §4.2.2 step
15.1 and IRI Expansion step 3). -/
theorem t0007 : checkExpand testEnv (tb "0007") t0007in t0007out = true := by decide +kernel

/-- #t0008 "@value with @language" (a map with only @language is dropped, API §5.1.2 step 18). -/
theorem t0008 : checkExpand testEnv (tb "0008")
    (jo [("@context", jo [("ex", js "http://example.org/vocab#")]),
         ("@id", js "http://example.org/test"),
         ("ex:test", jo [("@value", js "test"), ("@language", js "en")]),
         ("ex:drop-lang-only", jo [("@language", js "en")]),
         ("ex:keep-full-value", jo [("@value", js "only value")])])
    (ja [jo [("@id", js "http://example.org/test"),
             ("http://example.org/vocab#test", ja [jo [("@value", js "test"), ("@language", js "en")]]),
             ("http://example.org/vocab#keep-full-value", ja [jo [("@value", js "only value")]])]])
    = true := by decide +kernel

/-- #t0011 "coerced @id". -/
theorem t0011 : checkExpand testEnv (tb "0011")
    (jo [("@context", jo [("dc11", js "http://purl.org/dc/elements/1.1/"),
            ("ex", js "http://example.org/vocab#"), ("ex:contains", jo [("@type", js "@id")]),
            ("xsd", js "http://www.w3.org/2001/XMLSchema#")]),
         ("@id", js "http://example.org/test#book"),
         ("dc11:title", js "Title"),
         ("ex:contains", js "http://example.org/test#chapter")])
    (ja [jo [("@id", js "http://example.org/test#book"),
             ("http://example.org/vocab#contains", ja [jo [("@id", js "http://example.org/test#chapter")]]),
             ("http://purl.org/dc/elements/1.1/title", ja [jo [("@value", js "Title")]])]])
    = true := by decide +kernel

/-- The repeated part of expand/0016-in.jsonld. -/
def t0016body : List (String × JValue) := [
  ("mylist1", ja []),
  ("mylist2", ja [ji 2, js "hi"]),
  ("myset1", jo [("@set", ja [])]),
  ("myset2", ja [jo [("@set", ja [])], ja [], jo [("@set", ja [.null])], ja [.null]])]

/-- expand/0016-in.jsonld -/
def t0016in : JValue := jo ([
  ("@context", jo [
    ("myproperty", jo [("@id", js "http://example.com/myproperty")]),
    ("mylist1", jo [("@id", js "http://example.com/mylist1"), ("@container", js "@list")]),
    ("mylist2", jo [("@id", js "http://example.com/mylist2"), ("@container", js "@list")]),
    ("myset1", jo [("@id", js "http://example.com/myset1"), ("@container", js "@set")]),
    ("myset2", jo [("@id", js "http://example.com/myset2"), ("@container", js "@set")])]),
  ("@id", js "http://example.org/id1")] ++ t0016body ++ [
  ("myproperty", jo ([("@context", .null), ("@id", js "http://example.org/id2")] ++ t0016body ++
    [("http://example.org/myproperty2", js "ok")])),
  ("http://example.com/emptyobj", jo ([("@context", .null)] ++ t0016body))])

/-- expand/0016-out.jsonld -/
def t0016out : JValue := ja [jo [
  ("@id", js "http://example.org/id1"),
  ("http://example.com/mylist1", ja [jo [("@list", ja [])]]),
  ("http://example.com/mylist2", ja [jo [("@list", ja [jo [("@value", ji 2)], jo [("@value", js "hi")]])]]),
  ("http://example.com/myset1", ja []),
  ("http://example.com/myset2", ja []),
  ("http://example.com/myproperty", ja [jo [("@id", js "http://example.org/id2"),
    ("http://example.org/myproperty2", ja [jo [("@value", js "ok")]])]]),
  ("http://example.com/emptyobj", ja [jo []])]]

/-- #t0016 "context reset" (API §4.1.2 step 5.1). -/
theorem t0016 : checkExpand testEnv (tb "0016") t0016in t0016out = true := by decide +kernel

/-- #t0019 "remove @value = null". -/
theorem t0019 : checkExpand testEnv (tb "0019")
    (jo [("@context", jo [("myproperty", js "http://example.com/myproperty")]),
         ("myproperty", jo [("@value", .null)])])
    (ja []) = true := by decide +kernel

/-- #t0022 "expand value with default language". -/
theorem t0022 : checkExpand testEnv (tb "0022")
    (jo [("@context", jo [("term", js "http://example.com/term"), ("@language", js "en")]),
         ("term", js "v")])
    (ja [jo [("http://example.com/term", ja [jo [("@value", js "v"), ("@language", js "en")]])]])
    = true := by decide +kernel

/-- #t0030 "Language maps" (API §5.1.2 step 13.7). -/
theorem t0030 : checkExpand testEnv (tb "0030")
    (jo [("@context", jo [("vocab", js "http://example.com/vocab/"),
            ("label", jo [("@id", js "vocab:label"), ("@container", js "@language")])]),
         ("@id", js "http://example.com/queen"),
         ("label", jo [("en", js "The Queen"), ("de", ja [js "Die Königin", js "Ihre Majestät"])])])
    (ja [jo [("@id", js "http://example.com/queen"),
             ("http://example.com/vocab/label", ja [
               jo [("@value", js "Die Königin"), ("@language", js "de")],
               jo [("@value", js "Ihre Majestät"), ("@language", js "de")],
               jo [("@value", js "The Queen"), ("@language", js "en")]])]])
    = true := by decide +kernel

/-- #t0037 "Expanding @reverse" (API §5.1.2 step 13.4.13). -/
theorem t0037 : checkExpand testEnv (tb "0037")
    (jo [("@context", jo [("name", js "http://xmlns.com/foaf/0.1/name")]),
         ("@id", js "http://example.com/people/markus"),
         ("name", js "Markus Lanthaler"),
         ("@reverse", jo [("http://xmlns.com/foaf/0.1/knows", jo [
            ("@id", js "http://example.com/people/dave"), ("name", js "Dave Longley")])])])
    (ja [jo [("@id", js "http://example.com/people/markus"),
             ("@reverse", jo [("http://xmlns.com/foaf/0.1/knows", ja [jo [
                ("@id", js "http://example.com/people/dave"),
                ("http://xmlns.com/foaf/0.1/name", ja [jo [("@value", js "Dave Longley")]])]])]),
             ("http://xmlns.com/foaf/0.1/name", ja [jo [("@value", js "Markus Lanthaler")]])]])
    = true := by decide +kernel

/-- #t0045 "Top-level value objects" (API §5.1.2 step 19.1). -/
theorem t0045 : checkExpand testEnv (tb "0045") (jo [("@value", js "free-floating value")])
    (ja []) = true := by decide +kernel

/-- #t0047 "Free-floating values in sets and free-floating lists". -/
theorem t0047 : checkExpand testEnv (tb "0047")
    (jo [("@context", jo [("property", js "http://example.com/property")]),
         ("@graph", ja [
           jo [("@set", ja [js "free-floating strings in set objects are removed",
                 jo [("@id", js "http://example.com/free-floating-node")],
                 jo [("@id", js "http://example.com/node"),
                     ("property", js "nodes with properties are not removed")]])],
           jo [("@list", ja [js "lists are removed even though they represent an invisible linked structure, they have no real meaning",
                 jo [("@id", js "http://example.com/node-in-free-floating-list"),
                     ("property", js "everything inside a free-floating list is removed with the list; also nodes with properties")]])]])])
    (ja [jo [("@id", js "http://example.com/node"),
             ("http://example.com/property", ja [jo [("@value", js "nodes with properties are not removed")]])]])
    = true := by decide +kernel

/-- #t0048 "Terms are ignored in @id" (document-relative IRIs, API §5.1.2 step 13.4.3.2). -/
theorem t0048 : checkExpand testEnv (tb "0048")
    (jo [("@context", jo [("term", js "http://example.com/terms-are-not-considered-in-id"),
            ("compact-iris", js "http://example.com/compact-iris#"),
            ("property", js "http://example.com/property"),
            ("@vocab", js "http://example.org/vocab-is-not-considered-for-id")]),
         ("@id", js "term"),
         ("property", ja [
           jo [("@id", js "compact-iris:are-considered"),
               ("property", js "@id supports the following values: relative, absolute, and compact IRIs")],
           jo [("@id", js "../parent-node"),
               ("property", js "relative IRIs get resolved against the document's base IRI")]])])
    (ja [jo [("@id", js "https://w3c.github.io/json-ld-api/tests/expand/term"),
             ("http://example.com/property", ja [
               jo [("@id", js "http://example.com/compact-iris#are-considered"),
                   ("http://example.com/property", ja [jo [("@value", js "@id supports the following values: relative, absolute, and compact IRIs")]])],
               jo [("@id", js "https://w3c.github.io/json-ld-api/tests/parent-node"),
                   ("http://example.com/property", ja [jo [("@value", js "relative IRIs get resolved against the document's base IRI")]])]])]])
    = true := by decide +kernel

/-- #t0056 "Use terms with @type: @vocab but not with @type: @id" (API §5.3.2 steps 1, 2). -/
theorem t0056 : checkExpand testEnv (tb "0056")
    (jo [("@context", jo [("name", js "http://xmlns.com/foaf/0.1/name"),
            ("homepage", jo [("@id", js "http://xmlns.com/foaf/0.1/homepage"), ("@type", js "@vocab")]),
            ("link", jo [("@id", js "http://example.com/link"), ("@type", js "@id")]),
            ("MarkusHomepage", js "http://www.markus-lanthaler.com/"),
            ("relative-iri", js "http://example.com/error-if-this-is-used-for-link")]),
         ("@id", js "http://me.markus-lanthaler.com/"),
         ("name", js "Markus Lanthaler"),
         ("homepage", js "MarkusHomepage"),
         ("link", js "relative-iri")])
    (ja [jo [("@id", js "http://me.markus-lanthaler.com/"),
             ("http://xmlns.com/foaf/0.1/homepage", ja [jo [("@id", js "http://www.markus-lanthaler.com/")]]),
             ("http://example.com/link", ja [jo [("@id", js "https://w3c.github.io/json-ld-api/tests/expand/relative-iri")]]),
             ("http://xmlns.com/foaf/0.1/name", ja [jo [("@value", js "Markus Lanthaler")]])]])
    = true := by decide +kernel

/-- #t0067 "prefix://suffix not a compact IRI" (IRI Expansion step 6.2). -/
theorem t0067 : checkExpand testEnv (tb "0067")
    (jo [("@context", jo [("http", js "http://example.com/this-prefix-would-overwrite-all-http-iris")]),
         ("@id", js "http://example.org/node1"),
         ("@type", js "http://example.org/type"),
         ("http://example.org/property", js "all these IRIs remain unchanged because they are interpreted as absolute IRIs")])
    (ja [jo [("@id", js "http://example.org/node1"),
             ("@type", ja [js "http://example.org/type"]),
             ("http://example.org/property", ja [jo [("@value", js "all these IRIs remain unchanged because they are interpreted as absolute IRIs")]])]])
    = true := by decide +kernel

/-- #t0068 "_:suffix values are not a compact IRI" (IRI Expansion step 6.2). -/
theorem t0068 : checkExpand testEnv (tb "0068")
    (jo [("@context", jo [("_", js "http://example.com/this-prefix-would-overwrite-all-blank-node-identifiers")]),
         ("@id", js "_:node1"),
         ("@type", js "_:type"),
         ("_:property", js "all these IRIs remain unchanged because they are interpreted as blank node identifiers")])
    (ja [jo [("@id", js "_:node1"),
             ("@type", ja [js "_:type"]),
             ("_:property", ja [jo [("@value", js "all these IRIs remain unchanged because they are interpreted as blank node identifiers")]])]])
    = true := by decide +kernel

/-- #t0120 "Ignore some values of @id with @, allow others." (API §4.2.2 step 14.2.2). -/
theorem t0120 : checkExpand testEnv (tb "0120")
    (jo [("@context", jo [("@vocab", js "http://example.orb/vocab/"),
            ("at", jo [("@id", js "@")]),
            ("foo.bar", jo [("@id", js "@foo.bar")]),
            ("ignoreMe", jo [("@id", js "@ignoreMe")])]),
         ("at", js "allowed"),
         ("foo.bar", js "allowed"),
         ("ignoreMe", js "resolves to @vocab")])
    (ja [jo [("http://example.orb/vocab/@", ja [jo [("@value", js "allowed")]]),
             ("http://example.orb/vocab/@foo.bar", ja [jo [("@value", js "allowed")]]),
             ("http://example.orb/vocab/ignoreMe", ja [jo [("@value", js "resolves to @vocab")]])]])
    = true := by decide +kernel

/-- #t0133 "String value with type mapping and default @language" (API §5.3.2 step 4). -/
theorem t0133 : checkExpand testEnv (tb "0133")
    (jo [("@context", jo [("typed", jo [("@id", js "https://example.org/typed"),
              ("@type", js "https://example.com/dt")]),
            ("@language", js "und")]),
         ("typed", js "v")])
    (ja [jo [("https://example.org/typed", ja [jo [("@type", js "https://example.com/dt"),
              ("@value", js "v")]])]])
    = true := by decide +kernel

/-- #tc001 "adding new term" (property-scoped context, API §5.1.2 step 8). -/
theorem tc001 : checkExpand testEnv (tb "c001")
    (jo [("@context", jo [("@vocab", js "http://example/"),
            ("foo", jo [("@context", jo [("bar", js "http://example.org/bar")])])]),
         ("foo", jo [("bar", js "baz")])])
    (ja [jo [("http://example/foo", ja [jo [("http://example.org/bar", ja [jo [("@value", js "baz")]])]])]])
    = true := by decide +kernel

/-- #tc004 "deep @context affects nested nodes". -/
theorem tc004 : checkExpand testEnv (tb "c004")
    (jo [("@context", jo [("@vocab", js "http://example/"),
            ("foo", jo [("@context", jo [("baz", jo [("@type", js "@vocab")])])])]),
         ("foo", jo [("bar", jo [("baz", js "buzz")])])])
    (ja [jo [("http://example/foo", ja [jo [("http://example/bar", ja [jo [
        ("http://example/baz", ja [jo [("@id", js "http://example/buzz")]])]])]])]])
    = true := by decide +kernel

/-- #tn001 "Expands input using @nest" (API §5.1.2 step 14). -/
theorem tn001 : checkExpand testEnv (tb "n001")
    (jo [("@context", jo [("@vocab", js "http://example.org/")]),
         ("p1", js "v1"),
         ("@nest", jo [("p2", js "v2")])])
    (ja [jo [("http://example.org/p1", ja [jo [("@value", js "v1")]]),
             ("http://example.org/p2", ja [jo [("@value", js "v2")]])]])
    = true := by decide +kernel

/-! ### Error cases (stated from the algorithm text; same shape as the suite's #te tests) -/

/-- API §5.1.2 step 15.5: "if the result has an @type entry and its value is not an IRI, an
invalid typed value error" (cf. #t0123). -/
theorem err_invalidTypedValue : checkError testEnv (tb "e")
    (jo [("http://example.com/p", jo [("@value", js "x"), ("@type", js "_:dt")])])
    .invalidTypedValue = true := by decide +kernel

/-- API §5.1.2 step 13.4.2: "a colliding keywords error". -/
theorem err_collidingKeywords : checkError testEnv (tb "e")
    (jo [("@context", jo [("id", js "@id")]), ("@id", js "http://x/a"), ("id", js "http://x/b"),
         ("http://example.com/p", js "v")])
    .collidingKeywords = true := by decide +kernel

/-- API §5.1.2 step 15.1: a value object with @type and @language is an invalid value
object. -/
theorem err_invalidValueObject : checkError testEnv (tb "e")
    (jo [("http://example.com/p", jo [("@value", js "x"), ("@type", js "http://x/dt"),
          ("@language", js "en")])])
    .invalidValueObject = true := by decide +kernel

/-- API §5.1.2 step 13.4.3.1: "If value is not a string, an invalid @id value error". -/
theorem err_invalidIdValue : checkError testEnv (tb "e")
    (jo [("@id", ji 5), ("http://example.com/p", js "v")]) .invalidIdValue = true := by decide +kernel

/-- API §5.1.2 step 17.1: "an invalid set or list object error". -/
theorem err_invalidSetOrList : checkError testEnv (tb "e")
    (jo [("http://example.com/p", jo [("@list", ja []), ("@id", js "http://x/")])])
    .invalidSetOrListObject = true := by decide +kernel

/-! ## Grammar (Syntax §9) checks -/

/-- The grammar environment of a processed context. -/
def gOf (lc : JValue) : GrammarEnv :=
  match pc testEnv lc with
  | .ok ac => GrammarEnv.ofContext fuel testEnv ac
  | .error _ => GrammarEnv.ofContext fuel testEnv (ActiveContext.initial none)

/-- Syntax Example 123, Example 150 and test inputs 0002/0004 are well-formed documents (with
the grammar environment of their own top-level context). -/
theorem grammar_wellFormed :
    wfDocument fuel (gOf (jo [("name", js "http://xmlns.com/foaf/0.1/name"),
      ("homepage", jo [("@id", js "http://xmlns.com/foaf/0.1/homepage"), ("@type", js "@id")])]))
      ex123 = true ∧
    wfDocument fuel (gOf (jo [("@vocab", js "http://schema.org/")])) ex150 = true ∧
    wfDocument fuel (gOf (jo [
      ("mylist1", jo [("@id", js "http://example.com/mylist1"), ("@container", js "@list")]),
      ("mylist2", jo [("@id", js "http://example.com/mylist2"), ("@container", js "@list")]),
      ("myset2", jo [("@id", js "http://example.com/myset2"), ("@container", js "@set")]),
      ("myset3", jo [("@id", js "http://example.com/myset3"), ("@container", js "@set")])]))
      t0004in = true := by decide +kernel

/-- Ill-formed documents: §9.5 (@type with @language in a value object), §9.15 (@version
not 1.1), §9.2 (@id not a string), §9.15 (@context aliased), §9.8 (language map value not a
string), and a top-level scalar (§9). -/
theorem grammar_illFormed :
    wfDocument fuel (gOf (jo [])) (jo [("http://example.com/p",
      jo [("@value", js "x"), ("@type", js "http://x/dt"), ("@language", js "en")])]) = false ∧
    wfDocument fuel (gOf (jo [])) (jo [("@context", jo [("@version", .num ⟨1, 0⟩)]),
      ("http://example.com/p", js "x")]) = false ∧
    wfDocument fuel (gOf (jo [])) (jo [("@id", ji 1), ("http://example.com/p", js "x")]) = false ∧
    wfDocument fuel (gOf (jo [])) (jo [("@context", jo [("ctx", js "@context")]),
      ("http://example.com/p", js "x")]) = false ∧
    wfDocument fuel (gOf (jo [("label", jo [("@id", js "http://x/label"), ("@container", js "@language")])]))
      (jo [("label", jo [("en", ji 3)])]) = false ∧
    wfDocument fuel (gOf (jo [])) (js "x") = false := by decide +kernel

/-- §9.1 Terms: `@type` is the only keyword that may be a term; the empty string is not. -/
theorem terms_examples :
    isValidTerm "@type" = true ∧ isValidTerm "@id" = false ∧ isValidTerm "" = false ∧
    isValidTerm "name" = true ∧ isRecommendedTerm "ex:foo" = false ∧
    isRecommendedTerm "@future" = false := by decide +kernel

/-- §9.16: `@context` may be a key of a value object; `@vocab` may not be used in a node
object. -/
theorem keyword_table_examples :
    keywordAllowedAt "@context" .valueObject = true ∧
    keywordAllowedAt "@vocab" .nodeObject = false ∧
    keywordAllowedAt "@none" .indexMapKey = true ∧
    (syntaxKeywords.all (fun k => (keywordPositions.find? (·.1 == k)).isSome)) = true := by decide +kernel

/-! ## Evidence for the Observations of the coverage file -/

/-- O7: a term created as a dependency (API §4.2.2 step 15.1, IRI Expansion steps 3 and 6.3)
gets the default inputs of Create Term Definition, among them "protected which defaults to
false"; when the loop of API §4.1.2 step 5.13 later reaches it, step 1 returns at once.  So
under a context-level `"@protected": true` the prefix `b`, used by the earlier term `a`, ends
up unprotected while `a` is protected. -/
theorem dependency_loses_protected :
    (match pc testEnv (jo [("@protected", .bool true), ("a", js "b:x"), ("b", js "http://e.org/")]) with
      | .ok ac => ((ac.termDef? "a").map (·.isProtected), (ac.termDef? "b").map (·.isProtected))
      | .error _ => (none, none)) = (some true, some false) := by decide +kernel

/-- O7, consequence: the dependency `b` can then be redefined by a later context without a
protected term redefinition error, while redefining `a` fails. -/
theorem dependency_redefinable :
    pcErr testEnv (ja [jo [("@protected", .bool true), ("a", js "b:x"), ("b", js "http://e.org/")],
      jo [("b", js "http://other.org/")]]) = none ∧
    pcErr testEnv (ja [jo [("@protected", .bool true), ("a", js "b:x"), ("b", js "http://e.org/")],
      jo [("a", js "http://other.org/")]]) = some .protectedTermRedefinition := by decide +kernel

/-- O8: Syntax §9.15.1 lists `@propagate` among the keys of an expanded term definition, but
API §4.2.2 step 26 rejects it with invalid term definition. -/
theorem propagate_in_term_definition :
    wfDocument fuel (gOf (jo [])) (jo [("@context", jo [("t", jo [("@id", js "http://x/t"),
      ("@propagate", .bool true)])]), ("http://x/p", js "v")]) = true ∧
    pcErr testEnv (jo [("t", jo [("@id", js "http://x/t"), ("@propagate", .bool true)])]) =
      some .invalidTermDefinition := by decide +kernel

/-- O10: Syntax §9.15.1/§9.16 allow `"@container": null`; API §4.2.2 step 19.1 does not list
null and raises invalid container mapping. -/
theorem container_null :
    containerValueOk .null = true ∧
    pcErr testEnv (jo [("t", jo [("@id", js "http://x/t"), ("@container", .null)])]) =
      some .invalidContainerMapping := by decide +kernel

/-! ## Structural facts -/

/-- API §5.1.2 step 1: "If element is null, return null." -/
theorem expand_null (n : Nat) (env : Env) (ac : ActiveContext) (ap : Option String)
    (b : Option String) (f o m : Bool) :
    expand (n + 1) env ac ap .null b f o m = .ok .null := by
  simp [expand, JValue.isNull, pure, Except.pure]

/-- API §5.2.2 step 1: keywords expand to themselves, for every active context. -/
theorem expandIRI_keyword (n : Nat) (env : Env) (ac : ActiveContext) (v : String)
    (h : isKeyword v = true) (d vo : Bool) (lc : Option JObj) (df : Defined) :
    expandIRI (n + 1) env ac (some v) d vo lc df = .ok (some v, ac, df) := by
  simp [expandIRI, h, pure, Except.pure]

/-- API §9.1 `expand()` always returns an array (steps 8.2, 8.3); restated from Part 3. -/
theorem expand_output_is_array (n : Nat) (env : Env) (i : JValue) (d c : Option String)
    (o : ExpandOptions) (v : JValue) (h : jsonLdExpand n env i d c o = .ok v) : v.isArray = true :=
  jsonLdExpand_isArray n env i d c o v h

end Owl2Verify.SemWeb.Full.JsonLdExpand.Tests
