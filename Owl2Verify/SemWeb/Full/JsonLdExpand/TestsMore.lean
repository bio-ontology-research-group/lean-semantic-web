import Owl2Verify.SemWeb.Full.JsonLdExpand.Tests
import Owl2Verify.SemWeb.Full.JsonLdExpand.Iri

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.TestsMore

  Second part of the unit checks (split from `Tests` to keep the memory of one kernel run
  small): error codes without an official expansion test, frame expansion, the grammar of
  Syntax §9, the evidence for the Observations, and structural facts.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Tests

open Owl2Verify.SemWeb.Full.JsonLdExpand

/-! ## Error codes without an official expansion test -/

/-- A chain of two remote contexts: `http://a.example/` refers to `http://b.example/`. -/
def chainLoader (u : String) : Option RemoteDocument :=
  if u == "http://a.example/" then
    some { documentUrl := u, document := jo [("@context", js "http://b.example/")] }
  else if u == "http://b.example/" then
    some { documentUrl := u, document := jo [("@context", jo [("t", js "http://x/t")])] }
  else none

/-- API §4.1.2 step 5.2.3: "If the number of entries in the remote contexts array exceeds a
processor defined limit, a context overflow error": with limit 0 the second remote context of
the chain overflows; with limit 1 it does not (the check precedes the addition). -/
theorem err_contextOverflow :
    pcErr (Env.standard chainLoader 0) (js "http://a.example/") = some .contextOverflow ∧
    pcErr (Env.standard chainLoader 1) (js "http://a.example/") = none := by decide +kernel

/-- API §4.2.2 step 11 (term-level) and the context-level reading of O6: a non-boolean
`@protected` raises invalid @protected value. -/
theorem err_invalidProtectedValue :
    pcErr testEnv (jo [("t", jo [("@id", js "http://x/t"), ("@protected", js "yes")])]) =
      some .invalidProtectedValue ∧
    pcErr testEnv (jo [("@protected", js "yes"), ("t", js "http://x/t")]) =
      some .invalidProtectedValue := by decide +kernel

/-- API §9.1 `expand()` step 3 (a string input is an IRI to be dereferenced with the
LoadDocumentCallback): when the loader fails, loading document failed. -/
theorem err_loadingDocumentFailed :
    (match expandApi fuel (Env.standard (fun _ => none) 32) (.iri "http://nowhere.example/") {} with
     | .error (.code c) => some c
     | _ => none) = some .loadingDocumentFailed := by decide +kernel

/-- API §5.1.2 with the frameExpansion flag: `"@type": {}` (13.4.4.1 "When the frameExpansion
flag is set, value MAY be ... an empty map"), a value pattern with an array of strings
(13.4.7.2), and `@default` (13.4.15 and step 2 "If active property is @default, initialize
the frameExpansion flag to false") are kept; without the flag `"@type": {}` is an invalid
type value. -/
theorem frameExpansion_cases :
    (match jsonLdExpand fuel testEnv (jo [("@type", jo []),
        ("http://x/p", jo [("@value", ja [js "a", js "b"])]),
        ("http://x/q", jo [("@default", js "d")])]) (some "http://base.example/") none
        { ordered := true, frameExpansion := true } with
     | .ok v => v.eqUpToKeyOrder (ja [jo [("@type", ja [jo []]),
         ("http://x/p", ja [jo [("@value", ja [js "a", js "b"])]]),
         ("http://x/q", ja [jo [("@default", jo [("@value", js "d")])]])]])
     | .error _ => false) = true ∧
    (match jsonLdExpand fuel testEnv (jo [("@type", jo []), ("http://x/p", js "v")])
        (some "http://base.example/") none { ordered := true } with
     | .error (.code c) => some c
     | _ => none) = some .invalidTypeValue := by decide +kernel

/-! ## Grammar (Syntax §9) checks -/

/-- The grammar environment of a processed context (a view of one active context; the
document check `wfDocument` computes these itself while it walks the document). -/
def gOf (lc : JValue) : GrammarEnv :=
  match pc testEnv lc with
  | .ok ac => GrammarEnv.ofContext fuel testEnv ac
  | .error _ => GrammarEnv.ofContext fuel testEnv (ActiveContext.initial none)

/-- Grammar parameters over the test environment (document at `http://base.example/`). -/
def gp : GrammarParams := { env := testEnv, base := some "http://base.example/" }

/-- The same with the standard RFC 3987 / RFC 3986 / BCP 47 checks of Part 8. -/
def gpStd : GrammarParams :=
  { env := Env.standard (fun _ => none) 32, base := some "http://base.example/" }

/-- The same for frames (§9.3, §9.6). -/
def gpFrame : GrammarParams := { gpStd with framing := true }

/-- Syntax Example 123, Example 150 and test inputs 0002/0004 are well-formed documents (the
check reads their own `@context` entries). -/
theorem grammar_wellFormed :
    wfDocument fuel gp ex123 = true ∧
    wfDocument fuel gp ex150 = true ∧
    wfDocument fuel gp t0004in = true := by decide +kernel

/-- The same documents with the standard RFC 3987 and BCP 47 checks (one theorem per document,
which keeps the kernel's memory small). -/
theorem grammar_wellFormed_std_ex123 : wfDocument fuel gpStd ex123 = true := by decide +kernel

theorem grammar_wellFormed_std_t0004 : wfDocument fuel gpStd t0004in = true := by decide +kernel

/-- Ill-formed documents: §9.5 (@type with @language in a value object), §9.15 (@version
not 1.1), §9.2 (@id not a string), §9.15 (@context aliased), §9.8 (language map value not a
string), and a top-level scalar (§9). -/
theorem grammar_illFormed :
    wfDocument fuel gp (jo [("http://example.com/p",
      jo [("@value", js "x"), ("@type", js "http://x/dt"), ("@language", js "en")])]) = false ∧
    wfDocument fuel gp (jo [("@context", jo [("@version", .num ⟨1, 0⟩)]),
      ("http://example.com/p", js "x")]) = false ∧
    wfDocument fuel gp (jo [("@id", ji 1), ("http://example.com/p", js "x")]) = false ∧
    wfDocument fuel gp (jo [("@context", jo [("ctx", js "@context")]),
      ("http://example.com/p", js "x")]) = false ∧
    wfDocument fuel gp (jo [("@context", jo [("label", jo [("@id", js "http://x/label"),
        ("@container", js "@language")])]),
      ("label", jo [("en", ji 3)])]) = false ∧
    wfDocument fuel gp (js "x") = false := by decide +kernel

/-- The active context follows the document: a term defined in a nested `@context`, a
property-scoped context and a type-scoped context are in force exactly where the Expansion
Algorithm puts them (API §5.1.2 steps 7-11).  Here `label` has an @language container only
inside the value of `p` (property-scoped), so a non-map value of `label` is ill-formed there
and well-formed at the top. -/
theorem grammar_follows_context :
    let ctx := jo [("p", jo [("@id", js "http://x/p"), ("@context", jo [
        ("label", jo [("@id", js "http://x/label"), ("@container", js "@language")])])]),
      ("label", js "http://x/label")]
    wfDocument fuel gpStd (jo [("@context", ctx), ("label", ji 3),
      ("p", jo [("label", jo [("en", js "x")])])]) = true ∧
    wfDocument fuel gpStd (jo [("@context", ctx), ("label", ji 3),
      ("p", jo [("label", ji 3)])]) = false := by decide +kernel

/-- §9.15.1 circular term definitions; §9.11 id-map entries whose @id differs from the key;
§9.15 `@import` of a context that itself has `@import`; §9.1 recommended terms (IANA scheme
names, colon); §9 "valid JSON text". -/
theorem grammar_more :
    wfDocument fuel gpStd (jo [("@context", jo [("a", js "b:x"), ("b", js "a:y")]),
      ("http://x/p", js "v")]) = false ∧
    noCircularTerms [("a", js "b:x"), ("b", js "http://e.org/")] = true ∧
    wfDocument fuel gpStd (jo [("@context", jo [("m", jo [("@id", js "http://x/m"),
        ("@container", js "@id")])]),
      ("m", jo [("http://x/a", jo [("@id", js "http://x/a")])])]) = true ∧
    wfDocument fuel gpStd (jo [("@context", jo [("m", jo [("@id", js "http://x/m"),
        ("@container", js "@id")])]),
      ("m", jo [("http://x/a", jo [("@id", js "http://x/b")])])]) = false ∧
    isRecommendedTerm "http" = false ∧ isRecommendedTerm "name" = true ∧
    isRecommendedTerm "a:b" = false ∧
    wfDocumentText fuel gpStd "{\"http://x/p\": \"v\"}" = true ∧
    wfDocumentText fuel gpStd "{\"http://x/p\": }" = false := by decide +kernel

/-- §9.3 frame objects and §9.6 value patterns are accepted only when framing. -/
theorem grammar_frames :
    wfDocument fuel gpFrame (jo [("@type", jo []), ("@embed", js "@always"),
      ("http://x/p", jo [("@default", js "@null")]),
      ("http://x/q", jo [("@value", ja [js "a", js "b"])])]) = true ∧
    wfDocument fuel gpStd (jo [("@type", jo []), ("http://x/p", js "v")]) = false ∧
    wfDocument fuel gpFrame (jo [("@embed", js "@sometimes"), ("http://x/p", js "v")]) = false := by
  decide +kernel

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
API §4.2.2 step 26 rejects it with invalid term definition.  (The grammar's own conditions on
the context definition hold; the whole-document check `wfDocument` is false because it
follows the algorithm's active context, which is undefined when processing fails.) -/
theorem propagate_in_term_definition :
    wfContextDefinition fuel gp (ActiveContext.initial gp.base) [("t", jo [("@id", js "http://x/t"),
      ("@propagate", .bool true)])] = true ∧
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
