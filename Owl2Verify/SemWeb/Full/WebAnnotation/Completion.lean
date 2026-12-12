import Owl2Verify.SemWeb.Full.WebAnnotation.Tests
import Owl2Verify.SemWeb.Full.WebAnnotation.VocabExamples2
import Owl2Verify.SemWeb.Full.WebAnnotation.OntologyComments
/-!
# Completion pass (December 2026): items that were simplified or omitted

Each section names the clause of the Model or the Vocabulary it transcribes. None of these functions is
part of `checkJson`/`checkGraph` (so the agreement theorems of the 44 examples are unchanged); they are
separate checks and relations, each with its own validation.

* Model 2: "An Annotation is a rooted, directed graph" (`rootedAt`).
* Model 3.2.5: when the string body may be used at all (`bodyValueAdequate`).
* Model 3.2.6 and Appendix D: which Body is related to which Target (`bodyTargetPairs`).
* Model 3.3.2: `email` with the `mailto:` scheme, `email_sha1` (SHA-1 is a parameter).
* Model 3.3.7: assigning a canonical IRI.
* Model 4: Specific Resources and Specifiers RECOMMENDED to be embedded (`specifierEmbeddingIssues`).
* Model 4.2.1: FragmentSelector RECOMMENDED over IRIs with fragments; the two forms converted.
* Model 4.2, 4.2.4 to 4.2.9, 4.3: selection on text, with RFC 5147 `char=` fragments, ranges,
  refinement and alternatives (`TextSel`); picking one of several selections or representations.
* Model 4.2.5 Note: a State RECOMMENDED with a TextPositionSelector.
* Model 4.2.7 Note: SVG content other than shapes (parameter).
* Model 5.1: the traversal claim, proved for well-linked stores (`traverse_chain`).
* Model Appendix A with the review's reading of Range Selectors (`rangeTableEntry`).
* Vocabulary 2.3, Examples 63 and 64: the `Prefer` headers (`preferIncludes`).
* Vocabulary 4: extension contexts placed on the resource, arrays of arrays, Examples 103 to 105.
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation
open Json

/-! ### Model 2: rooted graphs -/

/-- One step of reachability: the nodes seen so far and the objects of their triples. -/
def reachStep (g : Graph) (seen : List Term) : List Term :=
  (seen ++ (g.filter (fun t => seen.contains t.s)).map (·.o)).eraseDups

/-- Nodes reachable from `seen` along triples, at most `n` steps (stops when nothing new is found). -/
def reachable (g : Graph) : Nat → List Term → List Term
  | 0, seen => seen
  | n + 1, seen =>
    let s' := reachStep g seen
    if s'.length == seen.length then seen else reachable g n s'

/-- Model 2: "An Annotation is a rooted, directed graph": every subject of the graph is reachable from
the root (the number of triples bounds the number of steps needed). -/
def rootedAt (g : Graph) (r : Term) : Bool :=
  let R := reachable g (g.length + 1) [r]
  g.all (fun t => R.contains t.s)

/-- The root node of a JSON document (the node of the top-level object). -/
def jsonRoot (j : Json) : Term := (nodeGraph nodeFuel "_:b" j).1

/-- A JSON document gives a graph rooted at its top-level object. -/
def rootedJson (j : Json) : Bool := rootedAt (toGraph j) (jsonRoot j)

/-- Model 2 on examples: the graphs of Examples 1, 9, 29 and 41 of the model (41 is the complete
example of Appendix B) are rooted at the annotation; Vocabulary Example 11 (the Specific Resource
described in a separate Turtle statement) and 4 (the stylesheet described separately) are rooted at the
annotation; two unrelated annotations in one graph are rooted at neither. -/
theorem rooted_examples :
    rootedJson ex1 = true ∧ rootedJson ex9 = true ∧ rootedJson ex29 = true ∧ rootedJson ex41 = true ∧
    rootedAt vex11 (.iri "http://example.org/anno11") = true ∧
    rootedAt vex4 (.iri "http://example.org/anno4") = true ∧
    rootedAt (vex1 ++ vex9) (.iri "http://example.org/anno1") = false ∧
    rootedAt (vex1 ++ vex9) (.iri "http://example.org/anno9") = false := by decide +kernel

/-! ### Model 3.2.5: when the string body may be used -/

/-- Model 3.2.5: the string body is read as a Textual Body whose only properties are its value and the
format `text/plain`; it "MUST NOT have a language", and "If any of the interpretations above are not
correct, then the TextualBody construction MUST be used instead." A Textual Body (JSON object) may be
replaced by a `bodyValue` exactly when it has one string value, no language, format absent or
`text/plain`, type absent or `TextualBody`, and no other key. -/
def bodyValueAdequate (tb : Json) : Bool :=
  (match tb.vals "value" with | [.str _] => true | _ => false) &&
  tb.keys.all (fun k => k == "value" || k == "format" || k == "type") &&
  (tb.strs "format").all (· == "text/plain") && (tb.vals "format").length ≤ 1 &&
  (tb.strs "type").all (· == "TextualBody") && (tb.vals "type").length ≤ 1

/-- The inverse of `bodyValueToTextualBody` where it is allowed: the `bodyValue` that stands for an
adequate Textual Body. -/
def toBodyValue (tb : Json) : Option Json :=
  if bodyValueAdequate tb then (tb.vals "value").head? else none

/-- Model 3.2.5: "NOT RECOMMENDED for uses where the Body may need to be referred to from outside of
the Annotation". Whether it will be referred to is not visible in the document: an argument. -/
def bodyValueReferenceIssues (referredFromOutside : Bool) (a : Json) : List Issue :=
  if referredFromOutside && a.hasKey "bodyValue" then [issue .should "3.2.5" .annotation "bodyValue-referred-from-outside"] else []

/-- Example 7's body (`TextualBody`, value, `text/plain`) may be written as the string body of
Example 6, and gives back Example 6's string; Example 5's body (HTML, French) may not; a body with a
language may not. -/
theorem body_value_adequacy :
    ((ex7.vals "body").map bodyValueAdequate) = [true] ∧
    ((ex7.vals "body").filterMap toBodyValue).map (fun v => match v with | .str s => s | _ => "") =
      (ex6.strs "bodyValue") ∧
    ((ex5.vals "body").map bodyValueAdequate) = [false] ∧
    bodyValueAdequate (.obj [("type", .str "TextualBody"), ("value", .str "x"), ("language", .str "en")]) = false ∧
    bodyValueReferenceIssues true ex6 = [⟨.should, "3.2.5", "Annotation", "bodyValue-referred-from-outside"⟩] ∧
    bodyValueReferenceIssues false ex6 = [] := by decide +kernel

/-! ### Model 3.2.6 and Appendix D: which Body relates to which Target -/

/-- The IRI of a JSON value: a string, or the first `id` of an object ("" otherwise). -/
def jsonIri (j : Json) : String :=
  match j with
  | .str s => s
  | .obj _ => (j.strs "id").headD ""
  | _ => ""

/-- The set class of a body or target (Appendix D), as an expanded IRI, if it has one. -/
def setClass (j : Json) : Option String :=
  ((j.strs "type").map typeIri).find? (fun t => t == cComposite || t == cList || t == cIndependents)

/-- The units a body or target value contributes. Appendix D: an Independents set stands for "a set
of resources, each of which is being annotated separately with the same interpretation as having
multiple bodies or targets directly associated with the Annotation", so it contributes its items; a
Composite ("all of which are required") or a List ("ordered ... all of which are required") is one unit,
like every other resource. -/
def annotatedUnits (v : Json) : List Json :=
  if setClass v == some cIndependents then v.vals "items" else [v]

/-- Model 3.2.6: "each Body relates to each Target individually" (and Model 2: "The content of the Body
resources is related to ... the content of the Target resources"): the pairs (body, target). A
`bodyValue` counts as its Textual Body (3.2.5). -/
def bodyTargetPairs (a : Json) : List (Json × Json) :=
  let a' := bodyValueToTextualBody a
  let bs := (a'.vals "body").flatMap annotatedUnits
  let ts := (a'.vals "target").flatMap annotatedUnits
  bs.flatMap (fun b => ts.map (fun t => (b, t)))

/-- The same annotation with its targets given directly as an array. -/
def withTargets (a : Json) (ts : List Json) : Json :=
  match a with
  | .obj kvs => .obj (kvs.map (fun kv => if kv.1 == "target" then ("target", .arr ts) else kv))
  | j => j

/-- Example 9 (two bodies, two targets) has four body-target pairs. Example 44 written with `oa:Independents`
(`ex44p`) relates its body to each of the four images separately, exactly as if they were four targets;
Example 44 as printed (`"type": "Independents"`, not a term of the context: Observation 10) and the
Composite and List of Examples 42 and 43 each give one pair (the set is one unit). -/
theorem body_target_pairs :
    (bodyTargetPairs ex9).length = 4 ∧
    (bodyTargetPairs ex44p).map (fun p => jsonIri p.2) =
      ["http://example.com/image1", "http://example.net/image2", "http://example.com/image4", "http://example.org/image9"] ∧
    (bodyTargetPairs ex44p).map (fun p => (jsonIri p.1, jsonIri p.2)) =
      (bodyTargetPairs (withTargets ex44p ((ex44p.vals "target").flatMap (fun t => t.vals "items")))).map
        (fun p => (jsonIri p.1, jsonIri p.2)) ∧
    (bodyTargetPairs ex44).length = 1 ∧ (bodyTargetPairs ex42p).length = 1 ∧ (bodyTargetPairs ex43p).length = 1 ∧
    (bodyTargetPairs ex6).length = 1 := by decide +kernel

/-- Appendix D: "The set MUST have exactly 1 type class": a Composite with a second type is reported
(clause added to `exactTypeRoles` in the completion pass). -/
def neg_compositeTwoTypes : Json :=
  annoTarget (.obj [("type", .arr [jstr "oa:Composite", jstr "Text"]), ("items", .arr [jstr "http://example.org/p1"])])
theorem neg_compositeTwoTypes_t :
    hasIssue (checkJson PT' neg_compositeTwoTypes) .must "D" "Composite" "type:exactly-one" = true ∧
    hasIssue (checkGraph PT' (toGraph neg_compositeTwoTypes)) .must "D" "Composite" "type:exactly-one" = true := by
  decide +kernel

/-! ### Model 3.3.2: email and email_sha1 -/

/-- Model 3.3.2 `email`: "The email address associated with the agent, using the mailto: IRI scheme". -/
def emailIsMailto (e : String) : Bool := hasPrefix "mailto:" e

/-- Model 3.3.2 `email_sha1`: "The text representation of the result of applying the sha1 algorithm to
the email IRI of the agent, including the 'mailto:' prefix and no whitespace." The text representation
is read as 40 hexadecimal digits. -/
def isSha1Text (s : String) : Bool :=
  s.toList.length == 40 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F'))

/-- `email_sha1` matches an `email`: SHA-1 (FIPS 180-4) is a parameter `sha1`, returning the text
representation; white space is removed from the IRI before hashing and the `mailto:` prefix is kept. -/
def emailSha1Matches (sha1 : String → String) (email sha : String) : Bool :=
  emailIsMailto email && sha1 (String.ofList (email.toList.filter (fun c => !c.isWhitespace))) == sha

/-- The agent descriptions of a document (values of `creator` and `generator`, at any depth) whose `email`
does not use the `mailto:` scheme. The text has no RFC 2119 keyword here; reported at SHOULD level. -/
def emailIssues (j : Json) : List Issue :=
  (allObjs 12 j).flatMap (fun o =>
    ((o.vals "creator") ++ (o.vals "generator")).flatMap (fun a =>
      (a.strs "email").flatMap (fun e => if emailIsMailto e then [] else [issue .should "3.3.2" .agent "email:not-mailto"])))

/-- Example 12's `email_sha1` value is a 40-digit hexadecimal text; an email without `mailto:` is
reported; with a stand-in for SHA-1 (the identity), the hash is taken over the whole IRI with its
prefix and without white space. -/
theorem email_checks :
    ((ex12.vals "creator").flatMap (fun c => c.strs "email_sha1")).map isSha1Text = [true] ∧
    emailIssues (anno [("creator", .obj [("id", jstr "http://example.org/u1"), ("email", jstr "a@example.org")])]) =
      [⟨.should, "3.3.2", "Agent", "email:not-mailto"⟩] ∧
    emailIssues neg_emailLiteral = [] ∧
    emailSha1Matches id "mailto:a@example.org " "mailto:a@example.org" = true ∧
    emailSha1Matches id "a@example.org" "a@example.org" = false := by decide +kernel

/-! ### Model 3.3.7: assigning a canonical IRI -/

/-- Model 3.3.7: "If this property is set, then systems MUST NOT change or delete it. Systems SHOULD
NOT assign a canonical IRI without prior agreement if one is not present". A change from `old` to `new`
canonical IRIs: the MUST is `canonicalPreserved`; the SHOULD NOT fails when none was present, one is
added, and there is no prior agreement (`agreed`, an argument). -/
def canonicalAssignIssues (old new : List String) (agreed : Bool) : List Issue :=
  (if canonicalPreserved old new then [] else [issue .must "3.3.7" .annotation "canonical:changed-or-deleted"]) ++
  (if old.isEmpty && !new.isEmpty && !agreed then [issue .should "3.3.7" .annotation "canonical:assigned-without-agreement"] else [])

theorem canonical_assignment :
    canonicalAssignIssues [] ["urn:uuid:1"] false = [⟨.should, "3.3.7", "Annotation", "canonical:assigned-without-agreement"⟩] ∧
    canonicalAssignIssues [] ["urn:uuid:1"] true = [] ∧
    canonicalAssignIssues ["urn:uuid:1"] [] true = [⟨.must, "3.3.7", "Annotation", "canonical:changed-or-deleted"⟩] := by
  decide +kernel

/-! ### Model 4: Specific Resources and Specifiers embedded -/

/-- Keys whose values are Specifiers (Model 4.2 selectors and their refinements, 4.3 states, 4.4 styles).
The model does not define "Specifier"; this reading is Observation 30. -/
def specifierKeys : List String := ["selector", "state", "refinedBy", "startSelector", "endSelector", "stylesheet"]

/-- Model 4: "Specific Resources and Specifiers MAY be External Web Resources with their own IRIs ...
however it is RECOMMENDED that they be included in the Annotation's representation". A Specifier is
not included when the document gives only its IRI (a string, or an object with nothing but `id`).
JSON check only; a Specific Resource given only by its IRI cannot be recognised as one in the JSON. -/
def specifierEmbeddingIssues (j : Json) : List Issue :=
  (allObjs 12 j).flatMap (fun o => specifierKeys.flatMap (fun k =>
    (o.vals k).filterMap (fun v => if jsonView.bare v then some (issue .should "4" .specific ("not-embedded:" ++ k)) else none)))

/-- The examples (by number) whose Specifiers are not embedded, read from the text: 19 (two selectors
by IRI), 30 (a state with only an `id`), 34 (the stylesheet by IRI), 36 (a selector by IRI). -/
theorem specifier_embedding_examples :
    ((enumFrom' 1 modelExamples).filter (fun p => !(specifierEmbeddingIssues p.2).isEmpty)).map (·.1) = [19, 30, 34, 36] := by
  decide +kernel

/-! ### Model 4.2.1: FragmentSelector and IRIs with fragments -/

/-- Model 4.2.1: "It is RECOMMENDED to use FragmentSelector ... rather than using the IRI with a fragment
directly": bodies and targets identified by an IRI with a fragment component. -/
def fragmentIriIssues (a : Json) : List Issue :=
  ((a.vals "body") ++ (a.vals "target")).flatMap (fun v =>
    (jsonView.ids v).flatMap (fun i => if (splitFragment i).2.isSome then [issue .should "4.2.1" .ext "IRI-with-fragment"] else []))

/-- "Consuming applications SHOULD be aware of both": the Specific Resource with a FragmentSelector
that an IRI with a fragment stands for. -/
def specificOfFragmentIri (iri : String) (conformsTo : Option String) : Option Json :=
  match splitFragment iri with
  | (src, some frag) =>
    some (.obj [("type", .str "SpecificResource"), ("source", .str src),
      ("selector", .obj ([("type", .str "FragmentSelector"), ("value", .str frag)] ++
        (match conformsTo with | some c => [("conformsTo", .str c)] | none => [])))])
  | _ => none

/-- The IRI with a fragment that a Specific Resource with exactly one FragmentSelector stands for
(the Note of 4.2.1: "concatenating the source, a #, and the value"). -/
def fragmentIriOfSpecific (j : Json) : Option String :=
  match j.strs "source", j.vals "selector" with
  | [src], [sel] =>
    if sel.strs "type" == ["FragmentSelector"] then
      (match sel.strs "value" with | [v] => some (fragmentIri src v) | _ => none)
    else none
  | _, _ => none

/-- Only Example 4 (the model's example of 3.2.3) uses an IRI with a fragment for a body or target. Its IRI
converts to a Specific Resource and back; the converted annotation violates no MUST clause; Example 20's
body (a Specific Resource with a FragmentSelector) stands for `http://example.org/video1#t=30,60`. -/
theorem fragment_forms :
    ((enumFrom' 1 modelExamples).filter (fun p => !(fragmentIriIssues p.2).isEmpty)).map (·.1) = [4] ∧
    ((specificOfFragmentIri "http://example.com/image1#xywh=100,100,300,300" none).bind fragmentIriOfSpecific) =
      some "http://example.com/image1#xywh=100,100,300,300" ∧
    (match specificOfFragmentIri "http://example.com/image1#xywh=100,100,300,300" (some "http://www.w3.org/TR/media-frags/") with
     | some t => validJson PT' (annoTarget t) | none => false) = true ∧
    ((ex20.vals "body").filterMap fragmentIriOfSpecific) = ["http://example.org/video1#t=30,60"] := by decide +kernel

/-! ### Model 4.2, 4.2.1, 4.2.4 to 4.2.9: selection on text -/

/-- RFC 5147 `char=` fragments (the fragment specification the table of 4.2.1 gives for plain text):
`char=a,b`, `char=a,` (to the end), `char=,b` (from the start), `char=a` (a position, an empty
segment). Integrity checks (`;length=`, `;md5=`) and the `line=` scheme are not supported (modelling
note). Returns the start and, if given, the end. -/
def parseCharFragment (v : String) : Option (Nat × Option Nat) :=
  match v.toList with
  | 'c' :: 'h' :: 'a' :: 'r' :: '=' :: rest =>
    match takeDigits rest with
    | (a, na, []) => if na > 0 then some (a, some a) else none
    | (a, _, ',' :: r2) =>
      match takeDigits r2 with
      | (b, nb, []) => if nb > 0 then some (a, some b) else some (a, none)
      | _ => none
    | _ => none
  | _ => none

/-- Selectors that apply to text. A text is a list of characters, which stand for Unicode code points
(4.2.4: "in terms of unicode code points"); normalization and grapheme clusters are not modelled. -/
inductive TextSel where
  /-- 4.2.5 TextPositionSelector: start, end. -/
  | position (start stop : Nat)
  /-- 4.2.4 TextQuoteSelector: exact, prefix, suffix (empty prefix/suffix when absent). -/
  | quote (exact pre suf : String)
  /-- 4.2.1 FragmentSelector conforming to RFC 5147. -/
  | charFragment (value : String)
  /-- 4.2.8 RangeSelector: start selector, end selector. -/
  | range (startSel endSel : TextSel)
  /-- 4.2.9 Refinement: the second selector applied to the result of the first. -/
  | refined (base refinement : TextSel)

/-- The segment `[s, e)` of a text. -/
def segmentOf (doc : List Char) (x : Nat × Nat) : List Char := textPositionSelect doc x.1 x.2

/-- The segments (start, end) a selector selects in a text. A position or fragment outside the text
selects nothing (the model does not say; modelling choice). 4.2.4: all matches of a quote. 4.2.8:
"everything from the beginning of the starting selector through to the beginning of the ending selector,
but not including it", for every start match and every end match that does not begin before it.
4.2.9: "the more specific selector that SHOULD be applied to the results of the first". -/
def TextSel.eval : TextSel → List Char → List (Nat × Nat)
  | .position s e, doc => if s ≤ e && e ≤ doc.length then [(s, e)] else []
  | .quote ex pre suf, doc =>
    (textQuoteMatches doc ex.toList pre.toList suf.toList).map (fun i => (i, i + ex.toList.length))
  | .charFragment v, doc =>
    match parseCharFragment v with
    | some (s, e) => let e' := e.getD doc.length; if s ≤ e' && e' ≤ doc.length then [(s, e')] else []
    | none => []
  | .range a b, doc =>
    (a.eval doc).flatMap (fun x => ((b.eval doc).filter (fun y => x.1 ≤ y.1)).map (fun y => (x.1, y.1)))
  | .refined a r, doc =>
    (a.eval doc).flatMap (fun x => (r.eval (segmentOf doc x)).map (fun y => (x.1 + y.1, x.1 + y.2)))

/-- Model 4.2: "Multiple Selectors SHOULD select the same content"; 4.2.9: several `refinedBy` values
"are considered to be alternatives that will result in the same selection". -/
def selectorsAgree (doc : List Char) : List TextSel → Bool
  | [] => true
  | s :: ss => ss.all (fun t => t.eval doc == s.eval doc)

/-- 4.2.9: the alternatives of a refinement. -/
def refinedAlternatives (base : TextSel) (alts : List TextSel) : List TextSel := alts.map (TextSel.refined base)

/-- Model 4.2: "Consuming user agents MUST pick one of the described segments, if they are different":
the first selection satisfying the agent's preference `pref`, else the first (as for Choice). -/
def pickSelection (pref : List (Nat × Nat) → Bool) (doc : List Char) (sels : List TextSel) : Option (List (Nat × Nat)) :=
  choose pref (sels.map (·.eval doc))

/-- The text of Model 4.2.5: "abcdefghijklmnopqrstuvwxyz". -/
def alphabet : List Char := "abcdefghijklmnopqrstuvwxyz".toList

/-- A plain-text document for Model Example 29: ten characters, then the paragraph
"text before the Selected Text and text after it" (characters 10 to 57). -/
def doc29 : List Char := ("0123456789" ++ "text before the Selected Text and text after it").toList

/-- Checks from the text: 4.2.5 (start 4, end 7 selects "efg") and 4.2.4 select the same segment, so they
agree (4.2); a RFC 5147 fragment selects the same; 4.2.8 runs from the start of the start match to the
start of the end match; Example 29 (a paragraph, refined by the quote of Example 29, prefix
"text before the ", suffix " and text after it") selects "Selected Text" at characters 26 to 39, as does
the alternative refinement by position 16 to 29 inside the paragraph; a selector outside the text
selects nothing; picking falls back to the first selection. -/
theorem text_selection :
    (TextSel.position 4 7).eval alphabet = [(4, 7)] ∧
    (TextSel.quote "efg" "abcd" "hijk").eval alphabet = [(4, 7)] ∧
    (TextSel.charFragment "char=4,7").eval alphabet = [(4, 7)] ∧
    selectorsAgree alphabet [.position 4 7, .quote "efg" "abcd" "hijk", .charFragment "char=4,7"] = true ∧
    selectorsAgree alphabet [.position 0 3, .quote "efg" "" ""] = false ∧
    (TextSel.range (.quote "c" "" "") (.quote "f" "" "")).eval alphabet = [(2, 5)] ∧
    ((TextSel.range (.quote "c" "" "") (.quote "f" "" "")).eval alphabet).map (segmentOf alphabet) = ["cde".toList] ∧
    (TextSel.refined (.charFragment "char=10,57") (.quote "Selected Text" "text before the " " and text after it")).eval doc29 = [(26, 39)] ∧
    ((TextSel.refined (.charFragment "char=10,57") (.quote "Selected Text" "text before the " " and text after it")).eval doc29).map (segmentOf doc29) =
      ["Selected Text".toList] ∧
    selectorsAgree doc29 (refinedAlternatives (.charFragment "char=10,57")
      [.quote "Selected Text" "text before the " " and text after it", .position 16 29]) = true ∧
    (TextSel.position 20 30).eval alphabet = [] ∧
    (TextSel.charFragment "char=,3").eval alphabet = [(0, 3)] ∧ (TextSel.charFragment "char=24,").eval alphabet = [(24, 26)] ∧
    (TextSel.charFragment "line=1,2").eval alphabet = [] ∧
    pickSelection (fun _ => false) alphabet [.position 0 3, .position 4 7] = some [(0, 3)] ∧
    pickSelection (fun s => s == [(4, 7)]) alphabet [.position 0 3, .position 4 7] = some [(4, 7)] := by decide +kernel

/-! ### Model 4.3: picking a representation, then selecting -/

/-- Model 4.3: "Multiple States SHOULD describe the same representation ... Consuming user agents MUST
pick one of the described representations, if they are different. States MUST be processed before
processing Selector or Style information." Retrieval of a representation from a State is a parameter
(`retrieve`, e.g. Memento for a TimeState, an HTTP request for an HttpRequestState); the agent picks by
`pref`, else the first; the selector is then applied to the chosen representation. -/
def processSpecificResource {St : Type} (retrieve : St → Option (List Char)) (pref : List Char → Bool)
    (current : List Char) (states : List St) (sel : TextSel) : List (Nat × Nat) :=
  let reps := states.filterMap retrieve
  sel.eval ((choose pref reps).getD current)

/-- A page changed after it was annotated: with a State that retrieves the old version, the quote is found
in the old version; without a State the current version is used and the quote is not found. -/
theorem state_before_selector :
    processSpecificResource (fun (s : String) => if s == "2015-07-20T13:30:00Z" then some "old efg".toList else none)
      (fun _ => false) "new text".toList ["2015-07-20T13:30:00Z"] (.quote "efg" "" "") = [(4, 7)] ∧
    processSpecificResource (fun (_ : String) => (none : Option (List Char)))
      (fun _ => false) "new text".toList [] (.quote "efg" "" "") = [] := by decide +kernel

/-! ### Model 4.2.5 Note: a State with a TextPositionSelector -/

/-- Model 4.2.5 Note: a Text Position Selector "is very brittle with regards to changes to the resource
... and thus it is RECOMMENDED that a State be additionally used". Reported for Specific Resources (objects
with `source`) that use a TextPositionSelector, at any depth of their selectors, and have no `state`. -/
def textPositionStateIssues (j : Json) : List Issue :=
  (allObjs 12 j).flatMap (fun o =>
    if o.hasKey "source" && (o.vals "state").isEmpty &&
       ((o.vals "selector").flatMap (allObjs 8)).any (fun s => (s.strs "type").contains "TextPositionSelector")
    then [issue .should "4.2.5" .specific "TextPositionSelector-without-State"] else [])

/-- Read from the text: Examples 24 and 41 use a TextPositionSelector; Example 41 also has states,
Example 24 does not. -/
theorem text_position_state_examples :
    ((enumFrom' 1 modelExamples).filter (fun p => !(textPositionStateIssues p.2).isEmpty)).map (·.1) = [24] := by
  decide +kernel

/-! ### Model 4.2.7 Note: SVG content -/

/-- The rest of a character list after the first occurrence of `pat`. -/
def dropThrough (pat : List Char) : List Char → Option (List Char)
  | [] => if pat.isEmpty then some [] else none
  | l@(_ :: r) => if pat.isPrefixOf l then some (l.drop pat.length) else dropThrough pat r

/-- Model 4.2.7 Note: "It is NOT RECOMMENDED to include style information within the SVG element, nor
Javascript, animation, text or other non-shape oriented information." Recognising such content needs
an SVG parser: the parameter `nonShape` says whether an SVG text has any. -/
def svgContentIssues (nonShape : String → Bool) (j : Json) : List Issue :=
  (allObjs 12 j).flatMap (fun o =>
    if (o.strs "type").contains "SvgSelector" then
      (o.strs "value").flatMap (fun v => if nonShape v then [issue .should "4.2.7" .svgSel "value:non-shape-content"] else [])
    else [])

/-- With a stand-in that looks for a `<script` or `style=` text, Example 27's elided SVG is not flagged. -/
theorem svg_content_example :
    svgContentIssues (fun v => (dropThrough "<script".toList v.toList).isSome || (dropThrough "style=".toList v.toList).isSome) ex27 = [] ∧
    svgContentIssues (fun v => (dropThrough "<script".toList v.toList).isSome) (sel (.obj [("type", jstr "SvgSelector"), ("value", jstr "<svg><script>x</script></svg>")])) =
      [⟨.should, "4.2.7", "SvgSelector", "value:non-shape-content"⟩] := by decide +kernel

/-! ### Model 5.1: traversal discovers all annotations -/

/-- A store holds a well-linked sequence of pages: each page is stored under its IRI, its `next` is the
IRI of the following page, and the last page has no `next`. -/
def Chain (store : PageStore) : List (String × PageData) → Prop
  | [] => True
  | [(p, d)] => store p = some d ∧ d.next = none
  | (p, d) :: (q, e) :: rest => store p = some d ∧ d.next = some q ∧ Chain store ((q, e) :: rest)

/-- The IRI of the first page. -/
def firstIri : List (String × PageData) → Option String
  | [] => none
  | (p, _) :: _ => some p

/-- Model 5.1: "By starting with the first Annotation in the first Page, and traversing the Pages to the
last Annotation of the last Page, all Annotations in the Collection will have been discovered." Proved
for every well-linked store, with enough fuel (one step per page): `traverse` returns the items of all
pages, in order. -/
theorem traverse_chain (store : PageStore) :
    ∀ (ps : List (String × PageData)) (f : Nat), Chain store ps → ps.length ≤ f →
      traverse store f (firstIri ps) = ps.flatMap (fun x => x.2.items)
  | [], f, _, _ => by cases f <;> rfl
  | [(p, d)], f, h, hl => by
    obtain ⟨h1, h2⟩ := h
    cases f with
    | zero => simp at hl
    | succ f => cases f <;> simp [firstIri, traverse, h1, h2]
  | (p, d) :: (q, e) :: rest, f, h, hl => by
    obtain ⟨h1, h2, h3⟩ := h
    cases f with
    | zero => simp at hl
    | succ f =>
      have ih := traverse_chain store ((q, e) :: rest) f h3 (by simp at hl ⊢; omega)
      simp only [firstIri] at ih ⊢
      simp only [traverse, h1, h2, ih, List.flatMap_cons]

/-! ### Appendix A and Range Selectors -/

/-- Appendix A has no column for RangeSelector (Observation 20). The review (NAP-20) reads the table as
applying to a Range Selector through its start and end selectors: the combination is ✔︎ when both are,
✘ when either is, and ? otherwise. -/
def rangeTableEntry (media : String) (s e : SelCol) : Option Rel :=
  match tableEntry tableA media s, tableEntry tableA media e with
  | some .yes, some .yes => some .yes
  | some .no, _ => some .no
  | _, some .no => some .no
  | some _, some _ => some .maybe
  | _, _ => none

/-- Example 28 (two XPath selectors on an HTML page) is a ✔︎ combination; XPath ranges on plain text are ✘. -/
theorem range_table :
    rangeTableEntry "HTML (text/html)" .xpath .xpath = some .yes ∧
    rangeTableEntry "Plain Text (text/plain)" .xpath .xpath = some .no ∧
    rangeTableEntry "Image, other than SVG" .fragment .dataPosition = some .maybe := by decide +kernel

/-! ### Vocabulary 2.3, Examples 63 and 64: `Prefer` headers -/

/-- Split a character list at spaces (empty pieces dropped). -/
def splitSpaces (cs : List Char) : List String :=
  (cs.foldr (fun c acc => if c == ' ' then [] :: acc else match acc with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]) [[]]).filter (fun w => !w.isEmpty) |>.map String.ofList

/-- The preference IRIs of a `Prefer` request header `return=representation;include="IRI IRI ..."`
(RFC 7240 with the LDP `include` parameter, only this form). -/
def preferIncludes (header : String) : List String :=
  match dropThrough "include=\"".toList header.toList with
  | some rest => splitSpaces (rest.takeWhile (· != '"'))
  | none => []

/-- The `Prefer` lines of Vocabulary Examples 63 and 64, as printed. -/
def vocabPreferExamples : List (String × String) := [
  ("oa:PreferContainedDescriptions", "Prefer: return=representation;include=\"http://www.w3.org/ns/ldp#PreferContainedDescriptions\""),
  ("oa:PreferContainedIRIs", "Prefer: return=representation;include=\"http://www.w3.org/ns/ldp#PreferContainedIRIs\"")]

/-- The `Prefer` lines of the Web Annotation Protocol (W3C Recommendation, 23 February 2017, Section 5.1),
as printed there, for comparison. -/
def protocolPreferExamples : List String := [
  "Prefer: return=representation;include=\"http://www.w3.org/ns/ldp#PreferMinimalContainer http://www.w3.org/ns/oa#PreferContainedIRIs\"",
  "Prefer: return=representation;include=\"http://www.w3.org/ns/oa#PreferContainedIRIs\"",
  "Prefer: return=representation;include=\"http://www.w3.org/ns/oa#PreferContainedDescriptions\""]

/-- Observation 29: the examples of the vocabulary entries `oa:PreferContainedDescriptions` and
`oa:PreferContainedIRIs` request IRIs in the `ldp:` namespace, which are not the IRIs of the entries
(`http://www.w3.org/ns/oa#...`, the IRI lines and the ontology); the Protocol uses the `oa:` IRIs. -/
theorem prefer_examples :
    vocabPreferExamples.map (fun p => preferIncludes p.2) =
      [["http://www.w3.org/ns/ldp#PreferContainedDescriptions"], ["http://www.w3.org/ns/ldp#PreferContainedIRIs"]] ∧
    vocabPreferExamples.all (fun p => (preferIncludes p.2).contains (expandIri p.1)) = false ∧
    vocabPreferExamples.all (fun p => ontoTerms.contains p.1) = true ∧
    protocolPreferExamples.map preferIncludes =
      [["http://www.w3.org/ns/ldp#PreferMinimalContainer", "http://www.w3.org/ns/oa#PreferContainedIRIs"],
       ["http://www.w3.org/ns/oa#PreferContainedIRIs"], ["http://www.w3.org/ns/oa#PreferContainedDescriptions"]] := by
  decide +kernel

/-! ### Vocabulary 4: extensions -/

/-- Vocabulary 4: "The context SHOULD be associated with the resource that most closely encapsulates the
extension properties." Reported for objects with keys the Web Annotation context does not know (keys
that `droppedKeys` drops) and without an `@context` of their own. -/
def extensionPlacementIssues (j : Json) : List Issue :=
  (allObjs 12 j).flatMap (fun o =>
    if !(droppedKeys o).isEmpty && !o.hasKey "@context" then [⟨.should, "V4", "Resource", "extension-context-not-on-resource"⟩] else [])

/-- Vocabulary 4 Note: "the current JSON-LD specification does not allow arrays to contain other arrays
directly. ... extensions SHOULD avoid the use of this pattern." -/
def hasNestedArray : Nat → Json → Bool
  | 0, _ => false
  | n + 1, .arr xs => xs.any (fun x => match x with | .arr _ => true | _ => false) || xs.any (hasNestedArray n)
  | n + 1, .obj kvs => kvs.any (fun kv => hasNestedArray n kv.2)
  | _ + 1, _ => false

/-- Vocabulary Example 103. -/
def vex103 : Json := .obj [cx, ("id", jstr "http://example.org/anno89"), ("type", jstr "Annotation"),
  ("skos:prefLabel", jstr "Picture Annotation"),
  ("body", .obj [("type", jstr "TextualBody"), ("value", jstr "I love this picture!")]),
  ("target", .obj [("id", jstr "http://example.com/images/picture1"), ("type", jstr "Image")])]

/-- Vocabulary Example 104 (an extension context on the target). -/
def vex104 : Json := .obj [cx, ("id", jstr "http://example.org/anno90"), ("type", jstr "Annotation"),
  ("skos:prefLabel", jstr "Picture Annotation"),
  ("body", .obj [("type", jstr "TextualBody"), ("value", jstr "I love this picture!")]),
  ("target", .obj [("@context", jstr "http://example.org/images/ns/extension.jsonld"),
    ("id", jstr "http://example.com/images/picture1"), ("type", jstr "Image"), ("height", .num 768), ("width", .num 1024)])]

/-- Vocabulary Example 105 (a new selector class with its own context). -/
def vex105 : Json := .obj [cx, ("id", jstr "http://example.org/anno91"), ("type", jstr "Annotation"),
  ("skos:prefLabel", jstr "3d Annotation"),
  ("body", .obj [("type", jstr "TextualBody"), ("value", jstr "I love this part of the model!")]),
  ("target", .obj [("source", jstr "http://example.org/models/robot.3d"),
    ("selector", .obj [("@context", jstr "http://example.org/3d/ns/extension.jsonld"), ("type", jstr "ThreeDSelector"),
      ("x", .num 1035), ("y", .num 245), ("z", .num 782), ("w", .num 120), ("h", .num 180), ("d", .num 90)])])]

/-- Example 104 with the extension context moved away from the target. -/
def vex104moved : Json := .obj [("@context", .arr [jstr "http://www.w3.org/ns/anno.jsonld", jstr "http://example.org/images/ns/extension.jsonld"]),
  ("id", jstr "http://example.org/anno90"), ("type", jstr "Annotation"),
  ("body", .obj [("type", jstr "TextualBody"), ("value", jstr "I love this picture!")]),
  ("target", .obj [("id", jstr "http://example.com/images/picture1"), ("type", jstr "Image"), ("height", .num 768), ("width", .num 1024)])]

/-- The three extension examples of Vocabulary 4 violate no MUST clause of the model and place their
contexts as recommended; moving the context of Example 104 to the annotation is reported; no example of
the model nests arrays, a document that does is found. -/
theorem extension_examples :
    [vex103, vex104, vex105].all (fun j => validJson PT' j) = true ∧
    [vex103, vex104, vex105].all (fun j => (extensionPlacementIssues j).isEmpty) = true ∧
    extensionPlacementIssues vex104moved = [⟨.should, "V4", "Resource", "extension-context-not-on-resource"⟩] ∧
    modelExamples.all (fun j => !hasNestedArray 16 j) = true ∧
    hasNestedArray 16 (anno [("ex:matrix", .arr [.arr [.num 1, .num 2], .arr [.num 3, .num 4]])]) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
