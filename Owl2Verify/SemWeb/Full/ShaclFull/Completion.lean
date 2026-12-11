import Owl2Verify.SemWeb.Full.ShaclFull.ShaclShacl
import Owl2Verify.SemWeb.Full.ShaclFull.ExamplesSparql

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Completion

  Completion pass (December 2026).  Items that the first translation left simplified or
  omitted, now translated, each with checks:

  * 1.1 "Language tags are defined as in [BCP47]": the well-formedness grammar of RFC 5646
    Sec. 2.1 (BCP 47), transcribed from the RFC text, with the RFC's Appendix A examples.
  * 2.1.5 / 2.3.2.1 / 3.6.2.7 / 6.2.2 "should not have more than one value ... with the same
    language tag": a check that lists the offending subjects.
  * 2.3.2 non-validating property shape characteristics: the vocabulary, and a check that a
    processor ignores them on the document's form example.
  * 3.6 "MAY support optional arguments that make it possible to limit the number of returned
    results": `validateLimited`, with a lemma that conformance is unchanged.
  * 6.2.2 label templates: rendering of {?varName} / {$varName} with the parameter values.
  * A sample of the official W3C SHACL test suite (data-shapes-test-suite, tests/core),
    transcribed by hand.
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull.Examples

open Owl2Verify.SemWeb.Full.ShaclFull

/-! ## 1.1 / RFC 5646 Sec. 2.1: well-formed language tags -/

/-- RFC 5646 ALPHA (RFC 5234: %x41-5A / %x61-7A). -/
def isAlphaC (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')
/-- RFC 5234 DIGIT. -/
def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'
/-- RFC 5646 "alphanum = (ALPHA / DIGIT)". -/
def isAlphanumC (c : Char) : Bool := isAlphaC c || isDigitC c

/-- `lo*hi` repetitions of a character class, as one subtag. -/
def subtagOf (ok : Char → Bool) (lo hi : Nat) (s : String) : Bool :=
  decide (lo ≤ s.length) && decide (s.length ≤ hi) && s.toList.all ok

/-- Subtag recognisers of the ABNF (a subtag is a maximal run between "-"). -/
def alphaN (lo hi : Nat) : String → Bool := subtagOf isAlphaC lo hi
def alnumN (lo hi : Nat) : String → Bool := subtagOf isAlphanumC lo hi
def digitN (lo hi : Nat) : String → Bool := subtagOf isDigitC lo hi

/-- A matcher over a list of subtags returns every possible rest (ABNF alternatives and
    repetitions are nondeterministic). -/
abbrev M := List String → List (List String)

/-- One subtag satisfying `ok`. -/
def one (ok : String → Bool) : M
  | t :: rest => if ok t then [rest] else []
  | [] => []

def seqM (f g : M) : M := fun xs => (f xs).flatMap g
def altM (f g : M) : M := fun xs => f xs ++ g xs
def optM (f : M) : M := fun xs => xs :: f xs

/-- `*f` for a matcher that consumes at least one subtag; the fuel is the number of
    subtags (each round consumes one or more). -/
def starAux (f : M) : Nat → M
  | 0 => fun xs => [xs]
  | n + 1 => fun xs => xs :: (f xs).flatMap (starAux f n)
def starM (f : M) : M := fun xs => starAux f xs.length xs

/-- `extlang = 3ALPHA *2("-" 3ALPHA)` -/
def extlangM : M :=
  seqM (one (alphaN 3 3)) (seqM (optM (one (alphaN 3 3))) (optM (one (alphaN 3 3))))
    |> fun f xs => dedup' (f xs)
where dedup' (l : List (List String)) : List (List String) := l.foldr (fun x acc => if acc.contains x then acc else x :: acc) []

/-- `language = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA` -/
def languageM : M :=
  altM (seqM (one (alphaN 2 3)) (optM extlangM)) (altM (one (alphaN 4 4)) (one (alphaN 5 8)))

/-- `script = 4ALPHA` -/
def scriptM : M := one (alphaN 4 4)
/-- `region = 2ALPHA / 3DIGIT` -/
def regionM : M := one (fun s => alphaN 2 2 s || digitN 3 3 s)
/-- `variant = 5*8alphanum / (DIGIT 3alphanum)` -/
def variantM : M := one (fun s => alnumN 5 8 s ||
  (s.length = 4 && (match s.toList with | c :: _ => isDigitC c | [] => false) && s.toList.all isAlphanumC))
/-- `singleton = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A` (every alphanumeric except
    "x" / "X"). -/
def isSingleton (s : String) : Bool :=
  match s.toList with
  | [c] => isAlphanumC c && c ≠ 'x' && c ≠ 'X'
  | _ => false
/-- `extension = singleton 1*("-" (2*8alphanum))` -/
def extensionM : M := seqM (one isSingleton) (seqM (one (alnumN 2 8)) (starM (one (alnumN 2 8))))
/-- `privateuse = "x" 1*("-" (1*8alphanum))` (ABNF strings are case-insensitive, RFC 5234
    Sec. 2.3). -/
def privateuseM : M :=
  seqM (one (fun s => s = "x" || s = "X")) (seqM (one (alnumN 1 8)) (starM (one (alnumN 1 8))))

/-- `langtag = language ["-" script] ["-" region] *("-" variant) *("-" extension)
    ["-" privateuse]` -/
def langtagM : M :=
  seqM languageM (seqM (optM scriptM) (seqM (optM regionM) (seqM (starM variantM)
    (seqM (starM extensionM) (optM privateuseM)))))

/-- RFC 5646 `irregular` and `regular` grandfathered tags (verbatim list). -/
def grandfathered : List String :=
  [ "en-GB-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux",
    "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-BE-FR", "sgn-BE-NL",
    "sgn-CH-DE", "art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka",
    "zh-min", "zh-min-nan", "zh-xiang" ]

/-- ASCII lower case (RFC 5646 2.1.1: tags are case-insensitive). -/
def asciiLower (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- Split a character list at "-" (structural, so the kernel can run it). -/
def splitDash : List Char → List (List Char)
  | [] => [[]]
  | '-' :: rest => [] :: splitDash rest
  | c :: rest => match splitDash rest with
    | w :: ws => (c :: w) :: ws
    | [] => [[c]]

/-- Split at "-" (empty subtags kept, so "en--US" and "en-" are rejected). -/
def subtags (s : String) : List String := (splitDash s.toList).map String.ofList

/-- RFC 5646 2.1 `Language-Tag = langtag / privateuse / grandfathered`; a tag is
    well-formed (2.2.9) iff it matches this production.  A match must consume every
    subtag. -/
def wellFormedLangTag (s : String) : Bool :=
  (langtagM (subtags s)).any List.isEmpty || (privateuseM (subtags s)).any List.isEmpty ||
  grandfathered.any (fun g => asciiLower g = asciiLower s)

/-- RDF 1.1: a language-tagged literal has a well-formed BCP 47 tag; the check over a graph
    lists the literals of the graph whose (non-empty) tag is not well-formed. -/
def illFormedLangLiterals (G : Graph) : List Term :=
  (nodes G).filter (fun t => match t with
    | .lit l => l.lang ≠ "" && !wellFormedLangTag l.lang
    | _ => false)

/-- RFC 5646 Appendix A: every example tag is well-formed, the "Some Invalid Tags"
    "de-419-DE" and "a-DE" are not.  ("ar-a-aaa-b-bbb-a-ccc", listed there as invalid, is
    well-formed: it breaks the validity rule on repeated singletons of 2.2.9, not the
    grammar.) -/
theorem ex_langtags :
    ([ "de", "fr", "ja", "i-enochian", "zh-Hant", "zh-Hans", "sr-Cyrl", "sr-Latn",
       "zh-cmn-Hans-CN", "cmn-Hans-CN", "zh-yue-HK", "yue-HK", "zh-Hans-CN", "sr-Latn-RS",
       "sl-rozaj", "sl-rozaj-biske", "sl-nedis", "de-CH-1901", "sl-IT-nedis",
       "hy-Latn-IT-arevela", "de-DE", "en-US", "es-419", "de-CH-x-phonebk",
       "az-Arab-x-AZE-derbend", "x-whatever", "qaa-Qaaa-QM-x-southern", "de-Qaaa", "sr-Latn-QM",
       "sr-Qaaa-RS", "en-US-u-islamcal", "zh-CN-a-myext-x-private", "en-a-myext-b-another"
     ].all wellFormedLangTag) = true ∧
    wellFormedLangTag "de-419-DE" = false ∧ wellFormedLangTag "a-DE" = false ∧
    wellFormedLangTag "ar-a-aaa-b-bbb-a-ccc" = true ∧
    wellFormedLangTag "en--US" = false ∧ wellFormedLangTag "" = false := by decide +kernel

/-- The language tags used in the document's examples (2.1.4 "en", "de"; 2.3.2 "en-US";
    4.4.4 "en", "en-US", "fr", "de"; 6.1 "de") are well-formed. -/
theorem ex_doc_langtags :
    (["en", "de", "en-US", "fr"].all wellFormedLangTag) = true ∧
    illFormedLangLiterals sevShapes = [] := by decide +kernel

/-! ## "should not have more than one value ... with the same language tag" -/

/-- Subjects among `xs` with two distinct values of `p` in `G` that carry the same non-empty
    language tag.  Used for:
    * 2.1.5 "A shape should not have more than one value for sh:message with the same
      language tag";
    * 2.3.2.1 sh:name / sh:description "should only have one value per language tag";
    * 3.6.2.7 sh:resultMessage "there should not be two values with the same language tag";
    * 6.2.2 label templates "should not have the same language tags".
    These are SHOULD statements, not syntax rules (none is in Appendix B), so the check is a
    lint, not part of `wellFormed`.  Plain xsd:string values have no language tag and are
    not counted (Observation O21). -/
def sameLangClashes (G : Graph) (xs : List Term) (p : Term) : List Term :=
  xs.filter (fun s =>
    let tags := (values G s p).filterMap (fun v => match v with
      | .lit l => if l.lang = "" then none else some l.lang
      | _ => none)
    decide ((dedup tags).length < tags.length))

/-- 2.1.5 for the shapes of a shapes graph. -/
def messageLangClashes (P : Params) (SG : Graph) : List Term :=
  sameLangClashes SG (shapesOf P.sparqlOn SG) (sh "message")

/-- 3.6.2.7 for a results graph. -/
def resultMessageLangClashes (RG : Graph) : List Term :=
  sameLangClashes RG (dedup ((RG.filter (fun t => t.p = sh "result")).map (·.o))) (sh "resultMessage")

/-- The results graph of a report has no sh:resultMessage clash (false on a failure). -/
def reportClashFree (SG : Graph) : Outcome ValidationReport → Bool
  | .ok r => (resultMessageLangClashes (reportGraph SG r)).isEmpty
  | .error _ => false

/-- The 2.1.4 example (messages "en" and "de") passes; a second "en" message is flagged; the
    results graph of the 2.1.4 example has no clash. -/
theorem ex_message_lang :
    messageLangClashes P0 sevShapes = [] ∧
    messageLangClashes P0 (sevShapes ++ [tr (b "b2") (sh "message") (langLit "Far too long" "en")]) = [b "b2"] ∧
    reportClashFree sevShapes (validate P0 sevData sevShapes) = true := by decide +kernel

/-! ## 2.3.2 Non-validating property shape characteristics (non-normative) -/

/-- 2.3.2 "this section covers properties that are ignored by SHACL processors": sh:name,
    sh:description (2.3.2.1), sh:order (2.3.2.2), sh:group (2.3.2.3), sh:defaultValue
    (2.3.2.4), and the class sh:PropertyGroup. -/
def nonValidatingProperties : List Term :=
  [sh "name", sh "description", sh "order", sh "group", sh "defaultValue"]

/-- The 2.3.2 form example (ex:PersonFormShape with sh:name, sh:description, sh:order,
    sh:group; the two sh:PropertyGroup nodes), with a node target added. -/
def formShapes : Graph :=
  let prop (id : String) (path name descr : String) (ord : Int) (grp : String) : Graph :=
    [ tr (ex "PersonFormShape") (sh "property") (b id), tr (b id) (sh "path") (ex path),
      tr (b id) (sh "name") (strLit name), tr (b id) (sh "description") (strLit descr),
      tr (b id) (sh "order") (intLit ord), tr (b id) (sh "group") (ex grp) ]
  [ a (ex "PersonFormShape") (sh "NodeShape"), tr (ex "PersonFormShape") (sh "targetNode") (ex "Alice") ] ++
  prop "f1" "firstName" "first name" "The person's given name(s)" 0 "NameGroup" ++
  prop "f2" "lastName" "last name" "The person's last name" 1 "NameGroup" ++
  prop "f3" "streetAddress" "street address" "The street address including number" 11 "AddressGroup" ++
  prop "f4" "locality" "locality" "The suburb, city or town of the address" 12 "AddressGroup" ++
  prop "f5" "postalCode" "postal code" "The postal code of the locality" 13 "AddressGroup" ++
  [ tr (b "f5") (sh "name") (langLit "zip code" "en-US"),
    a (ex "NameGroup") (sh "PropertyGroup"), tr (ex "NameGroup") (sh "order") (intLit 0),
    tr (ex "NameGroup") (rdfs "label") (strLit "Name"),
    a (ex "AddressGroup") (sh "PropertyGroup"), tr (ex "AddressGroup") (sh "order") (intLit 1),
    tr (ex "AddressGroup") (rdfs "label") (strLit "Address") ]

/-- The same shapes graph with every non-validating triple removed. -/
def stripNonValidating (G : Graph) : Graph :=
  G.filter (fun t => !(decide (t.p ∈ nonValidatingProperties)) && t.o ≠ sh "PropertyGroup")

/-- 2.3.2: the form example is well-formed, its sh:name values have one value per language
    tag (2.3.2.1), and the non-validating triples do not change the report (with and without a
    sh:minCount constraint that makes results appear). -/
theorem ex_nonvalidating :
    wellFormed P0 formShapes = true ∧
    sameLangClashes formShapes [b "f1", b "f2", b "f3", b "f4", b "f5"] (sh "name") = [] ∧
    fullResults (validate P0 [tr (ex "Alice") (ex "firstName") (strLit "Alice")] formShapes) = some [] ∧
    fullResults (validate P0 [tr (ex "Alice") (ex "firstName") (strLit "Alice")] (stripNonValidating formShapes)) = some [] ∧
    fullResults (validate P0 [tr (ex "Alice") (ex "firstName") (strLit "Alice")]
        (formShapes ++ [tr (b "f2") (sh "minCount") (intLit 1)])) =
      fullResults (validate P0 [tr (ex "Alice") (ex "firstName") (strLit "Alice")]
        (stripNonValidating formShapes ++ [tr (b "f2") (sh "minCount") (intLit 1)])) ∧
    conformsOK (validate P0 [tr (ex "Alice") (ex "firstName") (strLit "Alice")]
        (formShapes ++ [tr (b "f2") (sh "minCount") (intLit 1)])) = false := by
  decide +kernel

/-! ## 3.6 Limiting the number of returned results -/

/-- 3.6 "SHACL-compliant processors MAY support optional arguments that make it possible to
    limit the number of returned results."  With `limit = some n` at most the first `n`
    results are returned; sh:conforms is that of the full validation (3.6.1.1 speaks of the
    results the validation produced, not of those returned). -/
def validateLimited (P : Params) (DG SG : Graph) (limit : Option Nat) (checkSyntax : Bool := true) :
    Outcome ValidationReport :=
  (validate P DG SG checkSyntax).map (fun r => match limit with
    | some n => { r with results := r.results.take n }
    | none => r)

/-- Limiting changes neither the outcome kind (report / failure) nor sh:conforms. -/
theorem validateLimited_conforms (P : Params) (DG SG : Graph) (limit : Option Nat) (b : Bool) :
    (validateLimited P DG SG limit b).map (·.conforms) = (validate P DG SG b).map (·.conforms) := by
  unfold validateLimited
  cases validate P DG SG b with
  | error e => rfl
  | ok r => cases limit <;> rfl

/-- Without a limit the report is the full one. -/
theorem validateLimited_none (P : Params) (DG SG : Graph) (b : Bool) :
    validateLimited P DG SG none b = validate P DG SG b := by
  unfold validateLimited
  cases validate P DG SG b <;> rfl

/-- 1.4 example with a limit of 2: the first two of the four results, sh:conforms false. -/
theorem ex_limit :
    summary (validateLimited P0 ex14Data ex14Shapes (some 2)) = some
      [ (ex "Alice", sh "PatternConstraintComponent", some (strLit "987-65-432A")),
        (ex "Bob", sh "MaxCountConstraintComponent", none) ] ∧
    conformsOK (validateLimited P0 ex14Data ex14Shapes (some 0)) = false := by decide +kernel

/-! ## 6.2.2 Label templates -/

/-- 6.2.2 "Label templates can include the names of the parameters that are declared for the
    constraint component using the syntaxes {?varName} or {$varName}, where varName is the
    name of the parameter name.  At display time, these {?varName} and {$varName} blocks
    SHOULD be replaced with the actual parameter values."  For component `c` and a shape `s`
    that declares a constraint of `c`: each label template with every parameter name bound
    to the shape's (first) value of the parameter, rendered as in 5.3.2 (`fillTemplate`). -/
def renderLabels (SG : Graph) (c s : Term) : List Term :=
  let σ : Solution := (parameterDecls SG c).filterMap (fun d =>
    match parameterName SG d, declPath SG d with
    | some n, some p => ((values SG s p).head?).map (fun v => (n, v))
    | _, _ => none)
  (values SG c (sh "labelTemplate")).map (fillTemplate σ)

/-- 6.1 / 6.2.2: the label template "Values are literals with language \"{$lang}\"" of the
    document's component, for the property shape _:g of ex:LanguageExampleShape (ex:lang "de"). -/
theorem ex_label_template :
    renderLabels sgSel (ex "LanguageConstraintComponentUsingSELECT") (b "g") =
      [strLit "Values are literals with language \"de\""] := by decide +kernel

/-! ## A sample of the W3C SHACL test suite

  Transcribed by hand from https://github.com/w3c/data-shapes, branch gh-pages,
  `data-shapes-test-suite/tests/core/...` (downloaded 11 Dec 2026).  In every case the test
  file is both the data graph and the shapes graph (`sht:dataGraph <>`, `sht:shapesGraph
  <>`); the manifest triples (mf:, sht:, and the expected report) are left out of the graph.
  The expected results are those of the test's `mf:result`, compared as a multiset of
  (focus node, source constraint component, value); the order of results is not part of
  the expected report. -/

/-- Run a test whose data graph and shapes graph are the same graph. -/
def runTest (G : Graph) : Outcome ValidationReport := validate P0 G G

/-- core/node/class-001 -/
def tClass001 : Graph :=
  [ a (ex "John") (ex "MalePerson"),
    a (ex "MalePerson") (rdfs "Class"), tr (ex "MalePerson") (rdfs "subClassOf") (ex "Person"),
    a (ex "Person") (rdfs "Class"), tr (ex "Person") (rdfs "subClassOf") (rdfs "Resource"),
    a (ex "Quokki") (ex "Animal"), a (ex "Someone") (ex "Person"),
    a (ex "TestShape") (sh "NodeShape"), tr (ex "TestShape") (sh "class") (ex "Person") ] ++
  targets (ex "TestShape") [ex "John", ex "Quokki", ex "Someone", ex "Typeless"]

theorem suite_node_class_001 :
    resultsAre (runTest tClass001)
      [ (ex "Quokki", sh "ClassConstraintComponent", some (ex "Quokki")),
        (ex "Typeless", sh "ClassConstraintComponent", some (ex "Typeless")) ] = true := by decide +kernel

/-- core/property/minCount-001 -/
def tMinCount001 : Graph :=
  [ a (ex "InvalidPerson") (ex "Person"), tr (ex "InvalidPerson") (rdfs "label") (strLit "Invalid person"),
    a (ex "Person") (rdfs "Class"), tr (ex "Person") (rdfs "label") (strLit "Person"),
    tr (ex "Person") (rdfs "subClassOf") (rdfs "Resource"),
    a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "property") (ex "PersonShape-firstName"),
    tr (ex "PersonShape") (sh "targetClass") (ex "Person"), tr (ex "PersonShape") (sh "targetNode") (ex "ValidResource"),
    tr (ex "PersonShape-firstName") (sh "path") (ex "firstName"),
    tr (ex "PersonShape-firstName") (sh "datatype") (.iri (xsd "string")),
    tr (ex "PersonShape-firstName") (sh "minCount") (intLit 1),
    a (ex "ValidResource") (ex "Person"), tr (ex "ValidResource") (ex "firstName") (strLit "John"),
    tr (ex "ValidResource") (rdfs "label") (strLit "Valid resource") ]

theorem suite_property_minCount_001 :
    resultsAre (runTest tMinCount001) [ (ex "InvalidPerson", sh "MinCountConstraintComponent", none) ] = true := by
  decide +kernel

/-- core/path/path-sequence-001 -/
def tPathSeq001 : Graph :=
  [ tr (ex "InvalidResource1") (ex "property1") (ex "Node3"), tr (ex "InvalidResource1") (ex "property2") (ex "Node4"),
    tr (ex "Node1") (ex "property2") (strLit "One"), tr (ex "Node2") (ex "property2") (strLit "Two"),
    a (ex "TestShape") (sh "PropertyShape") ] ++
  withList (ex "TestShape") (sh "path") "ps" [ex "property1", ex "property2"] ++
  [ tr (ex "TestShape") (sh "minCount") (intLit 1) ] ++
  targets (ex "TestShape") [ex "InvalidResource1", ex "InvalidResource2", ex "ValidResource1", ex "ValidResource2"] ++
  [ tr (ex "ValidResource1") (ex "property1") (ex "Node1"),
    tr (ex "ValidResource2") (ex "property1") (ex "Node1"), tr (ex "ValidResource2") (ex "property1") (ex "Node2") ]

theorem suite_path_sequence_001 :
    resultsAre (runTest tPathSeq001)
      [ (ex "InvalidResource1", sh "MinCountConstraintComponent", none),
        (ex "InvalidResource2", sh "MinCountConstraintComponent", none) ] = true := by decide +kernel

/-- core/node/xone-001 -/
def tXone001 : Graph :=
  [ a (ex "Bob") (ex "Person"), tr (ex "Bob") (ex "firstName") (strLit "Robert"),
    tr (ex "Bob") (ex "lastName") (strLit "Coin"),
    a (ex "Carla") (ex "Person"), tr (ex "Carla") (ex "fullName") (strLit "Carla Miller"),
    a (ex "Dory") (ex "Person"), tr (ex "Dory") (ex "firstName") (strLit "Dory"),
    tr (ex "Dory") (ex "fullName") (strLit "Dory Dunce"), tr (ex "Dory") (ex "lastName") (strLit "Dunce"),
    a (ex "XoneConstraintExampleShape") (sh "NodeShape"),
    tr (ex "XoneConstraintExampleShape") (sh "targetClass") (ex "Person") ] ++
  withList (ex "XoneConstraintExampleShape") (sh "xone") "xo" [b "x1", b "x2"] ++
  [ tr (b "x1") (sh "property") (b "x1p"), tr (b "x1p") (sh "path") (ex "fullName"), tr (b "x1p") (sh "minCount") (intLit 1),
    tr (b "x2") (sh "property") (b "x2p"), tr (b "x2p") (sh "path") (ex "firstName"), tr (b "x2p") (sh "minCount") (intLit 1),
    tr (b "x2") (sh "property") (b "x2q"), tr (b "x2q") (sh "path") (ex "lastName"), tr (b "x2q") (sh "minCount") (intLit 1) ]

theorem suite_node_xone_001 :
    resultsAre (runTest tXone001) [ (ex "Dory", sh "XoneConstraintComponent", some (ex "Dory")) ] = true := by
  decide +kernel

/-- core/node/closed-001 -/
def tClosed001 : Graph :=
  [ a (ex "InvalidInstance1") (ex "SomeClass"), tr (ex "InvalidInstance1") (ex "otherProperty") (intLit 4),
    tr (ex "InvalidInstance1") (ex "someProperty") (intLit 3),
    a (ex "MyShape") (sh "NodeShape"), tr (ex "MyShape") (sh "closed") trueT,
    tr (ex "MyShape") (sh "property") (b "cp"), tr (b "cp") (sh "path") (ex "someProperty") ] ++
  targets (ex "MyShape") [ex "InvalidInstance1", ex "ValidInstance1"] ++
  [ tr (ex "ValidInstance1") (ex "someProperty") (intLit 3) ]

theorem suite_node_closed_001 :
    resultsAre (runTest tClosed001)
      [ (ex "InvalidInstance1", sh "ClosedConstraintComponent", some (ex "SomeClass")),
        (ex "InvalidInstance1", sh "ClosedConstraintComponent", some (intLit 4)) ] = true := by decide +kernel

/-- core/targets/targetClassImplicit-001 -/
def tImplicit001 : Graph :=
  [ a (ex "InvalidInstance") (ex "SubClass"),
    a (ex "SubClass") (rdfs "Class"), tr (ex "SubClass") (rdfs "subClassOf") (ex "SuperClass"),
    a (ex "SuperClass") (rdfs "Class"), a (ex "SuperClass") (sh "NodeShape") ] ++
  withList (ex "SuperClass") (sh "in") "in" [ex "ValidInstance"] ++
  [ a (ex "ValidInstance") (ex "SubClass") ]

theorem suite_targets_targetClassImplicit_001 :
    resultsAre (runTest tImplicit001)
      [ (ex "InvalidInstance", sh "InConstraintComponent", some (ex "InvalidInstance")) ] = true := by decide +kernel

/-- core/property/uniqueLang-001 -/
def tUniqueLang001 : Graph :=
  let tp := ex "testProperty"
  [ a (ex "InvalidInstance1") (ex "TestShape"), tr (ex "InvalidInstance1") tp (strLit "Me"),
    tr (ex "InvalidInstance1") tp (langLit "Me" "en"), tr (ex "InvalidInstance1") tp (langLit "Moi" "fr"),
    tr (ex "InvalidInstance1") tp (langLit "Myself" "en"),
    a (ex "InvalidInstance2") (ex "TestShape"), tr (ex "InvalidInstance2") tp (langLit "I" "en"),
    tr (ex "InvalidInstance2") tp (langLit "Ich" "de"), tr (ex "InvalidInstance2") tp (langLit "Me" "en"),
    tr (ex "InvalidInstance2") tp (langLit "Mich" "de"), tr (ex "InvalidInstance2") tp (langLit "Myself" "en"),
    a (ex "TestShape") (rdfs "Class"), a (ex "TestShape") (sh "NodeShape"),
    tr (ex "TestShape") (sh "property") (ex "TestShape-testProperty"),
    tr (ex "TestShape-testProperty") (sh "path") tp, tr (ex "TestShape-testProperty") (sh "uniqueLang") trueT,
    a (ex "ValidInstance1") (ex "TestShape"), tr (ex "ValidInstance1") tp (strLit "Me"),
    tr (ex "ValidInstance1") tp (langLit "Me" "en"), tr (ex "ValidInstance1") tp (langLit "Moi" "fr"),
    tr (ex "ValidInstance1") tp (strLit "Myself") ]

theorem suite_property_uniqueLang_001 :
    resultsAre (runTest tUniqueLang001)
      [ (ex "InvalidInstance1", sh "UniqueLangConstraintComponent", none),
        (ex "InvalidInstance2", sh "UniqueLangConstraintComponent", none),
        (ex "InvalidInstance2", sh "UniqueLangConstraintComponent", none) ] = true := by decide +kernel

/-- core/node/languageIn-001 -/
def tLanguageIn001 : Graph :=
  [ a (ex "TestShape") (sh "NodeShape") ] ++
  withList (ex "TestShape") (sh "languageIn") "li" [strLit "en", strLit "fr"] ++
  targets (ex "TestShape") [rdfs "Resource", langLit "Deutsch" "de", langLit "English" "en",
    langLit "Francais" "fr", strLit "Plain String"]

theorem suite_node_languageIn_001 :
    resultsAre (runTest tLanguageIn001)
      [ (rdfs "Resource", sh "LanguageInConstraintComponent", some (rdfs "Resource")),
        (langLit "Deutsch" "de", sh "LanguageInConstraintComponent", some (langLit "Deutsch" "de")),
        (strLit "Plain String", sh "LanguageInConstraintComponent", some (strLit "Plain String")) ] = true := by
  decide +kernel

/-! ## Appendix C run against the Appendix B rules (evaluated, not proved)

  `shaclShaclGraph` (ShaclShacl.lean) is the whole SHACL-SHACL shapes graph, 401 triples
  with 87 shapes.  A kernel check (`decide +kernel`) of a validation against it needs more
  memory than the build machine allows (it grew past 2 GB within seconds even for a
  two-triple input and for counting the shapes), so the comparison below was run by
  evaluation in a scratch file outside the repository and is recorded here, not proved.
  The cases are the definitions `shshCase*`; for each, `conformsOK (shshValidate G)` (the
  shapes graph `G` conforms to SHACL-SHACL) was compared with `wellFormed P0 G` (the
  Appendix B rules of Syntax.lean):

  * agree (both false): a literal sh:targetClass; sh:minCount at a node shape; a literal
    sh:severity; sh:deactivated "yes"; sh:nodeKind ex:Foo; sh:in a non-list; sh:closed 1;
    two sh:datatype; two sh:path; two sh:pattern; sh:message 3; a literal sh:shapesGraph;
    a literal sh:entailment.
  * agree (both true): the shapes graphs of 1.4 (`ex14Shapes`), 2.1.4 (`sevShapes`), 4.7.3
    (`handShapes`), 4.7.1 (`nodeShapes`); sh:minCount -1 (no rule forbids negative counts).
  * disagree: sh:maxCount "abc"^^xsd:integer is accepted by the syntax rule ("literals with
    datatype xsd:integer") but rejected by SHACL-SHACL, whose `sh:datatype xsd:integer`
    rejects ill-typed literals (4.1.2).  Observation O22.
  * disagree (already shown by a kernel check, `shaclShacl_misses_path_recursion`): a
    self-referencing blank-node path. -/

/-- Shapes graph with one node shape ex:S (target ex:a) and the given extra triples. -/
def shshCase (ts : List (String × Term)) : Graph :=
  tr (ex "S") (sh "targetNode") (ex "a") :: ts.map (fun p => tr (ex "S") (sh p.1) p.2)

/-- The cases of the comparison above, in its order (first group). -/
def shshCasesIllFormed : List Graph :=
  [ [tr (ex "S") (sh "targetClass") (strLit "x")],
    shshCase [("minCount", intLit 1)], shshCase [("severity", strLit "high")],
    shshCase [("deactivated", strLit "yes")], shshCase [("nodeKind", sh "Foo")],
    shshCase [("in", ex "notAList")], shshCase [("closed", intLit 1)],
    shshCase [("datatype", .iri (xsd "string")), ("datatype", .iri (xsd "integer"))],
    shshCase [("path", ex "p"), ("path", ex "q")],
    shshCase [("pattern", strLit "a"), ("pattern", strLit "b")],
    shshCase [("message", intLit 3)],
    [tr (ex "d") (sh "shapesGraph") (strLit "g")], [tr (ex "d") (sh "entailment") (strLit "e")] ]

/-- The O22 case. -/
def shshCaseIllTypedInteger : Graph := shshCase [("path", ex "p"), ("maxCount", typedLit "abc" (xsd "integer"))]

/-- The Appendix B side of the comparison is cheap enough for the kernel: every case of the
    first group is ill-formed, and the O22 case is well-formed by the rules. -/
theorem shshCases_rules :
    shshCasesIllFormed.all (fun G => !wellFormed P0 G) = true ∧
    wellFormed P0 shshCaseIllTypedInteger = true := by decide +kernel

end Owl2Verify.SemWeb.Full.ShaclFull.Examples
