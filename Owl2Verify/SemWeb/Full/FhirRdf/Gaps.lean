import Owl2Verify.SemWeb.Full.FhirRdf.Examples
/-!
  Owl2Verify.SemWeb.Full.FhirRdf.Gaps

  FHIR RDF (HL7 FHIR R5, 2.1.6.6), additions: items of the coverage table that are translated
  here and not in the four main parts.

  * a Turtle writer for graphs with the string escaping of Turtle, and a proof that the
    unescaping of the escaped literal gives back the literal (2.1.6.6, 2.1.6.6.3.6 "XHTML is
    represented as an escaped xsd:string");
  * the places where inline resources occur (2.1.6.6.3.8), and where modifier extensions are
    allowed (2.1.6.6.3.12), as predicates over an element tree, with the list of DomainResources
    as an argument;
  * the Datatypes page: the SHOULD on control characters in a string, the lexical forms of uri,
    url, canonical and markdown with RFC 3986 and GFM as arguments, and the pre-R5 RDF form of a
    primitive value;
  * Appendix 1 and 2: the SHOULD "if an IRI stem is published ... it SHOULD be used" and the
    community stem that is most commonly used in several repositories (an argument).
-/

namespace Owl2Verify.SemWeb.Full.FhirRdf.Gaps

open Owl2Verify.SemWeb.Full.FhirRdf
open Owl2Verify.SemWeb.Full.FhirRdf.Examples

/-! ## Turtle writer (2.1.6.6) -/

/-- Turtle `ECHAR` / `STRING_LITERAL_QUOTE` escaping of one character: the quote, the
    backslash, line feed and carriage return are escaped; other characters stand for themselves. -/
def escChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else [c]

/-- Escape a character list. -/
def escL (l : List Char) : List Char := l.flatMap escChar

/-- Reading the escapes `\"`, `\\`, `\n`, `\r` back. -/
def unescL : List Char → List Char
  | '\\' :: '"' :: r => '"' :: unescL r
  | '\\' :: '\\' :: r => '\\' :: unescL r
  | '\\' :: 'n' :: r => '\n' :: unescL r
  | '\\' :: 'r' :: r => '\r' :: unescL r
  | c :: r => c :: unescL r
  | [] => []

theorem unescL_escChar (c : Char) (x : List Char) : unescL (escChar c ++ x) = c :: unescL x := by
  unfold escChar
  by_cases h1 : c = '"'
  · subst h1; simp [unescL]
  by_cases h2 : c = '\\'
  · subst h2; simp [unescL]
  by_cases h3 : c = '\n'
  · subst h3; simp [unescL]
  by_cases h4 : c = '\r'
  · subst h4; simp [unescL]
  simp only [h1, h2, h3, h4, ite_false, List.singleton_append]
  cases x with
  | nil => simp [unescL]
  | cons d y => simp [unescL, h2]

/-- Unescaping the escaped literal gives back the literal. -/
theorem unescL_escL (l : List Char) : unescL (escL l) = l := by
  induction l with
  | nil => rfl
  | cons c r ih => simp only [escL, List.flatMap_cons] at ih ⊢; rw [unescL_escChar, ih]

/-- An IRI in `<...>`: the characters that Turtle's `IRIREF` forbids are written as `\u00XX`
    escapes. -/
def iriChar (c : Char) : String :=
  if c.toNat ≤ 0x20 || c = '<' || c = '>' || c = '"' || c = '{' || c = '}' || c = '|' ||
      c = '^' || c = '`' || c = '\\' then
    "\\u00" ++ String.singleton (hexUpper (c.toNat / 16)) ++ String.singleton (hexUpper (c.toNat % 16))
  else String.singleton c

def iriTurtle (s : String) : String := "<" ++ String.join (s.toList.map iriChar) ++ ">"

/-- A term in Turtle: IRI reference, blank node label `_:b<n>`, string literal with an optional
    `^^<datatype>`. -/
def termTurtle : Term → String
  | .iri s => iriTurtle s
  | .bnode n => "_:b" ++ toString n
  | .lit lex none => "\"" ++ String.ofList (escL lex.toList) ++ "\""
  | .lit lex (some d) => "\"" ++ String.ofList (escL lex.toList) ++ "\"^^" ++ iriTurtle d

/-- One triple as a Turtle statement. -/
def tripleTurtle (t : Triple) : String :=
  termTurtle t.s ++ " " ++ iriTurtle t.p ++ " " ++ termTurtle t.o ++ " ."

/-- A graph as a Turtle document, one statement per line. -/
def turtleDoc (g : Graph) : String := String.intercalate "\n" (g.map tripleTurtle)

/-- The Turtle text of `fhir:v "<div>1 \"x\"\n</div>"`. -/
theorem turtle_xhtml_escaped :
    tripleTurtle ⟨.bnode 2, fhirV, .lit "<div a=\"1\">x\n</div>" none⟩ =
      "_:b2 <http://hl7.org/fhir/v> \"<div a=\\\"1\\\">x\\n</div>\" ." := by decide +kernel

theorem turtle_typed :
    tripleTurtle ⟨.bnode 1, fhirV, .lit "185" (some (XsdType.iri .decimal))⟩ =
      "_:b1 <http://hl7.org/fhir/v> \"185\"^^<http://www.w3.org/2001/XMLSchema#decimal> ." := by
  decide +kernel

/-- The graph of the contained-resource example (2.1.6.6.3.8) as Turtle: eight statements. -/
theorem medReq_turtle_lines :
    let g := serialize exEnv (.persistent "http://example.org/fhir/MedicationRequest/MR1") medReq
    g.length = 8 ∧ ((turtleDoc g).toList.filter (· == '\n')).length = 7 := by decide +kernel

/-! ## Traversal of an element tree with the path of each element -/

/-- Path of the children of an element: a resource starts a new path with its type name. -/
def childBase (k : Kind) (path : String) : String :=
  match k with
  | .resource n => n
  | _ => path

mutual
/-- `P isRoot path e` holds for the element and for every element below it; `path` is the
    dotted element path (`Bundle.entry.resource`) counted from the nearest enclosing resource. -/
def Elem.allAt (P : Bool → String → Elem → Bool) (isRoot : Bool) (path : String) : Elem → Bool
  | .mk k v f => P isRoot path (.mk k v f) && Fields.allAt P (childBase k path) f
def Fields.allAt (P : Bool → String → Elem → Bool) (base : String) : Fields → Bool
  | .nil => true
  | .cons name _ val rest => Val.allAt P (base ++ "." ++ name) val && Fields.allAt P base rest
def Val.allAt (P : Bool → String → Elem → Bool) (path : String) : Val → Bool
  | .one e => Elem.allAt P false path e
  | .many es => Elems.allAt P path es
def Elems.allAt (P : Bool → String → Elem → Bool) (path : String) : Elems → Bool
  | .nil => true
  | .cons e rest => Elem.allAt P false path e && Elems.allAt P path rest
end

/-! ## 2.1.6.6.3.8 Places of inline resources -/

/-- Drop the prefix `p` of a list (used on reversed strings to drop a suffix). -/
def stripSuffixL : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x = y then stripSuffixL xs ys else none

/-- "Inline resources ... occur in the following places: Bundle.entry.resource,
    DomainResource.contained, Parameters.parameter.resource".  PARAMETER `isDR`: which resource
    types are DomainResources (FHIR resource definitions). -/
def inlinePlaceOk (isDR : String → Bool) (isRoot : Bool) (path : String) (e : Elem) : Bool :=
  match e.kind with
  | .resource _ =>
    isRoot || path == "Bundle.entry.resource" || path == "Parameters.parameter.resource" ||
      (match stripSuffixL ".contained".toList.reverse path.toList.reverse with
       | some owner => isDR (String.ofList owner.reverse)
       | none => false)
  | _ => true

/-- A resource's content has inline resources only in the places of 2.1.6.6.3.8. -/
def _root_.Owl2Verify.SemWeb.Full.FhirRdf.Elem.inlineOnlyInPlaces (isDR : String → Bool) (e : Elem) : Bool :=
  Elem.allAt (inlinePlaceOk isDR) true "" e

/-- The contained-resource example. -/
theorem medReq_inline : medReq.inlineOnlyInPlaces isDomainResource = true := by decide +kernel

/-- A Medication directly under an Observation's `subject` is not an allowed place. -/
theorem inline_bad_place :
    (res "Observation" [one "subject" (res "Medication" [one "id" (prim .id "m")])]
      ).inlineOnlyInPlaces isDomainResource = false := by decide +kernel

/-- A Bundle with `entry.resource`. -/
theorem inline_bundle :
    (res "Bundle" [many "entry" [.mk .backbone none (Fields.ofList
        [one "resource" (res "Patient" [one "id" (prim .id "p")])])]]
      ).inlineOnlyInPlaces isDomainResource = true := by decide +kernel

/-! ## 2.1.6.6.3.12 Where modifier extensions are allowed -/

/-- "FHIR allows modifierExtensions on DomainResources, BackboneElements and BackboneTypes".
    PARAMETERS `isDR` (the DomainResources) and `isBB` (the BackboneTypes). -/
def _root_.Owl2Verify.SemWeb.Full.FhirRdf.Kind.mayHaveModExtWith (isDR isBB : String → Bool) : Kind → Bool
  | .resource n => isDR n
  | .backbone => true
  | .complex n => isBB n
  | _ => false

def modExtPlaceOk (isDR isBB : String → Bool) (_ : Bool) (_ : String) (e : Elem) : Bool :=
  e.kind.mayHaveModExtWith isDR isBB || (e.fields.get? "modifierExtension").isNone

def _root_.Owl2Verify.SemWeb.Full.FhirRdf.Elem.modExtAllowed (isDR isBB : String → Bool) (e : Elem) : Bool :=
  Elem.allAt (modExtPlaceOk isDR isBB) true "" e

theorem mayHaveModExt_default (k : Kind) :
    k.mayHaveModExtWith isDomainResource isBackboneType = k.mayHaveModifierExtension := by
  cases k <;> rfl

theorem modTiming_allowed :
    modTimingObs.modExtAllowed isDomainResource isBackboneType = true ∧
    modQuantityObs.modExtAllowed isDomainResource isBackboneType = false := by decide +kernel

/-! ## Datatypes 2.1.28.0.1: SHOULD on control characters, uri, url, canonical, markdown -/

/-- "Strings SHOULD not contain Unicode character points below 32, except for u0009
    (horizontal tab), u000D (carriage return) and u000A (line feed)." -/
def stringShouldClean (s : String) : Bool :=
  s.toList.all (fun c => 32 ≤ c.toNat || c == '\t' || c == '\r' || c == '\n')

/-- The same for the values of the string and markdown elements of a resource ("Markdown is a
    string, and subject to the same rules"). -/
def stringsCleanPlace (_ : Bool) (_ : String) (e : Elem) : Bool :=
  match e.kind, e.value with
  | .primitive .string, some s => stringShouldClean s
  | .primitive .markdown, some s => stringShouldClean s
  | _, _ => true

def _root_.Owl2Verify.SemWeb.Full.FhirRdf.Elem.stringsClean (e : Elem) : Bool := Elem.allAt stringsCleanPlace true "" e

theorem stringShouldClean_examples :
    stringShouldClean "a\tb\r\nc" = true ∧ stringShouldClean "a\u0001b" = false ∧
    stringShouldClean "" = true := by decide +kernel

/-- PARAMETERS of the lexical forms that the Datatypes page delegates: `isUriRef` is a URI
    reference of RFC 3986 ("URIs must be valid"), `isAbsUri` an absolute URI of RFC 3986, `isGfm`
    a string in GitHub Flavored Markdown (the GFM extension of CommonMark). -/
structure LexParams where
  isUriRef : String → Bool
  isAbsUri : String → Bool
  isGfm : String → Bool

/-- Split a list at every occurrence of a character (structural recursion). -/
def splitAtChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let r := splitAtChar sep cs
    if c = sep then [] :: r else
      match r with
      | [] => [[c]]
      | x :: xs => (c :: x) :: xs

/-- canonical: a URI "that refers to a resource by its canonical URL", with an optional version
    after a vertical bar and an optional `#fragment`; "canonical URLs are never relative - they are
    either absolute URIs, or fragment identifiers". -/
def canonicalOk (P : LexParams) (s : String) : Bool :=
  let base (b : List Char) : Bool :=
    match splitAtChar '|' b with
    | [u] => P.isAbsUri (String.ofList u)
    | [u, v] => P.isAbsUri (String.ofList u) && !v.isEmpty
    | _ => false
  match splitAtChar '#' s.toList with
  | [b] => base b
  | [b, _] => b.isEmpty || base b
  | _ => false

/-- The lexical forms with the delegated parts: uri and url ("URIs must be valid") must be RFC 3986
    URI references, canonical as above, markdown a GFM string; all other types as `lexValid`. -/
def lexValidWith (P : LexParams) (p : PrimType) (s : String) : Bool :=
  lexValid p s &&
    (match p with
     | .uri | .url => P.isUriRef s
     | .canonical => canonicalOk P s
     | .markdown => P.isGfm s
     | _ => true)

theorem lexValidWith_lexValid (P : LexParams) (p : PrimType) (s : String)
    (h : lexValidWith P p s = true) : lexValid p s = true := by
  unfold lexValidWith at h; simp only [Bool.and_eq_true] at h; exact h.1

/-- A toy instance, for the examples only: absolute = has a scheme. -/
def toyLex : LexParams where
  isUriRef := fun s => !s.toList.any isWs
  isAbsUri := fun s => hasScheme s
  isGfm := fun _ => true

theorem canonical_examples :
    lexValidWith toyLex .canonical "http://hl7.org/fhir/ValueSet/x" = true ∧
    lexValidWith toyLex .canonical "http://hl7.org/fhir/ValueSet/x|4.0.1" = true ∧
    lexValidWith toyLex .canonical "http://hl7.org/fhir/ValueSet/x|4.0.1#f" = true ∧
    lexValidWith toyLex .canonical "#contained1" = true ∧
    lexValidWith toyLex .canonical "ValueSet/x" = false ∧
    lexValidWith toyLex .canonical "http://a|1|2" = false ∧
    lexValidWith toyLex .uri "Patient/1" = true ∧
    lexValidWith toyLex .url "http://a b" = false := by decide +kernel

/-! ## Datatypes 2.1.28.0.1.1: the pre-R5 RDF form of a primitive value -/

/-- 2.1.28.0.1.1: "The value is represented in RDF as a relationship with the URI
    http://hl7.org/fhir/value ... `fhir:Type.count [ fhir:value "2"^^xsd:integer ]` ... For the
    types date and DateTime, the type must be specified explicitly. For all other types, it is
    optional."  `legacyValueOk P p lex o`: `o` is a legal object for a value `lex` of type `p`
    (`P` is the typing policy, a parameter of 2.1.6.6.3.6). -/
def legacyValueOk (P : TypingPolicy) (p : PrimType) (lex : String) : Term → Bool
  | .lit l dt =>
    l == lex &&
      (match p with
       | .date | .dateTime => dt == (dateXsd lex).map XsdType.iri
       | _ => dt == none || dt == (P.dt p lex).map XsdType.iri)
  | _ => false

/-- The triple of that form. -/
def legacyValueTriple (P : TypingPolicy) (subj : Term) (p : PrimType) (lex : String) : Triple :=
  ⟨subj, fhir "value", primLiteral P p lex⟩

theorem legacyValueTriple_ok (P : TypingPolicy) (subj : Term) (p : PrimType) (lex : String)
    (h : p = .date ∨ p = .dateTime → (P.dt p lex).map XsdType.iri = (dateXsd lex).map XsdType.iri) :
    legacyValueOk P p lex (legacyValueTriple P subj p lex).o = true := by
  unfold legacyValueTriple primLiteral legacyValueOk
  cases p <;> simp_all

theorem legacy_examples :
    legacyValueOk listPolicy .integer "2" (.lit "2" (some (XsdType.iri .integer))) = true ∧
    legacyValueOk listPolicy .integer "2" (.lit "2" none) = true ∧
    legacyValueOk listPolicy .date "2015-02-07" (.lit "2015-02-07" none) = false ∧
    legacyValueOk listPolicy .date "2015-02-07" (.lit "2015-02-07" (some (XsdType.iri .date))) = true ∧
    legacyValueOk listPolicy .dateTime "2015" (.lit "2015" (some (XsdType.iri .gYear))) = true := by
  decide +kernel

/-! ## Appendix 1 and 2: stems -/

/-- 2.1.6.6.3.10 "If an IRI stem for a Coding.system is published at https://terminology.hl7.org/
    it SHOULD be used": the stem `used` for the system `s` is one of its registered stems when
    there is one.  (The registry `E.stems` is the HL7 mapping.) -/
def publishedStemUsed (E : Env) (s used : String) : Bool :=
  (E.stems s).isEmpty || (E.stems s).contains used

/-- The algorithm of Appendix 1 uses a published stem whenever there is one. -/
theorem conceptIri_published (E : Env) (s c : String) (r : ConceptIriResult)
    (h : ConceptIriOf E s c r) (hne : E.stems s ≠ []) :
    ∃ stem, publishedStemUsed E s stem = true ∧ r = conceptIriWithStem E.isAbsoluteIri stem c := by
  rcases h with ⟨h1, _⟩ | ⟨stem, hs, hr⟩
  · exact absurd h1 hne
  · exact ⟨stem, by simp [publishedStemUsed, hs], hr⟩

theorem publishedStemUsed_examples :
    publishedStemUsed exEnv "http://loinc.org" "http://loinc.org/rdf#" = true ∧
    publishedStemUsed exEnv "http://loinc.org" "http://example.org/loinc#" = false ∧
    publishedStemUsed exEnv "http://unregistered.org" "http://example.org/x#" = true := by
  decide +kernel

/-- Appendix 2: a community-defined stem "should be an IRI stem most commonly used by the
    community as recorded by several RDF IRI stem repositories, such as Bioregistry, prefix.cc,
    OBO Foundry or Wikidata (by means of wdt:P1921)".  PARAMETER `repos`: for each repository,
    the stems it records for a Coding.system. -/
def repoCount (repos : List (String → List String)) (s stem : String) : Nat :=
  (repos.filter (fun r => (r s).contains stem)).length

def mostCommonStem (repos : List (String → List String)) (s stem : String) : Bool :=
  (repos.flatMap (fun r => r s)).all (fun other => repoCount repos s other ≤ repoCount repos s stem)

/-- A stem to register: official, or (all three conditions) community-defined and the most
    commonly recorded one. -/
def stemChoiceOk (repos : List (String → List String)) (src : StemSource) (s stem : String) : Bool :=
  src.permitted && (match src with
    | .official => true
    | .community .. => mostCommonStem repos s stem)

theorem mostCommon_examples :
    let repos : List (String → List String) :=
      [fun _ => ["http://x.org/a#"], fun _ => ["http://x.org/a#", "http://x.org/b#"],
       fun _ => ["http://x.org/a#"], fun _ => []]
    mostCommonStem repos "sys" "http://x.org/a#" = true ∧
    mostCommonStem repos "sys" "http://x.org/b#" = false ∧
    stemChoiceOk repos (.community true true true) "sys" "http://x.org/a#" = true ∧
    stemChoiceOk repos (.community true false true) "sys" "http://x.org/a#" = false ∧
    stemChoiceOk repos .official "sys" "http://anything" = true := by decide +kernel

end Owl2Verify.SemWeb.Full.FhirRdf.Gaps
