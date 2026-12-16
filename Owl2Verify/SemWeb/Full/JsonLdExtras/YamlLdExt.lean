import Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLdExt

  YAML-LD 1.0 (W3C Working Draft 29 November 2026): the profiles (§2 YAML-LD Basic profile,
  §A.1 the `http://www.w3.org/ns/json-ld#extended` profile parameter), §9 embedding in HTML,
  §A.1 the media type, §2.1-§2.2 conformance; and the informative "YAML-LD Extended Profile"
  Draft Group Note: the JSON-LD extended internal representation, scalar conversion with node
  tags, the conversion from the (extended) internal representation back to YAML, the
  transformation to the internal representation, and the `fromRdf` / `toRdf` updates.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd

open Owl2Verify.SemWeb.Full.JsonLdExtras

/-! ## Extended profile (Draft Group Note) -/

/-- Note "The JSON-LD Extended Internal Representation": the internal representation plus
"native representation of RDF literals, both with a datatype IRI, and language-tagged
strings". -/
inductive XJson where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : String)
  | arr (xs : List XJson)
  | obj (kvs : List (String × XJson))
  | lit (value : String) (datatype : String)
  | lang (value : String) (tag : String)
  deriving Repr, Inhabited

mutual
/-- Equality test on extended values. -/
def XJson.beq : XJson → XJson → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => decide (a = b)
  | .str a, .str b => decide (a = b)
  | .arr a, .arr b => XJson.beqL a b
  | .obj a, .obj b => XJson.beqO a b
  | .lit a b, .lit c d => decide (a = c) && decide (b = d)
  | .lang a b, .lang c d => decide (a = c) && decide (b = d)
  | _, _ => false
/-- Lists. -/
def XJson.beqL : List XJson → List XJson → Bool
  | [], [] => true
  | x :: xs, y :: ys => XJson.beq x y && XJson.beqL xs ys
  | _, _ => false
/-- Entry lists. -/
def XJson.beqO : List (String × XJson) → List (String × XJson) → Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => decide (k = l) && XJson.beq x y && XJson.beqO xs ys
  | _, _ => false
end

/-- `https://www.w3.org/ns/i18n#` (JSON-LD 1.1 §4.2.4.1 "The i18n Namespace"). -/
def i18nNs : String := "https://www.w3.org/ns/i18n#"
/-- `xsd:` namespace. -/
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"

/-- A scalar of the internal representation as an extended value. -/
def XJson.ofScalar : Json → XJson
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | _ => .null

/-- Note "Converting a YAML scalar", extended profile: "1. If |t| resolves with a prefix of
`tag:yaml.org,2002:`, the conversion result is mapped through the YAML Core Schema. 2.
Otherwise, if |t| resolves with a prefix of `https://www.w3.org/ns/i18n#`, and the suffix does
not contain an underscore, the conversion result is a language-tagged string ... 3.
Otherwise, the conversion result is an RDF literal with value taken from |n| and datatype IRI
taken from |t|."  A `tag:yaml.org,2002:` tag outside the Core Schema (for instance `!!binary`)
cannot be "mapped through the Core Schema" and is `loading document failed` (choice). -/
def extScalar (tag text : String) : Except LoadErr XJson :=
  if hasPrefix "tag:yaml.org,2002:" tag then
    match coreScalar tag text with
    | some (.ok j) => .ok (XJson.ofScalar j)
    | some (.error e) => .error e
    | none => .error .loadingDocumentFailed
  else
    let suffix := dropS i18nNs.length tag
    if hasPrefix i18nNs tag && !hasChar '_' suffix then .ok (.lang text suffix)
    else .ok (.lit text tag)

/-- The extended-profile builder. -/
def extBuilder : Builder XJson where
  scalar := extScalar
  arr := .arr
  obj := .obj
  key := fun v => match v with | .str s => some s | _ => none

/-- §A.1 / note: the `processingMode` / profile choice. -/
inductive Profile where
  | basic
  | extended
  deriving DecidableEq, Repr

mutual
/-- The internal representation as an extended value. -/
def XJson.ofJson : Json → XJson
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr (XJson.ofJsonL xs)
  | .obj kvs => .obj (XJson.ofJsonO kvs)
/-- Lists. -/
def XJson.ofJsonL : List Json → List XJson
  | [] => []
  | x :: xs => XJson.ofJson x :: XJson.ofJsonL xs
/-- Entries. -/
def XJson.ofJsonO : List (String × Json) → List (String × XJson)
  | [] => []
  | (k, v) :: kvs => (k, XJson.ofJson v) :: XJson.ofJsonO kvs
end

/-- Load one document under a profile.  Basic: §4 (Core Schema only); extended: the note. -/
def loadDocProfile (p : Profile) (n : SNode) : Except LoadErr XJson :=
  match p with
  | .basic => match loadDoc basicBuilder n with
    | .ok j => .ok (XJson.ofJson j)
    | .error e => .error e
  | .extended => loadDoc extBuilder n

/-- `xsd:` numeric datatypes: `xsd:decimal`, `xsd:double`, `xsd:float` "or derived
datatypes" (XML Schema 1.1 Part 2 §3.4, the types derived from `decimal`). -/
def numericXsd : List String :=
  ["decimal", "double", "float", "integer", "nonPositiveInteger", "negativeInteger", "long",
   "int", "short", "byte", "nonNegativeInteger", "unsignedLong", "unsignedInt",
   "unsignedShort", "unsignedByte", "positiveInteger"].map (xsdNs ++ ·)

mutual
/-- Note: "When transforming from the extended internal representation to the internal
representation ... implementations MUST transform RDF literals to the closest native
representation: Literals with datatype `xsd:boolean` are transformed to either true or false,
Literals with datatype xsd:decimal, xsd:double, xsd:float, or derived datatypes, are
transformed to a native number, All other literals are transformed to a native string."
Choices where the note is silent: a boolean lexical form `true`/`1` gives true and
`false`/`0` false, any other a string; a numeric lexical form that is not a decimal or
scientific numeral (e.g. `INF`) gives a string; a language-tagged string gives its string. -/
def XJson.toBasic : XJson → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr (XJson.toBasicL xs)
  | .obj kvs => .obj (XJson.toBasicO kvs)
  | .lit v dt =>
    if dt = xsdNs ++ "boolean" then
      (if v = "true" ∨ v = "1" then .bool true
       else if v = "false" ∨ v = "0" then .bool false else .str v)
    else if numericXsd.contains dt then
      match parseFloat v.toList with
      | some n => .num n
      | none => .str v
    else .str v
  | .lang v _ => .str v
/-- Lists. -/
def XJson.toBasicL : List XJson → List Json
  | [] => []
  | x :: xs => XJson.toBasic x :: XJson.toBasicL xs
/-- Entries. -/
def XJson.toBasicO : List (String × XJson) → List (String × Json)
  | [] => []
  | (k, v) :: kvs => (k, XJson.toBasic v) :: XJson.toBasicO kvs
end

mutual
/-- Note "Converting From the Internal Representation": "1. If |n| is an array, ... a YAML
sequence ... 2. ... if |n| is an map, ... a YAML mapping ... 3. ... if |n| is an RDF literal:
(1) datatype `xsd:string`: a YAML scalar with the value ...; (2) language-tagged string: a
YAML scalar ... and a node tag constructed by appending that language tag to
`https://www.w3.org/ns/i18n#`; (3) otherwise ... a node tag taken from the datatype IRI.
4. number: a YAML scalar with the value taken from |n|. 5. boolean: `true` or `false`.
6. null: `null`. 7. Otherwise ... a YAML scalar with the value taken from |n|."  Strings and
string-typed scalars are written non-plain (quoted), so that Core Schema resolution keeps
them strings; numbers carry their Core Schema tag as in `dumpNode`. -/
def dumpX : XJson → SNode
  | .arr xs => .seq none none (dumpXL xs)
  | .obj kvs => .map none none (dumpXO kvs)
  | .lit v dt => if dt = xsdNs ++ "string" then .scalar none none false v
                 else .scalar none (some dt) false v
  | .lang v t => .scalar none (some (i18nNs ++ t)) false v
  | .num n => dumpNode (.num n)
  | .bool b => .scalar none none true (if b then "true" else "false")
  | .null => .scalar none none true "null"
  | .str s => .scalar none none false s
/-- Lists. -/
def dumpXL : List XJson → List SNode
  | [] => []
  | x :: xs => dumpX x :: dumpXL xs
/-- Entries. -/
def dumpXO : List (String × XJson) → List (SNode × SNode)
  | [] => []
  | (k, v) :: kvs => (.scalar none none false k, dumpX v) :: dumpXO kvs
end

/-- RDF terms used by the note's `fromRdf` / `toRdf` updates. -/
inductive RdfLit where
  | typed (lexical : String) (datatype : String)
  | langString (lexical : String) (lang : String)
  deriving DecidableEq, Repr

/-- Note, `toRdf()`: "Updates the Object to RDF Conversion algorithm before step 10: Otherwise,
if |value| is an RDF literal, |value| is left unmodified."  `none` for values that the
unmodified JSON-LD algorithm handles. -/
def toRdfExtended : XJson → Option RdfLit
  | .lit v dt => some (.typed v dt)
  | .lang v l => some (.langString v l)
  | _ => none

/-- Note, `fromRdf()`: "if the useNativeTypes flag is set, the processingMode parameter is
`yaml-ld-extended`, and the datatype IRI of |value| is not `xsd:string`: 1. If |value| is a
language-tagged string set |converted value| to a new RDF literal composed of the lexical form
of |value| and datatype IRI composed of `https://www.w3.org/ns/i18n#` followed by the language
tag of |value|. 2. Otherwise, set |converted value| to |value|."  `none` when the condition does
not hold (the JSON-LD algorithm then continues unchanged). -/
def fromRdfExtended (useNativeTypes : Bool) (p : Profile) : RdfLit → Option XJson
  | .langString v l => if useNativeTypes ∧ p = .extended then some (.lit v (i18nNs ++ l)) else none
  | .typed v dt => if useNativeTypes ∧ p = .extended ∧ dt ≠ xsdNs ++ "string"
                   then some (.lit v dt) else none

/-! ## §9 Embedding YAML-LD in HTML documents -/

/-- A `<script>` element: its `type` attribute and its text content. -/
structure Script where
  type : String
  content : String
  deriving Repr, Inhabited

/-- §9 / §A.1 the media type `application/ld+yaml`. -/
def mediaType : String := "application/ld+yaml"

/-- §9 "The extractAllScripts option selects script elements as defined by [JSON-LD11-API].
The content of each selected YAML-LD <script> element MUST be loaded according to Stream
Processing", and "processor MUST preserve the content of the block for YAML parsing as-is,
including whitespace characters" (the content is passed unchanged).  Selection
(JSON-LD 1.1 API §9.4.1, simplified: no fragment identifier): without `extractAllScripts`,
the first YAML-LD script; with it, all of them, results gathered into an array (an array
result is spliced in, as the API does for JSON-LD scripts). -/
def loadHtmlWith {V : Type} (Y : YamlSyntax) (B : Builder V) (null : V) (arr : List V → V)
    (unArr : V → Option (List V)) (select : Bool → List Script → List Script)
    (extractAll : Bool) (scripts : List Script) : Except LoadErr V :=
  let sel := select extractAll scripts
  if extractAll then
    let step : Script → Except LoadErr (List V) → Except LoadErr (List V) := fun s acc =>
      match loadChars Y B null s.content.toList, acc with
      | .ok v, .ok vs => .ok ((unArr v).getD [v] ++ vs)
      | .error e, _ => .error e
      | _, .error e => .error e
    match sel.foldr step (.ok []) with
    | .ok vs => .ok (arr vs)
    | .error e => .error e
  else
    match sel with
    | s :: _ => loadChars Y B null s.content.toList
    | [] => .error .loadingDocumentFailed

/-- The default selection used by `loadHtml`: the YAML-LD scripts, in document order. -/
def selectScripts (_extractAll : Bool) (scripts : List Script) : List Script :=
  scripts.filter (fun s => s.type = mediaType)

/-- §9 with the selection of scripts "as defined by [JSON-LD11-API]" (including fragment
identifiers) given as the argument `select`, which stands for that specification; `loadHtml`
instantiates it with the plain filter by media type. -/
def loadHtml {V : Type} (Y : YamlSyntax) (B : Builder V) (null : V) (arr : List V → V)
    (unArr : V → Option (List V)) (extractAll : Bool) (scripts : List Script) :
    Except LoadErr V :=
  loadHtmlWith Y B null arr unArr selectScripts extractAll scripts

/-! ## §A.1 Media type registration: the `profile` parameter -/

/-- §A.1 "http://www.w3.org/ns/json-ld#extended — To request or specify the YAML-LD Extended
Profile." -/
def extendedProfileIri : String := "http://www.w3.org/ns/json-ld#extended"

/-- §A.1 File extensions `.yaml`, `.yamlld`. -/
def fileExtensions : List String := [".yaml", ".yamlld"]

/-- Whitespace. -/
def isWs (c : Char) : Bool := c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'

/-- §A.1 "the value of the profile parameter MUST be enclosed in quotes (") if it contains
special characters such as whitespace" — checked for whitespace (the RFC 9110 `tchar` set is
the general rule; "such as" leaves the full list to RFC 9110). -/
def profileParamOk (rawValue : String) : Bool :=
  let cs := rawValue.toList
  if cs.any isWs then cs.head? = some '"' ∧ cs.getLast? = some '"' ∧ cs.length ≥ 2 else true

/-- §A.1 "A non-empty list of space-separated URIs". -/
def profileUris (unquoted : String) : List String :=
  (unquoted.splitOn " ").filter (· ≠ "")

/-- §A.1 server behaviour for a requested profile list: "a server SHOULD return a document
that honors the profiles in the list which it recognizes, and MUST ignore the profiles in the
list which it does not recognize."  `honoured` is what the server applied. -/
structure ServerProfileChoice where
  requested : List String
  recognizes : String → Bool
  honoured : List String

/-- The MUST part: nothing unrecognised (or unrequested) is acted on. -/
def ServerProfileChoice.Must (c : ServerProfileChoice) : Prop :=
  ∀ p ∈ c.honoured, p ∈ c.requested ∧ c.recognizes p = true
/-- The SHOULD part: every requested and recognised profile is honoured. -/
def ServerProfileChoice.Should (c : ServerProfileChoice) : Prop :=
  ∀ p ∈ c.requested, c.recognizes p = true → p ∈ c.honoured

/-! ## §2 Conformance, §2.2 test suites -/

/-- §2 "A YAML-LD document complies with the YAML-LD Basic profile ... if it ... can be
transformed into a [JSON-LD11] representation, then back to a conforming YAML-LD document,
without loss of semantic information": here, the document loads to a value whose dump loads
to the same value.  "semantic information" is read as the internal representation
(Observation 4); `isJsonLd` is the PARAMETER "valid JSON-LD document" of §1.2. -/
def BasicProfileDoc (isJsonLd : Json → Prop) (n : SNode) : Prop :=
  ∃ j, loadDoc basicBuilder n = .ok j ∧ isJsonLd j ∧ loadDoc basicBuilder (dumpNode j) = .ok j

/-- §5 `profile-error`: "A YAML-LD document that does not satisfy Conformance". -/
def profileCheck (isJsonLd : Json → Prop) (n : SNode) : Prop := ¬ BasicProfileDoc isJsonLd n

/-- §2.2 test-suite conformance, schematically: an implementation (a loader) passes every test
of the YAML-LD, JSON-LD API and JSON-LD Framing suites except those whose `processingMode`
option is `json-ld-1.0`.  The suites and the pass relation are PARAMETERS. -/
structure TestCase where
  id : String
  processingMode10 : Bool

/-- §2.2. -/
def SuiteConformant {Impl : Type} (passes : Impl → TestCase → Prop) (suites : List TestCase)
    (impl : Impl) : Prop :=
  ∀ t ∈ suites, t.processingMode10 = false → passes impl t

/-! ## Extended-profile note: directives on output -/

/-- A `%YAML` directive line `%YAML major.minor`, as `(major, minor)`. -/
def yamlDirectiveVersion? (d : String) : Option (Nat × Nat) :=
  let cs := d.toList
  if cs.take 6 = "%YAML ".toList then
    let rest := (cs.drop 6).filter (fun c => !isWs c)
    let a := rest.takeWhile Char.isDigit
    let r2 := rest.drop a.length
    match r2 with
    | '.' :: r3 =>
      let b := r3.takeWhile Char.isDigit
      if a ≠ [] ∧ b ≠ [] ∧ r3.drop b.length = [] then
        some (a.foldl (fun n c => n * 10 + (c.toNat - 48)) 0, b.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)
      else none
    | _ => none
  else none

/-- Note, serialization: "processors MAY use YAML directives, including TAG directives, and
Document markers ... if the processingMode API parameter is `yaml-ld-extended`, the document
SHOULD use the `%YAML` directive with version set to at least `1.2`.  ... the document MAY use a
`%TAG` directive".  The SHOULD as a predicate on a presentation document (the MAY about `%TAG`
and directives in the basic profile restricts nothing). -/
def DirectivesRecommendedB (p : Profile) (d : PDoc) : Bool :=
  p != .extended || d.directives.any (fun x => match yamlDirectiveVersion? x with
    | some (a, b) => decide (a > 1 ∨ (a = 1 ∧ b ≥ 2))
    | none => false)

/-- The SHOULD as a proposition. -/
def DirectivesRecommended (p : Profile) (d : PDoc) : Prop := DirectivesRecommendedB p d = true

/-- Checks of `DirectivesRecommended`. -/
theorem directives_recommended :
    DirectivesRecommendedB .extended ⟨["%YAML 1.2", "%TAG !xsd! http://www.w3.org/2001/XMLSchema%23"], default⟩ = true ∧
    DirectivesRecommendedB .extended ⟨["%YAML 1.1"], default⟩ = false ∧
    DirectivesRecommendedB .extended ⟨[], default⟩ = false ∧
    DirectivesRecommendedB .extended ⟨["%YAML 2.0"], default⟩ = true ∧
    DirectivesRecommendedB .basic ⟨[], default⟩ = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd
