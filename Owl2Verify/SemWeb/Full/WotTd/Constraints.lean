import Owl2Verify.SemWeb.Full.WotTd.Classes
/-!
  Owl2Verify.SemWeb.Full.WotTd.Constraints

  WoT Thing Description 1.1: every constraint stated in the prose of 5.3 and 6 (beyond the
  tables), as decidable checks on the JSON serialisation, and Minimal Validation (6.5.1) as
  their conjunction with the table check.  Recommendations (SHOULD / RECOMMENDED) are separate
  checks, never part of `minimalValid`.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- What the document delegates: URI syntax (RFC 3986), RFC 3339 date-time, BCP 47 language
tags, the security scheme names introduced by TD Context Extensions (5.3.3.1, 7.3), the test for
"keys, passwords, or other sensitive information directly providing access" (5.3.3.1), and the
Vocabulary membership of names (5.2). -/
structure Params where
  isUri : String → Bool
  isDateTime : String → Bool
  isLangTag : String → Bool
  extSchemes : List String := []
  isSecret : String → Json → Bool := fun _ _ => false
  isVocab : String → Bool := fun t => tdVocabulary.contains t

/-- The Instance Relation parameters induced by `Params` (6.1 lexical forms). -/
def Params.inst (P : Params) : InstParams :=
  { lex := lexJson P.isUri P.isDateTime, isVocab := P.isVocab }

/-! ## Navigation -/

/-- The three kinds of Interaction Affordance (5.3.1.2). -/
inductive AffKind where
  | property | action | event
  deriving DecidableEq, Repr

/-- The Thing-level member holding affordances of each kind. -/
def AffKind.member : AffKind → String
  | .property => "properties"
  | .action => "actions"
  | .event => "events"

/-- All Interaction Affordances of a TD with their kind and name. -/
def affordances (td : Json) : List (AffKind × String × Json) :=
  [AffKind.property, .action, .event].flatMap (fun k => (td.mapAt k.member).map (fun p => (k, p.1, p.2)))

/-- The `op` values of a form ("string or Array of string"); `[]` when absent. -/
def formOps (f : Json) : List String := f.strsAt "op"

/-- Every form of the TD with the affordance it belongs to (`none`: Thing level). -/
def allForms (td : Json) : List (Option (AffKind × String × Json) × Json) :=
  (td.arrAt "forms").map (fun f => (none, f)) ++
  (affordances td).flatMap (fun a => (a.2.2.arrAt "forms").map (fun f => (some a, f)))

/-- The security scheme definitions. -/
def secDefs (td : Json) : List (String × Json) := td.mapAt "securityDefinitions"

/-! ## 5.3.1.1 Thing: `@context` -/

/-- 5.3.1.1 / 6.3.1: "@context ... MUST contain the anyURI https://www.w3.org/2022/wot/td/v1.1"
("a value of type string or array that equals or respectively contains" it). -/
def ctxHasTd11 (td : Json) : Bool :=
  match td.get? "@context" with
  | some (.str c) => c == td11Context
  | some (.arr xs) => xs.any (fun x => Json.beq x (.str td11Context))
  | _ => false

/-- 5.3.1.1 "When there are possibly TD 1.0 consumers the anyURI https://www.w3.org/2019/wot/td/v1
MUST be the first entry and the https://www.w3.org/2022/wot/td/v1.1 MUST be the second entry." -/
def ctxForTd10Consumers (td : Json) : Bool :=
  match td.get? "@context" with
  | some (.arr (.str c0 :: .str c1 :: _)) => c0 == td10Context && c1 == td11Context
  | _ => false

/-- The condition of 5.3.1.1 for a TD, given whether TD 1.0 consumers are possible (a property of
the deployment, hence a parameter). -/
def ctxTd10Rule (possiblyTd10 : Bool) (td : Json) : Bool := !possiblyTd10 || ctxForTd10Consumers td

/-- 5.3.1.1 "When @context is an Array, the anyURI https://www.w3.org/2022/wot/td/v1.1 MAY be
followed by elements of type anyURI or type Map in any order": every element is a string or a
JSON object. -/
def ctxArrayElemsOk (P : Params) (td : Json) : Bool :=
  match td.get? "@context" with
  | some (.arr xs) => xs.all (fun x => match x with
      | .str s => P.isUri s
      | .obj _ => true
      | _ => false)
  | _ => true

/-- 5.3.1.1 "it is RECOMMENDED to include only one Map with all the name-value pairs in the
@context Array". -/
def ctxOneMap (td : Json) : Bool :=
  match td.get? "@context" with
  | some (.arr xs) => (xs.filter Json.isObj).length ≤ 1
  | _ => true

/-- 5.3.1.1 "Maps contained in an @context Array MAY contain name-value pairs, where the value is
a namespace identifier of type anyURI and the name a Term or prefix": the prefix definitions of
the Maps (keywords starting with `@` excluded). -/
def ctxPrefixes (td : Json) : List (String × String) :=
  match td.get? "@context" with
  | some (.arr xs) => xs.flatMap (fun x => x.members.filterMap (fun p =>
      if startsWith p.1 "@" then none else p.2.getStr?.map (fun v => (p.1, v))))
  | _ => []

/-- The default language: `@language` of a Map in the `@context` Array. -/
def ctxLanguage (td : Json) : Option String :=
  match td.get? "@context" with
  | some (.arr xs) => (xs.filterMap (fun x => x.strAt? "@language")).head?
  | _ => none

/-- 5.3.1.1 "One Map contained in an @context Array SHOULD contain a name-value pair that defines
the default language ... the value is a well-formed language tag as defined by [BCP47]". -/
def ctxLanguageOk (P : Params) (td : Json) : Bool :=
  match ctxLanguage td with
  | some l => P.isLangTag l
  | none => false

/-- 6.3.2 "@direction with the string values "ltr", "rtl" and null value null MAY be used inside
the @context": when present, the value is one of those. -/
def ctxDirectionOk (td : Json) : Bool :=
  match td.get? "@context" with
  | some (.arr xs) => xs.all (fun x => match x.get? "@direction" with
      | some (.str d) => d == "ltr" || d == "rtl"
      | some .null => true
      | some _ => false
      | none => true)
  | _ => true

/-! ## 5.3.1.1 Thing-level forms (meta-interactions) -/

/-- 5.3.1.1 the operation types allowed in Thing-level forms. -/
def metaOps : List String :=
  ["readallproperties", "writeallproperties", "readmultipleproperties", "writemultipleproperties",
   "observeallproperties", "unobserveallproperties", "queryallactions", "subscribeallevents",
   "unsubscribeallevents"]

/-- 5.3.1.1 "When the forms Array of a Thing instance contains Form instances, it MUST contain op
member with the string values assigned to the name op, either directly or within an Array, MUST
be one of the following operation types". -/
def thingFormsOk (td : Json) : Bool :=
  (td.arrAt "forms").all (fun f => f.has "op" && !(formOps f).isEmpty && (formOps f).all metaOps.contains)

/-- 5.3.1.1 "The data schema for each of the property meta-interactions is constructed by
combining the data schemas of each PropertyAffordance instance in a single ObjectSchema instance,
where the properties Map ... contains each data schema ... identified by the name": the data
schema part of a Property is the Property without its InteractionAffordance-only and
PropertyAffordance-only terms (`forms`, `uriVariables`, `observable`). -/
def metaPropertySchema (td : Json) : Json :=
  .obj [("type", .str "object"),
        ("properties", .obj ((td.mapAt "properties").map (fun p =>
          (p.1, ((p.2.erase "forms").erase "uriVariables").erase "observable"))))]

/-- 5.3.1.1 "If not specified otherwise ... the request data of the readmultipleproperties
operation is an Array that contains the intended PropertyAffordances instance names". -/
def readMultipleRequest (names : List String) : Json := .arr (names.map Json.str)

/-! ## 5.3.1.2-5.3.1.5 Interaction Affordances -/

/-- 5.3.1.2 `forms`: "The array cannot be empty"; 6.3.5-6.3.7 "MUST be serialized as a JSON
array containing one or more JSON object serializations". -/
def affFormsNonEmpty (td : Json) : Bool :=
  (affordances td).all (fun a => match a.2.2.get? "forms" with
    | some (.arr (x :: xs)) => (x :: xs).all Json.isObj
    | _ => false)

/-- 5.3.1.1 / 5.3.1.2 "The individual variables DataSchema cannot be an ObjectSchema or an
ArraySchema". -/
def uriVarsScalar (vars : List (String × Json)) : Bool :=
  vars.all (fun p => match p.2.strAt? "type" with
    | some t => t != "object" && t != "array"
    | none => true)

/-- uriVariables of the Thing and of every affordance are scalar. -/
def uriVariablesOk (td : Json) : Bool :=
  uriVarsScalar (td.mapAt "uriVariables") &&
  (affordances td).all (fun a => uriVarsScalar (a.2.2.mapAt "uriVariables"))

/-- 5.3.1.1 "If the same variable is both declared in Thing level uriVariables and in Interaction
Affordance level, the Interaction Affordance level variable takes precedence." -/
def effectiveUriVar (td aff : Json) (v : String) : Option Json :=
  match (aff.mapAt "uriVariables").find? (·.1 == v) with
  | some p => some p.2
  | none => ((td.mapAt "uriVariables").find? (·.1 == v)).map (·.2)

/-- 5.3.1.3-5.3.1.5 the `op` values allowed in forms of each affordance kind. -/
def AffKind.allowedOps : AffKind → List String
  | .property => ["readproperty", "writeproperty", "observeproperty", "unobserveproperty"]
  | .action => ["invokeaction", "queryaction", "cancelaction"]
  | .event => ["subscribeevent", "unsubscribeevent"]

/-- 5.3.1.3 "the value assigned to op MUST be one of readproperty, writeproperty, observeproperty,
unobserveproperty or an Array containing a combination of these terms", likewise 5.3.1.4 and
5.3.1.5. -/
def affOpsOk (td : Json) : Bool :=
  (affordances td).all (fun a => (a.2.2.arrAt "forms").all (fun f => (formOps f).all a.1.allowedOps.contains))

/-- 5.3.4.2 "operations types MUST be restricted to the values in the table below" (Table 27). -/
def opsWellKnown (td : Json) : Bool :=
  (allForms td).all (fun p => (formOps p.2).all opTypes.contains)

/-- 5.3.1.6 "It is recommended that the values within instances and model of the VersionInfo
Class follow the semantic versioning pattern, where a sequence of three numbers separated by a
dot" (read with the grammar of [SEMVER] 2.0.0: no leading zeros, optional pre-release `-...` and build
`+...` suffixes). -/
def isSemver (s : String) : Bool :=
  let isAlnumDash (c : Char) : Bool := isDigitC c || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '-'
  -- SemVer 2.0.0 `<numeric identifier>`: "0" or a digit string without leading zero
  let numId (l : List Char) : Bool := allDigitsL l && (l == ['0'] || l.head? != some '0')
  -- SemVer 2.0.0 pre-release identifier: numeric identifier, or alphanumerics with a non-digit
  let preId (l : List Char) : Bool :=
    !l.isEmpty && l.all isAlnumDash && (if l.all isDigitC then numId l else true)
  let buildId (l : List Char) : Bool := !l.isEmpty && l.all isAlnumDash
  let cs := s.toList
  let (rest, build) := match cs.splitAt (cs.findIdx (· == '+')) with
    | (a, []) => (a, none)
    | (a, _ :: b) => (a, some b)
  let (core, pre) := match rest.splitAt (rest.findIdx (· == '-')) with
    | (a, []) => (a, none)
    | (a, _ :: b) => (a, some b)
  (match splitCharL '.' core with
    | [a, b, c] => numId a && numId b && numId c
    | _ => false) &&
  (pre.all fun p => (splitCharL '.' p).all preId) &&
  (build.all fun b => (splitCharL '.' b).all buildId)

/-- The recommendation of 5.3.1.6 on a TD's `version`. -/
def versionSemverOk (td : Json) : Bool :=
  match td.get? "version" with
  | some v => (v.strAt? "instance").all isSemver && (v.strAt? "model").all isSemver
  | none => true

example : isSemver "1.0.0" = true ∧ isSemver "1.0.0-alpha.1+build.5" = true ∧
    isSemver "1.0.0+20130313144700" = true ∧ isSemver "1.0" = false ∧ isSemver "01.0.0" = false ∧
    isSemver "1.0.0-01" = false ∧ isSemver "1.0.0-" = false ∧ isSemver "1.0.0-a..b" = false ∧
    isSemver "1.0.0-x-y-z.--" = true ∧ isSemver "1.2.3.4" = false := by decide +kernel

/-! ## 5.3.1.7 MultiLanguage and 6.3.2 Human-Readable Metadata -/

mutual
/-- Every JSON object anywhere in a value (pre-order), as member lists. -/
def objectsIn : Json → List (List (String × Json))
  | .obj kvs => kvs :: objectsInO kvs
  | .arr xs => objectsInL xs
  | _ => []
/-- Objects in array elements. -/
def objectsInL : List Json → List (List (String × Json))
  | [] => []
  | x :: xs => objectsIn x ++ objectsInL xs
/-- Objects in member values. -/
def objectsInO : List (String × Json) → List (List (String × Json))
  | [] => []
  | (_, v) :: rest => objectsIn v ++ objectsInO rest
end

/-- Every value of a member named `k` anywhere in the TD. -/
def valuesNamed (k : String) (j : Json) : List Json :=
  (objectsIn j).flatMap (fun kvs => (kvs.filter (·.1 == k)).map (·.2))

/-- The MultiLanguage objects of a TD (values of `titles` and `descriptions`). -/
def multiLanguageObjects (td : Json) : List Json := valuesNamed "titles" td ++ valuesNamed "descriptions" td

/-- 5.3.1.7 "Each name of the MultiLanguage Map MUST be a language tag as defined in [BCP47].
Each value of the MultiLanguage Map MUST be of type string."  6.3.2 "All name-value pairs of a
MultiLanguage Map MUST be serialized as members of a JSON object". -/
def multiLanguageOk (P : Params) (td : Json) : Bool :=
  (multiLanguageObjects td).all (fun m => m.isObj && m.members.all (fun p => P.isLangTag p.1 && p.2.isStr))

/-- 6.3.2 "All MultiLanguage object within a TD document SHOULD contain the same set of language
members." -/
def multiLanguageSameSet (td : Json) : Bool :=
  match multiLanguageObjects td with
  | [] => true
  | m :: ms => ms.all (fun m' => m'.keys.all m.keys.contains && m.keys.all m'.keys.contains)

/-- 6.3.2 "When title and titles or description and descriptions are present in a TD document,
each title and description member SHOULD have a corresponding titles and descriptions member,
respectively" (checked per JSON object, when the document uses the plural form at all). -/
def titleTitlesCorrespond (td : Json) : Bool :=
  let objs := objectsIn td
  let usesTitles := objs.any (fun kvs => kvs.any (·.1 == "titles"))
  let usesDescs := objs.any (fun kvs => kvs.any (·.1 == "descriptions"))
  objs.all (fun kvs =>
    (!usesTitles || !kvs.any (·.1 == "title") || kvs.any (·.1 == "titles")) &&
    (!usesDescs || !kvs.any (·.1 == "description") || kvs.any (·.1 == "descriptions")))

/-- 6.3.2 "In cases where the default language has been negotiated, an @language member MUST be
present"; whether negotiation took place is a parameter. -/
def negotiatedLanguageOk (negotiated : Bool) (td : Json) : Bool :=
  !negotiated || (ctxLanguage td).isSome

/-- 6.3.2 "When the default language has been negotiated successfully, TD documents SHOULD include
the appropriate matching values for the members title and description in preference to
MultiLanguage objects in titles and descriptions members": after a successful negotiation the
document has a plain string `title` and uses no `titles` / `descriptions` MultiLanguage object. -/
def negotiatedPrefersPlain (negotiated : Bool) (td : Json) : Bool :=
  !negotiated || ((match td.get? "title" with | some (.str _) => true | _ => false) &&
    (multiLanguageObjects td).isEmpty)

example : negotiatedPrefersPlain true (.obj [("title", .str "Lampe")]) = true ∧
    negotiatedPrefersPlain true (.obj [("title", .str "Lampe"),
      ("titles", .obj [("de", .str "Lampe")])]) = false ∧
    negotiatedPrefersPlain false (.obj [("titles", .obj [("de", .str "Lampe")])]) = true := by
  decide +kernel

/-! ## 5.3.2 Data schemas (structural conditions) -/

/-- 5.3.2.4 / 5.3.2.5 `multipleOf`: "The value must strictly greater than 0" (every
`multipleOf` member in the document). -/
def multipleOfPositive (td : Json) : Bool :=
  (valuesNamed "multipleOf" td).all (fun v => match v with
    | .num n => n.pos
    | _ => true)

/-! ## 5.3.3 Security -/

/-- 5.3.3.1 "The value assigned to the name scheme MUST be defined within a Vocabulary included in
the Thing Description, either in the standard Vocabulary ... or in a TD Context Extension". -/
def schemesDefined (P : Params) (td : Json) : Bool :=
  (secDefs td).all (fun d => match d.2.strAt? "scheme" with
    | some s => (schemeSubclasses.map (·.1)).contains s || P.extSchemes.contains s
    | none => false)

/-- 5.3.3.1 "any keys, passwords, or other sensitive information directly providing access MUST
NOT be stored in the TD" (`P.isSecret` decides what is sensitive). -/
def noSecrets (P : Params) (td : Json) : Bool :=
  (secDefs td).all (fun d => d.2.members.all (fun p => !P.isSecret p.1 p.2))

/-- The `in` value of a scheme with its Default Value (5.4) where one exists. -/
def schemeIn (sc : Json) : Option String :=
  match sc.strAt? "in" with
  | some v => some v
  | none => match sc.strAt? "scheme" with
    | some "basic" => some "header"
    | some "digest" => some "header"
    | some "apikey" => some "query"
    | some "bearer" => some "header"
    | _ => none

/-- 5.3.3.1 body: "the value of name MUST be in the form of a JSON pointer [RFC6901] relative to
the root of the input DataSchema ... this value should not start with #". -/
def bodyNamesOk (td : Json) : Bool :=
  (secDefs td).all (fun d =>
    schemeIn d.2 != some "body" ||
    (match d.2.strAt? "name" with
     | some n => (parsePointer n).isSome
     | none => true))

/-- 5.3.3.1 auto: "If a value of auto is set for the in field of a SecurityScheme, then the name
field SHOULD NOT be set." -/
def autoNoName (td : Json) : Bool :=
  (secDefs td).all (fun d => schemeIn d.2 != some "auto" || !d.2.has "name")

/-- URI variable names declared by security schemes (`in` = `uri`, name given). -/
def securityUriVars (td : Json) : List (String × String) :=
  (secDefs td).filterMap (fun d =>
    if schemeIn d.2 == some "uri" then (d.2.strAt? "name").map (fun n => (d.1, n)) else none)

/-- 5.3.3.1 "The names of URI variables declared in a SecurityScheme MUST be distinct from all
other URI variables declared in the TD." -/
def securityUriVarsDistinct (td : Json) : Bool :=
  let other := (td.mapAt "uriVariables").map (·.1) ++
    (affordances td).flatMap (fun a => (a.2.2.mapAt "uriVariables").map (·.1))
  let sec := (securityUriVars td).map (·.2)
  sec.all (fun n => !other.contains n) && sec.eraseDups.length == sec.length

/-- 5.3.3.4 / Table 17: "Exactly one of either oneOf or allOf vocabulary terms MUST be included",
each an "Array of two or more strings identifying other named security scheme definitions". -/
def comboOk (td : Json) : Bool :=
  let names := (secDefs td).map (·.1)
  (secDefs td).all (fun d =>
    d.2.strAt? "scheme" != some "combo" ||
    ((d.2.has "oneOf" != d.2.has "allOf") &&
     (match d.2.get? "oneOf" with
      | some v => (match v.strOrArr with
        | some ns => decide (2 ≤ ns.length) && ns.all names.contains && v.isArr
        | none => false)
      | none => true) &&
     (match d.2.get? "allOf" with
      | some v => (match v.strOrArr with
        | some ns => decide (2 ≤ ns.length) && ns.all names.contains && v.isArr
        | none => false)
      | none => true)))

/-- 5.3.3.10 "For the code flow both authorization and token vocabulary terms MUST be included.
For the client flow token vocabulary term MUST be included.  For the client flow authorization
vocabulary term MUST NOT be included." -/
def oauth2FlowsOk (td : Json) : Bool :=
  (secDefs td).all (fun d =>
    d.2.strAt? "scheme" != some "oauth2" ||
    (match d.2.strAt? "flow" with
     | some "code" => d.2.has "authorization" && d.2.has "token"
     | some "client" => d.2.has "token" && !d.2.has "authorization"
     | _ => true))

/-- 6.3.4 / Form `security`: the effective security names of a form -- form-level `security`
"overrides (i.e., completely replace) all definitions activated at the Thing level". -/
def effectiveSecurity (td f : Json) : List String :=
  if f.has "security" then f.strsAt "security" else td.strsAt "security"

/-- 6.3.4 "At least one security definition MUST be activated through the security member at the
Thing level"; every name used in a `security` member is "chosen from those defined in
securityDefinitions" (Thing and forms). -/
def securityActivated (td : Json) : Bool :=
  let names := (secDefs td).map (·.1)
  !(td.strsAt "security").isEmpty && (td.strsAt "security").all names.contains &&
  (allForms td).all (fun p => (p.2.strsAt "security").all names.contains)

/-- 6.3.4.1 "the use of an array with multiple elements to combine security schemes in a security
element is now deprecated, instead a ComboSecurityScheme SHOULD be used". -/
def noDeprecatedSecurityArray (td : Json) : Bool :=
  (td.strsAt "security").length ≤ 1 && (allForms td).all (fun p => (p.2.strsAt "security").length ≤ 1)

/-- The scheme definitions reachable from a list of names through combos (fuel: number of
definitions). -/
def reachableSchemes (defs : List (String × Json)) : Nat → List String → List (String × Json)
  | 0, _ => []
  | n + 1, names => names.flatMap (fun nm => match defs.find? (·.1 == nm) with
    | some d =>
      if d.2.strAt? "scheme" == some "combo" then
        d :: reachableSchemes defs n (d.2.strsAt "oneOf" ++ d.2.strsAt "allOf")
      else [d]
    | none => [])

/-- 5.3.3.1 uri: "The URIs provided in interactions where a security scheme using uri as the value
for in MUST be a URI template including the defined variable." -/
def uriSchemeTemplatesOk (td : Json) : Bool :=
  (allForms td).all (fun p =>
    let active := reachableSchemes (secDefs td) ((secDefs td).length + 1) (effectiveSecurity td p.2)
    active.all (fun d => schemeIn d.2 != some "uri" ||
      (match d.2.strAt? "name", p.2.strAt? "href" with
       | some n, some h => (templateVars h).contains n
       | _, _ => false)))

/-- 5.3.3.10 / 5.3.4.2 `scopes`: "The values associated with a form SHOULD be chosen from those
defined in an OAuth2SecurityScheme active on that form." -/
def formScopesOk (td : Json) : Bool :=
  (allForms td).all (fun p =>
    let active := reachableSchemes (secDefs td) ((secDefs td).length + 1) (effectiveSecurity td p.2)
    let oauth := active.filter (fun d => d.2.strAt? "scheme" == some "oauth2")
    (p.2.strsAt "scopes").all (fun sc => oauth.any (fun d => (d.2.strsAt "scopes").contains sc)))

/-! ## 5.3.4 Hypermedia controls -/

/-- 5.3.4.1 `hreflang`: "The value of this must be a valid language tag [BCP47]". -/
def hreflangOk (P : Params) (td : Json) : Bool :=
  (td.arrAt "links").all (fun l => (l.strsAt "hreflang").all P.isLangTag)

/-- 5.3.4.1 `sizes`: "The value pattern follows {Height}x{Width} (e.g., "16x16", "16x16 32x32")". -/
def sizesPatternOk (s : String) : Bool :=
  (splitCharL ' ' s.toList).all (fun w => match splitCharL 'x' w with
    | [h, v] => allDigitsL h && allDigitsL v
    | _ => false)

/-- 5.3.4.1 `sizes` "Only applicable for relation type "icon"" and follows the pattern. -/
def linkSizesOk (td : Json) : Bool :=
  (td.arrAt "links").all (fun l => match l.strAt? "sizes" with
    | some s => l.strAt? "rel" == some "icon" && sizesPatternOk s
    | none => true)

/-- Number of links with relation `r`. -/
def relCount (td : Json) (r : String) : Nat := ((td.arrAt "links").filter (fun l => l.strAt? "rel" == some r)).length

/-- Table 25 occurrences (a recommendation): relation types with occurrence 0..1 occur at most
once. -/
def relOccurrencesOk (td : Json) : Bool :=
  bestPracticeRelations.all (fun p => match p.2 with
    | some m => decide (relCount td p.1 ≤ m)
    | none => true)

/-- 9.4 "The links array MUST use the entry with "rel": "type" a maximum of once." -/
def relTypeAtMostOnce (td : Json) : Bool := decide (relCount td "type" ≤ 1)

/-- 5.3.4.4 `schema`: "the name of a previous definition given in a schemaDefinitions map must be
used". -/
def additionalSchemasDefined (td : Json) : Bool :=
  let names := (td.mapAt "schemaDefinitions").map (·.1)
  (allForms td).all (fun p => (p.2.arrAt "additionalResponses").all (fun r =>
    (r.strAt? "schema").all names.contains))

/-- 6.3.9.3 "If present, the value assigned to response in an instance of Form MUST be a JSON
object.  If present, the response object MUST contain a contentType member". -/
def responsesOk (td : Json) : Bool :=
  (allForms td).all (fun p => match p.2.get? "response" with
    | some r => r.isObj && r.has "contentType"
    | none => true)

/-- 8.3.1 "In the case of a forms entry that has multiple op values the usage of the
htv:methodName is not permitted." -/
def noMethodWithMultipleOps (td : Json) : Bool :=
  (allForms td).all (fun p => decide ((formOps p.2).length ≤ 1) || !p.2.has "htv:methodName")

/-! ## 6.3.9.1 uriVariables -/

/-- 6.3.9.1 "the URI Template variables MUST be collected in the JSON-object based uriVariables
member either in the Thing level or in Interaction Affordance level".  With
`allowSecurityVars`, names declared by `uri` security schemes (5.3.3.1, Examples 20-21) also
count. -/
def templateVarsDeclared (allowSecurityVars : Bool) (td : Json) : Bool :=
  let secVars := if allowSecurityVars then (securityUriVars td).map (·.2) else []
  (allForms td).all (fun p =>
    let declared := (td.mapAt "uriVariables").map (·.1) ++ secVars ++
      (match p.1 with
       | some a => (a.2.2.mapAt "uriVariables").map (·.1)
       | none => [])
    (templateVars ((p.2.strAt? "href").getD "")).all declared.contains)

/-! ## 6 Representation format -/

/-- 6 "TDs MUST be encoded using UTF-8 [RFC3629].  Implementations MUST NOT add a byte order
mark (U+FEFF) to the beginning of a TD document." -/
def documentBytesOk (bytes : List Nat) : Bool := validUtf8 bytes && !hasBom bytes

/-- 6.1 "Values that are of type dateTime SHOULD use the literal Z representing the UTC time zone
instead of an offset" (`created`, `modified`). -/
def dateTimesUseZ (td : Json) : Bool :=
  ["created", "modified"].all (fun k => (td.strAt? k).all (fun s => s.toList.getLast? == some 'Z'))

/-- 6.3.1 "The root element of a TD Serialization MUST be a JSON object that includes a member with
the name @context ..."; "All values assigned to version, securityDefinitions, descriptions,
schemaDefinitions, uriVariables, properties, actions, and events ... MUST be serialized as JSON
objects"; links and forms "as JSON arrays containing JSON objects"; security "as JSON string or
as JSON array whose elements are JSON strings". -/
def rootShapeOk (td : Json) : Bool :=
  td.isObj && ctxHasTd11 td &&
  ["version", "securityDefinitions", "descriptions", "schemaDefinitions", "uriVariables",
   "properties", "actions", "events"].all (fun k => (td.get? k).all Json.isObj) &&
  ["links", "forms"].all (fun k => (td.get? k).all (fun v => v.isArr && v.elems.all Json.isObj)) &&
  (td.get? "security").all (fun v => v.strOrArr.isSome)

/-- No JSON object of the document has two members with the same name (5.2: "they are generally
not considered"; RFC 8259 §4 "names within an object SHOULD be unique"). -/
def noDuplicateMembers (td : Json) : Bool :=
  (objectsIn td).all (fun kvs => (kvs.map (·.1)).eraseDups.length == kvs.length)

/-! ## 6.5.1 Minimal Validation -/

/-- 6.5.1 Minimal Validation: "all assertions implied by normative tables in this document, and
those that can be checked by looking only at the TD itself" (the conjunction of the table check
and every MUST-level check of this file that needs only the TD). -/
def minimalValid (P : Params) (td : Json) : Bool :=
  jsonInstance P.inst tdModel td "Thing" &&
  rootShapeOk td && ctxArrayElemsOk P td && thingFormsOk td && affFormsNonEmpty td &&
  uriVariablesOk td && affOpsOk td && opsWellKnown td && multiLanguageOk P td &&
  multipleOfPositive td && schemesDefined P td && noSecrets P td && bodyNamesOk td &&
  securityUriVarsDistinct td && comboOk td && oauth2FlowsOk td && securityActivated td &&
  uriSchemeTemplatesOk td && hreflangOk P td && relTypeAtMostOnce td &&
  additionalSchemasDefined td && responsesOk td && noMethodWithMultipleOps td &&
  templateVarsDeclared true td

/-- The recommendations (SHOULD / RECOMMENDED) that can be checked on the TD alone. -/
def recommendationsMet (P : Params) (td : Json) : Bool :=
  ctxOneMap td && ctxLanguageOk P td && versionSemverOk td && multiLanguageSameSet td &&
  titleTitlesCorrespond td && autoNoName td && noDeprecatedSecurityArray td && formScopesOk td &&
  linkSizesOk td && relOccurrencesOk td && dateTimesUseZ td

end Owl2Verify.SemWeb.Full.WotTd
