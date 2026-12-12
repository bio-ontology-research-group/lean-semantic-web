import Owl2Verify.SemWeb.Full.ActivityStreams.Context
/-!
# Activity Streams 2.0: conformance of documents (Core 2, 4, 5, 9.1 and the Vocabulary tables)

Core 9.1: "Conforming documents are those that comply with all the conformance criteria for
documents." This file turns every document-level criterion of Core and of the Vocabulary into a
clause (`Code`) with its section, strength and quote, and defines the interpreter `checkDoc`
that walks a JSON document and reports the clauses it violates.

How a key is read: through the context in force (`activeContext`, Core 2.1), so that `name`,
`as:name` and an alias defined in a local context all mean `https://www.w3.org/ns/activitystreams#name`,
and `nameMap` is read as the language-map form of the same property (Core 4.7). Keys that do not
expand to a vocabulary property are extensions (Core 5) and are not examined further.

Severity: `must` for MUST / MUST NOT / REQUIRED (and the lower-case "must" of Core 9.1, see the
coverage file), `should` for SHOULD / SHOULD NOT, and `domain` for a property used on a typed node
whose types are outside the property's "Domain" row (the reading of the errata, which calls such
uses "not allowed").

Modelling notes: the walk uses fuel `docFuel` (nesting depth 16); nested `@context` values inside
nodes are not processed; JSON-LD processing beyond the context (compaction, expansion of values)
is not run, so the Core 2.1 requirement of consistency with the compaction algorithm is checked
only through its syntactic consequences listed here.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- Severity of a clause. -/
inductive Sev where
  | must
  | should
  | domain
deriving DecidableEq, Repr

/-- The document-level clauses. -/
inductive Code where
  | rootNotObject
  | notUtf8
  | emptyArray
  | contextBadValue
  | contextNoNormative
  | contextOverride
  | relativeIri
  | badDateTime
  | linkAndObject
  | extTypeWithoutCore
  | extPropOverlap
  | summaryMarkup
  | linkNoHref
  | badLinkRel
  | intransitiveObject
  | itemsForm
  | orderedPageType
  | nlForm
  | nlMapKey
  | nlMapValue
  | languageUnmarked
  | compactIriValue
  | extNoContext
  | as1Term
  | as1Duplicates
  | noVocabTerm
  | idNotString
  | typeNotString
  | functionalMulti
  | rangeViolation
  | domainMismatch
  | badDuration
  | badNonNegInt
  | badFloat
  | badUnits
  | badHreflang
  | badMediaType
  | nameMarkup
  | questionAnyAndOne
deriving DecidableEq, Repr

/-- Section, strength and quote of each clause. -/
def Code.info : Code → String × Sev × String
  | .rootNotObject => ("Core 2", .must, "An Activity Streams Document is a JSON document whose root value is an Activity Streams Object of any type")
  | .notUtf8 => ("Core 2", .must, "Activity Streams 2.0 documents MUST be serialized using the UTF-8 character encoding.")
  | .emptyArray => ("Core 2", .must, "If a property has an array value, the absence of any items in that array MUST be represented by omitting the property entirely or by setting the value to null.")
  | .contextBadValue => ("Core 2.1", .must, "The value of the @context property is defined by the [JSON-LD] specification.")
  | .contextNoNormative => ("Core 2.1", .should, "Implementations producing Activity Streams 2.0 documents SHOULD include a @context property with a value that includes a reference to the normative Activity Streams 2.0 JSON-LD @context definition")
  | .contextOverride => ("Core 2.1", .must, "Implementations MAY augment the provided @context with additional @context definitions but MUST NOT override or change the normative context.")
  | .relativeIri => ("Core 2.2", .should, "Relative IRI (and URL) references SHOULD NOT be used within an Activity Streams 2.0 document")
  | .badDateTime => ("Core 2.3; Vocab 1.1", .must, "All properties with date and time values MUST conform to the \"date-time\" production in [RFC3339] with the one exception that seconds MAY be omitted.")
  | .linkAndObject => ("Core 4.2; Vocab 2", .must, "Note that the Link and Object types are disjoint from one another. That is, any given Object cannot also be a Link.")
  | .extTypeWithoutCore => ("Core 4.1, 4.3, 4.4", .must, "When an implementation uses an extension type that overlaps with a core vocabulary type, the implementation MUST also specify the core vocabulary type.")
  | .extPropOverlap => ("Core 4.1", .must, "Where such overlap exists, for the sake of consistent interoperability, implementations MUST favor the use of properties defined by the Activity Vocabulary.")
  | .summaryMarkup => ("Core 4.1.1", .should, "If there is no name property, the summary property SHOULD NOT include markup")
  | .linkNoHref => ("Core 4.2", .must, "The target URI of the Link is expressed using the required href property.")
  | .badLinkRel => ("Core 4.2; Vocab rel", .must, "Activity Streams 2.0 implementations MUST only use link relations that are syntactically valid in terms of both the [RFC5988] and [HTML5] definitions.")
  | .intransitiveObject => ("Core 4.5; Vocab 2", .must, "IntransitiveActivity objects do not have an object property.")
  | .itemsForm => ("Core 4.6", .should, "In the JSON serialization, the unordered items of a Collection are represented using the items property while ordered items are represented using the orderedItems property.")
  | .orderedPageType => ("Core 4.6.1", .should, "The pages of an OrderedCollection SHOULD be instances of OrderedCollectionPage.")
  | .nlForm => ("Core 4.7", .must, "Within the JSON serialization, they are expressed as either (1) a single JSON string or (2) a JSON object mapping well-formed [BCP47] Language-Tags to localized, equivalent translations of the same string value.")
  | .nlMapKey => ("Core 4.7", .must, "Every key in the object form MUST be a well-formed [BCP47] Language-Tag.")
  | .nlMapValue => ("Core 4.7", .must, "The associated values MUST be strings.")
  | .languageUnmarked => ("Core 4.8", .should, "Activity Streams 2.0 publishers SHOULD explicitly mark the language of natural language properties if they are known, using either map properties or a default language tag.")
  | .compactIriValue => ("Core 5.1", .should, "Compact URI use SHOULD be avoided in all cases other than property names and the value(s) of the type property.")
  | .extNoContext => ("Core 5", .should, "Implementations that publish Activity Streams 2.0 documents containing extension properties SHOULD provide a @context definition for all extensions.")
  | .as1Term => ("Core 1.2; Core 9.1", .must, "Conforming documents must not include deprecated or obsolete syntax from Activity Streams 1.0.")
  | .as1Duplicates => ("Core Appendix B", .should, "While the upstreamDuplicates and downstreamDuplicates properties MAY continue to be used, implementations SHOULD avoid them.")
  | .noVocabTerm => ("Core 9.1", .must, "Conforming documents must include properties and types from the Activity Vocabulary.")
  | .idNotString => ("Vocab id; Core 4.1", .must, "Provides the globally unique identifier for an Object or Link. Range: anyURI")
  | .typeNotString => ("Vocab type", .must, "Identifies the Object or Link type. Range: anyURI")
  | .functionalMulti => ("Vocab 4", .must, "Properties marked as being \"Functional\" can have only one value.")
  | .rangeViolation => ("Vocab 4", .must, "The \"Range\" indicates the type of value the property term can have.")
  | .domainMismatch => ("Vocab 4", .domain, "The \"Domain\" indicates the type of Object the property term applies to.")
  | .badDuration => ("Vocab duration", .must, "The value MUST be expressed as an xsd:duration as defined by [xmlschema11-2], section 3.3.6")
  | .badNonNegInt => ("Vocab 4", .must, "Range: xsd:nonNegativeInteger")
  | .badFloat => ("Vocab 4", .must, "Range: xsd:float (with the bounds of accuracy and radius)")
  | .badUnits => ("Vocab units", .must, "Range: \"cm\" | \"feet\" | \"inches\" | \"km\" | \"m\" | \"miles\" | xsd:anyURI")
  | .badHreflang => ("Vocab hreflang", .must, "Value MUST be a [BCP47] Language-Tag.")
  | .badMediaType => ("Vocab mediaType", .must, "Range: MIME Media Type")
  | .nameMarkup => ("Vocab name", .must, "A simple, human-readable, plain-text name for the object. HTML markup MUST NOT be included.")
  | .questionAnyAndOne => ("Vocab Question", .must, "Either of the anyOf and oneOf properties MAY be used to express possible answers, but a Question object MUST NOT have both properties.")

/-- Severity of a clause. -/
def Code.sev (c : Code) : Sev := c.info.2.1

/-! ## Parameters -/

/-- What the documents delegate: URI syntax (RFC 3986), HTML markup detection, the table of
extension types and properties that overlap with vocabulary terms (Core 4.1, 4.3, 4.4), extension
types defined as extensions of Link (Core 4), remote contexts (HTTP), and the reading of "change
the normative context" for `@vocab`. -/
structure Config where
  isUri : String → Bool
  hasMarkup : String → Bool
  overlapTypes : List (String × Cls)
  overlapProps : List (String × Term)
  extLinkTypes : List String
  remote : String → Option Ctx
  strictVocab : Bool

/-- A crude markup detector: `<` followed by a letter, `/` or `!`. -/
def defaultMarkup (s : String) : Bool :=
  let rec go : List Char → Bool
    | '<' :: c :: rest => isAlpha c || c == '/' || c == '!' || go (c :: rest)
    | _ :: rest => go rest
    | [] => false
  go s.toList

/-- The configuration used for the examples. The overlap table holds the three overlaps named in
the text: `gr:Location` with Place (Core 4.1), `vcard:Individual` with Person (Core 4.3),
`schema:LikeAction` with Like (Core 4.4). -/
def Config.std : Config where
  isUri := simpleUri
  hasMarkup := defaultMarkup
  overlapTypes := [("http://purl.org/goodrelations/v1#Location", .Place),
                   ("http://www.w3.org/2006/vcard/ns#Individual", .Person),
                   ("http://schema.org/LikeAction", .Like)]
  overlapProps := []
  extLinkTypes := []
  remote := noRemote
  strictVocab := false

/-! ## Reading a node -/

/-- The keys of a node with their reading: expanded IRI, definition, vocabulary property. -/
def readKeys (c : Ctx) : List (String × Json) → List (String × Json × String × Option TermDef × Option Term)
  | [] => []
  | (k, v) :: rest =>
    if k == "@context" then readKeys c rest
    else match resolveKey c k with
      | some (iri, d) => (k, v, iri, d, termOfIri iri) :: readKeys c rest
      | none => readKeys c rest

/-- The expanded type IRIs of a node (values of keys read as `@type`, vocabulary-relative). -/
def typeIris (c : Ctx) (j : Json) : List String :=
  match j with
  | .obj kvs => (readKeys c kvs).flatMap (fun r =>
      if r.2.2.1 == "@type" then
        (flat r.2.1).filterMap (fun v => match v with | .str s => some (expandIri c true s) | _ => none)
      else [])
  | _ => []
where flat := Json.flat

/-- The vocabulary types of a node. -/
def nodeClasses (c : Ctx) (j : Json) : List Cls := (typeIris c j).filterMap clsOfIri

/-- Core 4: "A JSON object in the Activity Streams 2.0 document is a Link if either: (a) the object
contains a type property whose value includes "Link" or (b) any of the types included in the value
of the type property are defined as extensions of Link ...; otherwise the JSON object is considered
an instance or extension of Object." -/
def isLinkNode (cfg : Config) (c : Ctx) (j : Json) : Bool :=
  (nodeClasses c j).any Cls.isLinkType || (typeIris c j).any (cfg.extLinkTypes.contains ·)

/-- The two kinds of JSON objects (Core 4). -/
inductive Kind where
  | object
  | link
deriving DecidableEq, Repr

/-- Core 4: every JSON object is either an Object or a Link. -/
def kindOf (cfg : Config) (c : Ctx) (j : Json) : Kind := if isLinkNode cfg c j then .link else .object

/-- Does the node use the vocabulary property `t` (with a non-null value)? -/
def usesTerm (rs : List (String × Json × String × Option TermDef × Option Term)) (t : Term) : Bool :=
  rs.any (fun r => r.2.2.2.2 == some t && (match r.2.1 with | .null => false | _ => true))

/-- Is the reading of a key the list container (`orderedItems`)? -/
def isListContainer (d : Option TermDef) : Bool := (d.bind (·.container)) == some "@list"

/-- Is the reading of a key the language-map container (`nameMap`, ...)? -/
def isLangContainer (d : Option TermDef) : Bool := (d.bind (·.container)) == some "@language"

/-! ## Values -/

/-- Codes for a string used as a reference (IRI) value: Core 5.1 compact IRIs and Core 2.2
relative references. -/
def iriRefCodes (c : Ctx) (s : String) : List Code :=
  match splitFirst ':' s.toList with
  | (pre, some suf) =>
    if pre != ['_'] && !hasPrefix "//" (String.ofList suf) && (c.defined (String.ofList pre)).isSome
    then [.compactIriValue] else (if hasScheme s then [] else [.relativeIri])
  | (_, none) => [.relativeIri]

/-- Is a range a reference range (admits a vocabulary type)? -/
def refRange (r : List RangeItem) : Bool :=
  r.any (fun i => match i with | .cls _ | .orderedList _ => true | _ => false)

/-- The classes a reference range admits. -/
def rangeClasses (r : List RangeItem) : List Cls :=
  r.flatMap (fun i => match i with | .cls c => [c] | .orderedList cs => cs | _ => [])

/-- Vocab 4 "Range" for an embedded node whose type is known: some type of the node is a
sub-type of some admitted type. -/
def classRangeOk (c : Ctx) (r : List RangeItem) (v : Json) : Bool :=
  let k := nodeClasses c v
  k.isEmpty || k.any (fun x => (rangeClasses r).any (subClassOf x))

/-- The float bounds of a range, if it is a float range. -/
def floatRange? : List RangeItem → Option (Option Dec × Option Dec)
  | [] => none
  | .float lo hi :: _ => some (lo, hi)
  | _ :: rest => floatRange? rest

/-- Does a decimal lie within optional inclusive bounds? -/
def inBounds (d : Dec) (lo hi : Option Dec) : Bool :=
  (match lo with | some l => l.le d | none => true) && (match hi with | some h => d.le h | none => true)

/-- One value of a vocabulary property (not an array). `rec` checks an embedded node. -/
def checkOne (cfg : Config) (c : Ctx) (rec : Json → List Code) (t : Term) (v : Json) : List Code :=
  let r := (termInfo t).range
  match t with
  | .id => match v with
    | .str s => if hasScheme s then [] else [.relativeIri]
    | _ => [.idNotString]
  | .type => match v with
    | .str _ => []
    | _ => [.typeNotString]
  | _ =>
    if refRange r then
      match v with
      | .str s =>
        -- the context coerces `closed` to xsd:dateTime: a string is a date-time
        if t == .closed then (if as2DateTime s then [] else [.badDateTime]) else iriRefCodes c s
      | .bool _ => if r.contains .boolean then [] else [.rangeViolation]
      | .obj _ => rec v ++ (if classRangeOk c r v then [] else [.rangeViolation])
      | _ => [.rangeViolation]
    else if r.contains .dateTime then
      match v with
      | .str s => if as2DateTime s then [] else [.badDateTime]
      | _ => [.badDateTime]
    else if r.contains .duration then
      match v with
      | .str s => if xsdDuration s then [] else [.badDuration]
      | _ => [.badDuration]
    else if r.contains .nonNegInt then
      match v with
      | .num d => if d.isInt && d.nonneg then [] else [.badNonNegInt]
      | _ => [.badNonNegInt]
    else match floatRange? r with
    | some (lo, hi) =>
      match v with
      | .num d => if inBounds d lo hi then [] else [.badFloat]
      | _ => [.badFloat]
    | none =>
      if r.contains .langString then
        match v with
        | .str s => (if t == .name && cfg.hasMarkup s then [.nameMarkup] else []) ++
            (if c.lang.isNone then [.languageUnmarked] else [])
        | _ => [.nlForm]
      else if r.contains .bcp47 then
        match v with
        | .str s => if bcp47 s then [] else [.badHreflang]
        | _ => [.badHreflang]
      else if r.contains .mime then
        match v with
        | .str s => if mimeType s then [] else [.badMediaType]
        | _ => [.badMediaType]
      else if r.contains .linkRel then
        match v with
        | .str s => if validLinkRel cfg.isUri s then [] else [.badLinkRel]
        | _ => [.badLinkRel]
      else if r.any (fun i => match i with | .unitLit _ => true | _ => false) then
        match v with
        | .str s => if unitLits.contains s || hasScheme s then [] else [.badUnits]
        | _ => [.badUnits]
      else
        match v with
        | .str s => if hasScheme s then [] else [.relativeIri]
        | _ => [.rangeViolation]

/-- A language map (Core 4.7): keys BCP47, values strings. -/
def checkLangMap (cfg : Config) (t : Term) (v : Json) : List Code :=
  match v with
  | .obj kvs => kvs.flatMap (fun kv =>
      (if bcp47 kv.1 then [] else [.nlMapKey]) ++
      (match kv.2 with
       | .str s => if t == .name && cfg.hasMarkup s then [.nameMarkup] else []
       | _ => [.nlMapValue]))
  | _ => [.nlForm]

/-- A property value: Core 2 empty arrays, Vocab 4 "Functional", then each value. -/
def checkValue (cfg : Config) (c : Ctx) (rec : Json → List Code) (t : Term) (d : Option TermDef)
    (v : Json) : List Code :=
  match v with
  | .arr [] => [.emptyArray]
  | .null => []
  | _ =>
    if isLangContainer d then checkLangMap cfg t v
    else
      let vs := Json.flat v
      (if t.functional && vs.length > 1 then [.functionalMulti] else []) ++
        vs.flatMap (checkOne cfg c rec t)

/-! ## Nodes -/

/-- Clauses about one node, other than its values. -/
def nodeLocal (cfg : Config) (c : Ctx) (j : Json) : List Code :=
  match j with
  | .obj kvs =>
    let rs := readKeys c kvs
    let ks := nodeClasses c j
    let tys := typeIris c j
    let has := usesTerm rs
    -- Core 4.2: Object and Link are disjoint
    (if ks.any (fun a => ks.any (fun b => disjointCls a b)) then [.linkAndObject] else []) ++
    -- Core 4.1, 4.3, 4.4: overlapping extension types need the core type
    (if cfg.overlapTypes.any (fun p => tys.contains p.1 && !ks.any (subClassOf · p.2))
      then [.extTypeWithoutCore] else []) ++
    -- Core 4.1: overlapping extension properties
    (if rs.any (fun r => cfg.overlapProps.any (fun p => p.1 == r.2.2.1 && !has p.2))
      then [.extPropOverlap] else []) ++
    -- Core 4.2: required href
    (if isLinkNode cfg c j && !has .href then [.linkNoHref] else []) ++
    -- Core 4.5
    (if ks.any (subClassOf · .IntransitiveActivity) && has .object then [.intransitiveObject] else []) ++
    -- Vocab Question
    (if ks.any (subClassOf · .Question) && has .anyOf && has .oneOf then [.questionAnyAndOne] else []) ++
    -- Vocab 4 Domain
    (if ks.isEmpty then [] else
      rs.filterMap (fun r => match r.2.2.2.2 with
        | some t => if t == .id || t == .type || ks.any (domainApplies · t) then none
          else some Code.domainMismatch
        | none => none)) ++
    -- Core 4.6: items / orderedItems
    (if ks.any (subClassOf · .OrderedCollection) &&
        rs.any (fun r => r.2.2.2.2 == some .items && !isListContainer r.2.2.2.1) then [.itemsForm]
     else if !ks.isEmpty && !ks.any (subClassOf · .OrderedCollection) &&
        rs.any (fun r => r.2.2.2.2 == some .items && isListContainer r.2.2.2.1) then [.itemsForm]
     else []) ++
    -- Core 4.6.1: pages of an OrderedCollection
    (if ks.any (subClassOf · .OrderedCollection) &&
        rs.any (fun r => [some Term.first, some .last, some .current, some .next, some .prev].contains r.2.2.2.2 &&
          (Json.flat r.2.1).any (fun p => p.isObj && !(nodeClasses c p).isEmpty &&
            !(nodeClasses c p).any (subClassOf · .OrderedCollectionPage)))
      then [.orderedPageType] else []) ++
    -- Core 4.1.1: summary without name
    (if !has .name && rs.any (fun r => r.2.2.2.2 == some .summary &&
          ((Json.flat r.2.1) ++ (match r.2.1 with | .obj kv => kv.map (·.2) | _ => [])).any
            (fun x => match x with | .str s => cfg.hasMarkup s | _ => false))
      then [.summaryMarkup] else []) ++
    -- Core 5: extension properties without a context definition expand to `_:` blank nodes
    (if rs.any (fun r => hasPrefix "_:" r.2.2.1) then [.extNoContext] else []) ++
    -- Core 1.2 / 9.1: AS1 syntax; Appendix B duplicates
    (if kvs.any (fun kv => ["displayName", "verb", "title", "objectType"].contains kv.1) then [.as1Term] else []) ++
    (if kvs.any (fun kv => ["upstreamDuplicates", "downstreamDuplicates"].contains kv.1) then [.as1Duplicates] else [])
  | _ => []

/-- The walk over nested nodes, with fuel (nesting depth). Values of extension properties are
not examined (Core 5: "MUST continue processing the items as if those properties were not
present"). -/
def checkNode (cfg : Config) (c : Ctx) : Nat → Json → List Code
  | 0, _ => []
  | n + 1, j =>
    match j with
    | .obj kvs =>
      nodeLocal cfg c j ++ (readKeys c kvs).flatMap (fun r =>
        match r.2.2.2.2 with
        | some t => checkValue cfg c (checkNode cfg c n) t r.2.2.2.1 r.2.1
        | none => [])
    | _ => []

/-- Nesting depth explored by `checkDoc`. -/
def docFuel : Nat := 16

/-- Clauses about the `@context` (Core 2.1). -/
def contextCodes (cfg : Config) (doc : Json) : List Code :=
  (match doc.get? "@context" with
   | some v => if ctxValueOk v then [] else [.contextBadValue]
   | none => []) ++
  (if includesNormative doc then [] else [.contextNoNormative]) ++
  (if overridesNormative cfg.strictVocab doc then [.contextOverride] else [])

/-- Core 9.1: the root node uses some vocabulary type or property other than `id` / `type`. -/
def usesVocabulary (c : Ctx) (doc : Json) : Bool :=
  match doc with
  | .obj kvs => !(nodeClasses c doc).isEmpty ||
      (readKeys c kvs).any (fun r => match r.2.2.2.2 with
        | some t => t != .id && t != .type
        | none => false)
  | _ => false

/-- The root node says something other than its `id`: a key other than `@context` that is not
read as `id` (a `type` with only extension values counts, as does an extension property). -/
def usesOther (c : Ctx) (doc : Json) : Bool :=
  match doc with
  | .obj kvs => (readKeys c kvs).any (fun r => r.2.2.2.2 != some .id)
  | _ => false

/-- The conformance check of a parsed document (Core 9.1). The clause "Conforming documents must
include properties and types from the Activity Vocabulary" is read together with Core 4.1 ("All
properties are optional (including the id and type)"): it is violated by a root node that uses
other vocabularies only (see the coverage file, Observations). -/
def checkDoc (cfg : Config) (doc : Json) : List Code :=
  match doc with
  | .obj _ =>
    let c := activeContext cfg.remote doc
    contextCodes cfg doc ++ (if usesOther c doc && !usesVocabulary c doc then [.noVocabTerm] else []) ++
      checkNode cfg c docFuel doc
  | _ => [.rootNotObject]

/-- The check of a serialized document: its bytes (Core 2, UTF-8) and its parse. -/
def checkSerialized (cfg : Config) (bytes : List Nat) (doc : Json) : List Code :=
  (if isUtf8 bytes then [] else [.notUtf8]) ++ checkDoc cfg doc

/-- The distinct clauses of a severity. -/
def ofSev (s : Sev) (cs : List Code) : List Code := (cs.filter (·.sev == s)).eraseDups

/-- MUST-level clauses violated by a document under the standard configuration. -/
def mustOf (doc : Json) : List Code := ofSev .must (checkDoc Config.std doc)
/-- SHOULD-level clauses. -/
def shouldOf (doc : Json) : List Code := ofSev .should (checkDoc Config.std doc)
/-- Domain mismatches. -/
def domainOf (doc : Json) : List Code := ofSev .domain (checkDoc Config.std doc)

/-- Core 2: a `null` value is the same as an absent property ("These representations are
semantically equivalent"): it contributes no clause. -/
theorem null_value_no_codes (cfg : Config) (c : Ctx) (rec : Json → List Code) (t : Term)
    (d : Option TermDef) : checkValue cfg c rec t d .null = [] := rfl

/-- Core 2: an empty array is a violation, whatever the property. -/
theorem empty_array_code (cfg : Config) (c : Ctx) (rec : Json → List Code) (t : Term)
    (d : Option TermDef) : checkValue cfg c rec t d (.arr []) = [.emptyArray] := rfl

/-- A root value that is not an object is rejected (Core 2). -/
theorem non_object_root (cfg : Config) (s : String) :
    checkDoc cfg (.str s) = [.rootNotObject] ∧ checkDoc cfg (.arr []) = [.rootNotObject] :=
  ⟨rfl, rfl⟩

end Owl2Verify.SemWeb.Full.ActivityStreams
