import Owl2Verify.SemWeb.Full.JsonLdFraming.Json

/-!
  Owl2Verify.SemWeb.Full.JsonLdFraming.Grammar

  Part 2 of the Lean translation of JSON-LD 1.1 Framing (W3C Recommendation 16 July 2020).

  * §1.4 / §1.4.1 terminology with formal content: default object, node reference, framing
    state, the flags;
  * §1.5 framing keywords and the values of `@embed`;
  * §4.1.1 the extension of the JSON-LD grammar for frames (with JSON-LD 1.1 §9.3 Frame
    Objects and §9.6 Value Patterns, which it points to), as a decidable predicate on
    expanded frames;
  * §4.2 the matching constructs: match none `[]`, node pattern, `[IRI+]`, value pattern,
    wildcard `{}`;
  * §4.1.2 step 1 frame validation;
  * §5.3.2 `JsonLdOptions` and `JsonLdEmbed`.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdFraming

/-! ## §1.5 / §5.3.2 the object embed flag -/

/-- §5.3.2 `enum JsonLdEmbed { "@always", "@once", "@never" }`; §1.5 `@embed`. -/
inductive Embed where
  /-- "@always: Always embed node objects as property values, unless this would cause a
  circular reference." -/
  | always
  /-- "@once: Only a single value within a given node object should be embedded, other values
  of other properties use a node reference.  This is the default value". -/
  | once
  /-- "@never: Always use a node reference when serializing matching values." -/
  | never
  deriving Repr, BEq, DecidableEq, Inhabited

/-- §5.3.2 the `embed` option: "(JsonLdEmbed or boolean)". -/
inductive EmbedOption where
  | embed (e : Embed)
  | bool (b : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- §5.3.2 "A boolean value of true sets the flag to @once, while a value of false sets the
flag to @never." -/
def EmbedOption.toEmbed : EmbedOption → Embed
  | .embed e => e
  | .bool true => .once
  | .bool false => .never

/-- §1.5 "Valid values for @embed as the following: @always, @once, @never.  Any other value
for @embed is invalid and indicates that an invalid @embed value error has been detected".
Booleans are accepted as in the `embed` option (§5.3.2); see Observations (O3). -/
def embedOfValue : JValue → M Embed
  | .str "@always" => pure .always
  | .str "@once" => pure .once
  | .str "@never" => pure .never
  | .bool b => pure (EmbedOption.bool b).toEmbed
  | _ => invalidEmbedValue

/-- The scalar carried by a framing-keyword entry of an expanded frame.  Modelling note:
expansion (JSON-LD 1.1 API §5.1.2 step 13.4.15) expands the value of `@embed`, `@explicit`,
`@omitDefault`, `@requireAll` recursively, so a nested `"@never"` arrives as
`[{"@value": "@never"}]`; an unexpanded scalar is accepted as well.  We take the first array
element and unwrap a value object.

Review note (second round, NJLDF-39, Observation O25): for a TOP-LEVEL frame the active
property of that recursive expansion is null, and API §5.1.2 step 4.1 drops a free-floating
scalar, so the API's steps as written drop top-level flags although §4.1.1 says framing
keywords "MUST be preserved when expanding".  This module takes expanded frames as given (the
expand method is a parameter) and assumes the flags preserved, as every tested processor
does. -/
def flagScalar (v : JValue) : JValue :=
  let first := match v with
    | .arr (x :: _) => x
    | .arr [] => .null
    | x => x
  match first with
  | .obj m => (JObj.get? m "@value").getD .null
  | x => x

/-- A boolean framing flag (`@explicit`, `@omitDefault`, `@requireAll`) read from a frame
entry: `true` exactly when the entry is the boolean `true` (JSON-LD 1.1 §9.3: "boolean valued
keys"; the document gives no error code for other values, Observation O7).  Modelling choice
only: the review (NJLDF-7) found that no tested processor does this (jsonld.js, PyLD and Ruby
treat `"true"` and `1` as true; Titanium rejects `1` as an invalid frame).  On boolean values,
the only ones the grammar allows, every reading agrees. -/
def boolFlag (v : JValue) : Bool :=
  match flagScalar v with
  | .bool true => true
  | _ => false

/-! ## §1.4 terminology -/

/-- §1.4 "default object": "A default object is a map that has a @default key." -/
def isDefaultObject (v : JValue) : Bool :=
  match v with
  | .obj m => JObj.has m "@default"
  | _ => false

/-- §1.4 "node reference": "A node object used to reference a node having only the @id key." -/
def isNodeReference (v : JValue) : Bool :=
  match v with
  | .obj [("@id", .str _)] => true
  | _ => false

/-- The `@id` of a node reference. -/
def nodeReferenceId? (v : JValue) : Option String :=
  match v with
  | .obj [("@id", .str s)] => some s
  | _ => none

/-- §1.4 "value object": "a map that has an @value entry". -/
def isValueObject (v : JValue) : Bool :=
  match v with
  | .obj m => JObj.has m "@value"
  | _ => false

/-- §1.4 "typed value": "A typed value consists of a value, which is a string, and a type, which
is an IRI."  In the internal representation: a value object whose `@value` is a string and whose
`@type` is a string satisfying `isIRI` ([RFC3987], a parameter).  Added in the completion pass. -/
def isTypedValue (isIRI : String → Bool) (v : JValue) : Bool :=
  match v with
  | .obj m => (match JObj.get? m "@value", JObj.get? m "@type" with
      | some (.str _), some (.str t) => isIRI t
      | _, _ => false)
  | _ => false

/-- §1.4 "language-tagged string": "A language-tagged string consists of a string and a non-empty
language tag as defined by [BCP47]."  In the internal representation: a value object whose
`@value` is a string and whose `@language` is a non-empty string satisfying `wellFormedTag`
([BCP47] §2.2.9 well-formedness, a parameter).  Added in the completion pass. -/
def isLanguageTaggedString (wellFormedTag : String → Bool) (v : JValue) : Bool :=
  match v with
  | .obj m => (match JObj.get? m "@value", JObj.get? m "@language" with
      | some (.str _), some (.str l) => !l.isEmpty && wellFormedTag l
      | _, _ => false)
  | _ => false

/-- §1.4 "JSON-LD value": "A JSON-LD value is a string, a number, true or false, a typed value, or
a language-tagged string."  Added in the completion pass. -/
def isJsonLdValue (isIRI wellFormedTag : String → Bool) (v : JValue) : Bool :=
  v.isScalar || isTypedValue isIRI v || isLanguageTaggedString wellFormedTag v

/-- §1.4 "node object": "A map is a node object if it exists outside of the JSON-LD context and:
it does not contain the @value, @list, or @set keywords, or it is not the top-most map in the
JSON-LD document consisting of no other entries than @graph and @context."  The position facts
are arguments (`outsideContext`: the map is not inside a context; `topMost`: it is the top-most
map of the document).  The "or" between the two conditions is read as "and", as in JSON-LD 1.1
§9.2 (Observation O26; with "or", a value object that is not top-most would be a node object).
Added in the completion pass. -/
def isNodeObject (outsideContext topMost : Bool) (v : JValue) : Bool :=
  match v with
  | .obj m =>
    outsideContext &&
    !(JObj.has m "@value" || JObj.has m "@list" || JObj.has m "@set") &&
    !(topMost && m.all (fun e => e.1 == "@graph" || e.1 == "@context"))
  | _ => false

/-- The §1.4 definition with "or" taken literally (Observation O26). -/
def isNodeObjectLiteralOr (outsideContext topMost : Bool) (v : JValue) : Bool :=
  match v with
  | .obj m =>
    outsideContext &&
    (!(JObj.has m "@value" || JObj.has m "@list" || JObj.has m "@set") ||
     !(topMost && m.all (fun e => e.1 == "@graph" || e.1 == "@context")))
  | _ => false

/-- A list object: a map with an `@list` entry. -/
def isListObject (v : JValue) : Bool :=
  match v with
  | .obj m => JObj.has m "@list"
  | _ => false

/-! ## §4.2 matching constructs -/

/-- A map that is empty "after excluding any properties which are framing keywords". -/
def isEmptyFrameMap (m : JObj) : Bool := m.all (fun e => framingKeywords.contains e.1)

/-- §4.2 "{} (wildcard): An array containing an empty object (after excluding any properties
which are framing keywords) matches any value that is present".  Also accepts the bare map
`{}` (unexpanded form, §4.1.1 "The values of @id and @type may also be an empty map"). -/
def isWildcard (v : JValue) : Bool :=
  match v with
  | .arr [.obj m] => isEmptyFrameMap m
  | .obj m => isEmptyFrameMap m
  | _ => false

/-- §4.2 "[] (match none): An empty array matches no values". -/
def isMatchNone (v : JValue) : Bool :=
  match v with
  | .arr [] => true
  | _ => false

/-- §4.2 "[value object] (value pattern): A value object, used to match a specific value".
A frame value is a value pattern when its (first) element is a value object. -/
def isValuePatternMap (v : JValue) : Bool := isValueObject v

/-- §4.2 "[frame object] (node pattern): A non-empty frame object, used to match specific
values using recursive node matching": a map that is not a value pattern, not a list
pattern, and not empty after excluding framing keywords. -/
def isNodePattern (v : JValue) : Bool :=
  match v with
  | .obj m => !(JObj.has m "@value") && !(JObj.has m "@list") && !(isEmptyFrameMap m)
  | _ => false

/-- §4.2 "[IRI+]: One or more strings in the form of an IRI, used for matching on @type and
@id, which allows a match on any of the listed IRIs": the strings of a frame value. -/
def frameIris (v : JValue) : List String := v.asArray.filterMap JValue.getStr?

/-- §4.1.1 bullet 2: "Values of @default MAY include the value @null, or an array containing only
@null, in addition to other values allowed in the grammar for values of entry keys expanding to
IRIs. ... All other entries of a default object MUST be ignored."  The value of `@default` of a
default object (unexpanded `"@null"`, or its expanded form `{"@value": "@null"}`, alone or in an
array) is accepted; any other value is checked by `iriValueOk`, the JSON-LD 1.1 grammar for
values of entries whose keys expand to IRIs (a parameter: JSON-LD 1.1 §9).  Entries other than
`@default` are not looked at ("MUST be ignored").  Added in the completion pass. -/
def defaultObjectOk (iriValueOk : JValue → Bool) (v : JValue) : Bool :=
  let isNull (x : JValue) : Bool := match x with
    | .str "@null" => true
    | .obj [("@value", .str "@null")] => true
    | _ => false
  match v with
  | .obj m => (match JObj.get? m "@default" with
      | some d => isNull d || (match d with
          | .arr xs => (!xs.isEmpty && xs.all isNull) || iriValueOk d
          | _ => iriValueOk d)
      | none => false)
  | _ => false

/-! ## §4.1.1 the frame grammar

"A valid JSON-LD Frame is a superset of a valid JSON-LD document, allowing additional
content, which is preserved through expansion."  The predicate below states the additional
content for an EXPANDED frame object; the base JSON-LD grammar is delegated (it is the
grammar of JSON-LD 1.1 §9, translated in the JsonLdExpand module).  `isIRI` is the
[RFC3987] "IRI" test, a parameter. -/

/-- §4.1.1 bullet 3 and JSON-LD 1.1 §9.3: "The values of @id and @type may also be an empty
map, an IRI reference, array containing only an empty map, or an array of IRI references."
(@id part; expanded form, so values are arrays.) -/
def idValueOk (isIRI : String → Bool) (v : JValue) : Bool :=
  isWildcard v || v.asArray.all (fun x => match x with
    | .str s => isIRI s
    | _ => false)

/-- §4.1.1 bullet 3: "Values of @type MAY also be a map with a @default entry, whose values are
restricted by be IRIs." -/
def typeValueOk (isIRI : String → Bool) (v : JValue) : Bool :=
  isWildcard v || v.asArray.all (fun x => match x with
    | .str s => isIRI s
    | .obj m => (match JObj.get? m "@default" with
        | some (.str s) => isIRI s
        | _ => false)
    | _ => false)

/-- §4.1.1 bullet 2: "Values of entries in a frame object that are not keyword MAY also
include a default object.  Values of @default MAY include the value @null, or an array
containing only @null"; JSON-LD 1.1 §9.6: "The values of @value, @language, @direction and
@type MAY additionally be an empty map (wildcard), an array containing only an empty map, an
empty array (match none), an array of strings."  Checks one element of a property value of an
expanded frame (a map: node pattern, value pattern, list pattern, default object or
wildcard). -/
def patternElementOk (x : JValue) : Bool :=
  match x with
  | .obj m =>
    if JObj.has m "@value" then
      ["@value", "@language", "@direction", "@type"].all (fun k =>
        match JObj.get? m k with
        | none => true
        | some v => isWildcard v || isMatchNone v || v.isScalar ||
            (match v with
             | .arr xs => xs.all JValue.isScalar
             | _ => false))
    else true
  | _ => false

/-- §4.1.1 bullet 1 and JSON-LD 1.1 §9.3: "A frame object MAY include an entry with the key
@embed with any value from @always, @once, and @never" and "entries with the boolean valued
keys @explicit, @omitDefault, or @requireAll". -/
def flagEntriesOk (m : JObj) : Bool :=
  (match JObj.get? m "@embed" with
   | none => true
   | some v => match flagScalar v with
     | .str s => embedValues.contains s
     | .bool _ => true
     | _ => false) &&
  ["@explicit", "@omitDefault", "@requireAll"].all (fun k =>
    match JObj.get? m k with
    | none => true
    | some v => match flagScalar v with
      | .bool _ => true
      | _ => false)

/-- The additional frame grammar of §4.1.1 on one expanded frame object (not recursive into
sub-frames: each sub-frame is checked when the algorithm reaches it). -/
def frameObjectOk (isIRI : String → Bool) (m : JObj) : Bool :=
  flagEntriesOk m &&
  (match JObj.get? m "@id" with
   | some v => idValueOk isIRI v
   | none => true) &&
  (match JObj.get? m "@type" with
   | some v => typeValueOk isIRI v
   | none => true) &&
  m.all (fun e => isKeyword e.1 || (match e.2 with
    | .arr xs => xs.all patternElementOk
    | _ => false))

/-! ## §4.1.2 step 1: frame validation -/

/-- §4.1.2 step 1.2: "If frame has an @id entry, its value MUST be either an array containing
a single empty map as a value, a valid IRI or an array where all values are valid IRIs." -/
def validIdEntry (isIRI : String → Bool) (v : JValue) : Bool :=
  match v with
  | .arr [.obj []] => true
  | .str s => isIRI s
  | .arr xs => xs.all (fun x => match x with
      | .str s => isIRI s
      | _ => false)
  | _ => false

/-- §4.1.2 step 1.3: "If frame has a @type entry, its value MUST be either an array
containing a single empty map as a value, an array containing a map with a entry whose key is
@default, a valid IRI or an array where all values are valid IRIs." -/
def validTypeEntry (isIRI : String → Bool) (v : JValue) : Bool :=
  match v with
  | .arr [.obj []] => true
  | .arr [.obj m] => JObj.has m "@default"
  | .str s => isIRI s
  | .arr xs => xs.all (fun x => match x with
      | .str s => isIRI s
      | _ => false)
  | _ => false

/-- §4.1.2 step 1: "If frame is an array, set frame to the value of the array, which MUST be a
valid frame.  If frame is determined to be invalid, an invalid frame error has been detected
and processing is aborted.  1. Frame MUST be a map. 2. [@id] 3. [@type]".

Modelling notes (Observations O5, O6): "the value of the array" presupposes one element; an
array with several elements is an invalid frame (corrected in the completion pass after review
NJLDF-5: the working group's position in json-ld-framing#38 is that a frame has one frame
object, and every tested processor refuses such a frame; the first version took the first
element).  The empty array (what expansion makes of the empty frame `{}`) is read as the empty
frame. -/
def validateFrame (isIRI : String → Bool) (frame : JValue) : M JObj :=
  let f := match frame with
    | .arr [] => JValue.obj []
    | .arr [x] => x
    | .arr _ => JValue.null
    | x => x
  match f with
  | .obj m =>
    if (match JObj.get? m "@id" with
        | some v => validIdEntry isIRI v
        | none => true) &&
       (match JObj.get? m "@type" with
        | some v => validTypeEntry isIRI v
        | none => true)
    then pure m else invalidFrame
  | _ => invalidFrame

/-! ## §5.3.2 JsonLdOptions -/

/-- JSON-LD 1.1 API §1.4 "processing mode". -/
inductive ProcessingMode where
  | jsonLd10
  | jsonLd11
  deriving Repr, BEq, DecidableEq, Inhabited

/-- §5.3.2 `dictionary JsonLdOptions` (framing options with their defaults), together with
the JSON-LD 1.1 API options that the frame() steps read (`processingMode`, `base`,
`compactArrays`, `compactToRelative`, `extractAllScripts`, "In addition to those options
defined in the JSON-LD 1.1 API"). -/
structure JsonLdOptions where
  /-- "(JsonLdEmbed or boolean) embed = "@once"" -/
  embed : EmbedOption := .embed .once
  /-- "boolean explicit = false" -/
  explicit : Bool := false
  /-- "boolean omitDefault = false" -/
  omitDefault : Bool := false
  /-- "boolean omitGraph;" (no default: "If not set explicitly, it is set to false if
  processing mode is json-ld-1.0, true otherwise.") -/
  omitGraph : Option Bool := none
  /-- "boolean requireAll = false" -/
  requireAll : Bool := false
  /-- "boolean frameDefault = false" -/
  frameDefault : Bool := false
  /-- "boolean ordered = false" -/
  ordered : Bool := false
  /-- JSON-LD 1.1 API option `processingMode` (default json-ld-1.1). -/
  processingMode : ProcessingMode := .jsonLd11
  /-- JSON-LD 1.1 API option `base`. -/
  base : Option String := none
  /-- JSON-LD 1.1 API option `compactArrays` (default true). -/
  compactArrays : Bool := true
  /-- JSON-LD 1.1 API option `compactToRelative` (default true). -/
  compactToRelative : Bool := true
  /-- JSON-LD 1.1 API option `extractAllScripts` (default false). -/
  extractAllScripts : Bool := false
  deriving Repr, Inhabited

/-- §5.3.2 omitGraph: "If not set explicitly, it is set to false if processing mode is
json-ld-1.0, true otherwise." -/
def JsonLdOptions.omitGraphFlag (o : JsonLdOptions) : Bool :=
  match o.omitGraph with
  | some b => b
  | none => o.processingMode != .jsonLd10

/-! ## §1.4.1 framing state -/

/-- §1.4.1 "framing state: A map containing values for the object embed flag, the require all
flag, the embedded flag, used internally to help determine if object embedding is
appropriate, the explicit inclusion flag, and the omit default flag", extended by the entries
that §5.1 step 14 puts in it (graph name, graph map, subject map).

`subjectStack` is not named by the document: it is the record of the node objects currently
being embedded that "if a circular reference would be created by an embed" (§4.1.2 step 4.3)
needs (Observation O1; review NJLDF-1: one reasonable reading, processors differ on whether the top-level match counts).  It is copied with the state, like the flags. -/
structure FramingState where
  /-- object embed flag -/
  embed : Embed
  /-- embedded flag -/
  embedded : Bool
  /-- explicit inclusion flag -/
  explicit : Bool
  /-- require all flag -/
  requireAll : Bool
  /-- omit default flag -/
  omitDefault : Bool
  /-- graph name (§5.1 step 14.6) -/
  graphName : String
  /-- graph map: the result of Node Map Generation (§5.1 step 14.7) -/
  graphMap : JObj
  /-- subject map: "the map of flattened subjects" (§5.1 step 14.8) -/
  subjectMap : JObj
  /-- (graph name, id) of the nodes being embedded, outermost first (modelling, O1). -/
  subjectStack : List (String × String) := []
  deriving Inhabited

/-- The nodes of graph `g` of the graph map. -/
def FramingState.graph (st : FramingState) (g : String) : JObj :=
  ((st.graphMap.get? g).getD (.obj [])).asMap

/-! ## Appendix A: media type profile -/

/-- Appendix A "IANA Considerations": the profile parameter value of `application/ld+json` "To
specify a JSON-LD Frame" ("SHOULD be used when serving and requesting a JSON-LD frame
document").  Added in the completion pass. -/
def framedProfile : String := "http://www.w3.org/ns/json-ld#framed"

/-! ## Structural facts -/

theorem embed_true_once : (EmbedOption.bool true).toEmbed = .once := rfl
theorem embed_false_never : (EmbedOption.bool false).toEmbed = .never := rfl
theorem embed_sometimes_invalid :
    errorOf (embedOfValue (.str "@sometimes")) = some (.framing .invalidEmbedValue) := by decide
theorem flagScalar_expanded :
    (flagScalar (.arr [.obj [("@value", .str "@never")]]) == .str "@never") = true := by decide
theorem wildcard_with_flags :
    isWildcard (.arr [.obj [("@embed", .str "@never"), ("@explicit", .bool true)]]) = true := by
  decide
theorem wildcard_not_default_free :
    isWildcard (.arr [.obj [("http://ex/p", .arr [])]]) = false := by decide
theorem matchNone_empty : isMatchNone (.arr []) = true := by decide
theorem omitGraph_default_10 : ({ processingMode := .jsonLd10 } : JsonLdOptions).omitGraphFlag = false := by
  decide
theorem omitGraph_default_11 : ({} : JsonLdOptions).omitGraphFlag = true := by decide

/-! ### Checks added in the completion pass -/

/-- §4.1.2 step 1 (NJLDF-5): a one-element array is reduced to its element; an array with two
frames is an invalid frame. -/
theorem validateFrame_arrays :
    (errorOf (validateFrame (fun _ => true) (.arr [.obj []])),
     errorOf (validateFrame (fun _ => true) (.arr [.obj [], .obj []]))) =
    (none, some (.framing .invalidFrame)) := by decide

/-- §1.4 typed value, language-tagged string, JSON-LD value (with permissive parameters). -/
theorem jsonLdValue_cases :
    (isTypedValue (fun _ => true) (.obj [("@value", .str "5"), ("@type", .str "http://ex/t")]),
     isLanguageTaggedString (fun _ => true) (.obj [("@value", .str "x"), ("@language", .str "")]),
     isJsonLdValue (fun _ => true) (fun _ => true) (.obj [("@value", .str "x"), ("@language", .str "en")]),
     isJsonLdValue (fun _ => true) (fun _ => true) (.obj [("@id", .str "http://ex/a")])) =
    (true, false, true, false) := by decide

/-- §1.4 node object: a value object is not a node object, a top-most map with only `@graph` and
`@context` is not one, an ordinary map is.  With "or" read literally, a nested value object
WOULD be a node object (Observation O26). -/
theorem nodeObject_cases :
    (isNodeObject true false (.obj [("@value", .str "x")]),
     isNodeObject true true (.obj [("@context", .obj []), ("@graph", .arr [])]),
     isNodeObject true false (.obj [("http://ex/p", .arr [])]),
     isNodeObjectLiteralOr true false (.obj [("@value", .str "x")])) =
    (false, false, true, true) := by decide

/-- §4.1.1 default objects: `@null`, `[@null]` and the expanded `[{"@value": "@null"}]` are
accepted without the delegated grammar; other entries of the default object are ignored. -/
theorem defaultObject_cases :
    (defaultObjectOk (fun _ => false) (.obj [("@default", .str "@null")]),
     defaultObjectOk (fun _ => false) (.obj [("@default", .arr [.obj [("@value", .str "@null")]]),
       ("http://ex/ignored", .bool true)]),
     defaultObjectOk (fun _ => false) (.obj [("@default", .str "x")]),
     defaultObjectOk (fun _ => true) (.obj [("@default", .str "x")])) =
    (true, true, false, true) := by decide

/-- §4.1.1 frame grammar on Example 34's inner frame (flags booleans, `@type` an IRI, property
values wildcards). -/
theorem frameObjectOk_example34 :
    frameObjectOk (fun _ => true) [("@type", .arr [.str "http://example.org/Book"]),
      ("@explicit", .arr [.obj [("@value", .bool true)]]), ("http://example.org/title", .arr [.obj []])] =
    true := by decide

/-- §4.1.1: a non-boolean `@explicit` breaks the frame grammar ("boolean valued keys"). -/
theorem frameObjectOk_explicit_string :
    frameObjectOk (fun _ => true) [("@explicit", .arr [.obj [("@value", .str "true")]])] = false := by
  decide

end Owl2Verify.SemWeb.Full.JsonLdFraming
