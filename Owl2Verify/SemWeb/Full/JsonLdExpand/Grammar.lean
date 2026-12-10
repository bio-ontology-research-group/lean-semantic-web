import Owl2Verify.SemWeb.Full.JsonLdExpand.Context

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Grammar

  Part 4 of the JSON-LD 1.1 translation: JSON-LD 1.1 (Syntax) §9 "JSON-LD Grammar", every
  kind of object (§9.1-§9.15.1) and the keyword table (§9.16), as a well-formedness
  predicate over `JValue`.

  The grammar is context-sensitive: "Whenever a keyword is discussed in this grammar, the
  statements also apply to an alias for that keyword" and "terms valid in the active
  context".  The predicate is therefore parameterised by a `GrammarEnv` saying how keys
  expand (alias resolution, IRI expansion, container mappings).  `GrammarEnv.ofContext`
  builds one from an active context of Part 2.

  Modelling note (simplification): one `GrammarEnv` is used for the whole document; the
  grammar's dependence on embedded and scoped contexts (a nested `@context` changes which
  keys are terms) is not tracked.  The checks are Bool-valued (decidable); the
  `Prop`-valued predicates are `... = true`.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand

/-- How keys and strings are interpreted in the active context (the context-dependent part
of Syntax §9), together with the delegated lexical checks. -/
structure GrammarEnv where
  /-- The IRI expansion of a key or string in the active context (null = `none`). -/
  expansion : String → Option String
  /-- The container mapping of a term (empty if none). -/
  containerOf : String → List String
  /-- The index mapping of a term (§9.10 property-based index maps). -/
  indexMappingOf : String → Option String
  /-- Whether the active context has a vocabulary mapping (§9.15.1). -/
  hasVocab : Bool
  /-- [RFC3987] IRI (absolute). -/
  isIRI : String → Bool
  /-- [RFC3987] IRI reference. -/
  isIRIReference : String → Bool
  /-- [BCP47] "lexical form" of a language tag. -/
  isBCP47 : String → Bool
  /-- Whether frame objects (§9.3) and value patterns (§9.6) are allowed. -/
  framing : Bool := false

namespace GrammarEnv

/-- Syntax §9: "the statements also apply to an alias for that keyword": the keyword a key
denotes, if any. -/
def keywordOf (g : GrammarEnv) (k : String) : Option String :=
  if isKeyword k then some k
  else match g.expansion k with
    | some e => if isKeyword e then some e else none
    | none => none

/-- The key denotes keyword `kw` (directly or through an alias). -/
def isKw (g : GrammarEnv) (k kw : String) : Bool := g.keywordOf k == some kw

/-- "keys that expand to an IRI" (a non-keyword expansion containing a colon, cf. API §5.1.2
step 13.3). -/
def expandsToIRI (g : GrammarEnv) (k : String) : Bool :=
  match g.expansion k with
  | some e => !isKeyword e && strHasChar e ':'
  | none => false

/-- "a term which expands to @none". -/
def expandsToNone (g : GrammarEnv) (k : String) : Bool := g.expansion k == some "@none"

/-- The map has an entry whose key denotes keyword `kw`. -/
def hasKw (g : GrammarEnv) (m : JObj) (kw : String) : Bool := m.any (fun e => g.isKw e.1 kw)

/-- The value of the first entry whose key denotes keyword `kw`. -/
def getKw (g : GrammarEnv) (m : JObj) (kw : String) : Option JValue :=
  match m.find? (fun e => g.isKw e.1 kw) with
  | some e => some e.2
  | none => none

end GrammarEnv

/-- API §1.4 "compact IRI": "has the form of prefix:suffix". -/
def isCompactIRIForm (s : String) : Bool := hasColonAfterFirst s

/-- "an IRI reference, or a compact IRI (including blank node identifiers)" (§9.2 @id). -/
def GrammarEnv.idLike (g : GrammarEnv) (s : String) : Bool :=
  g.isIRIReference s || isCompactIRIForm s || isBlankNodeId s

/-- §9.1 Terms: "A term MUST NOT equal any of the JSON-LD keywords, other than @type." and
"the term MUST NOT be an empty string ("")". -/
def isValidTerm (t : String) : Bool := t != "" && (!isKeyword t || t == "@type")

/-- §9.1 Terms, the SHOULD-level recommendations: "terms SHOULD NOT include a colon (:)" and
"a term SHOULD NOT start with an @ character followed exclusively by one or more ALPHA
characters".  (The [IANA-URI-SCHEMES] and isegment-nz-nc recommendations are not modelled.) -/
def isRecommendedTerm (t : String) : Bool :=
  isValidTerm t && !strHasChar t ':' && !(hasKeywordForm t && !isKeyword t)

/-- §9.16 the object kinds in which keywords may be used as keys. -/
inductive Position where
  | nodeObject | valueObject | graphObject | listObject | setObject | nestedProperties
  | contextDefinition | expandedTermDefinition | indexMapKey | containerValue
  | typeValueInTermDef | simpleTermDefValue
  deriving Repr, BEq, DecidableEq

/-- §9.16 Keywords: for each keyword, the positions the table allows ("MAY be used as a key
in ..."; "MAY be used as the value of the @container key ..."). -/
def keywordPositions : List (String × List Position) :=
  [("@base", [.contextDefinition]),
   ("@container", [.expandedTermDefinition]),
   ("@context", [.nodeObject, .valueObject, .graphObject, .listObject, .setObject,
     .nestedProperties, .expandedTermDefinition]),
   ("@direction", [.valueObject, .contextDefinition]),
   ("@graph", [.nodeObject, .graphObject, .containerValue]),
   ("@id", [.nodeObject, .graphObject, .expandedTermDefinition, .containerValue]),
   ("@import", [.contextDefinition]),
   ("@included", [.nodeObject]),
   ("@index", [.nodeObject, .valueObject, .graphObject, .setObject, .listObject,
     .containerValue, .expandedTermDefinition]),
   ("@json", [.typeValueInTermDef, .valueObject]),
   ("@language", [.valueObject, .contextDefinition, .containerValue]),
   ("@list", [.listObject, .containerValue]),
   ("@nest", [.nodeObject, .simpleTermDefValue, .expandedTermDefinition]),
   ("@none", [.indexMapKey]),
   ("@prefix", [.expandedTermDefinition]),
   ("@propagate", [.contextDefinition]),
   ("@protected", [.contextDefinition, .expandedTermDefinition]),
   ("@reverse", [.nodeObject, .expandedTermDefinition]),
   ("@set", [.setObject, .containerValue]),
   ("@type", [.nodeObject, .valueObject, .expandedTermDefinition, .containerValue,
     .contextDefinition]),
   ("@value", [.valueObject]),
   ("@version", [.contextDefinition]),
   ("@vocab", [.contextDefinition, .typeValueInTermDef])]

/-- §9.16: keyword `kw` may appear at position `p`. -/
def keywordAllowedAt (kw : String) (p : Position) : Bool :=
  match keywordPositions.find? (fun e => e.1 == kw) with
  | some e => e.2.contains p
  | none => false

/-- §9.16 "The @context keyword MUST NOT be aliased": no key other than `@context` itself
expands to `@context`. -/
def GrammarEnv.contextNotAliased (g : GrammarEnv) (keys : List String) : Bool :=
  keys.all (fun k => k == "@context" || g.expansion k != some "@context")

/-- §9.15.1/§9.16 "@container": "either @list, @set, @language, @index, @id, @graph, @type, or
be null, or an array containing exactly any one of those keywords, or a combination of @set
and any of @index, @id, @graph, @type, @language in any order ... also be an array containing
@graph along with either @id or @index and also optionally including @set". -/
def containerValueOk (v : JValue) : Bool := v.isNull || (validContainer v).isSome

/-- §9.5, §9.15, §9.16 "@direction": "one of "ltr" or "rtl", or be null". -/
def directionOk (v : JValue) : Bool := v == .null || v == .str "ltr" || v == .str "rtl"

/-- A value is a string satisfying `p`. -/
def strSat (p : String → Bool) (v : JValue) : Bool :=
  match v with
  | .str s => p s
  | _ => false

/-- §9.3/§9.6 framing wildcards: "an empty map (wildcard), an array containing only an empty
map, an empty array (match none)". -/
def frameWildcard (v : JValue) : Bool :=
  v == .obj [] || v == .arr [.obj []] || v == .arr []

/-- §9.5 Value Objects (with the §9.6 value-pattern extension when `g.framing`). -/
def wfValueObject (g : GrammarEnv) (m : JObj) : Bool :=
  let isPattern : JValue → Bool := fun v =>
    g.framing && (frameWildcard v || (v.isArray && v.asArray.all (fun x => (x.getStr?).isSome)))
  JObj.uniqueKeys m &&
  -- "A value object MUST be a map containing the @value key."
  g.hasKw m "@value" &&
  -- "It MAY also contain an @type, an @language, an @direction, an @index, or an @context key
  -- ... A value object MUST NOT contain any other keys that expand to an IRI or keyword."
  m.all (fun e => match g.keywordOf e.1 with
    | some kw => ["@value", "@type", "@language", "@direction", "@index", "@context"].contains kw
    | none => !g.expandsToIRI e.1) &&
  -- "but MUST NOT contain both an @type and either @language or @direction keys"
  !(g.hasKw m "@type" && (g.hasKw m "@language" || g.hasKw m "@direction")) &&
  (let isJson := g.getKw m "@type" == some (.str "@json")
   m.all (fun e => match g.keywordOf e.1 with
    -- "The value associated with the @value key MUST be either a string, a number, true,
    -- false or null.  If the value associated with the @type key is @json, the value MAY be
    -- either an array or an object."
    | some "@value" => e.2.isScalar || e.2.isNull || isJson || isPattern e.2
    -- "The value associated with the @type key MUST be a term, an IRI, a compact IRI, a
    -- string which can be turned into an IRI using the vocabulary mapping, @json, or null."
    | some "@type" => e.2.isNull || isPattern e.2 || strSat (fun s => s == "@json" ||
        isValidTerm s || g.isIRI s || isCompactIRIForm s || g.expandsToIRI s) e.2
    -- "The value associated with the @language key MUST have the lexical form described in
    -- [BCP47], or be null."
    | some "@language" => e.2.isNull || strSat g.isBCP47 e.2 || isPattern e.2
    -- "The value associated with the @direction key MUST be one of "ltr" or "rtl", or be
    -- null."
    | some "@direction" => directionOk e.2 || isPattern e.2
    -- "The value associated with the @index key MUST be a string."
    | some "@index" => (e.2.getStr?).isSome
    | _ => true))

/-- §9.8 Language Maps: "The keys of a language map MUST be strings representing [BCP47]
language tags, the keyword @none, or a term which expands to @none, and the values MUST be
any of the following types: null, string, or an array of zero or more of the strings". -/
def wfLanguageMap (g : GrammarEnv) (m : JObj) : Bool :=
  JObj.uniqueKeys m &&
  m.all (fun e =>
    (g.isBCP47 e.1 || e.1 == "@none" || g.expandsToNone e.1) &&
    (match e.2 with
      | .null | .str _ => true
      | .arr xs => xs.all (fun x => (x.getStr?).isSome)
      | _ => false))

mutual

/-- §9.2 Node Objects (with the §9.3 frame-object extension when `g.framing`).  `top`: the
map is the top-most map of the document. -/
def wfNodeObject (fuel : Nat) (g : GrammarEnv) (top : Bool) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    -- "keys in objects MUST be unique"
    JObj.uniqueKeys m && g.contextNotAliased (JObj.keys m) &&
    -- "it is not the top-most map in the JSON-LD document consisting of no other entries
    -- than @graph and @context"
    !(top && m.all (fun e => g.isKw e.1 "@graph" || g.isKw e.1 "@context")) &&
    -- "it does not contain the @value, @list, or @set keywords"
    !(g.hasKw m "@value" || g.hasKw m "@list" || g.hasKw m "@set") &&
    -- "and it is not a graph object" (§9.4, for non-top-level maps)
    !(!top && g.hasKw m "@graph" &&
      m.all (fun e => g.isKw e.1 "@graph" || g.isKw e.1 "@index" || g.isKw e.1 "@id" ||
        g.isKw e.1 "@context")) &&
    m.all (fun e =>
      let k := e.1
      let v := e.2
      match g.keywordOf k with
      -- "If the node object contains the @context key, its value MUST be null, an IRI
      -- reference, a context definition, or an array composed of any of these."
      | some "@context" => wfContextValue n g v
      -- "@id ... MUST be an IRI reference, or a compact IRI (including blank node
      -- identifiers)"; §9.3: "The values of @id and @type MAY additionally be an empty map
      -- (wildcard), an array containing only an empty map, an empty array (match none) an
      -- array of IRIs."
      | some "@id" => strSat g.idLike v ||
          (g.framing && (frameWildcard v || (v.isArray && v.asArray.all (strSat g.idLike))))
      -- "@graph ... MUST be a node object or an array of zero or more node objects"
      | some "@graph" => v.asArray.all (fun x => match x with
          | .obj mm => wfNodeObject n g false mm
          | _ => false)
      -- "@type ... MUST be either an IRI reference, a compact IRI (including blank node
      -- identifiers), a term defined in the active context expanding into an IRI, or an
      -- array of any of these."
      | some "@type" =>
          let ok : JValue → Bool := strSat (fun s => g.idLike s || g.expandsToIRI s)
          ok v || (v.isArray && v.asArray.all ok) ||
          (g.framing && (frameWildcard v || (v.isArray && v.asArray.all ok)))
      -- "@reverse ... MUST be a map containing entries representing reverse properties.
      -- Each value of such a reverse property MUST be an IRI reference, a compact IRI, a
      -- blank node identifier, a node object or an array containing a combination of these."
      | some "@reverse" =>
        match v with
        | .obj rm => JObj.uniqueKeys rm && rm.all (fun re => re.2.asArray.all (fun x => match x with
            | .str s => g.idLike s
            | .obj mm => wfNodeObject n g false mm
            | _ => false))
        | _ => false
      -- "@included ... MUST be an included block" (§9.13: "either a node object or an array
      -- of node objects")
      | some "@included" => v.asArray.all (fun x => match x with
          | .obj mm => wfNodeObject n g false mm
          | _ => false)
      -- "@index ... MUST be a string"
      | some "@index" => (v.getStr?).isSome
      -- "@nest ... MUST be a map or an array of map which MUST NOT include a value object"
      -- (§9.14: nested properties are treated as properties of the containing node)
      | some "@nest" => v.asArray.all (fun x => match x with
          | .obj mm => !g.hasKw mm "@value" && JObj.uniqueKeys mm &&
              mm.all (fun ne => !g.expandsToIRI ne.1 || wfPropertyValue n g ne.1 ne.2)
          | _ => false)
      -- §9.3: "@embed with any value from @always, @once, and @never"
      | some "@embed" => g.framing &&
          (v == .str "@always" || v == .str "@once" || v == .str "@never")
      -- §9.3: "the boolean valued keys @explicit, @omitDefault, or @requireAll"
      | some "@explicit" | some "@omitDefault" | some "@requireAll" =>
          g.framing && (match v with
            | .bool _ => true
            | _ => false)
      -- other keywords: "MUST be ignored when processed" (no constraint)
      | some _ => true
      | none =>
        -- "The values associated with keys that expand to an IRI MUST be one of ..."
        if g.expandsToIRI k then wfPropertyValue n g k v else true)

/-- §9.2 property values: "string, number, true, false, null, node object, graph object, value
object, list object, set object, an array of zero or more of any of the possibilities above,
a language map, an index map, an included block an id map, or a type map", with the maps of
§9.8-§9.12 allowed only for terms with the corresponding container mapping. -/
def wfPropertyValue (fuel : Nat) (g : GrammarEnv) (key : String) (v : JValue) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let cs := g.containerOf key
    match v with
    | .arr xs => xs.all (fun x => wfPropertyItem n g x)
    | .obj m =>
      -- §9.3: "A frame object MAY include a default object as the value of any key which is
      -- not a keyword."
      (g.framing && JObj.has m "@default") ||
      -- §9.15.1 "If the value is @language, when the term is used outside of the @context,
      -- the associated value MUST be a language map. If the value is @index, ... MUST be an
      -- index map."  (A map value of a term with such a container is read as that kind of
      -- map, as in API §5.1.2 steps 13.7/13.8.)
      -- §9.8 language map: "@container set to @language"
      (if cs.contains "@language" then wfLanguageMap g m
      -- §9.9/§9.10 index maps (including graph index maps)
      else if cs.contains "@index" then wfIndexMap n g key m
      -- §9.11 id maps
      else if cs.contains "@id" then wfIdMap n g key m
      -- §9.12 type maps
      else if cs.contains "@type" then wfTypeMap n g m
      else wfPropertyItem n g v)
    | _ => true

/-- One non-array property value: "string, number, true, false, null, node object, graph
object, value object, list object, set object" or an included block. -/
def wfPropertyItem (fuel : Nat) (g : GrammarEnv) (v : JValue) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    match v with
    | .obj m =>
      if g.hasKw m "@value" then wfValueObject g m
      else if g.hasKw m "@list" then wfListOrSet n g "@list" m
      else if g.hasKw m "@set" then wfListOrSet n g "@set" m
      else if g.hasKw m "@graph" &&
          m.all (fun e => g.isKw e.1 "@graph" || g.isKw e.1 "@index" || g.isKw e.1 "@id" ||
            g.isKw e.1 "@context") then wfGraphObject n g m
      else wfNodeObject n g false m
    | .arr _ => false
    | _ => true

/-- §9.4 Graph Objects. -/
def wfGraphObject (fuel : Nat) (g : GrammarEnv) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    JObj.uniqueKeys m && g.contextNotAliased (JObj.keys m) &&
    -- "it contains an @graph entry ... and it consists of no entries other than @graph,
    -- @index, @id and @context"
    g.hasKw m "@graph" &&
    m.all (fun e => match g.keywordOf e.1 with
      -- "@context ... MUST be null, an IRI reference, a context definition, or an array"
      | some "@context" => wfContextValue n g e.2
      -- "@id ... MUST be an IRI reference, or a compact IRI (including blank node
      -- identifiers)"
      | some "@id" => strSat g.idLike e.2
      -- "@index": §9.16 "Its value MUST be a string."
      | some "@index" => (e.2.getStr?).isSome
      -- "The value of the @graph key MUST be a node object or an array of zero or more node
      -- objects."
      | some "@graph" => e.2.asArray.all (fun x => match x with
          | .obj mm => wfNodeObject n g false mm
          | _ => false)
      | _ => false)

/-- §9.7 Lists and Sets: "A list object MUST be a map that contains no keys that expand to an
IRI or keyword other than @list and @index" (same for set objects with @set), and the values
of @list/@set: "string, number, true, false, null, node object, value object, or an array of
zero or more of the above possibilities". -/
def wfListOrSet (fuel : Nat) (g : GrammarEnv) (kw : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    JObj.uniqueKeys m &&
    m.all (fun e =>
      if g.isKw e.1 kw then
        e.2.asArray.all (fun x => match x with
          | .obj mm =>
            if g.hasKw mm "@value" then wfValueObject g mm else wfNodeObject n g false mm
          | .arr _ => false
          | _ => true)
      else if g.isKw e.1 "@index" then (e.2.getStr?).isSome
      -- §9.16 "@context ... MAY be used as a key in ... list objects ... set objects"
      else if g.isKw e.1 "@context" then wfContextValue n g e.2
      else !(g.keywordOf e.1).isSome && !g.expandsToIRI e.1)

/-- §9.11 Id Maps: keys "MUST be IRIs (IRI references or compact IRIs (including blank node
identifiers)), the keyword @none, or a term which expands to @none, and the values MUST be
node objects"; "If the value contains a property expanding to @id, its value MUST be
equivalent to the referencing key" (modelling note: compared as strings, without expansion). -/
def wfIdMap (fuel : Nat) (g : GrammarEnv) (_key : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    JObj.uniqueKeys m &&
    m.all (fun e =>
      (g.idLike e.1 || e.1 == "@none" || g.expandsToNone e.1) &&
      e.2.asArray.all (fun x => match x with
        | .obj mm =>
          wfNodeObject n g false mm &&
          (match g.getKw mm "@id" with
            | some (.str s) => s == e.1
            | some _ => false
            | none => true)
        | _ => false))

/-- §9.12 Type Maps: keys "MUST be IRIs (IRI references or compact IRI (including blank node
identifiers)), terms, or the keyword @none, and the values MUST be node objects or strings
which expand to node objects". -/
def wfTypeMap (fuel : Nat) (g : GrammarEnv) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    JObj.uniqueKeys m &&
    m.all (fun e =>
      (g.idLike e.1 || isValidTerm e.1 || e.1 == "@none") &&
      e.2.asArray.all (fun x => match x with
        | .obj mm => wfNodeObject n g false mm
        | .str s => g.idLike s
        | _ => false))

/-- §9.9 Index Maps (values "string, number, true, false, null, node object, value object,
list object, set object, an array of zero or more of the above"), §9.9 graph index maps
("@container set to an array containing both @graph and @index": node objects), and §9.10
property-based index maps ("with @index set to a string. The values ... MUST be node objects
or strings which expand to node objects"). -/
def wfIndexMap (fuel : Nat) (g : GrammarEnv) (key : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let cs := g.containerOf key
    JObj.uniqueKeys m &&
    m.all (fun e => e.2.asArray.all (fun x =>
      if (g.indexMappingOf key).isSome then
        match x with
        | .obj mm => wfNodeObject n g false mm
        | .str s => g.idLike s
        | _ => false
      else if cs.contains "@graph" then
        match x with
        | .obj mm => wfNodeObject n g false mm || wfGraphObject n g mm
        | _ => false
      else
        match x with
        | .obj mm =>
          if g.hasKw mm "@value" then wfValueObject g mm
          else if g.hasKw mm "@list" then wfListOrSet n g "@list" mm
          else if g.hasKw mm "@set" then wfListOrSet n g "@set" mm
          else wfNodeObject n g false mm
        | .arr _ => false
        | _ => true))

/-- §9.15/§9.16 "@context": "MUST be null, an IRI reference, a context definition, or an
array composed of any of these". -/
def wfContextValue (fuel : Nat) (g : GrammarEnv) (v : JValue) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    v.asArray.all (fun x => match x with
      | .null => true
      | .str s => g.isIRIReference s
      | .obj m => wfContextDefinition n g m
      | _ => false)

/-- §9.15 Context Definitions. -/
def wfContextDefinition (fuel : Nat) (g : GrammarEnv) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    JObj.uniqueKeys m &&
    m.all (fun e =>
      let k := e.1
      let v := e.2
      -- "Within local contexts and expanded term definitions, keyword aliases MAY NOT used":
      -- keys are compared literally.
      if k == "@base" then
        -- "its value MUST be an IRI reference, or null"
        v.isNull || strSat g.isIRIReference v
      else if k == "@direction" then directionOk v
      else if k == "@import" then
        -- "its value MUST be an IRI reference"
        strSat g.isIRIReference v
      else if k == "@language" then v.isNull || strSat g.isBCP47 v
      else if k == "@propagate" || k == "@protected" then
        match v with
        | .bool _ => true
        | _ => false
      else if k == "@type" then
        -- "its value MUST be a map with only the entry @container set to @set, and
        -- optionally an entry @protected"
        match v with
        | .obj tm =>
          JObj.get? tm "@container" == some (.str "@set") &&
          JObj.keysWithin tm ["@container", "@protected"] &&
          (match JObj.get? tm "@protected" with
            | some (.bool _) | none => true
            | _ => false)
        | _ => false
      else if k == "@version" then
        -- "its value MUST be a number with the value 1.1"
        match v with
        | .num x => x.isOnePointOne
        | _ => false
      else if k == "@vocab" then
        -- "an IRI reference, a compact IRI, a blank node identifier, a term, or null"
        v.isNull || (match v with
          | .str s => g.idLike s || isValidTerm s
          | _ => false)
      -- keys "MUST be either terms, compact IRIs, IRIs, or one of the keywords"
      else if isKeyword k then false
      else if k == "" then false
      else
        -- "The value of keys that are not keywords MUST be either an IRI, a compact IRI, a
        -- term, a blank node identifier, a keyword, null, or an expanded term definition."
        -- §9.16 "The @context keyword MUST NOT be aliased."
        match v with
        | .null => true
        | .str s => s != "@context"
        | .obj tm => wfExpandedTermDefinition n g k tm
        | _ => false)

/-- §9.15.1 Expanded term definition. -/
def wfExpandedTermDefinition (fuel : Nat) (g : GrammarEnv) (term : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    JObj.uniqueKeys m &&
    -- "MUST be a map composed of zero or more keys from @id, @reverse, @type, @language,
    -- @container, @context, @prefix, @propagate, or @protected" (Modelling note: also @index,
    -- @nest, @direction, for which the section states value constraints; see Observations.)
    JObj.keysWithin m ["@id", "@reverse", "@type", "@language", "@container", "@context",
      "@prefix", "@propagate", "@protected", "@index", "@nest", "@direction"] &&
    -- "When the associated term is @type, the expanded term definition MUST NOT contain keys
    -- other than @container and @protected.  The value of @container is limited to the
    -- single value @set."
    (term != "@type" || (JObj.keysWithin m ["@container", "@protected"] &&
      (match JObj.get? m "@container" with
        | some c => c == .str "@set"
        | none => true))) &&
    -- "If the term being defined is not an IRI or a compact IRI and the active context does
    -- not have an @vocab mapping, the expanded term definition MUST include the @id key."
    (g.isIRI term || isCompactIRIForm term || g.hasVocab || JObj.has m "@id" ||
      JObj.has m "@reverse" || term == "@type") &&
    -- "Term definitions with keys which are of the form of an IRI or a compact IRI MUST NOT
    -- expand to an IRI other than the expansion of the key itself."
    (!(g.isIRI term || isCompactIRIForm term) ||
      (match JObj.get? m "@id" with
        | some (.str s) => g.expansion s == g.expansion term
        | _ => true)) &&
    -- "If an expanded term definition has an @reverse entry, it MUST NOT have @id or @nest
    -- entries at the same time, its value MUST be an IRI, a blank node identifier, a compact
    -- IRI, or a term.  If an @container entry exists, its value MUST be null, @set, or
    -- @index."
    (match JObj.get? m "@reverse" with
      | some r =>
        !JObj.has m "@id" && !JObj.has m "@nest" && strSat (fun s => !isKeyword s) r &&
        (match JObj.get? m "@container" with
          | some c => c == .null || c == .str "@set" || c == .str "@index"
          | none => true)
      | none => true) &&
    m.all (fun e =>
      let v := e.2
      match e.1 with
      -- "@id ... MUST be null, an IRI, a blank node identifier, a compact IRI, a term, or a
      -- keyword"; §9.16 "The @context keyword MUST NOT be aliased."
      | "@id" => v.isNull || strSat (fun s => s != "@context") v
      | "@reverse" => true
      -- "@type ... MUST be an IRI, a compact IRI, a term, null, or one of the keywords @id,
      -- @json, @none, or @vocab"
      | "@type" => v.isNull || strSat (fun s => !isKeyword s ||
          s == "@id" || s == "@json" || s == "@none" || s == "@vocab") v
      -- "@language ... MUST have the lexical form described in [BCP47] or be null"
      | "@language" => v.isNull || strSat g.isBCP47 v
      -- "@index ... MUST be an IRI, a compact IRI, or a term"
      | "@index" => strSat (fun s => !isKeyword s) v
      | "@container" => containerValueOk v
      -- "If an expanded term definition has an @context entry, it MUST be a valid context
      -- definition."
      | "@context" => wfContextValue n g v
      -- "@nest ... MUST be either @nest, or a term which expands to @nest"
      | "@nest" => strSat (fun s => s == "@nest" || g.expansion s == some "@nest") v
      -- "@prefix", "@propagate", "@protected": "MUST be true or false"
      | "@prefix" | "@propagate" | "@protected" =>
        match v with
        | .bool _ => true
        | _ => false
      | "@direction" => directionOk v
      | _ => false)

end

/-- Syntax §9: "A JSON-LD document MUST be a single node object, a map consisting of only the
entries @context and/or @graph, or an array of zero or more node objects." -/
def wfDocument (fuel : Nat) (g : GrammarEnv) (doc : JValue) : Bool :=
  match doc with
  | .obj m =>
    if m.all (fun e => g.isKw e.1 "@graph" || g.isKw e.1 "@context") then
      -- "if a map contains no keys other than @graph and @context, and the map is the root of
      -- the JSON-LD document, the map is not treated as a node object"
      JObj.uniqueKeys m && m.all (fun e =>
        if g.isKw e.1 "@context" then wfContextValue fuel g e.2
        -- Modelling note: §9 states no constraint on this @graph value; we require node
        -- objects or graph objects (Syntax Example 150 uses graph objects here).
        else e.2.asArray.all (fun x => match x with
          | .obj mm => wfNodeObject fuel g false mm || wfGraphObject fuel g mm
          | _ => false))
    else wfNodeObject fuel g true m
  | .arr xs => xs.all (fun x => match x with
      | .obj mm => wfNodeObject fuel g false mm
      | _ => false)
  | _ => false

/-- The well-formedness predicate as a `Prop`. -/
def WellFormedDocument (fuel : Nat) (g : GrammarEnv) (doc : JValue) : Prop :=
  wfDocument fuel g doc = true

/-- Build a `GrammarEnv` from an active context (Part 2): expansion is IRI expansion with
vocab true (API §1.4.1 "IRI expanding"), errors read as null. -/
def GrammarEnv.ofContext (fuel : Nat) (env : Env) (ac : ActiveContext) : GrammarEnv where
  expansion := fun s => match iriExpand fuel env ac s with
    | .ok r => r
    | .error _ => none
  containerOf := fun t => ((ac.termDef? t).bind (·.container)).getD []
  indexMappingOf := fun t => (ac.termDef? t).bind (·.index)
  hasVocab := ac.core.vocab.isSome
  isIRI := env.isIRI
  isIRIReference := env.isIRIReference
  isBCP47 := env.isWellFormedLanguageTag

end Owl2Verify.SemWeb.Full.JsonLdExpand
