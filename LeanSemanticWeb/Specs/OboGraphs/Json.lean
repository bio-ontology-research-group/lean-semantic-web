/-!
  LeanSemanticWeb.Specs.OboGraphs.Json

  OBO Graphs (geneontology/obographs, commit 4cbeffa235f850a1f6df3bbe5c37ee631dea93b4):
  the JSON level.

  * A JSON value type (`Json`).  The YAML form, which the README offers as an alternative
    serialisation of the same objects ("a developer-friendly JSON (or YAML) format"), is a
    parameter: a YAML reader is any function from text to `Json` (`YamlReader`).
  * The fragment of JSON Schema used by `schema/obographs-schema.json` (keywords `type`, `id`,
    `properties`, `items`, `enum`, `$ref`) as an inductive type `Schema`, a validator
    `Schema.valid` with the JSON Schema meaning of those keywords, and a renderer
    `Schema.toJson` back to JSON (used to check the transcription against the file).
  * The three schema files as data: `obographsSchema` (`schema/obographs-schema.json`),
    `graphSubschema` (`schema/subschemas/obographs-graph-schema.json`) and `metaSubschema`
    (`schema/subschemas/obographs-meta-schema.json`).

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.OboGraphs

/-! ## JSON values -/

/-- A JSON value (RFC 8259).  Numbers are integers here: the OBO Graphs schema has no numeric
property, so nothing depends on the number model (modelling note). Objects keep their member
order; duplicate names are allowed in the data and `Json.get?` reads the first one. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

/-- First member named `k` of an object member list. -/
def Json.lookup (k : String) : List (String × Json) → Option Json
  | [] => none
  | (k', v) :: rest => if k' = k then some v else Json.lookup k rest

/-- Member `k` of a JSON value, if it is an object having one. -/
def Json.get? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj kvs => Json.lookup k kvs
  | _ => none

/-- README, Overview: "OBO Graphs (OGs) are a graph-oriented way of representing ontologies
... in a developer-friendly JSON (or YAML) format."  YAML parsing is delegated: a YAML reader
is a parameter mapping a YAML text to the JSON value it denotes. -/
structure YamlReader where
  read : String → Option Json

/-! ## The JSON Schema fragment used by the OBO Graphs schema -/

/-- A JSON Schema built from the keywords that occur in the OBO Graphs schema files.
* `object id props`: `{"type":"object", "id":id, "properties":props}` (the `@context`
  property is `{"type":"object","id":"urn:jsonschema:java:lang:Object"}` with no
  `properties`; it is `object (some ..) []`, rendered without a `properties` key);
* `array items`: `{"type":"array","items":items}`;
* `string enum`: `{"type":"string"}`, with `"enum"` when `enum = some vs`;
* `boolean`: `{"type":"boolean"}`;
* `ref target`: `{"type":"object","$ref":target}`. -/
inductive Schema where
  | object (id : Option String) (props : List (String × Schema))
  | array (items : Schema)
  | string (enum : Option (List String))
  | boolean
  | ref (target : String)
  deriving Inhabited

/-- Schemas with an `id`, collected from a schema in document order (the targets a `$ref`
may name).  Fuel bounds the depth (modelling note: the schemas here have depth below 10). -/
def Schema.ids : Nat → Schema → List (String × Schema)
  | 0, _ => []
  | n + 1, s@(.object id props) =>
      (match id with | some i => [(i, s)] | none => []) ++
        (props.map (fun p => Schema.ids n p.2)).flatten
  | n + 1, .array items => Schema.ids n items
  | _, _ => []

/-- Resolve a `$ref` against an id table (first match). -/
def resolveRef (env : List (String × Schema)) (t : String) : Option Schema :=
  match env.find? (fun p => p.1 = t) with
  | some p => some p.2
  | none => none

/-- JSON Schema validation for this fragment, with fuel (each step through `properties`,
`items` or `$ref` consumes one unit).
* `type`: the instance must have the named JSON type.
* `properties`: each listed member that is present must validate; members not listed are
  allowed (no `additionalProperties` in the schema, so the default `true` applies); no member
  is required (no `required` keyword occurs in the schema files).
* `items`: every element must validate.
* `enum`: the string must be one of the values.
* `$ref`: the instance must be an object (the sibling `"type":"object"`) and validate against
  the schema with that `id`; an unresolvable reference fails (choice).
Fuel exhaustion answers `false`. -/
def Schema.valid (env : List (String × Schema)) : Nat → Schema → Json → Bool
  | 0, _, _ => false
  | _ + 1, .object _ [], .obj _ => true
  | n + 1, .object _ props, .obj kvs =>
      props.all (fun p =>
        match Json.lookup p.1 kvs with
        | none => true
        | some v => Schema.valid env n p.2 v)
  | n + 1, .array items, .arr xs => xs.all (fun x => Schema.valid env n items x)
  | _ + 1, .string none, .str _ => true
  | _ + 1, .string (some vs), .str s => vs.contains s
  | _ + 1, .boolean, .bool _ => true
  | n + 1, .ref t, j@(.obj _) =>
      match resolveRef env t with
      | some s => Schema.valid env n s j
      | none => false
  | _, _, _ => false

/-- Render a schema back to the JSON text structure of the schema files (key order as in the
files: `type`, `id`, `properties` / `items` / `enum` / `$ref`). -/
def Schema.toJson : Nat → Schema → Json
  | 0, _ => .null
  | n + 1, .object id props =>
      .obj ([("type", .str "object")] ++
        (match id with | some i => [("id", .str i)] | none => []) ++
        (if props.isEmpty then [] else
          [("properties", .obj (props.map (fun p => (p.1, Schema.toJson n p.2))))]))
  | n + 1, .array items => .obj [("type", .str "array"), ("items", Schema.toJson n items)]
  | _ + 1, .string none => .obj [("type", .str "string")]
  | _ + 1, .string (some vs) =>
      .obj [("type", .str "string"), ("enum", .arr (vs.map .str))]
  | _ + 1, .boolean => .obj [("type", .str "boolean")]
  | _ + 1, .ref t => .obj [("type", .str "object"), ("$ref", .str t)]

/-- Escape a string for JSON output (quotes and backslashes; the schema strings need no
other escapes). -/
def jsonEscape (s : String) : String :=
  String.join (s.toList.map (fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else c.toString))

/-- Compact JSON text of a value (used only to compare the transcription with the files). -/
def Json.render : Nat → Json → String
  | 0, _ => "null"
  | _ + 1, .null => "null"
  | _ + 1, .bool b => if b then "true" else "false"
  | _ + 1, .num n => toString n
  | _ + 1, .str s => "\"" ++ jsonEscape s ++ "\""
  | n + 1, .arr xs => "[" ++ ",".intercalate (xs.map (Json.render n)) ++ "]"
  | n + 1, .obj kvs =>
      "{" ++ ",".intercalate (kvs.map (fun p =>
        "\"" ++ jsonEscape p.1 ++ "\":" ++ Json.render n p.2)) ++ "}"

/-! ## The schema files as data

Transcribed from `schema/obographs-schema.json` and the two files under `schema/subschemas/`.
The transcription was compared with the files by rendering it with `Schema.toJson` and
comparing the parsed JSON for equality (see the coverage file, Validation). -/

/-- Common prefix of the schema `id`s. -/
def urn (s : String) : String := "urn:jsonschema:org:geneontology:obographs:core:model:" ++ s

/-- `id` of the Meta schema. -/
def metaId : String := urn "Meta"
/-- `id` of the Edge schema. -/
def edgeId : String := urn "Edge"

/-- Schema: array of strings. -/
def strArr : Schema := .array (.string none)
/-- Schema: `{"type":"object","$ref":Meta}`. -/
def metaRef : Schema := .ref metaId

/-- Meta: `definition` (DefinitionPropertyValue). -/
def definitionPVSchema : Schema :=
  .object (some (urn "meta:DefinitionPropertyValue"))
    [("pred", .string none), ("val", .string none), ("xrefs", strArr), ("meta", metaRef)]

/-- Meta: `synonyms` items (SynonymPropertyValue). -/
def synonymPVSchema : Schema :=
  .object (some (urn "meta:SynonymPropertyValue"))
    [("synonymType", .string none), ("pred", .string none), ("val", .string none),
     ("xrefs", strArr), ("meta", metaRef)]

/-- Meta: `xrefs` items (XrefPropertyValue). -/
def xrefPVSchema : Schema :=
  .object (some (urn "meta:XrefPropertyValue"))
    [("lbl", .string none), ("pred", .string none), ("val", .string none),
     ("xrefs", strArr), ("meta", metaRef)]

/-- Meta: `basicPropertyValues` items (BasicPropertyValue). -/
def basicPVSchema : Schema :=
  .object (some (urn "meta:BasicPropertyValue"))
    [("pred", .string none), ("val", .string none), ("xrefs", strArr), ("meta", metaRef)]

/-- The Meta object schema (inline definition, `id` `...model:Meta`): `definition`,
`comments`, `subsets`, `synonyms`, `xrefs`, `basicPropertyValues`, `version`, `deprecated`. -/
def metaSchema : Schema :=
  .object (some metaId)
    [("definition", definitionPVSchema), ("comments", strArr), ("subsets", strArr),
     ("synonyms", .array synonymPVSchema), ("xrefs", .array xrefPVSchema),
     ("basicPropertyValues", .array basicPVSchema), ("version", .string none),
     ("deprecated", .boolean)]

/-- Node: `id`, `lbl`, `type` (enum CLASS / INDIVIDUAL / PROPERTY), `propertyType` (enum
ANNOTATION / OBJECT / DATA), `meta`. -/
def nodeSchema : Schema :=
  .object (some (urn "Node"))
    [("id", .string none), ("lbl", .string none),
     ("type", .string (some ["CLASS", "INDIVIDUAL", "PROPERTY"])),
     ("propertyType", .string (some ["ANNOTATION", "OBJECT", "DATA"])), ("meta", metaRef)]

/-- Edge: `sub`, `pred`, `obj`, `meta`. -/
def edgeSchema : Schema :=
  .object (some edgeId)
    [("sub", .string none), ("pred", .string none), ("obj", .string none), ("meta", metaRef)]

/-- EquivalentNodesSet: `representativeNodeId`, `nodeIds`, `meta`. -/
def equivalentNodesSetSchema : Schema :=
  .object (some (urn "axiom:EquivalentNodesSet"))
    [("representativeNodeId", .string none), ("nodeIds", strArr), ("meta", metaRef)]

/-- ExistentialRestrictionExpression: `propertyId`, `fillerId`. -/
def existentialRestrictionSchema : Schema :=
  .object (some (urn "axiom:ExistentialRestrictionExpression"))
    [("propertyId", .string none), ("fillerId", .string none)]

/-- LogicalDefinitionAxiom: `definedClassId`, `genusIds`, `restrictions`, `meta`. -/
def logicalDefinitionAxiomSchema : Schema :=
  .object (some (urn "axiom:LogicalDefinitionAxiom"))
    [("definedClassId", .string none), ("genusIds", strArr),
     ("restrictions", .array existentialRestrictionSchema), ("meta", metaRef)]

/-- DomainRangeAxiom: `predicateId`, `domainClassIds`, `rangeClassIds`,
`allValuesFromEdges` (items `$ref` Edge), `meta`. -/
def domainRangeAxiomSchema : Schema :=
  .object (some (urn "axiom:DomainRangeAxiom"))
    [("predicateId", .string none), ("domainClassIds", strArr), ("rangeClassIds", strArr),
     ("allValuesFromEdges", .array (.ref edgeId)), ("meta", metaRef)]

/-- PropertyChainAxiom: `predicateId`, `chainPredicateIds`, `meta`. -/
def propertyChainAxiomSchema : Schema :=
  .object (some (urn "axiom:PropertyChainAxiom"))
    [("predicateId", .string none), ("chainPredicateIds", strArr), ("meta", metaRef)]

/-- Graph, with its `meta` given by the schema `m` (a `$ref` in the main file, the inline
Meta schema in the graph subschema). -/
def graphSchemaWith (m : Schema) : Schema :=
  .object (some (urn "Graph"))
    [("id", .string none), ("lbl", .string none), ("meta", m),
     ("nodes", .array nodeSchema), ("edges", .array edgeSchema),
     ("equivalentNodesSets", .array equivalentNodesSetSchema),
     ("logicalDefinitionAxioms", .array logicalDefinitionAxiomSchema),
     ("domainRangeAxioms", .array domainRangeAxiomSchema),
     ("propertyChainAxioms", .array propertyChainAxiomSchema)]

/-- `schema/obographs-schema.json`: GraphDocument with `@context` (any object), `meta`
(inline Meta) and `graphs` (array of Graph whose `meta` refers to Meta). -/
def obographsSchema : Schema :=
  .object (some (urn "GraphDocument"))
    [("@context", .object (some "urn:jsonschema:java:lang:Object") []),
     ("meta", metaSchema), ("graphs", .array (graphSchemaWith metaRef))]

/-- `schema/subschemas/obographs-graph-schema.json`: Graph with inline Meta. -/
def graphSubschema : Schema := graphSchemaWith metaSchema

/-- `schema/subschemas/obographs-meta-schema.json`: Meta. -/
def metaSubschema : Schema := metaSchema

/-- Fuel used for schema operations (depth of the schemas plus nesting of instances; the
recursion through `meta` consumes fuel, so this bounds the Meta nesting depth that can be
validated: modelling note). -/
def schemaFuel : Nat := 40

/-- Validation of a whole instance against one of the schema files, with the `$ref` targets
collected from that file. -/
def validAgainst (s : Schema) (j : Json) : Bool :=
  Schema.valid (Schema.ids schemaFuel s) schemaFuel s j

/-- Validation against the main schema: a GraphDocument instance. -/
def validDocument (j : Json) : Bool := validAgainst obographsSchema j

/-! ## Basic facts -/

theorem obographsSchema_defines_meta :
    (resolveRef (Schema.ids schemaFuel obographsSchema) metaId).isSome = true := by decide

theorem obographsSchema_defines_edge :
    (resolveRef (Schema.ids schemaFuel obographsSchema) edgeId).isSome = true := by decide

theorem graphSubschema_defines_refs :
    (resolveRef (Schema.ids schemaFuel graphSubschema) metaId).isSome = true ∧
    (resolveRef (Schema.ids schemaFuel graphSubschema) edgeId).isSome = true := by decide

/-- No property is required: the empty object is a valid GraphDocument. -/
theorem empty_document_valid : validDocument (.obj []) = true := by decide

/-- A node `type` outside the enum is rejected. -/
theorem node_type_enum :
    validDocument (.obj [("graphs", .arr [.obj [("nodes",
      .arr [.obj [("id", .str "X:1"), ("type", .str "CONCEPT")]])]])]) = false := by decide

/-- Members not named in the schema are allowed (no `additionalProperties`). -/
theorem extra_members_allowed :
    validDocument (.obj [("graphs", .arr [.obj [("foo", .num 1)]])]) = true := by decide

end LeanSemanticWeb.Specs.OboGraphs
