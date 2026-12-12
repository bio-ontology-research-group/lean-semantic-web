import Owl2Verify.SemWeb.Full.LinkMl.Instances
/-!
  Owl2Verify.SemWeb.Full.LinkMl.Metamodel

  LinkML specification, Part 3 (Schema Data Model): schemas are instances of the metaclass
  `SchemaDefinition` of the LinkML metamodel. Schemas are therefore represented, as the
  specification does, by `Instance` values of Part 2; this file adds

  * accessors and constructors for schema instances (`get`, `strOf`, `L`, `K`, ...);
  * the six "Normative subset metaslots" tables (SchemaDefinition, ClassDefinition,
    SlotDefinition, EnumDefinition, TypeDefinition, Prefix) as data, row by row;
  * the default types (Part 3 list, and the type URIs of `types.yaml`, which the specification
    delegates to);
  * the metaslots marked inheritable (delegated to `meta.yaml`);
  * the normative-subset metamodel `mM` built from the tables, so that schemas can be
    validated as instances (Part 4 "Metamodel Conformance Rules", Part 5 "Schema Validation").
-/

namespace Owl2Verify.SemWeb.Full.LinkMl

open Instance

/-! ## Accessors and constructors -/

/-- A string-typed atomic instance `String^"s"`. -/
abbrev S (s : String) : Instance := .typ "String" (.str s)
/-- A Boolean atomic instance `Boolean^b`. -/
abbrev Bo (b : Bool) : Instance := .typ "Boolean" (.bool b)
/-- An integer atomic instance `Integer^n`. -/
abbrev In (n : Int) : Instance := .typ "Integer" (.num ⟨.integer, n, 0⟩)
/-- A reference `C&"v"`. -/
abbrev Rf (c v : String) : Instance := .ref c (.str v)

/-- Part 4, "Lookup Functions" (without resolution): **i**.`slot`, the value of the assignment of
`slot` in `i`, `None` if absent or if `i` is not an object. -/
def get (i : Instance) (s : String) : Instance :=
  match i with
  | .obj _ as => (lookupA s as).getD .none
  | _ => .none

/-- The string of an atomic instance whose value is a string (`T^"s"`, `C&"s"`, `E["s"]`). -/
def strOf : Instance → Option String
  | .typ _ (.str s) => some s
  | .ref _ (.str s) => some s
  | .enum _ (.str s) => some s
  | _ => none

/-- The Boolean of an atomic instance (absent or non-Boolean values count as false). -/
def boolOf : Instance → Bool
  | .typ _ (.bool b) => b
  | _ => false

/-- Is the value `None`? -/
def isNone : Instance → Bool
  | .none => true
  | _ => false

/-- Part 4, "Normalize as List Function": **L**(None) = [], **L**([v1, ...]) = [v1, ...],
**L**(v) = [v] otherwise. -/
def L : Instance → List Instance
  | .none => []
  | .coll xs => xs
  | v => [v]

/-- Part 4, "Identifier Value Function": **K**(v) = v.**name** (in the metamodel the identifier
slot is always `name`). -/
def K (v : Instance) : Instance := get v "name"

/-- The name string of an element. -/
def nameOf (v : Instance) : Option String := strOf (K v)

/-- Strings of all members of `L(v)`. -/
def strsOf (v : Instance) : List String := (L v).filterMap strOf

/-- Set (or replace) an assignment. -/
def setA (s : String) (v : Instance) : List (String × Instance) → List (String × Instance)
  | [] => [(s, v)]
  | (t, w) :: r => if s == t then (s, v) :: r else (t, w) :: setA s v r

/-- `i.s := v` on an object (no effect on non-objects). -/
def put (i : Instance) (s : String) (v : Instance) : Instance :=
  match i with
  | .obj c as => .obj c (setA s v as)
  | j => j

/-- `m.coll[key]`: the member of the collection `m.<coll>` whose identifier **K** is `key`,
as in `m.classes["Person"]`. -/
def index (m : Instance) (coll key : String) : Instance :=
  ((L (get m coll)).find? (fun e => nameOf e == some key)).getD .none

/-- Names of the members of `m.<coll>`. -/
def namesIn (m : Instance) (coll : String) : List String := (L (get m coll)).filterMap nameOf

/-! ## Part 3: the metamodel and metaclasses -/

/-- A row of a "Normative subset metaslots" table: name, cardinality (`1..1` gives
`required`, `0..*` gives `many`), range, and whether the description marks it
**identifier**. -/
structure MetaslotRow where
  name : String
  required : Bool
  many : Bool
  range : String
  identifier : Bool := false
deriving Repr, DecidableEq

/-- `0..1` row. -/
abbrev opt (n r : String) : MetaslotRow := ⟨n, false, false, r, false⟩
/-- `0..*` row. -/
abbrev mny (n r : String) : MetaslotRow := ⟨n, false, true, r, false⟩
/-- `1..1` row. -/
abbrev req (n r : String) : MetaslotRow := ⟨n, true, false, r, false⟩
/-- `1..1` identifier row (`name`). -/
abbrev idr (n r : String) : MetaslotRow := ⟨n, true, false, r, true⟩

/-- Part 3, "SchemaDefinition: Normative subset metaslots" (14 rows). -/
def schemaDefinitionRows : List MetaslotRow := [
  req "id" "xsd:anyURI", idr "name" "xsd:string", mny "classes" "ClassDefinition",
  mny "slot_definitions" "SlotDefinition", mny "enums" "EnumDefinition",
  mny "subsets" "SubsetDefinition", mny "prefixes" "Prefix", opt "default_prefix" "xsd:string",
  opt "default_range" "TypeDefinition", mny "settings" "Setting", mny "imports" "xsd:anyURI",
  opt "rank" "xsd:integer", mny "id_prefixes" "xsd:string", opt "from_schema" "xsd:anyURI"]

/-- Part 3, "ClassDefinition: Normative subset metaslots" (24 rows). -/
def classDefinitionRows : List MetaslotRow := [
  idr "name" "xsd:string", opt "class_uri" "xsd:anyURI", opt "is_a" "ClassDefinition",
  mny "mixins" "ClassDefinition", mny "slots" "SlotDefinition", mny "slot_usage" "SlotDefinition",
  mny "attributes" "SlotDefinition", opt "tree_root" "xsd:boolean", opt "rank" "xsd:integer",
  mny "any_of" "AnonymousClassExpression", mny "exactly_one_of" "AnonymousClassExpression",
  mny "none_of" "AnonymousClassExpression", mny "all_of" "AnonymousClassExpression",
  mny "union_of" "ClassDefinition", mny "unique_keys" "UniqueKey", mny "rules" "ClassRule",
  mny "classification_rules" "AnonymousClassExpression", mny "disjoint_with" "ClassDefinition",
  mny "slot_conditions" "SlotDefinition", opt "abstract" "xsd:boolean", opt "mixin" "xsd:boolean",
  opt "string_serialization" "xsd:string", mny "id_prefixes" "xsd:string",
  opt "from_schema" "xsd:anyURI"]

/-- Part 3, "SlotDefinition: Normative subset metaslots" (57 rows). -/
def slotDefinitionRows : List MetaslotRow := [
  idr "name" "xsd:string", opt "slot_uri" "xsd:anyURI", opt "identifier" "xsd:boolean",
  opt "alias" "xsd:string", opt "multivalued" "xsd:boolean", opt "required" "xsd:boolean",
  opt "recommended" "xsd:boolean", opt "is_a" "SlotDefinition", mny "mixins" "SlotDefinition",
  opt "inlined" "xsd:boolean", opt "inlined_as_list" "xsd:boolean", opt "pattern" "xsd:string",
  opt "rank" "xsd:integer", mny "any_of" "AnonymousSlotExpression",
  mny "exactly_one_of" "AnonymousSlotExpression", mny "none_of" "AnonymousSlotExpression",
  mny "all_of" "AnonymousSlotExpression", opt "domain" "ClassDefinition",
  opt "inherited" "xsd:boolean", opt "ifabsent" "xsd:string",
  opt "list_elements_unique" "xsd:boolean", opt "list_elements_ordered" "xsd:boolean",
  opt "shared" "xsd:boolean", opt "key" "xsd:boolean", opt "designates_type" "xsd:boolean",
  opt "symmetric" "xsd:boolean", opt "reflexive" "xsd:boolean",
  opt "locally_reflexive" "xsd:boolean", opt "irreflexive" "xsd:boolean",
  opt "asymmetric" "xsd:boolean", opt "transitive" "xsd:boolean", opt "inverse" "SlotDefinition",
  opt "transitive_form_of" "SlotDefinition", opt "reflexive_transitive_form_of" "SlotDefinition",
  opt "slot_group" "SlotDefinition", opt "is_grouping_slot" "xsd:boolean",
  mny "disjoint_with" "SlotDefinition", mny "union_of" "SlotDefinition", opt "range" "Element",
  opt "range_expression" "AnonymousClassExpression", opt "enum_range" "EnumExpression",
  opt "minimum_value" "linkml:Any", opt "maximum_value" "linkml:Any",
  opt "structured_pattern" "PatternExpression", opt "implicit_prefix" "xsd:string",
  opt "equals_string" "xsd:string", mny "equals_string_in" "xsd:string",
  opt "equals_expression" "xsd:string", opt "minimum_cardinality" "xsd:integer",
  opt "maximum_cardinality" "xsd:integer", opt "has_member" "AnonymousSlotExpression",
  mny "all_members" "SlotDefinition", opt "abstract" "xsd:boolean", opt "mixin" "xsd:boolean",
  opt "string_serialization" "xsd:string", mny "id_prefixes" "xsd:string",
  opt "from_schema" "xsd:anyURI"]

/-- Part 3, "EnumDefinition: Normative subset metaslots" (19 rows). -/
def enumDefinitionRows : List MetaslotRow := [
  idr "name" "xsd:string", opt "is_a" "Definition", mny "mixins" "Definition",
  opt "rank" "xsd:integer", opt "enum_uri" "xsd:anyURI", opt "code_set" "xsd:anyURI",
  opt "pv_formula" "PvFormulaOptions", mny "permissible_values" "PermissibleValue",
  mny "include" "AnonymousEnumExpression", mny "minus" "AnonymousEnumExpression",
  mny "inherits" "EnumDefinition", opt "reachable_from" "ReachabilityQuery",
  opt "matches" "MatchQuery", mny "concepts" "xsd:anyURI", opt "abstract" "xsd:boolean",
  opt "mixin" "xsd:boolean", opt "string_serialization" "xsd:string",
  mny "id_prefixes" "xsd:string", opt "from_schema" "xsd:anyURI"]

/-- Part 3, "TypeDefinition: Normative subset metaslots" (20 rows). -/
def typeDefinitionRows : List MetaslotRow := [
  idr "name" "xsd:string", opt "type_uri" "xsd:anyURI", opt "typeof" "TypeDefinition",
  opt "base" "xsd:string", opt "repr" "xsd:string", opt "pattern" "xsd:string",
  opt "rank" "xsd:integer", mny "any_of" "AnonymousTypeExpression",
  mny "exactly_one_of" "AnonymousTypeExpression", mny "none_of" "AnonymousTypeExpression",
  mny "all_of" "AnonymousTypeExpression", mny "union_of" "TypeDefinition",
  opt "structured_pattern" "PatternExpression", opt "implicit_prefix" "xsd:string",
  opt "equals_string" "xsd:string", mny "equals_string_in" "xsd:string",
  opt "minimum_value" "xsd:integer", opt "maximum_value" "xsd:integer",
  mny "id_prefixes" "xsd:string", opt "from_schema" "xsd:anyURI"]

/-- Part 3, "Prefix: Normative subset metaslots" (2 rows). -/
def prefixRows : List MetaslotRow := [
  opt "prefix_prefix" "xsd:string", req "prefix_reference" "xsd:anyURI"]

theorem table_sizes :
    schemaDefinitionRows.length = 14 ∧ classDefinitionRows.length = 24 ∧
    slotDefinitionRows.length = 57 ∧ enumDefinitionRows.length = 19 ∧
    typeDefinitionRows.length = 20 ∧ prefixRows.length = 2 := by decide +kernel

/-- Every table names each metaslot once. -/
theorem tables_nodup :
    nodupS (schemaDefinitionRows.map (·.name)) = true ∧
    nodupS (classDefinitionRows.map (·.name)) = true ∧
    nodupS (slotDefinitionRows.map (·.name)) = true ∧
    nodupS (enumDefinitionRows.map (·.name)) = true ∧
    nodupS (typeDefinitionRows.map (·.name)) = true := by decide +kernel

/-- The metaclasses with a normative-subset table. -/
inductive MetaClass | schemaDefinition | classDefinition | slotDefinition | enumDefinition
  | typeDefinition | prefix
deriving DecidableEq, Repr

/-- The metaclass's name in the metamodel. -/
def MetaClass.name : MetaClass → String
  | .schemaDefinition => "SchemaDefinition" | .classDefinition => "ClassDefinition"
  | .slotDefinition => "SlotDefinition" | .enumDefinition => "EnumDefinition"
  | .typeDefinition => "TypeDefinition" | .prefix => "Prefix"

/-- The normative metaslot table of each metaclass. -/
def MetaClass.rows : MetaClass → List MetaslotRow
  | .schemaDefinition => schemaDefinitionRows | .classDefinition => classDefinitionRows
  | .slotDefinition => slotDefinitionRows | .enumDefinition => enumDefinitionRows
  | .typeDefinition => typeDefinitionRows | .prefix => prefixRows

/-- Part 3: instances of ClassDefinition, EnumDefinition and TypeDefinition are themselves
*instantiable*; instances of SlotDefinition are not. -/
def MetaClass.instantiable : MetaClass → Bool
  | .classDefinition | .enumDefinition | .typeDefinition => true
  | _ => false

/-- Part 3, "ClassExpressions and anonymous ClassExpressions": for each core definition type
`<D>` the triad `<D>Expression`, `Anonymous<D>Expression`, `<D>Definition`. -/
def triad (d : String) : String × String × String :=
  (d ++ "Expression", "Anonymous" ++ d ++ "Expression", d ++ "Definition")

example : triad "Class" = ("ClassExpression", "AnonymousClassExpression", "ClassDefinition") :=
  by decide +kernel

/-- Part 3, "Metamodel": "Every LinkML schema *m* is itself an instance of a special class
SchemaDefinition". -/
def isSchemaInstance : Instance → Bool
  | .obj c _ => c == "SchemaDefinition"
  | _ => false

/-! ## Metaslot facts used by the derivation algorithms -/

/-- Find a row by name. -/
def findRow (n : String) : List MetaslotRow → Option MetaslotRow
  | [] => none
  | r :: rs => if r.name == n then some r else findRow n rs

/-- A slot metaslot is multivalued (`0..*` in the SlotDefinition table). Metaslots outside the
normative table count as single-valued. -/
def metaslotMany (n : String) : Bool := ((findRow n slotDefinitionRows).map (·.many)).getD false

/-- A slot metaslot has range boolean. -/
def metaslotBoolean (n : String) : Bool :=
  ((findRow n slotDefinitionRows).map (·.range == "xsd:boolean")).getD false

/-- The metaslots "marked inheritable" (Part 4, "Calculate Derived Slot"). The specification
does not list them; this is the list of slots with `inherited: true` in `meta.yaml` (fetched
with the specification), a delegated parameter. -/
def inheritableMetaslots : List String := [
  "defining_slots", "domain", "range", "multivalued", "array", "inherited", "readonly",
  "ifabsent", "value_presence", "equals_string", "equals_number", "equals_expression",
  "exact_cardinality", "minimum_cardinality", "maximum_cardinality", "equals_string_in",
  "equals_number_in", "required", "recommended", "inapplicable", "inlined", "inlined_as_list",
  "inlined_as_simple_dict", "list_elements_ordered", "list_elements_unique", "shared", "key",
  "identifier", "designates_type", "role", "minimum_value", "maximum_value", "pattern", "syntax",
  "structured_pattern", "base", "type_uri", "repr", "represents_relationship",
  "relational_role"]

/-- Is a metaslot inheritable? -/
def inheritable (n : String) : Bool := memS n inheritableMetaslots

/-! ## Part 3: Default types -/

/-- Part 3, "Default Types": the fourteen types listed, with the implementation name given in
parentheses and the description. -/
def defaultTypesListed : List (String × String × String) := [
  ("Boolean", "Bool", "A binary (true or false) value"),
  ("Date", "XSDDate", "a date (year, month and day) in an idealized calendar"),
  ("Datetime", "XSDDateTime", "The combination of a date and time"),
  ("Decimal", "Decimal", "A real number with arbitrary precision that conforms to the xsd:decimal specification"),
  ("Double", "float", "A real number that conforms to the xsd:double specification"),
  ("Float", "float", "A real number that conforms to the xsd:float specification"),
  ("Integer", "int", "An integer"),
  ("Ncname", "NCName", "Prefix part of CURIE"),
  ("Nodeidentifier", "NodeIdentifier", "A URI, CURIE or BNODE that represents a node in a model."),
  ("Objectidentifier", "ElementIdentifier", "A URI or CURIE that represents an object in the model."),
  ("String", "str", "A character string"),
  ("Time", "XSDTime", "A time object represents a (local) time of day, independent of any particular day"),
  ("Uri", "URI", "a complete URI"),
  ("Uriorcurie", "URIorCURIE", "a URI or a CURIE")]

/-- The type schema `types.yaml` (delegated by Part 3): type name and `uri`, in file order
(19 types; the specification lists 14). -/
def typesYaml : List (String × String) := [
  ("string", "xsd:string"), ("integer", "xsd:integer"), ("boolean", "xsd:boolean"),
  ("float", "xsd:float"), ("double", "xsd:double"), ("decimal", "xsd:decimal"),
  ("time", "xsd:time"), ("date", "xsd:date"), ("datetime", "xsd:dateTime"),
  ("date_or_datetime", "linkml:DateOrDatetime"), ("uriorcurie", "xsd:anyURI"),
  ("curie", "xsd:string"), ("uri", "xsd:anyURI"), ("ncname", "xsd:string"),
  ("objectidentifier", "shex:iri"), ("nodeidentifier", "shex:nonLiteral"),
  ("jsonpointer", "xsd:string"), ("jsonpath", "xsd:string"), ("sparqlpath", "xsd:string")]

/-- ASCII lower case. -/
def lowerC (c : Char) : Char := if inRng c 0x41 0x5A then Char.ofNat (c.toNat + 32) else c

/-- ASCII lower case of a string. -/
def lower (s : String) : String := String.ofList (s.toList.map lowerC)

/-- Every listed default type is in `types.yaml` (comparing names in lower case: the
specification capitalises the names, `types.yaml` does not); five `types.yaml` types are not
listed (Observation 14). -/
theorem default_types_in_types_yaml :
    defaultTypesListed.all (fun t => memS (lower t.1) (typesYaml.map Prod.fst)) = true ∧
    (typesYaml.map Prod.fst).filter (fun n => !memS n (defaultTypesListed.map (lower ·.1))) =
      ["date_or_datetime", "curie", "jsonpointer", "jsonpath", "sparqlpath"] := by decide +kernel

/-- The type schema `linkml:types` as a schema instance (used as an import). The URIs are
written as CURIEs, as in `types.yaml`. -/
def typesSchema : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "https://w3id.org/linkml/types"), ("name", S "types"),
    ("prefixes", .coll [
      .obj "Prefix" [("prefix_prefix", S "xsd"),
                     ("prefix_reference", S "http://www.w3.org/2001/XMLSchema#")],
      .obj "Prefix" [("prefix_prefix", S "linkml"), ("prefix_reference", S "https://w3id.org/linkml/")],
      .obj "Prefix" [("prefix_prefix", S "shex"), ("prefix_reference", S "http://www.w3.org/ns/shex#")]]),
    ("default_prefix", S "linkml"),
    ("types", .coll (typesYaml.map fun (n, u) =>
      .obj "TypeDefinition" [("name", S n), ("uri", S u)]))]

/-! ## Part 3: Prefix examples -/

/-- Part 3, "Prefix Example, YAML": four prefixes. -/
def prefixExampleYaml : List (String × String) := [
  ("linkml", "https://w3id.org/linkml/"), ("schema", "http://schema.org/"),
  ("wgs", "http://www.w3.org/2003/01/geo/wgs84_pos#"), ("qudt", "http://qudt.org/1.1/schema/qudt#")]

/-- Part 3, "Prefix Example, Functional Syntax" (the `Ncname("...")` call form of the example
is read as `Ncname^"..."`). -/
def prefixExampleFun : List (String × String) := [
  ("linkml", "https://w3id.org/linkml/"), ("schema", "http://schema.org"),
  ("wgs", "http://www.w3.org/2003/01/geo/wgs84_pos#"), ("qudt", "http://qudt.org/1.1/schema/qudt#")]

/-- The two Prefix examples, which claim to show the same schema, differ in the `schema`
prefix (`http://schema.org` vs `http://schema.org/`) (Observation 13). -/
theorem prefix_examples_differ : prefixExampleYaml ≠ prefixExampleFun := by decide +kernel

/-! ## The normative-subset metamodel as a schema -/

/-- Range of a metaslot row as a schema element name. -/
def rowRange (r : String) : String :=
  if r == "xsd:string" then "string" else if r == "xsd:anyURI" then "uri"
  else if r == "xsd:boolean" then "boolean" else if r == "xsd:integer" then "integer"
  else if r == "linkml:Any" then "Any" else r

/-- Containment metaslots, whose values are inlined objects (from `meta.yaml`; the
specification's tables do not say which metaslots are inlined). -/
def inlinedMetaslots : List String := [
  "classes", "slot_definitions", "enums", "subsets", "prefixes", "settings", "slot_usage",
  "attributes", "any_of", "exactly_one_of", "none_of", "all_of", "unique_keys", "rules",
  "classification_rules", "slot_conditions", "permissible_values", "include", "minus",
  "reachable_from", "matches", "range_expression", "enum_range", "structured_pattern",
  "has_member", "all_members"]

/-- A metaslot row as a slot definition (attribute) of the metamodel. -/
def rowSlot (r : MetaslotRow) : Instance :=
  .obj "SlotDefinition" ([("name", S r.name), ("range", S (rowRange r.range))] ++
    (if r.many then [("multivalued", Bo true)] else []) ++
    (if r.required then [("required", Bo true)] else []) ++
    (if r.identifier then [("identifier", Bo true)] else []) ++
    (if memS r.name inlinedMetaslots then [("inlined", Bo true)]
     else if (rowRange r.range).toList.head?.map (fun c => inRng c 0x41 0x5A) == some true then
       [("inlined", Bo false)] else []))

/-- The normative-subset metamodel *m*<sup>M</sup>, as a SchemaDefinition instance whose classes
are the six metaclasses with their table rows as attributes, and whose types are the four XSD
types used by the tables (plus the types of `types.yaml`). -/
def metamodel : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "https://w3id.org/linkml/meta"), ("name", S "meta"),
    ("default_prefix", S "linkml"),
    ("prefixes", .coll [.obj "Prefix" [("prefix_prefix", S "linkml"),
                                       ("prefix_reference", S "https://w3id.org/linkml/")]]),
    ("classes", .coll ([MetaClass.schemaDefinition, .classDefinition, .slotDefinition,
        .enumDefinition, .typeDefinition, .prefix].map fun mc =>
      .obj "ClassDefinition" [("name", S mc.name), ("attributes", .coll (mc.rows.map rowSlot))])),
    ("types", get typesSchema "types")]

example : namesIn metamodel "classes" =
    ["SchemaDefinition", "ClassDefinition", "SlotDefinition", "EnumDefinition",
     "TypeDefinition", "Prefix"] := by decide +kernel

end Owl2Verify.SemWeb.Full.LinkMl
