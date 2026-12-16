import Owl2Verify.SemWeb.Full.LinkMl.Mapping
/-!
  Owl2Verify.SemWeb.Full.LinkMl.Examples

  LinkML specification, Part 3 "Complete Schema Example (Informative)" and the schema
  examples of Part 3, checked against the derivation rules of Part 4 and, as instances of the
  metamodel, against the validation procedure of Part 5 ("Schema Validation": "A LinkML schema
  is a LinkML instance that conforms to the LinkML metamodel").
-/

namespace Owl2Verify.SemWeb.Full.LinkMl

/-- The complete schema example in functional syntax, as printed, with every `...` left out
and the missing commas between `prefix_prefix=` and `prefix_reference=` inserted. -/
def completeSchemaFS : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "http://example.org/organization"), ("name", S "organization"),
    ("prefixes", .coll [
      .obj "Prefix" [("prefix_prefix", .typ "Ncname" (sv "linkml")),
                     ("prefix_reference", .typ "Uri" (sv "https://w3id.org/linkml/"))],
      .obj "Prefix" [("prefix_prefix", .typ "Ncname" (sv "org")),
                     ("prefix_reference", .typ "Uri" (sv "http://example.org/organization/"))],
      .obj "Prefix" [("prefix_prefix", .typ "Ncname" (sv "schema")),
                     ("prefix_reference", .typ "Uri" (sv "http://schema.org"))],
      .obj "Prefix" [("prefix_prefix", .typ "Ncname" (sv "wgs")),
                     ("prefix_reference", .typ "Uri" (sv "http://www.w3.org/2003/01/geo/wgs84_pos#"))],
      .obj "Prefix" [("prefix_prefix", .typ "Ncname" (sv "qudt")),
                     ("prefix_reference", .typ "Uri" (sv "http://qudt.org/1.1/schema/qudt#"))]]),
    ("default_prefix", S "org"),
    ("imports", .coll [.typ "Uriorcurie" (sv "linkml:types")]),
    ("classes", .coll [
      .obj "ClassDefinition" [("name", S "Person"), ("slots", .coll [
        Rf "SlotDefinition" "id", Rf "SlotDefinition" "name", Rf "SlotDefinition" "height",
        Rf "SlotDefinition" "age", Rf "SlotDefinition" "knows", Rf "SlotDefinition" "job"])],
      .obj "ClassDefinition" [("name", S "Organization"), ("slots", .coll [Rf "SlotDefinition" "id"])]]),
    ("slots", .coll [
      .obj "SlotDefinition" [("name", Rf "SlotDefinition" "id"), ("identifier", Bo true),
        ("description", S "..."), ("range", Rf "TypeDefinition" "String")],
      .obj "SlotDefinition" [("name", Rf "SlotDefinition" "name"),
        ("description", Rf "SlotDefinition" "...")],
      .obj "SlotDefinition" [("name", S "occupation")],
      .obj "SlotDefinition" [("name", S "date_of_birth")],
      .obj "SlotDefinition" [("name", S "knows"), ("description", S "..."),
        ("range", Rf "ClassDefinition" "Person"), ("multivalued", Bo true)]]),
    ("enums", .coll [.obj "EnumDefinition" [("name", S "JobCode"), ("permissible_values", .coll [])]]),
    ("types", .coll [.obj "TypeDefinition" [("name", S "Date")],
                     .obj "TypeDefinition" [("name", S "String")]])]

/-- The slots of `Person` in the YAML form of the same example. -/
def completeSchemaYamlPersonSlots : List String :=
  ["id", "name", "height", "date_of_birth", "occupation", "knows"]

/-- The two serializations of the complete example, which the text presents as the same
schema, list different slots for `Person` (Observation 12). -/
theorem complete_example_forms_differ :
    strsOf (get (index completeSchemaFS "classes" "Person") "slots") ≠
      completeSchemaYamlPersonSlots := by decide +kernel

/-- In the derived schema of the functional form, `Person` refers to slots `height`, `age` and
`job` that the schema does not define (rule "Each referenced entity must be present"). -/
theorem complete_example_unresolved :
    unresolvedRefs (derived exEnv completeSchemaFS) = ["height", "age", "job"] := by
  decide +kernel

/-- Validated as an instance of the normative-subset metamodel, the example uses the
schema-level keys `slots` and `types`, which the SchemaDefinition table does not list (it
lists `slot_definitions` and no types) (Observation 11). -/
theorem complete_example_against_metamodel :
    let rs := (validate ve0 metamodel "SchemaDefinition" completeSchemaFS).results
    rs.contains ⟨.applicableSlot, [], "slots"⟩ = true ∧
    rs.contains ⟨.applicableSlot, [], "types"⟩ = true := by decide +kernel

/-- Part 3 "Class Definition Example": `NamedThing` (abstract, slots `id`, `name`) and `Person`
(is_a `NamedThing`, attributes `height`, `age`), elisions left out. -/
def classExample : Instance :=
  .obj "SchemaDefinition" [("id", S "http://example.org/c"), ("name", S "c"),
    ("default_prefix", S "ex"), ("prefixes", .coll [pfx "ex" "http://example.org/"]),
    ("types", get typesSchema "types"),
    ("slots", .coll [slt "id" [("range", S "string"), ("identifier", Bo true)],
                     slt "name" [("range", S "string")]]),
    ("classes", .coll [
      .obj "ClassDefinition" [("name", S "NamedThing"), ("abstract", Bo true),
        ("slots", .coll [Rf "SlotDefinitionReference" "id", Rf "SlotDefinitionReference" "name"])],
      .obj "ClassDefinition" [("name", S "Person"), ("description", S "A person, living or dead"),
        ("is_a", Rf "ClassDefinitionReference" "NamedThing"),
        ("attributes", .coll [slt "height" [("range", S "float")], slt "age" [("range", S "integer")]])]])]

/-- `Person` has the slots of `NamedThing` and its own attributes; an instance of the abstract
class `NamedThing` fails the Abstract check, an instance of `Person` passes. -/
theorem class_example :
    applicableSlots (derived exEnv classExample) "Person" = ["height", "age", "id", "name"] ∧
    checksOf ve0 classExample "NamedThing" (.obj "NamedThing" [("id", .typ "string" (sv "x"))]) =
      [.abstract] ∧
    checksOf ve0 classExample "NamedThing" (.obj "Person" [("id", .typ "string" (sv "x")),
      ("age", .typ "integer" (iv 3))]) = [] := by decide +kernel

/-- The class and slot conformance rules find nothing in the derived class example (the type
rules reject three imported default types, see `default_types_not_all_xsd`). -/
example :
    let md := derived exEnv classExample
    (L (get md "classes")).flatMap (classFindings md) ++
      (L (get md "slots")).flatMap (slotFindings md) = [] ∧
    unresolvedRefs md = [] ∧ duplicateNames md = [] := by decide +kernel

/-! ## CURIE decomposition with delegated NCName and irelative-ref -/

/-- Part 4: `curie := [[prefix] ':'] reference` with `prefix := NCName` and
`reference := irelative-ref`, both delegated (`Env.isNCNameP`, `Env.isIRelativeRef`). The
decomposition of `linkml:types`, of `:x`, and of a string without a colon. -/
example : splitCurie envDefault "linkml:types" = (some "linkml", "types") ∧
    splitCurie envDefault ":x" = (some "", "x") ∧
    splitCurie envDefault "plain" = (none, "plain") := by decide +kernel

/-- With a stricter delegated reference test the same string is no longer a CURIE. -/
example : splitCurie { envDefault with isIRelativeRef := fun r => r != "types" } "linkml:types" =
    (none, "linkml:types") := by decide +kernel

/-- A prefix rejected by the delegated NCName test makes the string no CURIE. -/
example : splitCurie { envDefault with isNCNameP := fun _ => false } "linkml:types" =
    (none, "linkml:types") := by decide +kernel

end Owl2Verify.SemWeb.Full.LinkMl
