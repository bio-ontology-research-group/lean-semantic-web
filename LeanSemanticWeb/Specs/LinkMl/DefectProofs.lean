import LeanSemanticWeb.Specs.LinkMl

/-!
# Defect statements for the LinkML specification (batch d5)

Each theorem is about the existing translation in `LeanSemanticWeb.Specs.LinkMl.*`.  A helper
transcription or a second reading is defined here and named in the doc comment of the theorem
that uses it.
-/

namespace LeanSemanticWeb.Specs.LinkMl.DefectProofs

open LeanSemanticWeb.Specs.LinkMl LeanSemanticWeb.Specs.LinkMl.Instance

/-! ## LINKML-O4: identity-conditions table -/

/-- LINKML-O4, Part 2 "Identity conditions": the EnumDefinition row writes the instance pattern
`<EnumDefinitionName>[<AtomicValue>` without the closing `]`; the pattern as printed is not an
InstanceOfEnum (`UnitCode["cm"` does not parse), only the bracketed form is.  (The Collection
row's condition `i1=j`, with `j` unbound, is a second typo of the same entry and is not stated.) -/
theorem linkml_o4_enum_row_without_bracket :
    (parse "UnitCode[\"cm\"").isNone = true ∧
    beqO (parse "UnitCode[\"cm\"]") (some (.enum "UnitCode" (sv "cm"))) = true := by
  decide +kernel

/-! ## LINKML-O9: `[<key>]` on a collection without identifier -/

/-- LINKML-O9, Part 2 "Instance Accessor Syntax": under the normative reading (`[key]` selects the
member whose *identifier* slot has the value `key`), `i.relationships[k].related_to` has no value
for any key `k`, because `FamilialRelationship` has no identifier slot; only the positional
reading `evalPathIndex` (not what the rule says) gives the example's `Person&"SSN:456"`. -/
theorem linkml_o9_key_lookup_no_identifier :
    (∀ k : AtomicValue,
      (evalPath envI idSlotI
        ⟨"i", [.slot "relationships", .key k, .slot "related_to"]⟩).isNone = true) ∧
    beqO (evalPathIndex envI
        ⟨"i", [.slot "relationships", .key (iv 0), .slot "related_to"]⟩)
      (some (.ref "Person" (sv "SSN:456"))) = true := by
  refine ⟨fun k => ?_, by decide +kernel⟩
  rfl

/-! ## LINKML-X1: the grammar of paths -/

/-- LINKML-X1 helper: the production exactly as printed, **Path** := **VariableName**
[ **PathComponent** ], where the square brackets mean "zero or one". -/
structure PathLit where
  var : String
  comp : Option PathComponent

/-- A literal path as a module `Path`. -/
def PathLit.toPath (p : PathLit) : Path := ⟨p.var, p.comp.toList⟩

/-- LINKML-X1, Part 2 "Instance Accessor Syntax": the production as printed allows at most one
path component, but the module's parser reads the specification's examples `i.height.unit` (two
components) and `i.relationships[0].related_to` (three), and no `PathLit` denotes either. -/
theorem linkml_x1_path_one_component :
    (∀ p : PathLit, p.toPath.comps.length ≤ 1) ∧
    (parsePath "i.height.unit").map (fun q => q.comps.length) = some 2 ∧
    (parsePath "i.relationships[0].related_to").map (fun q => q.comps.length) = some 3 ∧
    (¬ ∃ p : PathLit, some p.toPath = parsePath "i.height.unit") ∧
    (¬ ∃ p : PathLit, some p.toPath = parsePath "i.relationships[0].related_to") := by
  have h2 : (parsePath "i.height.unit").map (fun q => q.comps.length) = some 2 := by
    decide +kernel
  have h3 : (parsePath "i.relationships[0].related_to").map (fun q => q.comps.length) = some 3 := by
    decide +kernel
  have hle : ∀ p : PathLit, p.toPath.comps.length ≤ 1 := by
    intro p; cases p with
    | mk v c => cases c <;> simp [PathLit.toPath]
  refine ⟨hle, h2, h3, ?_, ?_⟩
  · rintro ⟨p, h⟩
    rw [← h] at h2
    have := hle p
    simp at h2
    omega
  · rintro ⟨p, h⟩
    rw [← h] at h3
    have := hle p
    simp at h3
    omega

/-! ## LINKML-O14, O15: default types -/

/-- LINKML-O14, Part 3 "Default Types": the specification lists 14 capitalised names, `types.yaml`
(the delegated type schema) has 19 lower-case ones; no listed name occurs in `types.yaml` as
written, so `String^"x"` (the type name of the functional-syntax examples) names no type of the
default type schema, and five `types.yaml` types are not listed. -/
theorem linkml_o14_default_types_mismatch :
    defaultTypesListed.length = 14 ∧ typesYaml.length = 19 ∧
    (defaultTypesListed.all fun t => !memS t.1 (typesYaml.map Prod.fst)) = true ∧
    isNone (index typesSchema "types" "String") = true ∧
    isNone (index typesSchema "types" "string") = false ∧
    (typesYaml.map Prod.fst).filter (fun n => !memS n (defaultTypesListed.map (lower ·.1))) =
      ["date_or_datetime", "curie", "jsonpointer", "jsonpath", "sparqlpath"] := by
  decide +kernel

/-- LINKML-O15, Part 4 "TypeDefinition conformance": two of the default types the specification
lists (`Nodeidentifier`, `Objectidentifier`) have `types.yaml` URIs that are not XSD types, so the
rule "`t` must have a mapping to an xsd type provided via `t.uri`" (`typeFindings`) rejects them;
a third, `date_or_datetime`, is rejected too although it is not listed. -/
theorem linkml_o15_default_types_not_xsd :
    (defaultTypesListed.filter fun t =>
        !((typesYaml.lookup (lower t.1)).any isXsd)).map (·.1) =
      ["Nodeidentifier", "Objectidentifier"] ∧
    (L (get typesSchema "types")).flatMap typeFindings ≠ [] ∧
    (typeFindings (.obj "TypeDefinition" [("name", S "objectidentifier"), ("uri", S "shex:iri")])).any
      (·.isError) = true := by
  decide +kernel

/-! ## LINKML-O17: `uri` against `type_uri` -/

/-- LINKML-O17, Part 4 "Element URI" table and Part 3 TypeDefinition table: the Element URI row
for a TypeDefinition reads `e.uri` (as does the translation, `ElemKind.uriSlot`), but the
TypeDefinition metaslot table has the row `type_uri` and no row `uri`; a type given its URI under
the table's name `type_uri` gets the model URI instead. -/
theorem linkml_o17_uri_vs_type_uri :
    ElemKind.typeDef.uriSlot = "uri" ∧
    (findRow "uri" typeDefinitionRows).isNone = true ∧
    (findRow "type_uri" typeDefinitionRows).isSome = true ∧
    elementUri envDefault (.obj "SchemaDefinition" [("default_prefix", S "p")]) .typeDef
      (.obj "TypeDefinition" [("name", S "t"), ("type_uri", S "xsd:string")]) ≠ "xsd:string" ∧
    elementUri envDefault (.obj "SchemaDefinition" [("default_prefix", S "p")]) .typeDef
      (.obj "TypeDefinition" [("name", S "t"), ("uri", S "xsd:string")]) = "xsd:string" := by
  decide +kernel

/-! ## LINKML-O27: `class_references` -/

/-- LINKML-O27, Part 4 / Part 3: the conformance rules range over `m^D.class_references`, but none
of the six normative metaslot tables has a row `class_references`, and the derived schema
`mD` carries no such assignment unless the input schema has one (no rule derives it): the
translation of the rules is vacuous. -/
theorem linkml_o27_no_class_references :
    ([MetaClass.schemaDefinition, .classDefinition, .slotDefinition, .enumDefinition,
      .typeDefinition, .prefix].all fun mc => (findRow "class_references" mc.rows).isNone) = true ∧
    (inheritable "class_references") = false := by
  decide +kernel

/-! ## LINKML-O43: JSON-LD context table -/

/-- LINKML-O43 helper: a row of the Part 6 JSON-LD context table, as printed: the parent type, the
bound variable and what it ranges over, an extra condition, the context key, the context-value
production and the variable that production mentions. -/
structure CtxRow where
  parent : String
  boundVar : String
  ranges : String
  cond : Option String
  key : String
  value : String
  valueVar : String
deriving Inhabited

/-- The rows of the table for slots and classes of a SchemaDefinition (three slot rows, one class
row), transcribed as printed. -/
def ctxRowsSchema : List CtxRow := [
  ⟨"SchemaDefinition", "s", "e.slots", none, "s.name", "@type=<s.type.uri>", "s"⟩,
  ⟨"SchemaDefinition", "s", "e.slots", none, "s.name", "@id=URI(<s.slot_uri>)", "s"⟩,
  ⟨"SchemaDefinition", "s", "e.slots", some "s.inlined=True", "s.name", "@id=URI(<s.slot_uri>)", "s"⟩,
  ⟨"SchemaDefinition", "c", "e.classes", none, "c.name", "@id=URI(<s.class_uri>)", "s"⟩]

/-- A slot for the context table. -/
def slotEx : Instance :=
  .obj "SlotDefinition" [("name", S "n"), ("slot_uri", S "http://a/n"), ("range", S "string")]

/-- LINKML-O43, Part 6 JSON-LD context table: the row for inlined slots has the same key and the
same value as the general row, so its condition `s.inlined=True` adds nothing (and so the
translation's `slotCtx`, which does not read `inlined`, is the same for an inlined slot); the class
row binds `c` but its value mentions `s`; and `s.type.uri` uses a metaslot `type` that the
SlotDefinition table does not have. -/
theorem linkml_o43_context_table :
    (ctxRowsSchema[1]!.key = ctxRowsSchema[2]!.key ∧ ctxRowsSchema[1]!.value = ctxRowsSchema[2]!.value ∧
      ctxRowsSchema[2]!.cond.isSome = true) ∧
    (ctxRowsSchema[3]!.boundVar ≠ ctxRowsSchema[3]!.valueVar) ∧
    (findRow "type" slotDefinitionRows).isNone = true ∧
    slotCtx envDefault (.obj "SchemaDefinition" []) slotEx =
      slotCtx envDefault (.obj "SchemaDefinition" []) (put slotEx "inlined" (Bo true)) := by
  decide +kernel

/-! ## LINKML-O45: `deprecated` -/

/-- A slot carrying a `deprecated` assignment. -/
def deprecatedSlotEx : Instance :=
  .obj "SlotDefinition" [("name", S "nick"), ("range", S "String"), ("deprecated", Bo true)]

/-- LINKML-O45, Part 5 deprecation checks: the check `DeprecatedSlot` fires on `deprecated=True`
(it is implemented from the specification's table), yet `deprecated` is not a row of any of the six
normative metaslot tables, so a schema that is valid against the specification's metamodel cannot
say it, and `DeprecatedSlot` is not in the table "Types of checks" (its type is unspecified). -/
theorem linkml_o45_deprecated_not_in_metamodel :
    (([MetaClass.schemaDefinition, .classDefinition, .slotDefinition, .enumDefinition,
      .typeDefinition, .prefix].all fun mc => (findRow "deprecated" mc.rows).isNone) = true) ∧
    ((checks ve0 personSchema deprecatedSlotEx (.obj "Person" []) [] (S "x")).any
      (·.check == .deprecatedSlot) = true) ∧
    Check.deprecatedSlot.type = .unspecified := by
  decide +kernel

/-! ## LINKML-O47: ranges of `minimum_value` and `maximum_value` -/

/-- LINKML-O47, Part 3: the TypeDefinition table gives `minimum_value` and `maximum_value` the
range `xsd:integer`, the SlotDefinition table `linkml:Any`; the value `1.5` conforms to the second
and not to the first. -/
theorem linkml_o47_min_max_ranges :
    (findRow "minimum_value" typeDefinitionRows).map (·.range) = some "xsd:integer" ∧
    (findRow "maximum_value" typeDefinitionRows).map (·.range) = some "xsd:integer" ∧
    (findRow "minimum_value" slotDefinitionRows).map (·.range) = some "linkml:Any" ∧
    (findRow "maximum_value" slotDefinitionRows).map (·.range) = some "linkml:Any" ∧
    conforms ve0 (.num ⟨.decimal, 15, -1⟩) "xsd:integer" = false ∧
    conforms ve0 (.num ⟨.decimal, 15, -1⟩) "xsd:decimal" = true := by
  decide +kernel

end LeanSemanticWeb.Specs.LinkMl.DefectProofs
