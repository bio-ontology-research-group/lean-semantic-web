import Owl2Verify.SemWeb.Full.Sssom.Chaining
/-!
  Owl2Verify.SemWeb.Full.Sssom.SchemaProse

  The prose specification compared with the LinkML schema `sssom_schema.yaml`, slot by slot:

  * the published class pages (the "Slots" tables of Mapping, MappingSet, MappingRegistry,
    MappingSetReference, ExtensionDefinition, Prefix: name, cardinality, `recommended`, range)
    against the schema translation of `Schema.lean` (`doc_tables_agree`);
  * the prose list of propagatable slots against the schema's `propagated: true`
    (`propagatable_prose_vs_schema`: the schema has one more, `mapping_tool_id`);
  * the "Model changes in version 1.1" list against the schema's `added_in` and ranges;
  * the slot names used in the prose against the schema;
  * every `examples:` value of a slot in the schema against the slot's own range
    (`schema_examples_fit`: five values do not fit).
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## The class pages -/

/-- One row of a "Slots" table: name, "Cardinality and Range" (`0..1`, `1`, `*`), whether
marked `recommended`, range. -/
structure DocRow where
  name : String
  card : String
  recommended : Bool
  range : Range
  deriving DecidableEq, Repr

/-- The published tables (dev edition, fetched 11 Dec 2026). -/
def docTable : Cls → List DocRow
  | .mapping => [
    ⟨"record_id", "0..1", false, .entityReference⟩,
    ⟨"subject_id", "0..1", false, .entityReference⟩,
    ⟨"subject_label", "0..1", true, .string⟩,
    ⟨"subject_category", "0..1", false, .string⟩,
    ⟨"predicate_id", "1", false, .entityReference⟩,
    ⟨"predicate_label", "0..1", false, .string⟩,
    ⟨"predicate_modifier", "0..1", false, .enum .predicateModifier⟩,
    ⟨"object_id", "0..1", false, .entityReference⟩,
    ⟨"object_label", "0..1", true, .string⟩,
    ⟨"object_category", "0..1", false, .string⟩,
    ⟨"mapping_justification", "1", false, .entityReference⟩,
    ⟨"author_id", "*", false, .entityReference⟩,
    ⟨"author_label", "*", false, .string⟩,
    ⟨"reviewer_id", "*", false, .entityReference⟩,
    ⟨"reviewer_label", "*", false, .string⟩,
    ⟨"creator_id", "*", false, .entityReference⟩,
    ⟨"creator_label", "*", false, .string⟩,
    ⟨"license", "0..1", false, .nonRelativeURI⟩,
    ⟨"subject_type", "0..1", false, .enum .entityType⟩,
    ⟨"subject_source", "0..1", false, .entityReference⟩,
    ⟨"subject_source_version", "0..1", false, .string⟩,
    ⟨"object_type", "0..1", false, .enum .entityType⟩,
    ⟨"object_source", "0..1", false, .entityReference⟩,
    ⟨"object_source_version", "0..1", false, .string⟩,
    ⟨"predicate_type", "0..1", false, .enum .entityType⟩,
    ⟨"mapping_provider", "0..1", false, .nonRelativeURI⟩,
    ⟨"mapping_source", "0..1", false, .entityReference⟩,
    ⟨"mapping_cardinality", "0..1", false, .enum .mappingCardinality⟩,
    ⟨"cardinality_scope", "*", false, .string⟩,
    ⟨"mapping_tool", "0..1", false, .string⟩,
    ⟨"mapping_tool_id", "0..1", false, .entityReference⟩,
    ⟨"mapping_tool_version", "0..1", false, .string⟩,
    ⟨"mapping_date", "0..1", false, .date⟩,
    ⟨"publication_date", "0..1", false, .date⟩,
    ⟨"review_date", "0..1", false, .date⟩,
    ⟨"confidence", "0..1", false, .double⟩,
    ⟨"reviewer_agreement", "0..1", false, .double⟩,
    ⟨"curation_rule", "*", false, .entityReference⟩,
    ⟨"curation_rule_text", "*", false, .string⟩,
    ⟨"subject_match_field", "*", false, .entityReference⟩,
    ⟨"object_match_field", "*", false, .entityReference⟩,
    ⟨"match_string", "*", false, .string⟩,
    ⟨"subject_preprocessing", "*", false, .entityReference⟩,
    ⟨"object_preprocessing", "*", false, .entityReference⟩,
    ⟨"similarity_score", "0..1", false, .double⟩,
    ⟨"similarity_measure", "0..1", false, .string⟩,
    ⟨"see_also", "*", false, .nonRelativeURI⟩,
    ⟨"issue_tracker_item", "0..1", false, .entityReference⟩,
    ⟨"derived_from", "*", false, .entityReference⟩,
    ⟨"other", "0..1", false, .string⟩,
    ⟨"comment", "0..1", false, .string⟩]
  | .mappingSet => [
    ⟨"sssom_version", "0..1", false, .enum .sssomVersion⟩,
    ⟨"curie_map", "*", false, .cls .prefix⟩,
    ⟨"mappings", "*", true, .cls .mapping⟩,
    ⟨"mapping_set_id", "1", false, .nonRelativeURI⟩,
    ⟨"mapping_set_version", "0..1", false, .string⟩,
    ⟨"mapping_set_source", "*", false, .nonRelativeURI⟩,
    ⟨"mapping_set_title", "0..1", false, .string⟩,
    ⟨"mapping_set_description", "0..1", false, .string⟩,
    ⟨"mapping_set_confidence", "0..1", false, .double⟩,
    ⟨"creator_id", "*", false, .entityReference⟩,
    ⟨"creator_label", "*", false, .string⟩,
    ⟨"license", "1", false, .nonRelativeURI⟩,
    ⟨"subject_type", "0..1", false, .enum .entityType⟩,
    ⟨"subject_source", "0..1", false, .entityReference⟩,
    ⟨"subject_source_version", "0..1", false, .string⟩,
    ⟨"object_type", "0..1", false, .enum .entityType⟩,
    ⟨"object_source", "0..1", false, .entityReference⟩,
    ⟨"object_source_version", "0..1", false, .string⟩,
    ⟨"predicate_type", "0..1", false, .enum .entityType⟩,
    ⟨"mapping_provider", "0..1", false, .nonRelativeURI⟩,
    ⟨"cardinality_scope", "*", false, .string⟩,
    ⟨"mapping_tool", "0..1", false, .string⟩,
    ⟨"mapping_tool_id", "0..1", false, .entityReference⟩,
    ⟨"mapping_tool_version", "0..1", false, .string⟩,
    ⟨"mapping_date", "0..1", false, .date⟩,
    ⟨"publication_date", "0..1", false, .date⟩,
    ⟨"subject_match_field", "*", false, .entityReference⟩,
    ⟨"object_match_field", "*", false, .entityReference⟩,
    ⟨"subject_preprocessing", "*", false, .entityReference⟩,
    ⟨"object_preprocessing", "*", false, .entityReference⟩,
    ⟨"similarity_measure", "0..1", false, .string⟩,
    ⟨"curation_rule", "*", false, .entityReference⟩,
    ⟨"curation_rule_text", "*", false, .string⟩,
    ⟨"see_also", "*", false, .nonRelativeURI⟩,
    ⟨"issue_tracker", "0..1", false, .nonRelativeURI⟩,
    ⟨"other", "0..1", false, .string⟩,
    ⟨"comment", "0..1", false, .string⟩,
    ⟨"extension_definitions", "*", false, .cls .extensionDefinition⟩]
  | .mappingRegistry => [
    ⟨"mapping_registry_id", "1", false, .entityReference⟩,
    ⟨"mapping_registry_title", "0..1", false, .string⟩,
    ⟨"mapping_registry_description", "0..1", false, .string⟩,
    ⟨"imports", "*", false, .nonRelativeURI⟩,
    ⟨"mapping_set_references", "*", true, .cls .mappingSetReference⟩,
    ⟨"documentation", "0..1", false, .nonRelativeURI⟩,
    ⟨"homepage", "0..1", false, .nonRelativeURI⟩,
    ⟨"issue_tracker", "0..1", false, .nonRelativeURI⟩]
  | .mappingSetReference => [
    ⟨"mapping_set_id", "1", false, .nonRelativeURI⟩,
    ⟨"mirror_from", "0..1", false, .nonRelativeURI⟩,
    ⟨"registry_confidence", "0..1", false, .double⟩,
    ⟨"mapping_set_group", "0..1", false, .string⟩,
    ⟨"last_updated", "0..1", false, .date⟩,
    ⟨"local_name", "0..1", false, .string⟩]
  | .extensionDefinition => [
    ⟨"slot_name", "1", false, .ncname⟩,
    ⟨"property", "0..1", false, .uriorcurie⟩,
    ⟨"type_hint", "0..1", false, .uriorcurie⟩]
  | .prefix => [
    ⟨"prefix_name", "1", false, .ncname⟩,
    ⟨"prefix_url", "0..1", false, .uri⟩]
  | _ => []

/-- The cardinality text the schema gives to slot `s` in class `c` (a `key: true` slot is
required in LinkML, which is how `prefix_name` gets `1`). -/
def schemaCard (c : Cls) (s : Slot) : String :=
  if s.multivalued then "*" else if requiredIn c s || s.isKey then "1" else "0..1"

/-- The table row the schema predicts. -/
def schemaRow (c : Cls) (s : Slot) : DocRow :=
  ⟨s.name, schemaCard c s, s.recommended, s.range⟩

/-- The six class pages agree with the schema in slot order, cardinality, recommendation and
range. -/
theorem doc_tables_agree :
    [Cls.mapping, .mappingSet, .mappingRegistry, .mappingSetReference, .extensionDefinition, .prefix].all
      (fun c => docTable c == c.slots.map (schemaRow c)) = true := by decide +kernel

/-- In particular the pages show `subject_id` and `object_id` as optional (`0..1`): the prose
"mandatory" status comes from the rules of the `Mapping` class (literal mappings), not from the
slot definitions. -/
example : (docTable .mapping).take 2 =
    [⟨"record_id", "0..1", false, .entityReference⟩, ⟨"subject_id", "0..1", false, .entityReference⟩] := by
  decide +kernel

/-! ## Propagatable slots -/

/-- spec-model, "Propagatable slots": "here is the current list of propagatable slots". -/
def prosePropagatable : List String :=
  ["curation_rule", "curation_rule_text", "cardinality_scope", "mapping_date", "mapping_provider",
   "mapping_tool", "mapping_tool_version", "object_match_field", "object_preprocessing",
   "object_source", "object_source_version", "object_type", "subject_match_field",
   "subject_preprocessing", "subject_source", "subject_source_version", "subject_type",
   "predicate_type", "similarity_measure"]

/-- The prose list (19) is contained in the schema's (20); the only difference is
`mapping_tool_id`, added in 1.1 and marked `propagated: true` in the schema. -/
theorem propagatable_prose_vs_schema :
    prosePropagatable.length = 19 ∧ propagatableSlots.length = 20 ∧
    prosePropagatable.all (fun n => (propagatableSlots.map Slot.name).contains n) = true ∧
    (propagatableSlots.filter fun s => !prosePropagatable.contains s.name) = [.mapping_tool_id] := by
  decide +kernel

/-! ## Model changes in version 1.1 -/

/-- "Model changes in version 1.1", item by item, against the schema:
`similarity_measure` on `MappingSet` (added in 1.1 there); `composed entity expression` added;
`see_also` typed `NonRelativeURI`; no slot left typed `uri` (`xsd:anyURI`) except
`prefix_url`; `curation_rule`, `curation_rule_text` on `MappingSet`, propagatable; `0:0` added. -/
theorem model_changes_1_1 :
    (mappingSetSlots.contains .similarity_measure && addedInClass .mappingSet .similarity_measure == .v1_1) = true ∧
    EntityType.addedIn .composedEntityExpression = .v1_1 ∧
    Slot.see_also.range = .nonRelativeURI ∧
    (Slot.all.filter (fun s => s.range == .uri)) = [.prefix_url] ∧
    ([Slot.curation_rule, .curation_rule_text].all fun s =>
      mappingSetSlots.contains s && s.propagated && addedInClass .mappingSet s == .v1_1) = true ∧
    Cardinality.addedIn .noneNone = .v1_1 ∧ Cardinality.text .noneNone = "0:0" := by decide +kernel

/-- "the `sssom_version` slot ... has been added in version 1.1", and the slots the schema
marks `added_in: "1.1"`. -/
theorem added_in_1_1 :
    ([Slot.sssom_version, .predicate_type, .mapping_set_confidence, .cardinality_scope, .mapping_tool_id,
       .review_date, .reviewer_agreement, .derived_from, .record_id].all (·.addedIn == .v1_1)) = true ∧
    (Slot.all.filter (fun s => s.addedIn == .v1_1)).length = 9 := by decide +kernel

/-! ## Slot names used in the prose -/

/-- Slot names written in the prose pages (spec-model, spec-formats-tsv, spec-formats-rdf,
record-identifiers, inference) are schema slots, except `extension_definition` (spec-model,
"Defined extensions": "the `extension_definition` slot"), whose schema name is
`extension_definitions`. -/
theorem prose_slot_names :
    (["mapping_set_id", "license", "curie_map", "mappings", "mapping_justification",
      "subject_id", "object_id", "predicate_id", "predicate_modifier", "subject_type", "object_type",
      "subject_label", "object_label", "subject_source", "object_source", "mapping_cardinality",
      "cardinality_scope", "sssom_version", "see_also", "record_id", "derived_from",
      "creator_id", "mapping_tool", "similarity_measure", "curation_rule", "curation_rule_text",
      "slot_name", "property", "type_hint", "confidence", "mapping_date"].all
      fun n => (Slot.ofName n).isSome) = true ∧
    Slot.ofName "extension_definition" = none ∧ (Slot.ofName "extension_definitions").isSome = true := by
  decide +kernel

/-! ## The schema's slot examples -/

/-- Every `examples: - value:` of a slot in the schema (quotes of YAML strings removed; values
with several parts are written with `|` as in SSSOM/TSV). -/
def schemaExamples : List (Slot × String) := [
  (.registry_confidence, "0.95"),
  (.subject_id, "HP:0009894"),
  (.subject_label, "Thickened ears"),
  (.subject_category, "UBERON:0001062"),
  (.subject_category, "anatomical entity"),
  (.subject_category, "biolink:Gene"),
  (.subject_type, "owl:Class"),
  (.predicate_id, "owl:sameAs"),
  (.predicate_id, "owl:equivalentClass"),
  (.predicate_id, "owl:equivalentProperty"),
  (.predicate_id, "rdfs:subClassOf"),
  (.predicate_id, "rdfs:subPropertyOf"),
  (.predicate_id, "skos:relatedMatch"),
  (.predicate_id, "skos:closeMatch"),
  (.predicate_id, "skos:exactMatch"),
  (.predicate_id, "skos:narrowMatch"),
  (.predicate_id, "skos:broadMatch"),
  (.predicate_id, "oboInOwl:hasDbXref"),
  (.predicate_id, "rdfs:seeAlso"),
  (.predicate_modifier, "Not"),
  (.predicate_label, "has cross-reference"),
  (.predicate_type, "owl:AnnotationProperty"),
  (.predicate_type, "owl:ObjectProperty"),
  (.object_id, "HP:0009894"),
  (.object_label, "Thickened ears"),
  (.object_category, "UBERON:0001062"),
  (.object_category, "anatomical entity"),
  (.object_category, "biolink:Gene"),
  (.mapping_justification, "semapv:LexicalMatching"),
  (.mapping_justification, "semapv:ManualMappingCuration"),
  (.object_type, "owl:Class"),
  (.mapping_set_id, "http://purl.obolibrary.org/obo/mondo/mappings/mondo_exactmatch_ncit.sssom.tsv"),
  (.mapping_set_version, "2020-01-01"),
  (.mapping_set_version, "1.2.1"),
  (.mapping_set_title, "The Mondo-OMIM mappings by Monarch Initiative."),
  (.mapping_set_confidence, "0.95"),
  (.creator_id, "orcid:0000-0002-7356-1779|orcid:0000-0002-6601-2165"),
  (.creator_id, "orcid:0000-0002-7356-1779"),
  (.creator_label, "Nicolas Matentzoglu|Chris Mungall"),
  (.creator_label, "Nicolas Matentzoglu"),
  (.author_id, "orcid:0000-0002-7356-1779|orcid:0000-0002-6601-2165"),
  (.author_id, "orcid:0000-0002-7356-1779"),
  (.author_label, "Nicolas Matentzoglu|Chris Mungall"),
  (.author_label, "Nicolas Matentzoglu"),
  (.reviewer_id, "orcid:0000-0002-7356-1779|orcid:0000-0002-6601-2165"),
  (.reviewer_id, "orcid:0000-0002-7356-1779"),
  (.reviewer_label, "Nicolas Matentzoglu|Chris Mungall"),
  (.reviewer_label, "Nicolas Matentzoglu"),
  (.license, "https://creativecommons.org/licenses/by/4.0/"),
  (.subject_source, "obo:mondo.owl"),
  (.subject_source, "wikidata:Q7876491"),
  (.subject_source_version, "http://purl.obolibrary.org/obo/mondo/releases/2021-01-30/mondo.owl"),
  (.object_source, "obo:mondo.owl"),
  (.object_source, "wikidata:Q7876491"),
  (.object_source_version, "http://purl.obolibrary.org/obo/mondo/releases/2021-01-30/mondo.owl"),
  (.mapping_provider, "https://www.ohdsi.org/"),
  (.mapping_provider, "https://monarchinitiative.org/"),
  (.mapping_set_source, "http://purl.obolibrary.org/obo/mondo/mappings/2022-05-20/mondo_exactmatch_ncit.sssom.tsv"),
  (.mapping_source, "MONDO_MAPPINGS:mondo_exactmatch_ncit.sssom.tsv"),
  (.mapping_cardinality, "1:1"),
  (.mapping_cardinality, "1:n"),
  (.cardinality_scope, "predicate_id"),
  (.cardinality_scope, "predicate_id|object_source"),
  (.mapping_tool, "https://github.com/AgreementMakerLight/AML-Project"),
  (.mapping_tool, "AgreementMakerLight"),
  (.mapping_tool_id, "wikidata:Q58057366"),
  (.mapping_tool_version, "v3.2"),
  (.mapping_date, "2021-01-01"),
  (.publication_date, "2021-01-01"),
  (.review_date, "2021-01-01"),
  (.confidence, "0.95"),
  (.reviewer_agreement, "1.0"),
  (.reviewer_agreement, "-1.0"),
  (.reviewer_agreement, "0.0"),
  (.subject_match_field, "rdfs:label"),
  (.subject_match_field, "skos:prefLabel"),
  (.object_match_field, "rdfs:label"),
  (.object_match_field, "skos:prefLabel"),
  (.match_string, "gala"),
  (.subject_preprocessing, "semapv:Stemming"),
  (.subject_preprocessing, "semapv:StopWordRemoval"),
  (.object_preprocessing, "semapv:Stemming"),
  (.object_preprocessing, "semapv:StopWordRemoval"),
  (.curation_rule, "DISEASE_MAPPING_COMMONS_RULES:MPR2"),
  (.curation_rule_text, "The two diseases are used synonymous in the medical literature."),
  (.similarity_score, "0.95"),
  (.similarity_measure, "https://www.wikidata.org/entity/Q865360"),
  (.similarity_measure, "wikidata:Q865360"),
  (.similarity_measure, "Levenshtein distance"),
  (.issue_tracker_item, "SSSOM_GITHUB_ISSUE:166"),
  (.issue_tracker, "https://github.com/mapping-commons/mh_mapping_initiative/issues"),
  (.derived_from, "mapping:36a1f9244ea7641a90987c82f33c25c0c13712ee8f48207b2a0825f8a4e4e26a"),
  (.derived_from, "mapping:36a1f9244ea7641a90987c82f33c25c0c13712ee8f48207b2a0825f8a4e4e26a|mapping:bb768f0b1e1643298f4df1a381001f6ed68fcc8fff49b371f0235b51dbab9e1e"),
  (.see_also, "https://github.com/mapping-commons/mh_mapping_initiative/pull/41")
]

/-- A value fits a slot: it is read as SSSOM/TSV cell text, every part has the slot's range,
and numeric bounds hold. -/
def exampleFits (s : Slot) (v : String) : Bool :=
  match cellAtoms s v with
  | some as => !as.isEmpty && as.all (atomFits s.range) && boundsOk { slots := [(s, as)] }
  | none => false

/-- Of the 94 example values, four do not fit their slot: `owl:Class` for `subject_type` and
`object_type`, `owl:AnnotationProperty` and `owl:ObjectProperty` for `predicate_type` (the
enumeration's values are `owl class`, `owl annotation property`, `owl object property`; the
CURIEs are their `meaning`s). The multi-value examples (`creator_id` etc.) fit. -/
theorem schema_examples_fit : schemaExamples.length = 94 ∧
    (schemaExamples.filter fun (s, v) => !exampleFits s v) =
    [(.subject_type, "owl:Class"), (.predicate_type, "owl:AnnotationProperty"),
     (.predicate_type, "owl:ObjectProperty"), (.object_type, "owl:Class")] := by decide +kernel

end Owl2Verify.SemWeb.Full.Sssom
