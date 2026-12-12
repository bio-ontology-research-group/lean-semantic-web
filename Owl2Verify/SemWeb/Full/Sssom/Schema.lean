import Owl2Verify.SemWeb.Full.Sssom.Basic
/-!
  Owl2Verify.SemWeb.Full.Sssom.Schema

  The LinkML schema `sssom_schema.yaml` (master branch, the "dev" edition, model version 1.1
  in preparation) transcribed as data, slot by slot:

  * the enumerations `sssom_version_enum`, `entity_type_enum`, `predicate_modifier_enum`,
    `mapping_cardinality_enum`, with each permissible value and its `meaning`;
  * the types `EntityReference` and `NonRelativeURI` and the LinkML base types used;
  * every slot of the `slots:` section with its range, `multivalued`, `required`,
    `recommended`, `propagated`, `added_in`, `slot_uri`, numeric bounds, `key`, `pattern`;
  * the classes `mapping set`, `mapping`, `mapping registry`, `mapping set reference`,
    `prefix`, `extension definition` (attributes), the metamodel classes `Propagatable`,
    `Versionable`, `NoTermFound`; slot order, `slot_usage`, the `unique_keys` and `rules`;
  * the built-in prefix table of the specification's "IRI prefixes" section.

  The comparison of these data with the prose specification is in `Sssom.SchemaProse`.
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## Versions -/

/-- `sssom_version_enum`: "1.0" (meaning `sssom:version1.0`), "1.1" (`sssom:version1.1`). -/
inductive Version
  | v1_0
  | v1_1
  deriving DecidableEq, Repr

namespace Version
/-- Permissible value text. -/
def text : Version → String
  | v1_0 => "1.0"
  | v1_1 => "1.1"
/-- `meaning` of the permissible value. -/
def meaning : Version → String
  | v1_0 => "sssom:version1.0"
  | v1_1 => "sssom:version1.1"
/-- Major and minor number ("only version numbers with two components ... X.Y"). -/
def nums : Version → Nat × Nat
  | v1_0 => (1, 0)
  | v1_1 => (1, 1)
/-- Order of versions. -/
def le (a b : Version) : Bool :=
  a.nums.1 < b.nums.1 || (a.nums.1 == b.nums.1 && a.nums.2 ≤ b.nums.2)
/-- The larger of two versions. -/
def max (a b : Version) : Version := if le a b then b else a
/-- Parse the permissible value text. -/
def parse : String → Option Version
  | "1.0" => some v1_0
  | "1.1" => some v1_1
  | _ => none
end Version

/-! ## Enumerations -/

/-- `entity_type_enum`. -/
inductive EntityType
  | owlClass | owlObjectProperty | owlDataProperty | owlAnnotationProperty
  | owlNamedIndividual | skosConcept | rdfsResource | rdfsClass | rdfsLiteral
  | rdfsDatatype | rdfProperty | composedEntityExpression
  deriving DecidableEq, Repr

namespace EntityType
/-- All values in schema order. -/
def all : List EntityType :=
  [owlClass, owlObjectProperty, owlDataProperty, owlAnnotationProperty, owlNamedIndividual,
   skosConcept, rdfsResource, rdfsClass, rdfsLiteral, rdfsDatatype, rdfProperty,
   composedEntityExpression]
/-- Permissible value text. -/
def text : EntityType → String
  | owlClass => "owl class" | owlObjectProperty => "owl object property"
  | owlDataProperty => "owl data property" | owlAnnotationProperty => "owl annotation property"
  | owlNamedIndividual => "owl named individual" | skosConcept => "skos concept"
  | rdfsResource => "rdfs resource" | rdfsClass => "rdfs class" | rdfsLiteral => "rdfs literal"
  | rdfsDatatype => "rdfs datatype" | rdfProperty => "rdf property"
  | composedEntityExpression => "composed entity expression"
/-- `meaning`. -/
def meaning : EntityType → String
  | owlClass => "owl:Class" | owlObjectProperty => "owl:ObjectProperty"
  | owlDataProperty => "owl:DataProperty" | owlAnnotationProperty => "owl:AnnotationProperty"
  | owlNamedIndividual => "owl:NamedIndividual" | skosConcept => "skos:Concept"
  | rdfsResource => "rdfs:Resource" | rdfsClass => "rdfs:Class" | rdfsLiteral => "rdfs:Literal"
  | rdfsDatatype => "rdfs:Datatype" | rdfProperty => "rdf:Property"
  | composedEntityExpression => "sssom:ComposedEntityExpression"
/-- "This value MUST NOT be used in the predicate_type slot" (`rdfs literal`,
`composed entity expression`). -/
def forbiddenAsPredicateType : EntityType → Bool
  | rdfsLiteral | composedEntityExpression => true
  | _ => false
/-- Version that introduced the value ("Model changes in version 1.1": `composed entity
expression`). -/
def addedIn : EntityType → Version
  | composedEntityExpression => .v1_1
  | _ => .v1_0
/-- Parse the permissible value text. -/
def parse (s : String) : Option EntityType := all.find? (fun e => e.text == s)
end EntityType

/-- `predicate_modifier_enum`: `Not` (meaning `sssom:NegatedPredicate`): "Negating the mapping
predicate. The meaning of the triple becomes subject_id is not a predicate_id match to
object_id." -/
inductive PredicateModifier
  | not
  deriving DecidableEq, Repr

def PredicateModifier.text : PredicateModifier → String | .not => "Not"
def PredicateModifier.meaning : PredicateModifier → String | .not => "sssom:NegatedPredicate"
def PredicateModifier.parse : String → Option PredicateModifier
  | "Not" => some .not
  | _ => none

/-- `mapping_cardinality_enum` (no `meaning` on any value). -/
inductive Cardinality
  | oneOne | oneMany | manyOne | manyMany | oneNone | noneOne | noneNone
  deriving DecidableEq, Repr

namespace Cardinality
def all : List Cardinality := [oneOne, oneMany, manyOne, manyMany, oneNone, noneOne, noneNone]
def text : Cardinality → String
  | oneOne => "1:1" | oneMany => "1:n" | manyOne => "n:1" | manyMany => "n:n"
  | oneNone => "1:0" | noneOne => "0:1" | noneNone => "0:0"
/-- "A new value 0:0 has been added to the mapping_cardinality_enum" (1.1). -/
def addedIn : Cardinality → Version
  | noneNone => .v1_1
  | _ => .v1_0
def parse (s : String) : Option Cardinality := all.find? (fun e => e.text == s)
end Cardinality

/-- The enumerations of the schema. -/
inductive EnumName
  | sssomVersion | entityType | predicateModifier | mappingCardinality
  deriving DecidableEq, Repr

/-- Permissible value texts of an enumeration. -/
def EnumName.values : EnumName → List String
  | .sssomVersion => ["1.0", "1.1"]
  | .entityType => EntityType.all.map EntityType.text
  | .predicateModifier => ["Not"]
  | .mappingCardinality => Cardinality.all.map Cardinality.text

/-- `meaning` of a permissible value, if the schema gives one. -/
def EnumName.meaningOf : EnumName → String → Option String
  | .sssomVersion, s => (Version.parse s).map Version.meaning
  | .entityType, s => (EntityType.parse s).map EntityType.meaning
  | .predicateModifier, s => (PredicateModifier.parse s).map PredicateModifier.meaning
  | .mappingCardinality, _ => none

/-! ## Classes and ranges -/

/-- Classes of the schema (the metamodel classes are listed for completeness). -/
inductive Cls
  | mappingSet | mapping | mappingRegistry | mappingSetReference | prefix
  | extensionDefinition | propagatable | versionable | noTermFound
  deriving DecidableEq, Repr

/-- Ranges used by slots. -/
inductive Range
  /-- `string` (the schema's `default_range`). -/
  | string
  /-- `double` with `minimum_value`/`maximum_value` where given. -/
  | double
  | date
  | boolean
  | ncname
  | uri
  | uriorcurie
  /-- `EntityReference` (typeof `uriorcurie`, uri `rdfs:Resource`). -/
  | entityReference
  /-- `NonRelativeURI` (typeof `uri`, uri `xsd:anyURI`): a URI with a scheme. -/
  | nonRelativeURI
  | enum (e : EnumName)
  | cls (c : Cls)
  deriving DecidableEq, Repr

/-! ## Slots -/

/-- Every slot of the schema's `slots:` section, in schema order, plus the three attributes
of `extension definition`. -/
inductive Slot
  | prefix_name | prefix_url | sssom_version | curie_map | mirror_from | registry_confidence
  | last_updated | local_name | mapping_set_references | mapping_registry_id
  | mapping_registry_title | mapping_registry_description | imports | documentation | homepage
  | mappings | subject_id | subject_label | subject_category | subject_type | predicate_id
  | predicate_modifier | predicate_label | predicate_type | object_id | object_label
  | object_category | mapping_justification | object_type | mapping_set_id
  | mapping_set_version | mapping_set_group | mapping_set_title | mapping_set_description
  | mapping_set_confidence | creator_id | creator_label | author_id | author_label
  | reviewer_id | reviewer_label | license | subject_source | subject_source_version
  | object_source | object_source_version | mapping_provider | mapping_set_source
  | mapping_source | mapping_cardinality | cardinality_scope | mapping_tool | mapping_tool_id
  | mapping_tool_version | mapping_date | publication_date | review_date | confidence
  | reviewer_agreement | subject_match_field | object_match_field | match_string
  | subject_preprocessing | object_preprocessing | curation_rule | curation_rule_text
  | similarity_score | similarity_measure | issue_tracker_item | issue_tracker | derived_from
  | see_also | other | comment | extension_definitions | record_id
  | slot_name | property | type_hint
  deriving DecidableEq, Repr

namespace Slot

/-- All slots in schema order. -/
def all : List Slot :=
  [prefix_name, prefix_url, sssom_version, curie_map, mirror_from, registry_confidence,
   last_updated, local_name, mapping_set_references, mapping_registry_id,
   mapping_registry_title, mapping_registry_description, imports, documentation, homepage,
   mappings, subject_id, subject_label, subject_category, subject_type, predicate_id,
   predicate_modifier, predicate_label, predicate_type, object_id, object_label,
   object_category, mapping_justification, object_type, mapping_set_id, mapping_set_version,
   mapping_set_group, mapping_set_title, mapping_set_description, mapping_set_confidence,
   creator_id, creator_label, author_id, author_label, reviewer_id, reviewer_label, license,
   subject_source, subject_source_version, object_source, object_source_version,
   mapping_provider, mapping_set_source, mapping_source, mapping_cardinality,
   cardinality_scope, mapping_tool, mapping_tool_id, mapping_tool_version, mapping_date,
   publication_date, review_date, confidence, reviewer_agreement, subject_match_field,
   object_match_field, match_string, subject_preprocessing, object_preprocessing,
   curation_rule, curation_rule_text, similarity_score, similarity_measure,
   issue_tracker_item, issue_tracker, derived_from, see_also, other, comment,
   extension_definitions, record_id, slot_name, property, type_hint]

/-- The LinkML slot name. -/
def name : Slot → String
  | prefix_name => "prefix_name" | prefix_url => "prefix_url"
  | sssom_version => "sssom_version" | curie_map => "curie_map"
  | mirror_from => "mirror_from" | registry_confidence => "registry_confidence"
  | last_updated => "last_updated" | local_name => "local_name"
  | mapping_set_references => "mapping_set_references"
  | mapping_registry_id => "mapping_registry_id"
  | mapping_registry_title => "mapping_registry_title"
  | mapping_registry_description => "mapping_registry_description"
  | imports => "imports" | documentation => "documentation" | homepage => "homepage"
  | mappings => "mappings" | subject_id => "subject_id" | subject_label => "subject_label"
  | subject_category => "subject_category" | subject_type => "subject_type"
  | predicate_id => "predicate_id" | predicate_modifier => "predicate_modifier"
  | predicate_label => "predicate_label" | predicate_type => "predicate_type"
  | object_id => "object_id" | object_label => "object_label"
  | object_category => "object_category" | mapping_justification => "mapping_justification"
  | object_type => "object_type" | mapping_set_id => "mapping_set_id"
  | mapping_set_version => "mapping_set_version" | mapping_set_group => "mapping_set_group"
  | mapping_set_title => "mapping_set_title"
  | mapping_set_description => "mapping_set_description"
  | mapping_set_confidence => "mapping_set_confidence" | creator_id => "creator_id"
  | creator_label => "creator_label" | author_id => "author_id"
  | author_label => "author_label" | reviewer_id => "reviewer_id"
  | reviewer_label => "reviewer_label" | license => "license"
  | subject_source => "subject_source" | subject_source_version => "subject_source_version"
  | object_source => "object_source" | object_source_version => "object_source_version"
  | mapping_provider => "mapping_provider" | mapping_set_source => "mapping_set_source"
  | mapping_source => "mapping_source" | mapping_cardinality => "mapping_cardinality"
  | cardinality_scope => "cardinality_scope" | mapping_tool => "mapping_tool"
  | mapping_tool_id => "mapping_tool_id" | mapping_tool_version => "mapping_tool_version"
  | mapping_date => "mapping_date" | publication_date => "publication_date"
  | review_date => "review_date" | confidence => "confidence"
  | reviewer_agreement => "reviewer_agreement" | subject_match_field => "subject_match_field"
  | object_match_field => "object_match_field" | match_string => "match_string"
  | subject_preprocessing => "subject_preprocessing"
  | object_preprocessing => "object_preprocessing" | curation_rule => "curation_rule"
  | curation_rule_text => "curation_rule_text" | similarity_score => "similarity_score"
  | similarity_measure => "similarity_measure" | issue_tracker_item => "issue_tracker_item"
  | issue_tracker => "issue_tracker" | derived_from => "derived_from"
  | see_also => "see_also" | other => "other" | comment => "comment"
  | extension_definitions => "extension_definitions" | record_id => "record_id"
  | slot_name => "slot_name" | property => "property" | type_hint => "type_hint"

/-- Look a slot up by its name. -/
def ofName (s : String) : Option Slot := all.find? (fun x => x.name == s)

/-- `range:` of each slot (`string` where the schema gives none: `default_range: string`). -/
def range : Slot → Range
  | prefix_name => .ncname | prefix_url => .uri
  | sssom_version => .enum .sssomVersion | curie_map => .cls .prefix
  | mirror_from => .nonRelativeURI | registry_confidence => .double
  | last_updated => .date | local_name => .string
  | mapping_set_references => .cls .mappingSetReference
  | mapping_registry_id => .entityReference
  | mapping_registry_title => .string | mapping_registry_description => .string
  | imports => .nonRelativeURI | documentation => .nonRelativeURI
  | homepage => .nonRelativeURI | mappings => .cls .mapping
  | subject_id => .entityReference | subject_label => .string
  | subject_category => .string | subject_type => .enum .entityType
  | predicate_id => .entityReference | predicate_modifier => .enum .predicateModifier
  | predicate_label => .string | predicate_type => .enum .entityType
  | object_id => .entityReference | object_label => .string
  | object_category => .string | mapping_justification => .entityReference
  | object_type => .enum .entityType | mapping_set_id => .nonRelativeURI
  | mapping_set_version => .string | mapping_set_group => .string
  | mapping_set_title => .string | mapping_set_description => .string
  | mapping_set_confidence => .double | creator_id => .entityReference
  | creator_label => .string | author_id => .entityReference
  | author_label => .string | reviewer_id => .entityReference
  | reviewer_label => .string | license => .nonRelativeURI
  | subject_source => .entityReference | subject_source_version => .string
  | object_source => .entityReference | object_source_version => .string
  | mapping_provider => .nonRelativeURI | mapping_set_source => .nonRelativeURI
  | mapping_source => .entityReference | mapping_cardinality => .enum .mappingCardinality
  | cardinality_scope => .string | mapping_tool => .string
  | mapping_tool_id => .entityReference | mapping_tool_version => .string
  | mapping_date => .date | publication_date => .date | review_date => .date
  | confidence => .double | reviewer_agreement => .double
  | subject_match_field => .entityReference | object_match_field => .entityReference
  | match_string => .string | subject_preprocessing => .entityReference
  | object_preprocessing => .entityReference | curation_rule => .entityReference
  | curation_rule_text => .string | similarity_score => .double
  | similarity_measure => .string | issue_tracker_item => .entityReference
  | issue_tracker => .nonRelativeURI | derived_from => .entityReference
  | see_also => .nonRelativeURI | other => .string | comment => .string
  | extension_definitions => .cls .extensionDefinition | record_id => .entityReference
  | slot_name => .ncname | property => .uriorcurie | type_hint => .uriorcurie

/-- `multivalued: true`. -/
def multivalued : Slot → Bool
  | curie_map | mapping_set_references | imports | mappings | creator_id | creator_label
  | author_id | author_label | reviewer_id | reviewer_label | mapping_set_source
  | cardinality_scope | subject_match_field | object_match_field | match_string
  | subject_preprocessing | object_preprocessing | curation_rule | curation_rule_text
  | derived_from | see_also | extension_definitions => true
  | _ => false

/-- `required: true` on the slot itself (class-level `slot_usage` is in `requiredIn`). -/
def required : Slot → Bool
  | mapping_registry_id | predicate_id | mapping_justification | mapping_set_id
  | slot_name => true
  | _ => false

/-- `recommended: true`. -/
def recommended : Slot → Bool
  | mapping_set_references | mappings | subject_label | object_label => true
  | _ => false

/-- `annotations: propagated: true` (instances of `sssom:Propagatable`). -/
def propagated : Slot → Bool
  | subject_type | predicate_type | object_type | subject_source | subject_source_version
  | object_source | object_source_version | mapping_provider | cardinality_scope
  | mapping_tool | mapping_tool_id | mapping_tool_version | mapping_date
  | subject_match_field | object_match_field | subject_preprocessing | object_preprocessing
  | curation_rule | curation_rule_text | similarity_measure => true
  | _ => false

/-- `annotations: added_in` on the slot itself ("If not specified, the slot must be assumed to
have been added in version 1.0"). -/
def addedIn : Slot → Version
  | sssom_version | predicate_type | mapping_set_confidence | cardinality_scope
  | mapping_tool_id | review_date | reviewer_agreement | derived_from | record_id => .v1_1
  | _ => .v1_0

/-- `slot_uri` where the schema gives one (CURIE form). -/
def slotUri : Slot → Option String
  | subject_id => some "owl:annotatedSource"
  | predicate_id => some "owl:annotatedProperty"
  | object_id => some "owl:annotatedTarget"
  | mapping_set_version => some "owl:versionInfo"
  | mapping_set_title => some "dcterms:title"
  | mapping_set_description => some "dcterms:description"
  | creator_id => some "dcterms:creator"
  | author_id => some "pav:authoredBy"
  | license => some "dcterms:license"
  | mapping_set_source => some "prov:wasDerivedFrom"
  | mapping_date => some "dcterms:created"
  | publication_date => some "dcterms:issued"
  | derived_from => some "prov:wasDerivedFrom"
  | see_also => some "rdfs:seeAlso"
  | comment => some "rdfs:comment"
  | _ => none

/-- `minimum_value` / `maximum_value`. -/
def bounds : Slot → Option (Int × Int)
  | registry_confidence | mapping_set_confidence | confidence | similarity_score => some (0, 1)
  | reviewer_agreement => some (-1, 1)
  | _ => none

/-- `key: true`. -/
def isKey : Slot → Bool
  | prefix_name => true
  | _ => false

/-- `inlined` / `inlined_as_list`. -/
def inlined : Slot → Bool
  | curie_map | mappings => true
  | _ => false

end Slot

/-! ## Class membership, order and slot usage -/

/-- `mapping set` `slots:` in schema order (the "Slots" table of the `MappingSet`
documentation). -/
def mappingSetSlots : List Slot :=
  [.sssom_version, .curie_map, .mappings, .mapping_set_id, .mapping_set_version,
   .mapping_set_source, .mapping_set_title, .mapping_set_description, .mapping_set_confidence,
   .creator_id, .creator_label, .license, .subject_type, .subject_source,
   .subject_source_version, .object_type, .object_source, .object_source_version,
   .predicate_type, .mapping_provider, .cardinality_scope, .mapping_tool, .mapping_tool_id,
   .mapping_tool_version, .mapping_date, .publication_date, .subject_match_field,
   .object_match_field, .subject_preprocessing, .object_preprocessing, .similarity_measure,
   .curation_rule, .curation_rule_text, .see_also, .issue_tracker, .other, .comment,
   .extension_definitions]

/-- `mapping` `slots:` in schema order. -/
def mappingSlots : List Slot :=
  [.record_id, .subject_id, .subject_label, .subject_category, .predicate_id,
   .predicate_label, .predicate_modifier, .object_id, .object_label, .object_category,
   .mapping_justification, .author_id, .author_label, .reviewer_id, .reviewer_label,
   .creator_id, .creator_label, .license, .subject_type, .subject_source,
   .subject_source_version, .object_type, .object_source, .object_source_version,
   .predicate_type, .mapping_provider, .mapping_source, .mapping_cardinality,
   .cardinality_scope, .mapping_tool, .mapping_tool_id, .mapping_tool_version, .mapping_date,
   .publication_date, .review_date, .confidence, .reviewer_agreement, .curation_rule,
   .curation_rule_text, .subject_match_field, .object_match_field, .match_string,
   .subject_preprocessing, .object_preprocessing, .similarity_score, .similarity_measure,
   .see_also, .issue_tracker_item, .derived_from, .other, .comment]

/-- `mapping registry` slots. -/
def mappingRegistrySlots : List Slot :=
  [.mapping_registry_id, .mapping_registry_title, .mapping_registry_description, .imports,
   .mapping_set_references, .documentation, .homepage, .issue_tracker]

/-- `mapping set reference` slots. -/
def mappingSetReferenceSlots : List Slot :=
  [.mapping_set_id, .mirror_from, .registry_confidence, .mapping_set_group, .last_updated,
   .local_name]

/-- `prefix` slots. -/
def prefixSlots : List Slot := [.prefix_name, .prefix_url]

/-- `extension definition` attributes. -/
def extensionDefinitionSlots : List Slot := [.slot_name, .property, .type_hint]

/-- Slots of a class. -/
def Cls.slots : Cls → List Slot
  | .mappingSet => mappingSetSlots
  | .mapping => mappingSlots
  | .mappingRegistry => mappingRegistrySlots
  | .mappingSetReference => mappingSetReferenceSlots
  | .prefix => prefixSlots
  | .extensionDefinition => extensionDefinitionSlots
  | _ => []

/-- `class_uri` of a class. -/
def Cls.classUri : Cls → String
  | .mapping => "owl:Axiom"
  | .mappingSet => "sssom:MappingSet"
  | .mappingRegistry => "sssom:MappingRegistry"
  | .mappingSetReference => "sssom:MappingSetReference"
  | .prefix => "sssom:Prefix"
  | .extensionDefinition => "sssom:ExtensionDefinition"
  | .propagatable => "sssom:Propagatable"
  | .versionable => "sssom:Versionable"
  | .noTermFound => "sssom:NoTermFound"

/-- Required in a class: the slot's own `required`, plus `slot_usage: license: required: true`
on `mapping set`. -/
def requiredIn (c : Cls) (s : Slot) : Bool :=
  s.required || (c == .mappingSet && s == .license)

/-- `added_in` of a slot in a class: `slot_usage` on `mapping set` sets 1.1 for
`similarity_measure`, `curation_rule`, `curation_rule_text`. -/
def addedInClass (c : Cls) (s : Slot) : Version :=
  match c, s with
  | .mappingSet, .similarity_measure | .mappingSet, .curation_rule
  | .mappingSet, .curation_rule_text => .v1_1
  | _, _ => s.addedIn

/-! ## The `mapping_justification` pattern and `any_of` -/

/-- Local names allowed by the `pattern` of `mapping_justification`, in pattern order. -/
def justificationPattern : List String :=
  ["MappingReview", "ManualMappingCuration", "LogicalReasoning", "LexicalMatching",
   "CompositeMatching", "UnspecifiedMatching", "SemanticSimilarityThresholdMatching",
   "LexicalSimilarityThresholdMatching", "MappingChaining", "MappingInversion",
   "StructuralMatching", "InstanceBasedMatching", "BackgroundKnowledgeBasedMatching",
   "MachineLearningBasedMatching", "EmbeddingBasedMatching", "TransformerBasedMatching",
   "GraphRepresentationLearningBasedMatching", "LLMBasedMatching", "AgentBasedMatching",
   "BoundedPathMatching"]

/-- The `any_of` / `equals_string` list of `mapping_justification`, in schema order. -/
def justificationAnyOf : List String :=
  ["semapv:LexicalMatching", "semapv:LogicalReasoning", "semapv:CompositeMatching",
   "semapv:UnspecifiedMatching", "semapv:SemanticSimilarityThresholdMatching",
   "semapv:LexicalSimilarityThresholdMatching", "semapv:MappingChaining",
   "semapv:MappingReview", "semapv:ManualMappingCuration", "semapv:MappingInversion",
   "semapv:StructuralMatching", "semapv:InstanceBasedMatching",
   "semapv:BackgroundKnowledgeBasedMatching", "semapv:MachineLearningBasedMatching",
   "semapv:EmbeddingBasedMatching", "semapv:TransformerBasedMatching",
   "semapv:GraphRepresentationLearningBasedMatching", "semapv:LLMBasedMatching",
   "semapv:AgentBasedMatching", "semapv:BoundedPathMatching"]

/-- The pattern `^semapv:(...)$`, matched on the value as written. -/
def justificationMatches (v : String) : Bool :=
  justificationPattern.any (fun n => v == "semapv:" ++ n)

/-- The pattern and the `any_of` list admit the same values: every pattern alternative is in
the `any_of` list and every `any_of` value matches the pattern. -/
theorem justification_pattern_eq_anyOf :
    (justificationPattern.map ("semapv:" ++ ·)).all (justificationAnyOf.contains ·) = true ∧
    justificationAnyOf.all justificationMatches = true := by decide +kernel

/-! ## Built-in prefixes ("IRI prefixes" table of the specification introduction) -/

/-- The built-in prefix table. -/
def builtinPrefixes : List (String × String) :=
  [("owl", "http://www.w3.org/2002/07/owl#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("semapv", "https://w3id.org/semapv/vocab/"),
   ("skos", "http://www.w3.org/2004/02/skos/core#"),
   ("sssom", "https://w3id.org/sssom/"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("linkml", "https://w3id.org/linkml/")]

/-- The schema's own `prefixes:` (used to read `slot_uri` and `meaning` CURIEs). -/
def schemaPrefixes : List (String × String) :=
  [("dcterms", "http://purl.org/dc/terms/"), ("linkml", "https://w3id.org/linkml/"),
   ("sssom", "https://w3id.org/sssom/"), ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("oboInOwl", "http://www.geneontology.org/formats/oboInOwl#"),
   ("pav", "http://purl.org/pav/"), ("prov", "http://www.w3.org/ns/prov#"),
   ("skos", "http://www.w3.org/2004/02/skos/core#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"), ("semapv", "https://w3id.org/semapv/vocab/"),
   ("owl", "http://www.w3.org/2002/07/owl#")]

/-! ## Checks on the schema data -/

example : Slot.all.length = 79 := by decide
example : mappingSlots.length = 51 := by decide
example : mappingSetSlots.length = 38 := by decide
/-- Every slot listed in a class is a schema slot and no class lists a slot twice. -/
example : mappingSlots.Nodup ∧ mappingSetSlots.Nodup := by decide
/-- `name` is injective (checked through `ofName`). -/
example : Slot.all.all (fun s => Slot.ofName s.name == some s) = true := by decide +kernel
/-- The two lists of the justification values have the same 20 elements. -/
example : justificationPattern.length = 20 ∧ justificationAnyOf.length = 20 := by decide

end Owl2Verify.SemWeb.Full.Sssom
