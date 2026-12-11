import Owl2Verify.SemWeb.Full.OwlXml.Document

/-!
# Validation, part 1: regular expressions, the schema as data, content models

Checks for `Basic`, `Schema` and the derivation claims of Section 5.  All statements are proved
by `decide` (the kernel evaluates the executable definitions; `decide +kernel` skips the
elaborator's slower evaluation).
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

set_option maxRecDepth 100000

/-! ## The entities of Section 3.4 -/

theorem pnPrefix_simple : PN_PREFIX.test "myOnt" = true := by decide +kernel
theorem pnPrefix_empty_not : PN_PREFIX.test "" = false := by decide +kernel
theorem prefixName_empty : prefixNamePattern.test "" = true := by decide +kernel
theorem pnPrefix_digit_start : PN_PREFIX.test "1a" = false := by decide +kernel
theorem pnPrefix_dot_inside : PN_PREFIX.test "a.b" = true := by decide +kernel
theorem pnPrefix_dot_last : PN_PREFIX.test "a." = false := by decide +kernel
theorem pnPrefix_space : PN_PREFIX.test "a b" = false := by decide +kernel

/-- The two literal spaces inside `(&PN_CHARS;  )` of the entity `PN_PREFIX`: a prefix may end
with U+203F or U+2040 only if two spaces follow (and then the "name" contains spaces). -/
theorem pnPrefix_203F_quirk : PN_PREFIX.test "a‿  " = true := by decide +kernel
theorem pnPrefix_203F_plain : PN_PREFIX.test "a‿" = false := by decide +kernel
theorem pnPrefix_203F_inside : PN_PREFIX.test "a‿b" = true := by decide +kernel
/-- ... and that "name" is not an `NCName`. -/
theorem quirk_not_ncname : ncName.test "a‿  " = false := by decide +kernel

theorem prefixedName_qname : PrefixedName.test "myOnt:Animal" = true := by decide +kernel
theorem prefixedName_default_prefix : PrefixedName.test ":Foo" = true := by decide +kernel
theorem prefixedName_ns_only : PrefixedName.test "myOnt:" = true := by decide +kernel
theorem prefixedName_no_colon : PrefixedName.test "Animal" = false := by decide +kernel
theorem prefixedName_two_colons : PrefixedName.test "a:b:c" = false := by decide +kernel
theorem prefixedName_percent : PrefixedName.test "a:%41" = false := by decide +kernel
theorem prefixedName_digit_local : PrefixedName.test "a:1x" = true := by decide +kernel

theorem ncName_ok : ncName.test "_b0" = true := by decide +kernel
theorem ncName_colon : ncName.test "a:b" = false := by decide +kernel
theorem ncName_digit : ncName.test "1a" = false := by decide +kernel

theorem nonNeg_plain : parseNonNeg "3" = some 3 := by decide +kernel
theorem nonNeg_plus : parseNonNeg "+3" = some 3 := by decide +kernel
theorem nonNeg_minus_zero : parseNonNeg "-0" = some 0 := by decide +kernel
theorem nonNeg_minus_one : parseNonNeg "-1" = none := by decide +kernel
theorem nonNeg_decimal : parseNonNeg "3.0" = none := by decide +kernel
theorem nonNeg_empty : parseNonNeg "" = none := by decide +kernel
theorem nonNeg_collapsed : parseNonNeg " 12 " = some 12 := by decide +kernel

theorem language_ok : xsLanguage.test "en-GB" = true := by decide +kernel
theorem language_empty : xsLanguage.test "" = false := by decide +kernel

theorem collapse_ws : collapse " a \t\n b  " = "a b" := by decide +kernel

/-! ## The schema as data -/

theorem schema_type_count : schemaTypes.length = 87 := by decide +kernel
theorem schema_element_count : schemaElements.length = 76 := by decide +kernel
theorem schema_global_element_count : (schemaElements.filter (·.global)).length = 74 := by decide +kernel
theorem schema_local_elements :
    (schemaElements.filter (fun e => !e.global)).map (·.name) = ["FacetRestriction", "ObjectPropertyChain"] := by
  decide +kernel
theorem schema_group_count : schemaGroupNames.length = 17 := by decide +kernel
theorem schema_abstract_count : (schemaTypes.filter (·.abstract)).length = 11 := by decide +kernel
theorem schema_unique_decl : schemaUniques = [("Ontology", "owl:Prefix", "@name")] := by decide +kernel
theorem schema_type_names_distinct :
    ((schemaTypes.map (·.name)).eraseDups).length = 87 := by decide +kernel

/-- Every type named as an extension base, and every element's type, is declared. -/
theorem schema_bases_declared :
    (schemaTypes.all fun t => match t.base with | none => true | some b => (findType b).isSome) = true := by
  decide +kernel
theorem schema_element_types_declared :
    (schemaElements.all fun e => (findType e.type).isSome) = true := by decide +kernel

/-- All element names used in a content model. -/
def Part.names : Part → List String
  | .fail => []
  | .eps => []
  | .el n => [n]
  | .seq a b => a.names ++ b.names
  | .alt a b => a.names ++ b.names
  | .rep p _ _ => p.names

/-- Every element name occurring in a content model has an element declaration. -/
theorem schema_content_elements_declared :
    (schemaTypes.all fun t => t.ownPart.names.all fun n => (elemTypeName n).isSome) = true := by
  decide +kernel

/-- All 37 axiom elements, 18 class expression elements, 6 data range elements are accepted by
their groups (Section 3.3). -/
theorem schema_covers_structure : schemaCoversStructure := by
  unfold schemaCoversStructure
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem axiomKeywords_count : axiomKeywords.length = 37 := by decide +kernel

/-! ## Section 5 -/

theorem sec5_elements_same_named_type : elementsHaveSameNamedType := by
  unfold elementsHaveSameNamedType; decide +kernel
theorem sec5_groups_abstract_type : groupsHaveAbstractType := by
  unfold groupsHaveAbstractType; decide +kernel
theorem sec5_documentation_groups_not_types : excludedAreNotAbstractTypes := by
  unfold excludedAreNotAbstractTypes; decide +kernel

/-! ## Content models (Section 3.4) -/

private def cm (t : CType) (names : List String) : Bool := (effPart schemaTypes 8 t).accepts names

theorem cm_intersection_two : cm t_ObjectIntersectionOf ["Class", "Class"] = true := by decide +kernel
theorem cm_intersection_one : cm t_ObjectIntersectionOf ["Class"] = false := by decide +kernel
theorem cm_intersection_nested :
    cm t_ObjectIntersectionOf ["Class", "ObjectUnionOf", "ObjectComplementOf"] = true := by decide +kernel
/-- The annotations of an axiom come first (the base `Axiom` contributes `Annotation*`). -/
theorem cm_subclassof_annotations_first :
    cm t_SubClassOf ["Annotation", "Annotation", "Class", "Class"] = true := by decide +kernel
theorem cm_subclassof_annotations_late :
    cm t_SubClassOf ["Class", "Annotation", "Class"] = false := by decide +kernel
theorem cm_subclassof_three : cm t_SubClassOf ["Class", "Class", "Class"] = false := by decide +kernel
theorem cm_minCard_unqualified : cm t_ObjectMinCardinality ["ObjectProperty"] = true := by decide +kernel
theorem cm_minCard_qualified : cm t_ObjectMinCardinality ["ObjectProperty", "Class"] = true := by decide +kernel
theorem cm_minCard_empty : cm t_ObjectMinCardinality [] = false := by decide +kernel
theorem cm_minCard_two_fillers :
    cm t_ObjectMinCardinality ["ObjectProperty", "Class", "Class"] = false := by decide +kernel
theorem cm_hasKey_ok : cm t_HasKey ["Class", "ObjectProperty", "ObjectInverseOf", "DataProperty"] = true := by
  decide +kernel
theorem cm_hasKey_empty_keys : cm t_HasKey ["Class"] = true := by decide +kernel
theorem cm_hasKey_wrong_order : cm t_HasKey ["Class", "DataProperty", "ObjectProperty"] = false := by
  decide +kernel
theorem cm_dataSome_many : cm t_DataSomeValuesFrom ["DataProperty", "DataProperty", "Datatype"] = true := by
  decide +kernel
theorem cm_dataSome_no_property : cm t_DataSomeValuesFrom ["Datatype"] = false := by decide +kernel
theorem cm_inverseOP_two : cm t_InverseObjectProperties ["ObjectProperty", "ObjectInverseOf"] = true := by
  decide +kernel
theorem cm_inverseOP_three :
    cm t_InverseObjectProperties ["ObjectProperty", "ObjectProperty", "ObjectProperty"] = false := by
  decide +kernel
theorem cm_subOP_chain :
    cm t_SubObjectPropertyOf ["ObjectPropertyChain", "ObjectProperty"] = true := by decide +kernel
theorem cm_subOP_plain : cm t_SubObjectPropertyOf ["ObjectProperty", "ObjectProperty"] = true := by decide +kernel
theorem cm_dataOneOf_empty : cm t_DataOneOf [] = false := by decide +kernel
theorem cm_datatypeRestriction :
    cm t_DatatypeRestriction ["Datatype", "FacetRestriction", "FacetRestriction"] = true := by decide +kernel
theorem cm_datatypeRestriction_no_facet : cm t_DatatypeRestriction ["Datatype"] = false := by decide +kernel
/-- `DisjointUnion`: a `Class` then at least two class expressions. -/
theorem cm_disjointUnion_ok : cm t_DisjointUnion ["Class", "Class", "Class"] = true := by decide +kernel
theorem cm_disjointUnion_short : cm t_DisjointUnion ["Class", "Class"] = false := by decide +kernel
/-- The `Ontology` content model: `Prefix* Import* Annotation* Axiom*`. -/
theorem cm_ontology_order :
    cm t_Ontology ["Prefix", "Import", "Annotation", "Declaration", "SubClassOf"] = true := by decide +kernel
theorem cm_ontology_prefix_late : cm t_Ontology ["Import", "Prefix"] = false := by decide +kernel
theorem cm_ontology_annotation_late : cm t_Ontology ["Declaration", "Annotation"] = false := by decide +kernel
/-- `DataPropertyExpression` is declared as a `sequence`, not a `choice`: one element. -/
theorem cm_dpe_group : g_DataPropertyExpression.accepts ["DataProperty"] = true := by decide +kernel
/-- Annotation subject and value groups. -/
theorem cm_annotationValue_literal : g_AnnotationValue.accepts ["Literal"] = true := by decide +kernel
theorem cm_annotationSubject_literal : g_AnnotationSubject.accepts ["Literal"] = false := by decide +kernel

/-- Section 3.4 versus the schema file: `AnnotationPropertyDomain` has a choice between `IRI` and
`AbbreviatedIRI` in the printed schema, a sequence of both in the file. -/
theorem annotationPropertyDomain_printed_iri :
    cm t_AnnotationPropertyDomain ["AnnotationProperty", "IRI"] = true := by decide +kernel
theorem annotationPropertyDomain_printed_abbrev :
    cm t_AnnotationPropertyDomain ["AnnotationProperty", "AbbreviatedIRI"] = true := by decide +kernel
theorem annotationPropertyDomain_file_iri_rejected :
    cm Schema.tFile_AnnotationPropertyDomain ["AnnotationProperty", "IRI"] = false := by decide +kernel
theorem annotationPropertyDomain_file_both :
    cm Schema.tFile_AnnotationPropertyDomain ["AnnotationProperty", "IRI", "AbbreviatedIRI"] = true := by
  decide +kernel
theorem annotationPropertyRange_file_iri_rejected :
    cm Schema.tFile_AnnotationPropertyRange ["AnnotationProperty", "IRI"] = false := by decide +kernel
/-- The two schemas differ exactly in these two types. -/
theorem schema_variants_differ_in_two :
    (List.zip schemaTypes Schema.fileVariant |>.filter (fun p => p.1 != p.2)).map (·.1.name) =
      ["AnnotationPropertyDomain", "AnnotationPropertyRange"] := by decide +kernel

/-! ## Entities and kinds -/

theorem entityKeyword_injective : ∀ k k' : EntityKind, k.keyword = k'.keyword → k = k' :=
  entityKind_determined

end Owl2Verify.SemWeb.Full.OwlXml
