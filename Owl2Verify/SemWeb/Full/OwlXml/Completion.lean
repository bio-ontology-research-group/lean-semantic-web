import Owl2Verify.SemWeb.Full.OwlXml.Examples3

/-!
# Completion pass (December 2026)

Part added by the completion pass of `Owl2Verify.SemWeb.Full.OwlXml`:

* `xs:ID` uniqueness of `xml:id` (now part of `validateDoc`), with checks;
* Section 5: "The particles in the content model of the group are mapped into the corresponding
  subtypes of the group type" (`groupMembersAreSubtypes`, proved on the schema data);
* the schema comment "PN_PREFIX is roughly equivalent to NCName" (checks in both directions);
* Section 3.1, order of resolution and expansion (Observation 8, review NOWLS-29): the
  alternative reading (expand, then resolve at the use site) as a function, and the example of
  the review showing that the two readings give different IRIs;
* the literal abbreviations of the structural specification (Syntax 5.7, quoted where the
  XML document is silent on `Literal`: Observation 7, review NOWLS-28), with checks that an
  XML `Literal` without attributes, with `xml:lang`, and with `datatypeIRI="rdf:PlainLiteral"`
  denote the literals the structural specification says.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

set_option maxRecDepth 100000

/-! ## xml:id (`xs:ID`) uniqueness -/

/-- A small ontology whose two declarations carry the given `xml:id` values. -/
def idTree (a b : String) : XNode :=
  N "Ontology" []
    [N "Declaration" [(xmlAttr "id", a)] [N "Class" [A "IRI" "http://x/C"]],
     N "Declaration" [(xmlAttr "id", b)] [N "Class" [A "IRI" "http://x/D"]]]

/-- Distinct `xml:id` values: schema valid. -/
theorem xmlId_distinct_valid : validateDoc sampleParams (idTree "a" "b") = [] := by decide +kernel

/-- The same `xml:id` on two elements violates `xs:ID` uniqueness. -/
theorem xmlId_duplicate_invalid :
    validateDoc sampleParams (idTree "a" "a") = [⟨"duplicate-xml-id", ""⟩] := by decide +kernel

/-- `xs:ID` collapses whitespace before comparing: `" a "` and `"a"` are the same ID. -/
theorem xmlId_duplicate_after_collapse :
    validateDoc sampleParams (idTree " a " "a") = [⟨"duplicate-xml-id", ""⟩] := by decide +kernel

/-- An `xml:id` must be an `NCName`. -/
theorem xmlId_not_ncname :
    (validateDoc sampleParams (idTree "1a" "b")).map (·.kind) = ["invalid-xml-attribute"] := by
  decide +kernel

/-- The mapping rejects a document with duplicate IDs (it validates first). -/
theorem xmlId_duplicate_fromXml :
    errKind (fromXml sampleParams docBase (idTree "a" "a")) = "duplicate-xml-id" := by
  decide +kernel

/-! ## Section 5: group members are subtypes of the group type -/

/-- The content model of each of the 17 groups, by name. -/
def groupPart : String → Option Part
  | "Entity" => some g_Entity
  | "Individual" => some g_Individual
  | "ObjectPropertyExpression" => some g_ObjectPropertyExpression
  | "DataPropertyExpression" => some g_DataPropertyExpression
  | "DataRange" => some g_DataRange
  | "ClassExpression" => some g_ClassExpression
  | "Axiom" => some g_Axiom
  | "ClassAxiom" => some g_ClassAxiom
  | "ObjectPropertyAxiom" => some g_ObjectPropertyAxiom
  | "DataPropertyAxiom" => some g_DataPropertyAxiom
  | "Assertion" => some g_Assertion
  | "AnnotationSubject" => some g_AnnotationSubject
  | "AnnotationValue" => some g_AnnotationValue
  | "axiomAnnotations" => some g_axiomAnnotations
  | "ontologyAnnotations" => some g_ontologyAnnotations
  | "annotationAnnotations" => some g_annotationAnnotations
  | "AnnotationAxiom" => some g_AnnotationAxiom
  | _ => none

/-- Every group name of the schema has a content model in `groupPart`. -/
theorem groupPart_total : (schemaGroupNames.all fun g => (groupPart g).isSome) = true := by
  decide

/-- The element names occurring in a particle. -/
def Part.elNames : Part → List String
  | .fail => []
  | .eps => []
  | .el n => [n]
  | .seq a b => a.elNames ++ b.elNames
  | .alt a b => a.elNames ++ b.elNames
  | .rep p _ _ => p.elNames

/-- The type named `t` is `b` or derives from `b` by a chain of `xsd:extension`s (fuel bounds
the chain; the longest chain of the schema has 4 steps). -/
def derivesFrom (ts : List CType) : Nat → String → String → Bool
  | 0, t, b => t == b
  | f + 1, t, b =>
      t == b ||
      match findTypeIn ts t with
      | none => false
      | some ct => match ct.base with
        | none => false
        | some p => derivesFrom ts f p b

/-- Section 5: "Each UML class that is not intended to be instantiated directly ... is mapped to
a global element group, whose choice members correspond to the children of the UML class. For
all except a select few, there is a corresponding global, abstract XML Schema type with the same
name. The particles in the content model of the group are mapped into the corresponding subtypes
of the group type."  Read as: for every group other than the excluded and the documentation
groups, every element named in its content model has a type that derives from the group's
type. -/
def groupMembersAreSubtypes : Prop :=
  (schemaGroupNames.all fun g =>
    excludedGroups.contains g || documentationGroups.contains g ||
      match groupPart g with
      | none => false
      | some p => p.elNames.all fun e =>
          match elemTypeName e with
          | none => false
          | some tn => derivesFrom schemaTypes 8 tn g) = true

/-- The claim holds for the schema of Section 3.4. -/
theorem sec5_group_members_subtypes : groupMembersAreSubtypes := by
  unfold groupMembersAreSubtypes; decide +kernel

/-- The excluded groups really are outside the type hierarchy: for each of them some member
does not derive from a type of the group's name (there is no such type). -/
theorem sec5_excluded_groups_outside_hierarchy :
    (excludedGroups.all fun g =>
      match groupPart g with
      | none => false
      | some p => p.elNames.any fun e =>
          match elemTypeName e with
          | none => true
          | some tn => !derivesFrom schemaTypes 8 tn g) = true := by decide +kernel

/-- The same claim holds for the schema FILE (the two differing types keep their base). -/
theorem sec5_group_members_subtypes_file :
    (schemaGroupNames.all fun g =>
      excludedGroups.contains g || documentationGroups.contains g ||
        match groupPart g with
        | none => false
        | some p => p.elNames.all fun e =>
            match elemTypeName e with
            | none => false
            | some tn => derivesFrom Schema.fileVariant 8 tn g) = true := by decide +kernel

/-! ## Schema comment: "PN_PREFIX is roughly equivalent to NCName" -/

/-- Agreement on ordinary names. -/
theorem pnPrefix_ncname_agree :
    (["myOnt", "a.b", "owl", "x-y", "a1"].all fun s => PN_PREFIX.test s && ncName.test s) = true := by
  decide +kernel

/-- "Roughly": an `NCName` may start with `_` and end with `.`, a `PN_PREFIX` may not. -/
theorem ncname_not_pnPrefix :
    ncName.test "_a" = true ∧ PN_PREFIX.test "_a" = false ∧
    ncName.test "a." = true ∧ PN_PREFIX.test "a." = false := by decide +kernel

/-! ## Section 3.1: resolution and expansion, the second reading (Observation 8) -/

/-- Reading (b) of Section 3.1 (review NOWLS-29): the `abbreviatedIRI` is first replaced by an
`IRI` attribute whose value is the UNRESOLVED prefix IRI followed by the local part, and that
attribute (an `xsd:anyURI`) is then resolved against the base in scope at the USE site.
`rawPrefixes` are the `Prefix/@IRI` values as written.  The translation (`expandAbbrev` with the
prefixes of `Ctx`, resolved at the `Prefix` element) is reading (a). -/
def expandAbbrevAtUse (P : Params) (rawPrefixes : List (String × String)) (c : Ctx)
    (s : String) : R IRI :=
  match expandAbbrev { c with prefixes := rawPrefixes } s with
  | .ok v => anyURIValue P c v
  | .error e => .error e

/-- The declared IRI of the single declaration of a tree under the translation (reading (a)). -/
def declIriC (t : XNode) : Option IRI :=
  match (fromXml sampleParams docBase t).toOption with
  | some d => match d.ontology.axioms with
      | [⟨_, .declaration e⟩] => some e.iri
      | _ => none
  | none => none

/-- The input of the review (NOWLS-29): `xml:base="http://a.example/base/"` on the ontology,
`Prefix p = "rel#"`, and `xml:base="http://b.example/other/"` on the `Declaration` whose class
is `p:C`. -/
def x8Tree : XNode :=
  N "Ontology" [xbase "http://a.example/base/"]
    [N "Prefix" [A "name" "p", A "IRI" "rel#"],
     N "Declaration" [xbase "http://b.example/other/"] [N "Class" [A "abbreviatedIRI" "p:C"]]]

/-- Reading (a), the one the translation implements. -/
theorem x8_reading_a : declIriC x8Tree = some "http://a.example/base/rel#C" := by decide +kernel

/-- Reading (b), the one OWL API implements according to the review. -/
theorem x8_reading_b :
    (expandAbbrevAtUse sampleParams [("p", "rel#")]
      ⟨"http://b.example/other/", [("p", "http://a.example/base/rel#")]⟩ "p:C").toOption =
      some "http://b.example/other/rel#C" := by decide +kernel

/-- The two readings differ on this input. -/
theorem x8_readings_differ :
    declIriC x8Tree ≠
      (expandAbbrevAtUse sampleParams [("p", "rel#")]
        ⟨"http://b.example/other/", [("p", "http://a.example/base/rel#")]⟩ "p:C").toOption := by
  decide +kernel

/-- With an absolute prefix IRI the readings agree (the resolution of an absolute IRI is the
identity, `Params.resolve_absolute`). -/
theorem x8_absolute_prefix_agree :
    (expandAbbrevAtUse sampleParams [("p", "http://e.org/#")]
      ⟨"http://b.example/other/", [("p", "http://e.org/#")]⟩ "p:C").toOption =
      (expandAbbrev ⟨"http://b.example/other/", [("p", "http://e.org/#")]⟩ "p:C").toOption := by
  decide +kernel

/-! ## Literals: the abbreviations of Syntax 5.7 (Observation 7) -/

/-- Syntax 5.7: "\"Family Guy\" is an abbreviation for \"Family Guy@\"^^rdf:PlainLiteral" and
"\"Padre de familia\"@es is an abbreviation for the literal \"Padre de familia@es\"^^rdf:PlainLiteral".
The full (lexical form, datatype) pair of a literal. -/
def Literal.full : Literal → String × IRI
  | .typed l d => (l, d)
  | .plain l => (l ++ "@", rdfPlainLiteral)
  | .lang l t => (l ++ "@" ++ t, rdfPlainLiteral)

/-- The literal read from a `Literal` element (attributes, text) in a data property assertion. -/
def litOfC (attrs : List (QName × String)) (txt : String) : Option Literal :=
  match (fromXml sampleParams docBase
      (N "Ontology" [] [N "DataPropertyAssertion" []
        [N "DataProperty" [A "IRI" "http://x/p"], N "NamedIndividual" [A "IRI" "http://x/i"],
         N "Literal" attrs [.text txt]]])).toOption with
  | some d => match d.ontology.axioms with
      | [⟨_, .dataPropertyAssertion _ _ l⟩] => some l
      | _ => none
  | none => none

/-- Syntax 5.7's first example, written in OWL/XML without attributes. -/
theorem literal_family_guy :
    (litOfC [] "Family Guy").map Literal.full = some ("Family Guy@", rdfPlainLiteral) := by
  decide +kernel

/-- Syntax 5.7's second example, written with `xml:lang`. -/
theorem literal_padre_de_familia :
    (litOfC [(xmlAttr "lang", "es")] "Padre de familia").map Literal.full =
      some ("Padre de familia@es", rdfPlainLiteral) := by decide +kernel

/-- The same literal written with `datatypeIRI="rdf:PlainLiteral"` and the tag in the text has
the same full form (the structural specification makes the two notations equal). -/
theorem literal_plainLiteral_datatype_same :
    (litOfC [(attrName "datatypeIRI", rdfPlainLiteral)] "Padre de familia@es").map Literal.full =
      (litOfC [(xmlAttr "lang", "es")] "Padre de familia").map Literal.full := by decide +kernel

end Owl2Verify.SemWeb.Full.OwlXml
