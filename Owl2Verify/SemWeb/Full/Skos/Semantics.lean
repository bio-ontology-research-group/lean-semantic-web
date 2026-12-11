import Owl2Verify.SemWeb.Full.Skos.Syntax

/-!
  Owl2Verify.SemWeb.Full.Skos.Semantics
  SKOS Reference: the data model.  Interpretations (an OWL Full / RDFS-style minimal
  interpretation, defined here), the statements S1-S62 (Sections 3-10 and Appendix B) as
  named declarations, and consistency / entailment (Sections 1.4, 1.5, 1.8).
-/

namespace Owl2Verify.SemWeb.Full.Skos

/-! ## Interpretations (Section 1.7.1, 1.4) -/

/-- Reflexive-transitive closure of a relation (used for the items of an RDF list). -/
inductive RTC {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (a : α) : RTC r a a
  | tail {a b c : α} : RTC r a b → r b c → RTC r a c

/-- A minimal OWL Full / RDFS style interpretation of an RDF vocabulary, after
    [RDF-SEMANTICS] as cited by Section 1.7.1 ("`I` and `IEXT` are functions as defined in
    [RDF-SEMANTICS]").  Everything is a resource (OWL Full: classes and properties are
    resources too).  `iV`/`iEx` is `I` on URI references, `iPlain`/`iTyped` interpret literals
    (plain literals denote themselves, hence `iPlain_inj`, with language tags compared up to
    case, hence `iPlain_case` ([RDF-CONCEPTS] 6.5: tags "normalized to lowercase"); the
    datatype map for typed literals is delegated: `iTyped` is an arbitrary function, except
    that `plain_ne_typed` assumes no typed literal of the examples' own datatypes denotes a
    plain literal), and `ext p x y` says
    `<x,y> ∈ IEXT(p)`.  The class extension of `c` is `{x | ext rdf:type x c}`.
    Modelling note: the RDF/RDFS/OWL axiomatic triples and the full RDFS semantic conditions
    are not included; only the conditions that the statements and examples use are in
    `BaseSem`. -/
structure Interp (Res : Type) where
  iV : Voc → Res
  iEx : Nat → Res
  iPlain : String → Option String → Res
  iTyped : String → Nat → Res
  ext : Res → Res → Res → Prop
  iPlain_inj : ∀ l g l' g', iPlain l g = iPlain l' g' → l = l' ∧ tagKeyOpt g = tagKeyOpt g'
  iPlain_case : ∀ l g g', tagKeyOpt g = tagKeyOpt g' → iPlain l g = iPlain l g'
  plain_ne_typed : ∀ l g l' d, iPlain l g ≠ iTyped l' d

variable {Res : Type}

/-- `I` applied to a term, with blank nodes mapped by `A` ([RDF-SEMANTICS]). -/
def Interp.iT (I : Interp Res) (A : Nat → Res) : Term → Res
  | .voc v => I.iV v
  | .ex n => I.iEx n
  | .bnode k => A k
  | .plain l g => I.iPlain l g
  | .typed l d => I.iTyped l d

/-- A triple is true under `I` and the blank node mapping `A`. -/
def Interp.holdsT (I : Interp Res) (A : Nat → Res) (t : Triple) : Prop :=
  I.ext (I.iT A t.p) (I.iT A t.s) (I.iT A t.o)

/-- An interpretation satisfies a graph (blank nodes are existential). -/
def Interp.Satisfies (I : Interp Res) (g : Graph) : Prop :=
  ∃ A : Nat → Res, ∀ t ∈ g, I.holdsT A t

/-- `x` is an instance of the class `c`. -/
def Interp.inst (I : Interp Res) (x c : Res) : Prop := I.ext (I.iV (.rdf .type)) x c

/-- The class of RDF plain literals (a plain literal denotes itself).  RDF 1.1 reading (see
    `Lit11`): the literals of datatype `xsd:string` (simple literals) or `rdf:langString`; both
    are `iPlain l g`. -/
def Interp.IsPlain (I : Interp Res) (x : Res) : Prop := ∃ l g, x = I.iPlain l g

/-- The items of an RDF list: `l` reaches a cell by `rdf:rest` steps whose `rdf:first` is
    `x`.  (Used for S36, "every item in the list".) -/
def Interp.ListMember (I : Interp Res) (l x : Res) : Prop :=
  ∃ l', RTC (fun a b => I.ext (I.iV (.rdf .rest)) a b) l l' ∧
    I.ext (I.iV (.rdf .first)) l' x

/-- The RDFS / OWL Full meaning of the vocabulary that the statements and examples use
    (Section 1.7.1: "the style of this prose generally follows the style used in [RDFS]";
    "`ex:hasMother is a sub-property of ex:hasParent` means `ex:hasMother
    rdfs:subPropertyOf ex:hasParent`").  A triple using one of these properties constrains
    the interpretation as RDFS/OWL Full prescribe. -/
structure BaseSem (I : Interp Res) : Prop where
  subProp : ∀ p q, I.ext (I.iV (.rdfs .subPropertyOf)) p q →
    ∀ x y, I.ext p x y → I.ext q x y
  subClass : ∀ c d, I.ext (I.iV (.rdfs .subClassOf)) c d →
    ∀ x, I.inst x c → I.inst x d
  domain : ∀ p c, I.ext (I.iV (.rdfs .domain)) p c → ∀ x y, I.ext p x y → I.inst x c
  range : ∀ p c, I.ext (I.iV (.rdfs .range)) p c → ∀ x y, I.ext p x y → I.inst y c
  inverse : ∀ p q, I.ext (I.iV (.owl .inverseOf)) p q →
    ∀ x y, I.ext p x y ↔ I.ext q y x
  symmetric : ∀ p, I.inst p (I.iV (.owl .SymmetricProperty)) →
    ∀ x y, I.ext p x y → I.ext p y x
  transitive : ∀ p, I.inst p (I.iV (.owl .TransitiveProperty)) →
    ∀ x y z, I.ext p x y → I.ext p y z → I.ext p x z
  functional : ∀ p, I.inst p (I.iV (.owl .FunctionalProperty)) →
    ∀ x y z, I.ext p x y → I.ext p x z → y = z
  disjointWith : ∀ c d, I.ext (I.iV (.owl .disjointWith)) c d →
    ∀ x, ¬ (I.inst x c ∧ I.inst x d)
  disjointSymm : ∀ c d, I.ext (I.iV (.owl .disjointWith)) c d →
    I.ext (I.iV (.owl .disjointWith)) d c
  sameAs : ∀ x y, I.ext (I.iV (.owl .sameAs)) x y → x = y
  sameAsSymm : ∀ x y, I.ext (I.iV (.owl .sameAs)) x y → I.ext (I.iV (.owl .sameAs)) y x
  differentFrom : ∀ x y, I.ext (I.iV (.owl .differentFrom)) x y → x ≠ y

/-! ## Statements of the data model (Sections 3-10, Appendix B.2-B.4) -/

/-- The forms of formal statement used by the document (Section 1.7.1).  Most are RDF
    triples (`triple`); the rest are the statements that "cannot [be stated as RDF triples],
    either because of limitations in the expressiveness of OWL Full or lack of a standard URI
    for some class", given a direct semantic reading. -/
inductive Axiom where
  /-- "x is an instance of c", "p is a sub-property of q", "the rdfs:range of p is c",
      "p is owl:inverseOf q", "c is disjoint with d" (owl:disjointWith) ... as one triple. -/
  | triple (s p o : Voc)
  /-- S32: "The rdfs:range of skos:member is the union of classes skos:Concept and
      skos:Collection." -/
  | rangeUnion (p c d : Voc)
  /-- S12, S51: "The rdfs:range of ... is the class of RDF plain literals." -/
  | rangePlain (p : Voc)
  /-- S13, S27, S46, S58: "p and q are disjoint properties": no pair in both extensions. -/
  | disjointProps (p q : Voc)
  /-- S14 with the 2011 erratum: "A resource has no more than one value of skos:prefLabel per
      language tag, and no more than one value of skos:prefLabel without language tag." -/
  | prefLabelOnePerTag
  /-- S14 as printed in the REC: "A resource has no more than one value of skos:prefLabel per
      language tag." (only values that have a language tag). -/
  | prefLabelOnePerTagPrinted
  /-- S36: "For any resource, every item in the list given as the value of the
      skos:memberList property is also a value of the skos:member property." -/
  | memberListItems
  /-- S52: "skosxl:Label is a sub-class of a restriction on skosxl:literalForm cardinality
      exactly 1." -/
  | exactlyOne (c p : Voc)
  /-- S55-S57: "The property chain (p, q) is a sub-property of r." -/
  | chain (p q r : Voc)
  deriving DecidableEq

/-- Satisfaction of one statement by an interpretation (Section 1.7.1). -/
def Axiom.holds (I : Interp Res) : Axiom → Prop
  | .triple s p o => I.ext (I.iV p) (I.iV s) (I.iV o)
  | .rangeUnion p c d => ∀ x y, I.ext (I.iV p) x y → I.inst y (I.iV c) ∨ I.inst y (I.iV d)
  | .rangePlain p => ∀ x y, I.ext (I.iV p) x y → I.IsPlain y
  | .disjointProps p q => ∀ x y, ¬ (I.ext (I.iV p) x y ∧ I.ext (I.iV q) x y)
  | .prefLabelOnePerTag =>
      ∀ x y₁ y₂ l₁ l₂ g, I.ext (I.iV (.skos .prefLabel)) x y₁ →
        I.ext (I.iV (.skos .prefLabel)) x y₂ → y₁ = I.iPlain l₁ g → y₂ = I.iPlain l₂ g →
        y₁ = y₂
  | .prefLabelOnePerTagPrinted =>
      ∀ x y₁ y₂ l₁ l₂ (t : String), I.ext (I.iV (.skos .prefLabel)) x y₁ →
        I.ext (I.iV (.skos .prefLabel)) x y₂ → y₁ = I.iPlain l₁ (some t) →
        y₂ = I.iPlain l₂ (some t) → y₁ = y₂
  | .memberListItems =>
      ∀ c l x, I.ext (I.iV (.skos .memberList)) c l → I.ListMember l x →
        I.ext (I.iV (.skos .member)) c x
  | .exactlyOne c p =>
      ∀ x, I.inst x (I.iV c) →
        ∃ y, I.ext (I.iV p) x y ∧ ∀ y', I.ext (I.iV p) x y' → y' = y
  | .chain p q r =>
      ∀ x y z, I.ext (I.iV p) x y → I.ext (I.iV q) y z → I.ext (I.iV r) x z

/-- Section 1.7.1: a statement that "could be stated as RDF triples" is satisfied exactly when
    its triple is. -/
theorem Axiom.triple_holds_iff (I : Interp Res) (s p o : Voc) :
    (Axiom.triple s p o).holds I ↔ I.Satisfies [⟨s.term, p.term, o.term⟩] := by
  constructor
  · intro h
    exact ⟨fun _ => I.iV (.rdf .nil), by intro t ht; simp at ht; subst ht; exact h⟩
  · rintro ⟨A, hA⟩
    exact hA ⟨s.term, p.term, o.term⟩ (by simp)

/-- Integrity conditions (Section 1.4) versus statements of logical dependency/definition.
    S48 and S58 are integrity conditions according to the 2013 erratum
    [xl-integrity-constraints]; S9, S13, S14, S27, S37, S46 are in the "Integrity Conditions"
    subsections 4.4, 5.4, 8.4, 9.4, 10.4. -/
inductive Kind where
  | definition | integrity
  deriving DecidableEq, Repr

/-- A numbered statement: number, kind, the verbatim text, and its formal reading. -/
structure Statement where
  num : Nat
  kind : Kind
  quote : String
  axioms : List Axiom

/-! ### Shorthand for the statement forms of Section 1.7.1 -/

/-- "x is an instance of c". -/
def isInst (x c : Voc) : Axiom := .triple x (.rdf .type) c
/-- "p is a sub-property of q". -/
def subProp (p q : Voc) : Axiom := .triple p (.rdfs .subPropertyOf) q
/-- "The rdfs:domain of p is the class c". -/
def domOf (p c : Voc) : Axiom := .triple p (.rdfs .domain) c
/-- "The rdfs:range of p is the class c". -/
def rngOf (p c : Voc) : Axiom := .triple p (.rdfs .range) c
/-- "p is owl:inverseOf q". -/
def invOf (p q : Voc) : Axiom := .triple p (.owl .inverseOf) q
/-- "c is disjoint with d" for classes. -/
def disjC (c d : Voc) : Axiom := .triple c (.owl .disjointWith) d

private abbrev sk (v : SkosV) : Voc := .skos v
private abbrev xv (v : XlV) : Voc := .xl v
private abbrev oc : Voc := .owl .Class
private abbrev op : Voc := .owl .ObjectProperty

/-- S1. -/
def S1 : Statement := ⟨1, .definition, "skos:Concept is an instance of owl:Class.",
  [isInst (sk .Concept) oc]⟩
/-- S2. -/
def S2 : Statement := ⟨2, .definition, "skos:ConceptScheme is an instance of owl:Class.",
  [isInst (sk .ConceptScheme) oc]⟩
/-- S3. -/
def S3 : Statement := ⟨3, .definition,
  "skos:inScheme, skos:hasTopConcept and skos:topConceptOf are each instances of owl:ObjectProperty.",
  [isInst (sk .inScheme) op, isInst (sk .hasTopConcept) op, isInst (sk .topConceptOf) op]⟩
/-- S4. -/
def S4 : Statement := ⟨4, .definition,
  "The rdfs:range of skos:inScheme is the class skos:ConceptScheme.",
  [rngOf (sk .inScheme) (sk .ConceptScheme)]⟩
/-- S5. -/
def S5 : Statement := ⟨5, .definition,
  "The rdfs:domain of skos:hasTopConcept is the class skos:ConceptScheme.",
  [domOf (sk .hasTopConcept) (sk .ConceptScheme)]⟩
/-- S6. -/
def S6 : Statement := ⟨6, .definition,
  "The rdfs:range of skos:hasTopConcept is the class skos:Concept.",
  [rngOf (sk .hasTopConcept) (sk .Concept)]⟩
/-- S7. -/
def S7 : Statement := ⟨7, .definition,
  "skos:topConceptOf is a sub-property of skos:inScheme.",
  [subProp (sk .topConceptOf) (sk .inScheme)]⟩
/-- S8. -/
def S8 : Statement := ⟨8, .definition,
  "skos:topConceptOf is owl:inverseOf the property skos:hasTopConcept.",
  [invOf (sk .topConceptOf) (sk .hasTopConcept)]⟩
/-- S9 (integrity). -/
def S9 : Statement := ⟨9, .integrity, "skos:ConceptScheme is disjoint with skos:Concept.",
  [disjC (sk .ConceptScheme) (sk .Concept)]⟩
/-- S10. -/
def S10 : Statement := ⟨10, .definition,
  "skos:prefLabel, skos:altLabel and skos:hiddenLabel are each instances of owl:AnnotationProperty.",
  [isInst (sk .prefLabel) (.owl .AnnotationProperty), isInst (sk .altLabel) (.owl .AnnotationProperty),
   isInst (sk .hiddenLabel) (.owl .AnnotationProperty)]⟩
/-- S11. -/
def S11 : Statement := ⟨11, .definition,
  "skos:prefLabel, skos:altLabel and skos:hiddenLabel are each sub-properties of rdfs:label.",
  [subProp (sk .prefLabel) (.rdfs .label), subProp (sk .altLabel) (.rdfs .label),
   subProp (sk .hiddenLabel) (.rdfs .label)]⟩
/-- S12. -/
def S12 : Statement := ⟨12, .definition,
  "The rdfs:range of each of skos:prefLabel, skos:altLabel and skos:hiddenLabel is the class of RDF plain literals.",
  [.rangePlain (sk .prefLabel), .rangePlain (sk .altLabel), .rangePlain (sk .hiddenLabel)]⟩
/-- S13 (integrity). -/
def S13 : Statement := ⟨13, .integrity,
  "skos:prefLabel, skos:altLabel and skos:hiddenLabel are pairwise disjoint properties.",
  [.disjointProps (sk .prefLabel) (sk .altLabel), .disjointProps (sk .prefLabel) (sk .hiddenLabel),
   .disjointProps (sk .altLabel) (sk .hiddenLabel)]⟩
/-- S14 (integrity), in the reading of the 2011 erratum [S14]. -/
def S14 : Statement := ⟨14, .integrity,
  "A resource has no more than one value of skos:prefLabel per language tag, and no more than one value of skos:prefLabel without language tag.",
  [.prefLabelOnePerTag]⟩
/-- S14 as printed in the REC (not used by the data model; see Observations). -/
def S14printed : Statement := ⟨14, .integrity,
  "A resource has no more than one value of skos:prefLabel per language tag.",
  [.prefLabelOnePerTagPrinted]⟩
/-- S15. -/
def S15 : Statement := ⟨15, .definition,
  "skos:notation is an instance of owl:DatatypeProperty.",
  [isInst (sk .notation) (.owl .DatatypeProperty)]⟩
/-- S16. -/
def S16 : Statement := ⟨16, .definition,
  "skos:note, skos:changeNote, skos:definition, skos:editorialNote, skos:example, skos:historyNote and skos:scopeNote are each instances of owl:AnnotationProperty.",
  [.note, .changeNote, .definition, .editorialNote, .example, .historyNote, .scopeNote].map
    fun v => isInst (sk v) (.owl .AnnotationProperty)⟩
/-- S17. -/
def S17 : Statement := ⟨17, .definition,
  "skos:changeNote, skos:definition, skos:editorialNote, skos:example, skos:historyNote and skos:scopeNote are each sub-properties of skos:note.",
  [.changeNote, .definition, .editorialNote, .example, .historyNote, .scopeNote].map
    fun v => subProp (sk v) (sk .note)⟩
/-- S18. -/
def S18 : Statement := ⟨18, .definition,
  "skos:semanticRelation, skos:broader, skos:narrower, skos:related, skos:broaderTransitive and skos:narrowerTransitive are each instances of owl:ObjectProperty.",
  [.semanticRelation, .broader, .narrower, .related, .broaderTransitive,
   .narrowerTransitive].map fun v => isInst (sk v) op⟩
/-- S19. -/
def S19 : Statement := ⟨19, .definition,
  "The rdfs:domain of skos:semanticRelation is the class skos:Concept.",
  [domOf (sk .semanticRelation) (sk .Concept)]⟩
/-- S20. -/
def S20 : Statement := ⟨20, .definition,
  "The rdfs:range of skos:semanticRelation is the class skos:Concept.",
  [rngOf (sk .semanticRelation) (sk .Concept)]⟩
/-- S21. -/
def S21 : Statement := ⟨21, .definition,
  "skos:broaderTransitive, skos:narrowerTransitive and skos:related are each sub-properties of skos:semanticRelation.",
  [subProp (sk .broaderTransitive) (sk .semanticRelation),
   subProp (sk .narrowerTransitive) (sk .semanticRelation),
   subProp (sk .related) (sk .semanticRelation)]⟩
/-- S22. -/
def S22 : Statement := ⟨22, .definition,
  "skos:broader is a sub-property of skos:broaderTransitive, and skos:narrower is a sub-property of skos:narrowerTransitive.",
  [subProp (sk .broader) (sk .broaderTransitive), subProp (sk .narrower) (sk .narrowerTransitive)]⟩
/-- S23. -/
def S23 : Statement := ⟨23, .definition,
  "skos:related is an instance of owl:SymmetricProperty.",
  [isInst (sk .related) (.owl .SymmetricProperty)]⟩
/-- S24. -/
def S24 : Statement := ⟨24, .definition,
  "skos:broaderTransitive and skos:narrowerTransitive are each instances of owl:TransitiveProperty.",
  [isInst (sk .broaderTransitive) (.owl .TransitiveProperty),
   isInst (sk .narrowerTransitive) (.owl .TransitiveProperty)]⟩
/-- S25. -/
def S25 : Statement := ⟨25, .definition,
  "skos:narrower is owl:inverseOf the property skos:broader.",
  [invOf (sk .narrower) (sk .broader)]⟩
/-- S26. -/
def S26 : Statement := ⟨26, .definition,
  "skos:narrowerTransitive is owl:inverseOf the property skos:broaderTransitive.",
  [invOf (sk .narrowerTransitive) (sk .broaderTransitive)]⟩
/-- S27 (integrity). -/
def S27 : Statement := ⟨27, .integrity,
  "skos:related is disjoint with the property skos:broaderTransitive.",
  [.disjointProps (sk .related) (sk .broaderTransitive)]⟩
/-- S28. -/
def S28 : Statement := ⟨28, .definition,
  "skos:Collection and skos:OrderedCollection are each instances of owl:Class.",
  [isInst (sk .Collection) oc, isInst (sk .OrderedCollection) oc]⟩
/-- S29. -/
def S29 : Statement := ⟨29, .definition,
  "skos:OrderedCollection is a sub-class of skos:Collection.",
  [.triple (sk .OrderedCollection) (.rdfs .subClassOf) (sk .Collection)]⟩
/-- S30. -/
def S30 : Statement := ⟨30, .definition,
  "skos:member and skos:memberList are each instances of owl:ObjectProperty.",
  [isInst (sk .member) op, isInst (sk .memberList) op]⟩
/-- S31. -/
def S31 : Statement := ⟨31, .definition,
  "The rdfs:domain of skos:member is the class skos:Collection.",
  [domOf (sk .member) (sk .Collection)]⟩
/-- S32. -/
def S32 : Statement := ⟨32, .definition,
  "The rdfs:range of skos:member is the union of classes skos:Concept and skos:Collection.",
  [.rangeUnion (sk .member) (sk .Concept) (sk .Collection)]⟩
/-- S33. -/
def S33 : Statement := ⟨33, .definition,
  "The rdfs:domain of skos:memberList is the class skos:OrderedCollection.",
  [domOf (sk .memberList) (sk .OrderedCollection)]⟩
/-- S34. -/
def S34 : Statement := ⟨34, .definition,
  "The rdfs:range of skos:memberList is the class rdf:List.",
  [rngOf (sk .memberList) (.rdf .List)]⟩
/-- S35. -/
def S35 : Statement := ⟨35, .definition,
  "skos:memberList is an instance of owl:FunctionalProperty.",
  [isInst (sk .memberList) (.owl .FunctionalProperty)]⟩
/-- S36. -/
def S36 : Statement := ⟨36, .definition,
  "For any resource, every item in the list given as the value of the skos:memberList property is also a value of the skos:member property.",
  [.memberListItems]⟩
/-- S37 (integrity). -/
def S37 : Statement := ⟨37, .integrity,
  "skos:Collection is disjoint with each of skos:Concept and skos:ConceptScheme.",
  [disjC (sk .Collection) (sk .Concept), disjC (sk .Collection) (sk .ConceptScheme)]⟩
/-- S38. -/
def S38 : Statement := ⟨38, .definition,
  "skos:mappingRelation, skos:closeMatch, skos:exactMatch, skos:broadMatch, skos:narrowMatch and skos:relatedMatch are each instances of owl:ObjectProperty.",
  [.mappingRelation, .closeMatch, .exactMatch, .broadMatch, .narrowMatch,
   .relatedMatch].map fun v => isInst (sk v) op⟩
/-- S39. -/
def S39 : Statement := ⟨39, .definition,
  "skos:mappingRelation is a sub-property of skos:semanticRelation.",
  [subProp (sk .mappingRelation) (sk .semanticRelation)]⟩
/-- S40. -/
def S40 : Statement := ⟨40, .definition,
  "skos:closeMatch, skos:broadMatch, skos:narrowMatch and skos:relatedMatch are each sub-properties of skos:mappingRelation.",
  [.closeMatch, .broadMatch, .narrowMatch, .relatedMatch].map
    fun v => subProp (sk v) (sk .mappingRelation)⟩
/-- S41. -/
def S41 : Statement := ⟨41, .definition,
  "skos:broadMatch is a sub-property of skos:broader, skos:narrowMatch is a sub-property of skos:narrower, and skos:relatedMatch is a sub-property of skos:related.",
  [subProp (sk .broadMatch) (sk .broader), subProp (sk .narrowMatch) (sk .narrower),
   subProp (sk .relatedMatch) (sk .related)]⟩
/-- S42. -/
def S42 : Statement := ⟨42, .definition,
  "skos:exactMatch is a sub-property of skos:closeMatch.",
  [subProp (sk .exactMatch) (sk .closeMatch)]⟩
/-- S43. -/
def S43 : Statement := ⟨43, .definition,
  "skos:narrowMatch is owl:inverseOf the property skos:broadMatch.",
  [invOf (sk .narrowMatch) (sk .broadMatch)]⟩
/-- S44. -/
def S44 : Statement := ⟨44, .definition,
  "skos:relatedMatch, skos:closeMatch and skos:exactMatch are each instances of owl:SymmetricProperty.",
  [.relatedMatch, .closeMatch, .exactMatch].map fun v => isInst (sk v) (.owl .SymmetricProperty)⟩
/-- S45. -/
def S45 : Statement := ⟨45, .definition,
  "skos:exactMatch is an instance of owl:TransitiveProperty.",
  [isInst (sk .exactMatch) (.owl .TransitiveProperty)]⟩
/-- S46 (integrity). -/
def S46 : Statement := ⟨46, .integrity,
  "skos:exactMatch is disjoint with each of the properties skos:broadMatch and skos:relatedMatch.",
  [.disjointProps (sk .exactMatch) (sk .broadMatch),
   .disjointProps (sk .exactMatch) (sk .relatedMatch)]⟩

/-- S47. -/
def S47 : Statement := ⟨47, .definition, "skosxl:Label is an instance of owl:Class.",
  [isInst (xv .Label) oc]⟩
/-- S48 (integrity, by the 2013 erratum). -/
def S48 : Statement := ⟨48, .integrity,
  "skosxl:Label is disjoint with each of skos:Concept, skos:ConceptScheme and skos:Collection.",
  [disjC (xv .Label) (sk .Concept), disjC (xv .Label) (sk .ConceptScheme),
   disjC (xv .Label) (sk .Collection)]⟩
/-- S49. -/
def S49 : Statement := ⟨49, .definition,
  "skosxl:literalForm is an instance of owl:DatatypeProperty.",
  [isInst (xv .literalForm) (.owl .DatatypeProperty)]⟩
/-- S50. -/
def S50 : Statement := ⟨50, .definition,
  "The rdfs:domain of skosxl:literalForm is the class skosxl:Label.",
  [domOf (xv .literalForm) (xv .Label)]⟩
/-- S51. -/
def S51 : Statement := ⟨51, .definition,
  "The rdfs:range of skosxl:literalForm is the class of RDF plain literals.",
  [.rangePlain (xv .literalForm)]⟩
/-- S52. -/
def S52 : Statement := ⟨52, .definition,
  "skosxl:Label is a sub-class of a restriction on skosxl:literalForm cardinality exactly 1.",
  [.exactlyOne (xv .Label) (xv .literalForm)]⟩
/-- S53. -/
def S53 : Statement := ⟨53, .definition,
  "skosxl:prefLabel, skosxl:altLabel and skosxl:hiddenLabel are each instances of owl:ObjectProperty.",
  [isInst (xv .prefLabel) op, isInst (xv .altLabel) op, isInst (xv .hiddenLabel) op]⟩
/-- S54. -/
def S54 : Statement := ⟨54, .definition,
  "The rdfs:range of each of skosxl:prefLabel, skosxl:altLabel and skosxl:hiddenLabel is the class skosxl:Label.",
  [rngOf (xv .prefLabel) (xv .Label), rngOf (xv .altLabel) (xv .Label),
   rngOf (xv .hiddenLabel) (xv .Label)]⟩
/-- S55. -/
def S55 : Statement := ⟨55, .definition,
  "The property chain (skosxl:prefLabel, skosxl:literalForm) is a sub-property of skos:prefLabel.",
  [.chain (xv .prefLabel) (xv .literalForm) (sk .prefLabel)]⟩
/-- S56. -/
def S56 : Statement := ⟨56, .definition,
  "The property chain (skosxl:altLabel, skosxl:literalForm) is a sub-property of skos:altLabel.",
  [.chain (xv .altLabel) (xv .literalForm) (sk .altLabel)]⟩
/-- S57. -/
def S57 : Statement := ⟨57, .definition,
  "The property chain (skosxl:hiddenLabel, skosxl:literalForm) is a sub-property of skos:hiddenLabel.",
  [.chain (xv .hiddenLabel) (xv .literalForm) (sk .hiddenLabel)]⟩
/-- S58 (integrity, by the 2013 erratum). -/
def S58 : Statement := ⟨58, .integrity,
  "skosxl:prefLabel, skosxl:altLabel and skosxl:hiddenLabel are pairwise disjoint properties.",
  [.disjointProps (xv .prefLabel) (xv .altLabel), .disjointProps (xv .prefLabel) (xv .hiddenLabel),
   .disjointProps (xv .altLabel) (xv .hiddenLabel)]⟩
/-- S59. -/
def S59 : Statement := ⟨59, .definition,
  "skosxl:labelRelation is an instance of owl:ObjectProperty.",
  [isInst (xv .labelRelation) op]⟩
/-- S60. -/
def S60 : Statement := ⟨60, .definition,
  "The rdfs:domain of skosxl:labelRelation is the class skosxl:Label.",
  [domOf (xv .labelRelation) (xv .Label)]⟩
/-- S61. -/
def S61 : Statement := ⟨61, .definition,
  "The rdfs:range of skosxl:labelRelation is the class skosxl:Label.",
  [rngOf (xv .labelRelation) (xv .Label)]⟩
/-- S62. -/
def S62 : Statement := ⟨62, .definition,
  "skosxl:labelRelation is an instance of owl:SymmetricProperty.",
  [isInst (xv .labelRelation) (.owl .SymmetricProperty)]⟩

/-- The SKOS data model of Sections 3-10: S1-S46, with the erratum reading of S14. -/
def skosStatements : List Statement :=
  [S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13, S14, S15, S16, S17, S18, S19,
   S20, S21, S22, S23, S24, S25, S26, S27, S28, S29, S30, S31, S32, S33, S34, S35, S36, S37,
   S38, S39, S40, S41, S42, S43, S44, S45, S46]

/-- The XL data model of Appendix B: S47-S62 ("the class and property definitions stated in
    this appendix only"). -/
def xlStatements : List Statement :=
  [S47, S48, S49, S50, S51, S52, S53, S54, S55, S56, S57, S58, S59, S60, S61, S62]

/-- "The SKOS+XL data model refers to the union of the data model defined in sections 3-10
    above and the XL data model." -/
def skosXLStatements : List Statement := skosStatements ++ xlStatements

theorem skosStatements_length : skosStatements.length = 46 := rfl
theorem xlStatements_length : xlStatements.length = 16 := rfl

/-- The statement numbers run S1 .. S62 without gaps. -/
theorem skosXL_numbers : skosXLStatements.map Statement.num = List.range' 1 62 := by decide

/-- The statements of kind "integrity" (Section 1.4). -/
def integrityNumbers : List Nat :=
  (skosXLStatements.filter (fun s => s.kind = .integrity)).map Statement.num

/-- S9, S13, S14, S27, S37, S46 (Sections 4.4, 5.4, 8.4, 9.4, 10.4) and, by the erratum, S48
    and S58. -/
theorem integrityNumbers_eq : integrityNumbers = [9, 13, 14, 27, 37, 46, 48, 58] := by decide

/-- The axioms of a list of statements. -/
def axiomsOf (stmts : List Statement) : List Axiom := stmts.flatMap Statement.axioms

theorem mem_axiomsOf {stmts : List Statement} {a : Axiom} :
    a ∈ axiomsOf stmts ↔ ∃ s ∈ stmts, a ∈ s.axioms := by
  simp [axiomsOf, List.mem_flatMap]

/-! ## Data models, consistency and entailment (Sections 1.4, 1.5, 1.8) -/

/-- `I` is an interpretation of the data model given by `stmts`: it satisfies the RDFS/OWL
    meaning of the vocabulary (`BaseSem`) and every statement. -/
structure DataModel (I : Interp Res) (stmts : List Statement) : Prop where
  base : BaseSem I
  holds : ∀ s ∈ stmts, ∀ a ∈ s.axioms, a.holds I

/-- Section 1.8: "an RDF graph will be inconsistent with the SKOS data model if that graph and
    the SKOS data model ... taken together lead to a logical contradiction."  Consistent = some
    interpretation satisfies the graph and the data model. -/
def ConsistentWrt (stmts : List Statement) (g : Graph) : Prop :=
  ∃ (R : Type) (I : Interp R), DataModel I stmts ∧ I.Satisfies g

/-- Entailment w.r.t. a data model (Section 1.5: "`<A> skos:narrower <B>` entails `<B>
    skos:broader <A>`"). -/
def EntailsWrt (stmts : List Statement) (g h : Graph) : Prop :=
  ∀ (R : Type) (I : Interp R), DataModel I stmts → I.Satisfies g → I.Satisfies h

/-- The SKOS data model alone (Examples 1-74, 90). -/
abbrev Consistent (g : Graph) : Prop := ConsistentWrt skosStatements g
abbrev Entails (g h : Graph) : Prop := EntailsWrt skosStatements g h
/-- The SKOS+XL data model (Appendix B examples). -/
abbrev ConsistentXL (g : Graph) : Prop := ConsistentWrt skosXLStatements g
abbrev EntailsXL (g h : Graph) : Prop := EntailsWrt skosXLStatements g h

/-- Section 1.5: "removing something will never make the remaining data inconsistent." -/
theorem consistent_subgraph {stmts : List Statement} {g g' : Graph} (h : g' ⊆ g)
    (hc : ConsistentWrt stmts g) : ConsistentWrt stmts g' := by
  obtain ⟨R, I, hI, A, hA⟩ := hc
  exact ⟨R, I, hI, A, fun t ht => hA t (h ht)⟩

/-- Dropping statements (e.g. the integrity conditions) can only make more graphs consistent. -/
theorem consistent_mono_stmts {stmts stmts' : List Statement} {g : Graph}
    (h : ∀ s ∈ stmts', s ∈ stmts) (hc : ConsistentWrt stmts g) : ConsistentWrt stmts' g := by
  obtain ⟨R, I, hI, hs⟩ := hc
  exact ⟨R, I, ⟨hI.base, fun s hs' => hI.holds s (h s hs')⟩, hs⟩

/-- A graph that is consistent with the SKOS+XL data model is consistent with each part. -/
theorem consistentXL_consistent {g : Graph} (h : ConsistentXL g) : Consistent g :=
  consistent_mono_stmts (fun _ hs => List.mem_append_left _ hs) h

theorem consistentXL_xl {g : Graph} (h : ConsistentXL g) : ConsistentWrt xlStatements g :=
  consistent_mono_stmts (fun _ hs => List.mem_append_right _ hs) h

/-- The data model without the integrity conditions: "All other statements within the
    definition of the SKOS data model serve only to support logical inferences." -/
def definitionStatements : List Statement :=
  skosXLStatements.filter fun s => s.kind = .definition

/-- Entailment is monotone in the premise graph. -/
theorem entails_mono {stmts : List Statement} {g g' h : Graph} (hg : g ⊆ g')
    (he : EntailsWrt stmts g h) : EntailsWrt stmts g' h := by
  intro R I hI ⟨A, hA⟩
  exact he R I hI ⟨A, fun t ht => hA t (hg ht)⟩

/-- Entailment is reflexive on subgraphs. -/
theorem entails_of_subset {stmts : List Statement} {g h : Graph} (hh : h ⊆ g) :
    EntailsWrt stmts g h := by
  intro R I _ ⟨A, hA⟩
  exact ⟨A, fun t ht => hA t (hh ht)⟩

/-- An inconsistent graph entails everything. -/
theorem entails_of_inconsistent {stmts : List Statement} {g : Graph}
    (h : ¬ ConsistentWrt stmts g) (k : Graph) : EntailsWrt stmts g k := by
  intro R I hI hs
  exact absurd ⟨R, I, hI, hs⟩ h

/-! ## Stated consequences of the data model (notes of Sections 8 and 10) -/

/-- Section 8.4: "Note that because skos:related is a symmetric property, and
    skos:broaderTransitive and skos:narrowerTransitive are inverses, skos:related is therefore
    also disjoint with skos:narrowerTransitive." -/
theorem related_disjoint_narrowerTransitive {I : Interp Res} (h : DataModel I skosStatements)
    (x y : Res) :
    ¬ (I.ext (I.iV (.skos .related)) x y ∧ I.ext (I.iV (.skos .narrowerTransitive)) x y) := by
  rintro ⟨hr, hn⟩
  have hsym : I.inst (I.iV (.skos .related)) (I.iV (.owl .SymmetricProperty)) :=
    h.holds S23 (by unfold skosStatements; simp) (isInst (sk .related) (.owl .SymmetricProperty)) (by simp [S23])
  have hinv : I.ext (I.iV (.owl .inverseOf)) (I.iV (.skos .narrowerTransitive))
      (I.iV (.skos .broaderTransitive)) :=
    h.holds S26 (by unfold skosStatements; simp) (invOf (sk .narrowerTransitive) (sk .broaderTransitive)) (by simp [S26])
  have hdis : (Axiom.disjointProps (.skos .related) (.skos .broaderTransitive)).holds I :=
    h.holds S27 (by unfold skosStatements; simp) (.disjointProps (sk .related) (sk .broaderTransitive)) (by simp [S27])
  exact hdis y x ⟨h.base.symmetric _ hsym _ _ hr, (h.base.inverse _ _ hinv x y).1 hn⟩

/-- Section 10.4: "Note that because skos:exactMatch is a symmetric property, and
    skos:broadMatch and skos:narrowMatch are inverses, skos:exactMatch is therefore also
    disjoint with skos:narrowMatch." -/
theorem exactMatch_disjoint_narrowMatch {I : Interp Res} (h : DataModel I skosStatements)
    (x y : Res) :
    ¬ (I.ext (I.iV (.skos .exactMatch)) x y ∧ I.ext (I.iV (.skos .narrowMatch)) x y) := by
  rintro ⟨he, hn⟩
  have hsym : I.inst (I.iV (.skos .exactMatch)) (I.iV (.owl .SymmetricProperty)) :=
    h.holds S44 (by unfold skosStatements; simp) (isInst (sk .exactMatch) (.owl .SymmetricProperty)) (by simp [S44])
  have hinv : I.ext (I.iV (.owl .inverseOf)) (I.iV (.skos .narrowMatch))
      (I.iV (.skos .broadMatch)) :=
    h.holds S43 (by unfold skosStatements; simp) (invOf (sk .narrowMatch) (sk .broadMatch)) (by simp [S43])
  have hdis : (Axiom.disjointProps (.skos .exactMatch) (.skos .broadMatch)).holds I :=
    h.holds S46 (by unfold skosStatements; simp) (.disjointProps (sk .exactMatch) (sk .broadMatch)) (by simp [S46])
  exact hdis y x ⟨h.base.symmetric _ hsym _ _ he, (h.base.inverse _ _ hinv x y).1 hn⟩

end Owl2Verify.SemWeb.Full.Skos
