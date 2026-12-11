import Owl2Verify.SemWeb.Full.Skos.Semantics

/-!
  Owl2Verify.SemWeb.Full.Skos.Appendix
  Appendix A ("SKOS Properties and Classes", A.1 and A.2) and Appendix B.5 ("SKOS-XL Schema
  Overview") of the SKOS Reference, transcribed entry by entry with every field (URI,
  Definition, Label, Disjoint classes, Super-classes, Super-properties, Inverse of, Domain,
  Range, Other characteristics), and checked against the statements S1-S62 of the body:
  every fact an entry states is a statement of the data model, and every statement of a kind
  the tables have a field for is listed in the tables.
-/

namespace Owl2Verify.SemWeb.Full.Skos

/-- The "Range:" field: a class, or (skos:member) "union of skos:Concept and
    skos:Collection". -/
inductive ARange where
  | cls (c : Voc)
  | union (c d : Voc)
  deriving DecidableEq, Repr

/-- The "Super-classes:" field: a class, or (skosxl:Label) "restriction on skosxl:literalForm
    cardinality exactly 1". -/
inductive ASuper where
  | cls (c : Voc)
  | exactlyOne (p : Voc)
  deriving DecidableEq, Repr

/-- The "Other characteristics:" field. -/
inductive AChar where
  | Transitive | Symmetric | Functional
  deriving DecidableEq, Repr

def AChar.owl : AChar → Voc
  | .Transitive => .owl .TransitiveProperty
  | .Symmetric => .owl .SymmetricProperty
  | .Functional => .owl .FunctionalProperty

/-- One entry of the tables of Appendix A / B.5.  `sec` is the "Definition:" field (the section
    number for A, the B.n subsection number for B.5, with the section title). -/
structure AEntry where
  term : Voc
  uri : String
  sec : Nat
  secTitle : String
  label : String
  disjoint : List Voc := []
  superClasses : List ASuper := []
  superProps : List Voc := []
  inverse : List Voc := []
  domain : List Voc := []
  range : List ARange := []
  chars : List AChar := []
  deriving Repr

private abbrev k (v : SkosV) : Voc := .skos v
private abbrev x (v : XlV) : Voc := .xl v

/-- A.1 "Classes in the SKOS Data Model", in the order of the appendix. -/
def appendixA1 : List AEntry :=
  [{ term := k .Collection, uri := "http://www.w3.org/2004/02/skos/core#Collection", sec := 9,
     secTitle := "Concept Collections", label := "Collection",
     disjoint := [k .Concept, k .ConceptScheme] },
   { term := k .Concept, uri := "http://www.w3.org/2004/02/skos/core#Concept", sec := 3,
     secTitle := "The skos:Concept Class", label := "Concept",
     disjoint := [k .Collection, k .ConceptScheme] },
   { term := k .ConceptScheme, uri := "http://www.w3.org/2004/02/skos/core#ConceptScheme",
     sec := 4, secTitle := "Concept Schemes", label := "Concept Scheme",
     disjoint := [k .Collection, k .Concept] },
   { term := k .OrderedCollection,
     uri := "http://www.w3.org/2004/02/skos/core#OrderedCollection", sec := 9,
     secTitle := "Concept Collections", label := "Ordered Collection",
     superClasses := [.cls (k .Collection)] }]

/-- A.2 "Properties in the SKOS Data Model", in the order of the appendix (alphabetical). -/
def appendixA2 : List AEntry :=
  [{ term := k .altLabel, uri := "http://www.w3.org/2004/02/skos/core#altLabel", sec := 5,
     secTitle := "Lexical Labels", label := "alternative label",
     superProps := [.rdfs .label] },
   { term := k .broadMatch, uri := "http://www.w3.org/2004/02/skos/core#broadMatch", sec := 10,
     secTitle := "Mapping Properties", label := "has broader match",
     superProps := [k .broader, k .mappingRelation], inverse := [k .narrowMatch] },
   { term := k .broader, uri := "http://www.w3.org/2004/02/skos/core#broader", sec := 8,
     secTitle := "Semantic Relations", label := "has broader",
     superProps := [k .broaderTransitive], inverse := [k .narrower] },
   { term := k .broaderTransitive,
     uri := "http://www.w3.org/2004/02/skos/core#broaderTransitive", sec := 8,
     secTitle := "Semantic Relations", label := "has broader transitive",
     superProps := [k .semanticRelation], inverse := [k .narrowerTransitive],
     chars := [.Transitive] },
   { term := k .changeNote, uri := "http://www.w3.org/2004/02/skos/core#changeNote", sec := 7,
     secTitle := "Documentation Properties", label := "change note",
     superProps := [k .note] },
   { term := k .closeMatch, uri := "http://www.w3.org/2004/02/skos/core#closeMatch", sec := 10,
     secTitle := "Mapping Properties", label := "has close match",
     superProps := [k .mappingRelation], chars := [.Symmetric] },
   { term := k .definition, uri := "http://www.w3.org/2004/02/skos/core#definition", sec := 7,
     secTitle := "Documentation Properties", label := "definition",
     superProps := [k .note] },
   { term := k .editorialNote, uri := "http://www.w3.org/2004/02/skos/core#editorialNote",
     sec := 7, secTitle := "Documentation Properties", label := "editorial note",
     superProps := [k .note] },
   { term := k .exactMatch, uri := "http://www.w3.org/2004/02/skos/core#exactMatch", sec := 10,
     secTitle := "Mapping Properties", label := "has exact match",
     superProps := [k .closeMatch], chars := [.Transitive, .Symmetric] },
   { term := k .example, uri := "http://www.w3.org/2004/02/skos/core#example", sec := 7,
     secTitle := "Documentation Properties", label := "example",
     superProps := [k .note] },
   { term := k .hasTopConcept, uri := "http://www.w3.org/2004/02/skos/core#hasTopConcept",
     sec := 4, secTitle := "Concept Schemes", label := "label",
     domain := [k .ConceptScheme], range := [.cls (k .Concept)],
     inverse := [k .topConceptOf] },
   { term := k .hiddenLabel, uri := "http://www.w3.org/2004/02/skos/core#hiddenLabel", sec := 5,
     secTitle := "Lexical Labels", label := "hidden label",
     superProps := [.rdfs .label] },
   { term := k .historyNote, uri := "http://www.w3.org/2004/02/skos/core#historyNote", sec := 7,
     secTitle := "Documentation Properties", label := "history note",
     superProps := [k .note] },
   { term := k .inScheme, uri := "http://www.w3.org/2004/02/skos/core#inScheme", sec := 4,
     secTitle := "Concept Schemes", label := "is in scheme",
     range := [.cls (k .ConceptScheme)] },
   { term := k .mappingRelation,
     uri := "http://www.w3.org/2004/02/skos/core#mappingRelation", sec := 10,
     secTitle := "Mapping Properties", label := "is in mapping relation with",
     superProps := [k .semanticRelation] },
   { term := k .member, uri := "http://www.w3.org/2004/02/skos/core#member", sec := 9,
     secTitle := "Concept Collections", label := "has member",
     domain := [k .Collection], range := [.union (k .Concept) (k .Collection)] },
   { term := k .memberList, uri := "http://www.w3.org/2004/02/skos/core#memberList", sec := 9,
     secTitle := "Concept Collections", label := "has member list",
     domain := [k .OrderedCollection], range := [.cls (.rdf .List)],
     chars := [.Functional] },
   { term := k .narrowMatch, uri := "http://www.w3.org/2004/02/skos/core#narrowMatch",
     sec := 10, secTitle := "Mapping Properties", label := "has narrower match",
     superProps := [k .mappingRelation, k .narrower], inverse := [k .broadMatch] },
   { term := k .narrower, uri := "http://www.w3.org/2004/02/skos/core#narrower", sec := 8,
     secTitle := "Semantic Relations", label := "has narrower",
     superProps := [k .narrowerTransitive], inverse := [k .broader] },
   { term := k .narrowerTransitive,
     uri := "http://www.w3.org/2004/02/skos/core#narrowerTransitive", sec := 8,
     secTitle := "Semantic Relations", label := "has narrower transitive",
     superProps := [k .semanticRelation], inverse := [k .broaderTransitive],
     chars := [.Transitive] },
   { term := k .notation, uri := "http://www.w3.org/2004/02/skos/core#notation", sec := 6,
     secTitle := "Notations", label := "notation" },
   { term := k .note, uri := "http://www.w3.org/2004/02/skos/core#note", sec := 7,
     secTitle := "Documentation Properties", label := "note" },
   { term := k .prefLabel, uri := "http://www.w3.org/2004/02/skos/core#prefLabel", sec := 5,
     secTitle := "Lexical Labels", label := "preferred label",
     superProps := [.rdfs .label] },
   { term := k .related, uri := "http://www.w3.org/2004/02/skos/core#related", sec := 8,
     secTitle := "Semantic Relations", label := "has related",
     superProps := [k .semanticRelation], chars := [.Symmetric] },
   { term := k .relatedMatch, uri := "http://www.w3.org/2004/02/skos/core#relatedMatch",
     sec := 10, secTitle := "Mapping Properties", label := "has related match",
     superProps := [k .mappingRelation, k .related], chars := [.Symmetric] },
   { term := k .scopeNote, uri := "http://www.w3.org/2004/02/skos/core#scopeNote", sec := 7,
     secTitle := "Documentation Properties", label := "scope note",
     superProps := [k .note] },
   { term := k .semanticRelation,
     uri := "http://www.w3.org/2004/02/skos/core#semanticRelation", sec := 8,
     secTitle := "Semantic Relations", label := "is in semantic relation with",
     domain := [k .Concept], range := [.cls (k .Concept)] },
   { term := k .topConceptOf, uri := "http://www.w3.org/2004/02/skos/core#topConceptOf",
     sec := 4, secTitle := "Concept Schemes", label := "is top concept in scheme",
     superProps := [k .inScheme], inverse := [k .hasTopConcept] }]

/-- B.5.1 "Classes in the SKOS-XL Data Model" and B.5.2 "Properties in the SKOS-XL Data
    Model".  `sec` is the subsection number n of "Section B.n". -/
def appendixB5 : List AEntry :=
  [{ term := x .Label, uri := "http://www.w3.org/2008/05/skos-xl#Label", sec := 2,
     secTitle := "The skosxl:Label Class", label := "Label",
     superClasses := [.exactlyOne (x .literalForm)],
     disjoint := [k .Collection, k .Concept, k .ConceptScheme] },
   { term := x .altLabel, uri := "http://www.w3.org/2008/05/skos-xl#altLabel", sec := 3,
     secTitle := "Preferred, Alternate and Hidden skosxl:Labels", label := "alternative label",
     range := [.cls (x .Label)] },
   { term := x .hiddenLabel, uri := "http://www.w3.org/2008/05/skos-xl#hiddenLabel", sec := 3,
     secTitle := "Preferred, Alternate and Hidden skosxl:Labels", label := "hidden label",
     range := [.cls (x .Label)] },
   { term := x .labelRelation, uri := "http://www.w3.org/2008/05/skos-xl#labelRelation",
     sec := 4, secTitle := "Links Between skosxl:Labels", label := "label relation",
     domain := [x .Label], range := [.cls (x .Label)], chars := [.Symmetric] },
   { term := x .literalForm, uri := "http://www.w3.org/2008/05/skos-xl#literalForm", sec := 2,
     secTitle := "The skosxl:Label Class", label := "literal form",
     domain := [x .Label] },
   { term := x .prefLabel, uri := "http://www.w3.org/2008/05/skos-xl#prefLabel", sec := 3,
     secTitle := "Preferred, Alternate and Hidden skosxl:Labels", label := "preferred label",
     range := [.cls (x .Label)] }]

/-! ## Checks of the tables against the vocabulary and labels -/

/-- Appendix A lists each of the 32 SKOS URIs once; B.5 each of the 6 SKOS-XL URIs once. -/
theorem appendixA_terms :
    (appendixA1 ++ appendixA2).map AEntry.term = [k .Collection, k .Concept, k .ConceptScheme,
      k .OrderedCollection, k .altLabel, k .broadMatch, k .broader, k .broaderTransitive,
      k .changeNote, k .closeMatch, k .definition, k .editorialNote, k .exactMatch, k .example,
      k .hasTopConcept, k .hiddenLabel, k .historyNote, k .inScheme, k .mappingRelation,
      k .member, k .memberList, k .narrowMatch, k .narrower, k .narrowerTransitive, k .notation,
      k .note, k .prefLabel, k .related, k .relatedMatch, k .scopeNote, k .semanticRelation,
      k .topConceptOf] ∧
    (∀ v ∈ SkosV.all, Voc.skos v ∈ (appendixA1 ++ appendixA2).map AEntry.term) ∧
    (∀ v ∈ XlV.all, Voc.xl v ∈ appendixB5.map AEntry.term) := by decide

/-- Every "URI:" field is the namespace URI followed by the local name (Section 2, B.1). -/
theorem appendix_uris :
    ∀ e ∈ appendixA1 ++ appendixA2 ++ appendixB5, e.uri = e.term.uri := by decide +kernel

/-- The "Definition:" and "Label:" fields of an entry agree with Table 1 of Section 2
    (`SkosV.section`) and with `SkosV.appendixALabel` / `XlV.appendixBLabel`. -/
def AEntry.fieldsOk (e : AEntry) : Bool :=
  match e.term with
  | .skos v => e.sec == v.section && e.label == v.appendixALabel
  | .xl v => e.label == v.appendixBLabel
  | _ => false

/-- Every "Definition:" field of Appendix A names the section of Table 1 of Section 2, and the
    "Label:" fields are those recorded in `SkosV.appendixALabel` / `XlV.appendixBLabel`. -/
theorem appendix_sections_labels :
    ∀ e ∈ appendixA1 ++ appendixA2 ++ appendixB5, e.fieldsOk = true := by decide +kernel

/-! ## Checks of the tables against the statements S1-S62 -/

/-- The formal statements an entry makes, in the form of the body's statements.  "Inverse of"
    and "Disjoint classes" are symmetric, so each of them gives the statement in either
    direction (`invOf`/`disjC` with the arguments swapped is accepted below). -/
def AEntry.facts (e : AEntry) : List Axiom :=
  e.superClasses.map (fun s => match s with
    | .cls c => .triple e.term (.rdfs .subClassOf) c
    | .exactlyOne p => .exactlyOne e.term p) ++
  e.superProps.map (subProp e.term) ++
  e.domain.map (domOf e.term) ++
  e.range.map (fun r => match r with
    | .cls c => rngOf e.term c
    | .union c d => .rangeUnion e.term c d) ++
  e.chars.map (fun c => isInst e.term c.owl)

/-- The symmetric facts (inverse, disjoint classes) as pairs. -/
def AEntry.invPairs (e : AEntry) : List (Voc × Voc) := e.inverse.map (e.term, ·)
def AEntry.disjPairs (e : AEntry) : List (Voc × Voc) := e.disjoint.map (e.term, ·)

/-- A statement of the body is "of a kind the tables record": sub-class, sub-property,
    domain, range (class or union), inverse, class disjointness, transitive / symmetric /
    functional characteristic, and the cardinality restriction of S52.  Not recorded by the
    tables: instance-of owl:Class / owl:ObjectProperty / owl:DatatypeProperty /
    owl:AnnotationProperty, the plain-literal ranges (S12, S51), property disjointness (S13,
    S27, S46, S58), S14, S36 and the property chains S55-S57. -/
def Axiom.tabulated : Axiom → Bool
  | .triple _ (.rdfs .subClassOf) _ | .triple _ (.rdfs .subPropertyOf) _
  | .triple _ (.rdfs .domain) _ | .triple _ (.rdfs .range) _
  | .triple _ (.owl .inverseOf) _ | .triple _ (.owl .disjointWith) _ => true
  | .triple _ (.rdf .type) (.owl .TransitiveProperty)
  | .triple _ (.rdf .type) (.owl .SymmetricProperty)
  | .triple _ (.rdf .type) (.owl .FunctionalProperty) => true
  | .rangeUnion _ _ _ | .exactlyOne _ _ => true
  | _ => false

/-- The facts of a table, with the symmetric ones in both directions. -/
def tableFacts (es : List AEntry) : List Axiom :=
  es.flatMap AEntry.facts ++
  (es.flatMap AEntry.invPairs).map (fun pq => invOf pq.1 pq.2) ++
  (es.flatMap AEntry.disjPairs).map (fun pq => disjC pq.1 pq.2)

/-- Swap the arguments of a symmetric statement. -/
def Axiom.swapSym : Axiom → Axiom
  | .triple s (.owl .inverseOf) o => .triple o (.owl .inverseOf) s
  | .triple s (.owl .disjointWith) o => .triple o (.owl .disjointWith) s
  | a => a

/-- Appendix A is sound w.r.t. the body: every fact of an entry of A.1/A.2 is one of the
    statements S1-S46 (inverse and disjointness up to the order of the arguments). -/
theorem appendixA_sound :
    ∀ a ∈ tableFacts (appendixA1 ++ appendixA2),
      a ∈ axiomsOf skosStatements ∨ a.swapSym ∈ axiomsOf skosStatements := by
  decide +kernel

/-- Appendix A is complete w.r.t. the body: every statement of S1-S46 of a kind the table has a
    field for is recorded in A.1/A.2. -/
theorem appendixA_complete :
    ∀ a ∈ axiomsOf skosStatements, a.tabulated = true →
      a ∈ tableFacts (appendixA1 ++ appendixA2) := by
  decide +kernel

/-- B.5 is sound w.r.t. the XL data model S47-S62. -/
theorem appendixB5_sound :
    ∀ a ∈ tableFacts appendixB5,
      a ∈ axiomsOf xlStatements ∨ a.swapSym ∈ axiomsOf xlStatements := by
  decide +kernel

/-- B.5 is complete w.r.t. the XL data model S47-S62, for the kinds it has fields for. -/
theorem appendixB5_complete :
    ∀ a ∈ axiomsOf xlStatements, a.tabulated = true → a ∈ tableFacts appendixB5 := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Skos
