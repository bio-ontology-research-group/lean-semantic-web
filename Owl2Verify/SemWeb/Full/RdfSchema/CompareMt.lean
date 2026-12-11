import Owl2Verify.SemWeb.Full.RdfSchema.Compare

/-! Owl2Verify.SemWeb.Full.RdfSchema.CompareMt: part of the comparisons, see `Compare.lean`. -/

namespace Owl2Verify.SemWeb.Full.RdfSchema

/-- All 46 finite axiomatic triples (8 RDF, 38 RDFS) are literally in the namespace documents,
    and are literally stated in the prose and tables of RDF Schema 1.1. -/
theorem mt_axioms_in_docs :
    missing (mtRdfAx ++ mtRdfsAx ++ mtDatatypeCond) docAll = [] ∧
    missing (mtRdfAx ++ mtRdfsAx) (specAll 0) = [] := by
  decide +kernel

/-- What the axiomatic triples (with `rdf:_1`, `rdf:_2`) add to the prose: the `rdfs:domain` and
    `rdfs:range` `rdfs:Resource` of each `rdf:_n`, which RDF Schema 1.1 does not state. -/
theorem mt_cmp_extra :
    missing (mtAxioms 2) clSpec =
      [tp (S.cmp 1) S.domain S.Resource, tp (S.cmp 1) S.range S.Resource,
       tp (S.cmp 2) S.domain S.Resource, tp (S.cmp 2) S.range S.Resource] ∧
    missing (mtAxioms 0) clSpec = [] := by
  decide +kernel

/-- The namespace documents say more than the axiomatic triples entail: the datatype rows for
    `rdf:HTML`, `rdf:XMLLiteral` (D = {rdf:langString, xsd:string} does not include them) and
    the five extra terms. -/
theorem doc_vs_mt_closure :
    missing docStruct clAx =
      [tp S.HTML S.type S.Datatype, tp S.HTML S.subClassOf S.Literal,
       tp S.PlainLiteral S.type S.Datatype, tp S.PlainLiteral S.subClassOf S.Literal,
       tp S.XMLLiteral S.type S.Datatype, tp S.XMLLiteral S.subClassOf S.Literal,
       tp S.JSON S.type S.Datatype, tp S.JSON S.subClassOf S.Literal,
       tp S.CompoundLiteral S.type S.Class, tp S.CompoundLiteral S.subClassOf S.Resource,
       tp S.language S.type S.Property, tp S.language S.domain S.CompoundLiteral,
       tp S.direction S.type S.Property, tp S.direction S.domain S.CompoundLiteral] := by
  decide +kernel

/-- The prose and tables say more than the axiomatic triples entail: the rows about
    `rdf:HTML` and `rdf:XMLLiteral`. -/
theorem spec_vs_mt_closure :
    missing (specAll 0) clAx =
      [tp S.HTML S.type S.Datatype, tp S.HTML S.subClassOf S.Literal,
       tp S.XMLLiteral S.type S.Datatype, tp S.XMLLiteral S.subClassOf S.Literal,
       tp S.HTML S.type S.Class, tp S.XMLLiteral S.type S.Class] := by
  decide +kernel

/-- RDF 1.1 Semantics, Section 9 "Some rdfs-valid triples" (23 rows): all follow from the
    axioms by the rules, except `rdf:XMLLiteral rdf:type rdfs:Class` and
    `rdf:HTML rdf:type rdfs:Class`; all 23 follow from the prose and from the namespace
    documents. -/
theorem mt_valid_vs :
    missing mtValid clAx = [tp S.XMLLiteral S.type S.Class, tp S.HTML S.type S.Class] ∧
    missing mtValid clSpec = [] ∧ missing mtValid clDoc = [] := by
  decide +kernel

/-- Table 6.1 has the 14 classes of that RDF Semantics list, plus `rdf:langString`; the 9
    properties of the list are rows of Table 6.2. -/
theorem mt_valid_vs_tables :
    missing tab61Triples mtValid = [tp S.langString S.type S.Class] ∧
    missing mtValid (tab61Triples ++ tab62Triples) = [] := by
  decide +kernel

/-- The three graphs are well typed in the sense of `wellTyped`. -/
theorem wellTyped_all : wellTyped docStruct clDoc = true ∧ wellTyped (specAll 2) clSpec = true ∧
    wellTyped (mtAxioms 2) clAx = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.RdfSchema
