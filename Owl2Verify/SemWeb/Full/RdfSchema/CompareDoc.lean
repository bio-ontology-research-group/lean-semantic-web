import Owl2Verify.SemWeb.Full.RdfSchema.Compare

/-! Owl2Verify.SemWeb.Full.RdfSchema.CompareDoc: part of the comparisons, see `Compare.lean`. -/

namespace Owl2Verify.SemWeb.Full.RdfSchema

/-- The three datatype rows of Table 6.1 are consequences of the prose. -/
theorem tab61_in_prose_closure : missing tab61Triples (closure 3 (specGraph 2)) = [] := by
  decide +kernel

/-- Explicit statements: what the prose and tables state that the namespace documents do not
    state literally (the three `type Class` rows of Table 6.1), and what the namespace
    documents state on the five schema predicates that the prose does not state literally
    (15 triples: five `rdfs:subClassOf rdfs:Resource` covered by the general sentence of
    Section 2.1, and ten about terms that are not in RDF Schema 1.1). -/
theorem spec_vs_doc_explicit :
    missing (specAll 0) docAll =
      [tp S.langString S.type S.Class, tp S.HTML S.type S.Class, tp S.XMLLiteral S.type S.Class] ∧
    missing docStruct (specAll 0) =
      [tp S.Class S.subClassOf S.Resource, tp S.Container S.subClassOf S.Resource,
       tp S.PlainLiteral S.type S.Datatype, tp S.PlainLiteral S.subClassOf S.Literal,
       tp S.Property S.subClassOf S.Resource, tp S.Statement S.subClassOf S.Resource,
       tp S.RList S.subClassOf S.Resource, tp S.JSON S.type S.Datatype,
       tp S.JSON S.subClassOf S.Literal, tp S.CompoundLiteral S.type S.Class,
       tp S.CompoundLiteral S.subClassOf S.Resource, tp S.language S.type S.Property,
       tp S.language S.domain S.CompoundLiteral, tp S.direction S.type S.Property,
       tp S.direction S.domain S.CompoundLiteral] := by
  decide +kernel

/-- Up to RDFS inference, everything the prose and tables say (without `rdf:_n`) is in the
    namespace documents. -/
theorem spec_in_doc_closure : missing (specAll 0) clDoc = [] := by decide +kernel

/-- The namespace documents do not mention the infinite family `rdf:_n`: the four triples
    that the prose gives for `rdf:_1`, `rdf:_2` are not derivable from them. -/
theorem cmp_not_in_doc :
    missing (specCmpStmt 1 ++ specCmpStmt 2) clDoc = specCmpStmt 1 ++ specCmpStmt 2 := by
  decide +kernel

/-- Up to RDFS inference, the namespace documents add to the prose exactly the five terms
    `rdf:PlainLiteral`, `rdf:JSON`, `rdf:CompoundLiteral`, `rdf:language`, `rdf:direction`
    (RDF 1.1 Concepts / JSON-LD 1.1 vocabulary, not in RDF Schema 1.1). -/
theorem doc_vs_spec_closure :
    missing docStruct clSpec =
      [tp S.PlainLiteral S.type S.Datatype, tp S.PlainLiteral S.subClassOf S.Literal,
       tp S.JSON S.type S.Datatype, tp S.JSON S.subClassOf S.Literal,
       tp S.CompoundLiteral S.type S.Class, tp S.CompoundLiteral S.subClassOf S.Resource,
       tp S.language S.type S.Property, tp S.language S.domain S.CompoundLiteral,
       tp S.direction S.type S.Property, tp S.direction S.domain S.CompoundLiteral] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.RdfSchema
