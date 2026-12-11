/-
  Owl2Verify.SemWeb.Full.OwlMappingRdf.ChecksRT  -- validation, round trips (split from
  `Checks` in the completion pass only to keep each file small enough to compile on a loaded
  machine; the declarations keep their names in namespace `...OwlMappingRdf.Checks`).
-/
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks

namespace Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks

open Owl2Verify.SemWeb.Full.OwlMappingRdf

/-- Data ranges and data class expressions: every DR row and data CE row of Table 1. -/
def oData : Ontology := mk
  [ ax (.subClassOf (.dataSome [d] (.datatype xsdInteger))
        (.dataAll [d, e] (.intersectionOf [.datatype xsdInteger, .complementOf (.datatype xsdString)]))),
    ax (.subClassOf (.dataHasValue d (int "5")) (.dataMinQ 1 d (.oneOf [pl "a", ⟨"b@en", rdfPlainLiteral⟩]))),
    ax (.subClassOf (.dataMin 1 e)
        (.dataMaxQ 2 e (.restriction xsdInteger [(xsdMinInclusive, int "0"), (xsdMaxInclusive, int "9")]))),
    ax (.subClassOf (.dataMax 3 d) (.dataExactQ 1 e (.unionOf [.datatype xsdString, .datatype xsdInteger]))),
    ax (.subClassOf (.dataExact 2 d) (.dataSome [d, e] (.datatype xsdInteger))),
    ax (.subClassOf (.dataAll [e] (.datatype dt)) (.cls A)),
    ax (.datatypeDefinition dt (.restriction xsdInteger [(xsdMinInclusive, int "1")])) ]

theorem oData_roundtrip : roundTrips oData = true := by decide +kernel

/-- Class and property axioms: every class-axiom and property-axiom row of Table 1. -/
def oProps : Ontology := mk
  [ ax (.equivalentClasses [.cls A, .objSome (.op p) (.cls B)]),
    ax (.disjointClasses [.cls A, .cls B]),
    ax (.disjointClasses [.cls A, .cls B, .cls C]),
    ax (.disjointUnion A [.cls B, .cls C]),
    ax (.subObjectPropertyOf (.ope (.op p)) (.op q)),
    ax (.subObjectPropertyOf (.chain [.op p, .inv q]) (.op r)),
    ax (.equivalentObjectProperties [.op p, .op q]),
    ax (.disjointObjectProperties [.op p, .op r]),
    ax (.disjointObjectProperties [.op p, .op q, .op r]),
    ax (.objectPropertyDomain (.op p) (.cls A)),
    ax (.objectPropertyRange (.inv p) (.cls B)),
    ax (.inverseObjectProperties (.op p) (.op q)),
    ax (.functionalObjectProperty (.op p)),
    ax (.inverseFunctionalObjectProperty (.op q)),
    ax (.reflexiveObjectProperty (.op r)),
    ax (.irreflexiveObjectProperty (.op p)),
    ax (.symmetricObjectProperty (.op q)),
    ax (.asymmetricObjectProperty (.op r)),
    ax (.transitiveObjectProperty (.op p)),
    ax (.subDataPropertyOf d e),
    ax (.equivalentDataProperties [d, e]),
    ax (.disjointDataProperties [d, e]),
    ax (.dataPropertyDomain d (.cls A)),
    ax (.dataPropertyRange d (.datatype xsdInteger)),
    ax (.functionalDataProperty e),
    ax (.hasKey (.cls A) [.op p, .inv q] [d]) ]

theorem oProps_roundtrip : roundTrips oProps = true := by decide +kernel

/-- Assertions and annotation axioms: every assertion and annotation-axiom row of Table 1,
with an anonymous individual `_:0`. -/
def oAssert : Ontology := mk
  [ ax (.sameIndividual [.named i, .named j]),
    ax (.differentIndividuals [.named i, .named k]),
    ax (.differentIndividuals [.named i, .named j, .named k]),
    ax (.classAssertion (.cls A) (.named i)),
    ax (.classAssertion (.objSome (.op p) (.cls B)) (.anon 0)),
    ax (.objectPropertyAssertion (.op p) (.named i) (.anon 0)),
    ax (.negativeObjectPropertyAssertion (.op p) (.named i) (.named k)),
    ax (.dataPropertyAssertion d (.named i) (int "5")),
    ax (.dataPropertyAssertion e (.anon 0) (pl "x")),
    ax (.negativeDataPropertyAssertion d (.named j) (int "6")),
    ax (.annotationAssertion ap (.iri i) (.lit (pl "x"))),
    ax (.annotationAssertion ap (.anon 0) (.iri A)),
    ax (.subAnnotationPropertyOf ap aq),
    ax (.annotationPropertyDomain ap A),
    ax (.annotationPropertyRange ap B) ]

theorem oAssert_roundtrip : roundTrips oAssert = true := by decide +kernel

/-- Annotated axioms of every shape: one main triple (2.3.1, including declarations and the
four axiom types missing from the 2.3.1 list), main + side triples (DisjointUnion, chain,
HasKey), split axioms (2.3.2), blank-node axioms (2.3.3), and nested annotations. -/
def a1 : Annotation := ann0 ap (.lit (pl "c"))
def a2 : Annotation := .mk [ann0 aq (.lit (pl "n"))] ap (.lit (pl "c2"))

def oAnn : Ontology := mk
  [ ⟨[a1], .declaration (.cls E)⟩,
    ⟨[a1, a2], .subClassOf (.cls A) (.objSome (.op p) (.cls B))⟩,
    ⟨[a1], .disjointUnion D [.cls B, .cls C]⟩,
    ⟨[a2], .subObjectPropertyOf (.chain [.op p, .op q]) (.op r)⟩,
    ⟨[a1], .hasKey (.cls A) [.op p] [d]⟩,
    ⟨[a1], .equivalentClasses [.cls A, .cls B]⟩,
    ⟨[a2], .sameIndividual [.named i, .named j]⟩,
    ⟨[a1], .negativeObjectPropertyAssertion (.op p) (.named i) (.named k)⟩,
    ⟨[a1], .negativeDataPropertyAssertion d (.named i) (int "3")⟩,
    ⟨[a2], .disjointClasses [.cls A, .cls B, .cls C]⟩,
    ⟨[a1], .disjointObjectProperties [.op p, .op q, .op r]⟩,
    ⟨[a1], .differentIndividuals [.named i, .named j, .named k]⟩,
    ⟨[a1], .classAssertion (.cls A) (.named i)⟩,
    ⟨[a1], .dataPropertyAssertion d (.named i) (int "5")⟩,
    ⟨[a1], .inverseObjectProperties (.op p) (.op q)⟩,
    ⟨[a1], .subAnnotationPropertyOf ap aq⟩,
    ⟨[a1], .annotationPropertyDomain ap A⟩,
    ⟨[a1], .annotationPropertyRange aq B⟩,
    ⟨[a1], .datatypeDefinition dt (.datatype xsdInteger)⟩ ]

theorem oAnn_roundtrip : roundTrips oAnn = true := by decide +kernel

/-- An ontology without ontology IRI (second `Ontology(...)` row of Table 1; Table 4 row 2). -/
def oAnon : Ontology := ⟨none, none, [im], [], baseDecls ++ [ax (.subClassOf (.cls A) (.cls B))]⟩

theorem oAnon_roundtrip : roundTrips oAnon = true := by decide +kernel

/-- Version IRI and imports (Table 4 row 1 with `owl:versionIRI` and `owl:imports`). -/
def oHeader : Ontology := ⟨some o, some v, [im], [], baseDecls⟩

theorem oHeader_roundtrip : roundTrips oHeader = true := by decide +kernel

end Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks
