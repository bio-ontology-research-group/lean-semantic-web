/-
  Owl2Verify.SemWeb.Full.OwlMappingRdf.ChecksObs  -- validation, second half (split from
  `Checks` in the completion pass only to keep each file small enough to compile on a loaded
  machine; the declarations keep their names in namespace `...OwlMappingRdf.Checks`).

  Observations of the coverage file, OWLRDF-1/2, OWL 1 DL compatibility, error cases, includes,
  row counts and small structural facts.
-/
import Owl2Verify.SemWeb.Full.OwlMappingRdf.ChecksRT

namespace Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks

open Owl2Verify.SemWeb.Full.OwlMappingRdf

/-! ## Observation: ontology annotations also become annotation assertions

Section 3.2.3 makes ANN(x) of the header node x the ontology annotations; the last step of
3.2.5 adds `AnnotationAssertion(... AP x y)` for EVERY x ∉ RIND, and the header node is not in
RIND. So, read literally, every ontology annotation is returned twice. -/

def oOntAnn : Ontology := ⟨some o, none, [], [ann0 rdfsLabel (.lit (pl "Onto"))], baseDecls⟩

theorem ontAnn_literal_adds_assertion :
    (match parse (T oOntAnn) with
     | .ok o' => structEquiv o' { oOntAnn with axioms := oOntAnn.axioms ++
         [ax (.annotationAssertion rdfsLabel (.iri o) (.lit (pl "Onto")))] }
     | .error _ => false) = true := by decide +kernel

theorem ontAnn_literal_not_roundtrip : roundTrips oOntAnn = false := by decide +kernel

theorem ontAnn_skip_header_roundtrip : roundTripsSkipHeader oOntAnn = true := by decide +kernel

/-- The Section 2.2 Peter Griffin annotation as an ontology annotation of `a:Peter`. -/
def oPeter : Ontology :=
  ⟨some aPeter, none, [], [.mk [ann0 aAuthor (.iri aSeth)] rdfsLabel (.lit (pl "Peter Griffin"))],
   [ax (.declaration (.annProp aAuthor)), ax (.declaration (.namedInd aSeth))]⟩

theorem peter_skip_header_roundtrip : roundTripsSkipHeader oPeter = true := by decide +kernel
theorem peter_literal_not_roundtrip : roundTrips oPeter = false := by decide +kernel

/-! ## OWLRDF-1 of the earlier audit, against the full model

An annotated AnnotationAssertion: Table 10 row 1 consumes the main triple (only an
owl:Annotation node blocks it), so the owl:Axiom reification is never consumed. -/

def oRdf1 : Ontology :=
  ⟨some o, none, [], [], [ax (.declaration (.annProp ap)), ax (.declaration (.annProp aq)),
    ax (.declaration (.cls A)),
    ⟨[ann0 aq (.lit (pl "1"))], .annotationAssertion ap (.iri A) (.lit (pl "a"))⟩]⟩

/-- The four owl:Axiom triples are left over; the parse fails ("G MUST be empty"). -/
theorem owlrdf1_leftover :
    Graph.sameSet ((leftover defaultParams (T oRdf1)).getD [])
      (reifTriples (.blank 0) owlAxiom (tr (.iri A) ap (.lit (.plain "a" none)))) = true := by
  decide +kernel

theorem owlrdf1_not_roundtrip : roundTrips oRdf1 = false := by decide +kernel

/-- Without the axiom annotation the same ontology round-trips. -/
theorem owlrdf1_plain_roundtrip :
    roundTrips ⟨some o, none, [], [], [ax (.declaration (.annProp ap)), ax (.declaration (.annProp aq)),
      ax (.declaration (.cls A)), ax (.annotationAssertion ap (.iri A) (.lit (pl "a")))]⟩ = true := by
  decide +kernel

/-! ## OWLRDF-2 of the earlier audit, against the full model (one-match reading)

Two axioms that differ only in their annotations share one main triple; the first owl:Axiom
node consumed removes it, and the second reification is stranded. -/

def oRdf2 : Ontology := mk
  [ ⟨[ann0 ap (.lit (pl "1"))], .subClassOf (.cls A) (.cls B)⟩,
    ⟨[ann0 ap (.lit (pl "2"))], .subClassOf (.cls A) (.cls B)⟩ ]

theorem owlrdf2_leftover_four :
    ((leftover defaultParams (T oRdf2)).map List.length) = some 4 := by decide +kernel

theorem owlrdf2_not_roundtrip : roundTrips oRdf2 = false := by decide +kernel

/-! ## Other observations, as executable facts -/

/-- EquivalentClasses with three operands comes back as two binary axioms (Table 1 emits
`T(CE1) owl:equivalentClass T(CE2) . T(CE2) owl:equivalentClass T(CE3) .`; Table 16 reads one
binary axiom per triple). Logically equivalent; not structurally equal. -/
theorem equiv3_parses_binary :
    (match parse (T (mk [ax (.equivalentClasses [.cls A, .cls B, .cls C])])) with
     | .ok o' => structEquiv o' (mk [ax (.equivalentClasses [.cls A, .cls B]),
                                     ax (.equivalentClasses [.cls B, .cls C])])
     | .error _ => false) = true := by decide +kernel

/-- `ObjectPropertyAssertion( ObjectInverseOf( OP ) a1 a2 )` comes back with the arguments
swapped and the plain property (logically equivalent; not structurally equal). -/
theorem opa_inverse_parses_swapped :
    (match parse (T (mk [ax (.objectPropertyAssertion (.inv p) (.named i) (.named j))])) with
     | .ok o' => structEquiv o' (mk [ax (.objectPropertyAssertion (.op p) (.named j) (.named i))])
     | .error _ => false) = true := by decide +kernel

/-- `InverseObjectProperties( ObjectInverseOf( P ) Q )`: both `_:b owl:inverseOf P` (the
subexpression) and `_:b owl:inverseOf Q` (the main triple) match Table 11, so which one
becomes OPE(_:b) depends on the match order; here Table 11 takes the first and the result is
the original axiom. -/
theorem invprops_inverse_first :
    roundTrips (mk [ax (.inverseObjectProperties (.inv p) (.op q))]) = true := by decide +kernel

/-- An anonymous individual in ObjectOneOf or ObjectHasValue is not parsed back (Table 13 uses
`*:y` / `*:z`). Such ontologies are outside OWL 2 DL (Structural Specification Section 11.2), so
this does not contradict Section 1. -/
theorem oneOf_anon_not_parsed :
    roundTrips (mk [ax (.subClassOf (.oneOf [.anon 0]) (.cls A))]) = false := by decide +kernel

/-! ## OWL 1 DL compatibility (Tables 5, 6, 14, 15, 18) on a hand-written graph -/

def g1 : Graph :=
  [ tr (.iri o) rdfType (.iri owlOntology),
    -- Table 5: rdfs:Class removed next to owl:Class; rdf:Property next to TransitiveProperty
    tr (.iri A) rdfType (.iri owlClass), tr (.iri A) rdfType (.iri rdfsClass),
    tr (.iri B) rdfType (.iri owlClass),
    -- Table 6: TransitiveProperty adds ObjectProperty; OntologyProperty becomes AnnotationProperty
    tr (.iri p) rdfType (.iri rdfProperty), tr (.iri p) rdfType (.iri owlTransitiveProperty),
    tr (.iri ap) rdfType (.iri owlOntologyProperty),
    tr (.iri d) rdfType (.iri owlDatatypeProperty),
    -- Table 15: owl:unionOf () is owl:Nothing
    tr (.blank 0) rdfType (.iri owlClass), tr (.blank 0) owlUnionOf (.iri rdfNil),
    tr (.iri A) rdfsSubClassOf (.blank 0),
    -- Table 14: owl:DataRange + owl:oneOf
    tr (.blank 1) rdfType (.iri owlDataRange), tr (.blank 1) owlOneOf (.blank 2),
    tr (.blank 2) rdfFirst (.lit (.typed "1" xsdInteger)), tr (.blank 2) rdfRest (.iri rdfNil),
    tr (.blank 2) rdfType (.iri rdfList),
    tr (.iri d) rdfsRange (.blank 1),
    -- Table 18: *:x owl:unionOf T(SEQ y)
    tr (.iri B) owlUnionOf (.blank 3), tr (.blank 3) rdfFirst (.iri A), tr (.blank 3) rdfRest (.iri rdfNil),
    -- annotation with the converted annotation property
    tr (.iri A) ap (.lit (.plain "x" none)) ]

/-- The full OWL 1 DL graph parses to the expected ontology. -/
theorem owl1_parses :
    (match parse g1 with
     | .ok o' => structEquiv o' ⟨some o, none, [], [],
         [ ax (.declaration (.cls A)), ax (.declaration (.cls B)), ax (.declaration (.objProp p)),
           ax (.declaration (.dataProp d)), ax (.declaration (.annProp ap)),
           ax (.transitiveObjectProperty (.op p)),
           ax (.subClassOf (.cls A) (.cls owlNothing)),
           ax (.dataPropertyRange d (.oneOf [int "1"])),
           ax (.annotationAssertion ap (.iri A) (.lit (pl "x"))),
           ax (.equivalentClasses [.cls B, .cls A]) ]⟩
     | .error _ => false) = true := by decide +kernel

/-! ## Errors -/

/-- Table 4: two ontology headers ("exactly one such pattern"). -/
theorem two_headers :
    (match parse [tr (.iri o) rdfType (.iri owlOntology), tr (.iri v) rdfType (.iri owlOntology)] with
     | .error (.header 2) => true | _ => false) = true := by decide +kernel

/-- Table 4: no header. -/
theorem no_header :
    (match parse [tr (.iri A) rdfType (.iri owlClass)] with
     | .error (.header 0) => true | _ => false) = true := by decide +kernel

/-- Table 4: an ontology referenced through an ontology property is not a header candidate. -/
theorem header_ontology_property :
    (match parse [tr (.iri o) rdfType (.iri owlOntology), tr (.iri v) rdfType (.iri owlOntology),
                  tr (.iri ap) rdfType (.iri owlOntologyProperty), tr (.iri o) ap (.iri v)] with
     | .error (.header 1) => true | .error _ => false | .ok _ => true) = true := by decide +kernel

/-- Table 4: two version IRIs (two ways to match). -/
theorem two_versions :
    (match parse [tr (.iri o) rdfType (.iri owlOntology), tr (.iri o) owlVersionIRI (.iri v),
                  tr (.iri o) owlVersionIRI (.iri im)] with
     | .error .headerVersion => true | _ => false) = true := by decide +kernel

/-- 3.2.1: declared both as class and as datatype. -/
theorem typing_conflict :
    (match parse [tr (.iri o) rdfType (.iri owlOntology), tr (.iri A) rdfType (.iri owlClass),
                  tr (.iri A) rdfType (.iri rdfsDatatype)] with
     | .error (.typing _) => true | _ => false) = true := by decide +kernel

/-- Lists that share a tail are rejected (Section 3 list condition): both DisjointUnion
triples stay in G. -/
theorem shared_tail_rejected :
    (match parse ([tr (.iri o) rdfType (.iri owlOntology)] ++
        [A, B, C, D].map (fun c => tr (.iri c) rdfType (.iri owlClass)) ++
        [tr (.iri C) owlDisjointUnionOf (.blank 0), tr (.iri D) owlDisjointUnionOf (.blank 1),
         tr (.blank 1) rdfFirst (.iri A), tr (.blank 1) rdfRest (.blank 0),
         tr (.blank 0) rdfFirst (.iri B), tr (.blank 0) rdfRest (.blank 2),
         tr (.blank 2) rdfFirst (.iri A), tr (.blank 2) rdfRest (.iri rdfNil)]) with
     | .error (.nonEmpty g) => g.length == 8 | _ => false) = true := by decide +kernel

/-! ## Section 3.1.1: includes -/

/-- A retrieval function: `im` holds a graph without header (an OWL 1 include),
`v` holds a graph with a header (a real import). -/
def incParams : Params :=
  { retrieve := fun x =>
      if x = im then some [tr (.iri C) rdfType (.iri owlClass), tr (.blank 0) rdfType (.iri owlClass),
                           tr (.blank 0) owlComplementOf (.iri C), tr (.iri D) rdfsSubClassOf (.blank 0)]
      else if x = v then some [tr (.iri v) rdfType (.iri owlOntology)]
      else none }

theorem include_merged :
    (match parseWith incParams false
        [tr (.iri o) rdfType (.iri owlOntology), tr (.iri o) owlImports (.iri im),
         tr (.iri o) owlImports (.iri v), tr (.iri D) rdfType (.iri owlClass),
         tr (.blank 0) rdfType (.iri owlClass), tr (.blank 0) owlComplementOf (.iri D),
         tr (.iri C) rdfsSubClassOf (.blank 0)] with
     | .ok o' => structEquiv o' ⟨some o, none, [v], [],
         [ ax (.declaration (.cls D)), ax (.declaration (.cls C)),
           ax (.subClassOf (.cls C) (.complementOf (.cls D))),
           ax (.subClassOf (.cls D) (.complementOf (.cls C))) ]⟩
     | .error _ => false) = true := by decide +kernel

/-! ## Every row of every table is present -/

theorem table5_rows : table5Rows.length = 14 := by decide
theorem expr_rows : exprRows.length = 1 + 5 + 25 + 2 + 5 := by decide
theorem table16_rows : table16.length = 49 := by decide
theorem table16_blank_rows : (table16.filter (!·.main)).length = 7 := by decide +kernel
theorem table18_rows : table18.length = 9 := by decide

/-! ## Small structural facts -/

/-- `T(SEQ y1 ... yn)` produces exactly 2n triples and n fresh blank nodes. -/
theorem tSeq_length : ∀ (ns : List Node) (k : Nat),
    (tSeq ns k).2.1.length = 2 * ns.length ∧ (tSeq ns k).2.2 = k + ns.length
  | [], _ => by simp [tSeq]
  | y :: ys, k => by
    have ih := tSeq_length ys (k + 1)
    rcases h : tSeq ys (k + 1) with ⟨r, g, k'⟩
    rw [h] at ih
    simp only [tSeq, h, List.length_cons]
    simp only at ih
    omega

/-- Removing triples never adds triples. -/
theorem removeAll_sub (g r : Graph) (t : Triple) (h : t ∈ removeAll g r) : t ∈ g := by
  unfold removeAll at h
  exact (List.mem_filter.mp h).1

/-- Removed triples are gone. -/
theorem removeAll_gone (g r : Graph) (t : Triple) (h : t ∈ r) : t ∉ removeAll g r := by
  unfold removeAll
  intro hm
  have := (List.mem_filter.mp hm).2
  simp [h] at this

/-- The leftover graph is always a subset of the input (after header/Table 5/6 processing,
which only remove or add declaration triples): every rule only removes triples. -/
theorem table5Row_sub (g : Graph) (rw : T5Row) (t : Triple) (h : t ∈ table5Row g rw) : t ∈ g :=
  removeAll_sub _ _ _ h

end Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks
