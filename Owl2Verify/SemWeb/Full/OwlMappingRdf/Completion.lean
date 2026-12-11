/-
  Owl2Verify.SemWeb.Full.OwlMappingRdf.Completion  -- part 6 of 6 (completion pass, Dec 2026).

  Checks for what the completion pass added:
  * NN_INT(n) with the value mapping of the OWL 2 datatype map (XSD 1.1 Part 2 and Structural
    Specification 4.1), on the XSD document's own examples and on parsed restrictions;
  * the literal transcription of the Section 3 list condition (`matchSeqLit`) on shared tails,
    crossing lists, cycles, and its agreement with the fast check `matchSeq`;
  * Table 5 applied in sequence vs. all at once (`table5`, `table5Simul`);
  * the order-free reading `ParseRel` of Section 3: every round trip of `Checks` is a statement
    about it (`roundTrips_sound`), and for `InverseObjectProperties( ObjectInverseOf( P ) Q )`
    the text allows two structurally different results (NORDF-17 / Observation 6);
  * structural equivalence: set-valued arguments as sets, ordered ones as lists, anonymous
    individuals by node ID (Structural Specification 3 and 5.6.2);
  * "RDF syntax ontology document" (Section 3).

  All computations are closed by `decide +kernel` or `rfl`.
-/
import Owl2Verify.SemWeb.Full.OwlMappingRdf.ChecksObs
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Order

namespace Owl2Verify.SemWeb.Full.OwlMappingRdf.Completion

open Owl2Verify.SemWeb.Full.OwlMappingRdf
open Owl2Verify.SemWeb.Full.OwlMappingRdf.Checks

/-! ## NN_INT(n): value mapping (expected values from XSD 1.1 Part 2 and OWL 2 Structural
Specification 4.1) -/

/-- XSD 3.4.13.1 integer examples: "-1, 0, 12678967543233, +100000"; NN_INT keeps the
nonnegative ones. -/
theorem nnint_integer_examples :
    xsdNNInt (.typed "-1" xsdInteger) = none ∧
    xsdNNInt (.typed "0" xsdInteger) = some 0 ∧
    xsdNNInt (.typed "12678967543233" xsdInteger) = some 12678967543233 ∧
    xsdNNInt (.typed "+100000" xsdInteger) = some 100000 := by decide +kernel

/-- XSD 3.4.20.1 nonNegativeInteger: "If the sign is present, it must be "+" except for lexical
forms denoting zero, which may be preceded by a positive ('+') or a negative ('-') sign";
examples "1, 0, 12678967543233, +100000". Leading zeros are allowed (only the canonical form
forbids them). -/
theorem nnint_nonNegativeInteger :
    xsdNNInt (.typed "1" xsdNonNegativeInteger) = some 1 ∧
    xsdNNInt (.typed "+100000" xsdNonNegativeInteger) = some 100000 ∧
    xsdNNInt (.typed "-0" xsdNonNegativeInteger) = some 0 ∧
    xsdNNInt (.typed "-1" xsdNonNegativeInteger) = none ∧
    xsdNNInt (.typed "01" xsdNonNegativeInteger) = some 1 ∧
    xsdNNInt (.typed "" xsdNonNegativeInteger) = none ∧
    xsdNNInt (.typed "1 " xsdNonNegativeInteger) = none := by decide +kernel

/-- Bounds of the derived datatypes (XSD 3.4.14-3.4.25: byte 127, unsignedByte 255,
positiveInteger minInclusive 1, long maxInclusive 9223372036854775807). -/
theorem nnint_bounds :
    xsdNNInt (.typed "127" xsdByte) = some 127 ∧
    xsdNNInt (.typed "128" xsdByte) = none ∧
    xsdNNInt (.typed "255" xsdUnsignedByte) = some 255 ∧
    xsdNNInt (.typed "256" xsdUnsignedByte) = none ∧
    xsdNNInt (.typed "0" xsdPositiveInteger) = none ∧
    xsdNNInt (.typed "3" xsdPositiveInteger) = some 3 ∧
    xsdNNInt (.typed "9223372036854775807" xsdLong) = some 9223372036854775807 ∧
    xsdNNInt (.typed "9223372036854775808" xsdLong) = none ∧
    xsdNNInt (.typed "-0" xsdNonPositiveInteger) = some 0 ∧
    xsdNNInt (.typed "-5" xsdNegativeInteger) = none := by decide +kernel

/-- xsd:decimal (XSD E.1 decimalLexicalRep): values that are integers count, others not;
"1." and ".0" are numerals, "." is not. -/
theorem nnint_decimal :
    xsdNNInt (.typed "2.0" xsdDecimal) = some 2 ∧
    xsdNNInt (.typed "2.5" xsdDecimal) = none ∧
    xsdNNInt (.typed "1." xsdDecimal) = some 1 ∧
    xsdNNInt (.typed ".0" xsdDecimal) = some 0 ∧
    xsdNNInt (.typed "." xsdDecimal) = none ∧
    xsdNNInt (.typed "-0.00" xsdDecimal) = some 0 ∧
    xsdNNInt (.typed "+7" xsdDecimal) = some 7 := by decide +kernel

/-- owl:rational (Structural Specification 4.1): "numerator '/' denominator", denominator "a
positive, nonzero integer ... not containing the plus sign". owl:real has no lexical forms;
xsd:double values are not in owl:real (4.2). Plain literals are strings. -/
theorem nnint_rational_and_others :
    xsdNNInt (.typed "4/2" owlRational) = some 2 ∧
    xsdNNInt (.typed "1/3" owlRational) = none ∧
    xsdNNInt (.typed "4/+2" owlRational) = none ∧
    xsdNNInt (.typed "4/0" owlRational) = none ∧
    xsdNNInt (.typed "-4/2" owlRational) = none ∧
    xsdNNInt (.typed "0/5" owlRational) = some 0 ∧
    xsdNNInt (.typed "1" owlReal) = none ∧
    xsdNNInt (.typed "2" xsdDouble) = none ∧
    xsdNNInt (.plain "2" none) = none := by decide +kernel

/-- Cardinality restrictions written with non-canonical literals (the inputs of the review's
NORDF-24 test file: `"01"^^xsd:nonNegativeInteger`, `"1"^^xsd:integer`, plus `"4/2"^^owl:rational`)
are parsed by value. -/
def gCard : Graph :=
  [ tr (.iri o) rdfType (.iri owlOntology),
    tr (.iri A) rdfType (.iri owlClass), tr (.iri p) rdfType (.iri owlObjectProperty),
    tr (.iri A) rdfsSubClassOf (.blank 0),
    tr (.blank 0) rdfType (.iri owlRestriction), tr (.blank 0) owlOnProperty (.iri p),
    tr (.blank 0) owlMaxCardinality (.lit (.typed "01" xsdNonNegativeInteger)),
    tr (.iri A) rdfsSubClassOf (.blank 1),
    tr (.blank 1) rdfType (.iri owlRestriction), tr (.blank 1) owlOnProperty (.iri p),
    tr (.blank 1) owlMinCardinality (.lit (.typed "1" xsdInteger)),
    tr (.iri A) rdfsSubClassOf (.blank 2),
    tr (.blank 2) rdfType (.iri owlRestriction), tr (.blank 2) owlOnProperty (.iri p),
    tr (.blank 2) owlCardinality (.lit (.typed "4/2" owlRational)) ]

theorem card_by_value :
    (match parse gCard with
     | .ok o' => structEquiv o' ⟨some o, none, [], [],
         [ ax (.declaration (.cls A)), ax (.declaration (.objProp p)),
           ax (.subClassOf (.cls A) (.objMax 1 (.op p))),
           ax (.subClassOf (.cls A) (.objMin 1 (.op p))),
           ax (.subClassOf (.cls A) (.objExact 2 (.op p))) ]⟩
     | .error _ => false) = true := by decide +kernel

/-! ## The Section 3 list condition, literally (`matchSeqLit`) -/

/-- A well-formed list `( A B )` at `_:0`. -/
def gList : Graph :=
  [ tr (.blank 0) rdfFirst (.iri A), tr (.blank 0) rdfRest (.blank 1),
    tr (.blank 1) rdfFirst (.iri B), tr (.blank 1) rdfRest (.iri rdfNil) ]

theorem list_ok_both :
    matchSeqLit gList (.blank 0) = some ([.iri A, .iri B], gList) ∧
    matchSeq gList (.blank 0) = some ([.iri A, .iri B], gList) := by decide +kernel

/-- The empty list `rdf:nil` (Table 3, row SEQ). -/
theorem list_nil_both :
    matchSeqLit gList (.iri rdfNil) = some ([], []) ∧ matchSeq gList (.iri rdfNil) = some ([], []) := by
  decide +kernel

/-- Two lists that share a tail, `( A C )` at `_:1` and `( B C )` at `_:3`: two different
maximal instances share the cell `_:0`, so neither list matches ("lists that share tails"). -/
def gShared : Graph :=
  [ tr (.blank 1) rdfFirst (.iri A), tr (.blank 1) rdfRest (.blank 0),
    tr (.blank 3) rdfFirst (.iri B), tr (.blank 3) rdfRest (.blank 0),
    tr (.blank 0) rdfFirst (.iri C), tr (.blank 0) rdfRest (.iri rdfNil) ]

theorem shared_tail_both :
    matchSeqLit gShared (.blank 1) = none ∧ matchSeqLit gShared (.blank 3) = none ∧
    matchSeq gShared (.blank 1) = none ∧ matchSeq gShared (.blank 3) = none := by decide +kernel

/-- Crossing lists: the cell `_:1` has two `rdf:rest` triples, so two instances start at `_:1`. -/
def gCross : Graph :=
  [ tr (.blank 1) rdfFirst (.iri A), tr (.blank 1) rdfRest (.blank 2), tr (.blank 1) rdfRest (.blank 3),
    tr (.blank 2) rdfFirst (.iri B), tr (.blank 2) rdfRest (.iri rdfNil),
    tr (.blank 3) rdfFirst (.iri C), tr (.blank 3) rdfRest (.iri rdfNil) ]

theorem crossing_both : matchSeqLit gCross (.blank 1) = none ∧ matchSeq gCross (.blank 1) = none := by
  decide +kernel

/-- A cycle `_:1 → _:2 → _:1`: no instance (the cells must be pairwise different and the list
must end in rdf:nil). -/
def gCycle : Graph :=
  [ tr (.blank 1) rdfFirst (.iri A), tr (.blank 1) rdfRest (.blank 2),
    tr (.blank 2) rdfFirst (.iri B), tr (.blank 2) rdfRest (.blank 1) ]

theorem cycle_both : matchSeqLit gCycle (.blank 1) = none ∧ matchSeq gCycle (.blank 1) = none := by
  decide +kernel

/-- A cell with two `rdf:first` triples: two instances with the same main node. -/
def gTwoFirst : Graph :=
  [ tr (.blank 0) rdfFirst (.iri A), tr (.blank 0) rdfFirst (.iri B), tr (.blank 0) rdfRest (.iri rdfNil) ]

theorem two_first_both : matchSeqLit gTwoFirst (.blank 0) = none ∧ matchSeq gTwoFirst (.blank 0) = none := by
  decide +kernel

/-- Where the two transcriptions differ: a list used from the middle (the graph of
`shared_tail_rejected` in `Checks`: `_:1 → _:0 → _:2`, and another triple pointing at `_:0`).
The instance at `_:0` is not maximal and only one maximal instance exists, so the literal
condition does not forbid matching at `_:0`; `matchSeq` rejects it. (Either way the whole parse
fails: matching one list breaks the other, whose triples are then left in G.) -/
def gSuffix : Graph :=
  [ tr (.blank 1) rdfFirst (.iri A), tr (.blank 1) rdfRest (.blank 0),
    tr (.blank 0) rdfFirst (.iri B), tr (.blank 0) rdfRest (.blank 2),
    tr (.blank 2) rdfFirst (.iri A), tr (.blank 2) rdfRest (.iri rdfNil) ]

theorem suffix_differs :
    (matchSeqLit gSuffix (.blank 0)).isSome = true ∧ matchSeq gSuffix (.blank 0) = none ∧
    (matchSeqLit gSuffix (.blank 1)).isSome = true ∧ (matchSeq gSuffix (.blank 1)).isSome = true := by
  decide +kernel

/-- On the graph of the worked examples, both list checks agree at every node that is the object
of a non-`rdf:rest` triple (the only places where the parser asks for a list). -/
def listHeads (g : Graph) : List Node :=
  g.filterMap fun t => if t.p != .iri rdfRest && t.o.isBlank then some t.o else none

theorem list_checks_agree_examples :
    (listHeads (T oExamples)).all (fun h => matchSeqLit (T oExamples) h == matchSeq (T oExamples) h) = true := by
  decide +kernel

/-- The worked examples also parse back with the literal list condition. -/
theorem examples_roundtrip_literal_lists :
    (match parseWith { literalLists := true } false (T oExamples) with
     | .ok o' => structEquiv oExamples o'
     | .error _ => false) = true := by decide +kernel

/-! ## Table 5: in sequence or all at once -/

/-- Every row of Table 5, with the rows that interact (owl:Restriction + owl:Class +
rdfs:Class; several property types + rdf:Property; rdf:List with and without a cell). -/
def gT5 : Graph :=
  [ tr (.iri A) rdfType (.iri owlRestriction), tr (.iri A) rdfType (.iri owlClass),
    tr (.iri A) rdfType (.iri rdfsClass),
    tr (.iri B) rdfType (.iri rdfsDatatype), tr (.iri B) rdfType (.iri rdfsClass),
    tr (.iri C) rdfType (.iri owlDataRange), tr (.iri C) rdfType (.iri rdfsClass),
    tr (.iri D) rdfType (.iri owlClass), tr (.iri D) rdfType (.iri rdfsClass),
    tr (.iri p) rdfType (.iri owlObjectProperty), tr (.iri p) rdfType (.iri owlFunctionalProperty),
    tr (.iri p) rdfType (.iri rdfProperty),
    tr (.iri q) rdfType (.iri owlInverseFunctionalProperty), tr (.iri q) rdfType (.iri owlTransitiveProperty),
    tr (.iri q) rdfType (.iri rdfProperty),
    tr (.iri d) rdfType (.iri owlDatatypeProperty), tr (.iri d) rdfType (.iri rdfProperty),
    tr (.iri ap) rdfType (.iri owlAnnotationProperty), tr (.iri ap) rdfType (.iri rdfProperty),
    tr (.iri aq) rdfType (.iri owlOntologyProperty), tr (.iri aq) rdfType (.iri rdfProperty),
    tr (.iri v) rdfType (.iri owlOntology),
    tr (.blank 0) rdfType (.iri rdfList), tr (.blank 0) rdfFirst (.iri A), tr (.blank 0) rdfRest (.iri rdfNil),
    tr (.blank 1) rdfType (.iri rdfList), tr (.blank 1) rdfFirst (.iri A) ]

/-- What Table 5 leaves: every right-hand-side triple whose pattern matched is gone. -/
theorem table5_result :
    table5Simul gT5 =
      [ tr (.iri A) rdfType (.iri owlRestriction),
        tr (.iri B) rdfType (.iri rdfsDatatype), tr (.iri C) rdfType (.iri owlDataRange),
        tr (.iri D) rdfType (.iri owlClass),
        tr (.iri p) rdfType (.iri owlObjectProperty), tr (.iri p) rdfType (.iri owlFunctionalProperty),
        tr (.iri q) rdfType (.iri owlInverseFunctionalProperty), tr (.iri q) rdfType (.iri owlTransitiveProperty),
        tr (.iri d) rdfType (.iri owlDatatypeProperty), tr (.iri ap) rdfType (.iri owlAnnotationProperty),
        tr (.iri aq) rdfType (.iri owlOntologyProperty),
        tr (.blank 0) rdfFirst (.iri A), tr (.blank 0) rdfRest (.iri rdfNil),
        tr (.blank 1) rdfType (.iri rdfList), tr (.blank 1) rdfFirst (.iri A) ] := by decide +kernel

theorem table5_order_irrelevant_all_rows : table5 gT5 = table5Simul gT5 := by decide +kernel
theorem table5_order_irrelevant_owl1 : table5 g1 = table5Simul g1 := by decide +kernel
theorem table5_order_irrelevant_roundtrip : table5 (T oProps) = table5Simul (T oProps) := by
  decide +kernel

/-- Table 5 (all at once) only removes triples. -/
theorem table5Simul_sub (g : Graph) (t : Triple) (h : t ∈ table5Simul g) : t ∈ g :=
  removeAll_sub _ _ _ h

/-! ## Section 3 without a fixed match order (`ParseRel`) -/

/-- Every successful round trip of the deterministic parser is a round trip allowed by the
text. -/
theorem roundTrips_sound (O : Ontology) (h : roundTrips O = true) :
    ∃ O', ParseRel defaultParams false (T O) O' ∧ structEquiv O O' = true := by
  unfold roundTrips at h
  split at h
  · rename_i O' hO
    exact ⟨O', parseWith_sound _ _ _ _ hO, h⟩
  · cases h

theorem oCE_textAllowed : ∃ O', ParseRel defaultParams false (T oCE) O' ∧ structEquiv oCE O' = true :=
  roundTrips_sound _ oCE_roundtrip
theorem oData_textAllowed : ∃ O', ParseRel defaultParams false (T oData) O' ∧ structEquiv oData O' = true :=
  roundTrips_sound _ oData_roundtrip
theorem oProps_textAllowed : ∃ O', ParseRel defaultParams false (T oProps) O' ∧ structEquiv oProps O' = true :=
  roundTrips_sound _ oProps_roundtrip
theorem oAssert_textAllowed : ∃ O', ParseRel defaultParams false (T oAssert) O' ∧ structEquiv oAssert O' = true :=
  roundTrips_sound _ oAssert_roundtrip
theorem oAnn_textAllowed : ∃ O', ParseRel defaultParams false (T oAnn) O' ∧ structEquiv oAnn O' = true :=
  roundTrips_sound _ oAnn_roundtrip

/-- `InverseObjectProperties( ObjectInverseOf( p ) q )` with its declarations. -/
def oInv : Ontology :=
  ⟨some o, none, [], [], [ax (.declaration (.objProp p)), ax (.declaration (.objProp q)),
    ax (.inverseObjectProperties (.inv p) (.op q))]⟩

/-- The same with the other reading of `_:b`: `InverseObjectProperties( ObjectInverseOf( q ) p )`. -/
def oInvOther : Ontology :=
  ⟨some o, none, [], [], [ax (.declaration (.objProp p)), ax (.declaration (.objProp q)),
    ax (.inverseObjectProperties (.inv q) (.op p))]⟩

/-- NORDF-17 / Observation 6, against the order-free reading: the text allows the original
axiom back ... -/
theorem invprops_allows_original :
    ∃ O', ParseRel defaultParams false (T oInv) O' ∧ structEquiv O' oInv = true :=
  allowsEquiv_sound _ _ _ _ (by decide +kernel)

/-- ... and also the other axiom (Table 11 may take `_:b owl:inverseOf q` first) ... -/
theorem invprops_allows_other :
    ∃ O', ParseRel defaultParams false (T oInv) O' ∧ structEquiv O' oInvOther = true :=
  allowsEquiv_sound _ _ _ _ (by decide +kernel)

/-- ... and the two are not structurally equivalent (they are logically equivalent). So
"the results MUST be structurally equivalent to the ones defined" does not single out one
result here. -/
theorem invprops_results_differ : structEquiv oInv oInvOther = false := by decide +kernel

/-- OWLRDF-1 in every order the enumerator explores (fuel |G| + 1 per phase): every outcome is
an error (the main triple of the annotated AnnotationAssertion is consumed by Table 10 before
Table 17 can match, whatever the order). The enumerator is not proved complete, so this is a
statement about the explored orders only. -/
theorem owlrdf1_explored_orders_fail :
    (parseAllWith defaultParams false (T oRdf1)).all (fun r => match r with
      | .ok _ => false | .error _ => true) = true := by decide +kernel

/-! ## Structural equivalence (Structural Specification Section 3, 5.6.2) -/

/-- Unordered associations compare as sets ... -/
theorem structEquiv_sets :
    structEquiv (mk [ax (.subClassOf (.intersectionOf [.cls A, .cls B]) (.cls C))])
                (mk [ax (.subClassOf (.intersectionOf [.cls B, .cls A]) (.cls C))]) = true ∧
    structEquiv (mk [ax (.disjointClasses [.cls A, .cls B]), ax (.subClassOf (.cls A) (.cls B))])
                (mk [ax (.subClassOf (.cls A) (.cls B)), ax (.disjointClasses [.cls B, .cls A])]) = true := by
  decide +kernel

/-- ... ordered ones (property chains) as lists, and anonymous individuals by node ID ("these
two individuals are structurally equivalent (because they have the same node ID)"). -/
theorem structEquiv_lists_and_anon :
    structEquiv (mk [ax (.subObjectPropertyOf (.chain [.op p, .op q]) (.op r))])
                (mk [ax (.subObjectPropertyOf (.chain [.op q, .op p]) (.op r))]) = false ∧
    structEquiv (mk [ax (.classAssertion (.cls A) (.anon 1))])
                (mk [ax (.classAssertion (.cls A) (.anon 2))]) = false := by decide +kernel

/-! ## "RDF syntax ontology document" (Section 3) -/

/-- Section 3: "An RDF syntax ontology document is any document accessible from some given IRI
that can be parsed into an RDF graph, and that then be transformed into an OWL 2 ontology by the
canonical parsing process instantiated as specified in this section." Retrieval and RDF parsing
are the parameter `Params.retrieve` / the given graph; "can be transformed" is `ParseRel`. -/
def IsRdfSyntaxOntologyDocument (P : Params) (g : Graph) : Prop := ∃ O, ParseRel P false g O

theorem examples_are_documents : IsRdfSyntaxOntologyDocument defaultParams (T oCE) :=
  let ⟨O', h, _⟩ := oCE_textAllowed
  ⟨O', h⟩

/-- A graph without an ontology header is not one (Table 4 cannot be matched). -/
theorem headerless_not_document :
    ¬ IsRdfSyntaxOntologyDocument defaultParams [tr (.iri A) rdfType (.iri owlClass)] := by
  intro ⟨_, pr, _, _, _, _, _, hpr, _⟩
  have h : (match prelude defaultParams [tr (.iri A) rdfType (.iri owlClass)] with
            | .ok _ => false | .error _ => true) = true := by decide +kernel
  rw [hpr] at h
  cases h

end Owl2Verify.SemWeb.Full.OwlMappingRdf.Completion
