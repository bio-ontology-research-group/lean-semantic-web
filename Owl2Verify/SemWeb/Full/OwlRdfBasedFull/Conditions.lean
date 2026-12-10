/-
  Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Conditions

  OWL 2 RDF-Based Semantics (Second Edition), Part 3: every semantic condition table of
  Section 5 (Tables 5.1 - 5.15), row by row, then Definition 4.2 (OWL 2 RDF-Based
  interpretation, which refers to Section 5) and Definitions 4.3 - 4.5 (satisfaction,
  consistency, entailment).

  Reading conventions of Section 5 used throughout:
  * "iff" rows are `↔`, "if-then" rows are `→`; "if-then exists z ∈ IR" rows are `→ ∃ z`.
  * "Unscoped variables ... x ∈ IR": free variables are universally quantified over `U`.
  * "Conjunctive commas" are `∧`.
  * "s sequence of a1 , … , an ∈ S" is `I.IsSeq s as ∧ ∀ a ∈ as, S a`; "∈ IR" is dropped
    (always true).
  * Set equalities "ICEXT(z) = { x | … }" are pointwise `∀ x, I.ICEXT z x ↔ …`.
-/
import Owl2Verify.SemWeb.Full.OwlRdfBasedFull.Interp

namespace Owl2Verify.SemWeb.Full.OwlRdfBasedFull

section Sec5
variable {DS : DatatypeSpec} (I : Interp DS)

/-! ## Section 5.1: Table 5.1, Semantic Conditions for the Parts of the Universe

"Name of Part S | Conditions on S | Conditions on Instances x of S". With IR the type `U`,
"S ⊆ IR" and "… ⊆ IR × IR" are trivially true; they are kept for traceability. -/

/-- Table 5.1, all rows. -/
structure Table51 : Prop where
  /-- IR | S ≠ ∅ -/
  IR_nonempty : Nonempty I.U
  /-- LV | S ⊆ IR -/
  LV_sub : ∀ x, I.LV x → True
  /-- IX | S ⊆ IR -/
  IX_sub : ∀ x, I.IX x → True
  /-- IC | S ⊆ IR | ICEXT(x) ⊆ IR -/
  IC_sub : ∀ x, I.IC x → True ∧ ∀ y, I.ICEXT x y → True
  /-- IDC | S ⊆ IC | ICEXT(x) ⊆ LV -/
  IDC_sub : ∀ x, I.IDC x → I.IC x ∧ ∀ y, I.ICEXT x y → I.LV y
  /-- IP | S ⊆ IR | IEXT(x) ⊆ IR × IR -/
  IP_sub : ∀ x, I.IP x → True ∧ ∀ y z, I.IEXT x y z → True
  /-- IODP | S ⊆ IP | IEXT(x) ⊆ IR × LV -/
  IODP_sub : ∀ x, I.IODP x → I.IP x ∧ ∀ y z, I.IEXT x y z → I.LV z
  /-- IOXP | S ⊆ IP | IEXT(x) ⊆ IX × IX -/
  IOXP_sub : ∀ x, I.IOXP x → I.IP x ∧ ∀ y z, I.IEXT x y z → I.IX y ∧ I.IX z
  /-- IOAP | S ⊆ IP | IEXT(x) ⊆ IR × IR -/
  IOAP_sub : ∀ x, I.IOAP x → I.IP x ∧ ∀ y z, I.IEXT x y z → True

end Sec5

/-! ## Sections 5.2 and 5.3: Tables 5.2 and 5.3 as data plus an interpreter -/

/-- The sets that occur in the second and third columns of Tables 5.2 and 5.3. -/
inductive SetRef where
  | IR | LV | IX | IC | IDC | IP | IODP | IOXP | IOAP | ISEQ | INNI
  /-- ICEXT(I(u)), e.g. ICEXT(I(owl:Restriction)) -/
  | cextOf (u : IRI)
  /-- ∅ -/
  | empty
  deriving DecidableEq, Repr

/-- Meaning of a `SetRef` in an interpretation. -/
def SetRef.den {DS : DatatypeSpec} (I : Interp DS) : SetRef → I.U → Prop
  | .IR => fun _ => True
  | .LV => I.LV
  | .IX => I.IX
  | .IC => I.IC
  | .IDC => I.IDC
  | .IP => I.IP
  | .IODP => I.IODP
  | .IOXP => I.IOXP
  | .IOAP => I.IOAP
  | .ISEQ => I.ISEQ
  | .INNI => I.INNI
  | .cextOf u => I.cext u
  | .empty => fun _ => False

/-- "⊆ S" or "= S" in the third column. -/
inductive Rel where
  | sub
  | eq
  deriving DecidableEq, Repr

/-- A row of Table 5.2: "IRI E | I(E) | ICEXT(I(E))". -/
structure ClassRow where
  E : IRI
  mem : SetRef
  rel : Rel
  ext : SetRef
  deriving DecidableEq, Repr

/-- Meaning of a Table 5.2 row: "I(E) ∈ S" and "ICEXT(I(E)) ⊆ S" / "= S". -/
def ClassRow.holds {DS : DatatypeSpec} (I : Interp DS) (r : ClassRow) : Prop :=
  r.mem.den I (I.IS r.E) ∧
    match r.rel with
    | .sub => ∀ x, I.cext r.E x → r.ext.den I x
    | .eq => ∀ x, I.cext r.E x ↔ r.ext.den I x

/-- Table 5.2: Semantic Conditions for the Vocabulary Classes (31 rows, in table order). -/
def table52 : List ClassRow :=
  [⟨owl .AllDifferent, .IC, .sub, .IR⟩,
   ⟨owl .AllDisjointClasses, .IC, .sub, .IR⟩,
   ⟨owl .AllDisjointProperties, .IC, .sub, .IR⟩,
   ⟨owl .Annotation, .IC, .sub, .IR⟩,
   ⟨owl .AnnotationProperty, .IC, .eq, .IOAP⟩,
   ⟨owl .AsymmetricProperty, .IC, .sub, .IP⟩,
   ⟨owl .Axiom, .IC, .sub, .IR⟩,
   ⟨rdfs .Class, .IC, .eq, .IC⟩,
   ⟨owl .Class, .IC, .eq, .IC⟩,
   ⟨owl .DataRange, .IC, .eq, .IDC⟩,
   ⟨rdfs .Datatype, .IC, .eq, .IDC⟩,
   ⟨owl .DatatypeProperty, .IC, .eq, .IODP⟩,
   ⟨owl .DeprecatedClass, .IC, .sub, .IC⟩,
   ⟨owl .DeprecatedProperty, .IC, .sub, .IP⟩,
   ⟨owl .FunctionalProperty, .IC, .sub, .IP⟩,
   ⟨owl .InverseFunctionalProperty, .IC, .sub, .IP⟩,
   ⟨owl .IrreflexiveProperty, .IC, .sub, .IP⟩,
   ⟨rdfs .Literal, .IDC, .eq, .LV⟩,
   ⟨owl .NamedIndividual, .IC, .sub, .IR⟩,
   ⟨owl .NegativePropertyAssertion, .IC, .sub, .IR⟩,
   ⟨owl .Nothing, .IC, .eq, .empty⟩,
   ⟨owl .ObjectProperty, .IC, .eq, .IP⟩,
   ⟨owl .Ontology, .IC, .eq, .IX⟩,
   ⟨owl .OntologyProperty, .IC, .eq, .IOXP⟩,
   ⟨rdf .Property, .IC, .eq, .IP⟩,
   ⟨owl .ReflexiveProperty, .IC, .sub, .IP⟩,
   ⟨rdfs .Resource, .IC, .eq, .IR⟩,
   ⟨owl .Restriction, .IC, .sub, .IC⟩,
   ⟨owl .SymmetricProperty, .IC, .sub, .IP⟩,
   ⟨owl .Thing, .IC, .eq, .IR⟩,
   ⟨owl .TransitiveProperty, .IC, .sub, .IP⟩]

/-- Section 5.2, datatypes of Section 3.3: "For each such datatype IRI E, the following
semantic conditions hold ...: I(E) ∈ IDC, ICEXT(I(E)) ⊆ LV". -/
def table52Datatypes : List ClassRow :=
  DtName.all.map (fun d => ⟨.dt d, .IDC, .sub, .LV⟩)

/-- Third column of Table 5.3: "IEXT(I(E)) ⊆ S1 × S2", "= S1 × S2", or "= ∅". -/
inductive PropExt where
  | subProd (S1 S2 : SetRef)
  | eqProd (S1 S2 : SetRef)
  | empty
  deriving DecidableEq, Repr

/-- A row of Table 5.3: "IRI E | I(E) | IEXT(I(E))"; the second column can list several
parts ("∈ IOXP , ∈ IOAP"). -/
structure PropRow where
  E : IRI
  mems : List SetRef
  ext : PropExt
  deriving DecidableEq, Repr

/-- Meaning of a Table 5.3 row. -/
def PropRow.holds {DS : DatatypeSpec} (I : Interp DS) (r : PropRow) : Prop :=
  (∀ S ∈ r.mems, S.den I (I.IS r.E)) ∧
    match r.ext with
    | .subProd S1 S2 => ∀ x y, I.ext r.E x y → S1.den I x ∧ S2.den I y
    | .eqProd S1 S2 => ∀ x y, I.ext r.E x y ↔ S1.den I x ∧ S2.den I y
    | .empty => ∀ x y, ¬ I.ext r.E x y

/-- ICEXT(I(owl:Restriction)). -/
abbrev RR : SetRef := .cextOf (owl .Restriction)
/-- ICEXT(I(owl:NegativePropertyAssertion)). -/
abbrev RNPA : SetRef := .cextOf (owl .NegativePropertyAssertion)

/-- Table 5.3: Semantic Conditions for the Vocabulary Properties (55 rows, in table order). -/
def table53 : List PropRow :=
  [⟨owl .allValuesFrom, [.IP], .subProd RR .IC⟩,
   ⟨owl .annotatedProperty, [.IP], .subProd .IR .IR⟩,
   ⟨owl .annotatedSource, [.IP], .subProd .IR .IR⟩,
   ⟨owl .annotatedTarget, [.IP], .subProd .IR .IR⟩,
   ⟨owl .assertionProperty, [.IP], .subProd RNPA .IP⟩,
   ⟨owl .backwardCompatibleWith, [.IOXP, .IOAP], .subProd .IX .IX⟩,
   ⟨owl .bottomDataProperty, [.IODP], .empty⟩,
   ⟨owl .bottomObjectProperty, [.IP], .empty⟩,
   ⟨owl .cardinality, [.IP], .subProd RR .INNI⟩,
   ⟨rdfs .comment, [.IOAP], .subProd .IR .LV⟩,
   ⟨owl .complementOf, [.IP], .subProd .IC .IC⟩,
   ⟨owl .datatypeComplementOf, [.IP], .subProd .IDC .IDC⟩,
   ⟨owl .deprecated, [.IOAP], .subProd .IR .IR⟩,
   ⟨owl .differentFrom, [.IP], .subProd .IR .IR⟩,
   ⟨owl .disjointUnionOf, [.IP], .subProd .IC .ISEQ⟩,
   ⟨owl .disjointWith, [.IP], .subProd .IC .IC⟩,
   ⟨owl .distinctMembers, [.IP], .subProd (.cextOf (owl .AllDifferent)) .ISEQ⟩,
   ⟨owl .equivalentClass, [.IP], .subProd .IC .IC⟩,
   ⟨owl .equivalentProperty, [.IP], .subProd .IP .IP⟩,
   ⟨owl .hasKey, [.IP], .subProd .IC .ISEQ⟩,
   ⟨owl .hasSelf, [.IP], .subProd RR .IR⟩,
   ⟨owl .hasValue, [.IP], .subProd RR .IR⟩,
   ⟨owl .imports, [.IOXP], .subProd .IX .IX⟩,
   ⟨owl .incompatibleWith, [.IOXP, .IOAP], .subProd .IX .IX⟩,
   ⟨owl .intersectionOf, [.IP], .subProd .IC .ISEQ⟩,
   ⟨owl .inverseOf, [.IP], .subProd .IP .IP⟩,
   ⟨rdfs .isDefinedBy, [.IOAP], .subProd .IR .IR⟩,
   ⟨rdfs .label, [.IOAP], .subProd .IR .LV⟩,
   ⟨owl .maxCardinality, [.IP], .subProd RR .INNI⟩,
   ⟨owl .maxQualifiedCardinality, [.IP], .subProd RR .INNI⟩,
   ⟨owl .members, [.IP], .subProd .IR .ISEQ⟩,
   ⟨owl .minCardinality, [.IP], .subProd RR .INNI⟩,
   ⟨owl .minQualifiedCardinality, [.IP], .subProd RR .INNI⟩,
   ⟨owl .onClass, [.IP], .subProd RR .IC⟩,
   ⟨owl .onDataRange, [.IP], .subProd RR .IDC⟩,
   ⟨owl .onDatatype, [.IP], .subProd .IDC .IDC⟩,
   ⟨owl .oneOf, [.IP], .subProd .IC .ISEQ⟩,
   ⟨owl .onProperty, [.IP], .subProd RR .IP⟩,
   ⟨owl .onProperties, [.IP], .subProd RR .ISEQ⟩,
   ⟨owl .priorVersion, [.IOXP, .IOAP], .subProd .IX .IX⟩,
   ⟨owl .propertyChainAxiom, [.IP], .subProd .IP .ISEQ⟩,
   ⟨owl .propertyDisjointWith, [.IP], .subProd .IP .IP⟩,
   ⟨owl .qualifiedCardinality, [.IP], .subProd RR .INNI⟩,
   ⟨owl .sameAs, [.IP], .subProd .IR .IR⟩,
   ⟨rdfs .seeAlso, [.IOAP], .subProd .IR .IR⟩,
   ⟨owl .someValuesFrom, [.IP], .subProd RR .IC⟩,
   ⟨owl .sourceIndividual, [.IP], .subProd RNPA .IR⟩,
   ⟨owl .targetIndividual, [.IP], .subProd RNPA .IR⟩,
   ⟨owl .targetValue, [.IP], .subProd RNPA .LV⟩,
   ⟨owl .topDataProperty, [.IODP], .eqProd .IR .LV⟩,
   ⟨owl .topObjectProperty, [.IP], .eqProd .IR .IR⟩,
   ⟨owl .unionOf, [.IP], .subProd .IC .ISEQ⟩,
   ⟨owl .versionInfo, [.IOAP], .subProd .IR .IR⟩,
   ⟨owl .versionIRI, [.IOXP], .subProd .IX .IX⟩,
   ⟨owl .withRestrictions, [.IP], .subProd .IDC .ISEQ⟩]

/-- Section 5.3, facets of Section 3.4: "For each such facet IRI E, the following semantic
conditions extend the basic semantics specification ...: I(E) ∈ IODP, IEXT(I(E)) ⊆ IR × LV". -/
def table53Facets : List PropRow :=
  FacetName.all.map (fun f => ⟨.facet f, [.IODP], .subProd .IR .LV⟩)

/-- Table sizes as printed: 31 rows in Table 5.2, 55 rows in Table 5.3. -/
theorem table52_53_sizes : table52.length = 31 ∧ table53.length = 55 := by decide

/-- Every IRI of Table 3.2 has a row in Table 5.2 or Table 5.3 (and no IRI has a row in
both). -/
theorem table32_covered_by_52_53 :
    OwlV.all.all (fun v =>
      (table52.any (fun r => r.E == owl v)) != (table53.any (fun r => r.E == owl v))) = true := by
  decide

/-- No IRI has two rows. -/
theorem table52_53_keys_nodup :
    (table52.map (·.E)).Nodup ∧ (table53.map (·.E)).Nodup := by decide

section Sec5b
variable {DS : DatatypeSpec} (I : Interp DS)

/-- Table 5.2 (with the datatype rows of Section 5.2), all rows hold. -/
def Table52 : Prop := ∀ r ∈ table52 ++ table52Datatypes, r.holds I

/-- Table 5.3 (with the facet rows of Section 5.3), all rows hold. -/
def Table53 : Prop := ∀ r ∈ table53 ++ table53Facets, r.holds I

/-! ## Section 5.4: Table 5.4, Semantic Conditions for Boolean Connectives -/

/-- Table 5.4, all rows. -/
structure Table54 : Prop where
  /-- "if s sequence of c1 , … , cn ∈ IR then ( z , s ) ∈ IEXT(I(owl:intersectionOf)) iff
  z , c1 , … , cn ∈ IC , ICEXT(z) = ICEXT(c1) ∩ … ∩ ICEXT(cn)" -/
  intersectionOf : ∀ z s cs, I.IsSeq s cs →
    (I.ext (owl .intersectionOf) z s ↔
      I.IC z ∧ (∀ c ∈ cs, I.IC c) ∧ ∀ x, I.ICEXT z x ↔ ∀ c ∈ cs, I.ICEXT c x)
  /-- "s sequence of d1 , … , dn ∈ IDC , n ≥ 1 , ( z , s ) ∈ IEXT(I(owl:intersectionOf)) |
  z ∈ IDC" -/
  intersectionOf_dt : ∀ z s ds, I.IsSeq s ds → (∀ d ∈ ds, I.IDC d) → ds ≠ [] →
    I.ext (owl .intersectionOf) z s → I.IDC z
  /-- "( z , s ) ∈ IEXT(I(owl:unionOf)) iff z , c1 , … , cn ∈ IC , ICEXT(z) = ICEXT(c1) ∪ … ∪
  ICEXT(cn)" -/
  unionOf : ∀ z s cs, I.IsSeq s cs →
    (I.ext (owl .unionOf) z s ↔
      I.IC z ∧ (∀ c ∈ cs, I.IC c) ∧ ∀ x, I.ICEXT z x ↔ ∃ c ∈ cs, I.ICEXT c x)
  /-- "s sequence of d1 , … , dn ∈ IDC , n ≥ 1 , ( z , s ) ∈ IEXT(I(owl:unionOf)) | z ∈ IDC" -/
  unionOf_dt : ∀ z s ds, I.IsSeq s ds → (∀ d ∈ ds, I.IDC d) → ds ≠ [] →
    I.ext (owl .unionOf) z s → I.IDC z
  /-- "( z , c ) ∈ IEXT(I(owl:complementOf)) iff z , c ∈ IC , ICEXT(z) = IR \ ICEXT(c)" -/
  complementOf : ∀ z c, I.ext (owl .complementOf) z c ↔
    I.IC z ∧ I.IC c ∧ ∀ x, I.ICEXT z x ↔ ¬ I.ICEXT c x
  /-- "if ( z , d ) ∈ IEXT(I(owl:datatypeComplementOf)) then ICEXT(z) = LV \ ICEXT(d)" -/
  datatypeComplementOf : ∀ z d, I.ext (owl .datatypeComplementOf) z d →
    ∀ x, I.ICEXT z x ↔ I.LV x ∧ ¬ I.ICEXT d x

/-! ## Section 5.5: Table 5.5, Semantic Conditions for Enumerations -/

/-- Table 5.5, all rows. -/
structure Table55 : Prop where
  /-- "if s sequence of a1 , … , an ∈ IR then ( z , s ) ∈ IEXT(I(owl:oneOf)) iff z ∈ IC ,
  ICEXT(z) = { a1 , … , an }" -/
  oneOf : ∀ z s as, I.IsSeq s as →
    (I.ext (owl .oneOf) z s ↔ I.IC z ∧ ∀ x, I.ICEXT z x ↔ x ∈ as)
  /-- "s sequence of v1 , … , vn ∈ LV , n ≥ 1 , ( z , s ) ∈ IEXT(I(owl:oneOf)) | z ∈ IDC" -/
  oneOf_dt : ∀ z s vs, I.IsSeq s vs → (∀ v ∈ vs, I.LV v) → vs ≠ [] →
    I.ext (owl .oneOf) z s → I.IDC z

/-! ## Section 5.6: Table 5.6, Semantic Conditions for Property Restrictions -/

/-- "#S ≥ n" for an individual n: n denotes the natural number k and S has at least k
elements (n ∈ INNI follows from Table 5.3; see `INNI_eq_nat` for INNI = {natVal k}). -/
def Interp.NGe (S : I.U → Prop) (n : I.U) : Prop := ∃ k, n = I.natVal k ∧ CardGe S k
/-- "#S ≤ n". -/
def Interp.NLe (S : I.U → Prop) (n : I.U) : Prop := ∃ k, n = I.natVal k ∧ CardLe S k
/-- "#S = n". -/
def Interp.NEq (S : I.U → Prop) (n : I.U) : Prop := ∃ k, n = I.natVal k ∧ CardEq S k

/-- Table 5.6, all rows. `tupleExt c ys` is the meaning of "( y1 , … , yn ) ∈ ICEXT(c)" in the
owl:onProperties rows, which the document does not define (class extensions are sets of
individuals, not of tuples); see Observation 3. -/
structure Table56 (tupleExt : I.U → List I.U → Prop) : Prop where
  /-- "( z , c ) ∈ IEXT(I(owl:someValuesFrom)) , ( z , p ) ∈ IEXT(I(owl:onProperty)) |
  ICEXT(z) = { x | ∃ y : ( x , y ) ∈ IEXT(p) and y ∈ ICEXT(c) }" -/
  someValuesFrom : ∀ z c p, I.ext (owl .someValuesFrom) z c → I.ext (owl .onProperty) z p →
    ∀ x, I.ICEXT z x ↔ ∃ y, I.IEXT p x y ∧ I.ICEXT c y
  /-- "s sequence of p1 , … , pn ∈ IR , n ≥ 1 , ( z , c ) ∈ IEXT(I(owl:someValuesFrom)) ,
  ( z , s ) ∈ IEXT(I(owl:onProperties)) | p1 , … , pn ∈ IP , ICEXT(z) = { x | ∃ y1 , … , yn :
  ( x , yk ) ∈ IEXT(pk) for each 1 ≤ k ≤ n and ( y1 , … , yn ) ∈ ICEXT(c) }" -/
  someValuesFrom_n : ∀ z c s ps, I.IsSeq s ps → ps ≠ [] →
    I.ext (owl .someValuesFrom) z c → I.ext (owl .onProperties) z s →
    (∀ p ∈ ps, I.IP p) ∧
      ∀ x, I.ICEXT z x ↔ ∃ ys, All2 (fun p y => I.IEXT p x y) ps ys ∧ tupleExt c ys
  /-- "( z , c ) ∈ IEXT(I(owl:allValuesFrom)) , ( z , p ) ∈ IEXT(I(owl:onProperty)) |
  ICEXT(z) = { x | ∀ y : ( x , y ) ∈ IEXT(p) implies y ∈ ICEXT(c) }" -/
  allValuesFrom : ∀ z c p, I.ext (owl .allValuesFrom) z c → I.ext (owl .onProperty) z p →
    ∀ x, I.ICEXT z x ↔ ∀ y, I.IEXT p x y → I.ICEXT c y
  /-- "s sequence of p1 , … , pn ∈ IR , n ≥ 1 , ( z , c ) ∈ IEXT(I(owl:allValuesFrom)) ,
  ( z , s ) ∈ IEXT(I(owl:onProperties)) | p1 , … , pn ∈ IP , ICEXT(z) = { x | ∀ y1 , … , yn :
  ( x , yk ) ∈ IEXT(pk) for each 1 ≤ k ≤ n implies ( y1 , … , yn ) ∈ ICEXT(c) }" -/
  allValuesFrom_n : ∀ z c s ps, I.IsSeq s ps → ps ≠ [] →
    I.ext (owl .allValuesFrom) z c → I.ext (owl .onProperties) z s →
    (∀ p ∈ ps, I.IP p) ∧
      ∀ x, I.ICEXT z x ↔ ∀ ys, All2 (fun p y => I.IEXT p x y) ps ys → tupleExt c ys
  /-- "( z , a ) ∈ IEXT(I(owl:hasValue)) , ( z , p ) ∈ IEXT(I(owl:onProperty)) | ICEXT(z) =
  { x | ( x , a ) ∈ IEXT(p) }" -/
  hasValue : ∀ z a p, I.ext (owl .hasValue) z a → I.ext (owl .onProperty) z p →
    ∀ x, I.ICEXT z x ↔ I.IEXT p x a
  /-- "( z , v ) ∈ IEXT(I(owl:hasSelf)) , ( z , p ) ∈ IEXT(I(owl:onProperty)) | ICEXT(z) =
  { x | ( x , x ) ∈ IEXT(p) }" -/
  hasSelf : ∀ z v p, I.ext (owl .hasSelf) z v → I.ext (owl .onProperty) z p →
    ∀ x, I.ICEXT z x ↔ I.IEXT p x x
  /-- "( z , n ) ∈ IEXT(I(owl:minCardinality)) , ( z , p ) ∈ IEXT(I(owl:onProperty)) |
  ICEXT(z) = { x | #{ y | ( x , y ) ∈ IEXT(p) } ≥ n }" -/
  minCardinality : ∀ z n p, I.ext (owl .minCardinality) z n → I.ext (owl .onProperty) z p →
    ∀ x, I.ICEXT z x ↔ I.NGe (fun y => I.IEXT p x y) n
  /-- "… owl:maxCardinality … | ICEXT(z) = { x | #{ y | ( x , y ) ∈ IEXT(p) } ≤ n }" -/
  maxCardinality : ∀ z n p, I.ext (owl .maxCardinality) z n → I.ext (owl .onProperty) z p →
    ∀ x, I.ICEXT z x ↔ I.NLe (fun y => I.IEXT p x y) n
  /-- "… owl:cardinality … | ICEXT(z) = { x | #{ y | ( x , y ) ∈ IEXT(p) } = n }" -/
  cardinality : ∀ z n p, I.ext (owl .cardinality) z n → I.ext (owl .onProperty) z p →
    ∀ x, I.ICEXT z x ↔ I.NEq (fun y => I.IEXT p x y) n
  /-- "… owl:minQualifiedCardinality … owl:onClass … | ICEXT(z) = { x | #{ y | ( x , y ) ∈
  IEXT(p) and y ∈ ICEXT(c) } ≥ n }" -/
  minQC_class : ∀ z n p c, I.ext (owl .minQualifiedCardinality) z n →
    I.ext (owl .onProperty) z p → I.ext (owl .onClass) z c →
    ∀ x, I.ICEXT z x ↔ I.NGe (fun y => I.IEXT p x y ∧ I.ICEXT c y) n
  /-- "… owl:minQualifiedCardinality … owl:onDataRange … | p ∈ IODP , ICEXT(z) = { x | #{ y ∈
  LV | ( x , y ) ∈ IEXT(p) and y ∈ ICEXT(d) } ≥ n }" -/
  minQC_data : ∀ z n p d, I.ext (owl .minQualifiedCardinality) z n →
    I.ext (owl .onProperty) z p → I.ext (owl .onDataRange) z d →
    I.IODP p ∧ ∀ x, I.ICEXT z x ↔ I.NGe (fun y => I.LV y ∧ I.IEXT p x y ∧ I.ICEXT d y) n
  /-- "… owl:maxQualifiedCardinality … owl:onClass … ≤ n" -/
  maxQC_class : ∀ z n p c, I.ext (owl .maxQualifiedCardinality) z n →
    I.ext (owl .onProperty) z p → I.ext (owl .onClass) z c →
    ∀ x, I.ICEXT z x ↔ I.NLe (fun y => I.IEXT p x y ∧ I.ICEXT c y) n
  /-- "… owl:maxQualifiedCardinality … owl:onDataRange … | p ∈ IODP , … ≤ n" -/
  maxQC_data : ∀ z n p d, I.ext (owl .maxQualifiedCardinality) z n →
    I.ext (owl .onProperty) z p → I.ext (owl .onDataRange) z d →
    I.IODP p ∧ ∀ x, I.ICEXT z x ↔ I.NLe (fun y => I.LV y ∧ I.IEXT p x y ∧ I.ICEXT d y) n
  /-- "… owl:qualifiedCardinality … owl:onClass … = n" -/
  QC_class : ∀ z n p c, I.ext (owl .qualifiedCardinality) z n →
    I.ext (owl .onProperty) z p → I.ext (owl .onClass) z c →
    ∀ x, I.ICEXT z x ↔ I.NEq (fun y => I.IEXT p x y ∧ I.ICEXT c y) n
  /-- "… owl:qualifiedCardinality … owl:onDataRange … | p ∈ IODP , … = n" -/
  QC_data : ∀ z n p d, I.ext (owl .qualifiedCardinality) z n →
    I.ext (owl .onProperty) z p → I.ext (owl .onDataRange) z d →
    I.IODP p ∧ ∀ x, I.ICEXT z x ↔ I.NEq (fun y => I.LV y ∧ I.IEXT p x y ∧ I.ICEXT d y) n

end Sec5b

/-! ## Section 5.7: Table 5.7, Semantic Conditions for Datatype Restrictions -/

section Sec57
variable {DS : DatatypeSpec} (D : DatatypeMap DS.DV) (I : Interp DS)

/-- Section 5.7: "IFS(d) := { ( I(F) , v ) | ( F , v ) ∈ FS(d) }, where d is a datatype".
For an individual d, the datatypes of D denoted by d are those named by some u with
IS(u) = d (see `DConds.IS_dt`). `IFS d f v` reads "( f , v ) ∈ IFS(d)". -/
def IFS (d f v : I.U) : Prop :=
  ∃ u dd F v', D u = some dd ∧ I.IS u = d ∧ dd.FS F v' ∧ I.IS F = f ∧ v = I.dv v'

/-- Section 5.7: "IF2V(d)(( I(F) , v )) := F2V(d)(( F , v ))". `IF2V d f v x` reads
"x ∈ IF2V(d)(( f , v ))". Read as a relation: if two facet IRIs denote the same individual,
their F2V sets are united (the document's functional notation is then ill-defined, see
Observation 4). -/
def IF2V (d f v x : I.U) : Prop :=
  ∃ u dd F v' x', D u = some dd ∧ I.IS u = d ∧ dd.FS F v' ∧ I.IS F = f ∧ v = I.dv v' ∧
    dd.F2V F v' x' ∧ x = I.dv x'

/-- Table 5.7, the single row: "s sequence of z1 , … , zn ∈ IR , f1 , … , fn ∈ IP , ( z , d )
∈ IEXT(I(owl:onDatatype)) , ( z , s ) ∈ IEXT(I(owl:withRestrictions)) , ( z1 , v1 ) ∈
IEXT(f1) , … , ( zn , vn ) ∈ IEXT(fn) | f1 , … , fn ∈ IODP , v1 , … , vn ∈ LV , ( f1 , v1 )
, … , ( fn , vn ) ∈ IFS(d) , ICEXT(z) = ICEXT(d) ∩ IF2V(d)(( f1 , v1 )) ∩ … ∩ IF2V(d)(( fn
, vn ))". The aligned choices (zk, fk, vk) are the list `rs`; fk and vk are universally
quantified, as the conventions on unscoped variables prescribe (see Observation 2). -/
def Table57 : Prop :=
  ∀ z d s (rs : List (I.U × I.U × I.U)),
    I.IsSeq s (rs.map (·.1)) → (∀ r ∈ rs, I.IP r.2.1) →
    I.ext (owl .onDatatype) z d → I.ext (owl .withRestrictions) z s →
    (∀ r ∈ rs, I.IEXT r.2.1 r.1 r.2.2) →
    (∀ r ∈ rs, I.IODP r.2.1 ∧ I.LV r.2.2 ∧ IFS D I d r.2.1 r.2.2) ∧
      ∀ x, I.ICEXT z x ↔ I.ICEXT d x ∧ ∀ r ∈ rs, IF2V D I d r.2.1 r.2.2 x

end Sec57

section Sec58
variable {DS : DatatypeSpec} (I : Interp DS)

/-! ## Section 5.8: Table 5.8, Semantic Conditions for the RDFS Vocabulary -/

/-- Table 5.8, all rows ("iff" conditions that strengthen the RDFS "if-then" conditions). -/
structure Table58 : Prop where
  /-- "( c1 , c2 ) ∈ IEXT(I(rdfs:subClassOf)) iff c1 , c2 ∈ IC , ICEXT(c1) ⊆ ICEXT(c2)" -/
  subClassOf : ∀ c1 c2, I.ext (rdfs .subClassOf) c1 c2 ↔
    I.IC c1 ∧ I.IC c2 ∧ ∀ x, I.ICEXT c1 x → I.ICEXT c2 x
  /-- "( p1 , p2 ) ∈ IEXT(I(rdfs:subPropertyOf)) iff p1 , p2 ∈ IP , IEXT(p1) ⊆ IEXT(p2)" -/
  subPropertyOf : ∀ p1 p2, I.ext (rdfs .subPropertyOf) p1 p2 ↔
    I.IP p1 ∧ I.IP p2 ∧ ∀ x y, I.IEXT p1 x y → I.IEXT p2 x y
  /-- "( p , c ) ∈ IEXT(I(rdfs:domain)) iff p ∈ IP , c ∈ IC , ∀ x , y : ( x , y ) ∈ IEXT(p)
  implies x ∈ ICEXT(c)" -/
  domain : ∀ p c, I.ext (rdfs .domain) p c ↔
    I.IP p ∧ I.IC c ∧ ∀ x y, I.IEXT p x y → I.ICEXT c x
  /-- "( p , c ) ∈ IEXT(I(rdfs:range)) iff p ∈ IP , c ∈ IC , ∀ x , y : ( x , y ) ∈ IEXT(p)
  implies y ∈ ICEXT(c)" -/
  range : ∀ p c, I.ext (rdfs .range) p c ↔
    I.IP p ∧ I.IC c ∧ ∀ x y, I.IEXT p x y → I.ICEXT c y

/-! ## Section 5.9: Table 5.9, Semantic Conditions for Equivalence and Disjointness -/

/-- Disjoint class extensions. -/
def Interp.DisjC (c1 c2 : I.U) : Prop := ∀ x, ¬ (I.ICEXT c1 x ∧ I.ICEXT c2 x)
/-- Disjoint property extensions. -/
def Interp.DisjP (p1 p2 : I.U) : Prop := ∀ x y, ¬ (I.IEXT p1 x y ∧ I.IEXT p2 x y)

/-- Table 5.9, all rows. -/
structure Table59 : Prop where
  /-- "( a1 , a2 ) ∈ IEXT(I(owl:sameAs)) iff a1 = a2" -/
  sameAs : ∀ a1 a2, I.ext (owl .sameAs) a1 a2 ↔ a1 = a2
  /-- "( a1 , a2 ) ∈ IEXT(I(owl:differentFrom)) iff a1 ≠ a2" -/
  differentFrom : ∀ a1 a2, I.ext (owl .differentFrom) a1 a2 ↔ a1 ≠ a2
  /-- "( c1 , c2 ) ∈ IEXT(I(owl:equivalentClass)) iff c1 , c2 ∈ IC , ICEXT(c1) = ICEXT(c2)" -/
  equivalentClass : ∀ c1 c2, I.ext (owl .equivalentClass) c1 c2 ↔
    I.IC c1 ∧ I.IC c2 ∧ ∀ x, I.ICEXT c1 x ↔ I.ICEXT c2 x
  /-- "( c1 , c2 ) ∈ IEXT(I(owl:disjointWith)) iff c1 , c2 ∈ IC , ICEXT(c1) ∩ ICEXT(c2) = ∅" -/
  disjointWith : ∀ c1 c2, I.ext (owl .disjointWith) c1 c2 ↔ I.IC c1 ∧ I.IC c2 ∧ I.DisjC c1 c2
  /-- "( p1 , p2 ) ∈ IEXT(I(owl:equivalentProperty)) iff p1 , p2 ∈ IP , IEXT(p1) = IEXT(p2)" -/
  equivalentProperty : ∀ p1 p2, I.ext (owl .equivalentProperty) p1 p2 ↔
    I.IP p1 ∧ I.IP p2 ∧ ∀ x y, I.IEXT p1 x y ↔ I.IEXT p2 x y
  /-- "( p1 , p2 ) ∈ IEXT(I(owl:propertyDisjointWith)) iff p1 , p2 ∈ IP , IEXT(p1) ∩ IEXT(p2)
  = ∅" -/
  propertyDisjointWith : ∀ p1 p2, I.ext (owl .propertyDisjointWith) p1 p2 ↔
    I.IP p1 ∧ I.IP p2 ∧ I.DisjP p1 p2
  /-- "if s sequence of c1 , … , cn ∈ IR then ( c , s ) ∈ IEXT(I(owl:disjointUnionOf)) iff c
  , c1 , … , cn ∈ IC , ICEXT(c) = ICEXT(c1) ∪ … ∪ ICEXT(cn) , ICEXT(cj) ∩ ICEXT(ck) = ∅ for
  each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k" -/
  disjointUnionOf : ∀ c s cs, I.IsSeq s cs →
    (I.ext (owl .disjointUnionOf) c s ↔
      I.IC c ∧ (∀ ci ∈ cs, I.IC ci) ∧ (∀ x, I.ICEXT c x ↔ ∃ ci ∈ cs, I.ICEXT ci x) ∧
        cs.Pairwise I.DisjC)

/-! ## Section 5.10: Table 5.10, Semantic Conditions for N-ary Disjointness -/

/-- Table 5.10, all rows (each axiom has an "if-then" row and an "if-then exists z ∈ IR"
row). -/
structure Table510 : Prop where
  /-- "s sequence of a1 , … , an ∈ IR , z ∈ ICEXT(I(owl:AllDifferent)) , ( z , s ) ∈
  IEXT(I(owl:members)) | aj ≠ ak for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k" -/
  allDifferent_members : ∀ z s as, I.IsSeq s as → I.cext (owl .AllDifferent) z →
    I.ext (owl .members) z s → Distinct as
  /-- "s sequence of a1 , … , an ∈ IR , aj ≠ ak … | exists z ∈ IR : z ∈
  ICEXT(I(owl:AllDifferent)) , ( z , s ) ∈ IEXT(I(owl:members))" -/
  allDifferent_members_ex : ∀ s as, I.IsSeq s as → Distinct as →
    ∃ z, I.cext (owl .AllDifferent) z ∧ I.ext (owl .members) z s
  /-- the same with owl:distinctMembers, "if-then" -/
  allDifferent_distinctMembers : ∀ z s as, I.IsSeq s as → I.cext (owl .AllDifferent) z →
    I.ext (owl .distinctMembers) z s → Distinct as
  /-- the same with owl:distinctMembers, "if-then exists" -/
  allDifferent_distinctMembers_ex : ∀ s as, I.IsSeq s as → Distinct as →
    ∃ z, I.cext (owl .AllDifferent) z ∧ I.ext (owl .distinctMembers) z s
  /-- "s sequence of c1 , … , cn ∈ IR , z ∈ ICEXT(I(owl:AllDisjointClasses)) , ( z , s ) ∈
  IEXT(I(owl:members)) | c1 , … , cn ∈ IC , ICEXT(cj) ∩ ICEXT(ck) = ∅ for … j ≠ k" -/
  allDisjointClasses : ∀ z s cs, I.IsSeq s cs → I.cext (owl .AllDisjointClasses) z →
    I.ext (owl .members) z s → (∀ c ∈ cs, I.IC c) ∧ cs.Pairwise I.DisjC
  /-- "s sequence of c1 , … , cn ∈ IC , ICEXT(cj) ∩ ICEXT(ck) = ∅ … | exists z ∈ IR : z ∈
  ICEXT(I(owl:AllDisjointClasses)) , ( z , s ) ∈ IEXT(I(owl:members))" -/
  allDisjointClasses_ex : ∀ s cs, I.IsSeq s cs → (∀ c ∈ cs, I.IC c) → cs.Pairwise I.DisjC →
    ∃ z, I.cext (owl .AllDisjointClasses) z ∧ I.ext (owl .members) z s
  /-- "s sequence of p1 , … , pn ∈ IR , z ∈ ICEXT(I(owl:AllDisjointProperties)) , ( z , s ) ∈
  IEXT(I(owl:members)) | p1 , … , pn ∈ IP , IEXT(pj) ∩ IEXT(pk) = ∅ for … j ≠ k" -/
  allDisjointProperties : ∀ z s ps, I.IsSeq s ps → I.cext (owl .AllDisjointProperties) z →
    I.ext (owl .members) z s → (∀ p ∈ ps, I.IP p) ∧ ps.Pairwise I.DisjP
  /-- "s sequence of p1 , … , pn ∈ IP , IEXT(pj) ∩ IEXT(pk) = ∅ … | exists z ∈ IR : z ∈
  ICEXT(I(owl:AllDisjointProperties)) , ( z , s ) ∈ IEXT(I(owl:members))" -/
  allDisjointProperties_ex : ∀ s ps, I.IsSeq s ps → (∀ p ∈ ps, I.IP p) →
    ps.Pairwise I.DisjP →
    ∃ z, I.cext (owl .AllDisjointProperties) z ∧ I.ext (owl .members) z s

/-! ## Section 5.11: Table 5.11, Semantic Conditions for Sub Property Chains -/

/-- "( y0 , y1 ) ∈ IEXT(p1) and … and ( yn-1 , yn ) ∈ IEXT(pn)". For n = 0 the chain is
empty and relates y0 to itself only. -/
def Interp.Chain : List I.U → I.U → I.U → Prop
  | [], y0, yn => y0 = yn
  | p :: ps, y0, yn => ∃ y1, I.IEXT p y0 y1 ∧ Chain ps y1 yn

/-- Table 5.11: "if s sequence of p1 , … , pn ∈ IR then ( p , s ) ∈
IEXT(I(owl:propertyChainAxiom)) iff p ∈ IP , p1 , … , pn ∈ IP , ∀ y0 , … , yn : ( y0 , y1 ) ∈
IEXT(p1) and … and ( yn-1 , yn ) ∈ IEXT(pn) implies ( y0 , yn ) ∈ IEXT(p)" -/
def Table511 : Prop :=
  ∀ p s ps, I.IsSeq s ps →
    (I.ext (owl .propertyChainAxiom) p s ↔
      I.IP p ∧ (∀ q ∈ ps, I.IP q) ∧ ∀ y0 yn, I.Chain ps y0 yn → I.IEXT p y0 yn)

/-! ## Section 5.12: Table 5.12, Semantic Conditions for Inverse Properties -/

/-- Table 5.12: "( p1 , p2 ) ∈ IEXT(I(owl:inverseOf)) iff p1 , p2 ∈ IP , IEXT(p1) = { ( x , y )
| ( y , x ) ∈ IEXT(p2) }" -/
def Table512 : Prop :=
  ∀ p1 p2, I.ext (owl .inverseOf) p1 p2 ↔
    I.IP p1 ∧ I.IP p2 ∧ ∀ x y, I.IEXT p1 x y ↔ I.IEXT p2 y x

/-! ## Section 5.13: Table 5.13, Semantic Conditions for Property Characteristics -/

/-- Table 5.13, all rows. -/
structure Table513 : Prop where
  /-- "p ∈ ICEXT(I(owl:FunctionalProperty)) iff p ∈ IP , ∀ x , y1 , y2 : ( x , y1 ) ∈ IEXT(p)
  and ( x , y2 ) ∈ IEXT(p) implies y1 = y2" -/
  functional : ∀ p, I.cext (owl .FunctionalProperty) p ↔
    I.IP p ∧ ∀ x y1 y2, I.IEXT p x y1 → I.IEXT p x y2 → y1 = y2
  /-- "p ∈ ICEXT(I(owl:InverseFunctionalProperty)) iff p ∈ IP , ∀ x1 , x2 , y : ( x1 , y ) ∈
  IEXT(p) and ( x2 , y ) ∈ IEXT(p) implies x1 = x2" -/
  inverseFunctional : ∀ p, I.cext (owl .InverseFunctionalProperty) p ↔
    I.IP p ∧ ∀ x1 x2 y, I.IEXT p x1 y → I.IEXT p x2 y → x1 = x2
  /-- "p ∈ ICEXT(I(owl:ReflexiveProperty)) iff p ∈ IP , ∀ x : ( x , x ) ∈ IEXT(p)" -/
  reflexive : ∀ p, I.cext (owl .ReflexiveProperty) p ↔ I.IP p ∧ ∀ x, I.IEXT p x x
  /-- "p ∈ ICEXT(I(owl:IrreflexiveProperty)) iff p ∈ IP , ∀ x : ( x , x ) ∉ IEXT(p)" -/
  irreflexive : ∀ p, I.cext (owl .IrreflexiveProperty) p ↔ I.IP p ∧ ∀ x, ¬ I.IEXT p x x
  /-- "p ∈ ICEXT(I(owl:SymmetricProperty)) iff p ∈ IP , ∀ x , y : ( x , y ) ∈ IEXT(p) implies
  ( y , x ) ∈ IEXT(p)" -/
  symmetric : ∀ p, I.cext (owl .SymmetricProperty) p ↔
    I.IP p ∧ ∀ x y, I.IEXT p x y → I.IEXT p y x
  /-- "p ∈ ICEXT(I(owl:AsymmetricProperty)) iff p ∈ IP , ∀ x , y : ( x , y ) ∈ IEXT(p) implies
  ( y , x ) ∉ IEXT(p)" -/
  asymmetric : ∀ p, I.cext (owl .AsymmetricProperty) p ↔
    I.IP p ∧ ∀ x y, I.IEXT p x y → ¬ I.IEXT p y x
  /-- "p ∈ ICEXT(I(owl:TransitiveProperty)) iff p ∈ IP , ∀ x , y , z : ( x , y ) ∈ IEXT(p) and
  ( y , z ) ∈ IEXT(p) implies ( x , z ) ∈ IEXT(p)" -/
  transitive : ∀ p, I.cext (owl .TransitiveProperty) p ↔
    I.IP p ∧ ∀ x y z, I.IEXT p x y → I.IEXT p y z → I.IEXT p x z

/-! ## Section 5.14: Table 5.14, Semantic Conditions for Keys -/

/-- Table 5.14: "if s sequence of p1 , … , pn ∈ IR then ( c , s ) ∈ IEXT(I(owl:hasKey)) iff c
∈ IC , p1 , … , pn ∈ IP , ∀ x , y , z1 , … , zn : if x ∈ ICEXT(c) and y ∈ ICEXT(c) and ( x ,
zk ) ∈ IEXT(pk) and ( y , zk ) ∈ IEXT(pk) for each 1 ≤ k ≤ n then x = y" -/
def Table514 : Prop :=
  ∀ c s ps, I.IsSeq s ps →
    (I.ext (owl .hasKey) c s ↔
      I.IC c ∧ (∀ p ∈ ps, I.IP p) ∧
        ∀ x y zs, I.ICEXT c x → I.ICEXT c y →
          All2 (fun p z => I.IEXT p x z ∧ I.IEXT p y z) ps zs → x = y)

/-! ## Section 5.15: Table 5.15, Semantic Conditions for Negative Property Assertions -/

/-- Table 5.15, all rows. -/
structure Table515 : Prop where
  /-- "( z , a1 ) ∈ IEXT(I(owl:sourceIndividual)) , ( z , p ) ∈ IEXT(I(owl:assertionProperty))
  , ( z , a2 ) ∈ IEXT(I(owl:targetIndividual)) | ( a1 , a2 ) ∉ IEXT(p)" -/
  npa_individual : ∀ z a1 p a2, I.ext (owl .sourceIndividual) z a1 →
    I.ext (owl .assertionProperty) z p → I.ext (owl .targetIndividual) z a2 → ¬ I.IEXT p a1 a2
  /-- "a1 ∈ IR , p ∈ IP , a2 ∈ IR , ( a1 , a2 ) ∉ IEXT(p) | exists z ∈ IR : ( z , a1 ) ∈
  IEXT(I(owl:sourceIndividual)) , ( z , p ) ∈ IEXT(I(owl:assertionProperty)) , ( z , a2 ) ∈
  IEXT(I(owl:targetIndividual))" -/
  npa_individual_ex : ∀ a1 p a2, I.IP p → ¬ I.IEXT p a1 a2 →
    ∃ z, I.ext (owl .sourceIndividual) z a1 ∧ I.ext (owl .assertionProperty) z p ∧
      I.ext (owl .targetIndividual) z a2
  /-- "( z , a ) ∈ IEXT(I(owl:sourceIndividual)) , ( z , p ) ∈ IEXT(I(owl:assertionProperty)) ,
  ( z , v ) ∈ IEXT(I(owl:targetValue)) | p ∈ IODP , ( a , v ) ∉ IEXT(p)" -/
  npa_value : ∀ z a p v, I.ext (owl .sourceIndividual) z a →
    I.ext (owl .assertionProperty) z p → I.ext (owl .targetValue) z v →
    I.IODP p ∧ ¬ I.IEXT p a v
  /-- "a ∈ IR , p ∈ IODP , v ∈ LV , ( a , v ) ∉ IEXT(p) | exists z ∈ IR : ( z , a ) ∈
  IEXT(I(owl:sourceIndividual)) , ( z , p ) ∈ IEXT(I(owl:assertionProperty)) , ( z , v ) ∈
  IEXT(I(owl:targetValue))" -/
  npa_value_ex : ∀ a p v, I.IODP p → I.LV v → ¬ I.IEXT p a v →
    ∃ z, I.ext (owl .sourceIndividual) z a ∧ I.ext (owl .assertionProperty) z p ∧
      I.ext (owl .targetValue) z v

end Sec58

/-! ## All of Section 5 -/

/-- Section 5: all the OWL 2 RDF-Based semantic conditions. "The complete set of semantic
conditions ... is the combination of the semantic conditions presented here and the
semantic conditions for Simple Entailment, RDF, RDFS and D-Entailment" (the latter are in
`DInterp`). `tupleExt` interprets the tuples of the owl:onProperties rows. -/
structure Sec5 {DS : DatatypeSpec} (D : DatatypeMap DS.DV) (I : Interp DS)
    (tupleExt : I.U → List I.U → Prop) : Prop where
  t51 : Table51 I
  t52 : Table52 I
  t53 : Table53 I
  t54 : Table54 I
  t55 : Table55 I
  t56 : Table56 I tupleExt
  t57 : Table57 D I
  t58 : Table58 I
  t59 : Table59 I
  t510 : Table510 I
  t511 : Table511 I
  t512 : Table512 I
  t513 : Table513 I
  t514 : Table514 I
  t515 : Table515 I

/-! ## Definitions 4.2 - 4.5 -/

section Defs
variable {DS : DatatypeSpec} {D : DatatypeMap DS.DV}

/-- Definition 4.2 (OWL 2 RDF-Based Interpretation): "Let D be an OWL 2 RDF-Based datatype
map, and let V be a vocabulary that includes the RDF and RDFS vocabularies and the OWL 2
RDF-Based vocabulary together with all the datatype and facet names listed in Section 3. An
OWL 2 RDF-Based interpretation ... of V with respect to D is a D-interpretation of V with
respect to D that meets all the extra semantic conditions given in Section 5." The
datatype-map hypothesis is carried by `IsOwl2DatatypeMap` at each use. `tupleExt` must agree
with ICEXT on 1-tuples and is otherwise unconstrained (Observation 3). -/
def IsOwl2Interp (I : DInterp DS D) : Prop :=
  (∀ u, isOwl2RequiredVocab u = true → I.V (.iri u)) ∧
  ∃ tupleExt : I.U → List I.U → Prop,
    (∀ c y, tupleExt c [y] ↔ I.ICEXT c y) ∧ Sec5 D I.toInterp tupleExt

/-- Definition 4.3 (OWL 2 RDF-Based Satisfaction): "I OWL 2 RDF-Based satisfies G with
respect to V and D if and only if I is an OWL 2 RDF-Based interpretation of V with respect to
D that satisfies G as a D-interpretation of V with respect to D". -/
def Owl2Satisfies (I : DInterp DS D) (G : Graph) : Prop :=
  IsOwl2Interp I ∧ I.satisfies G

/-- A collection of RDF graphs (Definitions 4.4, 4.5). -/
def GraphColl := Graph → Prop

/-- Definition 4.4 (OWL 2 RDF-Based Consistency): "S is OWL 2 RDF-Based consistent with
respect to D if and only if there is some OWL 2 RDF-Based interpretation I with respect to D
of some vocabulary V ... such that I OWL 2 RDF-Based satisfies all the RDF graphs in S".
(Universes are restricted to `Type`.) -/
def Owl2Consistent (D : DatatypeMap DS.DV) (S : GraphColl) : Prop :=
  ∃ I : DInterp DS D, IsOwl2Interp I ∧ ∀ G, S G → Owl2Satisfies I G

/-- Definition 4.5 (OWL 2 RDF-Based Entailment): "S1 OWL 2 RDF-Based entails S2 with respect
to D if and only if for every OWL 2 RDF-Based interpretation I with respect to D of any
vocabulary V ... If I OWL 2 RDF-Based satisfies all the RDF graphs in S1 with respect to V
and D, then I OWL 2 RDF-Based satisfies all the RDF graphs in S2 with respect to V and D." -/
def Owl2Entails (D : DatatypeMap DS.DV) (S1 S2 : GraphColl) : Prop :=
  ∀ I : DInterp DS D, IsOwl2Interp I →
    (∀ G, S1 G → Owl2Satisfies I G) → ∀ G, S2 G → Owl2Satisfies I G

/-- Entailment between single graphs. -/
def Owl2EntailsG (D : DatatypeMap DS.DV) (G1 G2 : Graph) : Prop :=
  Owl2Entails D (fun G => G = G1) (fun G => G = G2)

/-- Entailment and consistency are related in the expected way: an inconsistent collection
entails everything. -/
theorem entails_of_inconsistent {D : DatatypeMap DS.DV} {S1 : GraphColl}
    (h : ¬ Owl2Consistent D S1) (S2 : GraphColl) : Owl2Entails D S1 S2 := by
  intro I hI h1
  exact absurd ⟨I, hI, h1⟩ h

/-- Entailment is reflexive and transitive. -/
theorem entails_refl (D : DatatypeMap DS.DV) (S : GraphColl) : Owl2Entails D S S :=
  fun _ _ h => h

theorem entails_trans {D : DatatypeMap DS.DV} {S1 S2 S3 : GraphColl}
    (h12 : Owl2Entails D S1 S2) (h23 : Owl2Entails D S2 S3) : Owl2Entails D S1 S3 :=
  fun I hI h1 => h23 I hI (h12 I hI h1)

/-- Monotonicity: a larger premise collection entails at least as much. -/
theorem entails_mono {D : DatatypeMap DS.DV} {S1 S1' S2 : GraphColl}
    (hsub : ∀ G, S1 G → S1' G) (h : Owl2Entails D S1 S2) : Owl2Entails D S1' S2 :=
  fun I hI h1 => h I hI (fun G hG => h1 G (hsub G hG))

end Defs

end Owl2Verify.SemWeb.Full.OwlRdfBasedFull
