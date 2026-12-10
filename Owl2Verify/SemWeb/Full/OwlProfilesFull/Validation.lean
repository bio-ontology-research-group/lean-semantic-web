/-
OWL 2 Profiles (Second Edition) -- complete Lean translation, part 6: validation.
* Grammar checks: the feature lists of Sections 2.1, 3.1 (Table 1), 4.1 (Table 2); the statement
  of Section 1 that "none of the profiles is a subset of another"; 4.1 "OWL 2 RL supports all
  axioms of OWL 2 apart from ... DisjointUnion and ... ReflexiveObjectProperty".
* Rule interpreter checks on small graphs, one per kind of rule item.
* Reproduction of the earlier audit's findings PROF-1, PROF-2, PROF-3 against this full model.
-/
import Owl2Verify.SemWeb.Full.OwlProfilesFull.PR1

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull
namespace Validation

/-- Section 11 of the Structural Specification is a parameter; examples use the trivial one
(every example ontology below is small enough to satisfy Section 11 by inspection). -/
def noS11 : Ontology → Bool := fun _ => true

/-- An ontology from a list of axioms. -/
def ont (ax : List Axiom) : Ontology := { axioms := ax }

/-- Named class. -/
abbrev C (s : String) : ClassExpression := .class s
/-- Named object property. -/
abbrev P (s : String) : ObjectPropertyExpression := .prop s
/-- Named individual. -/
abbrev I (s : String) : Individual := .named s

/-! ## Section 1: "none of the profiles is a subset of another" -/

/-- In EL only: SubClassOf(:A ObjectHasSelf(:p)). -/
def oEL : Ontology := ont [.subClassOf (C ":A") (.objectHasSelf (P ":p"))]
/-- In QL and EL, not RL: SubClassOf(:A ObjectSomeValuesFrom(:p :B)). -/
def oQL : Ontology := ont [.subClassOf (C ":A") (.objectSomeValuesFrom (P ":p") (C ":B"))]
/-- In QL only: SubClassOf(:A ObjectComplementOf(:B)) and an inverse property. -/
def oQL2 : Ontology := ont [.subClassOf (C ":A") (.objectComplementOf (C ":B")),
  .subObjectPropertyOf (.ope (.inverseOf ":p")) (P ":q")]
/-- In RL only: SubClassOf(:A ObjectAllValuesFrom(:p :B)). -/
def oRL : Ontology := ont [.subClassOf (C ":A") (.objectAllValuesFrom (P ":p") (C ":B"))]

theorem profiles_not_nested :
    (inEL noS11 oEL, inQL noS11 oEL, inRL noS11 oEL) = (true, false, false) ∧
    (inEL noS11 oQL, inQL noS11 oQL, inRL noS11 oQL) = (true, true, false) ∧
    (inEL noS11 oQL2, inQL noS11 oQL2, inRL noS11 oQL2) = (false, true, true) ∧
    (inEL noS11 oRL, inQL noS11 oRL, inRL noS11 oRL) = (false, false, true) := by decide

/-! ## Section 2.1: OWL 2 EL feature overview -/

/-- 2.1 "the following types of class restrictions are supported": one instance of each. -/
theorem el_supported_class_expressions :
    [elCE (.objectSomeValuesFrom (P ":p") (C ":A")),
     elCE (.dataSomeValuesFrom [":d"] (.datatype "xsd:integer")),
     elCE (.objectHasValue (P ":p") (I ":a")),
     elCE (.dataHasValue ":d" (Literal.typed "5" "xsd:integer")),
     elCE (.objectHasSelf (P ":p")),
     elCE (.objectOneOf [I ":a"]),
     elDataRange (.dataOneOf [Literal.plain "x"]),
     elCE (.objectIntersectionOf [C ":A", C ":B"]),
     elDataRange (.dataIntersectionOf [.datatype "xsd:integer", .datatype "xsd:decimal"])].all id
      = true := by decide

/-- 2.1 "The following constructs are not supported in OWL 2 EL": universal quantification,
cardinality restrictions, disjunction, negation, enumerations of more than one element. -/
theorem el_unsupported_class_expressions (p : ObjectPropertyExpression) (c : ClassExpression)
    (n : Nat) (oc : Option ClassExpression) (d : String) (ds : List String) (r : DataRange)
    (or : Option DataRange) (cs : List ClassExpression) (rs : List DataRange) :
    elCE (.objectAllValuesFrom p c) = false ∧ elCE (.dataAllValuesFrom ds r) = false ∧
    elCE (.objectMaxCardinality n p oc) = false ∧ elCE (.objectMinCardinality n p oc) = false ∧
    elCE (.objectExactCardinality n p oc) = false ∧ elCE (.dataMaxCardinality n d or) = false ∧
    elCE (.dataMinCardinality n d or) = false ∧ elCE (.dataExactCardinality n d or) = false ∧
    elCE (.objectUnionOf cs) = false ∧ elDataRange (.dataUnionOf rs) = false ∧
    elCE (.objectComplementOf c) = false ∧
    elCE (.objectOneOf [I ":a", I ":b"]) = false ∧
    elDataRange (.dataOneOf [Literal.plain "x", Literal.plain "y"]) = false := by
  simp [elCE, elDataRange, isNamed]

/-- 2.1 unsupported axioms: DisjointUnion, DisjointObjectProperties, DisjointDataProperties,
IrreflexiveObjectProperty, InverseObjectProperties, Functional and InverseFunctional object
properties, Symmetric and Asymmetric object properties. -/
theorem el_unsupported_axioms (c : String) (cs : List ClassExpression)
    (ps : List ObjectPropertyExpression) (ds : List String) (p q : ObjectPropertyExpression) :
    elAxiom (.disjointUnion c cs) = false ∧ elAxiom (.disjointObjectProperties ps) = false ∧
    elAxiom (.disjointDataProperties ds) = false ∧
    elAxiom (.irreflexiveObjectProperty p) = false ∧
    elAxiom (.inverseObjectProperties p q) = false ∧
    elAxiom (.functionalObjectProperty p) = false ∧
    elAxiom (.inverseFunctionalObjectProperty p) = false ∧
    elAxiom (.symmetricObjectProperty p) = false ∧
    elAxiom (.asymmetricObjectProperty p) = false := by
  simp [elAxiom]

/-- 2.2.1/2.2.2: no anonymous individuals and no inverse properties in EL. -/
theorem el_no_anonymous_no_inverse :
    elAxiom (.classAssertion (C ":A") (.anon "b")) = false ∧
    elAxiom (.objectPropertyDomain (.inverseOf ":p") (C ":A")) = false ∧
    elAxiom (.dataPropertyRange ":d" (.datatype "xsd:double")) = false ∧
    elAxiom (.dataPropertyRange ":d" (.datatype "xsd:integer")) = true := by decide

/-! ## Section 3.1, Table 1: OWL 2 QL positions -/

/-- Table 1, subclass column: a class, ObjectSomeValuesFrom with owl:Thing,
DataSomeValuesFrom; superclass column adds intersection, negation and existential to a class. -/
theorem ql_table1 :
    [qlSub (C ":A"), qlSub (.objectSomeValuesFrom (.inverseOf ":p") (C "owl:Thing")),
     qlSub (.dataSomeValuesFrom [":d"] (.datatype "xsd:integer")),
     qlSuper (.objectIntersectionOf [C ":A", .objectComplementOf (C ":B")]),
     qlSuper (.objectSomeValuesFrom (P ":p") (C ":B"))].all id = true ∧
    [qlSub (.objectSomeValuesFrom (P ":p") (C ":B")),
     qlSub (.objectIntersectionOf [C ":A", C ":B"]),
     qlSuper (.objectSomeValuesFrom (P ":p") (.objectSomeValuesFrom (P ":q") (C ":B"))),
     qlSuper (.objectHasSelf (P ":p")),
     qlSuper (.objectComplementOf (.objectComplementOf (C ":B")))].any id = false := by
  decide

/-- 3.1: SameIndividual, negative assertions, keys, chains, transitivity, functionality are not
in QL. -/
theorem ql_unsupported_axioms :
    [qlAxiom (.sameIndividual [I ":a", I ":b"]),
     qlAxiom (.negativeObjectPropertyAssertion (P ":p") (I ":a") (I ":b")),
     qlAxiom (.negativeDataPropertyAssertion ":d" (I ":a") (Literal.plain "x")),
     qlAxiom (.hasKey (C ":A") [P ":p"] []),
     qlAxiom (.subObjectPropertyOf (.chain [P ":p", P ":q"]) (P ":r")),
     qlAxiom (.transitiveObjectProperty (P ":p")),
     qlAxiom (.functionalObjectProperty (P ":p")),
     qlAxiom (.inverseFunctionalObjectProperty (P ":p")),
     qlAxiom (.functionalDataProperty ":d"),
     qlAxiom (.disjointUnion ":A" [C ":B", C ":C"]),
     qlAxiom (.classAssertion (.objectSomeValuesFrom (P ":p") (C "owl:Thing")) (I ":a"))].any id
      = false := by decide

/-- Observation O4: Section 3.1 lists "irreflexive properties (IrreflexiveObjectProperty)" among
the supported axioms, but the grammar of 3.2.5 and 6.2 has no IrreflexiveObjectProperty. The
literal grammar rejects it; the feature-list reading accepts it. -/
theorem ql_irreflexive_divergence :
    qlAxiom (.irreflexiveObjectProperty (P ":p")) = false ∧
    qlAxiomG true (.irreflexiveObjectProperty (P ":p")) = true := by decide

/-! ## Section 4.1, Table 2: OWL 2 RL positions -/

/-- Table 2, subclass column. -/
theorem rl_table2_sub :
    [rlSub (C ":A"), rlSub (.objectOneOf [I ":a", .anon "b"]),
     rlSub (.objectIntersectionOf [C ":A", C ":B"]), rlSub (.objectUnionOf [C ":A", C ":B"]),
     rlSub (.objectSomeValuesFrom (P ":p") (C ":B")),
     rlSub (.objectSomeValuesFrom (P ":p") (C "owl:Thing")),
     rlSub (.dataSomeValuesFrom [":d"] (.datatype "xsd:integer")),
     rlSub (.objectHasValue (P ":p") (I ":a")),
     rlSub (.dataHasValue ":d" (Literal.plain "x"))].all id = true ∧
    rlSub (C "owl:Thing") = false := by decide

/-- Table 2, superclass column. -/
theorem rl_table2_super :
    [rlSuper (C ":A"), rlSuper (.objectIntersectionOf [C ":A", C ":B"]),
     rlSuper (.objectComplementOf (C ":B")),
     rlSuper (.objectAllValuesFrom (P ":p") (C ":B")),
     rlSuper (.objectHasValue (P ":p") (I ":a")),
     rlSuper (.objectMaxCardinality 0 (P ":p") none),
     rlSuper (.objectMaxCardinality 1 (P ":p") (some (C ":B"))),
     rlSuper (.objectMaxCardinality 1 (P ":p") (some (C "owl:Thing"))),
     rlSuper (.dataAllValuesFrom [":d"] (.datatype "xsd:integer")),
     rlSuper (.dataHasValue ":d" (Literal.plain "x")),
     rlSuper (.dataMaxCardinality 1 ":d" (some (.datatype "xsd:integer")))].all id = true ∧
    [rlSuper (C "owl:Thing"), rlSuper (.objectMaxCardinality 2 (P ":p") none),
     rlSuper (.objectSomeValuesFrom (P ":p") (C ":B")),
     rlSuper (.objectUnionOf [C ":A", C ":B"]),
     rlSuper (.objectAllValuesFrom (P ":p") (C "owl:Thing"))].any id = false := by decide

/-- 4.1: "OWL 2 RL supports all axioms of OWL 2 apart from disjoint unions of classes
(DisjointUnion) and reflexive object property axioms (ReflexiveObjectProperty)": both are
rejected for all arguments, and every other axiom type has an accepted instance. -/
theorem rl_axiom_coverage (c : String) (cs : List ClassExpression)
    (p : ObjectPropertyExpression) :
    rlAxiom (.disjointUnion c cs) = false ∧ rlAxiom (.reflexiveObjectProperty p) = false ∧
    [rlAxiom (.declaration (.class ":A")),
     rlAxiom (.subClassOf (C ":A") (C ":B")), rlAxiom (.equivalentClasses [C ":A", C ":B"]),
     rlAxiom (.disjointClasses [C ":A", C ":B"]),
     rlAxiom (.subObjectPropertyOf (.chain [P ":p", P ":q"]) (P ":r")),
     rlAxiom (.equivalentObjectProperties [P ":p", P ":q"]),
     rlAxiom (.disjointObjectProperties [P ":p", P ":q"]),
     rlAxiom (.inverseObjectProperties (P ":p") (P ":q")),
     rlAxiom (.objectPropertyDomain (P ":p") (C ":A")),
     rlAxiom (.objectPropertyRange (P ":p") (C ":A")),
     rlAxiom (.functionalObjectProperty (P ":p")),
     rlAxiom (.inverseFunctionalObjectProperty (P ":p")),
     rlAxiom (.irreflexiveObjectProperty (P ":p")),
     rlAxiom (.symmetricObjectProperty (P ":p")),
     rlAxiom (.asymmetricObjectProperty (P ":p")),
     rlAxiom (.transitiveObjectProperty (P ":p")),
     rlAxiom (.subDataPropertyOf ":d" ":e"), rlAxiom (.equivalentDataProperties [":d", ":e"]),
     rlAxiom (.disjointDataProperties [":d", ":e"]),
     rlAxiom (.dataPropertyDomain ":d" (C ":A")),
     rlAxiom (.dataPropertyRange ":d" (.datatype "xsd:integer")),
     rlAxiom (.functionalDataProperty ":d"),
     rlAxiom (.datatypeDefinition ":dt" (.datatype "xsd:integer")),
     rlAxiom (.hasKey (C ":A") [P ":p"] [":d"]),
     rlAxiom (.sameIndividual [I ":a", I ":b"]), rlAxiom (.differentIndividuals [I ":a", I ":b"]),
     rlAxiom (.classAssertion (C ":A") (I ":a")),
     rlAxiom (.objectPropertyAssertion (P ":p") (I ":a") (I ":b")),
     rlAxiom (.negativeObjectPropertyAssertion (P ":p") (I ":a") (I ":b")),
     rlAxiom (.dataPropertyAssertion ":d" (I ":a") (Literal.plain "x")),
     rlAxiom (.negativeDataPropertyAssertion ":d" (I ":a") (Literal.plain "x")),
     rlAxiom (.annotationAssertion "rdfs:label" (.iri ":A") (.lit (Literal.plain "A"))),
     rlAxiom (.subAnnotationPropertyOf ":ap" ":aq"),
     rlAxiom (.annotationPropertyDomain ":ap" ":A"),
     rlAxiom (.annotationPropertyRange ":ap" ":A")].all id = true := by
  refine ⟨by simp [rlAxiom], by simp [rlAxiom], by decide⟩

/-- 4.2.1: owl:real is forbidden in RL, owl:topObjectProperty is not supported. -/
theorem rl_entities :
    rlAxiom (.dataPropertyRange ":d" (.datatype "owl:real")) = false ∧
    rlAxiom (.objectPropertyDomain (P "owl:topObjectProperty") (C ":A")) = false ∧
    rlAxiom (.dataPropertyRange ":d" (.datatype "xsd:double")) = true := by decide

/-! ## A toy datatype map (an instance of the parameter, for the examples only) -/

/-- Data values of a few integer literals. -/
def toyValue (l : Literal) : Option Int :=
  if l.lang.isSome then none else
  if ["xsd:integer", "xsd:nonNegativeInteger", "xsd:decimal"].contains l.dt then
    match l.lex with
    | "0" => some 0 | "1" => some 1 | "5" => some 5 | "6" => some 6 | "05" => some 5
    | _ => none
  else none

/-- Value spaces of a few datatypes over the integers. -/
def toyD : DatatypeMap where
  V := Int
  deq := inferInstance
  value := toyValue
  mem d v := ["xsd:integer", "xsd:decimal", "rdfs:Literal"].contains d ||
    (d == "xsd:nonNegativeInteger" && decide (0 ≤ v))

/-! ## Interpreter checks on small graphs (one per kind of rule item) -/

/-- IRI term. -/
abbrev i (s : String) : Term := .iri s

/-- The rules of R with the given names. -/
def sub (ns : List String) : List Rule := rlRules.filter fun r => ns.contains r.name

theorem sub_subset (ns : List String) : ∀ r ∈ sub ns, r ∈ rlRules := by
  intro r hr; exact (List.mem_filter.mp hr).1

/-- A model of R is a model of every sub-list of R. -/
theorem RLModel.of_subset {D : DatatypeMap} {R R' : List Rule} {T : Triple → Prop}
    (h : ∀ r ∈ R', r ∈ R) (hM : RLModel D R T) : RLModel D R' T :=
  fun r hr => hM r (h r hr)

/-- Running a sub-list R' of R is sound for R. -/
theorem closure_sub_sound (D : DatatypeMap) {R R' : List Rule} (h : ∀ r ∈ R', r ∈ R)
    (n : Nat) (G : List Triple) :
    FOEntails D R G (closure D R' n ⟨G, false⟩).graph ∧
    ((closure D R' n ⟨G, false⟩).inconsistent = true → FOInconsistent D R G) := by
  refine ⟨fun T hM hG => (closure_sound (RLModel.of_subset h hM) n ⟨G, false⟩ hG (by simp)).1,
    fun hi => ?_⟩
  rintro ⟨T, hM, hG⟩
  exact (closure_sound (RLModel.of_subset h hM) n ⟨G, false⟩ hG (by simp)).2 hi

/-- Atoms only (cax-sco, scm-sco): subclass transitivity and inheritance. -/
theorem engine_cax_sco :
    let G : List Triple := [(i ":A", i "rdfs:subClassOf", i ":B"),
      (i ":B", i "rdfs:subClassOf", i ":C"), (i ":a", i "rdf:type", i ":A")]
    (closure toyD (sub ["cax-sco", "scm-sco"]) 3 ⟨G, false⟩).graph.contains
      (i ":a", i "rdf:type", i ":C") = true := by decide +kernel

/-- `all` item (cls-int1) and `member` item (cls-int2) on LIST[_:l, :A, :B]. -/
theorem engine_cls_int :
    let G : List Triple := [(i ":I", i "owl:intersectionOf", .bnode 1),
      (.bnode 1, i "rdf:first", i ":A"), (.bnode 1, i "rdf:rest", .bnode 2),
      (.bnode 2, i "rdf:first", i ":B"), (.bnode 2, i "rdf:rest", i "rdf:nil"),
      (i ":a", i "rdf:type", i ":A"), (i ":a", i "rdf:type", i ":B"),
      (i ":b", i "rdf:type", i ":I")]
    let s := closure toyD (sub ["cls-int1", "cls-int2"]) 2 ⟨G, false⟩
    s.graph.contains (i ":a", i "rdf:type", i ":I") = true ∧
    s.graph.contains (i ":b", i "rdf:type", i ":B") = true ∧
    s.graph.contains (i ":b", i "rdf:type", i ":I") = true := by decide +kernel

/-- `chain` item (prp-spo2): SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r). -/
theorem engine_prp_spo2 :
    let G : List Triple := [(i ":r", i "owl:propertyChainAxiom", .bnode 1),
      (.bnode 1, i "rdf:first", i ":p"), (.bnode 1, i "rdf:rest", .bnode 2),
      (.bnode 2, i "rdf:first", i ":q"), (.bnode 2, i "rdf:rest", i "rdf:nil"),
      (i ":a", i ":p", i ":b"), (i ":b", i ":q", i ":c")]
    (closure toyD (sub ["prp-spo2"]) 2 ⟨G, false⟩).graph.contains
      (i ":a", i ":r", i ":c") = true := by decide +kernel

/-- `pair` item (eq-diff2): AllDifferent members that are sameAs give `false`. -/
theorem engine_eq_diff2 :
    let G : List Triple := [(.bnode 0, i "rdf:type", i "owl:AllDifferent"),
      (.bnode 0, i "owl:members", .bnode 1),
      (.bnode 1, i "rdf:first", i ":a"), (.bnode 1, i "rdf:rest", .bnode 2),
      (.bnode 2, i "rdf:first", i ":b"), (.bnode 2, i "rdf:rest", i "rdf:nil"),
      (i ":a", i "owl:sameAs", i ":b")]
    (closure toyD (sub ["eq-diff2"]) 2 ⟨G, false⟩).inconsistent = true := by decide +kernel

/-- `guard` items (dt-type2, dt-diff, dt-not-type, dt-eq). -/
theorem engine_datatypes :
    let l5 : Term := .lit (Literal.typed "5" "xsd:integer")
    let l05 : Term := .lit (Literal.typed "05" "xsd:integer")
    let lm : Term := .lit (Literal.typed "5" "xsd:integer")
    let G : List Triple := [(i ":a", i ":d", l5), (i ":b", i ":d", l05)]
    let s := closure toyD (sub ["dt-type2", "dt-eq", "dt-diff"]) 2 ⟨G, false⟩
    s.graph.contains (l5, i "rdf:type", i "xsd:nonNegativeInteger") = true ∧
    s.graph.contains (l5, i "owl:sameAs", l05) = true ∧
    s.graph.contains (l5, i "owl:differentFrom", l05) = false ∧
    (closure toyD (sub ["dt-not-type"]) 2
      ⟨[(lm, i "rdf:type", i "xsd:string")], false⟩).inconsistent = true := by decide +kernel

/-- Section 4.3: "The set of rules listed in this section is not minimal, as certain rules are
implied by other ones." Instance: what cax-eqc1 derives here, scm-eqc1 and cax-sco derive
too. -/
theorem rules_not_minimal_example :
    let G : List Triple := [(i ":A", i "owl:equivalentClass", i ":B"),
      (i ":a", i "rdf:type", i ":A")]
    (closure toyD (sub ["scm-eqc1", "cax-sco"]) 3 ⟨G, false⟩).graph.contains
      (i ":a", i "rdf:type", i ":B") = true ∧
    (closure toyD (sub ["cax-eqc1"]) 3 ⟨G, false⟩).graph.contains
      (i ":a", i "rdf:type", i ":B") = true := by decide +kernel

/-! ## Reproduction of PROF-1: no rule for owl:onDataRange -/

/-- Constants of a pattern term. -/
def _root_.Owl2Verify.SemWeb.Full.OwlProfilesFull.PT.consts : PT → List Term
  | .var _ => []
  | .const t => [t]

/-- Constants of a triple pattern. -/
def _root_.Owl2Verify.SemWeb.Full.OwlProfilesFull.Pat.consts (a : Pat) : List Term := a.s.consts ++ a.p.consts ++ a.o.consts

/-- Constants of a body item. -/
def _root_.Owl2Verify.SemWeb.Full.OwlProfilesFull.Item.consts : Item → List Term
  | .tri a => a.consts
  | .member h _ | .pair h _ _ | .chain h _ _ => h.consts
  | .all h _ _ atoms => h.consts ++ atoms.flatMap Pat.consts
  | .guard _ => []

/-- Constants of a rule. -/
def _root_.Owl2Verify.SemWeb.Full.OwlProfilesFull.Rule.consts (r : Rule) : List Term :=
  r.body.flatMap Item.consts ++ match r.head with
    | .triples ts => ts.flatMap Pat.consts
    | .falsum => []

/-- PROF-1, first half, against the full rule set: no rule of Tables 4-9 mentions
owl:onDataRange, while the vocabulary of qualified cardinality is otherwise covered: every rule
that mentions owl:maxQualifiedCardinality requires owl:onClass. -/
theorem no_rule_for_onDataRange :
    rlRules.all (fun r => !r.consts.contains (.iri "owl:onDataRange")) = true ∧
    (rlRules.filter fun r => r.consts.contains (.iri "owl:maxQualifiedCardinality")).all
      (fun r => r.consts.contains (.iri "owl:onClass")) = true ∧
    (rlRules.filter fun r => r.consts.contains (.iri "owl:maxQualifiedCardinality")).length
      = 4 := by decide +kernel

/-- PROF-1's O1: SubClassOf(:A DataMaxCardinality(1 :dp xsd:integer)), ClassAssertion(:A :a),
DataPropertyAssertion(:dp :a "5"^^xsd:integer), DataPropertyAssertion(:dp :a "6"^^xsd:integer),
with declarations. -/
def prof1O1 : Ontology := ont [
  .declaration (.class ":A"), .declaration (.class ":B"),
  .declaration (.dataProperty ":dp"), .declaration (.namedIndividual ":a"),
  .subClassOf (C ":A") (.dataMaxCardinality 1 ":dp" (some (.datatype "xsd:integer"))),
  .classAssertion (C ":A") (I ":a"),
  .dataPropertyAssertion ":dp" (I ":a") (Literal.typed "5" "xsd:integer"),
  .dataPropertyAssertion ":dp" (I ":a") (Literal.typed "6" "xsd:integer")]

/-- PROF-1's O2: ClassAssertion(:B :a). -/
def prof1O2 : Ontology := ont [.classAssertion (C ":B") (I ":a")]

/-- O1 and O2 meet every hypothesis of Theorem PR1 (for any Section 11 check they pass). -/
theorem prof1_meets_PR1_conditions (S11 : Ontology → Bool) (h1 : S11 prof1O1 = true)
    (h2 : S11 prof1O2 = true) :
    inRL S11 prof1O1 = true ∧ inRL S11 prof1O2 = true ∧ noPunning prof1O1 = true ∧
    noPunning prof1O2 = true ∧ noAnnotationPropertyAxioms prof1O1 = true ∧
    pr1Assertions prof1O2 = true := by
  simp only [inRL, h1, h2, Bool.true_and]
  decide

/-- RDF(O1) per the OWL 2 Mapping to RDF Graphs (Table 1 row for DataMaxCardinality with a data
range: owl:maxQualifiedCardinality and owl:onDataRange), transcribed by hand; the ontology
header and declaration triples are included, `_:1` is the restriction node. -/
def prof1G1 : List Triple := [
  (.bnode 0, i "rdf:type", i "owl:Ontology"),
  (i ":A", i "rdf:type", i "owl:Class"), (i ":B", i "rdf:type", i "owl:Class"),
  (i ":dp", i "rdf:type", i "owl:DatatypeProperty"),
  (i ":a", i "rdf:type", i "owl:NamedIndividual"),
  (i ":A", i "rdfs:subClassOf", .bnode 1), (.bnode 1, i "rdf:type", i "owl:Restriction"),
  (.bnode 1, i "owl:onProperty", i ":dp"), (.bnode 1, i "owl:maxQualifiedCardinality", lit1),
  (.bnode 1, i "owl:onDataRange", i "xsd:integer"), (i ":a", i "rdf:type", i ":A"),
  (i ":a", i ":dp", .lit (Literal.typed "5" "xsd:integer")),
  (i ":a", i ":dp", .lit (Literal.typed "6" "xsd:integer"))]

/-- The repair proposed by the earlier audit: cls-maxqc3 with owl:onDataRange. -/
def clsMaxdqc2 : Rule :=
  ⟨"cls-maxdqc2", 6, [
    .tri ⟨.var "x", .const (i "owl:maxQualifiedCardinality"), .const lit1⟩,
    .tri ⟨.var "x", .const (i "owl:onProperty"), .var "p"⟩,
    .tri ⟨.var "x", .const (i "owl:onDataRange"), .var "d"⟩,
    .tri ⟨.var "u", .const (i "rdf:type"), .var "x"⟩,
    .tri ⟨.var "u", .var "p", .var "y1"⟩, .tri ⟨.var "y1", .const (i "rdf:type"), .var "d"⟩,
    .tri ⟨.var "u", .var "p", .var "y2"⟩, .tri ⟨.var "y2", .const (i "rdf:type"), .var "d"⟩],
    .triples [⟨.var "y1", .const (i "owl:sameAs"), .var "y2"⟩]⟩

/-- PROF-1, second half: with the one added rule, FO(RDF(O1)) ∪ R is inconsistent (derived by
the interpreter with cax-sco, dt-type2, dt-diff, eq-diff1 and the new rule, hence certified for
R ∪ {cls-maxdqc2} by `closure_sub_sound`). -/
theorem prof1_repaired_rules_inconsistent :
    FOInconsistent toyD (rlRules ++ [clsMaxdqc2]) prof1G1 := by
  have hsub : ∀ r ∈ sub ["cax-sco", "dt-type2", "dt-diff", "eq-diff1"] ++ [clsMaxdqc2],
      r ∈ rlRules ++ [clsMaxdqc2] := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact List.mem_append_left _ (sub_subset _ r h)
    · exact List.mem_append_right _ h
  apply (closure_sub_sound toyD hsub 4 prof1G1).2
  decide +kernel

/-- PROF-1 with Theorem PR1: if PR1 held for a mapping that produces `prof1G1` and the goal
triple, the FO side would have to entail T(:a, rdf:type, :B), because O1 is inconsistent under
the Direct Semantics and so entails O2. The earlier module
(`Owl2Verify.SemWeb.OwlProfiles.rl_rules_miss_dataMaxQualified`) exhibits a model of all 78
rules containing RDF(O1) without that triple; this full model shows PR1's hypotheses hold. -/
theorem prof1_PR1_would_require (P : PR1Params) (hPR1 : TheoremPR1 P)
    (h1 : P.S11 prof1O1 = true) (h2 : P.S11 prof1O2 = true)
    (hDE : P.DirectEntails prof1O1 prof1O2) :
    FOEntails P.D rlRules (P.RDF prof1O1) (P.RDF prof1O2) := by
  obtain ⟨a, b, c, d, e, f⟩ := prof1_meets_PR1_conditions P.S11 h1 h2
  exact (hPR1 prof1O1 prof1O2 a b c d e f).mp hDE

/-! ## Reproduction of PROF-2: prp-key fires on anonymous individuals -/

/-- PROF-2's O1: HasKey(:C (:p) ()), ClassAssertion(:C :a), ObjectPropertyAssertion(:p :a :c),
ClassAssertion(:C _:b), ObjectPropertyAssertion(:p _:b :c), ClassAssertion(:D _:b). -/
def prof2O1 : Ontology := ont [
  .hasKey (C ":C") [P ":p"] [], .classAssertion (C ":C") (I ":a"),
  .objectPropertyAssertion (P ":p") (I ":a") (I ":c"),
  .classAssertion (C ":C") (.anon "b"),
  .objectPropertyAssertion (P ":p") (.anon "b") (I ":c"),
  .classAssertion (C ":D") (.anon "b")]

/-- O1 is OWL 2 RL (anonymous individuals are allowed in RL, not in EL or QL). -/
theorem prof2_O1_in_RL :
    inRL noS11 prof2O1 = true ∧ inEL noS11 prof2O1 = false ∧ inQL noS11 prof2O1 = false ∧
    noPunning prof2O1 = true ∧ noAnnotationPropertyAxioms prof2O1 = true := by decide

/-- RDF(prof2O1), transcribed by hand (`_:9` is the anonymous individual _:b, `_:1` the key
list). -/
def prof2G1 : List Triple := [
  (i ":C", i "owl:hasKey", .bnode 1), (.bnode 1, i "rdf:first", i ":p"),
  (.bnode 1, i "rdf:rest", i "rdf:nil"),
  (i ":a", i "rdf:type", i ":C"), (i ":a", i ":p", i ":c"),
  (.bnode 9, i "rdf:type", i ":C"), (.bnode 9, i ":p", i ":c"),
  (.bnode 9, i "rdf:type", i ":D")]

/-- PROF-2 against the full rule set: FO(RDF(O1)) ∪ R entails T(:a, rdf:type, :D) (via prp-key
and eq-rep-s), although under the Direct Semantics keys apply only to named individuals
(countermodel: earlier module, `direct_key_anonymous_countermodel`). -/
theorem prof2_rules_entail :
    FOEntails toyD rlRules prof2G1 [(i ":a", i "rdf:type", i ":D")] := by
  intro T hM hG t ht
  have hc := (closure_sub_sound toyD (sub_subset ["prp-key", "eq-rep-s"]) 3 prof2G1).1 T hM hG
  have hin : (i ":a", i "rdf:type", i ":D") ∈
      (closure toyD (sub ["prp-key", "eq-rep-s"]) 3 ⟨prof2G1, false⟩).graph :=
    List.contains_iff_mem.mp (by decide +kernel)
  simp only [List.mem_singleton] at ht
  subst ht
  exact hc _ hin

/-! ## Reproduction of PROF-3: the 2.2.6 restriction under EquivalentObjectProperties -/

/-- O_bad = { SubObjectPropertyOf(ObjectPropertyChain(:r :t) :s), ObjectPropertyRange(:s :A) }. -/
def oBad : List Axiom :=
  [.subObjectPropertyOf (.chain [P ":r", P ":t"]) (P ":s"), .objectPropertyRange (P ":s") (C ":A")]

/-- τ(O_bad): the range moved to an EquivalentObjectProperties twin. -/
def tauOBad : List Axiom :=
  [.subObjectPropertyOf (.chain [P ":r", P ":t"]) (P ":s"),
   .equivalentObjectProperties [P ":s", P ":s2"], .objectPropertyRange (P ":s2") (C ":A")]

/-- The same, with the equivalence written as two SubObjectPropertyOf axioms. -/
def tauOBadSub : List Axiom :=
  [.subObjectPropertyOf (.chain [P ":r", P ":t"]) (P ":s"),
   .subObjectPropertyOf (.ope (P ":s")) (P ":s2"), .subObjectPropertyOf (.ope (P ":s2")) (P ":s"),
   .objectPropertyRange (P ":s2") (C ":A")]

/-- PROF-3 against the full EL predicate: O_bad violates 2.2.6; τ(O_bad) passes the literal
reading (only SubObjectPropertyOf steps count) although it has the same models as the version
with two SubObjectPropertyOf axioms, which is rejected. -/
theorem prof3_literal_bypass :
    inEL noS11 (ont oBad) = false ∧ inEL noS11 (ont tauOBad) = true ∧
    inEL noS11 (ont tauOBadSub) = false := by decide

/-- 2.2.6 accepts the repaired O_bad that also puts the range on the last chain element. -/
theorem el_range_restriction_ok :
    inEL noS11 (ont (oBad ++ [.objectPropertyRange (P ":t") (C ":A")])) = true := by decide

end Validation
end Owl2Verify.SemWeb.Full.OwlProfilesFull
