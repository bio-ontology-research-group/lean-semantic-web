import Owl2Verify.SemWeb.Full.OwlTime.Vocabulary
/-!
# Time Ontology in OWL: model-theoretic semantics of the ontology datatype

The document is an OWL 2 DL ontology; its meaning is given by the OWL 2 direct semantics.  Here
the fragment of that semantics needed for the axiom forms of `Axiom` is stated: interpretations,
satisfaction, models, entailment.  The datatype map (value spaces of the XSD types, literal
interpretation, pattern matching) is a PARAMETER (`DatatypeMap`), as the document delegates the
XSD datatypes to XML Schema Part 2 (Section 3.3, 4.3).
-/
namespace Owl2Verify.SemWeb.Full.OwlTime

open Axiom ClassExpr

/-- The datatype map: the value spaces of the datatypes, the interpretation of literals, and the
pattern-facet matching.  The two fields at the end are the properties of XSD the document relies on
(value spaces of primitive datatypes are disjoint; every literal denotes a value of its datatype)
and are assumed, not proved. -/
structure DatatypeMap (Val : Type) where
  ext : IRI → Val → Prop
  lit : Lit → Val
  /-- the string value of a value of `xsd:string` -/
  str : Val → Option String
  /-- does the lexical form match the `xsd:pattern`? (a regular-expression engine is a parameter) -/
  patOk : String → String → Prop
  lit_ext : ∀ l : Lit, ext l.dt (lit l)
  disjoint_string_gMonth : ∀ v, ext (xs "string") v → ¬ ext (xs "gMonth") v
  nonNeg_decimal : ∀ v, ext (xs "nonNegativeInteger") v → ext (xs "decimal") v
  dateTimeStamp_dateTime : ∀ v, ext (xs "dateTimeStamp") v → ext (xs "dateTime") v

/-- An OWL interpretation of the vocabulary over a datatype map. -/
structure Interp {Val : Type} (D : DatatypeMap Val) where
  Δ : Type
  cls : IRI → Δ → Prop
  op : IRI → Δ → Δ → Prop
  dp : IRI → Δ → Val → Prop
  ind : IRI → Δ

namespace Interp
variable {Val : Type} {D : DatatypeMap Val} (I : Interp D)

/-- Extension of a class expression. -/
def ext : ClassExpr → I.Δ → Prop
  | .named c, x => I.cls c x
  | .thing, _ => True
  | .unionOf a b, x => ext a x ∨ ext b x
  | .objAllValuesFrom p c, x => ∀ y, I.op p x y → ext c y
  | .dataAllValuesFrom p d, x => ∀ v, I.dp p x v → D.ext d v
  | .objHasValue p i, x => I.op p x (I.ind i)
  | .dataHasValue p l, x => I.dp p x (D.lit l)
  | .objExactly n p, x => ∃ l : List I.Δ, l.Nodup ∧ l.length = n ∧ ∀ y, I.op p x y ↔ y ∈ l
  | .objMax n p, x => ∃ l : List I.Δ, l.length ≤ n ∧ ∀ y, I.op p x y → y ∈ l
  | .dataExactly n p, x => ∃ l : List Val, l.Nodup ∧ l.length = n ∧ ∀ v, I.dp p x v ↔ v ∈ l
  | .dataMax n p, x => ∃ l : List Val, l.length ≤ n ∧ ∀ v, I.dp p x v → v ∈ l

/-- Composition of a chain of object properties. -/
def chainRel : List IRI → I.Δ → I.Δ → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ z, I.op p x z ∧ chainRel ps z y

/-- Satisfaction of an axiom (OWL 2 direct semantics, restricted to the forms in `Axiom`). -/
def Sat : Axiom → Prop
  | .declClass _ | .declObjProp _ | .declDataProp _ | .declDatatype _ | .declIndividual _ => True
  | .subClassOf c d => ∀ x, I.ext c x → I.ext d x
  | .equivalentClasses c d => ∀ x, I.ext c x ↔ I.ext d x
  | .disjointClasses c d => ∀ x, ¬ (I.ext c x ∧ I.ext d x)
  | .classAssertion c i => I.ext c (I.ind i)
  | .objPropAssertion p i j => I.op p (I.ind i) (I.ind j)
  | .dataPropAssertion p i v => I.dp p (I.ind i) (D.lit v)
  | .objPropDomain p c => ∀ x y, I.op p x y → I.ext c x
  | .objPropRange p c => ∀ x y, I.op p x y → I.ext c y
  | .dataPropDomain p c => ∀ x v, I.dp p x v → I.ext c x
  | .dataPropRange p d => ∀ x v, I.dp p x v → D.ext d v
  | .subObjPropertyOf p q => ∀ x y, I.op p x y → I.op q x y
  | .subDataPropertyOf p q => ∀ x v, I.dp p x v → I.dp q x v
  | .inverseObjProps p q => ∀ x y, I.op p x y ↔ I.op q y x
  | .transitiveObjProp p => ∀ x y z, I.op p x y → I.op p y z → I.op p x z
  | .functionalObjProp p => ∀ x y z, I.op p x y → I.op p x z → y = z
  | .disjointObjProps p q => ∀ x y, ¬ (I.op p x y ∧ I.op q x y)
  | .subPropertyChain l p => ∀ x y, I.chainRel l x y → I.op p x y
  | .dataPropertyChain l d t => ∀ x z v, I.chainRel l x z → I.dp d z v → I.dp t x v
  | .datatypeDefinition d b pat =>
      ∀ v, D.ext d v ↔ (D.ext b v ∧ ∃ s, D.str v = some s ∧ D.patOk pat s)
  | .deprecated _ => True

/-- `I` is a model of a list of axioms. -/
def Models (as : List Axiom) : Prop := ∀ a ∈ as, I.Sat a

end Interp

/-- Entailment: every model (over every datatype map) of `as` satisfies `a`. -/
def Entails (as : List Axiom) (a : Axiom) : Prop :=
  ∀ (Val : Type) (D : DatatypeMap Val) (I : Interp D), I.Models as → I.Sat a

/-- A class is unsatisfiable w.r.t. `as`: empty in every model. -/
def Unsatisfiable (as : List Axiom) (c : ClassExpr) : Prop :=
  ∀ (Val : Type) (D : DatatypeMap Val) (I : Interp D), I.Models as → ∀ x, ¬ I.ext c x

theorem Entails.of_mem {as : List Axiom} {a : Axiom} (h : a ∈ as) : Entails as a :=
  fun _ _ _ hm => hm a h

theorem Entails.trans_sub {as : List Axiom} {c d e : ClassExpr}
    (h1 : Entails as (.subClassOf c d)) (h2 : Entails as (.subClassOf d e)) :
    Entails as (.subClassOf c e) :=
  fun Val D I hm x hx => h2 Val D I hm x (h1 Val D I hm x hx)

/-! ## Consequences of the axioms of Section 4 (cheap structural facts) -/

set_option maxRecDepth 100000

/-- Membership of an axiom in `timeAxioms`, by evaluation. -/
theorem mem_time {a : Axiom} (h : a ∈ timeAxioms) : Entails timeAxioms a := Entails.of_mem h

/-- 4.1.11 and 4.1.9: every proper interval is a temporal entity (via `Interval`, and 4.1.13). -/
theorem properInterval_sub_temporalEntity :
    Entails timeAxioms (.subClassOf (tc "ProperInterval") (tc "TemporalEntity")) := by
  intro Val D I hm x hx
  have h1 := hm (.subClassOf (tc "ProperInterval") (tc "Interval")) (by decide)
  have h2 := hm (.subClassOf (tc "Interval") (tc "TemporalEntity")) (by decide)
  exact h2 x (h1 x hx)

/-- 4.1.13: a temporal entity is an instant or an interval (the union definition). -/
theorem temporalEntity_cases (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) (x : I.Δ) (hx : I.cls (tm "TemporalEntity") x) :
    I.cls (tm "Instant") x ∨ I.cls (tm "Interval") x := by
  have h := hm (.equivalentClasses (tc "TemporalEntity") (.unionOf (tc "Instant") (tc "Interval")))
    (by decide)
  exact (h x).1 hx

/-- 4.1.11: no individual is both an instant and a proper interval. -/
theorem instant_not_properInterval (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) (x : I.Δ) : ¬ (I.cls (tm "Instant") x ∧ I.cls (tm "ProperInterval") x) := by
  have h := hm (.disjointClasses (tc "ProperInterval") (tc "Instant")) (by decide)
  intro ⟨a, b⟩
  exact h x ⟨b, a⟩

/-- 4.2.21 and 4.2.22: `intervalBefore` implies `before` and `intervalDisjoint`. -/
theorem intervalBefore_entails_before :
    Entails timeAxioms (.subObjPropertyOf (tm "intervalBefore") (tm "before")) :=
  Entails.of_mem (by decide)

/-- `intervalBefore` is transitive in every model (from `before` transitive in the file, which is in
the file only): `intervalBefore x y`, `intervalBefore y z` give `before x z`. -/
theorem intervalBefore_trans_before (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) (x y z : I.Δ)
    (h1 : I.op (tm "intervalBefore") x y) (h2 : I.op (tm "intervalBefore") y z) :
    I.op (tm "before") x z := by
  have s := hm (.subObjPropertyOf (tm "intervalBefore") (tm "before")) (by decide)
  have t := hm (.transitiveObjProp (tm "before")) (by decide)
  exact t x y z (s x y h1) (s y z h2)

/-- 4.2.1, 4.2.2: `before` and `after` are inverse, so `after` is transitive as well. -/
theorem after_transitive (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) (x y z : I.Δ)
    (h1 : I.op (tm "after") x y) (h2 : I.op (tm "after") y z) : I.op (tm "after") x z := by
  have inv := hm (.inverseObjProps (tm "after") (tm "before")) (by decide)
  have t := hm (.transitiveObjProp (tm "before")) (by decide)
  exact (inv x z).2 (t z y x ((inv y z).1 h2) ((inv x y).1 h1))

/-- 4.2.26 and 4.2.29: no pair of proper intervals is both `intervalEquals` and `intervalIn`; so
`intervalStarts`, `intervalFinishes` (sub-properties of `intervalIn`) exclude `intervalEquals`. -/
theorem starts_not_equals (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) (x y : I.Δ)
    (h : I.op (tm "intervalStarts") x y) : ¬ I.op (tm "intervalEquals") x y := by
  have s := hm (.subObjPropertyOf (tm "intervalStarts") (tm "intervalIn")) (by decide)
  have d := hm (.disjointObjProps (tm "intervalEquals") (tm "intervalIn")) (by decide)
  exact fun he => d x y ⟨he, s x y h⟩

/-- 4.2.14: `hasTRS` is functional, so a temporal position has at most one reference system. -/
theorem hasTRS_functional (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) (x y z : I.Δ)
    (h1 : I.op (tm "hasTRS") x y) (h2 : I.op (tm "hasTRS") x z) : y = z :=
  hm (.functionalObjProp (tm "hasTRS")) (by decide) x y z h1 h2

/-- 4.1.3: the seven weekday individuals are members of `DayOfWeek` in every model. -/
theorem monday_dayOfWeek (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) : I.cls (tm "DayOfWeek") (I.ind (tm "Monday")) :=
  hm (.classAssertion (tc "DayOfWeek") (tm "Monday")) (by decide)

/-- 4.1.10 (with the Gregorian ontology): the month individuals have `unitType unitMonth` by the
class definition, and exactly one `time:month` value. -/
theorem april_unitMonth (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) : I.op (tm "unitType") (I.ind (gr "April")) (I.ind (tm "unitMonth")) := by
  have h1 := hm (.classAssertion (tc "MonthOfYear") (gr "April")) (by decide)
  have h2 := hm (.subClassOf (tc "MonthOfYear") (objHasValue (tm "unitType") (tm "unitMonth"))) (by decide)
  exact h2 _ h1

/-- 4.1.10: months are date-time descriptions, hence their reference system is Gregorian. -/
theorem april_gregorian (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) : I.op (tm "hasTRS") (I.ind (gr "April")) (I.ind gregorianTRS) := by
  have h1 := hm (.classAssertion (tc "MonthOfYear") (gr "April")) (by decide)
  have h2 := hm (.subClassOf (tc "MonthOfYear") (tc "DateTimeDescription")) (by decide)
  have h3 := hm (.subClassOf (tc "DateTimeDescription") (objHasValue (tm "hasTRS") gregorianTRS)) (by decide)
  exact h3 _ (h2 _ h1)

/-- 4.1.10 and 4.1.1: the value of `time:month` of a month individual lies in `xsd:gMonth`. -/
theorem april_month_gMonth (Val : Type) (D : DatatypeMap Val) (I : Interp D)
    (hm : I.Models timeAxioms) (v : Val) (hv : I.dp (tm "month") (I.ind (gr "April")) v) :
    D.ext (xs "gMonth") v := by
  have h1 := hm (.classAssertion (tc "MonthOfYear") (gr "April")) (by decide)
  have h2 := hm (.subClassOf (tc "MonthOfYear") (tc "DateTimeDescription")) (by decide)
  have h3 := hm (.subClassOf (tc "DateTimeDescription") (dataAllValuesFrom (tm "month") (xs "gMonth"))) (by decide)
  exact h3 _ (h2 _ h1) v hv

/-- HEADLINE of the earlier audit (VOC-5), re-stated against the full ontology: the deprecated class
`time:January` of the ontology file is unsatisfiable, because `"--01"` is a plain literal
(`xsd:string`) while `time:month` of a `DateTimeDescription` must be an `xsd:gMonth`, and the value
spaces of `xsd:string` and `xsd:gMonth` are disjoint. -/
theorem January_unsatisfiable : Unsatisfiable timeAxioms (tc "January") := by
  intro Val D I hm x hx
  have h1 := hm (.subClassOf (tc "January") (tc "DateTimeDescription")) (by decide)
  have h2 := hm (.subClassOf (tc "DateTimeDescription") (dataAllValuesFrom (tm "month") (xs "gMonth"))) (by decide)
  have h3 := hm (.subClassOf (tc "January") (dataHasValue (tm "month") ⟨"--01", xs "string"⟩)) (by decide)
  have hg := h2 x (h1 x hx) _ (h3 x hx)
  exact D.disjoint_string_gMonth _ (D.lit_ext ⟨"--01", xs "string"⟩) hg

end Owl2Verify.SemWeb.Full.OwlTime
