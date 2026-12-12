import Owl2Verify.SemWeb.Full.Bfo.Temporalized

/-!
# BFO 2020 OWL version: vocabulary, axiom forms and direct semantics

`21838-2/owl/bfo-core.ofn` (OWL 2, functional-style syntax) declares 36 classes and 40 object
properties and states 192 logical axioms of nine kinds. This file gives the vocabulary as two
enumerations, a class-expression type for exactly the constructors the file uses
(`ObjectUnionOf`, `ObjectIntersectionOf`, `ObjectComplementOf`, `ObjectAllValuesFrom`), the nine
axiom kinds, and their OWL 2 direct semantics (W3C OWL 2 Direct Semantics, Section 2.2 and 2.3,
restricted to these constructors). Annotations (labels, definitions, examples, notes) carry no
logical content and are not transcribed.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

/-- The 36 classes declared in `bfo-core.ofn` (constructor = `rdfs:label` in lower camel case). -/
inductive OClass where
  /-- BFO_0000001 entity -/
  | entity
  /-- BFO_0000002 continuant -/
  | continuant
  /-- BFO_0000003 occurrent -/
  | occurrent
  /-- BFO_0000004 independent continuant -/
  | independentContinuant
  /-- BFO_0000006 spatial region -/
  | spatialRegion
  /-- BFO_0000008 temporal region -/
  | temporalRegion
  /-- BFO_0000009 two-dimensional spatial region -/
  | twoDimensionalSpatialRegion
  /-- BFO_0000011 spatiotemporal region -/
  | spatiotemporalRegion
  /-- BFO_0000015 process -/
  | process
  /-- BFO_0000016 disposition -/
  | disposition
  /-- BFO_0000017 realizable entity -/
  | realizableEntity
  /-- BFO_0000018 zero-dimensional spatial region -/
  | zeroDimensionalSpatialRegion
  /-- BFO_0000019 quality -/
  | quality
  /-- BFO_0000020 specifically dependent continuant -/
  | specificallyDependentContinuant
  /-- BFO_0000023 role -/
  | role
  /-- BFO_0000024 fiat object part -/
  | fiatObjectPart
  /-- BFO_0000026 one-dimensional spatial region -/
  | oneDimensionalSpatialRegion
  /-- BFO_0000027 object aggregate -/
  | objectAggregate
  /-- BFO_0000028 three-dimensional spatial region -/
  | threeDimensionalSpatialRegion
  /-- BFO_0000029 site -/
  | site
  /-- BFO_0000030 object -/
  | object
  /-- BFO_0000031 generically dependent continuant -/
  | genericallyDependentContinuant
  /-- BFO_0000034 function -/
  | function
  /-- BFO_0000035 process boundary -/
  | processBoundary
  /-- BFO_0000038 one-dimensional temporal region -/
  | oneDimensionalTemporalRegion
  /-- BFO_0000040 material entity -/
  | materialEntity
  /-- BFO_0000140 continuant fiat boundary -/
  | continuantFiatBoundary
  /-- BFO_0000141 immaterial entity -/
  | immaterialEntity
  /-- BFO_0000142 fiat line -/
  | fiatLine
  /-- BFO_0000145 relational quality -/
  | relationalQuality
  /-- BFO_0000146 fiat surface -/
  | fiatSurface
  /-- BFO_0000147 fiat point -/
  | fiatPoint
  /-- BFO_0000148 zero-dimensional temporal region -/
  | zeroDimensionalTemporalRegion
  /-- BFO_0000182 history -/
  | history
  /-- BFO_0000202 temporal interval -/
  | temporalInterval
  /-- BFO_0000203 temporal instant -/
  | temporalInstant
  deriving DecidableEq, Repr

/-- The BFO number of each class IRI `http://purl.obolibrary.org/obo/BFO_n`. -/
def OClass.iriNumber : OClass → String
  | .entity => "0000001"
  | .continuant => "0000002"
  | .occurrent => "0000003"
  | .independentContinuant => "0000004"
  | .spatialRegion => "0000006"
  | .temporalRegion => "0000008"
  | .twoDimensionalSpatialRegion => "0000009"
  | .spatiotemporalRegion => "0000011"
  | .process => "0000015"
  | .disposition => "0000016"
  | .realizableEntity => "0000017"
  | .zeroDimensionalSpatialRegion => "0000018"
  | .quality => "0000019"
  | .specificallyDependentContinuant => "0000020"
  | .role => "0000023"
  | .fiatObjectPart => "0000024"
  | .oneDimensionalSpatialRegion => "0000026"
  | .objectAggregate => "0000027"
  | .threeDimensionalSpatialRegion => "0000028"
  | .site => "0000029"
  | .object => "0000030"
  | .genericallyDependentContinuant => "0000031"
  | .function => "0000034"
  | .processBoundary => "0000035"
  | .oneDimensionalTemporalRegion => "0000038"
  | .materialEntity => "0000040"
  | .continuantFiatBoundary => "0000140"
  | .immaterialEntity => "0000141"
  | .fiatLine => "0000142"
  | .relationalQuality => "0000145"
  | .fiatSurface => "0000146"
  | .fiatPoint => "0000147"
  | .zeroDimensionalTemporalRegion => "0000148"
  | .history => "0000182"
  | .temporalInterval => "0000202"
  | .temporalInstant => "0000203"

/-- The 40 object properties declared in `bfo-core.ofn`. -/
inductive OProp where
  /-- BFO_0000054 has realization -/
  | hasRealization
  /-- BFO_0000055 realizes -/
  | realizes
  /-- BFO_0000056 participates in -/
  | participatesIn
  /-- BFO_0000057 has participant -/
  | hasParticipant
  /-- BFO_0000058 is concretized by -/
  | isConcretizedBy
  /-- BFO_0000059 concretizes -/
  | concretizes
  /-- BFO_0000062 preceded by -/
  | precededBy
  /-- BFO_0000063 precedes -/
  | precedes
  /-- BFO_0000066 occurs in -/
  | occursIn
  /-- BFO_0000084 generically depends on -/
  | genericallyDependsOn
  /-- BFO_0000101 is carrier of -/
  | isCarrierOf
  /-- BFO_0000108 exists at -/
  | existsAt
  /-- BFO_0000115 has member part -/
  | hasMemberPart
  /-- BFO_0000117 has occurrent part -/
  | hasOccurrentPart
  /-- BFO_0000121 has temporal part -/
  | hasTemporalPart
  /-- BFO_0000124 location of -/
  | locationOf
  /-- BFO_0000127 material basis of -/
  | materialBasisOf
  /-- BFO_0000129 member part of -/
  | memberPartOf
  /-- BFO_0000132 occurrent part of -/
  | occurrentPartOf
  /-- BFO_0000139 temporal part of -/
  | temporalPartOf
  /-- BFO_0000153 temporally projects onto -/
  | temporallyProjectsOnto
  /-- BFO_0000171 located in -/
  | locatedIn
  /-- BFO_0000176 continuant part of -/
  | continuantPartOf
  /-- BFO_0000178 has continuant part -/
  | hasContinuantPart
  /-- BFO_0000183 environs -/
  | environs
  /-- BFO_0000184 history of -/
  | historyOf
  /-- BFO_0000185 has history -/
  | hasHistory
  /-- BFO_0000194 specifically depended on by -/
  | specificallyDependedOnBy
  /-- BFO_0000195 specifically depends on -/
  | specificallyDependsOn
  /-- BFO_0000196 bearer of -/
  | bearerOf
  /-- BFO_0000197 inheres in -/
  | inheresIn
  /-- BFO_0000199 occupies temporal region -/
  | occupiesTemporalRegion
  /-- BFO_0000200 occupies spatiotemporal region -/
  | occupiesSpatiotemporalRegion
  /-- BFO_0000210 occupies spatial region -/
  | occupiesSpatialRegion
  /-- BFO_0000216 spatially projects onto -/
  | spatiallyProjectsOnto
  /-- BFO_0000218 has material basis -/
  | hasMaterialBasis
  /-- BFO_0000221 first instant of -/
  | firstInstantOf
  /-- BFO_0000222 has first instant -/
  | hasFirstInstant
  /-- BFO_0000223 last instant of -/
  | lastInstantOf
  /-- BFO_0000224 has last instant -/
  | hasLastInstant
  deriving DecidableEq, Repr

/-- The BFO number of each property IRI. -/
def OProp.iriNumber : OProp → String
  | .hasRealization => "0000054"
  | .realizes => "0000055"
  | .participatesIn => "0000056"
  | .hasParticipant => "0000057"
  | .isConcretizedBy => "0000058"
  | .concretizes => "0000059"
  | .precededBy => "0000062"
  | .precedes => "0000063"
  | .occursIn => "0000066"
  | .genericallyDependsOn => "0000084"
  | .isCarrierOf => "0000101"
  | .existsAt => "0000108"
  | .hasMemberPart => "0000115"
  | .hasOccurrentPart => "0000117"
  | .hasTemporalPart => "0000121"
  | .locationOf => "0000124"
  | .materialBasisOf => "0000127"
  | .memberPartOf => "0000129"
  | .occurrentPartOf => "0000132"
  | .temporalPartOf => "0000139"
  | .temporallyProjectsOnto => "0000153"
  | .locatedIn => "0000171"
  | .continuantPartOf => "0000176"
  | .hasContinuantPart => "0000178"
  | .environs => "0000183"
  | .historyOf => "0000184"
  | .hasHistory => "0000185"
  | .specificallyDependedOnBy => "0000194"
  | .specificallyDependsOn => "0000195"
  | .bearerOf => "0000196"
  | .inheresIn => "0000197"
  | .occupiesTemporalRegion => "0000199"
  | .occupiesSpatiotemporalRegion => "0000200"
  | .occupiesSpatialRegion => "0000210"
  | .spatiallyProjectsOnto => "0000216"
  | .hasMaterialBasis => "0000218"
  | .firstInstantOf => "0000221"
  | .hasFirstInstant => "0000222"
  | .lastInstantOf => "0000223"
  | .hasLastInstant => "0000224"

/-- Class expressions occurring in `bfo-core.ofn`. -/
inductive CE where
  /-- a named class -/
  | atom (c : OClass)
  /-- `ObjectUnionOf(...)` -/
  | unionOf (l : List CE)
  /-- `ObjectIntersectionOf(...)` -/
  | interOf (l : List CE)
  /-- `ObjectComplementOf(...)` -/
  | compl (c : CE)
  /-- `ObjectAllValuesFrom(p c)` -/
  | all (p : OProp) (c : CE)
  deriving Repr

/-- The nine logical axiom kinds of `bfo-core.ofn`. -/
inductive OAxiom where
  /-- `SubClassOf(c d)` -/
  | subClassOf (c d : CE)
  /-- `DisjointClasses(c1 ... cn)` (named classes only in the file) -/
  | disjointClasses (cs : List OClass)
  /-- `InverseObjectProperties(p q)` -/
  | inverseProps (p q : OProp)
  /-- `ObjectPropertyDomain(p c)` -/
  | domain (p : OProp) (c : CE)
  /-- `ObjectPropertyRange(p c)` -/
  | range (p : OProp) (c : CE)
  /-- `TransitiveObjectProperty(p)` -/
  | transitive (p : OProp)
  /-- `FunctionalObjectProperty(p)` -/
  | functional (p : OProp)
  /-- `InverseFunctionalObjectProperty(p)` -/
  | inverseFunctional (p : OProp)
  /-- `SubObjectPropertyOf(p q)` -/
  | subProp (p q : OProp)
  deriving Repr

/-- An OWL interpretation over a domain `D` (direct semantics, object part only): a class
    extension for every class and a relation for every object property. -/
structure OInterp (D : Type) where
  /-- class extension `C^I` -/
  cls : OClass → D → Prop
  /-- object property extension `P^I` -/
  prop : OProp → D → D → Prop

variable {D : Type}

mutual
/-- Extension of a class expression (OWL 2 Direct Semantics, Table 4). -/
def CE.sem (I : OInterp D) : CE → D → Prop
  | .atom c, x => I.cls c x
  | .unionOf l, x => CE.semAny I l x
  | .interOf l, x => CE.semAll I l x
  | .compl c, x => ¬ CE.sem I c x
  | .all p c, x => ∀ y, I.prop p x y → CE.sem I c y
/-- `x` is in the extension of some member of the list (union). -/
def CE.semAny (I : OInterp D) : List CE → D → Prop
  | [], _ => False
  | c :: cs, x => CE.sem I c x ∨ CE.semAny I cs x
/-- `x` is in the extension of every member of the list (intersection). -/
def CE.semAll (I : OInterp D) : List CE → D → Prop
  | [], _ => True
  | c :: cs, x => CE.sem I c x ∧ CE.semAll I cs x
end

/-- Pairwise disjointness of a list of named classes. -/
def pairwiseDisjoint (I : OInterp D) : List OClass → Prop
  | [] => True
  | c :: cs => (∀ d ∈ cs, ∀ x, ¬ (I.cls c x ∧ I.cls d x)) ∧ pairwiseDisjoint I cs

/-- Satisfaction of an axiom (OWL 2 Direct Semantics, Tables 6 and 7). -/
def OAxiom.sat (I : OInterp D) : OAxiom → Prop
  | .subClassOf c d => ∀ x, c.sem I x → d.sem I x
  | .disjointClasses cs => pairwiseDisjoint I cs
  | .inverseProps p q => ∀ x y, I.prop p x y ↔ I.prop q y x
  | .domain p c => ∀ x y, I.prop p x y → c.sem I x
  | .range p c => ∀ x y, I.prop p x y → c.sem I y
  | .transitive p => ∀ x y z, I.prop p x y → I.prop p y z → I.prop p x z
  | .functional p => ∀ x y z, I.prop p x y → I.prop p x z → y = z
  | .inverseFunctional p => ∀ x y z, I.prop p x z → I.prop p y z → x = y
  | .subProp p q => ∀ x y, I.prop p x y → I.prop q x y

/-- An interpretation is a model of a list of axioms. -/
def OInterp.models (I : OInterp D) (axs : List (String × OAxiom)) : Prop :=
  ∀ a ∈ axs, a.2.sat I

end Owl2Verify.SemWeb.Full.Bfo
