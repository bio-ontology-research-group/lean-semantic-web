/-!
# BFO 2020: signature of the CLIF axiomatisation

The CLIF files of BFO 2020 are untyped first-order theories (ISO/IEC 24707 Common Logic,
CLIF dialect). We use a shallow embedding: an interpretation has a universe of discourse `D`,
one element `u c` of `D` for each of the 35 universal names that the files use as terms,
and one Lean predicate per predicate symbol, with the arity it has in the files.
The names listed in `cl:outdiscourse` (all predicate symbols) are thereby not elements of
`D`, as Common Logic requires for out-of-discourse names. Quantifiers range over `D`.
Predicate symbols are renamed from kebab case to lower camel case
(`continuant-part-of` becomes `continuantPartOf`). Argument order is that of the files:
`instanceOf x u t` is `(instance-of x u t)`, the time argument comes last.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

/-- The 35 universal names declared by `(universal ...)` in `universal-declaration.cl`
    (in the order of that file). In CLIF they are individual constants (terms). -/
inductive Universal where
  /-- CLIF constant `role` -/
  | role
  /-- CLIF constant `site` -/
  | site
  /-- CLIF constant `object` -/
  | object
  /-- CLIF constant `history` -/
  | history
  /-- CLIF constant `process` -/
  | process
  /-- CLIF constant `quality` -/
  | quality
  /-- CLIF constant `function` -/
  | function
  /-- CLIF constant `fiat-line` -/
  | fiatLine
  /-- CLIF constant `occurrent` -/
  | occurrent
  /-- CLIF constant `continuant` -/
  | continuant
  /-- CLIF constant `fiat-point` -/
  | fiatPoint
  /-- CLIF constant `disposition` -/
  | disposition
  /-- CLIF constant `fiat-surface` -/
  | fiatSurface
  /-- CLIF constant `spatial-region` -/
  | spatialRegion
  /-- CLIF constant `material-entity` -/
  | materialEntity
  /-- CLIF constant `temporal-region` -/
  | temporalRegion
  /-- CLIF constant `fiat-object-part` -/
  | fiatObjectPart
  /-- CLIF constant `object-aggregate` -/
  | objectAggregate
  /-- CLIF constant `process-boundary` -/
  | processBoundary
  /-- CLIF constant `temporal-instant` -/
  | temporalInstant
  /-- CLIF constant `immaterial-entity` -/
  | immaterialEntity
  /-- CLIF constant `realizable-entity` -/
  | realizableEntity
  /-- CLIF constant `temporal-interval` -/
  | temporalInterval
  /-- CLIF constant `relational-quality` -/
  | relationalQuality
  /-- CLIF constant `spatiotemporal-region` -/
  | spatiotemporalRegion
  /-- CLIF constant `independent-continuant` -/
  | independentContinuant
  /-- CLIF constant `continuant-fiat-boundary` -/
  | continuantFiatBoundary
  /-- CLIF constant `one-dimensional-spatial-region` -/
  | oneDimensionalSpatialRegion
  /-- CLIF constant `two-dimensional-spatial-region` -/
  | twoDimensionalSpatialRegion
  /-- CLIF constant `one-dimensional-temporal-region` -/
  | oneDimensionalTemporalRegion
  /-- CLIF constant `zero-dimensional-spatial-region` -/
  | zeroDimensionalSpatialRegion
  /-- CLIF constant `generically-dependent-continuant` -/
  | genericallyDependentContinuant
  /-- CLIF constant `three-dimensional-spatial-region` -/
  | threeDimensionalSpatialRegion
  /-- CLIF constant `zero-dimensional-temporal-region` -/
  | zeroDimensionalTemporalRegion
  /-- CLIF constant `specifically-dependent-continuant` -/
  | specificallyDependentContinuant
  deriving DecidableEq, Repr

/-- The CLIF spelling of each universal constant. -/
def Universal.name : Universal → String
  | .role => "role"
  | .site => "site"
  | .object => "object"
  | .history => "history"
  | .process => "process"
  | .quality => "quality"
  | .function => "function"
  | .fiatLine => "fiat-line"
  | .occurrent => "occurrent"
  | .continuant => "continuant"
  | .fiatPoint => "fiat-point"
  | .disposition => "disposition"
  | .fiatSurface => "fiat-surface"
  | .spatialRegion => "spatial-region"
  | .materialEntity => "material-entity"
  | .temporalRegion => "temporal-region"
  | .fiatObjectPart => "fiat-object-part"
  | .objectAggregate => "object-aggregate"
  | .processBoundary => "process-boundary"
  | .temporalInstant => "temporal-instant"
  | .immaterialEntity => "immaterial-entity"
  | .realizableEntity => "realizable-entity"
  | .temporalInterval => "temporal-interval"
  | .relationalQuality => "relational-quality"
  | .spatiotemporalRegion => "spatiotemporal-region"
  | .independentContinuant => "independent-continuant"
  | .continuantFiatBoundary => "continuant-fiat-boundary"
  | .oneDimensionalSpatialRegion => "one-dimensional-spatial-region"
  | .twoDimensionalSpatialRegion => "two-dimensional-spatial-region"
  | .oneDimensionalTemporalRegion => "one-dimensional-temporal-region"
  | .zeroDimensionalSpatialRegion => "zero-dimensional-spatial-region"
  | .genericallyDependentContinuant => "generically-dependent-continuant"
  | .threeDimensionalSpatialRegion => "three-dimensional-spatial-region"
  | .zeroDimensionalTemporalRegion => "zero-dimensional-temporal-region"
  | .specificallyDependentContinuant => "specifically-dependent-continuant"

/-- All universal constants, in declaration order. -/
def Universal.all : List Universal :=
  [.role, .site, .object, .history, .process, .quality, .function, .fiatLine, .occurrent, .continuant, .fiatPoint, .disposition, .fiatSurface, .spatialRegion, .materialEntity, .temporalRegion, .fiatObjectPart, .objectAggregate, .processBoundary, .temporalInstant, .immaterialEntity, .realizableEntity, .temporalInterval, .relationalQuality, .spatiotemporalRegion, .independentContinuant, .continuantFiatBoundary, .oneDimensionalSpatialRegion, .twoDimensionalSpatialRegion, .oneDimensionalTemporalRegion, .zeroDimensionalSpatialRegion, .genericallyDependentContinuant, .threeDimensionalSpatialRegion, .zeroDimensionalTemporalRegion, .specificallyDependentContinuant]

theorem Universal.mem_all (c : Universal) : c ∈ Universal.all := by cases c <;> decide

theorem Universal.all_length : Universal.all.length = 35 := by decide

/-- An interpretation of the signature of the thirteen core CLIF modules: universe `D`, the
    35 universal constants, and the 50 predicate symbols used by the core modules. -/
structure Interp (D : Type) where
  /-- the denotation of the universal constants -/
  u : Universal → D
  /-- CLIF predicate `universal` (arity 1) -/
  universal : D → Prop
  /-- CLIF predicate `particular` (arity 1) -/
  particular : D → Prop
  /-- CLIF predicate `instance-of` (arity 3) -/
  instanceOf : D → D → D → Prop
  /-- CLIF predicate `temporal-part-of` (arity 2) -/
  temporalPartOf : D → D → Prop
  /-- CLIF predicate `entity` (arity 1) -/
  entity : D → Prop
  /-- CLIF predicate `exists-at` (arity 2) -/
  existsAt : D → D → Prop
  /-- CLIF predicate `continuant-part-of` (arity 3) -/
  continuantPartOf : D → D → D → Prop
  /-- CLIF predicate `has-continuant-part` (arity 3) -/
  hasContinuantPart : D → D → D → Prop
  /-- CLIF predicate `proper-continuant-part-of` (arity 3) -/
  properContinuantPartOf : D → D → D → Prop
  /-- CLIF predicate `has-proper-continuant-part` (arity 3) -/
  hasProperContinuantPart : D → D → D → Prop
  /-- CLIF predicate `occupies-spatial-region` (arity 3) -/
  occupiesSpatialRegion : D → D → D → Prop
  /-- CLIF predicate `occurrent-part-of` (arity 2) -/
  occurrentPartOf : D → D → Prop
  /-- CLIF predicate `has-occurrent-part` (arity 2) -/
  hasOccurrentPart : D → D → Prop
  /-- CLIF predicate `proper-occurrent-part-of` (arity 2) -/
  properOccurrentPartOf : D → D → Prop
  /-- CLIF predicate `has-proper-occurrent-part` (arity 2) -/
  hasProperOccurrentPart : D → D → Prop
  /-- CLIF predicate `proper-temporal-part-of` (arity 2) -/
  properTemporalPartOf : D → D → Prop
  /-- CLIF predicate `occupies-temporal-region` (arity 2) -/
  occupiesTemporalRegion : D → D → Prop
  /-- CLIF predicate `has-first-instant` (arity 2) -/
  hasFirstInstant : D → D → Prop
  /-- CLIF predicate `has-last-instant` (arity 2) -/
  hasLastInstant : D → D → Prop
  /-- CLIF predicate `temporally-projects-onto` (arity 2) -/
  temporallyProjectsOnto : D → D → Prop
  /-- CLIF predicate `spatially-projects-onto` (arity 3) -/
  spatiallyProjectsOnto : D → D → D → Prop
  /-- CLIF predicate `last-instant-of` (arity 2) -/
  lastInstantOf : D → D → Prop
  /-- CLIF predicate `first-instant-of` (arity 2) -/
  firstInstantOf : D → D → Prop
  /-- CLIF predicate `has-temporal-part` (arity 2) -/
  hasTemporalPart : D → D → Prop
  /-- CLIF predicate `has-proper-temporal-part` (arity 2) -/
  hasProperTemporalPart : D → D → Prop
  /-- CLIF predicate `precedes` (arity 2) -/
  precedes : D → D → Prop
  /-- CLIF predicate `preceded-by` (arity 2) -/
  precededBy : D → D → Prop
  /-- CLIF predicate `occurs-in` (arity 2) -/
  occursIn : D → D → Prop
  /-- CLIF predicate `environs` (arity 2) -/
  environs : D → D → Prop
  /-- CLIF predicate `located-in` (arity 3) -/
  locatedIn : D → D → D → Prop
  /-- CLIF predicate `location-of` (arity 3) -/
  locationOf : D → D → D → Prop
  /-- CLIF predicate `occupies-spatiotemporal-region` (arity 2) -/
  occupiesSpatiotemporalRegion : D → D → Prop
  /-- CLIF predicate `member-part-of` (arity 3) -/
  memberPartOf : D → D → D → Prop
  /-- CLIF predicate `has-member-part` (arity 3) -/
  hasMemberPart : D → D → D → Prop
  /-- CLIF predicate `specifically-depends-on` (arity 2) -/
  specificallyDependsOn : D → D → Prop
  /-- CLIF predicate `generically-depends-on` (arity 3) -/
  genericallyDependsOn : D → D → D → Prop
  /-- CLIF predicate `inheres-in` (arity 2) -/
  inheresIn : D → D → Prop
  /-- CLIF predicate `bearer-of` (arity 2) -/
  bearerOf : D → D → Prop
  /-- CLIF predicate `realizes` (arity 2) -/
  realizes : D → D → Prop
  /-- CLIF predicate `has-realization` (arity 2) -/
  hasRealization : D → D → Prop
  /-- CLIF predicate `has-material-basis` (arity 3) -/
  hasMaterialBasis : D → D → D → Prop
  /-- CLIF predicate `material-basis-of` (arity 3) -/
  materialBasisOf : D → D → D → Prop
  /-- CLIF predicate `specifically-depended-on-by` (arity 2) -/
  specificallyDependedOnBy : D → D → Prop
  /-- CLIF predicate `participates-in` (arity 3) -/
  participatesIn : D → D → D → Prop
  /-- CLIF predicate `concretizes` (arity 3) -/
  concretizes : D → D → D → Prop
  /-- CLIF predicate `is-concretized-by` (arity 3) -/
  isConcretizedBy : D → D → D → Prop
  /-- CLIF predicate `is-carrier-of` (arity 3) -/
  isCarrierOf : D → D → D → Prop
  /-- CLIF predicate `has-participant` (arity 3) -/
  hasParticipant : D → D → D → Prop
  /-- CLIF predicate `history-of` (arity 2) -/
  historyOf : D → D → Prop
  /-- CLIF predicate `has-history` (arity 2) -/
  hasHistory : D → D → Prop

/-- An interpretation extended with the 37 binary predicate symbols introduced by the
    temporalized-relations profile (`-at-some-time`, `-at-all-times`, `rdf-type`). -/
structure TInterp (D : Type) extends Interp D where
  /-- CLIF predicate `located-in-at-some-time` (arity 2) -/
  locatedInAtSomeTime : D → D → Prop
  /-- CLIF predicate `concretizes-at-some-time` (arity 2) -/
  concretizesAtSomeTime : D → D → Prop
  /-- CLIF predicate `location-of-at-some-time` (arity 2) -/
  locationOfAtSomeTime : D → D → Prop
  /-- CLIF predicate `is-carrier-of-at-some-time` (arity 2) -/
  isCarrierOfAtSomeTime : D → D → Prop
  /-- CLIF predicate `member-part-of-at-some-time` (arity 2) -/
  memberPartOfAtSomeTime : D → D → Prop
  /-- CLIF predicate `has-member-part-at-some-time` (arity 2) -/
  hasMemberPartAtSomeTime : D → D → Prop
  /-- CLIF predicate `has-participant-at-some-time` (arity 2) -/
  hasParticipantAtSomeTime : D → D → Prop
  /-- CLIF predicate `participates-in-at-some-time` (arity 2) -/
  participatesInAtSomeTime : D → D → Prop
  /-- CLIF predicate `rdf-type` (arity 2) -/
  rdfType : D → D → Prop
  /-- CLIF predicate `is-concretized-by-at-some-time` (arity 2) -/
  isConcretizedByAtSomeTime : D → D → Prop
  /-- CLIF predicate `material-basis-of-at-some-time` (arity 2) -/
  materialBasisOfAtSomeTime : D → D → Prop
  /-- CLIF predicate `continuant-part-of-at-some-time` (arity 2) -/
  continuantPartOfAtSomeTime : D → D → Prop
  /-- CLIF predicate `has-material-basis-at-some-time` (arity 2) -/
  hasMaterialBasisAtSomeTime : D → D → Prop
  /-- CLIF predicate `has-continuant-part-at-some-time` (arity 2) -/
  hasContinuantPartAtSomeTime : D → D → Prop
  /-- CLIF predicate `generically-depends-on-at-some-time` (arity 2) -/
  genericallyDependsOnAtSomeTime : D → D → Prop
  /-- CLIF predicate `occupies-spatial-region-at-some-time` (arity 2) -/
  occupiesSpatialRegionAtSomeTime : D → D → Prop
  /-- CLIF predicate `spatially-projects-onto-at-some-time` (arity 2) -/
  spatiallyProjectsOntoAtSomeTime : D → D → Prop
  /-- CLIF predicate `proper-continuant-part-of-at-some-time` (arity 2) -/
  properContinuantPartOfAtSomeTime : D → D → Prop
  /-- CLIF predicate `has-proper-continuant-part-at-some-time` (arity 2) -/
  hasProperContinuantPartAtSomeTime : D → D → Prop
  /-- CLIF predicate `located-in-at-all-times` (arity 2) -/
  locatedInAtAllTimes : D → D → Prop
  /-- CLIF predicate `concretizes-at-all-times` (arity 2) -/
  concretizesAtAllTimes : D → D → Prop
  /-- CLIF predicate `location-of-at-all-times` (arity 2) -/
  locationOfAtAllTimes : D → D → Prop
  /-- CLIF predicate `is-carrier-of-at-all-times` (arity 2) -/
  isCarrierOfAtAllTimes : D → D → Prop
  /-- CLIF predicate `member-part-of-at-all-times` (arity 2) -/
  memberPartOfAtAllTimes : D → D → Prop
  /-- CLIF predicate `has-member-part-at-all-times` (arity 2) -/
  hasMemberPartAtAllTimes : D → D → Prop
  /-- CLIF predicate `has-participant-at-all-times` (arity 2) -/
  hasParticipantAtAllTimes : D → D → Prop
  /-- CLIF predicate `participates-in-at-all-times` (arity 2) -/
  participatesInAtAllTimes : D → D → Prop
  /-- CLIF predicate `is-concretized-by-at-all-times` (arity 2) -/
  isConcretizedByAtAllTimes : D → D → Prop
  /-- CLIF predicate `material-basis-of-at-all-times` (arity 2) -/
  materialBasisOfAtAllTimes : D → D → Prop
  /-- CLIF predicate `continuant-part-of-at-all-times` (arity 2) -/
  continuantPartOfAtAllTimes : D → D → Prop
  /-- CLIF predicate `has-material-basis-at-all-times` (arity 2) -/
  hasMaterialBasisAtAllTimes : D → D → Prop
  /-- CLIF predicate `has-continuant-part-at-all-times` (arity 2) -/
  hasContinuantPartAtAllTimes : D → D → Prop
  /-- CLIF predicate `generically-depends-on-at-all-times` (arity 2) -/
  genericallyDependsOnAtAllTimes : D → D → Prop
  /-- CLIF predicate `occupies-spatial-region-at-all-times` (arity 2) -/
  occupiesSpatialRegionAtAllTimes : D → D → Prop
  /-- CLIF predicate `spatially-projects-onto-at-all-times` (arity 2) -/
  spatiallyProjectsOntoAtAllTimes : D → D → Prop
  /-- CLIF predicate `proper-continuant-part-of-at-all-times` (arity 2) -/
  properContinuantPartOfAtAllTimes : D → D → Prop
  /-- CLIF predicate `has-proper-continuant-part-at-all-times` (arity 2) -/
  hasProperContinuantPartAtAllTimes : D → D → Prop

end Owl2Verify.SemWeb.Full.Bfo
