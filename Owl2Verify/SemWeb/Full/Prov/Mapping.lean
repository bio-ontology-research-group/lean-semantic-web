import Owl2Verify.SemWeb.Full.Prov.Ontology
/-!
  Owl2Verify.SemWeb.Full.Prov.Mapping

  The mapping between PROV-DM relations and PROV-O terms: PROV-O §3.3 Tables 2 and 3 (the
  qualification pattern, normative), PROV-DM Appendix A Table 10 (cross references), the PROV-O
  §3.1 note that rdf:type and rdfs:label express prov:type and prov:label, and the
  influence-specific properties of §3.3/§4.3 (prov:atTime, prov:hadActivity, prov:hadGeneration,
  prov:hadUsage, prov:hadPlan, prov:hadRole, prov:atLocation, prov:startedAtTime,
  prov:endedAtTime, prov:value).

  Modelling notes:
  * The documents give the correspondence term by term (tables and cross-reference entries), not
    as one function.  `toTriples` assembles it: every PROV-DM relation becomes its unqualified
    triple (when both ends are present) and, when it carries an identifier, a time, extra
    parameters or attributes, the qualified form (qualification property, influence class,
    influencer property, extra properties).  A statement without identifier that needs the
    qualified form gets a blank node `_:q<n>`.
  * Bundles: PROV-O "does not specify how to encode Bundles in RDF" (§4 intro); not mapped.
  * Qualified names are rendered as `prefix:local` strings, values as `"lex"^^dt`; IRI
    resolution is not performed (see Dm.QualifiedName.toIRI).
-/

namespace Owl2Verify.SemWeb.Full.Prov.Mapping

set_option maxRecDepth 100000
open Owl2Verify.SemWeb.Full.Prov
open Owl2Verify.SemWeb.Full.Prov.Ontology

/-- Individuals: qualified names as `Name.ext`. -/
def idN (q : Dm.QualifiedName) : Name := .ext q.render
/-- Literal values. -/
def valN (v : Dm.Value) : Name := .ext ("\"" ++ v.lexical ++ "\"^^" ++ v.datatype.render)
/-- Times (xsd:dateTime literals). -/
def timeN (t : Dm.Time) : Name := .ext ("\"" ++ t ++ "\"^^xsd:dateTime")

def rdfsLabel : Name := .ext "rdfs:label"

/-- The PROV-O class named by a predefined type of PROV-DM Table 9 (via Table 10). -/
def typeClass : Dm.PredefinedType → P
  | .bundle => .«Bundle» | .collection => .«Collection» | .emptyCollection => .«EmptyCollection»
  | .organization => .«Organization» | .person => .«Person» | .plan => .«Plan»
  | .primarySource => .«PrimarySource» | .quotation => .«Quotation» | .revision => .«Revision»
  | .softwareAgent => .«SoftwareAgent»

/-- Attribute-value pairs on node `n`: prov:type ↦ rdf:type (predefined types become PROV-O
classes), prov:label ↦ rdfs:label, prov:location ↦ prov:atLocation, prov:role ↦ prov:hadRole,
prov:value ↦ prov:value, any other attribute ↦ itself. -/
def attrTriples (n : Name) (as : Dm.Attrs) : List Triple :=
  as.map (fun (a, v) => match Dm.reservedOf a with
    | some .type => match Dm.PredefinedType.all.find? (fun t => Dm.Value.qname t.qname == v) with
      | some t => (n, rdfType, pn (typeClass t))
      | none => (n, rdfType, if v.datatype == Dm.provQualifiedNameDT then .ext v.lexical else valN v)
    | some .label => (n, rdfsLabel, valN v)
    | some .location => (n, pn .«atLocation», valN v)
    | some .role => (n, pn .«hadRole», valN v)
    | some .value => (n, pn .«value», valN v)
    | none => (n, idN a, valN v))

/-- Optional triple. -/
def opt (s : Name) (p : P) (o : Option Name) : List Triple :=
  match o with
  | some o => [(s, pn p, o)]
  | none => []

/-- One row of the qualification pattern used by the mapping: unqualified property,
qualification property, influence class, influencer property (PROV-O Tables 2 and 3). -/
structure Pattern where
  unqualified : P
  qualProp : P
  cls : P
  influencer : P

def pGeneration : Pattern := ⟨.«wasGeneratedBy», .«qualifiedGeneration», .«Generation», .«activity»⟩
def pUsage : Pattern := ⟨.«used», .«qualifiedUsage», .«Usage», .«entity»⟩
def pCommunication : Pattern := ⟨.«wasInformedBy», .«qualifiedCommunication», .«Communication», .«activity»⟩
def pStart : Pattern := ⟨.«wasStartedBy», .«qualifiedStart», .«Start», .«entity»⟩
def pEnd : Pattern := ⟨.«wasEndedBy», .«qualifiedEnd», .«End», .«entity»⟩
def pInvalidation : Pattern := ⟨.«wasInvalidatedBy», .«qualifiedInvalidation», .«Invalidation», .«activity»⟩
def pDerivation : Pattern := ⟨.«wasDerivedFrom», .«qualifiedDerivation», .«Derivation», .«entity»⟩
def pRevision : Pattern := ⟨.«wasRevisionOf», .«qualifiedRevision», .«Revision», .«entity»⟩
def pQuotation : Pattern := ⟨.«wasQuotedFrom», .«qualifiedQuotation», .«Quotation», .«entity»⟩
def pPrimarySource : Pattern := ⟨.«hadPrimarySource», .«qualifiedPrimarySource», .«PrimarySource», .«entity»⟩
def pAttribution : Pattern := ⟨.«wasAttributedTo», .«qualifiedAttribution», .«Attribution», .«agent»⟩
def pAssociation : Pattern := ⟨.«wasAssociatedWith», .«qualifiedAssociation», .«Association», .«agent»⟩
def pDelegation : Pattern := ⟨.«actedOnBehalfOf», .«qualifiedDelegation», .«Delegation», .«agent»⟩
def pInfluence : Pattern := ⟨.«wasInfluencedBy», .«qualifiedInfluence», .«Influence», .«influencer»⟩

def patterns : List Pattern :=
  [pGeneration, pDerivation, pAttribution, pUsage, pCommunication, pAssociation, pDelegation,
   pInfluence, pPrimarySource, pQuotation, pRevision, pInvalidation, pStart, pEnd]

/-- The patterns used by the mapping are exactly the fourteen rows of PROV-O Tables 2 and 3. -/
theorem patterns_are_tables23 :
    patterns.map (fun p => (p.unqualified, p.qualProp, p.cls, p.influencer)) =
      (Ontology.table2 ++ Ontology.table3).map
        (fun r => (r.unqualified, r.qualProp, r.qualClass, r.influencerProp)) := by decide

/-- The qualified form of an influence from `s` to `o` (when known) through node `q`, with extra
triples on `q`. -/
def qualified (pat : Pattern) (s : Name) (o : Option Name) (q : Name) (extra : List Triple)
    (as : Dm.Attrs) : List Triple :=
  [(s, pn pat.qualProp, q), (q, rdfType, pn pat.cls)] ++ opt q pat.influencer o ++ extra ++
  attrTriples q as

/-- The unqualified triple, when both ends are known. -/
def unq (pat : Pattern) (s : Name) (o : Option Name) : List Triple := opt s pat.unqualified o

/-- Node for the qualified form: the identifier, or a blank node numbered `k`. -/
def qnode (id : Option Dm.Identifier) (k : Nat) : Name :=
  match id with
  | some i => idN i
  | none => .ext ("_:q" ++ toString k)

/-- Whether the qualified form is needed: an identifier, extra parameters or attributes. -/
def needsQ (id : Option Dm.Identifier) (extra : List Triple) (as : Dm.Attrs) : Bool :=
  id.isSome || !extra.isEmpty || !as.isEmpty

/-- The derivation pattern selected by prov:type (PROV-DM Table 10: Revision ↦ wasRevisionOf,
Revision; Quotation ↦ wasQuotedFrom, Quotation; Primary Source ↦ hadPrimarySource,
PrimarySource). -/
def derivationPattern (as : Dm.Attrs) : Pattern :=
  let st := Dm.Statement.derivation ⟨none, ⟨none, ""⟩, ⟨none, ""⟩, none, none, none, as⟩
  if st.hasType .revision then pRevision
  else if st.hasType .quotation then pQuotation
  else if st.hasType .primarySource then pPrimarySource
  else pDerivation

/-- PROV-DM description ↦ PROV-O triples (`k` numbers the blank node if one is needed). -/
def toTriples (k : Nat) : Dm.Statement → List Triple
  | .entity x => (idN x.id, rdfType, pn .«Entity») :: attrTriples (idN x.id) x.attributes
  | .activity x => [(idN x.id, rdfType, pn .«Activity»)] ++
      opt (idN x.id) .«startedAtTime» (x.startTime.map timeN) ++
      opt (idN x.id) .«endedAtTime» (x.endTime.map timeN) ++ attrTriples (idN x.id) x.attributes
  | .agent x => (idN x.id, rdfType, pn .«Agent») :: attrTriples (idN x.id) x.attributes
  | .generation x =>
    let q := qnode x.id k
    let extra := opt q .«atTime» (x.time.map timeN)
    unq pGeneration (idN x.entity) (x.activity.map idN) ++
    (if needsQ x.id extra x.attributes || x.activity.isNone then
      qualified pGeneration (idN x.entity) (x.activity.map idN) q extra x.attributes else [])
  | .usage x =>
    let q := qnode x.id k
    let extra := opt q .«atTime» (x.time.map timeN)
    unq pUsage (idN x.activity) (x.entity.map idN) ++
    (if needsQ x.id extra x.attributes || x.entity.isNone then
      qualified pUsage (idN x.activity) (x.entity.map idN) q extra x.attributes else [])
  | .communication x =>
    let q := qnode x.id k
    unq pCommunication (idN x.informed) (some (idN x.informant)) ++
    (if needsQ x.id [] x.attributes then
      qualified pCommunication (idN x.informed) (some (idN x.informant)) q [] x.attributes else [])
  | .start x =>
    let q := qnode x.id k
    let extra := opt q .«hadActivity» (x.starter.map idN) ++ opt q .«atTime» (x.time.map timeN)
    unq pStart (idN x.activity) (x.trigger.map idN) ++
    (if needsQ x.id extra x.attributes || x.trigger.isNone then
      qualified pStart (idN x.activity) (x.trigger.map idN) q extra x.attributes else [])
  | .end x =>
    let q := qnode x.id k
    let extra := opt q .«hadActivity» (x.ender.map idN) ++ opt q .«atTime» (x.time.map timeN)
    unq pEnd (idN x.activity) (x.trigger.map idN) ++
    (if needsQ x.id extra x.attributes || x.trigger.isNone then
      qualified pEnd (idN x.activity) (x.trigger.map idN) q extra x.attributes else [])
  | .invalidation x =>
    let q := qnode x.id k
    let extra := opt q .«atTime» (x.time.map timeN)
    unq pInvalidation (idN x.entity) (x.activity.map idN) ++
    (if needsQ x.id extra x.attributes || x.activity.isNone then
      qualified pInvalidation (idN x.entity) (x.activity.map idN) q extra x.attributes else [])
  | .derivation x =>
    let q := qnode x.id k
    let pat := derivationPattern x.attributes
    let extra := opt q .«hadActivity» (x.activity.map idN) ++
      opt q .«hadGeneration» (x.generation.map idN) ++ opt q .«hadUsage» (x.usage.map idN)
    -- the prov:type attribute that selected the pattern is expressed by the class itself
    unq pat (idN x.generatedEntity) (some (idN x.usedEntity)) ++
    (if needsQ x.id extra x.attributes then
      qualified pat (idN x.generatedEntity) (some (idN x.usedEntity)) q extra x.attributes else [])
  | .attribution x =>
    let q := qnode x.id k
    unq pAttribution (idN x.entity) (some (idN x.agent)) ++
    (if needsQ x.id [] x.attributes then
      qualified pAttribution (idN x.entity) (some (idN x.agent)) q [] x.attributes else [])
  | .association x =>
    let q := qnode x.id k
    let extra := opt q .«hadPlan» (x.plan.map idN)
    unq pAssociation (idN x.activity) (x.agent.map idN) ++
    (if needsQ x.id extra x.attributes || x.agent.isNone then
      qualified pAssociation (idN x.activity) (x.agent.map idN) q extra x.attributes else [])
  | .delegation x =>
    let q := qnode x.id k
    let extra := opt q .«hadActivity» (x.activity.map idN)
    unq pDelegation (idN x.delegate) (some (idN x.responsible)) ++
    (if needsQ x.id extra x.attributes then
      qualified pDelegation (idN x.delegate) (some (idN x.responsible)) q extra x.attributes else [])
  | .influence x =>
    let q := qnode x.id k
    unq pInfluence (idN x.influencee) (some (idN x.influencer)) ++
    (if needsQ x.id [] x.attributes then
      qualified pInfluence (idN x.influencee) (some (idN x.influencer)) q [] x.attributes else [])
  | .specialization x => [(idN x.specificEntity, pn .«specializationOf», idN x.generalEntity)]
  | .alternate x => [(idN x.alternate1, pn .«alternateOf», idN x.alternate2)]
  | .membership x => [(idN x.collection, pn .«hadMember», idN x.entity)]

/-- A list of descriptions (blank nodes numbered by position). -/
def instanceTriples (sts : List Dm.Statement) : List Triple :=
  ((List.range sts.length).zip sts).flatMap (fun (k, st) => toTriples k st)

/-! ## Back from PROV-O: the binary (core) relations -/

/-- The unqualified PROV-O properties that correspond to PROV-DM binary relations. -/
def binaryProps : List P :=
  patterns.map (·.unqualified) ++ [.«specializationOf», .«alternateOf», .«hadMember»]

/-- PROV-O → PROV-DM direction for the binary relations: the (property, subject, object)
triples with a PROV-DM counterpart. -/
def fromTriples (G : List Triple) : List (P × Name × Name) :=
  G.filterMap (fun (s, p, o) => match p with
    | .prov p' => if binaryProps.contains p' then some (p', s, o) else none
    | _ => none)

/-- Saturating the qualified form alone yields the unqualified relation (property chains): the
qualified triples of a generation with identifier, without the unqualified triple. -/
def qualifiedOnly : List Triple :=
  [(.ext "ex:e1", pn .«qualifiedGeneration», .ext "ex:g1"), (.ext "ex:g1", rdfType, pn .«Generation»),
   (.ext "ex:g1", pn .«activity», .ext "ex:a1")]

/-! ## Validation on PROV-DM examples -/

namespace Examples
open Dm Dm.Examples

/-- Example 30 (derivation with activity, generation, usage), Example 31 (revision), Example 36
(association with role) and its plan entity, Example 38 (delegation): mapped, saturated, and
checked against every axiom of the ontology. -/
def mapped : List Triple := instanceTriples [ex30, ex31, ex36, ex36plan, ex38]

theorem examples_model : Ontology.modelB (Ontology.saturate 6 mapped) = true := by decide +kernel

/-- Examples 19, 21, 27 (generation, usage, invalidation with times), 43 (specialization), 46
(empty collection), 48-50 (label, location, value-bearing usage) likewise. -/
def mapped2 : List Triple := instanceTriples [ex19, ex21, ex27, ex43, ex46, ex48, ex49, ex50]

theorem examples_model2 : Ontology.modelB (Ontology.saturate 6 mapped2) = true := by decide +kernel

/-- The core binary relations of the examples are recovered from the triples. -/
theorem examples_round_trip :
    fromTriples (instanceTriples [ex19, ex30, ex31, ex38]) =
      [(.«wasGeneratedBy», .ext "e1", .ext "a1"), (.«wasDerivedFrom», .ext "e2", .ext "e1"),
       (.«wasRevisionOf», .ext "tr:WD-prov-dm-20111215", .ext "tr:WD-prov-dm-20111018"),
       (.«actedOnBehalfOf», .ext "ag1", .ext "ag2")] := by decide

/-- The revision of Example 31 is also a derivation and an influence after saturation
(wasRevisionOf ⊑ wasDerivedFrom ⊑ wasInfluencedBy). -/
theorem revision_is_derivation :
    let G := Ontology.saturate 6 (instanceTriples [ex31])
    G.contains (.ext "tr:WD-prov-dm-20111215", pn .«wasDerivedFrom», .ext "tr:WD-prov-dm-20111018")
      = true ∧
    G.contains (.ext "tr:WD-prov-dm-20111215", pn .«wasInfluencedBy», .ext "tr:WD-prov-dm-20111018")
      = true := by decide

/-- The property chain recovers the unqualified relation from the qualified form. -/
theorem chain_recovers_unqualified :
    (Ontology.saturate 4 qualifiedOnly).contains
      (.ext "ex:e1", pn .«wasGeneratedBy», .ext "ex:a1") = true := by decide

end Examples

end Owl2Verify.SemWeb.Full.Prov.Mapping
