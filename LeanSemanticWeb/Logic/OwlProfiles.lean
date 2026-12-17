/-!
  LeanSemanticWeb.Logic.OwlProfiles
  Audit of the W3C OWL 2 Web Ontology Language Profiles (Second Edition, 11 Dec 2012),
  https://www.w3.org/TR/owl2-profiles/

  Part A. The OWL 2 RL/RDF rules (Tables 4-9 of Section 4.3), transcribed as
          first-order implications over a ternary predicate `T`, and two
          counterexamples to Theorem PR1:
          * PROF-1 (completeness direction): qualified data max-cardinality
            restrictions (`owl:onDataRange`) are in the OWL 2 RL grammar, but no
            rule mentions `owl:onDataRange`; an inconsistent RL ontology is not
            detected (countermodel of FO(RDF(O1)) ∪ R).
          * PROF-2 (soundness direction): `prp-key` fires on anonymous
            individuals, although the Direct Semantics restricts keys to NAMED
            elements; the rules entail a class assertion that O1 does not entail.
  Part B. PROF-3, a READING question: read literally, the OWL 2 EL range/chain
          global restriction (Section 2.2.6) counts only `SubObjectPropertyOf`
          steps, and `EquivalentObjectProperties` bypasses it.  A general,
          semantics-preserving rewriting makes every EL+range+chain TBox pass the
          literal reading.  Under the reading of the cited source (Baader-Brandt-Lutz
          2008, where an equivalence is two inclusions), which OWL API also
          implements, the rewritten witness is rejected (`tau_O_bad_violates_BBL`).
          GAP: the PSPACE-hardness consequence (BBL 2008, Thm 2) and the Section 11.2
          compliance of that construction are cited and argued, not formalised.

  Core Lean only, no `sorry`, no `axiom`, no `native_decide`.
-/

namespace LeanSemanticWeb.Logic.OwlProfiles

/-! ## Part A: OWL 2 RL/RDF rules -/

/-- The built-in vocabulary that occurs in the OWL 2 RL/RDF rules (plus the few
    IRIs needed to write the RDF mapping of the witnesses). -/
inductive V where
  | rdf_type | rdf_first | rdf_rest | rdf_nil
  | rdfs_subClassOf | rdfs_subPropertyOf | rdfs_domain | rdfs_range | rdfs_Datatype
  | sameAs | differentFrom | AllDifferent | members | distinctMembers
  | AnnotationProperty | FunctionalProperty | InverseFunctionalProperty
  | IrreflexiveProperty | SymmetricProperty | AsymmetricProperty | TransitiveProperty
  | propertyChainAxiom | equivalentProperty | propertyDisjointWith
  | AllDisjointProperties | inverseOf | hasKey
  | sourceIndividual | assertionProperty | targetIndividual | targetValue
  | Thing | Nothing | Class | intersectionOf | unionOf | complementOf
  | someValuesFrom | onProperty | allValuesFrom | hasValue
  | maxCardinality | maxQualifiedCardinality | onClass | oneOf
  | equivalentClass | disjointWith | AllDisjointClasses
  | ObjectProperty | DatatypeProperty
  | Restriction | Ontology | NamedIndividual | onDataRange
  /-- The nine built-in annotation properties of OWL 2 (rdfs:label, rdfs:comment,
      rdfs:seeAlso, rdfs:isDefinedBy, owl:deprecated, owl:versionInfo,
      owl:priorVersion, owl:backwardCompatibleWith, owl:incompatibleWith). -/
  | builtinAnn (k : Fin 9)
  deriving DecidableEq, Repr

/-- Generalised RDF terms.  MODELLING CHOICES:
    * `lit v` is a literal identified by its data value `v : Val`; lexical
      variants of one value are merged.  This is the quotient that the rules
      `dt-eq` + `eq-rep-*` compute anyway, so it loses nothing for the
      ground-triple questions studied here.
    * `Val` (data values) and `DT` (datatypes supported in RL) are arbitrary
      types, and value-space membership `mem : DT → Val → Prop` is arbitrary, so
      all theorems hold for every datatype map.
    * `user s` are user IRIs, `bn k` blank nodes. -/
inductive Term (Val DT : Type) where
  | iri (v : V)
  | dt (d : DT)
  | lit (v : Val)
  | bn (k : Nat)
  | user (s : String)

section Rules
variable {Val DT : Type}

local notation "ι" => Term.iri

/-- `LIST[h, e1, ..., en]` of Table 3 (defined for n ≥ 1). -/
def IsList (T : Term Val DT → Term Val DT → Term Val DT → Prop) :
    Term Val DT → List (Term Val DT) → Prop
  | _, [] => False
  | h, [e] => T h (ι .rdf_first) e ∧ T h (ι .rdf_rest) (ι .rdf_nil)
  | h, e :: es => T h (ι .rdf_first) e ∧ ∃ z, T h (ι .rdf_rest) z ∧ IsList T z es

/-- `T(u1, p1, u2) ... T(un, pn, un+1)` of rule prp-spo2. -/
def Path (T : Term Val DT → Term Val DT → Term Val DT → Prop) :
    Term Val DT → List (Term Val DT) → Term Val DT → Prop
  | u, [], v => u = v
  | u, p :: ps, v => ∃ w, T u p w ∧ Path T w ps v

/-- "for each 1 ≤ i < j ≤ n": some pair of positions i < j satisfies `P`. -/
def PairHit {α : Type} (l : List α) (P : α → α → Prop) : Prop :=
  ∃ i j : Nat, i < j ∧ ∃ zi zj, l[i]? = some zi ∧ l[j]? = some zj ∧ P zi zj

/-- A first-order model of the OWL 2 RL/RDF rules R (Tables 4-9), with `T` the
    interpretation of the triple predicate over the Herbrand-style domain of
    terms.  Rules whose head is `false` are stated as `body → False`.
    `zero`/`one` are the data values of "0"/"1"^^xsd:nonNegativeInteger. -/
structure RLModel (mem : DT → Val → Prop) (zero one : Val)
    (T : Term Val DT → Term Val DT → Term Val DT → Prop) : Prop where
  -- Table 4
  eq_ref : ∀ s p o, T s p o → T s (ι .sameAs) s ∧ T p (ι .sameAs) p ∧ T o (ι .sameAs) o
  eq_sym : ∀ x y, T x (ι .sameAs) y → T y (ι .sameAs) x
  eq_trans : ∀ x y z, T x (ι .sameAs) y → T y (ι .sameAs) z → T x (ι .sameAs) z
  eq_rep_s : ∀ s s' p o, T s (ι .sameAs) s' → T s p o → T s' p o
  eq_rep_p : ∀ s p p' o, T p (ι .sameAs) p' → T s p o → T s p' o
  eq_rep_o : ∀ s p o o', T o (ι .sameAs) o' → T s p o → T s p o'
  eq_diff1 : ∀ x y, T x (ι .sameAs) y → T x (ι .differentFrom) y → False
  eq_diff2 : ∀ x y zs, T x (ι .rdf_type) (ι .AllDifferent) → T x (ι .members) y →
    IsList T y zs → PairHit zs (fun a b => T a (ι .sameAs) b) → False
  eq_diff3 : ∀ x y zs, T x (ι .rdf_type) (ι .AllDifferent) → T x (ι .distinctMembers) y →
    IsList T y zs → PairHit zs (fun a b => T a (ι .sameAs) b) → False
  -- Table 5
  prp_ap : ∀ k, T (ι (.builtinAnn k)) (ι .rdf_type) (ι .AnnotationProperty)
  prp_dom : ∀ p c x y, T p (ι .rdfs_domain) c → T x p y → T x (ι .rdf_type) c
  prp_rng : ∀ p c x y, T p (ι .rdfs_range) c → T x p y → T y (ι .rdf_type) c
  prp_fp : ∀ p x y1 y2, T p (ι .rdf_type) (ι .FunctionalProperty) → T x p y1 → T x p y2 →
    T y1 (ι .sameAs) y2
  prp_ifp : ∀ p x1 x2 y, T p (ι .rdf_type) (ι .InverseFunctionalProperty) → T x1 p y →
    T x2 p y → T x1 (ι .sameAs) x2
  prp_irp : ∀ p x, T p (ι .rdf_type) (ι .IrreflexiveProperty) → T x p x → False
  prp_symp : ∀ p x y, T p (ι .rdf_type) (ι .SymmetricProperty) → T x p y → T y p x
  prp_asyp : ∀ p x y, T p (ι .rdf_type) (ι .AsymmetricProperty) → T x p y → T y p x → False
  prp_trp : ∀ p x y z, T p (ι .rdf_type) (ι .TransitiveProperty) → T x p y → T y p z →
    T x p z
  prp_spo1 : ∀ p1 p2 x y, T p1 (ι .rdfs_subPropertyOf) p2 → T x p1 y → T x p2 y
  prp_spo2 : ∀ p x ps u v, T p (ι .propertyChainAxiom) x → IsList T x ps → Path T u ps v →
    T u p v
  prp_eqp1 : ∀ p1 p2 x y, T p1 (ι .equivalentProperty) p2 → T x p1 y → T x p2 y
  prp_eqp2 : ∀ p1 p2 x y, T p1 (ι .equivalentProperty) p2 → T x p2 y → T x p1 y
  prp_pdw : ∀ p1 p2 x y, T p1 (ι .propertyDisjointWith) p2 → T x p1 y → T x p2 y → False
  prp_adp : ∀ x y ps u v, T x (ι .rdf_type) (ι .AllDisjointProperties) → T x (ι .members) y →
    IsList T y ps → PairHit ps (fun pi pj => T u pi v ∧ T u pj v) → False
  prp_inv1 : ∀ p1 p2 x y, T p1 (ι .inverseOf) p2 → T x p1 y → T y p2 x
  prp_inv2 : ∀ p1 p2 x y, T p1 (ι .inverseOf) p2 → T x p2 y → T y p1 x
  prp_key : ∀ c u ps zs x y, T c (ι .hasKey) u → IsList T u ps → zs.length = ps.length →
    T x (ι .rdf_type) c → T y (ι .rdf_type) c →
    (∀ pz ∈ ps.zip zs, T x pz.1 pz.2 ∧ T y pz.1 pz.2) → T x (ι .sameAs) y
  prp_npa1 : ∀ x i1 p i2, T x (ι .sourceIndividual) i1 → T x (ι .assertionProperty) p →
    T x (ι .targetIndividual) i2 → T i1 p i2 → False
  prp_npa2 : ∀ x i p lt, T x (ι .sourceIndividual) i → T x (ι .assertionProperty) p →
    T x (ι .targetValue) lt → T i p lt → False
  -- Table 6
  cls_thing : T (ι .Thing) (ι .rdf_type) (ι .Class)
  cls_nothing1 : T (ι .Nothing) (ι .rdf_type) (ι .Class)
  cls_nothing2 : ∀ x, T x (ι .rdf_type) (ι .Nothing) → False
  cls_int1 : ∀ c x cs y, T c (ι .intersectionOf) x → IsList T x cs →
    (∀ ci ∈ cs, T y (ι .rdf_type) ci) → T y (ι .rdf_type) c
  cls_int2 : ∀ c x cs y, T c (ι .intersectionOf) x → IsList T x cs →
    T y (ι .rdf_type) c → ∀ ci ∈ cs, T y (ι .rdf_type) ci
  cls_uni : ∀ c x cs y, T c (ι .unionOf) x → IsList T x cs →
    ∀ ci ∈ cs, T y (ι .rdf_type) ci → T y (ι .rdf_type) c
  cls_com : ∀ c1 c2 x, T c1 (ι .complementOf) c2 → T x (ι .rdf_type) c1 →
    T x (ι .rdf_type) c2 → False
  cls_svf1 : ∀ x y p u v, T x (ι .someValuesFrom) y → T x (ι .onProperty) p → T u p v →
    T v (ι .rdf_type) y → T u (ι .rdf_type) x
  cls_svf2 : ∀ x p u v, T x (ι .someValuesFrom) (ι .Thing) → T x (ι .onProperty) p →
    T u p v → T u (ι .rdf_type) x
  cls_avf : ∀ x y p u v, T x (ι .allValuesFrom) y → T x (ι .onProperty) p →
    T u (ι .rdf_type) x → T u p v → T v (ι .rdf_type) y
  cls_hv1 : ∀ x y p u, T x (ι .hasValue) y → T x (ι .onProperty) p →
    T u (ι .rdf_type) x → T u p y
  cls_hv2 : ∀ x y p u, T x (ι .hasValue) y → T x (ι .onProperty) p → T u p y →
    T u (ι .rdf_type) x
  cls_maxc1 : ∀ x p u y, T x (ι .maxCardinality) (.lit zero) → T x (ι .onProperty) p →
    T u (ι .rdf_type) x → T u p y → False
  cls_maxc2 : ∀ x p u y1 y2, T x (ι .maxCardinality) (.lit one) → T x (ι .onProperty) p →
    T u (ι .rdf_type) x → T u p y1 → T u p y2 → T y1 (ι .sameAs) y2
  cls_maxqc1 : ∀ x p c u y, T x (ι .maxQualifiedCardinality) (.lit zero) →
    T x (ι .onProperty) p → T x (ι .onClass) c → T u (ι .rdf_type) x → T u p y →
    T y (ι .rdf_type) c → False
  cls_maxqc2 : ∀ x p u y, T x (ι .maxQualifiedCardinality) (.lit zero) →
    T x (ι .onProperty) p → T x (ι .onClass) (ι .Thing) → T u (ι .rdf_type) x → T u p y →
    False
  cls_maxqc3 : ∀ x p c u y1 y2, T x (ι .maxQualifiedCardinality) (.lit one) →
    T x (ι .onProperty) p → T x (ι .onClass) c → T u (ι .rdf_type) x →
    T u p y1 → T y1 (ι .rdf_type) c → T u p y2 → T y2 (ι .rdf_type) c →
    T y1 (ι .sameAs) y2
  cls_maxqc4 : ∀ x p u y1 y2, T x (ι .maxQualifiedCardinality) (.lit one) →
    T x (ι .onProperty) p → T x (ι .onClass) (ι .Thing) → T u (ι .rdf_type) x →
    T u p y1 → T u p y2 → T y1 (ι .sameAs) y2
  cls_oo : ∀ c x ys, T c (ι .oneOf) x → IsList T x ys → ∀ yi ∈ ys, T yi (ι .rdf_type) c
  -- Table 7
  cax_sco : ∀ c1 c2 x, T c1 (ι .rdfs_subClassOf) c2 → T x (ι .rdf_type) c1 →
    T x (ι .rdf_type) c2
  cax_eqc1 : ∀ c1 c2 x, T c1 (ι .equivalentClass) c2 → T x (ι .rdf_type) c1 →
    T x (ι .rdf_type) c2
  cax_eqc2 : ∀ c1 c2 x, T c1 (ι .equivalentClass) c2 → T x (ι .rdf_type) c2 →
    T x (ι .rdf_type) c1
  cax_dw : ∀ c1 c2 x, T c1 (ι .disjointWith) c2 → T x (ι .rdf_type) c1 →
    T x (ι .rdf_type) c2 → False
  cax_adc : ∀ x y cs z, T x (ι .rdf_type) (ι .AllDisjointClasses) → T x (ι .members) y →
    IsList T y cs → PairHit cs (fun ci cj => T z (ι .rdf_type) ci ∧ T z (ι .rdf_type) cj) →
    False
  -- Table 8 (literals are identified with their data values, see `Term`)
  dt_type1 : ∀ d, T (.dt d) (ι .rdf_type) (ι .rdfs_Datatype)
  dt_type2 : ∀ v d, mem d v → T (.lit v) (ι .rdf_type) (.dt d)
  dt_eq : ∀ v, T (.lit v) (ι .sameAs) (.lit v)
  dt_diff : ∀ v w, v ≠ w → T (.lit v) (ι .differentFrom) (.lit w)
  dt_not_type : ∀ v d, ¬ mem d v → T (.lit v) (ι .rdf_type) (.dt d) → False
  -- Table 9
  scm_cls : ∀ c, T c (ι .rdf_type) (ι .Class) →
    T c (ι .rdfs_subClassOf) c ∧ T c (ι .equivalentClass) c ∧
    T c (ι .rdfs_subClassOf) (ι .Thing) ∧ T (ι .Nothing) (ι .rdfs_subClassOf) c
  scm_sco : ∀ c1 c2 c3, T c1 (ι .rdfs_subClassOf) c2 → T c2 (ι .rdfs_subClassOf) c3 →
    T c1 (ι .rdfs_subClassOf) c3
  scm_eqc1 : ∀ c1 c2, T c1 (ι .equivalentClass) c2 →
    T c1 (ι .rdfs_subClassOf) c2 ∧ T c2 (ι .rdfs_subClassOf) c1
  scm_eqc2 : ∀ c1 c2, T c1 (ι .rdfs_subClassOf) c2 → T c2 (ι .rdfs_subClassOf) c1 →
    T c1 (ι .equivalentClass) c2
  scm_op : ∀ p, T p (ι .rdf_type) (ι .ObjectProperty) →
    T p (ι .rdfs_subPropertyOf) p ∧ T p (ι .equivalentProperty) p
  scm_dp : ∀ p, T p (ι .rdf_type) (ι .DatatypeProperty) →
    T p (ι .rdfs_subPropertyOf) p ∧ T p (ι .equivalentProperty) p
  scm_spo : ∀ p1 p2 p3, T p1 (ι .rdfs_subPropertyOf) p2 → T p2 (ι .rdfs_subPropertyOf) p3 →
    T p1 (ι .rdfs_subPropertyOf) p3
  scm_eqp1 : ∀ p1 p2, T p1 (ι .equivalentProperty) p2 →
    T p1 (ι .rdfs_subPropertyOf) p2 ∧ T p2 (ι .rdfs_subPropertyOf) p1
  scm_eqp2 : ∀ p1 p2, T p1 (ι .rdfs_subPropertyOf) p2 → T p2 (ι .rdfs_subPropertyOf) p1 →
    T p1 (ι .equivalentProperty) p2
  scm_dom1 : ∀ p c1 c2, T p (ι .rdfs_domain) c1 → T c1 (ι .rdfs_subClassOf) c2 →
    T p (ι .rdfs_domain) c2
  scm_dom2 : ∀ p1 p2 c, T p2 (ι .rdfs_domain) c → T p1 (ι .rdfs_subPropertyOf) p2 →
    T p1 (ι .rdfs_domain) c
  scm_rng1 : ∀ p c1 c2, T p (ι .rdfs_range) c1 → T c1 (ι .rdfs_subClassOf) c2 →
    T p (ι .rdfs_range) c2
  scm_rng2 : ∀ p1 p2 c, T p2 (ι .rdfs_range) c → T p1 (ι .rdfs_subPropertyOf) p2 →
    T p1 (ι .rdfs_range) c
  scm_hv : ∀ c1 c2 i p1 p2, T c1 (ι .hasValue) i → T c1 (ι .onProperty) p1 →
    T c2 (ι .hasValue) i → T c2 (ι .onProperty) p2 → T p1 (ι .rdfs_subPropertyOf) p2 →
    T c1 (ι .rdfs_subClassOf) c2
  scm_svf1 : ∀ c1 c2 y1 y2 p, T c1 (ι .someValuesFrom) y1 → T c1 (ι .onProperty) p →
    T c2 (ι .someValuesFrom) y2 → T c2 (ι .onProperty) p → T y1 (ι .rdfs_subClassOf) y2 →
    T c1 (ι .rdfs_subClassOf) c2
  scm_svf2 : ∀ c1 c2 y p1 p2, T c1 (ι .someValuesFrom) y → T c1 (ι .onProperty) p1 →
    T c2 (ι .someValuesFrom) y → T c2 (ι .onProperty) p2 → T p1 (ι .rdfs_subPropertyOf) p2 →
    T c1 (ι .rdfs_subClassOf) c2
  scm_avf1 : ∀ c1 c2 y1 y2 p, T c1 (ι .allValuesFrom) y1 → T c1 (ι .onProperty) p →
    T c2 (ι .allValuesFrom) y2 → T c2 (ι .onProperty) p → T y1 (ι .rdfs_subClassOf) y2 →
    T c1 (ι .rdfs_subClassOf) c2
  scm_avf2 : ∀ c1 c2 y p1 p2, T c1 (ι .allValuesFrom) y → T c1 (ι .onProperty) p1 →
    T c2 (ι .allValuesFrom) y → T c2 (ι .onProperty) p2 → T p1 (ι .rdfs_subPropertyOf) p2 →
    T c2 (ι .rdfs_subClassOf) c1
  scm_int : ∀ c x cs, T c (ι .intersectionOf) x → IsList T x cs →
    ∀ ci ∈ cs, T c (ι .rdfs_subClassOf) ci
  scm_uni : ∀ c x cs, T c (ι .unionOf) x → IsList T x cs →
    ∀ ci ∈ cs, T ci (ι .rdfs_subClassOf) c

end Rules


/-! ### PROF-1: qualified data max-cardinality is not covered by the rules

O1 (OWL 2 RL, functional syntax):
    Declaration(Class(:A))  Declaration(DataProperty(:dp))  Declaration(NamedIndividual(:a))
    SubClassOf(:A DataMaxCardinality(1 :dp xsd:integer))
    ClassAssertion(:A :a)
    DataPropertyAssertion(:dp :a "5"^^xsd:integer)
    DataPropertyAssertion(:dp :a "6"^^xsd:integer)
O1 is inconsistent under the Direct Semantics, so O1 entails O2 = { ClassAssertion(:B :a) }.
RDF(O1) (OWL 2 Mapping to RDF Graphs, Table 1, `DataMaxCardinality( n DPE DR )`) uses
`owl:maxQualifiedCardinality` + `owl:onDataRange`; no rule of Tables 4-9 mentions
`owl:onDataRange`, and we exhibit a model of FO(RDF(O1)) ∪ R in which `T(:a, rdf:type, :B)`
is false (and `false` is not derived). -/

section DMC
variable {Val DT : Type}

local notation "ι" => Term.iri

/-- User IRIs and the blank node of the restriction. -/
abbrev uA : Term Val DT := .user "A"
abbrev uB : Term Val DT := .user "B"
abbrev ua : Term Val DT := .user "a"
abbrev udp : Term Val DT := .user "dp"
abbrev uont : Term Val DT := .user "ont"
abbrev rB : Term Val DT := .bn 0

/-- RDF(O1): ontology header, declarations, the restriction and the assertions.
    `one` is the value of "1"^^xsd:nonNegativeInteger, `v5`, `v6` those of the two
    integer literals, `dInt` the datatype xsd:integer. -/
def graphDMC (one v5 v6 : Val) (dInt : DT) : List (Term Val DT × Term Val DT × Term Val DT) :=
  [ (uont, ι .rdf_type, ι .Ontology),
    (uA, ι .rdf_type, ι .Class),
    (udp, ι .rdf_type, ι .DatatypeProperty),
    (ua, ι .rdf_type, ι .NamedIndividual),
    (rB, ι .rdf_type, ι .Restriction),
    (rB, ι .onProperty, udp),
    (rB, ι .maxQualifiedCardinality, .lit one),
    (rB, ι .onDataRange, .dt dInt),
    (uA, ι .rdfs_subClassOf, rB),
    (ua, ι .rdf_type, uA),
    (ua, udp, .lit v5),
    (ua, udp, .lit v6) ]

/-- Finite part of the countermodel: RDF(O1) plus everything the rules add over
    user/built-in IRIs. -/
def baseDMC (one v5 v6 : Val) (dInt : DT) : List (Term Val DT × Term Val DT × Term Val DT) :=
  graphDMC one v5 v6 dInt ++
  [ (ua, ι .rdf_type, rB), (ua, ι .rdf_type, ι .Thing),
    (ι .Thing, ι .rdf_type, ι .Class), (ι .Nothing, ι .rdf_type, ι .Class),
    (uA, ι .rdfs_subClassOf, uA), (uA, ι .rdfs_subClassOf, ι .Thing),
    (ι .Nothing, ι .rdfs_subClassOf, uA), (ι .Nothing, ι .rdfs_subClassOf, rB),
    (ι .Thing, ι .rdfs_subClassOf, ι .Thing), (ι .Nothing, ι .rdfs_subClassOf, ι .Thing),
    (ι .Nothing, ι .rdfs_subClassOf, ι .Nothing),
    (uA, ι .equivalentClass, uA), (ι .Thing, ι .equivalentClass, ι .Thing),
    (ι .Nothing, ι .equivalentClass, ι .Nothing),
    (udp, ι .rdfs_subPropertyOf, udp), (udp, ι .equivalentProperty, udp) ]

/-- The countermodel: identity `owl:sameAs`, `owl:differentFrom` between distinct
    values, datatype typing, and the finite part. -/
def SDMC (mem : DT → Val → Prop) (one v5 v6 : Val) (dInt : DT)
    (s p o : Term Val DT) : Prop :=
  (p = ι .sameAs ∧ s = o) ∨
  (p = ι .differentFrom ∧ ∃ v w, s = .lit v ∧ o = .lit w ∧ v ≠ w) ∨
  (p = ι .rdf_type ∧ o = ι .rdfs_Datatype ∧ ∃ d, s = .dt d) ∨
  (p = ι .rdf_type ∧ ∃ v d, s = .lit v ∧ o = .dt d ∧ mem d v) ∨
  (s, p, o) ∈ baseDMC one v5 v6 dInt ∨
  (p = ι .rdf_type ∧ o = ι .AnnotationProperty ∧ ∃ k, s = ι (.builtinAnn k))

theorem SDMC_iri {mem : DT → Val → Prop} {one v5 v6 : Val} {dInt : DT} {s o : Term Val DT}
    {q : V} (h : SDMC mem one v5 v6 dInt s (ι q) o)
    (h1 : q ≠ .sameAs) (h2 : q ≠ .differentFrom) (h3 : q ≠ .rdf_type) :
    (s, ι q, o) ∈ baseDMC one v5 v6 dInt := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩
  all_goals first | exact h | (cases h; contradiction)

end DMC

section DMCProof
variable {Val DT : Type}

macro "rl_auto" : tactic => `(tactic| (intros; simp_all [SDMC, baseDMC, graphDMC]))

-- `rl_split`: case-split hypothesis `h` about the countermodel into its finitely many shapes.
set_option hygiene false in
macro "rl_split" : tactic =>
  `(tactic| (simp [SDMC, baseDMC, graphDMC] at h;
             repeat' (obtain h | h := h)
             all_goals simp_all [SDMC, baseDMC, graphDMC]))

theorem SDMC_model (mem : DT → Val → Prop) (zero one v5 v6 : Val) (dInt : DT) :
    RLModel mem zero one (SDMC mem one v5 v6 dInt) where
  eq_ref := by rl_auto
  eq_sym := by rl_auto
  eq_trans := by rl_auto
  eq_rep_s := by rl_auto
  eq_rep_p := by rl_auto
  eq_rep_o := by rl_auto
  eq_diff1 := by
    intro x y h1 h2
    simp [SDMC, baseDMC, graphDMC] at h1 h2
    subst h1
    obtain ⟨v, rfl, w, hw, hne⟩ := h2
    cases hw
    exact hne rfl
  eq_diff2 := by rl_auto
  eq_diff3 := by rl_auto
  prp_ap := by rl_auto
  prp_dom := by rl_auto
  prp_rng := by rl_auto
  prp_fp := by rl_auto
  prp_ifp := by rl_auto
  prp_irp := by rl_auto
  prp_symp := by rl_auto
  prp_asyp := by rl_auto
  prp_trp := by rl_auto
  prp_spo1 := by rl_auto
  prp_spo2 := by rl_auto
  prp_eqp1 := by rl_auto
  prp_eqp2 := by rl_auto
  prp_pdw := by rl_auto
  prp_adp := by rl_auto
  prp_inv1 := by rl_auto
  prp_inv2 := by rl_auto
  prp_key := by rl_auto
  prp_npa1 := by rl_auto
  prp_npa2 := by rl_auto
  cls_thing := by rl_auto
  cls_nothing1 := by rl_auto
  cls_nothing2 := by rl_auto
  cls_int1 := by rl_auto
  cls_int2 := by rl_auto
  cls_uni := by rl_auto
  cls_com := by rl_auto
  cls_svf1 := by rl_auto
  cls_svf2 := by rl_auto
  cls_avf := by rl_auto
  cls_hv1 := by rl_auto
  cls_hv2 := by rl_auto
  cls_maxc1 := by rl_auto
  cls_maxc2 := by rl_auto
  cls_maxqc1 := by rl_auto
  cls_maxqc2 := by rl_auto
  cls_maxqc3 := by rl_auto
  cls_maxqc4 := by rl_auto
  cls_oo := by rl_auto
  cax_sco := by
    intro c1 c2 x h h2
    rl_split
  cax_eqc1 := by
    intro c1 c2 x h h2
    rl_split
  cax_eqc2 := by
    intro c1 c2 x h h2
    rl_split
  cax_dw := by rl_auto
  cax_adc := by rl_auto
  dt_type1 := by rl_auto
  dt_type2 := by rl_auto
  dt_eq := by rl_auto
  dt_diff := by rl_auto
  dt_not_type := by rl_auto
  scm_cls := by
    intro c h
    rl_split
  scm_sco := by
    intro c1 c2 c3 h h2
    rl_split
    all_goals (repeat' (obtain h2 | h2 := h2))
    all_goals simp_all
  scm_eqc1 := by
    intro c1 c2 h
    rl_split
  scm_eqc2 := by
    intro c1 c2 h h2
    rl_split
  scm_op := by rl_auto
  scm_dp := by rl_auto
  scm_spo := by rl_auto
  scm_eqp1 := by rl_auto
  scm_eqp2 := by rl_auto
  scm_dom1 := by rl_auto
  scm_dom2 := by rl_auto
  scm_rng1 := by rl_auto
  scm_rng2 := by rl_auto
  scm_hv := by rl_auto
  scm_svf1 := by rl_auto
  scm_svf2 := by rl_auto
  scm_avf1 := by rl_auto
  scm_avf2 := by rl_auto
  scm_int := by rl_auto
  scm_uni := by rl_auto

end DMCProof

section PR1
variable {Val DT : Type}

local notation "ι" => Term.iri

/-- PROF-1, rule side: for every datatype map, FO(RDF(O1)) ∪ R has a model that
    contains RDF(O1) and does not contain `T(:a, rdf:type, :B)`.  Hence
    FO(RDF(O1)) ∪ R does not entail FO(RDF(O2)) for O2 = { ClassAssertion(:B :a) }
    (blank nodes of RDF(O1) are witnessed by themselves). -/
theorem rl_rules_miss_dataMaxQualified (mem : DT → Val → Prop) (zero one v5 v6 : Val)
    (dInt : DT) :
    ∃ T : Term Val DT → Term Val DT → Term Val DT → Prop,
      RLModel mem zero one T ∧
      (∀ t ∈ graphDMC one v5 v6 dInt, T t.1 t.2.1 t.2.2) ∧
      ¬ T ua (ι .rdf_type) uB := by
  refine ⟨SDMC mem one v5 v6 dInt, SDMC_model mem zero one v5 v6 dInt, ?_, ?_⟩
  · intro t ht
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_append_left _ ht)))))
  · simp [SDMC, baseDMC, graphDMC]

/-- PROF-1, Direct Semantics side.  Minimal transcription of the Direct Semantics
    conditions used by O1 over an object domain `Δ` and data domain `Val`:
    * `DataMaxCardinality( 1 dp DR )^C = { x | #{ y | (x,y) ∈ dp^DP ∧ y ∈ DR^DT } ≤ 1 }`,
      written as "any two such y are equal";
    * `SubClassOf(A, ...)`, `ClassAssertion(A a)`, `DataPropertyAssertion(dp a lt)`.
    `int` is (xsd:integer)^DT; `v5 ≠ v6` are the values of "5" and "6".
    O1 has no model, so O1 entails every O2 under the Direct Semantics. -/
theorem direct_O1_inconsistent {Δ : Type} (A : Δ → Prop) (dp : Δ → Val → Prop)
    (int : Val → Prop) (a : Δ) (v5 v6 : Val) (hne : v5 ≠ v6) (h5 : int v5) (h6 : int v6)
    (hSub : ∀ x, A x → ∀ y z, dp x y → int y → dp x z → int z → y = z)
    (hA : A a) (hd5 : dp a v5) (hd6 : dp a v6) : False :=
  hne (hSub a hA v5 v6 hd5 h5 hd6 h6)

/-- The missing rule (our repair, by analogy with cls-maxqc3), here called
    `cls-maxdqc2`:  T(?x, owl:maxQualifiedCardinality, "1"), T(?x, owl:onProperty, ?p),
    T(?x, owl:onDataRange, ?d), T(?u, rdf:type, ?x), T(?u, ?p, ?y1), T(?y1, rdf:type, ?d),
    T(?u, ?p, ?y2), T(?y2, rdf:type, ?d)  →  T(?y1, owl:sameAs, ?y2).
    (The "0" variant cls-maxdqc1 with head `false` is analogous.) -/
def MaxDQC2 (one : Val) (T : Term Val DT → Term Val DT → Term Val DT → Prop) : Prop :=
  ∀ x p d u y1 y2, T x (ι .maxQualifiedCardinality) (.lit one) → T x (ι .onProperty) p →
    T x (ι .onDataRange) d → T u (ι .rdf_type) x → T u p y1 → T y1 (ι .rdf_type) d →
    T u p y2 → T y2 (ι .rdf_type) d → T y1 (ι .sameAs) y2

/-- With the repair rule added, every model of RDF(O1) ∪ R ∪ {cls-maxdqc2} is
    contradictory, i.e. `false` is derived, as Theorem PR1 requires. -/
theorem repaired_rules_detect_O1 (mem : DT → Val → Prop) (zero one v5 v6 : Val) (dInt : DT)
    (hne : v5 ≠ v6) (h5 : mem dInt v5) (h6 : mem dInt v6)
    (T : Term Val DT → Term Val DT → Term Val DT → Prop) (hR : RLModel mem zero one T)
    (hFix : MaxDQC2 one T) (hG : ∀ t ∈ graphDMC one v5 v6 dInt, T t.1 t.2.1 t.2.2) : False := by
  have g : ∀ s p o, (s, p, o) ∈ graphDMC one v5 v6 dInt → T s p o := fun s p o h => hG _ h
  have hAr : T ua (ι .rdf_type) rB :=
    hR.cax_sco uA rB ua (g _ _ _ (by simp [graphDMC])) (g _ _ _ (by simp [graphDMC]))
  have hs := hFix rB udp (.dt dInt) ua (.lit v5) (.lit v6)
    (g _ _ _ (by simp [graphDMC])) (g _ _ _ (by simp [graphDMC]))
    (g _ _ _ (by simp [graphDMC])) hAr (g _ _ _ (by simp [graphDMC]))
    (hR.dt_type2 _ _ h5) (g _ _ _ (by simp [graphDMC])) (hR.dt_type2 _ _ h6)
  exact hR.eq_diff1 _ _ hs (hR.dt_diff _ _ hne)

/-! ### PROF-2: `prp-key` applies to anonymous individuals

O1 (OWL 2 RL; anonymous individuals are allowed in RL, grammar 6.3
`Individual := NamedIndividual | AnonymousIndividual`):
    HasKey(:C (:p) ())
    ClassAssertion(:C :a)        ObjectPropertyAssertion(:p :a :c)
    ClassAssertion(:C _:b)       ObjectPropertyAssertion(:p _:b :c)
    ClassAssertion(:D _:b)
O2 = { ClassAssertion(:D :a) }.
The rules derive `T(_:b, owl:sameAs, :a)` (prp-key) and then `T(:a, rdf:type, :D)`
(eq-rep-s); under the Direct Semantics keys only apply to elements of NAMED, so O1
does not entail O2. -/

abbrev uC : Term Val DT := .user "C"
abbrev uD : Term Val DT := .user "D"
abbrev up : Term Val DT := .user "p"
abbrev uc : Term Val DT := .user "c"

/-- PROF-2, rule side: in every model of R, for every choice of the blank nodes
    `l` (the key list) and `b` (the anonymous individual) satisfying RDF(O1),
    `T(:a, rdf:type, :D)` holds.  So FO(RDF(O1)) ∪ R ⊨ FO(RDF(O2)). -/
theorem rl_rules_key_anonymous_entails (mem : DT → Val → Prop) (zero one : Val)
    (T : Term Val DT → Term Val DT → Term Val DT → Prop) (hR : RLModel mem zero one T)
    (l b : Term Val DT)
    (h1 : T uC (ι .hasKey) l) (h2 : T l (ι .rdf_first) up) (h3 : T l (ι .rdf_rest) (ι .rdf_nil))
    (h4 : T ua (ι .rdf_type) uC) (h5 : T ua up uc)
    (h6 : T b (ι .rdf_type) uC) (h7 : T b up uc) (h8 : T b (ι .rdf_type) uD) :
    T ua (ι .rdf_type) uD := by
  have hl : IsList T l [up] := ⟨h2, h3⟩
  have hs : T b (ι .sameAs) ua :=
    hR.prp_key uC l [up] [uc] b ua h1 hl rfl h6 h4 (by
      intro pz hpz
      simp at hpz
      subst hpz
      exact ⟨h7, h5⟩)
  exact hR.eq_rep_s _ _ _ _ hs h8

/-- Elements of the Direct-Semantics countermodel: 0 = a, 1 = c, 2 = the anonymous b. -/
abbrev KD := Fin 3
def kNamed (x : KD) : Bool := x == 0 || x == 1
def kC (x : KD) : Bool := x == 0 || x == 2
def kD (x : KD) : Bool := x == 2
def kP (x y : KD) : Bool := (x == 0 && y == 1) || (x == 2 && y == 1)

/-- PROF-2, Direct Semantics side: an interpretation (with `NAMED = {a, c}`, the
    anonymous individual _:b interpreted as element 2) satisfying every axiom of O1,
    using the Direct Semantics condition for HasKey (Direct Semantics, Table 9:
    x, y, z_i ∈ NAMED), in which `a ∉ D`.  So O1 does not entail O2. -/
theorem direct_key_anonymous_countermodel :
    -- HasKey( :C (:p) () )
    (∀ x y z : KD, kC x → kNamed x → kC y → kNamed y → kP x z → kP y z → kNamed z → x = y) ∧
    -- ClassAssertion(:C :a), ObjectPropertyAssertion(:p :a :c), with a = 0, c = 1, named
    kC 0 ∧ kP 0 1 ∧ kNamed 0 ∧ kNamed 1 ∧
    -- ClassAssertion(:C _:b), ObjectPropertyAssertion(:p _:b :c), ClassAssertion(:D _:b), _:b = 2
    kC 2 ∧ kP 2 1 ∧ kD 2 ∧
    -- but ClassAssertion(:D :a) fails
    kD 0 = false := by
  decide

/-- The same ontology under the RDF-Based Semantics reading of keys (no NAMED
    restriction, RDF-Based Semantics Table 5.14) has no model in which a ≠ b: this is
    the reading `prp-key` implements. -/
theorem rdfbased_key_forces_equality :
    ¬ (∀ x y z : KD, kC x → kC y → kP x z → kP y z → x = y) := by
  decide

end PR1

/-! ## Repairs for PROF-1 and PROF-2 -/

section RepairRL
variable {Val DT : Type}

local notation "ι" => Term.iri

/-- Repair rule cls-maxdqc1 (new row for Table 6):
    T(?x, owl:maxQualifiedCardinality, "0"^^xsd:nonNegativeInteger), T(?x, owl:onProperty, ?p),
    T(?x, owl:onDataRange, ?d), T(?u, rdf:type, ?x), T(?u, ?p, ?y), T(?y, rdf:type, ?d)  →  false -/
def MaxDQC1 (zero : Val) (T : Term Val DT → Term Val DT → Term Val DT → Prop) : Prop :=
  ∀ x p d u y, T x (ι .maxQualifiedCardinality) (.lit zero) → T x (ι .onProperty) p →
    T x (ι .onDataRange) d → T u (ι .rdf_type) x → T u p y → T y (ι .rdf_type) d → False

/-- "#S ≤ k" over an arbitrary domain: every duplicate-free list of S-elements has
    length ≤ k. -/
def AtMost {R : Type} (k : Nat) (S : R → Prop) : Prop :=
  ∀ l : List R, l.Pairwise (· ≠ ·) → (∀ y ∈ l, S y) → l.length ≤ k

/-- The part of an OWL 2 RDF-Based interpretation that the two repair rules depend on,
    transcribed from the RDF-Based Semantics (Second Edition):
    * Table 5.6 (cardinality restrictions), row for owl:maxQualifiedCardinality with
      owl:onDataRange: "( z , n ) ∈ IEXT(I(owl:maxQualifiedCardinality)) ,
      ( z , p ) ∈ IEXT(I(owl:onProperty)) , ( z , d ) ∈ IEXT(I(owl:onDataRange))  |
      p ∈ IODP , ICEXT(z) = { x | #{ y ∈ LV | ( x , y ) ∈ IEXT(p) and y ∈ ICEXT(d) } ≤ n }";
    * ICEXT(c) = { x | ( x , c ) ∈ IEXT(I(rdf:type)) } (RDF semantics);
    * owl:sameAs is equality (Table 5.10: "( a1 , a2 ) ∈ IEXT(I(owl:sameAs)) iff a1 = a2").
    `num n k` says that the data value n is the natural number k (n ∈ INNI).
    MODELLING: only these conditions are assumed; the rest of the semantics is
    irrelevant to the two rules. -/
structure RDFBasedFrag (R : Type) where
  I : Term Val DT → R
  IEXT : R → R → R → Prop
  LV : R → Prop
  IODP : R → Prop
  num : R → Nat → Prop
  sameAs_iff : ∀ x y, IEXT (I (ι .sameAs)) x y ↔ x = y
  maxqdr : ∀ z n p d, IEXT (I (ι .maxQualifiedCardinality)) z n →
    IEXT (I (ι .onProperty)) z p → IEXT (I (ι .onDataRange)) z d →
    IODP p ∧ ∀ k, num n k → ∀ x, (IEXT (I (ι .rdf_type)) x z ↔
      AtMost k (fun y => LV y ∧ IEXT p x y ∧ IEXT (I (ι .rdf_type)) y d))
  /-- RDF-Based Semantics Table 4.2: IEXT(p) ⊆ IR × LV for p ∈ IODP. -/
  iodp_lv : ∀ p x y, IODP p → IEXT p x y → LV y

/-- Triples true in an RDF-Based interpretation. -/
def RDFBasedFrag.T {R : Type} (M : RDFBasedFrag (Val := Val) (DT := DT) R)
    (s p o : Term Val DT) : Prop := M.IEXT (M.I p) (M.I s) (M.I o)

/-- PROF-1 repair, GENERAL SOUNDNESS: rule cls-maxdqc2 holds in every RDF-Based
    interpretation (fragment above) in which "1" denotes the number 1. -/
theorem repair_maxdqc2_sound {R : Type} (M : RDFBasedFrag (Val := Val) (DT := DT) R)
    (one : Val) (h1 : M.num (M.I (.lit one)) 1) : MaxDQC2 one M.T := by
  intro x p d u y1 y2 hm hp hd hu hy1 ht1 hy2 ht2
  unfold RDFBasedFrag.T at *
  obtain ⟨hodp, hcard⟩ := M.maxqdr _ _ _ _ hm hp hd
  have hat := (hcard 1 h1 (M.I u)).1 hu
  refine (M.sameAs_iff _ _).2 ?_
  apply Classical.byContradiction
  intro hne
  have := hat [M.I y1, M.I y2] (by simp [hne]) (by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl
    · exact ⟨M.iodp_lv _ _ _ hodp hy1, hy1, ht1⟩
    · exact ⟨M.iodp_lv _ _ _ hodp hy2, hy2, ht2⟩)
  simp at this

/-- PROF-1 repair, GENERAL SOUNDNESS: rule cls-maxdqc1 holds in every RDF-Based
    interpretation (fragment above) in which "0" denotes the number 0. -/
theorem repair_maxdqc1_sound {R : Type} (M : RDFBasedFrag (Val := Val) (DT := DT) R)
    (zero : Val) (h0 : M.num (M.I (.lit zero)) 0) : MaxDQC1 zero M.T := by
  intro x p d u y hm hp hd hu hy ht
  unfold RDFBasedFrag.T at *
  obtain ⟨hodp, hcard⟩ := M.maxqdr _ _ _ _ hm hp hd
  have hat := (hcard 0 h0 (M.I u)).1 hu
  have := hat [M.I y] (by simp) (by
    intro y' hy'
    simp at hy'
    subst hy'
    exact ⟨M.iodp_lv _ _ _ hodp hy, hy, ht⟩)
  simp at this

/-- PROF-1 repair on the witness, "0" variant: O1' = O1 with DataMaxCardinality(0 …)
    and a single value is detected by cls-maxdqc1. -/
theorem repair_maxdqc1_detects (mem : DT → Val → Prop) (zero one v5 v6 : Val) (dInt : DT)
    (h5 : mem dInt v5) (T : Term Val DT → Term Val DT → Term Val DT → Prop)
    (hR : RLModel mem zero one T) (hFix : MaxDQC1 zero T)
    (hG : ∀ t ∈ graphDMC zero v5 v6 dInt, T t.1 t.2.1 t.2.2) : False := by
  have g : ∀ s p o, (s, p, o) ∈ graphDMC zero v5 v6 dInt → T s p o := fun s p o h => hG _ h
  have hAr : T ua (ι .rdf_type) rB :=
    hR.cax_sco uA rB ua (g _ _ _ (by simp [graphDMC])) (g _ _ _ (by simp [graphDMC]))
  exact hFix rB udp (.dt dInt) ua (.lit v5) (g _ _ _ (by simp [graphDMC]))
    (g _ _ _ (by simp [graphDMC])) (g _ _ _ (by simp [graphDMC])) hAr
    (g _ _ _ (by simp [graphDMC])) (hR.dt_type2 _ _ h5)

/-- The repaired rules do not break consistent inputs: when the two asserted values are
    equal (O1 with "5" twice, which is consistent), the countermodel `SDMC` of PROF-1
    still satisfies the repaired rule set (R plus cls-maxdqc1/2), as long as "0" is
    not the asserted value. -/
theorem repair_keeps_consistent_variant (mem : DT → Val → Prop) (zero one v5 : Val)
    (dInt : DT) (hz : zero ≠ one) :
    RLModel mem zero one (SDMC mem one v5 v5 dInt) ∧
    MaxDQC2 one (SDMC mem one v5 v5 dInt) ∧ MaxDQC1 zero (SDMC mem one v5 v5 dInt) := by
  refine ⟨SDMC_model mem zero one v5 v5 dInt, ?_, ?_⟩
  · intro x p d u y1 y2 _ hp _ _ hy1 _ hy2 _
    have hpe : p = udp := by
      simp [SDMC, baseDMC, graphDMC] at hp; exact hp.2
    subst hpe
    have e1 : y1 = .lit v5 := by
      simp [SDMC, baseDMC, graphDMC] at hy1; exact hy1.2
    have e2 : y2 = .lit v5 := by
      simp [SDMC, baseDMC, graphDMC] at hy2; exact hy2.2
    subst e1 e2
    exact Or.inl ⟨rfl, rfl⟩
  · intro x p d u y hm
    simp [SDMC, baseDMC, graphDMC, hz] at hm

/-- PROF-2 repair (restrict PR1 to O1 without anonymous individuals when O1 has keys),
    GENERAL SOUNDNESS of prp-key under the Direct Semantics when every individual term
    denotes an element of NAMED.  `keyOK` is the Direct-Semantics HasKey condition
    (Table 9 of the Direct Semantics) for object-property keys `ps`. -/
theorem repair_prpkey_sound_if_named {Δ : Type} (NAMED : Δ → Prop) (CE : Δ → Prop)
    (rel : Nat → Δ → Δ → Prop) (ps : List Nat)
    (keyOK : ∀ x y (zs : List Δ), zs.length = ps.length → CE x → NAMED x → CE y → NAMED y →
      (∀ pz ∈ ps.zip zs, rel pz.1 x pz.2 ∧ rel pz.1 y pz.2 ∧ NAMED pz.2) → x = y)
    (x y : Δ) (zs : List Δ) (hlen : zs.length = ps.length)
    (hx : CE x) (hy : CE y)
    (hv : ∀ pz ∈ ps.zip zs, rel pz.1 x pz.2 ∧ rel pz.1 y pz.2)
    -- repaired precondition: all individuals (hence x, y and the z_i) are named
    (allNamed : ∀ d, NAMED d) : x = y :=
  keyOK x y zs hlen hx (allNamed x) hy (allNamed y)
    (fun pz h => ⟨(hv pz h).1, (hv pz h).2, allNamed _⟩)

/-- PROF-2 repair on the witness: if _:b is replaced by a named individual :b, every
    Direct-Semantics model has a = b, so ClassAssertion(:D :a) IS entailed and the rules'
    answer becomes correct. -/
theorem repair_key_witness_named {Δ : Type} (NAMED C D : Δ → Prop) (p : Δ → Δ → Prop)
    (a b c : Δ)
    (key : ∀ x y z, C x → NAMED x → C y → NAMED y → p x z → p y z → NAMED z → x = y)
    (ha : NAMED a) (hb : NAMED b) (hc : NAMED c)
    (hCa : C a) (hpa : p a c) (hCb : C b) (hpb : p b c) (hDb : D b) : D a := by
  have := key b a c hCb hb hCa ha hpb hpa hc
  subst this; exact hDb

end RepairRL

/-! ## Part B: OWL 2 EL range restrictions and property chains (Section 2.2.6)

Profiles, Section 2.2.6: "The set of axioms Ax imposes a range restriction to a class
expression CE on an object property OP1 if Ax contains the following axioms, where
k ≥ 1 is an integer and OPi are object properties: SubObjectPropertyOf( OP1 OP2) ...
SubObjectPropertyOf( OPk-1 OPk ) ObjectPropertyRange( OPk CE )".  Then: if Ax contains
SubObjectPropertyOf( ObjectPropertyChain( OP1 ... OPn ) OP ) and Ax imposes a range
restriction to CE on OP, then Ax MUST impose a range restriction to CE on OPn.

`EquivalentObjectProperties` does not count as a path step, although the Structural
Specification (Section 9.2.2) says it "is equivalent to" two SubObjectPropertyOf axioms
and Section 11.1 treats it as such for the property hierarchy. -/

/-- EL class expressions (Class, owl:Thing, ObjectIntersectionOf, ObjectSomeValuesFrom),
    the fragment used by Baader-Brandt-Lutz (2008), Sections 5.1-5.2. -/
inductive ELC where
  | top
  | atom (n : Nat)
  | and (c d : ELC)
  | ex (r : Nat) (c : ELC)
  deriving DecidableEq, Repr

/-- EL axioms relevant here (object properties are named, `Nat`). -/
inductive ELAx where
  | gci (c d : ELC)                 -- SubClassOf
  | sub (r s : Nat)                 -- SubObjectPropertyOf( r s )
  | chain (rs : List Nat) (s : Nat) -- SubObjectPropertyOf( ObjectPropertyChain( rs ) s ), |rs| ≥ 2
  | equiv (r s : Nat)               -- EquivalentObjectProperties( r s )
  | range (r : Nat) (c : ELC)       -- ObjectPropertyRange( r c )
  deriving DecidableEq, Repr

structure ELI (Δ : Type) where
  cls : Nat → Δ → Prop
  rel : Nat → Δ → Δ → Prop

def ELC.eval {Δ : Type} (I : ELI Δ) : ELC → Δ → Prop
  | .top, _ => True
  | .atom n, x => I.cls n x
  | .and c d, x => c.eval I x ∧ d.eval I x
  | .ex r c, x => ∃ y, I.rel r x y ∧ c.eval I y

def chainRel {Δ : Type} (I : ELI Δ) : List Nat → Δ → Δ → Prop
  | [], x, y => x = y
  | r :: rs, x, z => ∃ y, I.rel r x y ∧ chainRel I rs y z

def ELAx.sat {Δ : Type} (I : ELI Δ) : ELAx → Prop
  | .gci c d => ∀ x, c.eval I x → d.eval I x
  | .sub r s => ∀ x y, I.rel r x y → I.rel s x y
  | .chain rs s => ∀ x y, chainRel I rs x y → I.rel s x y
  | .equiv r s => ∀ x y, I.rel r x y ↔ I.rel s x y
  | .range r c => ∀ x y, I.rel r x y → c.eval I y

def ELModels {Δ : Type} (I : ELI Δ) (O : List ELAx) : Prop := ∀ ax ∈ O, ax.sat I

/-- Literal Section 2.2.6: "Ax imposes a range restriction to CE on OP1". -/
inductive Imposes (O : List ELAx) : Nat → ELC → Prop where
  | direct {r c} : ELAx.range r c ∈ O → Imposes O r c
  | up {r s c} : ELAx.sub r s ∈ O → Imposes O s c → Imposes O r c

/-- Literal Section 2.2.6 condition on the axiom closure. -/
def LiteralELRange (O : List ELAx) : Prop :=
  ∀ rs s c, ELAx.chain rs s ∈ O → Imposes O s c → ∀ rn, rs.getLast? = some rn → Imposes O rn c

/-- The reading of Baader-Brandt-Lutz (2008, Section 3), where `T ⊨ r ⊑ s` follows
    role inclusions and a role equivalence is two role inclusions (their Section 2). -/
inductive ImposesBBL (O : List ELAx) : Nat → ELC → Prop where
  | direct {r c} : ELAx.range r c ∈ O → ImposesBBL O r c
  | up {r s c} : ELAx.sub r s ∈ O → ImposesBBL O s c → ImposesBBL O r c
  | eqL {r s c} : ELAx.equiv r s ∈ O → ImposesBBL O s c → ImposesBBL O r c
  | eqR {r s c} : ELAx.equiv s r ∈ O → ImposesBBL O s c → ImposesBBL O r c

def BBLRange (O : List ELAx) : Prop :=
  ∀ rs s c, ELAx.chain rs s ∈ O → ImposesBBL O s c → ∀ rn, rs.getLast? = some rn →
    ImposesBBL O rn c

/-! ### The rewriting τ: move every range onto a fresh equivalent property

Property r becomes 2r; each `ObjectPropertyRange(r C)` becomes
`EquivalentObjectProperties(2r 2r+1)`, `ObjectPropertyRange(2r+1 C)`.  τ is linear. -/

def ELC.ren : ELC → ELC
  | .top => .top
  | .atom n => .atom n
  | .and c d => .and c.ren d.ren
  | .ex r c => .ex (2 * r) c.ren

def tauAx : ELAx → List ELAx
  | .gci c d => [.gci c.ren d.ren]
  | .sub r s => [.sub (2 * r) (2 * s)]
  | .chain rs s => [.chain (rs.map (2 * ·)) (2 * s)]
  | .equiv r s => [.equiv (2 * r) (2 * s)]
  | .range r c => [.equiv (2 * r) (2 * r + 1), .range (2 * r + 1) c.ren]

def tau (O : List ELAx) : List ELAx := O.flatMap tauAx

theorem imposes_tau_odd {O : List ELAx} {r : Nat} {c : ELC} (h : Imposes (tau O) r c) :
    r % 2 = 1 := by
  induction h with
  | direct hm =>
    simp only [tau, List.mem_flatMap] at hm
    obtain ⟨ax, _, hax⟩ := hm
    cases ax <;> simp [tauAx] at hax
    omega
  | up hm _ ih =>
    simp only [tau, List.mem_flatMap] at hm
    obtain ⟨ax, _, hax⟩ := hm
    cases ax <;> simp [tauAx] at hax
    omega

/-- PROF-3 (general, LITERAL reading only): for every EL ontology with ranges and
    chains, the rewritten ontology satisfies the literal Section 2.2.6 restriction
    (vacuously: no chain head has an imposed range).  Under the BBL reading this
    fails, see `tau_O_bad_violates_BBL`. -/
theorem tau_passes_literal (O : List ELAx) : LiteralELRange (tau O) := by
  intro rs s c hc himp
  have hodd := imposes_tau_odd himp
  simp only [tau, List.mem_flatMap] at hc
  obtain ⟨ax, _, hax⟩ := hc
  cases ax <;> simp [tauAx] at hax
  obtain ⟨_, rfl⟩ := hax
  omega

/-- Interpretation transfer: an interpretation of O's vocabulary lifted to τ(O)'s. -/
def liftI {Δ : Type} (I : ELI Δ) : ELI Δ := ⟨I.cls, fun n => I.rel (n / 2)⟩
/-- ... and an interpretation of τ(O)'s vocabulary restricted to O's. -/
def restrI {Δ : Type} (J : ELI Δ) : ELI Δ := ⟨J.cls, fun n => J.rel (2 * n)⟩

theorem eval_lift {Δ : Type} (I : ELI Δ) (c : ELC) (x : Δ) :
    c.ren.eval (liftI I) x ↔ c.eval I x := by
  induction c generalizing x with
  | top => exact Iff.rfl
  | atom n => exact Iff.rfl
  | and c d ihc ihd => simp [ELC.ren, ELC.eval, ihc, ihd]
  | ex r c ih =>
    have h2 : (liftI I).rel (2 * r) = I.rel r := by
      show I.rel (2 * r / 2) = I.rel r
      rw [show 2 * r / 2 = r by omega]
    simp only [ELC.ren, ELC.eval, h2, ih]

theorem eval_restr {Δ : Type} (J : ELI Δ) (c : ELC) (x : Δ) :
    c.ren.eval J x ↔ c.eval (restrI J) x := by
  induction c generalizing x with
  | top => exact Iff.rfl
  | atom n => exact Iff.rfl
  | and c d ihc ihd => simp [ELC.ren, ELC.eval, ihc, ihd]
  | ex r c ih => simp only [ELC.ren, ELC.eval, restrI, ih]

theorem chain_lift {Δ : Type} (I : ELI Δ) (rs : List Nat) (x y : Δ) :
    chainRel (liftI I) (rs.map (2 * ·)) x y ↔ chainRel I rs x y := by
  induction rs generalizing x with
  | nil => exact Iff.rfl
  | cons r rs ih =>
    have h2 : (liftI I).rel (2 * r) = I.rel r := by
      show I.rel (2 * r / 2) = I.rel r
      rw [show 2 * r / 2 = r by omega]
    simp only [List.map, chainRel, h2, ih]

theorem chain_restr {Δ : Type} (J : ELI Δ) (rs : List Nat) (x y : Δ) :
    chainRel J (rs.map (2 * ·)) x y ↔ chainRel (restrI J) rs x y := by
  induction rs generalizing x with
  | nil => exact Iff.rfl
  | cons r rs ih => simp only [List.map, chainRel, restrI, ih]

theorem models_lift {Δ : Type} {I : ELI Δ} {O : List ELAx} (h : ELModels I O) :
    ELModels (liftI I) (tau O) := by
  intro ax hax
  simp only [tau, List.mem_flatMap] at hax
  obtain ⟨b, hb, hax⟩ := hax
  have hs := h b hb
  have e2 : ∀ r, 2 * r / 2 = r := by intro r; omega
  have e3 : ∀ r, (2 * r + 1) / 2 = r := by intro r; omega
  cases b with
  | gci c d =>
    simp [tauAx] at hax; subst hax
    intro x hx; exact (eval_lift I d x).2 (hs x ((eval_lift I c x).1 hx))
  | sub r s =>
    simp [tauAx] at hax; subst hax
    intro x y hxy; simp only [liftI, e2] at hxy ⊢; exact hs x y hxy
  | chain rs s =>
    simp [tauAx] at hax; subst hax
    intro x y hxy; simp only [liftI, e2]; exact hs x y ((chain_lift I rs x y).1 hxy)
  | equiv r s =>
    simp [tauAx] at hax; subst hax
    intro x y; simp only [liftI, e2]; exact hs x y
  | range r c =>
    simp [tauAx] at hax
    rcases hax with rfl | rfl
    · intro x y; simp only [liftI, e2, e3]
    · intro x y hxy; simp only [liftI, e3] at hxy; exact (eval_lift I c y).2 (hs x y hxy)

theorem models_restr {Δ : Type} {J : ELI Δ} {O : List ELAx} (h : ELModels J (tau O)) :
    ELModels (restrI J) O := by
  intro ax hax
  have hin : ∀ b ∈ tauAx ax, b ∈ tau O := fun b hb =>
    List.mem_flatMap.2 ⟨ax, hax, hb⟩
  cases ax with
  | gci c d =>
    have hs := h _ (hin (.gci c.ren d.ren) (by simp [tauAx]))
    intro x hx
    exact (eval_restr J d x).1 (hs x ((eval_restr J c x).2 hx))
  | sub r s =>
    have hs := h _ (hin (.sub (2 * r) (2 * s)) (by simp [tauAx]))
    intro x y hxy; exact hs x y hxy
  | chain rs s =>
    have hs := h _ (hin (.chain (rs.map (2 * ·)) (2 * s)) (by simp [tauAx]))
    intro x y hxy; exact hs x y ((chain_restr J rs x y).2 hxy)
  | equiv r s =>
    have hs := h _ (hin (.equiv (2 * r) (2 * s)) (by simp [tauAx]))
    intro x y; exact hs x y
  | range r c =>
    have he := h _ (hin (.equiv (2 * r) (2 * r + 1)) (by simp [tauAx]))
    have hr := h _ (hin (.range (2 * r + 1) c.ren) (by simp [tauAx]))
    intro x y hxy
    exact (eval_restr J c y).1 (hr x y ((he x y).1 hxy))

/-- PROF-3 (general): τ preserves every class subsumption.  Hence, under the literal
    reading only, subsumption for ontologies passing the Section 2.2.6 check is at
    least as hard as for arbitrary EL + range + chain ontologies.  The hardness bound
    itself (Baader-Brandt-Lutz 2008, Theorem 2: PSPACE-hard with acyclic right
    identities, a lower bound only) is cited, not proved here. -/
theorem tau_subsumption_iff (O : List ELAx) (c d : ELC) :
    (∀ (Δ : Type) (I : ELI Δ), ELModels I O → ∀ x, c.eval I x → d.eval I x) ↔
    (∀ (Δ : Type) (J : ELI Δ), ELModels J (tau O) → ∀ x, c.ren.eval J x → d.ren.eval J x) := by
  constructor
  · intro h Δ J hJ x hx
    exact (eval_restr J d x).2 (h Δ (restrI J) (models_restr hJ) x ((eval_restr J c x).1 hx))
  · intro h Δ I hI x hx
    exact (eval_lift I d x).1 (h Δ (liftI I) (models_lift hI) x ((eval_lift I c x).2 hx))

/-! ### Concrete witness

O_bad = { SubObjectPropertyOf( ObjectPropertyChain( :r :t ) :s ),  ObjectPropertyRange( :s :A ) }
(r = 0, t = 1, s = 2, A = 0) violates Section 2.2.6.  τ(O_bad) =
{ SubObjectPropertyOf( ObjectPropertyChain( :r' :t' ) :s' ), EquivalentObjectProperties( :s' :s'' ),
  ObjectPropertyRange( :s'' :A ) } passes it, has the same models, and entails the
"forbidden" consequence ObjectSomeValuesFrom(:r' ObjectSomeValuesFrom(:t' owl:Thing)) ⊑
ObjectSomeValuesFrom(:r' ObjectSomeValuesFrom(:t' :A)). -/

def O_bad : List ELAx := [.chain [0, 1] 2, .range 2 (.atom 0)]

theorem O_bad_violates_literal : ¬ LiteralELRange O_bad := by
  intro h
  have := h [0, 1] 2 (.atom 0) (by simp [O_bad]) (.direct (by simp [O_bad])) 1 rfl
  cases this with
  | direct hm => simp [O_bad] at hm
  | up hm _ => simp [O_bad] at hm

theorem tau_O_bad_eq : tau O_bad =
    [.chain [0, 2] 4, .equiv 4 5, .range 5 (.atom 0)] := by decide

theorem tau_O_bad_passes_literal : LiteralELRange (tau O_bad) := tau_passes_literal O_bad

/-- Under the BBL reading (equivalence = two inclusions) τ(O_bad) is rejected. -/
theorem tau_O_bad_violates_BBL : ¬ BBLRange (tau O_bad) := by
  rw [tau_O_bad_eq]
  intro h
  have := h [0, 2] 4 (.atom 0) (by simp)
    (.eqL (s := 5) (by simp) (.direct (by simp))) 2 rfl
  cases this with
  | direct hm => simp at hm
  | up hm _ => simp at hm
  | eqL hm _ => simp at hm
  | eqR hm _ => simp at hm

theorem tau_O_bad_entails :
    ∀ (Δ : Type) (J : ELI Δ), ELModels J (tau O_bad) →
      ∀ x, (ELC.ex 0 (.ex 2 .top)).eval J x → (ELC.ex 0 (.ex 2 (.atom 0))).eval J x := by
  intro Δ J hJ x hx
  rw [tau_O_bad_eq] at hJ
  obtain ⟨y, hxy, z, hyz, _⟩ := hx
  have hch := hJ (.chain [0, 2] 4) (by simp) x z ⟨y, hxy, z, hyz, rfl⟩
  have heq := hJ (.equiv 4 5) (by simp)
  have hrg := hJ (.range 5 (.atom 0)) (by simp)
  exact ⟨y, hxy, z, hyz, hrg x z ((heq x z).1 hch)⟩

/-! ## Repair for PROF-3: count property-hierarchy steps via →* (Section 11.1)

Repaired definition (= `ImposesBBL`): a step from OP to OP' is SubObjectPropertyOf( OP OP' )
or EquivalentObjectProperties containing both. -/

theorem ELC.renInj : ∀ {c d : ELC}, c.ren = d.ren → c = d
  | .top, .top, _ => rfl
  | .atom n, .atom m, h => by simp [ELC.ren] at h; rw [h]
  | .and c1 d1, .and c2 d2, h => by
    simp [ELC.ren] at h
    rw [ELC.renInj h.1, ELC.renInj h.2]
  | .ex r c, .ex s d, h => by
    simp [ELC.ren] at h
    have hrs : r = s := by omega
    rw [hrs, ELC.renInj h.2]
  | .top, .atom _, h | .top, .and _ _, h | .top, .ex _ _, h
  | .atom _, .top, h | .atom _, .and _ _, h | .atom _, .ex _ _, h
  | .and _ _, .top, h | .and _ _, .atom _, h | .and _ _, .ex _ _, h
  | .ex _ _, .top, h | .ex _ _, .atom _, h | .ex _ _, .and _ _, h => by
    simp [ELC.ren] at h

theorem two_div' (r : Nat) : 2 * r / 2 = r := by omega
theorem two1_div' (r : Nat) : (2 * r + 1) / 2 = r := by omega

theorem bbl_tau_fwd {O : List ELAx} {r : Nat} {c : ELC} (h : ImposesBBL O r c) :
    ImposesBBL (tau O) (2 * r) c.ren := by
  have mem : ∀ {ax b}, ax ∈ O → b ∈ tauAx ax → b ∈ tau O :=
    fun hax hb => List.mem_flatMap.2 ⟨_, hax, hb⟩
  induction h with
  | @direct r0 c0 hm =>
    exact ImposesBBL.eqL (s := 2 * r0 + 1) (mem hm (by simp [tauAx]))
      (.direct (mem hm (by simp [tauAx])))
  | up hm _ ih => exact .up (mem hm (by simp [tauAx])) ih
  | eqL hm _ ih => exact .eqL (mem hm (by simp [tauAx])) ih
  | eqR hm _ ih => exact .eqR (mem hm (by simp [tauAx])) ih

theorem bbl_tau_bwd {O : List ELAx} {m : Nat} {c' : ELC} (h : ImposesBBL (tau O) m c') :
    ∃ c, c' = c.ren ∧ ImposesBBL O (m / 2) c := by
  induction h with
  | direct hm =>
    simp only [tau, List.mem_flatMap] at hm
    obtain ⟨ax, hax, hb⟩ := hm
    cases ax <;> simp [tauAx] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, rfl, by rw [two1_div']; exact .direct hax⟩
  | up hm _ ih =>
    obtain ⟨c, rfl, hc⟩ := ih
    refine ⟨c, rfl, ?_⟩
    simp only [tau, List.mem_flatMap] at hm
    obtain ⟨ax, hax, hb⟩ := hm
    cases ax <;> simp [tauAx] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [two_div'] at hc ⊢
    exact .up hax hc
  | eqL hm _ ih =>
    obtain ⟨c, rfl, hc⟩ := ih
    refine ⟨c, rfl, ?_⟩
    simp only [tau, List.mem_flatMap] at hm
    obtain ⟨ax, hax, hb⟩ := hm
    cases ax <;> simp [tauAx] at hb
    · obtain ⟨rfl, rfl⟩ := hb
      rw [two_div'] at hc ⊢
      exact .eqL hax hc
    · obtain ⟨rfl, rfl⟩ := hb
      rw [two1_div'] at hc
      rw [two_div']
      exact hc
  | eqR hm _ ih =>
    obtain ⟨c, rfl, hc⟩ := ih
    refine ⟨c, rfl, ?_⟩
    simp only [tau, List.mem_flatMap] at hm
    obtain ⟨ax, hax, hb⟩ := hm
    cases ax <;> simp [tauAx] at hb
    · obtain ⟨rfl, rfl⟩ := hb
      rw [two_div'] at hc ⊢
      exact .eqR hax hc
    · obtain ⟨rfl, rfl⟩ := hb
      rw [two_div'] at hc
      rw [two1_div']
      exact hc

/-- PROF-3 repair, GENERAL: under the repaired definition the bypass no longer works:
    τ(O) passes the repaired restriction only if O itself does.  Hence the whole class of
    rewriting witnesses (every O violating the restriction) stays excluded. -/
theorem repair_tau_reflects (O : List ELAx) (h : BBLRange (tau O)) : BBLRange O := by
  intro rs s c hc himp rn hlast
  have hc' : ELAx.chain (rs.map (2 * ·)) (2 * s) ∈ tau O :=
    List.mem_flatMap.2 ⟨_, hc, by simp [tauAx]⟩
  have hlast' : (rs.map (2 * ·)).getLast? = some (2 * rn) := by
    rw [List.getLast?_map, hlast]; rfl
  obtain ⟨c', hcc, hi⟩ := bbl_tau_bwd (h _ _ _ hc' (bbl_tau_fwd himp) _ hlast')
  rw [ELC.renInj hcc.symm, show 2 * rn / 2 = rn by omega] at hi
  exact hi

/-- PROF-3 repair does not change ontologies without property equivalences: there the
    literal and repaired readings coincide. -/
theorem repair_readings_coincide_without_equiv (O : List ELAx)
    (hno : ∀ r s, ELAx.equiv r s ∉ O) (r : Nat) (c : ELC) :
    Imposes O r c ↔ ImposesBBL O r c := by
  constructor
  · intro h
    induction h with
    | direct hm => exact .direct hm
    | up hm _ ih => exact .up hm ih
  · intro h
    induction h with
    | direct hm => exact .direct hm
    | up hm _ ih => exact .up hm ih
    | eqL hm _ _ => exact absurd hm (hno _ _)
    | eqR hm _ _ => exact absurd hm (hno _ _)

/-- Positive example still accepted: chain r∘t ⊑ s with range(s, A) and range(t, A). -/
def O_good : List ELAx := [.chain [0, 1] 2, .range 2 (.atom 0), .range 1 (.atom 0)]

theorem repair_accepts_O_good : BBLRange O_good := by
  intro rs s c hc _ rn hlast
  simp [O_good] at hc
  obtain ⟨rfl, rfl⟩ := hc
  cases hlast
  -- every imposed range on s = 2 is `atom 0`
  rename_i himp
  have : c = .atom 0 := by
    cases himp with
    | direct hm => simp [O_good] at hm; exact hm
    | up hm _ => simp [O_good] at hm
    | eqL hm _ => simp [O_good] at hm
    | eqR hm _ => simp [O_good] at hm
  subst this
  exact .direct (by simp [O_good])

/-! ## Headline theorems (all checked with `#print axioms`: at most propext,
    Classical.choice, Quot.sound)

  PROF-1 (OWL 2 RL/RDF rules incomplete for DataMaxCardinality with a data range):
    * `SDMC_model`                      : the countermodel satisfies all 78 rules of Tables 4-9
    * `rl_rules_miss_dataMaxQualified`  : FO(RDF(O1)) ∪ R ⊭ T(:a rdf:type :B)
    * `direct_O1_inconsistent`          : O1 has no Direct-Semantics model
    * `repaired_rules_detect_O1`        : adding rule `cls-maxdqc2` derives `false`
  PROF-2 (prp-key unsound for the Direct Semantics on anonymous individuals; that
          prp-key fires on blank nodes was known to the WG in 2009, its effect on PR1 not):
    * `rl_rules_key_anonymous_entails`  : FO(RDF(O1)) ∪ R ⊨ T(:a rdf:type :D)
    * `direct_key_anonymous_countermodel` : Direct-Semantics model of O1 with a ∉ D
    * `rdfbased_key_forces_equality`    : without NAMED the key forces a = b (illustrative)
  PROF-3 (reading question: literal 2.2.6 bypassed via EquivalentObjectProperties;
          the equivalence-counting reading rejects the witness):
    * `tau_passes_literal`              : every rewritten ontology passes Section 2.2.6
    * `tau_subsumption_iff`             : the rewriting preserves all subsumptions
    * `O_bad_violates_literal`, `tau_O_bad_violates_BBL`, `tau_O_bad_entails`
  REPAIRS (see defects/logic/repairs/owl-profiles.md):
    PROF-1: `repair_maxdqc2_sound`, `repair_maxdqc1_sound` (general soundness w.r.t. the
            RDF-Based Semantics Table 5.6 condition), `repaired_rules_detect_O1`,
            `repair_maxdqc1_detects` (witnesses), `repair_keeps_consistent_variant`
    PROF-2: `repair_prpkey_sound_if_named`, `repair_key_witness_named`
    PROF-3: `repair_tau_reflects` (bypass closed for every O), `tau_O_bad_violates_BBL`,
            `repair_readings_coincide_without_equiv`, `repair_accepts_O_good`
  NOT formalised: completeness of the repaired rule set (PR1 in general); the PSPACE
  lower bound of Baader-Brandt-Lutz 2008 and the Section 11.2 compliance of its family.
-/

end LeanSemanticWeb.Logic.OwlProfiles
