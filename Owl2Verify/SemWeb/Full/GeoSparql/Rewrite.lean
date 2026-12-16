import Owl2Verify.SemWeb.Full.GeoSparql.Functions
import Owl2Verify.SemWeb.Full.GeoSparql.Vocab
/-!
# OGC GeoSPARQL 1.1: RDFS Entailment Extension (Clause 12) and Query Rewrite Extension (Clause 13)

* RDF graphs over a small term type; an RDFS closure (rules rdfs2, rdfs3, rdfs5, rdfs7, rdfs9,
  rdfs11) standing for the SPARQL 1.1 RDFS entailment regime of Req 47, which is delegated.  The
  closure is a sound part of RDFS entailment, enough for the document's examples (simplified).
* The RIF rule template of Clause 13 with its four branches (feature-feature, feature-geometry,
  geometry-feature, geometry-geometry), instantiated by Tables 9-11; `ogc:asGeomLiteral` ranges over
  a parameter set of serialization properties; `External(ogc:function(...))` is the topological
  function of `Functions.lean` (or any Boolean oracle).
* The query transformation strategy of Clause 13 / Annex C.2.3: a triple pattern with a topological
  predicate is answered as the union of the asserted triples and the four branches.  Theorem
  `transformation_correct`: this is exactly pattern matching on the graph extended by the rule's
  consequences; theorem `rule_one_step`: one application of a rule reaches its fixpoint.
* 13.5 special considerations, as parameters.
-/
namespace Owl2Verify.SemWeb.Full.GeoSparql

/-- RDF terms: IRIs (prefixed names are used as IRIs), geometry literals, other literals, blank
nodes. -/
inductive RTerm where
  | iri (s : String)
  | glit (l : GeomLit)
  | lit (s : String)
  | bnode (n : Nat)
  deriving DecidableEq, Repr

abbrev Triple := RTerm × RTerm × RTerm
abbrev Graph := List Triple

def I (s : String) : RTerm := .iri s

def rdfType : RTerm := I "rdf:type"
def subClassOfP : RTerm := I "rdfs:subClassOf"
def subPropertyOfP : RTerm := I "rdfs:subPropertyOf"
def domainP : RTerm := I "rdfs:domain"
def rangeP : RTerm := I "rdfs:range"

/-! ## Clause 12: RDFS entailment (Req 47) -/

/-- One round of the RDFS rules rdfs2 (domain), rdfs3 (range), rdfs5 (subPropertyOf transitive),
rdfs7 (subPropertyOf), rdfs9 (subClassOf), rdfs11 (subClassOf transitive). -/
def rdfsRound (g : Graph) : Graph :=
  g.flatMap fun (s, p, o) =>
    -- rdfs7: (s p o), (p sub q) ⊢ (s q o)
    (g.filterMap fun (p', r, q) => if p' == p && r == subPropertyOfP then some (s, q, o) else none) ++
    -- rdfs2 / rdfs3
    (g.filterMap fun (p', r, c) => if p' == p && r == domainP then some (s, rdfType, c) else none) ++
    (g.filterMap fun (p', r, c) =>
      if p' == p && r == rangeP && (match o with | .iri _ | .bnode _ => true | _ => false)
      then some (o, rdfType, c) else none) ++
    -- rdfs9: (s type c), (c sub d) ⊢ (s type d)
    (if p == rdfType then
      g.filterMap fun (c', r, d) => if c' == o && r == subClassOfP then some (s, rdfType, d) else none
     else []) ++
    -- rdfs5 / rdfs11 transitivity
    (if p == subPropertyOfP || p == subClassOfP then
      g.filterMap fun (o', r, q) => if o' == o && r == p then some (s, p, q) else none
     else [])

/-- Add new triples, without duplicates. -/
def addNew (g : Graph) (new : Graph) : Graph :=
  new.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) g

/-- The closure, by iteration with fuel (modelling note: fuel = number of rounds; the examples need
two or three). -/
def rdfsClosure : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g => rdfsClosure n (addNew g (rdfsRound g))

theorem addNew_superset (g new : Graph) (t : Triple) (h : t ∈ g) : t ∈ addNew g new := by
  unfold addNew
  induction new generalizing g with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact h
    · exact List.mem_append_left _ h

/-- The closure only adds triples (monotone in the sense of containing its input). -/
theorem rdfsClosure_superset (n : Nat) (g : Graph) (t : Triple) (h : t ∈ g) : t ∈ rdfsClosure n g := by
  induction n generalizing g with
  | zero => exact h
  | succ n ih => exact ih _ (addNew_superset _ _ _ h)

/-- Requirement 47: "Basic graph pattern matching shall use the semantics defined by the RDFS
Entailment Regime SPARQLENT."  That regime is another specification, so it is an explicit argument:
a function from a graph to the graph of its entailments, which contains the graph. -/
structure EntailmentRegime where
  entail : Graph → Graph
  extensive : ∀ g t, t ∈ g → t ∈ entail g

/-- A pattern term: a variable or a constant. -/
inductive PTerm where
  | var (x : String)
  | const (t : RTerm)
  deriving DecidableEq, Repr

/-- A solution mapping. -/
abbrev Solution := List (String × RTerm)

def PTerm.inst (μ : Solution) : PTerm → Option RTerm
  | .const t => some t
  | .var x => (μ.find? (·.1 == x)).map (·.2)

/-- μ is a solution of the basic graph pattern `bgp` on `g` under the regime: every triple pattern,
instantiated by μ, is in the entailed graph (the entailment regime replaces graph matching by
matching on the entailments). -/
def EntailmentRegime.bgpSolution (R : EntailmentRegime) (g : Graph) (bgp : List (PTerm × PTerm × PTerm))
    (μ : Solution) : Prop :=
  ∀ tp ∈ bgp, ∃ s p o, tp.1.inst μ = some s ∧ tp.2.1.inst μ = some p ∧ tp.2.2.inst μ = some o ∧
    (s, p, o) ∈ R.entail g

/-- Solutions under any regime include the plain solutions. -/
theorem EntailmentRegime.plain_solution (R : EntailmentRegime) (g : Graph)
    (bgp : List (PTerm × PTerm × PTerm)) (μ : Solution)
    (h : ∀ tp ∈ bgp, ∃ s p o, tp.1.inst μ = some s ∧ tp.2.1.inst μ = some p ∧
      tp.2.2.inst μ = some o ∧ (s, p, o) ∈ g) : R.bgpSolution g bgp μ := by
  intro tp htp
  obtain ⟨s, p, o, h1, h2, h3, h4⟩ := h tp htp
  exact ⟨s, p, o, h1, h2, h3, R.extensive g _ h4⟩

/-- The sound part of RDFS entailment above (`rdfsClosure` with a fixed number of rounds) is one
instance of the argument. -/
def rdfsPartRegime (n : Nat) : EntailmentRegime where
  entail := rdfsClosure n
  extensive := fun g t h => rdfsClosure_superset n g t h

/-- Requirement 49: "Implementations shall support graph patterns involving terms from an RDFS/OWL
class hierarchy of geometry types consistent with the GML schema that implements GM_Object using
the specified version of GML OGC07-036."  The GML schema's subtype relation (for the specified
GML version) is delegated; the hierarchy, a list of `(class, superclass)` pairs over the
`gml:` namespace (12.4.1: `gmlClassIri`), is consistent when each of its pairs is a subtype
pair of the schema. -/
def GmlHierarchyConsistent (gmlSubtype : String → String → Prop) (h : List (String × String)) : Prop :=
  ∀ p ∈ h, gmlSubtype p.1 p.2

/-- The hierarchy as `rdfs:subClassOf` triples, usable in graph patterns. -/
def gmlHierarchyGraph (h : List (String × String)) : Graph :=
  h.map fun (c, d) => (I (gmlClassIri c), subClassOfP, I (gmlClassIri d))

/-- Under the RDFS part regime a subclass pair of the hierarchy is entailed (and so is usable in a
graph pattern). -/
theorem gmlHierarchy_in_regime (R : EntailmentRegime) (h : List (String × String)) (p : String × String)
    (hp : p ∈ h) : (I (gmlClassIri p.1), subClassOfP, I (gmlClassIri p.2)) ∈ R.entail (gmlHierarchyGraph h) :=
  R.extensive _ _ (List.mem_map.2 ⟨p, hp, rfl⟩)

/-! ## Clause 13: the rule template and Tables 9-11 -/

/-- Tables 9, 10, 11: (rule, ogc:relation, ogc:function), verbatim. -/
def ruleTable : Family → List (String × String × String)
  | .sf => [("geor:sfEquals", "geo:sfEquals", "geof:sfEquals"),
            ("geor:sfDisjoint", "geo:sfDisjoint", "geof:sfDisjoint"),
            ("geor:sfIntersects", "geo:sfIntersects", "geof:sfIntersects"),
            ("geor:sfTouches", "geo:sfTouches", "geof:sfTouches"),
            ("geor:sfCrosses", "geo:sfCrosses", "geof:sfCrosses"),
            ("geor:sfWithin", "geo:sfWithin", "geof:sfWithin"),
            ("geor:sfContains", "geo:sfContains", "geof:sfContains"),
            ("geor:sfOverlaps", "geo:sfOverlaps", "geof:sfOverlaps")]
  | .eh => [("geor:ehEquals", "geo:ehEquals", "geof:ehEquals"),
            ("geor:ehDisjoint", "geo:ehDisjoint", "geof:ehDisjoint"),
            ("geor:ehMeet", "geo:ehMeet", "geof:ehMeet"),
            ("geor:ehOverlap", "geo:ehOverlap", "geof:ehOverlap"),
            ("geor:ehCovers", "geo:ehCovers", "geof:ehCovers"),
            ("geor:ehCoveredBy", "geo:ehCoveredBy", "geof:ehCoveredBy"),
            ("geor:ehInside", "geo:ehInside", "geof:ehInside"),
            ("geor:ehContains", "geo:ehContains", "geof:ehContains")]
  | .rcc8 => [("geor:rcc8eq", "geo:rcc8eq", "geof:rcc8eq"),
              ("geor:rcc8dc", "geo:rcc8dc", "geof:rcc8dc"),
              ("geor:rcc8ec", "geo:rcc8ec", "geof:rcc8ec"),
              ("geor:rcc8po", "geo:rcc8po", "geof:rcc8po"),
              ("geor:rcc8tppi", "geo:rcc8tppi", "geof:rcc8tppi"),
              ("geor:rcc8tpp", "geo:rcc8tpp", "geof:rcc8tpp"),
              ("geor:rcc8ntpp", "geo:rcc8ntpp", "geof:rcc8ntpp"),
              ("geor:rcc8ntppi", "geo:rcc8ntppi", "geof:rcc8ntppi")]

/-- Each rule pairs a relation with the function of the same local name, the relations are those of
Req 8-10 and the functions those of Tables 6-8. -/
theorem ruleTables_consistent :
    ∀ f ∈ [Family.sf, .eh, .rcc8],
      (ruleTable f).all (fun (r, rel, fn) =>
        r.toList.drop 5 == rel.toList.drop 4 && fn.toList.drop 5 == rel.toList.drop 4 &&
        (reqPropsOf f).contains (String.ofList (rel.toList.drop 4)) &&
        (funTableOf f).any (·.iri == String.ofList (fn.toList.drop 5))) ∧
      (ruleTable f).length = 8 := by decide

/-- 13 "?so1[ogc:relation->?so2] :- Or(And(...) And(...) And(...) And(...))": the four branches. -/
inductive Branch where
  | featureFeature | featureGeometry | geometryFeature | geometryGeometry
  deriving DecidableEq, Repr

def Branch.all : List Branch := [.featureFeature, .featureGeometry, .geometryFeature, .geometryGeometry]

def hasDefaultGeometryP : RTerm := I "geo:hasDefaultGeometry"

/-- `?x[geo:hasDefaultGeometry->?g]` -/
def defGeoms (G : Graph) (x : RTerm) : List RTerm :=
  G.filterMap fun (s, p, o) => if s == x && p == hasDefaultGeometryP then some o else none

/-- `?g[ogc:asGeomLiteral->?gSerial]`, `ogc:asGeomLiteral` ranging over `serProps`. -/
def serials (G : Graph) (serProps : List String) (x : RTerm) : List GeomLit :=
  G.filterMap fun (s, p, o) =>
    match p, o with
    | .iri q, .glit l => if s == x && serProps.contains q then some l else none
    | _, _ => none

/-- The pairs of serializations each branch feeds to `External(ogc:function(?g1Serial, ?g2Serial))`. -/
def branchPairs (G : Graph) (sp : List String) (s o : RTerm) : Branch → List (GeomLit × GeomLit)
  | .featureFeature =>
    (defGeoms G s).flatMap fun g1 => (defGeoms G o).flatMap fun g2 =>
      (serials G sp g1).flatMap fun l1 => (serials G sp g2).map fun l2 => (l1, l2)
  | .featureGeometry =>
    (defGeoms G s).flatMap fun g1 => (serials G sp g1).flatMap fun l1 =>
      (serials G sp o).map fun l2 => (l1, l2)
  | .geometryFeature =>
    (serials G sp s).flatMap fun l1 => (defGeoms G o).flatMap fun g2 =>
      (serials G sp g2).map fun l2 => (l1, l2)
  | .geometryGeometry =>
    (serials G sp s).flatMap fun l1 => (serials G sp o).map fun l2 => (l1, l2)

/-- The body of the rule holds for `(?so1, ?so2) = (s, o)`.  `fn` is the external predicate; an
error (`none`) makes the atom false. -/
def ruleHolds (G : Graph) (sp : List String) (fn : GeomLit → GeomLit → Option Bool)
    (s o : RTerm) : Bool :=
  Branch.all.any fun b => (branchPairs G sp s o b).any fun (l1, l2) => fn l1 l2 == some true

def subjects (G : Graph) : List RTerm := (G.map (·.1)).eraseDups

/-- The rule's consequences on `G`: all `(s, rel, o)` with the body true. -/
def ruleConsequences (G : Graph) (sp : List String) (rel : String)
    (fn : GeomLit → GeomLit → Option Bool) : Graph :=
  (subjects G).flatMap fun s => (subjects G).filterMap fun o =>
    if ruleHolds G sp fn s o then some (s, I rel, o) else none

/-! ### The body only holds of subjects -/

theorem mem_defGeoms {G : Graph} {x g : RTerm} (h : g ∈ defGeoms G x) :
    (x, hasDefaultGeometryP, g) ∈ G := by
  simp only [defGeoms, List.mem_filterMap] at h
  obtain ⟨⟨s, p, o⟩, hm, he⟩ := h
  split at he
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases he; exact hm
  · cases he

theorem mem_serials {G : Graph} {sp : List String} {x : RTerm} {l : GeomLit}
    (h : l ∈ serials G sp x) : ∃ q, sp.contains q = true ∧ (x, I q, .glit l) ∈ G := by
  simp only [serials, List.mem_filterMap] at h
  obtain ⟨⟨s, p, o⟩, hm, he⟩ := h
  cases p <;> cases o <;> simp at he
  rename_i q l'
  obtain ⟨⟨rfl, hq⟩, rfl⟩ := he
  exact ⟨q, by simpa using hq, hm⟩

theorem mem_subjects {G : Graph} {t : Triple} (h : t ∈ G) : t.1 ∈ subjects G := by
  simp only [subjects, List.mem_eraseDups, List.mem_map]
  exact ⟨t, h, rfl⟩

theorem defGeoms_subject {G : Graph} {x g : RTerm} (h : g ∈ defGeoms G x) : x ∈ subjects G :=
  mem_subjects (mem_defGeoms h)

theorem serials_subject {G : Graph} {sp} {x : RTerm} {l : GeomLit} (h : l ∈ serials G sp x) :
    x ∈ subjects G := by
  obtain ⟨_, _, hm⟩ := mem_serials h
  exact mem_subjects hm

/-- If the body holds then both arguments are subjects of the graph. -/
theorem ruleHolds_subjects {G : Graph} {sp} {fn} {s o : RTerm} (h : ruleHolds G sp fn s o = true) :
    s ∈ subjects G ∧ o ∈ subjects G := by
  simp only [ruleHolds, List.any_eq_true] at h
  obtain ⟨b, _, ⟨l1, l2⟩, hp, _⟩ := h
  cases b <;> simp only [branchPairs, List.mem_flatMap, List.mem_map] at hp
  · obtain ⟨g1, h1, g2, h2, _, _, _, _, _⟩ := hp
    exact ⟨defGeoms_subject h1, defGeoms_subject h2⟩
  · obtain ⟨g1, h1, _, _, _, h3, _⟩ := hp
    exact ⟨defGeoms_subject h1, serials_subject h3⟩
  · obtain ⟨_, h1, g2, h2, _, _, _⟩ := hp
    exact ⟨serials_subject h1, defGeoms_subject h2⟩
  · obtain ⟨_, h1, _, h2, _⟩ := hp
    exact ⟨serials_subject h1, serials_subject h2⟩

/-- The consequences are exactly the pairs for which the body holds. -/
theorem mem_ruleConsequences (G : Graph) (sp rel fn) (s o : RTerm) :
    (s, I rel, o) ∈ ruleConsequences G sp rel fn ↔ ruleHolds G sp fn s o = true := by
  constructor
  · intro h
    simp only [ruleConsequences, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨s', _, o', _, he⟩ := h
    split at he
    · cases he; assumption
    · cases he
  · intro h
    have ⟨hs, ho⟩ := ruleHolds_subjects h
    simp only [ruleConsequences, List.mem_flatMap, List.mem_filterMap]
    exact ⟨s, hs, o, ho, by simp [h]⟩

/-! ### Query transformation (13 "transform a given query by expanding a triple pattern"; C.2.3) -/

/-- The transformed query for a pattern `s rel o` with both ends fixed: the asserted triple (first
UNION branch of C.2.3.1) or one of the four rule branches with the FILTER. -/
def transformedHolds (G : Graph) (sp : List String) (rel : String)
    (fn : GeomLit → GeomLit → Option Bool) (s o : RTerm) : Bool :=
  G.contains (s, I rel, o) || ruleHolds G sp fn s o

/-- Correctness of the transformation: the transformed query on `G` answers exactly what the plain
pattern answers on `G` extended by the rule's consequences. -/
theorem transformation_correct (G : Graph) (sp rel fn) (s o : RTerm) :
    transformedHolds G sp rel fn s o = true ↔ (s, I rel, o) ∈ G ++ ruleConsequences G sp rel fn := by
  simp only [transformedHolds, Bool.or_eq_true, List.contains_iff_mem, List.mem_append,
    mem_ruleConsequences]

/-- Adding triples whose predicate is neither `geo:hasDefaultGeometry` nor a serialization
property does not change the default geometries or serializations. -/
theorem defGeoms_append (G D : Graph) (x : RTerm)
    (hD : ∀ t ∈ D, t.2.1 ≠ hasDefaultGeometryP) : defGeoms (G ++ D) x = defGeoms G x := by
  simp only [defGeoms, List.filterMap_append]
  have : D.filterMap (fun (t : Triple) => if t.1 == x && t.2.1 == hasDefaultGeometryP then some t.2.2 else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro t ht
    have := hD t ht
    simp [this]
  simpa using this

theorem serials_append (G D : Graph) (sp : List String) (x : RTerm)
    (hD : ∀ t ∈ D, ∀ q, t.2.1 = I q → sp.contains q = false) : serials (G ++ D) sp x = serials G sp x := by
  simp only [serials, List.filterMap_append]
  have : D.filterMap (fun (t : Triple) => match t.2.1, t.2.2 with
      | .iri q, .glit l => if t.1 == x && sp.contains q then some l else none
      | _, _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro ⟨s, p, o⟩ ht
    cases p <;> cases o <;> simp
    rename_i q l
    intro _
    have := hD _ ht q rfl
    simp_all
  simpa using this

/-- One application of a rule reaches its fixpoint: the body is unchanged by adding the rule's own
conclusions, provided the relation is not `geo:hasDefaultGeometry` or a serialization property
(true of all 24 relations). -/
theorem rule_one_step (G : Graph) (sp : List String) (rel : String) (fn) (s o : RTerm)
    (h1 : I rel ≠ hasDefaultGeometryP) (h2 : sp.contains rel = false) :
    ruleHolds (G ++ ruleConsequences G sp rel fn) sp fn s o = ruleHolds G sp fn s o := by
  have hD1 : ∀ t ∈ ruleConsequences G sp rel fn, t.2.1 ≠ hasDefaultGeometryP := by
    intro t ht
    simp only [ruleConsequences, List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨_, _, _, _, he⟩ := ht
    split at he
    · cases he; exact h1
    · cases he
  have hD2 : ∀ t ∈ ruleConsequences G sp rel fn, ∀ q, t.2.1 = I q → sp.contains q = false := by
    intro t ht q hq
    simp only [ruleConsequences, List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨_, _, _, _, he⟩ := ht
    split at he
    · cases he; simp only [I, RTerm.iri.injEq] at hq; subst hq; exact h2
    · cases he
  have hdg : ∀ x, defGeoms (G ++ ruleConsequences G sp rel fn) x = defGeoms G x :=
    fun x => defGeoms_append _ _ x hD1
  have hse : ∀ x, serials (G ++ ruleConsequences G sp rel fn) sp x = serials G sp x :=
    fun x => serials_append _ _ sp x hD2
  have hbp : ∀ b, branchPairs (G ++ ruleConsequences G sp rel fn) sp s o b = branchPairs G sp s o b := by
    intro b; cases b <;> simp only [branchPairs, hdg, hse]
  simp only [ruleHolds, hbp]

theorem relations_not_serialization :
    ∀ f ∈ [Family.sf, .eh, .rcc8], (ruleTable f).all fun (_, rel, _) =>
      !(serializationProps.contains rel) && rel != "geo:hasDefaultGeometry" := by decide

/-! ### The external function: a topological function of `Functions.lean` -/

/-- `External(ogc:function(?g1Serial, ?g2Serial))` with `ogc:function` = the Table 6-8 function of
the rule, evaluated through the oracle. -/
def topoExternal {Dbl : Type} (O : GeometryOracle Dbl) (rd : Reading) (fnIri : String) :
    GeomLit → GeomLit → Option Bool :=
  fun a b => evalTopo O rd (String.ofList (fnIri.toList.drop 5)) a b

/-! ### 13.5 Special considerations -/

/-- "When using a query transformation strategy, this triple pattern could invoke none of the
GeoSPARQL rules or all of the rules. Implementations are free to support either of these
alternatives."  Answer of `{ s ?p o }` under each policy: the predicates found. -/
def unboundPredicate (G : Graph) (sp : List String) (rules : List (String × (GeomLit → GeomLit → Option Bool)))
    (invokeRules : Bool) (s o : RTerm) : List RTerm :=
  (G.filterMap fun (s', p, o') => if s' == s && o' == o then some p else none) ++
  (if invokeRules then rules.filterMap fun (rel, fn) => if ruleHolds G sp fn s o then some (I rel) else none
   else [])

/-- "Implementations may support such entailments but are not required to": the two admitted
behaviours of rules together with RDFS entailment (consequences closed under RDFS or not). -/
def withRulesThenRdfs (fuel : Nat) (G : Graph) (sp : List String) (rel : String)
    (fn : GeomLit → GeomLit → Option Bool) : Graph :=
  rdfsClosure fuel (G ++ ruleConsequences G sp rel fn)

/-! ## Integrity conditions stated in prose (8.3, 8.4, 10.7) -/

/-- Decimal digits of a plain literal (for the integer comparisons of the ASK queries). -/
def digitsVal : List Char → Option Nat
  | [] => none
  | [c] => if c.isDigit then some (c.toNat - '0'.toNat) else none
  | c :: cs => do
    let v ← digitsVal cs
    if c.isDigit then some ((c.toNat - '0'.toNat) * 10 ^ cs.length + v) else none

def intVal : RTerm → Option Nat
  | .lit s => digitsVal s.toList
  | _ => none

/-- The objects of `(x, p, ?)`. -/
def objectsOf (G : Graph) (x : RTerm) (p : String) : List RTerm :=
  G.filterMap fun (s, q, o) => if s == x && q == I p then some o else none

/-- 8.3.6 / 8.3.8 / 8.3.10: the three ASK queries, e.g.
`ASK WHERE { ?g geo:hasMetricArea ?a ; geo:dimension ?d . FILTER (?d < 2) }`;
true means the data violate the consistency check. -/
def askMetricDimension (G : Graph) (prop : String) (bad : Nat → Bool) : Bool :=
  (subjects G).any fun g =>
    !(objectsOf G g prop).isEmpty && (objectsOf G g "geo:dimension").any fun d =>
      match intVal d with
      | some v => bad v
      | none => false

def askPerimeter (G : Graph) : Bool := askMetricDimension G "geo:hasMetricPerimeterLength" (· < 2)
def askArea (G : Graph) : Bool := askMetricDimension G "geo:hasMetricArea" (· < 2)
def askVolume (G : Graph) : Bool := askMetricDimension G "geo:hasMetricVolume" (· != 3)

def dimEx : Graph :=
  [ (I "ex:g1", I "geo:hasMetricArea", .lit "10.0"), (I "ex:g1", I "geo:dimension", .lit "1"),
    (I "ex:g2", I "geo:hasMetricArea", .lit "10.0"), (I "ex:g2", I "geo:dimension", .lit "2"),
    (I "ex:g2", I "geo:hasMetricVolume", .lit "5.0") ]

/-- A line with an area violates 8.3.8; a surface with a volume violates 8.3.10. -/
theorem ask_examples :
    askArea dimEx = true ∧ askArea (dimEx.drop 2) = false ∧ askVolume dimEx = true ∧
    askPerimeter dimEx = false := by decide

/-- 8.3.6 says the value "must be the literal integer 2 or 3", but its query only tests `?d < 2`, so
a dimension 4 passes (the same for 8.3.8). -/
theorem ask_area_accepts_four :
    askArea [(I "ex:g", I "geo:hasMetricArea", .lit "1.0"), (I "ex:g", I "geo:dimension", .lit "4")]
      = false := by decide

/-- 10.7.1 "its topological dimension, which must be less than or equal to the coordinate
dimension" and 10.7.3 "If the direct positions do not carry a measure coordinate, this [spatial
dimension] will be equal to the coordinate dimension". -/
def DimensionConsistent (G : Graph) (hasMeasure : RTerm → Bool) : Prop :=
  ∀ g ∈ subjects G,
    (∀ d ∈ objectsOf G g "geo:dimension", ∀ c ∈ objectsOf G g "geo:coordinateDimension",
      ∀ dv cv, intVal d = some dv → intVal c = some cv → dv ≤ cv) ∧
    (hasMeasure g = false → ∀ s ∈ objectsOf G g "geo:spatialDimension",
      ∀ c ∈ objectsOf G g "geo:coordinateDimension", intVal s = intVal c)

/-- 10.7.8 "The property geo:isEmpty will indicate a Boolean object set to true if and only if the
Geometry contains no information": agreement with `geof:isEmpty` on every serialization. -/
def IsEmptyConsistent {Dbl : Type} (O : GeometryOracle Dbl) (G : Graph) (sp : List String) : Prop :=
  ∀ g ∈ subjects G, ∀ v ∈ objectsOf G g "geo:isEmpty", ∀ l ∈ serials G sp g,
    O.call "isEmpty" [.geom l] = some (.bool (v == .lit "true"))

/-- 10.7.9 the same for `geo:isSimple` and `geof:isSimple`. -/
def IsSimpleConsistent {Dbl : Type} (O : GeometryOracle Dbl) (G : Graph) (sp : List String) : Prop :=
  ∀ g ∈ subjects G, ∀ v ∈ objectsOf G g "geo:isSimple", ∀ l ∈ serials G sp g,
    O.call "isSimple" [.geom l] = some (.bool (v == .lit "true"))

/-- 10.7.4 "Since this property is defined for a geo:Geometry, all literal representations of that
Geometry instance must have the same spatial resolution."  The resolution of a literal is a
parameter. -/
def SameResolution {R : Type} (res : GeomLit → R) (G : Graph) (sp : List String) : Prop :=
  ∀ g ∈ subjects G, ∀ l1 ∈ serials G sp g, ∀ l2 ∈ serials G sp g, res l1 = res l2

/-- 8.4.4 scope note "The target geometry shall describe a point". -/
def CentroidsArePoints {Dbl : Type} (O : GeometryOracle Dbl) (G : Graph) (sp : List String) : Prop :=
  ∀ f ∈ subjects G, ∀ g ∈ objectsOf G f "geo:hasCentroid", ∀ l ∈ serials G sp g, O.gtype l = some .P

/-- 8.4.3 "a simplified geometry-representation corresponding to the envelope of the feature's
geometry": every bounding-box serialization is the envelope of a serialization of one of the
feature's geometries (simplified: "corresponding to" read as equality of literals). -/
def BoundingBoxesAreEnvelopes {Dbl : Type} (O : GeometryOracle Dbl) (G : Graph) (sp : List String) :
    Prop :=
  ∀ f ∈ subjects G, ∀ b ∈ objectsOf G f "geo:hasBoundingBox", ∀ lb ∈ serials G sp b,
    ∃ g ∈ objectsOf G f "geo:hasGeometry", ∃ l ∈ serials G sp g, O.call "envelope" [.geom l] = some (.geom lb)

end Owl2Verify.SemWeb.Full.GeoSparql
