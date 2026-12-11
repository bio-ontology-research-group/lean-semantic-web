/-!
# SOSA / SSN full translation, part 1: the small OWL ontology datatype

The Semantic Sensor Network Ontology specification (W3C Recommendation, 19 Oct 2017,
https://www.w3.org/TR/vocab-ssn/) is a vocabulary specification: its normative content is a set of
OWL ontologies (SOSA, SSN, and the modules built on them).  This file defines, inside the module,
the small OWL ontology datatype in which every axiom of the specification is stated as data:
names, property expressions, class expressions, axioms (including the schema.org-style
`domainIncludes` / `rangeIncludes` annotations of SOSA), ontologies with `owl:imports`, a
model-theoretic semantics for the OWL axioms (a Direct-Semantics-style fragment), entailment,
import closure, signature and import consistency checks, the simple-role and regular-hierarchy
restrictions of OWL 2 Section 11.2 and a measure of the description-logic constructors used.

Modelling notes.
* Datatypes: a data value domain `DV` and a datatype extension are parameters of an interpretation;
  the lexical-to-value map `lit` is a parameter (the specification delegates datatypes to OWL 2).
* Cardinality restrictions are interpreted with duplicate-free lists (`Nodup`), which for infinite
  domains is the usual "at least n distinct fillers" reading.
* Annotation axioms (`domainIncludes`, `rangeIncludes`, labels, definitions) have no model-theoretic
  content, exactly as the specification says ("informal semantics compared to the inferential
  semantics of their OWL 2 counterparts", Section 3).
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

/-- Namespaces of the vocabularies the specification mentions. -/
inductive Ns where
  | sosa | ssn | ssnSystem | sampling | sosaOm | sosaProv | sosaOboe
  | dul | oldssn | oboe | iso19156 | prov | skos | time
  | rdf | rdfs | owl | xsd | schema | qudt | geo | om2 | cdt | foaf | dcterms | vann | voaf
  | ex
  /-- the IRI `http://www.w3.org/ns/sosa#` (no final slash) used by Example 9 -/
  | sosaHash
  /-- Dublin Core elements `http://purl.org/dc/elements/1.1/` (used by the O&M and OBOE alignment
  files; added in the completion pass) -/
  | dc
  /-- the ontology IRI `http://www.w3.org/ns/ssn/dul` of the DUL alignment file (its header) -/
  | ssnDul
  deriving DecidableEq, Repr

/-- Section 4.1, 5.1, 5.2 and the namespace tables 6.1.1, 6.2.1, 6.3.2, 6.4.1, 6.5.1: the IRI of
each namespace.  For `iso19156` this is the common stem of the five ISO 19156 namespaces of 6.3.2;
the part after the stem is kept in the local name (`Nm.iri`).  `ex` is the `@base` of the
examples. -/
def Ns.iri : Ns → String
  | .sosa => "http://www.w3.org/ns/sosa/"
  | .ssn => "http://www.w3.org/ns/ssn/"
  | .ssnSystem => "http://www.w3.org/ns/ssn/systems/"
  | .sampling => "http://www.w3.org/ns/sosa/sampling/"
  | .sosaOm => "http://www.w3.org/ns/sosa/om#"
  | .sosaProv => "http://www.w3.org/ns/sosa/prov/"
  | .sosaOboe => "http://www.w3.org/ns/sosa/oboe#"
  | .dul => "http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#"
  | .oldssn => "http://purl.oclc.org/NET/ssnx/ssn#"
  | .oboe => "http://ecoinformatics.org/oboe/oboe.1.0/oboe-core.owl#"
  | .iso19156 => "http://def.isotc211.org/iso19156/2011/"
  | .prov => "http://www.w3.org/ns/prov#"
  | .skos => "http://www.w3.org/2004/02/skos/core#"
  | .time => "http://www.w3.org/2006/time#"
  | .rdf => "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
  | .rdfs => "http://www.w3.org/2000/01/rdf-schema#"
  | .owl => "http://www.w3.org/2002/07/owl#"
  | .xsd => "http://www.w3.org/2001/XMLSchema#"
  | .schema => "http://schema.org/"
  | .qudt => "http://qudt.org/1.1/schema/qudt#"
  | .geo => "http://www.w3.org/2003/01/geo/wgs84_pos#"
  | .om2 => "http://www.ontology-of-units-of-measure.org/resource/om-2/"
  | .cdt => "http://w3id.org/lindt/custom_datatypes#"
  | .foaf => "http://xmlns.com/foaf/0.1/"
  | .dcterms => "http://purl.org/dc/terms/"
  | .vann => "http://purl.org/vocab/vann/"
  | .voaf => "http://purl.org/vocommons/voaf#"
  | .ex => "http://example.org/data/"
  | .sosaHash => "http://www.w3.org/ns/sosa#"
  | .dc => "http://purl.org/dc/elements/1.1/"
  | .ssnDul => "http://www.w3.org/ns/ssn/dul"


/-- A name: a namespace and a local name (both IRI parts are kept symbolic). -/
structure Nm where
  ns : Ns
  l : String
  deriving DecidableEq, Repr

/-- The five ISO 19156 namespaces of the table of 6.3.2, by the short tag used in local names. -/
def isoSubNs : List (String × String) :=
  [("gfi/", "GeneralFeatureInstance#"), ("om/", "Observation#"), ("sf/", "SamplingFeature#"),
   ("sfs/", "SpatialSamplingFeature#"), ("sp/", "Specimen#")]

/-- The full IRI of a name (namespace IRI followed by the local name; ISO 19156 tags expanded). -/
def Nm.iri (n : Nm) : String :=
  match n.ns with
  | .iso19156 =>
    match isoSubNs.find? (fun (t, _) => n.l.startsWith t) with
    | some (t, s) => Ns.iri .iso19156 ++ s ++ (n.l.drop t.length).toString
    | none => Ns.iri .iso19156 ++ n.l
  | ns => ns.iri ++ n.l

/-- Property expression: a property name or the inverse of one (`[ owl:inverseOf p ]`). -/
inductive Role where
  | nm (n : Nm)
  | inv (n : Nm)
  deriving DecidableEq, Repr

/-- The inverse of a property expression. -/
def Role.inverse : Role → Role
  | .nm n => .inv n
  | .inv n => .nm n

/-- The property name underlying a property expression. -/
def Role.name : Role → Nm
  | .nm n => n
  | .inv n => n

/-- Class expressions: the OWL constructors that occur in SOSA, SSN, the System Capabilities and
Sample Relations modules and in the alignments (restrictions on object and data properties,
Boolean combinations). -/
inductive CE where
  | top
  | bot
  | atom (n : Nm)
  | inter (a b : CE)
  | union (a b : CE)
  | compl (a : CE)
  /-- `owl:allValuesFrom` (Manchester `ONLY`) -/
  | allV (r : Role) (c : CE)
  /-- `owl:someValuesFrom` (`SOME`) -/
  | someV (r : Role) (c : CE)
  /-- `owl:hasValue` -/
  | hasValue (r : Role) (a : Nm)
  /-- `owl:minCardinality` / qualified (`MIN`), with `c = top` for the unqualified form -/
  | minC (n : Nat) (r : Role) (c : CE)
  | maxC (n : Nat) (r : Role) (c : CE)
  /-- `owl:cardinality` / `owl:qualifiedCardinality` (`EXACTLY`) -/
  | exactC (n : Nat) (r : Role) (c : CE)
  /-- cardinality restrictions on a data property -/
  | dminC (n : Nat) (p : Nm)
  | dmaxC (n : Nat) (p : Nm)
  | dexactC (n : Nat) (p : Nm)
  deriving DecidableEq, Repr

/-- What a declaration declares. -/
inductive Kind where
  | cls | oprop | dprop | aprop | dtype | ind | onto
  deriving DecidableEq, Repr

/-- Axioms of the small ontology datatype. -/
inductive Ax where
  | decl (k : Kind) (n : Nm)
  | subClass (c d : CE)
  | equivClass (c d : CE)
  | disjointWith (c d : CE)
  | disjointUnion (c : Nm) (ds : List CE)
  | subRole (r s : Role)
  | equivRole (r s : Role)
  /-- `p owl:inverseOf q` -/
  | inverseOf (p q : Nm)
  /-- `owl:propertyChainAxiom`: the composition of the chain is a subproperty of `s` -/
  | chain (rs : List Role) (s : Role)
  | domain (r : Role) (c : CE)
  | range (r : Role) (c : CE)
  | functional (r : Role)
  | invFunctional (r : Role)
  | transitive (r : Role)
  | subData (p q : Nm)
  | equivData (p q : Nm)
  | dataRange (p dt : Nm)
  /-- `schema:domainIncludes p c`: an annotation with no OWL semantics (SOSA, Section 3) -/
  | domainIncludes (p c : Nm)
  /-- `schema:rangeIncludes p c`: likewise -/
  | rangeIncludes (p c : Nm)
  /-- a label / definition / example annotation: data only -/
  | annot (n ap : Nm) (v : String)
  deriving DecidableEq, Repr

/-- An ontology: IRI, `owl:imports`, axioms. -/
structure Onto where
  iri : String
  imports : List String
  axioms : List Ax
  deriving Repr

/-! ## Semantics -/

/-- An interpretation (OWL 2 Direct Semantics style).  `lit` maps lexical forms to data values:
a parameter, since the specification delegates datatypes to OWL 2 and XSD. -/
structure Interp where
  Δ : Type
  DV : Type
  cls : Nm → Δ → Prop
  rel : Nm → Δ → Δ → Prop
  drel : Nm → Δ → DV → Prop
  dtype : Nm → DV → Prop
  ind : Nm → Δ
  lit : String → DV

/-- Extension of a property expression. -/
def Interp.rl (I : Interp) : Role → I.Δ → I.Δ → Prop
  | .nm n, x, y => I.rel n x y
  | .inv n, x, y => I.rel n y x

/-- Extension of a class expression. -/
def CE.ev (I : Interp) : CE → I.Δ → Prop
  | .top, _ => True
  | .bot, _ => False
  | .atom n, x => I.cls n x
  | .inter a b, x => a.ev I x ∧ b.ev I x
  | .union a b, x => a.ev I x ∨ b.ev I x
  | .compl a, x => ¬ a.ev I x
  | .allV r c, x => ∀ y, I.rl r x y → c.ev I y
  | .someV r c, x => ∃ y, I.rl r x y ∧ c.ev I y
  | .hasValue r a, x => I.rl r x (I.ind a)
  | .minC n r c, x => ∃ l : List I.Δ, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, I.rl r x y ∧ c.ev I y
  | .maxC n r c, x => ∀ l : List I.Δ, l.Nodup → (∀ y ∈ l, I.rl r x y ∧ c.ev I y) → l.length ≤ n
  | .exactC n r c, x =>
      (∃ l : List I.Δ, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, I.rl r x y ∧ c.ev I y) ∧
      (∀ l : List I.Δ, l.Nodup → (∀ y ∈ l, I.rl r x y ∧ c.ev I y) → l.length ≤ n)
  | .dminC n p, x => ∃ l : List I.DV, l.Nodup ∧ l.length = n ∧ ∀ v ∈ l, I.drel p x v
  | .dmaxC n p, x => ∀ l : List I.DV, l.Nodup → (∀ v ∈ l, I.drel p x v) → l.length ≤ n
  | .dexactC n p, x =>
      (∃ l : List I.DV, l.Nodup ∧ l.length = n ∧ ∀ v ∈ l, I.drel p x v) ∧
      (∀ l : List I.DV, l.Nodup → (∀ v ∈ l, I.drel p x v) → l.length ≤ n)

/-- Composition of a chain of property expressions. -/
def Interp.chainRel (I : Interp) : List Role → I.Δ → I.Δ → Prop
  | [], x, y => x = y
  | r :: rs, x, y => ∃ z, I.rl r x z ∧ I.chainRel rs z y

/-- Satisfaction of an axiom.  Declarations and annotations (including `domainIncludes` and
`rangeIncludes`) have no model-theoretic content. -/
def Ax.sat (I : Interp) : Ax → Prop
  | .decl _ _ => True
  | .subClass c d => ∀ x, c.ev I x → d.ev I x
  | .equivClass c d => ∀ x, c.ev I x ↔ d.ev I x
  | .disjointWith c d => ∀ x, ¬ (c.ev I x ∧ d.ev I x)
  | .disjointUnion c ds =>
      (∀ x, I.cls c x ↔ ∃ d ∈ ds, d.ev I x) ∧
      ds.Pairwise (fun d e => ∀ x, ¬ (d.ev I x ∧ e.ev I x))
  | .subRole r s => ∀ x y, I.rl r x y → I.rl s x y
  | .equivRole r s => ∀ x y, I.rl r x y ↔ I.rl s x y
  | .inverseOf p q => ∀ x y, I.rel p x y ↔ I.rel q y x
  | .chain rs s => ∀ x y, I.chainRel rs x y → I.rl s x y
  | .domain r c => ∀ x y, I.rl r x y → c.ev I x
  | .range r c => ∀ x y, I.rl r x y → c.ev I y
  | .functional r => ∀ x y z, I.rl r x y → I.rl r x z → y = z
  | .invFunctional r => ∀ x y z, I.rl r y x → I.rl r z x → y = z
  | .transitive r => ∀ x y z, I.rl r x y → I.rl r y z → I.rl r x z
  | .subData p q => ∀ x v, I.drel p x v → I.drel q x v
  | .equivData p q => ∀ x v, I.drel p x v ↔ I.drel q x v
  | .dataRange p dt => ∀ x v, I.drel p x v → I.dtype dt v
  | .domainIncludes _ _ => True
  | .rangeIncludes _ _ => True
  | .annot _ _ _ => True

/-- `I` is a model of a set of axioms. -/
def Interp.Models (I : Interp) (axs : List Ax) : Prop := ∀ ax ∈ axs, ax.sat I

/-- Entailment of an axiom by a set of axioms. -/
def Entails (axs : List Ax) (ax : Ax) : Prop := ∀ I : Interp, I.Models axs → ax.sat I

/-- Consistency (satisfiability) of a set of axioms. -/
def Consistent (axs : List Ax) : Prop := ∃ I : Interp, I.Models axs

theorem entails_of_mem {axs : List Ax} {ax : Ax} (h : ax ∈ axs) : Entails axs ax :=
  fun _ hI => hI ax h

theorem entails_mono {axs bxs : List Ax} {ax : Ax} (h : ∀ a ∈ axs, a ∈ bxs)
    (he : Entails axs ax) : Entails bxs ax :=
  fun I hI => he I (fun a ha => hI a (h a ha))

theorem consistent_mono {axs bxs : List Ax} (h : ∀ a ∈ axs, a ∈ bxs)
    (hc : Consistent bxs) : Consistent axs :=
  hc.elim fun I hI => ⟨I, fun a ha => hI a (h a ha)⟩

/-- Inverse properties are inverse: the content of `owl:inverseOf` used throughout SOSA. -/
theorem inverseOf_sat_iff (I : Interp) (p q : Nm) :
    (Ax.inverseOf p q).sat I ↔ (∀ x y, I.rel p x y ↔ I.rel q y x) := Iff.rfl

/-- `owl:inverseOf` is symmetric under entailment. -/
theorem entails_inverseOf_symm {axs : List Ax} {p q : Nm}
    (h : Entails axs (.inverseOf p q)) : Entails axs (.inverseOf q p) := by
  intro I hI x y
  exact (h I hI y x).symm

/-- Functionality of a property is the same as inverse functionality of its inverse. -/
theorem functional_inv_iff (I : Interp) (n : Nm) :
    (Ax.functional (.nm n)).sat I ↔ (Ax.invFunctional (.inv n)).sat I := by
  simp only [Ax.sat, Interp.rl]

/-! ## Names, signatures, declarations -/

def Nm.builtin (n : Nm) : Bool :=
  match n.ns with
  | .rdf | .rdfs | .owl | .xsd => true
  | _ => false

def Role.names (r : Role) : List Nm := [r.name]

def CE.names : CE → List Nm
  | .top => []
  | .bot => []
  | .atom n => [n]
  | .inter a b => a.names ++ b.names
  | .union a b => a.names ++ b.names
  | .compl a => a.names
  | .allV r c => r.name :: c.names
  | .someV r c => r.name :: c.names
  | .hasValue r a => [r.name, a]
  | .minC _ r c => r.name :: c.names
  | .maxC _ r c => r.name :: c.names
  | .exactC _ r c => r.name :: c.names
  | .dminC _ p => [p]
  | .dmaxC _ p => [p]
  | .dexactC _ p => [p]

/-- Names used (not declared) by an axiom. -/
def Ax.used : Ax → List Nm
  | .decl _ _ => []
  | .subClass c d => c.names ++ d.names
  | .equivClass c d => c.names ++ d.names
  | .disjointWith c d => c.names ++ d.names
  | .disjointUnion c ds => c :: ds.flatMap CE.names
  | .subRole r s => [r.name, s.name]
  | .equivRole r s => [r.name, s.name]
  | .inverseOf p q => [p, q]
  | .chain rs s => s.name :: rs.map Role.name
  | .domain r c => r.name :: c.names
  | .range r c => r.name :: c.names
  | .functional r => [r.name]
  | .invFunctional r => [r.name]
  | .transitive r => [r.name]
  | .subData p q => [p, q]
  | .equivData p q => [p, q]
  | .dataRange p dt => [p, dt]
  | .domainIncludes p c => [p, c]
  | .rangeIncludes p c => [p, c]
  | .annot _ _ _ => []

def Ax.declared : Ax → List Nm
  | .decl _ n => [n]
  | _ => []

def Onto.used (o : Onto) : List Nm := o.axioms.flatMap Ax.used
def Onto.declared (o : Onto) : List Nm := o.axioms.flatMap Ax.declared

/-! ## Imports, closure, consistency of declared imports -/

/-- One round of `owl:imports` expansion. -/
def Lib.step (lib : List Onto) (vis : List String) : List String :=
  vis.foldl (fun acc i =>
    match lib.find? (fun o => o.iri == i) with
    | none => acc
    | some o => o.imports.foldl (fun a j => if a.contains j then a else a ++ [j]) acc) vis

/-- The transitive closure of `owl:imports` (fuel = number of ontologies in the library; this is
sufficient because each round adds only unseen IRIs, and an import path visits each ontology at
most once). -/
def Lib.reach (lib : List Onto) : Nat → List String → List String
  | 0, vis => vis
  | n + 1, vis => Lib.reach lib n (Lib.step lib vis)

/-- IRIs imported (transitively, including the ontology itself). -/
def Lib.closure (lib : List Onto) (i : String) : List String :=
  Lib.reach lib (lib.length + 1) [i]

/-- All axioms visible from an ontology through its imports. -/
def Lib.axiomsOf (lib : List Onto) (i : String) : List Ax :=
  (Lib.closure lib i).flatMap fun j =>
    match lib.find? (fun o => o.iri == j) with
    | none => []
    | some o => o.axioms

/-- Every `owl:imports` target is an ontology of the library. -/
def Lib.resolvable (lib : List Onto) : Bool :=
  lib.all fun o => o.imports.all fun j => lib.any fun p => p.iri == j

/-- The import graph has no cycle: no ontology is reachable from its own direct imports. -/
def Lib.acyclic (lib : List Onto) : Bool :=
  lib.all fun o => !((o.imports.flatMap fun j => Lib.closure lib j).contains o.iri)

/-- Names used by `i` that are declared nowhere in its import closure (and are not RDF/RDFS/OWL/XSD
vocabulary). -/
def Lib.undeclared (lib : List Onto) (i : String) : List Nm :=
  match lib.find? (fun o => o.iri == i) with
  | none => []
  | some o =>
    let decls := (Lib.axiomsOf lib i).flatMap Ax.declared
    (o.used.filter fun n => !(n.builtin || decls.contains n)).eraseDups

/-- Self-containedness w.r.t. declared imports: every used name is declared in the closure. -/
def Lib.signatureClosed (lib : List Onto) (i : String) : Bool := (Lib.undeclared lib i).isEmpty

/-- Vertical modules import only lower levels (SOSA is level 0 and imports nothing). -/
def Lib.downward (lib : List Onto) (level : String → Nat) : Bool :=
  lib.all fun o => o.imports.all fun j => level j < level o.iri

/-! ## Simple roles and regular role hierarchy (OWL 2 Structural Specification, Section 11.2) -/

/-- The relation `→` of Section 11.2 (direct step), closed under inversion. -/
def arrows (axs : List Ax) : List (Role × Role) :=
  let base := axs.flatMap fun
    | .subRole r s => [(r, s)]
    | .equivRole r s => [(r, s), (s, r)]
    | .inverseOf p q => [(.nm p, .inv q), (.inv q, .nm p), (.nm q, .inv p), (.inv p, .nm q)]
    | _ => []
  base ++ base.map fun (a, b) => (a.inverse, b.inverse)

/-- Reflexive-transitive closure of `→` as a function from a start set (fuel-bounded). -/
def reachFrom (es : List (Role × Role)) : Nat → List Role → List Role
  | 0, vis => vis
  | n + 1, vis =>
    let nxt := es.filterMap fun (a, b) => if vis.contains a && !vis.contains b then some b else none
    if nxt.isEmpty then vis else reachFrom es n (vis ++ nxt.eraseDups)

/-- `a →* b`. -/
def arrowStar (axs : List Ax) (a b : Role) : Bool :=
  (reachFrom (arrows axs) 64 [a]).contains b

/-- Composite object properties: the right-hand side of a chain axiom of length at least two, or a
transitive property. -/
def composites (axs : List Ax) : List Role :=
  axs.flatMap fun
    | .chain rs s => if rs.length ≥ 2 then [s, s.inverse] else []
    | .transitive r => [r, r.inverse]
    | _ => []

/-- A property is simple iff none of its `→*`-predecessors is composite. -/
def isSimple (axs : List Ax) (r : Role) : Bool :=
  !((composites axs).any fun c => arrowStar axs c r)

/-- Roles occurring in cardinality restrictions of a class expression. -/
def CE.cardRoles : CE → List Role
  | .inter a b => a.cardRoles ++ b.cardRoles
  | .union a b => a.cardRoles ++ b.cardRoles
  | .compl a => a.cardRoles
  | .allV _ c => c.cardRoles
  | .someV _ c => c.cardRoles
  | .minC _ r c => r :: c.cardRoles
  | .maxC _ r c => r :: c.cardRoles
  | .exactC _ r c => r :: c.cardRoles
  | _ => []

/-- Roles required to be simple by OWL 2 (cardinalities, functional, inverse functional). -/
def Ax.simpleRequired : Ax → List Role
  | .subClass c d => c.cardRoles ++ d.cardRoles
  | .equivClass c d => c.cardRoles ++ d.cardRoles
  | .disjointWith c d => c.cardRoles ++ d.cardRoles
  | .domain _ c => c.cardRoles
  | .range _ c => c.cardRoles
  | .functional r => [r]
  | .invFunctional r => [r]
  | _ => []

/-- Non-simple roles in positions that require simple roles. -/
def simpleViolations (axs : List Ax) : List Role :=
  ((axs.flatMap Ax.simpleRequired).filter fun r => !isSimple axs r).eraseDups

/-- The requirements `x < s` imposed on the strict order by a chain axiom (weakest applicable
shape of the "Restriction on the Property Hierarchy"). -/
def orderReqs (axs : List Ax) : List (Role × Role) :=
  axs.flatMap fun
    | .chain rs s =>
      if rs.length < 2 then []
      else if rs.length == 2 && rs.all (· == s) then []
      else if rs.head? == some s then (rs.drop 1).map (·, s)
      else if rs.getLast? == some s then (rs.dropLast).map (·, s)
      else rs.map (·, s)
    | _ => []

/-- One saturation round of the order: transitivity and closure under inversion of the left
element (`OP₁ < OP₂ ↔ INV(OP₁) < OP₂`). -/
def ltStep (lt : List (Role × Role)) : List (Role × Role) :=
  let comp := lt.flatMap fun (a, b) => lt.filterMap fun (c, d) => if b == c then some (a, d) else none
  let inv := lt.map fun (a, b) => (a.inverse, b)
  (lt ++ comp ++ inv).eraseDups

def ltSat : Nat → List (Role × Role) → List (Role × Role)
  | 0, lt => lt
  | n + 1, lt => ltSat n (ltStep lt)

/-- The least admissible order exists iff its saturation is irreflexive and never relates `x < y`
when `y →* x`.  (This is the existence condition of Section 11.2, "Restriction on the Property
Hierarchy": the saturation is the least candidate, so a valid order exists iff it is valid.)
Modelling note: saturation fuel 8 is ample here (chains of length two, at most a handful of
roles); `OP₁ < OP₂ ↔ INV(OP₁) < OP₂` is applied on the left element only because no chain axiom
of the specification mentions an inverse. -/
def regularHierarchy (axs : List Ax) : Bool :=
  let lt := ltSat 8 (orderReqs axs)
  lt.all fun (a, b) => a != b && !arrowStar axs b a

/-- The OWL 2 DL restrictions on roles that this file can check: simple roles in cardinalities and
a regular property hierarchy. -/
def roleRestrictionsOk (axs : List Ax) : Bool :=
  (simpleViolations axs).isEmpty && regularHierarchy axs

/-! ## Description-logic constructors used (Section 3, "ALI(D)", "ALRIN(D)") -/

inductive Feat where
  /-- inverse properties (`I`) -/
  | inv
  /-- unqualified number restrictions or functionality (`N`) -/
  | num
  /-- qualified number restrictions (`Q`) -/
  | qnum
  /-- complex role inclusions / property chains (`R`) -/
  | chain
  /-- role hierarchy (`H`, part of `R`) -/
  | hier
  /-- datatypes (`D`) -/
  | data
  /-- complement of non-atomic classes, union, full existential, nominals, transitive roles, domain
  and range axioms, disjointness: constructors beyond `AL` -/
  | beyondAL
  deriving DecidableEq, Repr

def Role.feats : Role → List Feat
  | .nm _ => []
  | .inv _ => [.inv]

def CE.feats : CE → List Feat
  | .top | .bot | .atom _ => []
  | .inter a b => a.feats ++ b.feats
  | .union a b => .beyondAL :: (a.feats ++ b.feats)
  | .compl a => (match a with | .atom _ => [] | _ => [Feat.beyondAL]) ++ a.feats
  | .allV r c => r.feats ++ c.feats
  | .someV r c => (match c with | .top => [] | _ => [Feat.beyondAL]) ++ r.feats ++ c.feats
  | .hasValue r _ => .beyondAL :: r.feats
  | .minC _ r c => (match c with | .top => [Feat.num] | _ => [Feat.qnum]) ++ r.feats ++ c.feats
  | .maxC _ r c => (match c with | .top => [Feat.num] | _ => [Feat.qnum]) ++ r.feats ++ c.feats
  | .exactC _ r c => (match c with | .top => [Feat.num] | _ => [Feat.qnum]) ++ r.feats ++ c.feats
  | .dminC _ _ => [.num, .data]
  | .dmaxC _ _ => [.num, .data]
  | .dexactC _ _ => [.num, .data]

def Ax.feats : Ax → List Feat
  | .decl _ _ => []
  | .subClass c d => c.feats ++ d.feats
  | .equivClass c d => .beyondAL :: (c.feats ++ d.feats)
  | .disjointWith c d => .beyondAL :: (c.feats ++ d.feats)
  | .disjointUnion _ ds => .beyondAL :: ds.flatMap CE.feats
  | .subRole r s => .hier :: (r.feats ++ s.feats)
  | .equivRole r s => .hier :: (r.feats ++ s.feats)
  | .inverseOf _ _ => [.inv]
  | .chain rs s => .chain :: (rs.flatMap Role.feats ++ s.feats)
  | .domain r c => .beyondAL :: (r.feats ++ c.feats)
  | .range r c => .beyondAL :: (r.feats ++ c.feats)
  | .functional r => .num :: r.feats
  | .invFunctional r => .num :: .inv :: r.feats
  | .transitive _ => [.beyondAL]
  | .subData _ _ => [.hier, .data]
  | .equivData _ _ => [.hier, .data]
  | .dataRange _ _ => [.data]
  | _ => []

/-- The set of constructors used by a set of axioms. -/
def featuresUsed (axs : List Ax) : List Feat := (axs.flatMap Ax.feats).eraseDups

/-- Constructors allowed by the label `ALI(D)` (SOSA). -/
def allowedALID : List Feat := [.inv, .data]

/-- Constructors allowed by the label `ALRIN(D)` (SSN); `H` is part of `R`, and functionality is a
number restriction. -/
def allowedALRIND : List Feat := [.inv, .data, .chain, .hier, .num]

def featuresWithin (axs : List Ax) (allowed : List Feat) : Bool :=
  (featuresUsed axs).all allowed.contains

/-! ## Shorthands for writing vocabulary data -/

def sosa (l : String) : Nm := ⟨.sosa, l⟩
def ssn (l : String) : Nm := ⟨.ssn, l⟩
def ssnS (l : String) : Nm := ⟨.ssnSystem, l⟩
def samp (l : String) : Nm := ⟨.sampling, l⟩
def skosN (l : String) : Nm := ⟨.skos, l⟩
def rdfsN (l : String) : Nm := ⟨.rdfs, l⟩
def timeN (l : String) : Nm := ⟨.time, l⟩
def exN (l : String) : Nm := ⟨.ex, l⟩

/-- atomic class expression -/
abbrev ca (n : Nm) : CE := CE.atom n
/-- property name as property expression -/
abbrev rn (n : Nm) : Role := Role.nm n
/-- inverse of a property name as property expression -/
abbrev ri (n : Nm) : Role := Role.inv n

end Owl2Verify.SemWeb.Full.SosaSsn
