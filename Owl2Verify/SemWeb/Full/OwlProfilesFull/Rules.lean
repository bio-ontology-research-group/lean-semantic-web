/-
OWL 2 Profiles (Second Edition) -- complete Lean translation, part 3: Section 4.3 "Reasoning in
OWL 2 RL and RDF Graphs using Rules". All 78 OWL 2 RL/RDF rules of Tables 4-9 as data in a small
rule language, the expansion LIST[...] of Table 3, and the first-order (Herbrand) semantics of
the rules over the ternary predicate T.

Rule language. A rule has a body (a conjunction of items) and a head (triples or `false`). Items:
* `tri a` : an atom T(s, p, o);
* `member h e` : LIST[h, e1, ..., en] together with e = ei, for the rows instantiated "for each
  1 ≤ i ≤ n" and for heads that list one triple per list element;
* `pair h e1 e2` : LIST[h, e1, ..., en] with e1 = ei, e2 = ej, i < j ("for each 1 ≤ i < j ≤ n");
* `all h e z atoms` : LIST[h, e1, ..., en] and, for every i, some z makes all atoms (with e := ei)
  true; used for cls-int1 (T(?y, rdf:type, ?ci) for all i) and prp-key (the shared ?zi);
* `chain h u v` : prp-spo2's LIST[?x, ?p1, ..., ?pn] T(?u1, ?p1, ?u2) ... T(?un, ?pn, ?un+1);
* `guard g` : the side conditions of the rows "for each datatype dt supported in OWL 2 RL", "for
  each literal lt ...", "for each built-in annotation property", delegated to a datatype map.
Rule instantiation with a list length n and the indices i, j of the right-most column is the
existential/universal reading of these items (see `Item.holds`).
-/
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Profiles

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull

/-- 4.3: "a generalization of RDF triples in which bnodes and literals are allowed in all
positions". A term is an IRI, a blank node, or a literal. -/
inductive Term where
  | iri (s : IRI)
  | bnode (n : Nat)
  | lit (l : Literal)
deriving DecidableEq, Repr

instance : Inhabited Term := ⟨.bnode 0⟩

/-- A generalized triple T(s, p, o). -/
abbrev Triple := Term × Term × Term

/-- Shorthand for vocabulary IRIs. -/
abbrev Term.v (s : String) : Term := .iri s

/-- The literal "0"^^xsd:nonNegativeInteger of cls-maxc1 and cls-maxqc1/2. -/
def lit0 : Term := .lit (Literal.typed "0" "xsd:nonNegativeInteger")
/-- The literal "1"^^xsd:nonNegativeInteger of cls-maxc2 and cls-maxqc3/4. -/
def lit1 : Term := .lit (Literal.typed "1" "xsd:nonNegativeInteger")

/-! ## Rule language -/

/-- A pattern term: a variable ("preceded with a question mark") or a constant. -/
inductive PT where
  | var (x : String)
  | const (t : Term)
deriving DecidableEq, Repr

/-- A triple pattern T(s, p, o). -/
structure Pat where
  s : PT
  p : PT
  o : PT
deriving DecidableEq, Repr

/-- Side conditions of the fact rules of Tables 5 and 8. -/
inductive Guard where
  /-- "for each literal lt". -/
  | isLiteral (x : String)
  /-- "for each datatype dt supported in OWL 2 RL". -/
  | supportedDatatype (x : String)
  /-- "for each built-in annotation property of OWL 2 RL". -/
  | builtinAnnotationProperty (x : String)
  /-- "the data value of lt is contained in the value space of dt". -/
  | valueIn (lt dt : String)
  /-- "the data value of lt is not contained in the value space of dt". -/
  | valueNotIn (lt dt : String)
  /-- "literals lt1 and lt2 with the same data value". -/
  | sameValue (x y : String)
  /-- "literals lt1 and lt2 with different data values". -/
  | differentValue (x y : String)
deriving DecidableEq, Repr

/-- A body item (see the module header). -/
inductive Item where
  | tri (a : Pat)
  | member (h : PT) (e : String)
  | pair (h : PT) (e1 e2 : String)
  | all (h : PT) (e z : String) (atoms : List Pat)
  | chain (h : PT) (u v : String)
  | guard (g : Guard)
deriving DecidableEq, Repr

/-- A rule head: a conjunction of triples, or the propositional symbol `false`. -/
inductive Head where
  | triples (ts : List Pat)
  | falsum
deriving DecidableEq, Repr

/-- A rule: its short unique name, the number of its table, body and head. -/
structure Rule where
  name : String
  table : Nat
  body : List Item
  head : Head
deriving DecidableEq, Repr

/-! ## Parameters: the datatype map -/

/-- The datatype map the rules of Table 8 refer to (OWL 2 Structural Specification Section 4 and
the RDF-Based Semantics; delegated, so a parameter). `value lt` is the data value of a literal
(`none` for an ill-typed literal), `mem dt v` says whether `v` is in the value space of `dt`. -/
structure DatatypeMap where
  V : Type
  deq : DecidableEq V
  value : Literal → Option V
  mem : IRI → V → Bool

/-- Structural Specification 5.5: the built-in annotation properties (rdfs:label, rdfs:comment,
rdfs:seeAlso, rdfs:isDefinedBy, owl:deprecated, owl:versionInfo, owl:priorVersion,
owl:backwardCompatibleWith, owl:incompatibleWith). prp-ap says "of OWL 2 RL" (Observation O9). -/
def builtinAnnotationProperties : List IRI :=
  ["rdfs:label", "rdfs:comment", "rdfs:seeAlso", "rdfs:isDefinedBy", "owl:deprecated",
   "owl:versionInfo", "owl:priorVersion", "owl:backwardCompatibleWith", "owl:incompatibleWith"]

/-! ## Semantics -/

/-- Instantiate a pattern term under a (total) variable assignment. -/
def PT.inst (σ : String → Term) : PT → Term
  | .var x => σ x
  | .const t => t

/-- Instantiate a triple pattern. -/
def Pat.inst (σ : String → Term) (a : Pat) : Triple := (a.s.inst σ, a.p.inst σ, a.o.inst σ)

/-- Update an assignment at one variable. -/
def upd (σ : String → Term) (x : String) (t : Term) : String → Term :=
  fun y => if y = x then t else σ y

/-- Table 3, "Expansion of LIST[h, e1, ..., en]": T(h, rdf:first, e1), T(h, rdf:rest, z2),
T(z2, rdf:first, e2), T(z2, rdf:rest, z3), ..., T(zn, rdf:first, en), T(zn, rdf:rest, rdf:nil),
"where z2, ..., zn are fresh variables" (here: existentially quantified). n ≥ 1. -/
def IsList (T : Triple → Prop) : Term → List Term → Prop
  | _, [] => False
  | h, [e] => T (h, .v "rdf:first", e) ∧ T (h, .v "rdf:rest", .v "rdf:nil")
  | h, e :: e' :: es => T (h, .v "rdf:first", e) ∧ ∃ z, T (h, .v "rdf:rest", z) ∧ IsList T z (e' :: es)

/-- prp-spo2's chain T(?u1, ?p1, ?u2) T(?u2, ?p2, ?u3) ... T(?un, ?pn, ?un+1). -/
def Path (T : Triple → Prop) : Term → List Term → Term → Prop
  | u, [], v => u = v
  | u, p :: ps, v => ∃ w, T (u, p, w) ∧ Path T w ps v

/-- The Boolean side conditions, read off the datatype map. -/
def Guard.check (D : DatatypeMap) (σ : String → Term) : Guard → Bool
  | .isLiteral x => match σ x with | .lit _ => true | _ => false
  | .supportedDatatype x => match σ x with | .iri d => rlDatatypes.contains d | _ => false
  | .builtinAnnotationProperty x =>
      match σ x with | .iri a => builtinAnnotationProperties.contains a | _ => false
  | .valueIn lt dt =>
      match σ lt, σ dt with
      | .lit l, .iri d => match D.value l with | some v => D.mem d v | none => false
      | _, _ => false
  | .valueNotIn lt dt =>
      match σ lt, σ dt with
      | .lit l, .iri d => match D.value l with | some v => !D.mem d v | none => true
      | _, _ => false
  | .sameValue x y =>
      match σ x, σ y with
      | .lit l1, .lit l2 =>
          match D.value l1, D.value l2 with
          | some v1, some v2 => @decide (v1 = v2) (D.deq v1 v2)
          | _, _ => false
      | _, _ => false
  | .differentValue x y =>
      match σ x, σ y with
      | .lit l1, .lit l2 =>
          match D.value l1, D.value l2 with
          | some v1, some v2 => !(@decide (v1 = v2) (D.deq v1 v2))
          | _, _ => false
      | _, _ => false

/-- Truth of a body item in the interpretation T of the predicate under assignment σ. -/
def Item.holds (D : DatatypeMap) (T : Triple → Prop) (σ : String → Term) : Item → Prop
  | .tri a => T (a.inst σ)
  | .member h e => ∃ l, IsList T (h.inst σ) l ∧ σ e ∈ l
  | .pair h e1 e2 => ∃ l, IsList T (h.inst σ) l ∧
      ∃ i j : Nat, i < j ∧ l[i]? = some (σ e1) ∧ l[j]? = some (σ e2)
  | .all h e z atoms => ∃ l, IsList T (h.inst σ) l ∧
      ∀ c ∈ l, ∃ w, ∀ a ∈ atoms, T (a.inst (upd (upd σ e c) z w))
  | .chain h u v => ∃ l, IsList T (h.inst σ) l ∧ Path T (σ u) l (σ v)
  | .guard g => g.check D σ = true

/-- A rule holds in T: for every assignment, if all body items hold, the head holds; a head
`false` means the body never holds ("if it is derived, then the initial RDF graph was
inconsistent"). -/
def Rule.holds (D : DatatypeMap) (T : Triple → Prop) (r : Rule) : Prop :=
  ∀ σ : String → Term, (∀ it ∈ r.body, it.holds D T σ) →
    match r.head with
    | .triples ts => ∀ a ∈ ts, T (a.inst σ)
    | .falsum => False

/-! ## The rule tables -/

section Tables
/-- Variable. -/
private abbrev x' (s : String) : PT := .var s
/-- Vocabulary constant. -/
private abbrev k (s : String) : PT := .const (.iri s)
/-- Triple pattern. -/
private abbrev t (s p o : PT) : Pat := ⟨s, p, o⟩
/-- Triple body item. -/
private abbrev T' (s p o : PT) : Item := .tri ⟨s, p, o⟩

/-- Table 4. The Semantics of Equality. -/
def table4 : List Rule := [
  ⟨"eq-ref", 4, [T' (x' "s") (x' "p") (x' "o")],
    .triples [t (x' "s") (k "owl:sameAs") (x' "s"), t (x' "p") (k "owl:sameAs") (x' "p"),
              t (x' "o") (k "owl:sameAs") (x' "o")]⟩,
  ⟨"eq-sym", 4, [T' (x' "x") (k "owl:sameAs") (x' "y")],
    .triples [t (x' "y") (k "owl:sameAs") (x' "x")]⟩,
  ⟨"eq-trans", 4, [T' (x' "x") (k "owl:sameAs") (x' "y"), T' (x' "y") (k "owl:sameAs") (x' "z")],
    .triples [t (x' "x") (k "owl:sameAs") (x' "z")]⟩,
  ⟨"eq-rep-s", 4, [T' (x' "s") (k "owl:sameAs") (x' "s'"), T' (x' "s") (x' "p") (x' "o")],
    .triples [t (x' "s'") (x' "p") (x' "o")]⟩,
  ⟨"eq-rep-p", 4, [T' (x' "p") (k "owl:sameAs") (x' "p'"), T' (x' "s") (x' "p") (x' "o")],
    .triples [t (x' "s") (x' "p'") (x' "o")]⟩,
  ⟨"eq-rep-o", 4, [T' (x' "o") (k "owl:sameAs") (x' "o'"), T' (x' "s") (x' "p") (x' "o")],
    .triples [t (x' "s") (x' "p") (x' "o'")]⟩,
  ⟨"eq-diff1", 4, [T' (x' "x") (k "owl:sameAs") (x' "y"),
      T' (x' "x") (k "owl:differentFrom") (x' "y")], .falsum⟩,
  ⟨"eq-diff2", 4, [T' (x' "x") (k "rdf:type") (k "owl:AllDifferent"),
      T' (x' "x") (k "owl:members") (x' "y"), .pair (x' "y") "zi" "zj",
      T' (x' "zi") (k "owl:sameAs") (x' "zj")], .falsum⟩,
  ⟨"eq-diff3", 4, [T' (x' "x") (k "rdf:type") (k "owl:AllDifferent"),
      T' (x' "x") (k "owl:distinctMembers") (x' "y"), .pair (x' "y") "zi" "zj",
      T' (x' "zi") (k "owl:sameAs") (x' "zj")], .falsum⟩]

/-- Table 5. The Semantics of Axioms about Properties. -/
def table5 : List Rule := [
  ⟨"prp-ap", 5, [.guard (.builtinAnnotationProperty "ap")],
    .triples [t (x' "ap") (k "rdf:type") (k "owl:AnnotationProperty")]⟩,
  ⟨"prp-dom", 5, [T' (x' "p") (k "rdfs:domain") (x' "c"), T' (x' "x") (x' "p") (x' "y")],
    .triples [t (x' "x") (k "rdf:type") (x' "c")]⟩,
  ⟨"prp-rng", 5, [T' (x' "p") (k "rdfs:range") (x' "c"), T' (x' "x") (x' "p") (x' "y")],
    .triples [t (x' "y") (k "rdf:type") (x' "c")]⟩,
  ⟨"prp-fp", 5, [T' (x' "p") (k "rdf:type") (k "owl:FunctionalProperty"),
      T' (x' "x") (x' "p") (x' "y1"), T' (x' "x") (x' "p") (x' "y2")],
    .triples [t (x' "y1") (k "owl:sameAs") (x' "y2")]⟩,
  ⟨"prp-ifp", 5, [T' (x' "p") (k "rdf:type") (k "owl:InverseFunctionalProperty"),
      T' (x' "x1") (x' "p") (x' "y"), T' (x' "x2") (x' "p") (x' "y")],
    .triples [t (x' "x1") (k "owl:sameAs") (x' "x2")]⟩,
  ⟨"prp-irp", 5, [T' (x' "p") (k "rdf:type") (k "owl:IrreflexiveProperty"),
      T' (x' "x") (x' "p") (x' "x")], .falsum⟩,
  ⟨"prp-symp", 5, [T' (x' "p") (k "rdf:type") (k "owl:SymmetricProperty"),
      T' (x' "x") (x' "p") (x' "y")], .triples [t (x' "y") (x' "p") (x' "x")]⟩,
  ⟨"prp-asyp", 5, [T' (x' "p") (k "rdf:type") (k "owl:AsymmetricProperty"),
      T' (x' "x") (x' "p") (x' "y"), T' (x' "y") (x' "p") (x' "x")], .falsum⟩,
  ⟨"prp-trp", 5, [T' (x' "p") (k "rdf:type") (k "owl:TransitiveProperty"),
      T' (x' "x") (x' "p") (x' "y"), T' (x' "y") (x' "p") (x' "z")],
    .triples [t (x' "x") (x' "p") (x' "z")]⟩,
  ⟨"prp-spo1", 5, [T' (x' "p1") (k "rdfs:subPropertyOf") (x' "p2"),
      T' (x' "x") (x' "p1") (x' "y")], .triples [t (x' "x") (x' "p2") (x' "y")]⟩,
  ⟨"prp-spo2", 5, [T' (x' "p") (k "owl:propertyChainAxiom") (x' "x"),
      .chain (x' "x") "u1" "un+1"], .triples [t (x' "u1") (x' "p") (x' "un+1")]⟩,
  ⟨"prp-eqp1", 5, [T' (x' "p1") (k "owl:equivalentProperty") (x' "p2"),
      T' (x' "x") (x' "p1") (x' "y")], .triples [t (x' "x") (x' "p2") (x' "y")]⟩,
  ⟨"prp-eqp2", 5, [T' (x' "p1") (k "owl:equivalentProperty") (x' "p2"),
      T' (x' "x") (x' "p2") (x' "y")], .triples [t (x' "x") (x' "p1") (x' "y")]⟩,
  ⟨"prp-pdw", 5, [T' (x' "p1") (k "owl:propertyDisjointWith") (x' "p2"),
      T' (x' "x") (x' "p1") (x' "y"), T' (x' "x") (x' "p2") (x' "y")], .falsum⟩,
  ⟨"prp-adp", 5, [T' (x' "x") (k "rdf:type") (k "owl:AllDisjointProperties"),
      T' (x' "x") (k "owl:members") (x' "y"), .pair (x' "y") "pi" "pj",
      T' (x' "u") (x' "pi") (x' "v"), T' (x' "u") (x' "pj") (x' "v")], .falsum⟩,
  ⟨"prp-inv1", 5, [T' (x' "p1") (k "owl:inverseOf") (x' "p2"), T' (x' "x") (x' "p1") (x' "y")],
    .triples [t (x' "y") (x' "p2") (x' "x")]⟩,
  ⟨"prp-inv2", 5, [T' (x' "p1") (k "owl:inverseOf") (x' "p2"), T' (x' "x") (x' "p2") (x' "y")],
    .triples [t (x' "y") (x' "p1") (x' "x")]⟩,
  ⟨"prp-key", 5, [T' (x' "c") (k "owl:hasKey") (x' "u"),
      T' (x' "x") (k "rdf:type") (x' "c"), T' (x' "y") (k "rdf:type") (x' "c"),
      .all (x' "u") "pi" "zi" [t (x' "x") (x' "pi") (x' "zi"), t (x' "y") (x' "pi") (x' "zi")]],
    .triples [t (x' "x") (k "owl:sameAs") (x' "y")]⟩,
  ⟨"prp-npa1", 5, [T' (x' "x") (k "owl:sourceIndividual") (x' "i1"),
      T' (x' "x") (k "owl:assertionProperty") (x' "p"),
      T' (x' "x") (k "owl:targetIndividual") (x' "i2"), T' (x' "i1") (x' "p") (x' "i2")],
    .falsum⟩,
  ⟨"prp-npa2", 5, [T' (x' "x") (k "owl:sourceIndividual") (x' "i"),
      T' (x' "x") (k "owl:assertionProperty") (x' "p"),
      T' (x' "x") (k "owl:targetValue") (x' "lt"), T' (x' "i") (x' "p") (x' "lt")],
    .falsum⟩]

/-- Table 6. The Semantics of Classes. -/
def table6 : List Rule := [
  ⟨"cls-thing", 6, [], .triples [t (k "owl:Thing") (k "rdf:type") (k "owl:Class")]⟩,
  ⟨"cls-nothing1", 6, [], .triples [t (k "owl:Nothing") (k "rdf:type") (k "owl:Class")]⟩,
  ⟨"cls-nothing2", 6, [T' (x' "x") (k "rdf:type") (k "owl:Nothing")], .falsum⟩,
  ⟨"cls-int1", 6, [T' (x' "c") (k "owl:intersectionOf") (x' "x"),
      .all (x' "x") "ci" "_" [t (x' "y") (k "rdf:type") (x' "ci")]],
    .triples [t (x' "y") (k "rdf:type") (x' "c")]⟩,
  ⟨"cls-int2", 6, [T' (x' "c") (k "owl:intersectionOf") (x' "x"), .member (x' "x") "ci",
      T' (x' "y") (k "rdf:type") (x' "c")], .triples [t (x' "y") (k "rdf:type") (x' "ci")]⟩,
  ⟨"cls-uni", 6, [T' (x' "c") (k "owl:unionOf") (x' "x"), .member (x' "x") "ci",
      T' (x' "y") (k "rdf:type") (x' "ci")], .triples [t (x' "y") (k "rdf:type") (x' "c")]⟩,
  ⟨"cls-com", 6, [T' (x' "c1") (k "owl:complementOf") (x' "c2"),
      T' (x' "x") (k "rdf:type") (x' "c1"), T' (x' "x") (k "rdf:type") (x' "c2")], .falsum⟩,
  ⟨"cls-svf1", 6, [T' (x' "x") (k "owl:someValuesFrom") (x' "y"),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "u") (x' "p") (x' "v"),
      T' (x' "v") (k "rdf:type") (x' "y")], .triples [t (x' "u") (k "rdf:type") (x' "x")]⟩,
  ⟨"cls-svf2", 6, [T' (x' "x") (k "owl:someValuesFrom") (k "owl:Thing"),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "u") (x' "p") (x' "v")],
    .triples [t (x' "u") (k "rdf:type") (x' "x")]⟩,
  ⟨"cls-avf", 6, [T' (x' "x") (k "owl:allValuesFrom") (x' "y"),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "u") (k "rdf:type") (x' "x"),
      T' (x' "u") (x' "p") (x' "v")], .triples [t (x' "v") (k "rdf:type") (x' "y")]⟩,
  ⟨"cls-hv1", 6, [T' (x' "x") (k "owl:hasValue") (x' "y"),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "u") (k "rdf:type") (x' "x")],
    .triples [t (x' "u") (x' "p") (x' "y")]⟩,
  ⟨"cls-hv2", 6, [T' (x' "x") (k "owl:hasValue") (x' "y"),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "u") (x' "p") (x' "y")],
    .triples [t (x' "u") (k "rdf:type") (x' "x")]⟩,
  ⟨"cls-maxc1", 6, [T' (x' "x") (k "owl:maxCardinality") (.const lit0),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "u") (k "rdf:type") (x' "x"),
      T' (x' "u") (x' "p") (x' "y")], .falsum⟩,
  ⟨"cls-maxc2", 6, [T' (x' "x") (k "owl:maxCardinality") (.const lit1),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "u") (k "rdf:type") (x' "x"),
      T' (x' "u") (x' "p") (x' "y1"), T' (x' "u") (x' "p") (x' "y2")],
    .triples [t (x' "y1") (k "owl:sameAs") (x' "y2")]⟩,
  ⟨"cls-maxqc1", 6, [T' (x' "x") (k "owl:maxQualifiedCardinality") (.const lit0),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "x") (k "owl:onClass") (x' "c"),
      T' (x' "u") (k "rdf:type") (x' "x"), T' (x' "u") (x' "p") (x' "y"),
      T' (x' "y") (k "rdf:type") (x' "c")], .falsum⟩,
  ⟨"cls-maxqc2", 6, [T' (x' "x") (k "owl:maxQualifiedCardinality") (.const lit0),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "x") (k "owl:onClass") (k "owl:Thing"),
      T' (x' "u") (k "rdf:type") (x' "x"), T' (x' "u") (x' "p") (x' "y")], .falsum⟩,
  ⟨"cls-maxqc3", 6, [T' (x' "x") (k "owl:maxQualifiedCardinality") (.const lit1),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "x") (k "owl:onClass") (x' "c"),
      T' (x' "u") (k "rdf:type") (x' "x"), T' (x' "u") (x' "p") (x' "y1"),
      T' (x' "y1") (k "rdf:type") (x' "c"), T' (x' "u") (x' "p") (x' "y2"),
      T' (x' "y2") (k "rdf:type") (x' "c")], .triples [t (x' "y1") (k "owl:sameAs") (x' "y2")]⟩,
  ⟨"cls-maxqc4", 6, [T' (x' "x") (k "owl:maxQualifiedCardinality") (.const lit1),
      T' (x' "x") (k "owl:onProperty") (x' "p"), T' (x' "x") (k "owl:onClass") (k "owl:Thing"),
      T' (x' "u") (k "rdf:type") (x' "x"), T' (x' "u") (x' "p") (x' "y1"),
      T' (x' "u") (x' "p") (x' "y2")], .triples [t (x' "y1") (k "owl:sameAs") (x' "y2")]⟩,
  ⟨"cls-oo", 6, [T' (x' "c") (k "owl:oneOf") (x' "x"), .member (x' "x") "yi"],
    .triples [t (x' "yi") (k "rdf:type") (x' "c")]⟩]

/-- Table 7. The Semantics of Class Axioms. -/
def table7 : List Rule := [
  ⟨"cax-sco", 7, [T' (x' "c1") (k "rdfs:subClassOf") (x' "c2"),
      T' (x' "x") (k "rdf:type") (x' "c1")], .triples [t (x' "x") (k "rdf:type") (x' "c2")]⟩,
  ⟨"cax-eqc1", 7, [T' (x' "c1") (k "owl:equivalentClass") (x' "c2"),
      T' (x' "x") (k "rdf:type") (x' "c1")], .triples [t (x' "x") (k "rdf:type") (x' "c2")]⟩,
  ⟨"cax-eqc2", 7, [T' (x' "c1") (k "owl:equivalentClass") (x' "c2"),
      T' (x' "x") (k "rdf:type") (x' "c2")], .triples [t (x' "x") (k "rdf:type") (x' "c1")]⟩,
  ⟨"cax-dw", 7, [T' (x' "c1") (k "owl:disjointWith") (x' "c2"),
      T' (x' "x") (k "rdf:type") (x' "c1"), T' (x' "x") (k "rdf:type") (x' "c2")], .falsum⟩,
  ⟨"cax-adc", 7, [T' (x' "x") (k "rdf:type") (k "owl:AllDisjointClasses"),
      T' (x' "x") (k "owl:members") (x' "y"), .pair (x' "y") "ci" "cj",
      T' (x' "z") (k "rdf:type") (x' "ci"), T' (x' "z") (k "rdf:type") (x' "cj")], .falsum⟩]

/-- Table 8. The Semantics of Datatypes. -/
def table8 : List Rule := [
  ⟨"dt-type1", 8, [.guard (.supportedDatatype "dt")],
    .triples [t (x' "dt") (k "rdf:type") (k "rdfs:Datatype")]⟩,
  ⟨"dt-type2", 8, [.guard (.isLiteral "lt"), .guard (.supportedDatatype "dt"),
      .guard (.valueIn "lt" "dt")], .triples [t (x' "lt") (k "rdf:type") (x' "dt")]⟩,
  ⟨"dt-eq", 8, [.guard (.isLiteral "lt1"), .guard (.isLiteral "lt2"),
      .guard (.sameValue "lt1" "lt2")], .triples [t (x' "lt1") (k "owl:sameAs") (x' "lt2")]⟩,
  ⟨"dt-diff", 8, [.guard (.isLiteral "lt1"), .guard (.isLiteral "lt2"),
      .guard (.differentValue "lt1" "lt2")],
    .triples [t (x' "lt1") (k "owl:differentFrom") (x' "lt2")]⟩,
  ⟨"dt-not-type", 8, [T' (x' "lt") (k "rdf:type") (x' "dt"), .guard (.isLiteral "lt"),
      .guard (.supportedDatatype "dt"), .guard (.valueNotIn "lt" "dt")], .falsum⟩]

/-- Table 9. The Semantics of Schema Vocabulary. -/
def table9 : List Rule := [
  ⟨"scm-cls", 9, [T' (x' "c") (k "rdf:type") (k "owl:Class")],
    .triples [t (x' "c") (k "rdfs:subClassOf") (x' "c"),
      t (x' "c") (k "owl:equivalentClass") (x' "c"), t (x' "c") (k "rdfs:subClassOf") (k "owl:Thing"),
      t (k "owl:Nothing") (k "rdfs:subClassOf") (x' "c")]⟩,
  ⟨"scm-sco", 9, [T' (x' "c1") (k "rdfs:subClassOf") (x' "c2"),
      T' (x' "c2") (k "rdfs:subClassOf") (x' "c3")],
    .triples [t (x' "c1") (k "rdfs:subClassOf") (x' "c3")]⟩,
  ⟨"scm-eqc1", 9, [T' (x' "c1") (k "owl:equivalentClass") (x' "c2")],
    .triples [t (x' "c1") (k "rdfs:subClassOf") (x' "c2"),
      t (x' "c2") (k "rdfs:subClassOf") (x' "c1")]⟩,
  ⟨"scm-eqc2", 9, [T' (x' "c1") (k "rdfs:subClassOf") (x' "c2"),
      T' (x' "c2") (k "rdfs:subClassOf") (x' "c1")],
    .triples [t (x' "c1") (k "owl:equivalentClass") (x' "c2")]⟩,
  ⟨"scm-op", 9, [T' (x' "p") (k "rdf:type") (k "owl:ObjectProperty")],
    .triples [t (x' "p") (k "rdfs:subPropertyOf") (x' "p"),
      t (x' "p") (k "owl:equivalentProperty") (x' "p")]⟩,
  ⟨"scm-dp", 9, [T' (x' "p") (k "rdf:type") (k "owl:DatatypeProperty")],
    .triples [t (x' "p") (k "rdfs:subPropertyOf") (x' "p"),
      t (x' "p") (k "owl:equivalentProperty") (x' "p")]⟩,
  ⟨"scm-spo", 9, [T' (x' "p1") (k "rdfs:subPropertyOf") (x' "p2"),
      T' (x' "p2") (k "rdfs:subPropertyOf") (x' "p3")],
    .triples [t (x' "p1") (k "rdfs:subPropertyOf") (x' "p3")]⟩,
  ⟨"scm-eqp1", 9, [T' (x' "p1") (k "owl:equivalentProperty") (x' "p2")],
    .triples [t (x' "p1") (k "rdfs:subPropertyOf") (x' "p2"),
      t (x' "p2") (k "rdfs:subPropertyOf") (x' "p1")]⟩,
  ⟨"scm-eqp2", 9, [T' (x' "p1") (k "rdfs:subPropertyOf") (x' "p2"),
      T' (x' "p2") (k "rdfs:subPropertyOf") (x' "p1")],
    .triples [t (x' "p1") (k "owl:equivalentProperty") (x' "p2")]⟩,
  ⟨"scm-dom1", 9, [T' (x' "p") (k "rdfs:domain") (x' "c1"),
      T' (x' "c1") (k "rdfs:subClassOf") (x' "c2")],
    .triples [t (x' "p") (k "rdfs:domain") (x' "c2")]⟩,
  ⟨"scm-dom2", 9, [T' (x' "p2") (k "rdfs:domain") (x' "c"),
      T' (x' "p1") (k "rdfs:subPropertyOf") (x' "p2")],
    .triples [t (x' "p1") (k "rdfs:domain") (x' "c")]⟩,
  ⟨"scm-rng1", 9, [T' (x' "p") (k "rdfs:range") (x' "c1"),
      T' (x' "c1") (k "rdfs:subClassOf") (x' "c2")],
    .triples [t (x' "p") (k "rdfs:range") (x' "c2")]⟩,
  ⟨"scm-rng2", 9, [T' (x' "p2") (k "rdfs:range") (x' "c"),
      T' (x' "p1") (k "rdfs:subPropertyOf") (x' "p2")],
    .triples [t (x' "p1") (k "rdfs:range") (x' "c")]⟩,
  ⟨"scm-hv", 9, [T' (x' "c1") (k "owl:hasValue") (x' "i"),
      T' (x' "c1") (k "owl:onProperty") (x' "p1"), T' (x' "c2") (k "owl:hasValue") (x' "i"),
      T' (x' "c2") (k "owl:onProperty") (x' "p2"),
      T' (x' "p1") (k "rdfs:subPropertyOf") (x' "p2")],
    .triples [t (x' "c1") (k "rdfs:subClassOf") (x' "c2")]⟩,
  ⟨"scm-svf1", 9, [T' (x' "c1") (k "owl:someValuesFrom") (x' "y1"),
      T' (x' "c1") (k "owl:onProperty") (x' "p"), T' (x' "c2") (k "owl:someValuesFrom") (x' "y2"),
      T' (x' "c2") (k "owl:onProperty") (x' "p"), T' (x' "y1") (k "rdfs:subClassOf") (x' "y2")],
    .triples [t (x' "c1") (k "rdfs:subClassOf") (x' "c2")]⟩,
  ⟨"scm-svf2", 9, [T' (x' "c1") (k "owl:someValuesFrom") (x' "y"),
      T' (x' "c1") (k "owl:onProperty") (x' "p1"), T' (x' "c2") (k "owl:someValuesFrom") (x' "y"),
      T' (x' "c2") (k "owl:onProperty") (x' "p2"),
      T' (x' "p1") (k "rdfs:subPropertyOf") (x' "p2")],
    .triples [t (x' "c1") (k "rdfs:subClassOf") (x' "c2")]⟩,
  ⟨"scm-avf1", 9, [T' (x' "c1") (k "owl:allValuesFrom") (x' "y1"),
      T' (x' "c1") (k "owl:onProperty") (x' "p"), T' (x' "c2") (k "owl:allValuesFrom") (x' "y2"),
      T' (x' "c2") (k "owl:onProperty") (x' "p"), T' (x' "y1") (k "rdfs:subClassOf") (x' "y2")],
    .triples [t (x' "c1") (k "rdfs:subClassOf") (x' "c2")]⟩,
  ⟨"scm-avf2", 9, [T' (x' "c1") (k "owl:allValuesFrom") (x' "y"),
      T' (x' "c1") (k "owl:onProperty") (x' "p1"), T' (x' "c2") (k "owl:allValuesFrom") (x' "y"),
      T' (x' "c2") (k "owl:onProperty") (x' "p2"),
      T' (x' "p1") (k "rdfs:subPropertyOf") (x' "p2")],
    .triples [t (x' "c2") (k "rdfs:subClassOf") (x' "c1")]⟩,
  ⟨"scm-int", 9, [T' (x' "c") (k "owl:intersectionOf") (x' "x"), .member (x' "x") "ci"],
    .triples [t (x' "c") (k "rdfs:subClassOf") (x' "ci")]⟩,
  ⟨"scm-uni", 9, [T' (x' "c") (k "owl:unionOf") (x' "x"), .member (x' "x") "ci"],
    .triples [t (x' "ci") (k "rdfs:subClassOf") (x' "c")]⟩]
end Tables

/-- 4.3: "Let R be the OWL 2 RL/RDF rules as defined above": Tables 4-9. -/
def rlRules : List Rule := table4 ++ table5 ++ table6 ++ table7 ++ table8 ++ table9

/-- The table sizes, as counted in the Recommendation: 9, 20, 19, 5, 5, 20 (78 rules). -/
theorem rlRules_counts :
    table4.length = 9 ∧ table5.length = 20 ∧ table6.length = 19 ∧ table7.length = 5 ∧
    table8.length = 5 ∧ table9.length = 20 ∧ rlRules.length = 78 := by decide

/-- "Each rule is given a short unique name." -/
theorem rlRules_names_unique : (rlRules.map Rule.name).Nodup := by decide

/-- A model of R (Herbrand reading of "standard first-order semantics", see coverage file):
an interpretation of the predicate T in which every rule holds. -/
def RLModel (D : DatatypeMap) (R : List Rule) (T : Triple → Prop) : Prop :=
  ∀ r ∈ R, r.holds D T

/-- FO(G) ∪ R entails FO(G'): every model of R containing G contains G'. (Blank nodes of G are
treated as constants, i.e. Skolemized; G' is assumed to be ground, as in Theorem PR1.) -/
def FOEntails (D : DatatypeMap) (R : List Rule) (G G' : List Triple) : Prop :=
  ∀ T : Triple → Prop, RLModel D R T → (∀ t ∈ G, T t) → ∀ t ∈ G', T t

/-- FO(G) ∪ R is inconsistent: no model of R contains G ("false" is derivable). -/
def FOInconsistent (D : DatatypeMap) (R : List Rule) (G : List Triple) : Prop :=
  ¬ ∃ T : Triple → Prop, RLModel D R T ∧ ∀ t ∈ G, T t

/-! ## Monotonicity of the body semantics -/

theorem IsList.mono {T T' : Triple → Prop} (hT : ∀ t, T t → T' t) :
    ∀ (h : Term) (l : List Term), IsList T h l → IsList T' h l
  | _, [], hl => hl
  | _, [_], hl => ⟨hT _ hl.1, hT _ hl.2⟩
  | _, _ :: _ :: _, hl => by
      obtain ⟨h1, z, hz, hr⟩ := hl
      exact ⟨hT _ h1, z, hT _ hz, IsList.mono hT _ _ hr⟩

theorem Path.mono {T T' : Triple → Prop} (hT : ∀ t, T t → T' t) :
    ∀ (u : Term) (l : List Term) (v : Term), Path T u l v → Path T' u l v
  | _, [], _, hp => hp
  | _, _ :: _, _, hp => by
      obtain ⟨w, hw, hr⟩ := hp
      exact ⟨w, hT _ hw, Path.mono hT _ _ _ hr⟩

/-- Every body item is monotone in T (all items are positive). -/
theorem Item.holds_mono (D : DatatypeMap) {T T' : Triple → Prop} (hT : ∀ t, T t → T' t)
    (σ : String → Term) : ∀ it : Item, it.holds D T σ → it.holds D T' σ
  | .tri _, h => by simp only [Item.holds] at h ⊢; exact hT _ h
  | .member _ _, ⟨l, hl, hm⟩ => ⟨l, IsList.mono hT _ _ hl, hm⟩
  | .pair _ _ _, ⟨l, hl, hm⟩ => ⟨l, IsList.mono hT _ _ hl, hm⟩
  | .all _ _ _ _, ⟨l, hl, hm⟩ =>
      ⟨l, IsList.mono hT _ _ hl, fun c hc => by
        obtain ⟨w, hw⟩ := hm c hc
        exact ⟨w, fun a ha => hT _ (hw a ha)⟩⟩
  | .chain _ _ _, ⟨l, hl, hp⟩ => ⟨l, IsList.mono hT _ _ hl, Path.mono hT _ _ _ hp⟩
  | .guard _, h => h

end Owl2Verify.SemWeb.Full.OwlProfilesFull
