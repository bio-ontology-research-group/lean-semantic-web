/-
OWL 2 Profiles (Second Edition) -- complete Lean translation, part 7: completion pass
(December 2026).
* Annotations (axiom and ontology annotations, nested annotations), which the profile grammars
  take unchanged from "the general definitions from Section 13.1" of the Structural
  Specification (Appendix 6), and profile membership on annotated ontologies.
* The arity conditions of the Structural Specification on data ranges (Section 7, 8.4, 9.3.5,
  9.4), under which every data range of OWL 2 is unary.
* Section 4.3 "The set of rules ... is not minimal, as certain rules are implied by other ones":
  general (all-models) proofs for cax-eqc1/2 and prp-eqp1/2.
* Section 4.3 "OWL 2 RL/RDF rules include most, but not all of the entailment rules of RDFS":
  the RDFS rules of RDF Semantics (2004) 7.3 compared with the RL rules.
* A sample of the official OWL 2 test cases (profile annotations) checked against the profile
  predicates.
-/
import Owl2Verify.SemWeb.Full.OwlProfilesFull.ELGlobal
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Validation

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull

/-! ## Annotations (Structural Specification 3, 10.1; Profiles Appendix 6) -/

/-- Structural Specification 10.1: `Annotation := 'Annotation' '(' annotationAnnotations
AnnotationProperty AnnotationValue ')'`, `annotationAnnotations := { Annotation }`. -/
inductive Annotation where
  | mk (annotations : List Annotation) (ap : IRI) (v : AnnotationValue)

/-- An axiom with its `axiomAnnotations := { Annotation }` (Structural Specification 9, 10.1). -/
structure AnnotatedAxiom where
  annotations : List Annotation := []
  ax : Axiom

/-- Structural Specification 3.7: `Ontology := 'Ontology' '(' [ ontologyIRI [ versionIRI ] ]
directlyImportsDocuments ontologyAnnotations axioms ')'`, with `ontologyAnnotations :=
{ Annotation }`. -/
structure AnnotatedOntology where
  iri : Option IRI := none
  versionIRI : Option IRI := none
  imports : List IRI := []
  annotations : List Annotation := []
  axioms : List AnnotatedAxiom

/-- Forget all annotations. -/
def AnnotatedOntology.strip (O : AnnotatedOntology) : Ontology :=
  { iri := O.iri, versionIRI := O.versionIRI, imports := O.imports,
    axioms := O.axioms.map AnnotatedAxiom.ax }

/-- Appendix 6.1: the EL grammar uses `axiomAnnotations` and `ontologyAnnotations` from Section
13.1 of the Structural Specification unchanged, so annotations never decide EL membership (and
annotation values may be anonymous individuals or literals of any datatype: Observations O3,
O15). -/
def inELA (S11 : Ontology → Bool) (O : AnnotatedOntology) : Bool := inEL S11 O.strip

/-- Appendix 6.2, as `inELA`. -/
def inQLA (S11 : Ontology → Bool) (O : AnnotatedOntology) : Bool := inQL S11 O.strip

/-- Appendix 6.3, as `inELA`. -/
def inRLA (S11 : Ontology → Bool) (O : AnnotatedOntology) : Bool := inRL S11 O.strip

/-- Replace the ontology annotations by `anns` and the annotations of each axiom `a` by `g a`. -/
def AnnotatedOntology.reannotate (O : AnnotatedOntology) (anns : List Annotation)
    (g : AnnotatedAxiom → List Annotation) : AnnotatedOntology :=
  { iri := O.iri, versionIRI := O.versionIRI, imports := O.imports, annotations := anns,
    axioms := O.axioms.map fun a => { annotations := g a, ax := a.ax } }

/-- Changing any annotation (of the ontology or of any axiom) never changes profile
membership. -/
theorem profiles_ignore_annotations (S11 : Ontology → Bool) (O : AnnotatedOntology)
    (anns : List Annotation) (g : AnnotatedAxiom → List Annotation) :
    inELA S11 (O.reannotate anns g) = inELA S11 O ∧ inQLA S11 (O.reannotate anns g) = inQLA S11 O ∧
      inRLA S11 (O.reannotate anns g) = inRLA S11 O := by
  simp [inELA, inQLA, inRLA, AnnotatedOntology.strip, AnnotatedOntology.reannotate,
    List.map_map, Function.comp_def]

/-! ## Arity of data ranges (Structural Specification 7, 8.4, 8.5, 9.3.5, 9.4) -/

mutual
/-- `hasArity r n`: the data range r has arity n. 7: "All datatypes have arity one"; 7.1/7.2:
"All data ranges DR[i] MUST be of the same arity, and the resulting data range is of that arity
as well" (with at least two operands: `DataRange DataRange { DataRange }`); 7.3: complement has
"the arity equal to the arity of DR"; 7.4: DataOneOf "has arity one"; 7.5: a datatype
restriction "is unary". -/
def DataRange.hasArity : DataRange → Nat → Bool
  | .datatype _, n => n == 1
  | .dataIntersectionOf rs, n => 2 ≤ rs.length && DataRange.hasArities rs n
  | .dataUnionOf rs, n => 2 ≤ rs.length && DataRange.hasArities rs n
  | .dataComplementOf r, n => DataRange.hasArity r n
  | .dataOneOf _, n => n == 1
  | .datatypeRestriction _ _, n => n == 1
/-- All data ranges of the list have arity n. -/
def DataRange.hasArities : List DataRange → Nat → Bool
  | [], _ => true
  | r :: rs, n => DataRange.hasArity r n && DataRange.hasArities rs n
end

mutual
/-- Structural Specification 7: "All datatypes have arity one" and no constructor builds a data
range of higher arity, so every data range has arity at most one. -/
theorem DataRange.hasArity_one : ∀ (r : DataRange) (n : Nat), DataRange.hasArity r n = true → n = 1
  | .datatype _, n, h => by simpa [DataRange.hasArity] using h
  | .dataIntersectionOf rs, n, h => by
      simp only [DataRange.hasArity, Bool.and_eq_true, decide_eq_true_eq] at h
      exact DataRange.hasArities_one rs n (by omega) h.2
  | .dataUnionOf rs, n, h => by
      simp only [DataRange.hasArity, Bool.and_eq_true, decide_eq_true_eq] at h
      exact DataRange.hasArities_one rs n (by omega) h.2
  | .dataComplementOf r, n, h => DataRange.hasArity_one r n h
  | .dataOneOf _, n, h => by simpa [DataRange.hasArity] using h
  | .datatypeRestriction _ _, n, h => by simpa [DataRange.hasArity] using h
/-- List version. -/
theorem DataRange.hasArities_one : ∀ (rs : List DataRange) (n : Nat), 1 ≤ rs.length →
    DataRange.hasArities rs n = true → n = 1
  | [], _, h, _ => by simp at h
  | r :: _, n, _, h => by
      simp only [DataRange.hasArities, Bool.and_eq_true] at h
      exact DataRange.hasArity_one r n h.1
end

/-- An optional data range of cardinality restrictions must be unary (8.5: "a unary data range
DR"). -/
def DataRange.unaryO : Option DataRange → Bool
  | none => true
  | some r => r.hasArity 1

mutual
/-- The arity conditions inside a class expression: 8.4.1/8.4.2 "a data range DR whose arity
MUST be n" for DataSomeValuesFrom / DataAllValuesFrom with n data properties; 8.5 unary data
ranges in data cardinality restrictions. -/
def ClassExpression.arityOK : ClassExpression → Bool
  | .class _ => true
  | .objectIntersectionOf cs => ClassExpression.aritiesOK cs
  | .objectUnionOf cs => ClassExpression.aritiesOK cs
  | .objectComplementOf c => ClassExpression.arityOK c
  | .objectOneOf _ => true
  | .objectSomeValuesFrom _ c => ClassExpression.arityOK c
  | .objectAllValuesFrom _ c => ClassExpression.arityOK c
  | .objectHasValue _ _ => true
  | .objectHasSelf _ => true
  | .objectMinCardinality _ _ c => ClassExpression.arityOKo c
  | .objectMaxCardinality _ _ c => ClassExpression.arityOKo c
  | .objectExactCardinality _ _ c => ClassExpression.arityOKo c
  | .dataSomeValuesFrom ps r => 1 ≤ ps.length && r.hasArity ps.length
  | .dataAllValuesFrom ps r => 1 ≤ ps.length && r.hasArity ps.length
  | .dataHasValue _ _ => true
  | .dataMinCardinality _ _ r => DataRange.unaryO r
  | .dataMaxCardinality _ _ r => DataRange.unaryO r
  | .dataExactCardinality _ _ r => DataRange.unaryO r
/-- List version. -/
def ClassExpression.aritiesOK : List ClassExpression → Bool
  | [] => true
  | c :: cs => ClassExpression.arityOK c && ClassExpression.aritiesOK cs
/-- Optional version. -/
def ClassExpression.arityOKo : Option ClassExpression → Bool
  | none => true
  | some c => ClassExpression.arityOK c
end

/-- The arity conditions on an axiom: those of its class expressions, 9.3.5 "The arity of DR
MUST be one" (DataPropertyRange), 9.4 "the latter MUST be a unary data range"
(DatatypeDefinition). -/
def Axiom.arityOK : Axiom → Bool
  | .subClassOf a b => a.arityOK && b.arityOK
  | .equivalentClasses cs | .disjointClasses cs => ClassExpression.aritiesOK cs
  | .disjointUnion _ cs => ClassExpression.aritiesOK cs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c => c.arityOK
  | .dataPropertyRange _ r => r.hasArity 1
  | .datatypeDefinition _ r => r.hasArity 1
  | .hasKey c _ _ => c.arityOK
  | .classAssertion c _ => c.arityOK
  | _ => true

/-- Under the arity conditions, every DataSomeValuesFrom and DataAllValuesFrom has exactly one
data property ("All data ranges explicitly supported by this specification are unary"), so the
n-ary form of the EL and RL grammars and the unary form of the QL grammar coincide on OWL 2
ontologies (Observation O5). -/
theorem dataQuantifier_one_property (ps : List DataPropertyExpression) (r : DataRange) :
    (ClassExpression.arityOK (.dataSomeValuesFrom ps r) = true → ps.length = 1) ∧
    (ClassExpression.arityOK (.dataAllValuesFrom ps r) = true → ps.length = 1) := by
  simp only [ClassExpression.arityOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => DataRange.hasArity_one r _ h.2, fun h => DataRange.hasArity_one r _ h.2⟩

/-- Checks: the EL predicate alone accepts a two-property DataSomeValuesFrom (the EL appendix
keeps the n-ary production), the arity condition of the Structural Specification rejects it. -/
theorem arity_examples :
    elCE (.dataSomeValuesFrom [":d", ":e"] (.datatype "xsd:integer")) = true ∧
    ClassExpression.arityOK (.dataSomeValuesFrom [":d", ":e"] (.datatype "xsd:integer")) = false ∧
    ClassExpression.arityOK (.dataSomeValuesFrom [":d"]
      (.dataIntersectionOf [.datatype "xsd:integer", .dataOneOf [Literal.plain "x"]])) = true ∧
    Axiom.arityOK (.dataPropertyRange ":d" (.dataComplementOf (.datatype "xsd:string"))) = true :=
  by decide

/-! ## Section 4.3: "certain rules are implied by other ones" (all models) -/

/-- Helper: the first item of a body holds. -/
private theorem body_head {D : DatatypeMap} {T : Triple → Prop} {σ : String → Term}
    {it : Item} {its : List Item} (h : ∀ i ∈ it :: its, i.holds D T σ) : it.holds D T σ :=
  h it (List.mem_cons_self ..)

/-- Helper: the second item of a body holds. -/
private theorem body_second {D : DatatypeMap} {T : Triple → Prop} {σ : String → Term}
    {it it' : Item} {its : List Item} (h : ∀ i ∈ it :: it' :: its, i.holds D T σ) :
    it'.holds D T σ :=
  h it' (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- scm-eqc1 together with cax-sco implies cax-eqc1 and cax-eqc2 in every interpretation of T:
an instance of 4.3 "certain rules are implied by other ones". -/
theorem cax_eqc_implied (D : DatatypeMap) (T : Triple → Prop)
    (hscm : (table9[2]'(by decide)).holds D T) (hsco : (table7[0]'(by decide)).holds D T) :
    (table7[1]'(by decide)).holds D T ∧ (table7[2]'(by decide)).holds D T := by
  constructor
  · intro σ hb
    have he : T (σ "c1", .iri "owl:equivalentClass", σ "c2") := body_head hb
    have hx : T (σ "x", .iri "rdf:type", σ "c1") := body_second hb
    have hs : T (σ "c1", .iri "rdfs:subClassOf", σ "c2") :=
      hscm σ (fun i hi => by
        rcases List.mem_singleton.mp hi with rfl; exact he) _ (List.mem_cons_self ..)
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact hsco σ (fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hs
      · rcases List.mem_singleton.mp hi with rfl; exact hx) _ (List.mem_cons_self ..)
  · intro σ hb
    have he : T (σ "c1", .iri "owl:equivalentClass", σ "c2") := body_head hb
    have hx : T (σ "x", .iri "rdf:type", σ "c2") := body_second hb
    have hs : T (σ "c2", .iri "rdfs:subClassOf", σ "c1") :=
      hscm σ (fun i hi => by
        rcases List.mem_singleton.mp hi with rfl; exact he) _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    -- cax-sco with c1 := σ c2, c2 := σ c1, x := σ x
    let τ : String → Term := fun v => if v = "c1" then σ "c2" else if v = "c2" then σ "c1" else σ v
    have := hsco τ (fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hs
      · rcases List.mem_singleton.mp hi with rfl; exact hx) _ (List.mem_cons_self ..)
    exact this

/-- scm-eqp1 together with prp-spo1 implies prp-eqp1 and prp-eqp2 in every interpretation of T. -/
theorem prp_eqp_implied (D : DatatypeMap) (T : Triple → Prop)
    (hscm : (table9[7]'(by decide)).holds D T) (hspo : (table5[9]'(by decide)).holds D T) :
    (table5[11]'(by decide)).holds D T ∧ (table5[12]'(by decide)).holds D T := by
  constructor
  · intro σ hb
    have he : T (σ "p1", .iri "owl:equivalentProperty", σ "p2") := body_head hb
    have hx : T (σ "x", σ "p1", σ "y") := body_second hb
    have hs : T (σ "p1", .iri "rdfs:subPropertyOf", σ "p2") :=
      hscm σ (fun i hi => by
        rcases List.mem_singleton.mp hi with rfl; exact he) _ (List.mem_cons_self ..)
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    exact hspo σ (fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hs
      · rcases List.mem_singleton.mp hi with rfl; exact hx) _ (List.mem_cons_self ..)
  · intro σ hb
    have he : T (σ "p1", .iri "owl:equivalentProperty", σ "p2") := body_head hb
    have hx : T (σ "x", σ "p2", σ "y") := body_second hb
    have hs : T (σ "p2", .iri "rdfs:subPropertyOf", σ "p1") :=
      hscm σ (fun i hi => by
        rcases List.mem_singleton.mp hi with rfl; exact he) _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    let τ : String → Term := fun v => if v = "p1" then σ "p2" else if v = "p2" then σ "p1" else σ v
    exact hspo τ (fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hs
      · rcases List.mem_singleton.mp hi with rfl; exact hx) _ (List.mem_cons_self ..)

/-- The rules used above are the ones named in the tables. -/
theorem implied_rule_names :
    (table9[2]'(by decide)).name = "scm-eqc1" ∧ (table7[0]'(by decide)).name = "cax-sco" ∧
    (table7[1]'(by decide)).name = "cax-eqc1" ∧ (table7[2]'(by decide)).name = "cax-eqc2" ∧
    (table9[7]'(by decide)).name = "scm-eqp1" ∧ (table5[9]'(by decide)).name = "prp-spo1" ∧
    (table5[11]'(by decide)).name = "prp-eqp1" ∧ (table5[12]'(by decide)).name = "prp-eqp2" :=
  by decide

/-! ## Section 4.3: "OWL 2 RL/RDF rules include most, but not all of the entailment rules of
RDFS [RDF Semantics]"

The RDFS entailment rules of RDF Semantics (W3C Recommendation 10 February 2004, Section 7.3,
the version the Profiles document cites), transcribed in the rule language of `Rules.lean`
(table number 0). rdfs1's blank node "allocated to lll by rule lg" is written as a fresh head
variable `nnn`; that rule is used here only for the vocabulary it mentions. -/

section RDFS
/-- Variable. -/
private abbrev v (s : String) : PT := .var s
/-- Constant. -/
private abbrev c (s : String) : PT := .const (.iri s)
/-- Atom. -/
private abbrev at' (s p o : PT) : Item := .tri ⟨s, p, o⟩

/-- RDF Semantics (2004) 7.3, "RDFS entailment rules", all 14 rows. -/
def rdfsRules : List Rule := [
  ⟨"rdfs1", 0, [at' (v "uuu") (v "aaa") (v "lll")],
    .triples [⟨v "nnn", c "rdf:type", c "rdfs:Literal"⟩]⟩,
  ⟨"rdfs2", 0, [at' (v "aaa") (c "rdfs:domain") (v "xxx"), at' (v "uuu") (v "aaa") (v "yyy")],
    .triples [⟨v "uuu", c "rdf:type", v "xxx"⟩]⟩,
  ⟨"rdfs3", 0, [at' (v "aaa") (c "rdfs:range") (v "xxx"), at' (v "uuu") (v "aaa") (v "vvv")],
    .triples [⟨v "vvv", c "rdf:type", v "xxx"⟩]⟩,
  ⟨"rdfs4a", 0, [at' (v "uuu") (v "aaa") (v "xxx")],
    .triples [⟨v "uuu", c "rdf:type", c "rdfs:Resource"⟩]⟩,
  ⟨"rdfs4b", 0, [at' (v "uuu") (v "aaa") (v "vvv")],
    .triples [⟨v "vvv", c "rdf:type", c "rdfs:Resource"⟩]⟩,
  ⟨"rdfs5", 0, [at' (v "uuu") (c "rdfs:subPropertyOf") (v "vvv"),
      at' (v "vvv") (c "rdfs:subPropertyOf") (v "xxx")],
    .triples [⟨v "uuu", c "rdfs:subPropertyOf", v "xxx"⟩]⟩,
  ⟨"rdfs6", 0, [at' (v "uuu") (c "rdf:type") (c "rdf:Property")],
    .triples [⟨v "uuu", c "rdfs:subPropertyOf", v "uuu"⟩]⟩,
  ⟨"rdfs7", 0, [at' (v "aaa") (c "rdfs:subPropertyOf") (v "bbb"),
      at' (v "uuu") (v "aaa") (v "yyy")], .triples [⟨v "uuu", v "bbb", v "yyy"⟩]⟩,
  ⟨"rdfs8", 0, [at' (v "uuu") (c "rdf:type") (c "rdfs:Class")],
    .triples [⟨v "uuu", c "rdfs:subClassOf", c "rdfs:Resource"⟩]⟩,
  ⟨"rdfs9", 0, [at' (v "uuu") (c "rdfs:subClassOf") (v "xxx"),
      at' (v "vvv") (c "rdf:type") (v "uuu")], .triples [⟨v "vvv", c "rdf:type", v "xxx"⟩]⟩,
  ⟨"rdfs10", 0, [at' (v "uuu") (c "rdf:type") (c "rdfs:Class")],
    .triples [⟨v "uuu", c "rdfs:subClassOf", v "uuu"⟩]⟩,
  ⟨"rdfs11", 0, [at' (v "uuu") (c "rdfs:subClassOf") (v "vvv"),
      at' (v "vvv") (c "rdfs:subClassOf") (v "xxx")],
    .triples [⟨v "uuu", c "rdfs:subClassOf", v "xxx"⟩]⟩,
  ⟨"rdfs12", 0, [at' (v "uuu") (c "rdf:type") (c "rdfs:ContainerMembershipProperty")],
    .triples [⟨v "uuu", c "rdfs:subPropertyOf", c "rdfs:member"⟩]⟩,
  ⟨"rdfs13", 0, [at' (v "uuu") (c "rdf:type") (c "rdfs:Datatype")],
    .triples [⟨v "uuu", c "rdfs:subClassOf", c "rdfs:Literal"⟩]⟩]
end RDFS

/-- Rename the variables of a pattern term by an association list. -/
def PT.ren (m : List (String × String)) : PT → PT
  | .var x => .var ((m.lookup x).getD x)
  | .const t => .const t

/-- Rename a triple pattern. -/
def Pat.ren (m : List (String × String)) (a : Pat) : Pat := ⟨a.s.ren m, a.p.ren m, a.o.ren m⟩

/-- Rename an atom item (other items are not used by the RDFS rules and are left unchanged). -/
def Item.ren (m : List (String × String)) : Item → Item
  | .tri a => .tri (a.ren m)
  | it => it

/-- Rename a head. -/
def Head.ren (m : List (String × String)) : Head → Head
  | .triples ts => .triples (ts.map (Pat.ren m))
  | .falsum => .falsum

/-- Same body and head after renaming the variables of the first rule. -/
def Rule.sameUpTo (m : List (String × String)) (r s : Rule) : Bool :=
  r.body.map (Item.ren m) == s.body && r.head.ren m == s.head

/-- The RL rules with the given name (as a list, for decidable lookups). -/
def rlRule (n : String) : List Rule := rlRules.filter (·.name == n)

/-- 4.3 "include most ... of the entailment rules of RDFS": rdfs2, rdfs3, rdfs5, rdfs7, rdfs9 and
rdfs11 are, up to the names of the variables, the RL rules prp-dom, prp-rng, scm-spo, prp-spo1,
cax-sco and scm-sco. -/
theorem rdfs_rules_in_RL :
    let chk (i : Nat) (n : String) (m : List (String × String)) : Bool :=
      ((rdfsRules[i]?).toList.all fun r => (rlRule n).any fun s => Rule.sameUpTo m r s)
    chk 1 "prp-dom" [("aaa", "p"), ("xxx", "c"), ("uuu", "x"), ("yyy", "y")] = true ∧
    chk 2 "prp-rng" [("aaa", "p"), ("xxx", "c"), ("uuu", "x"), ("vvv", "y")] = true ∧
    chk 5 "scm-spo" [("uuu", "p1"), ("vvv", "p2"), ("xxx", "p3")] = true ∧
    chk 7 "prp-spo1" [("aaa", "p1"), ("bbb", "p2"), ("uuu", "x"), ("yyy", "y")] = true ∧
    chk 9 "cax-sco" [("uuu", "c1"), ("xxx", "c2"), ("vvv", "x")] = true ∧
    chk 11 "scm-sco" [("uuu", "c1"), ("vvv", "c2"), ("xxx", "c3")] = true := by
  decide +kernel

/-- 4.3 "... but not all": the other eight RDFS rules (rdfs1, rdfs4a, rdfs4b, rdfs6, rdfs8,
rdfs10, rdfs12, rdfs13) each mention rdfs:Literal, rdfs:Resource, rdf:Property, rdfs:Class or
rdfs:member, and no rule of Tables 4-9 mentions any of these terms; so none of the eight is a
rule of R up to renaming. -/
theorem rdfs_rules_not_in_RL :
    let voc : List Term := [.iri "rdfs:Literal", .iri "rdfs:Resource", .iri "rdf:Property",
      .iri "rdfs:Class", .iri "rdfs:member"]
    (rlRules.all fun r => r.consts.all fun t => !voc.contains t) = true ∧
    ([0, 3, 4, 6, 8, 10, 12, 13].all fun i =>
      (rdfsRules[i]?).toList.all fun r => r.consts.any voc.contains) = true := by
  decide +kernel

/-! ## A sample of the official OWL 2 test cases (profile identification)

Transcribed by hand from the functional-syntax premise ontologies of the OWL 2 test case
export https://www.w3.org/2009/11/owl-test/all.rdf (fetched 11 Dec 2026). The export carries only
positive `test:profile` assertions; a missing profile is not a negative statement. Expected
values: `true` where the test case asserts the profile; otherwise the value the Profiles text
gives (section in the comment). Section 11 is the trivial parameter `noS11` (each ontology is
small enough to meet Section 11 by inspection). -/

namespace TestSuite
open Validation

/-- New-Feature-SelfRestriction-001 (approved; profile EL). -/
def selfRestriction001 : Ontology := ont [.declaration (.objectProperty ":likes"),
  .classAssertion (.objectHasSelf (P ":likes")) (I ":Peter")]

/-- New-Feature-ReflexiveProperty-001 (approved; profiles EL, QL, RL). -/
def reflexiveProperty001 : Ontology := ont [.declaration (.objectProperty ":knows"),
  .declaration (.namedIndividual ":Peter"), .reflexiveObjectProperty (P ":knows")]

/-- DisjointClasses-001 (approved; profile RL). -/
def disjointClasses001 : Ontology := ont [.declaration (.class ":Boy"),
  .declaration (.class ":Girl"), .disjointClasses [C ":Boy", C ":Girl"],
  .classAssertion (C ":Boy") (I ":Stewie")]

/-- New-Feature-IrreflexiveProperty-001 (approved; profile RL). -/
def irreflexiveProperty001 : Ontology := ont [.declaration (.objectProperty ":marriedTo"),
  .irreflexiveObjectProperty (P ":marriedTo"),
  .objectPropertyAssertion (P ":marriedTo") (I ":Peter") (I ":Peter")]

/-- New-Feature-BottomObjectProperty-001 (approved; profile EL). -/
def bottomObjectProperty001 : Ontology := ont [
  .classAssertion (.objectSomeValuesFrom (P "owl:bottomObjectProperty") (C "owl:Thing")) (I ":i")]

/-- New-Feature-BottomDataProperty-001 (approved; profile EL). -/
def bottomDataProperty001 : Ontology := ont [
  .classAssertion (.dataSomeValuesFrom ["owl:bottomDataProperty"] (.datatype "rdfs:Literal"))
    (I ":i")]

/-- New-Feature-TopObjectProperty-001 (approved; no profile). -/
def topObjectProperty001 : Ontology := ont [
  .classAssertion (.objectComplementOf
    (.objectSomeValuesFrom (P "owl:topObjectProperty") (C "owl:Thing"))) (I ":i")]

/-- The same with an ordinary property in place of owl:topObjectProperty (not a test case). -/
def topObjectProperty001Ordinary : Ontology := ont [
  .classAssertion (.objectComplementOf
    (.objectSomeValuesFrom (P ":p") (C "owl:Thing"))) (I ":i")]

/-- New-Feature-AsymmetricProperty-001 (approved; profiles QL, RL). -/
def asymmetricProperty001 : Ontology := ont [.declaration (.objectProperty ":parentOf"),
  .asymmetricObjectProperty (P ":parentOf"),
  .objectPropertyAssertion (P ":parentOf") (I ":Peter") (I ":Stewie"),
  .objectPropertyAssertion (P ":parentOf") (I ":Stewie") (I ":Peter")]

/-- New-Feature-DisjointObjectProperties-001 (approved; profiles QL, RL). -/
def disjointObjectProperties001 : Ontology := ont [.declaration (.objectProperty ":hasFather"),
  .declaration (.objectProperty ":hasMother"),
  .disjointObjectProperties [P ":hasFather", P ":hasMother"],
  .objectPropertyAssertion (P ":hasFather") (I ":Stewie") (I ":Peter"),
  .objectPropertyAssertion (P ":hasMother") (I ":Stewie") (I ":Lois")]

/-- New-Feature-DisjointDataProperties-001 (approved; profiles QL, RL). -/
def disjointDataProperties001 : Ontology := ont [.declaration (.dataProperty ":hasName"),
  .declaration (.dataProperty ":hasAddress"), .disjointDataProperties [":hasName", ":hasAddress"],
  .dataPropertyAssertion ":hasName" (I ":Peter") (Literal.plain "Peter Griffin"),
  .dataPropertyAssertion ":hasAddress" (I ":Peter") (Literal.plain "Peter Griffin")]

/-- New-Feature-Keys-001 (approved; profile EL). -/
def keys001 : Ontology := ont [.declaration (.dataProperty ":hasSSN"),
  .hasKey (C "owl:Thing") [] [":hasSSN"],
  .dataPropertyAssertion ":hasSSN" (I ":Peter") (Literal.plain "123-45-6789"),
  .dataPropertyAssertion ":hasSSN" (I ":Peter_Griffin") (Literal.plain "123-45-6789")]

/-- New-Feature-Keys-005 (approved; profiles EL, RL). -/
def keys005 : Ontology := ont [.declaration (.class ":GriffinFamilyMember"),
  .declaration (.dataProperty ":hasName"), .hasKey (C ":GriffinFamilyMember") [] [":hasName"],
  .dataPropertyAssertion ":hasName" (I ":Peter") (Literal.plain "Peter"),
  .dataPropertyAssertion ":hasName" (I ":Peter") (Literal.plain "Kichwa-Tembo"),
  .classAssertion (C ":GriffinFamilyMember") (I ":Peter")]

/-- New-Feature-NegativeObjectPropertyAssertion-001 (approved; profiles EL, RL). -/
def negativeObjectPropertyAssertion001 : Ontology := ont [
  .declaration (.objectProperty ":hasSon"),
  .negativeObjectPropertyAssertion (P ":hasSon") (I ":Peter") (I ":Meg"),
  .objectPropertyAssertion (P ":hasSon") (I ":Peter") (I ":Meg")]

/-- New-Feature-ObjectPropertyChain-001 (approved; profiles EL, RL). -/
def objectPropertyChain001 : Ontology := ont [.declaration (.objectProperty ":hasMother"),
  .declaration (.objectProperty ":hasSister"), .declaration (.objectProperty ":hasAunt"),
  .subObjectPropertyOf (.chain [P ":hasMother", P ":hasSister"]) (P ":hasAunt"),
  .objectPropertyAssertion (P ":hasMother") (I ":Stewie") (I ":Lois"),
  .objectPropertyAssertion (P ":hasSister") (I ":Lois") (I ":Carol")]

/-- New-Feature-ObjectQCR-002 (approved; profile RL). -/
def objectQCR002 : Ontology := ont [.declaration (.objectProperty ":fatherOf"),
  .declaration (.class ":Woman"),
  .objectPropertyAssertion (P ":fatherOf") (I ":Peter") (I ":Stewie"),
  .objectPropertyAssertion (P ":fatherOf") (I ":Peter") (I ":Meg"),
  .classAssertion (C ":Woman") (I ":Meg"),
  .classAssertion (.objectMaxCardinality 1 (P ":fatherOf") (some (C ":Woman"))) (I ":Peter"),
  .differentIndividuals [I ":Stewie", I ":Meg"]]

/-- functionality-clash (approved; profile RL). -/
def functionalityClash : Ontology := ont [.declaration (.namedIndividual ":a"),
  .declaration (.dataProperty ":hasAge"), .functionalDataProperty ":hasAge",
  .classAssertion (.dataHasValue ":hasAge" (Literal.typed "18" "xsd:integer")) (I ":a"),
  .classAssertion (.dataHasValue ":hasAge" (Literal.typed "19" "xsd:integer")) (I ":a")]

/-- string-integer-clash (approved; profiles EL, RL). -/
def stringIntegerClash : Ontology := ont [.declaration (.namedIndividual ":a"),
  .declaration (.dataProperty ":hasAge"), .dataPropertyRange ":hasAge" (.datatype "xsd:integer"),
  .classAssertion (.dataHasValue ":hasAge" (Literal.typed "aString" "xsd:string")) (I ":a")]

/-- "Plus and Minus Zero are Distinct" (approved; profiles EL, RL). -/
def plusMinusZero : Ontology := ont [.declaration (.namedIndividual ":Meg"),
  .declaration (.dataProperty ":numberOfChildren"),
  .dataPropertyAssertion ":numberOfChildren" (I ":Meg") (Literal.typed "+0.0" "xsd:float"),
  .dataPropertyAssertion ":numberOfChildren" (I ":Meg") (Literal.typed "-0.0" "xsd:float"),
  .functionalDataProperty ":numberOfChildren"]

/-- New-Feature-DisjointUnion-001 (approved; no profile). -/
def disjointUnion001 : Ontology := ont [.declaration (.class ":Child"),
  .declaration (.class ":Boy"), .declaration (.class ":Girl"),
  .disjointUnion ":Child" [C ":Boy", C ":Girl"], .classAssertion (C ":Child") (I ":Stewie"),
  .classAssertion (.objectComplementOf (C ":Girl")) (I ":Stewie")]

/-- New-Feature-Rational-001 (approved; no profile). -/
def rational001 : Ontology := ont [.declaration (.dataProperty ":dp"),
  .classAssertion (.dataAllValuesFrom [":dp"] (.datatype "owl:rational")) (I ":a"),
  .classAssertion (.dataMinCardinality 2 ":dp" none) (I ":a")]

/-- New-Feature-AnnotationAnnotations-001 (approved; profiles EL, QL, RL): an ontology
annotation that is itself annotated. -/
def annotationAnnotations001 : AnnotatedOntology :=
  { iri := some "http://example.org/",
    annotations := [.mk [.mk [] ":author" (.lit (Literal.plain "Mike Smith"))] "rdfs:label"
      (.lit (Literal.plain "An example ontology"))],
    axioms := [{ ax := .declaration (.annotationProperty ":author") },
      { ax := .declaration (.namedIndividual ":i") }] }

/-- New-Feature-AxiomAnnotations-001 (approved; profiles EL, QL, RL). -/
def axiomAnnotations001 : AnnotatedOntology :=
  { axioms := [{ ax := .declaration (.class ":Child") }, { ax := .declaration (.class ":Person") },
      { annotations := [.mk [] "rdfs:comment" (.lit (Literal.plain "Children are people."))],
        ax := .subClassOf (C ":Child") (C ":Person") }] }

/-- Membership in (EL, QL, RL). -/
def prof (O : Ontology) : Bool × Bool × Bool := (inEL noS11 O, inQL noS11 O, inRL noS11 O)

/-- The test cases on which the test suite's positive profile assertions and the Profiles text
agree. Negative values: SelfRestriction-001 (QL: 3.2.5 class assertions only on classes; RL:
ObjectHasSelf not in Table 2), DisjointClasses-001 (none: EL and QL also accept it, 2.2.5 and
3.2.5), IrreflexiveProperty-001 (EL: 2.1; QL: grammar 3.2.5, Observation O4),
BottomObjectProperty-001 and BottomDataProperty-001 (existential in a class assertion: 3.2.5,
Table 2), TopObjectProperty-001 (EL: no complement; QL: class assertions only on classes; RL:
4.2.1 excludes owl:topObjectProperty -- with an ordinary property it would be RL),
AsymmetricProperty-001 and DisjointObject/DataProperties-001 (2.1), Keys-001 (RL: owl:Thing is no
subClassExpression, 4.2.3), NegativeObjectPropertyAssertion-001 (QL: 3.1), ObjectPropertyChain-001
(QL: 3.1), ObjectQCR-002 (EL, QL: cardinality, 2.1, 3.1), functionality-clash (asserted RL
only; EL = true because 2.1 lists FunctionalDataProperty and DataHasValue as EL features, QL =
false because 3.1 excludes FunctionalDataProperty),
string-integer-clash (QL: class assertion on a non-class), DisjointUnion-001, Rational-001
(DisjointUnion and DataAllValuesFrom/DataMinCardinality are in no profile; owl:rational is
forbidden in RL). -/
theorem test_suite_sample :
    prof selfRestriction001 = (true, false, false) ∧
    prof disjointClasses001 = (true, true, true) ∧
    prof irreflexiveProperty001 = (false, false, true) ∧
    prof bottomObjectProperty001 = (true, false, false) ∧
    prof bottomDataProperty001 = (true, false, false) ∧
    prof topObjectProperty001 = (false, false, false) ∧
    prof topObjectProperty001Ordinary = (false, false, true) ∧
    prof asymmetricProperty001 = (false, true, true) ∧
    prof disjointObjectProperties001 = (false, true, true) ∧
    prof disjointDataProperties001 = (false, true, true) ∧
    prof keys001 = (true, false, false) ∧
    prof keys005 = (true, false, true) ∧
    prof negativeObjectPropertyAssertion001 = (true, false, true) ∧
    prof objectPropertyChain001 = (true, false, true) ∧
    prof objectQCR002 = (false, false, true) ∧
    prof functionalityClash = (true, false, true) ∧
    prof stringIntegerClash = (true, false, true) ∧
    prof disjointUnion001 = (false, false, false) ∧
    prof rational001 = (false, false, false) := by
  decide

/-- The two annotation test cases: in all three profiles, as the test suite asserts. -/
theorem test_suite_annotations :
    (inELA noS11 annotationAnnotations001, inQLA noS11 annotationAnnotations001,
      inRLA noS11 annotationAnnotations001) = (true, true, true) ∧
    (inELA noS11 axiomAnnotations001, inQLA noS11 axiomAnnotations001,
      inRLA noS11 axiomAnnotations001) = (true, true, true) := by
  decide

/-- Observation O18: the test suite asserts that New-Feature-ReflexiveProperty-001 is in
OWL 2 RL, but Profiles 4.1 and 4.2.5 exclude ReflexiveObjectProperty from RL; the translation
follows the Profiles text (EL and QL agree with the test suite). -/
theorem testsuite_reflexive_rl_disagreement :
    prof reflexiveProperty001 = (true, true, false) := by decide

/-- Observation O19: the test suite asserts that "Plus and Minus Zero are Distinct" is in OWL 2 EL,
but it uses xsd:float, which 2.2.1 says "MUST NOT be used in OWL 2 EL"; the translation follows the
Profiles text (RL agrees with the test suite). -/
theorem testsuite_float_el_disagreement :
    prof plusMinusZero = (false, false, true) := by decide

end TestSuite

end Owl2Verify.SemWeb.Full.OwlProfilesFull
