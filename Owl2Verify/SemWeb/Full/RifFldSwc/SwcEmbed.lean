import Owl2Verify.SemWeb.Full.RifFldSwc.Swc

/-!
# RIF RDF and OWL Compatibility, Appendix 9 (Embeddings): completion

Continues `Swc.lean` with the parts of the informative Appendix 9 of
<https://www.w3.org/TR/rif-rdf-owl/> that need more than the earlier file had:

* §9.1.4 / §9.1.5: the RDF and RDFS axiomatic triples (transcribed from RDF Semantics,
  W3C Recommendation 10 February 2004, §3.1 and §4.1, saved as `src/rdf-mt.html`), the
  "finite-axiomatic triples" of a combination, and RRDF / RRDFS built from them;
* the theorems of §9.1.3–§9.1.5 and §9.2 stated as `Prop`s (not proved);
* §9.2.1 the DL-document embedding on documents and dl-entailment;
* §9.2.2.1 the OWL 2 RL normalisation `trN` (Table "Normalization of OWL 2 RL
  ontologies", rows 1–34) on a functional-syntax datatype for the constructs the table
  mentions;
* §9.2.2.2 the embedding `trO` (Table "Embedding Normalized OWL 2 RL", rows 1–27 with
  3a, 4a, 5a) and the Normalized Combination Embedding Lemma and the two theorems;
* §4.1.2 the list of datatypes of the OWL 2 datatype map (OWL 2 Structural
  Specification, Second Edition, §4, saved as `src/owl2-syntax.html`).

Where a table row has an evident typo, `Reading.printed` follows the text and
`Reading.repaired` the evident intent (see the Observations of the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.RifFldSwc.Swc

open Fld

/-! ## §9.1.4–§9.1.5 Axiomatic triples (RDF Semantics §3.1, §4.1) -/

/-- An IRI-only triple `s p o`. -/
abbrev ITriple := String × String × String

def rdf (l : String) : String := rdfNS ++ l
def rdfs (l : String) : String := rdfsNS ++ l
/-- `rdf:_i` -/
def rdfMem (i : Nat) : String := rdfNS ++ "_" ++ toString i

/-- RDF Semantics §3.1 "RDF axiomatic triples", without the infinitely many
`rdf:_i rdf:type rdf:Property`. -/
def rdfAxiomaticBase : List ITriple :=
  [(rdf "type", rdf "type", rdf "Property"), (rdf "subject", rdf "type", rdf "Property"),
   (rdf "predicate", rdf "type", rdf "Property"), (rdf "object", rdf "type", rdf "Property"),
   (rdf "first", rdf "type", rdf "Property"), (rdf "rest", rdf "type", rdf "Property"),
   (rdf "value", rdf "type", rdf "Property"), (rdf "nil", rdf "type", rdf "List")]

/-- The container-membership family `rdf:_i rdf:type rdf:Property` (i ≥ 1). -/
def rdfAxiomaticMem (i : Nat) : ITriple := (rdfMem i, rdf "type", rdf "Property")

/-- RDF Semantics §3.1: `t` is an RDF axiomatic triple. -/
def IsRDFAxiomatic (t : ITriple) : Prop := t ∈ rdfAxiomaticBase ∨ ∃ i, 1 ≤ i ∧ t = rdfAxiomaticMem i

/-- RDF Semantics §4.1 "RDFS axiomatic triples", without the `rdf:_i` family. -/
def rdfsAxiomaticBase : List ITriple :=
  let dom := fun (p c : String) => (p, rdfs "domain", c)
  let rng := fun (p c : String) => (p, rdfs "range", c)
  [dom (rdf "type") (rdfs "Resource"), dom (rdfs "domain") (rdf "Property"),
   dom (rdfs "range") (rdf "Property"), dom (rdfs "subPropertyOf") (rdf "Property"),
   dom (rdfs "subClassOf") (rdfs "Class"), dom (rdf "subject") (rdf "Statement"),
   dom (rdf "predicate") (rdf "Statement"), dom (rdf "object") (rdf "Statement"),
   dom (rdfs "member") (rdfs "Resource"), dom (rdf "first") (rdf "List"),
   dom (rdf "rest") (rdf "List"), dom (rdfs "seeAlso") (rdfs "Resource"),
   dom (rdfs "isDefinedBy") (rdfs "Resource"), dom (rdfs "comment") (rdfs "Resource"),
   dom (rdfs "label") (rdfs "Resource"), dom (rdf "value") (rdfs "Resource"),
   rng (rdf "type") (rdfs "Class"), rng (rdfs "domain") (rdfs "Class"),
   rng (rdfs "range") (rdfs "Class"), rng (rdfs "subPropertyOf") (rdf "Property"),
   rng (rdfs "subClassOf") (rdfs "Class"), rng (rdf "subject") (rdfs "Resource"),
   rng (rdf "predicate") (rdfs "Resource"), rng (rdf "object") (rdfs "Resource"),
   rng (rdfs "member") (rdfs "Resource"), rng (rdf "first") (rdfs "Resource"),
   rng (rdf "rest") (rdf "List"), rng (rdfs "seeAlso") (rdfs "Resource"),
   rng (rdfs "isDefinedBy") (rdfs "Resource"), rng (rdfs "comment") (rdfs "Literal"),
   rng (rdfs "label") (rdfs "Literal"), rng (rdf "value") (rdfs "Resource"),
   (rdf "Alt", rdfs "subClassOf", rdfs "Container"), (rdf "Bag", rdfs "subClassOf", rdfs "Container"),
   (rdf "Seq", rdfs "subClassOf", rdfs "Container"),
   (rdfs "ContainerMembershipProperty", rdfs "subClassOf", rdf "Property"),
   (rdfs "isDefinedBy", rdfs "subPropertyOf", rdfs "seeAlso"),
   (rdf "XMLLiteral", rdf "type", rdfs "Datatype"), (rdf "XMLLiteral", rdfs "subClassOf", rdfs "Literal"),
   (rdfs "Datatype", rdfs "subClassOf", rdfs "Class")]

/-- The RDFS container-membership family: `rdf:_i rdf:type rdfs:ContainerMembershipProperty`,
`rdf:_i rdfs:domain rdfs:Resource`, `rdf:_i rdfs:range rdfs:Resource`. -/
def rdfsAxiomaticMem (i : Nat) : List ITriple :=
  [(rdfMem i, rdf "type", rdfs "ContainerMembershipProperty"), (rdfMem i, rdfs "domain", rdfs "Resource"),
   (rdfMem i, rdfs "range", rdfs "Resource")]

def IsRDFSAxiomatic (t : ITriple) : Prop := t ∈ rdfsAxiomaticBase ∨ ∃ i, 1 ≤ i ∧ t ∈ rdfsAxiomaticMem i

/-- §9.1.4 "The set of RDF finite-axiomatic triples is the smallest set such that: every
RDF axiomatic triple not of the form rdf:_i rdf:type rdf:Property ...; one triple
rdf:_m rdf:type rdf:Property, for some positive integer m such that rdf:_m does not
occur in the context of C ...; and if rdf:_j occurs in the context of C ... then
rdf:_j rdf:type rdf:Property". `occurring`: the indices j of the `rdf:_j` occurring
in the context of C; `m`: the chosen fresh index. -/
def rdfFiniteAxiomatic (occurring : List Nat) (m : Nat) : List ITriple :=
  rdfAxiomaticBase ++ [rdfAxiomaticMem m] ++ occurring.map rdfAxiomaticMem

/-- The side conditions on `m`. -/
def FreshIndex (occurring : List Nat) (m : Nat) : Prop := 1 ≤ m ∧ m ∉ occurring

/-- §9.1.5 the RDFS finite-axiomatic triples (same construction). -/
def rdfsFiniteAxiomatic (occurring : List Nat) (m : Nat) : List ITriple :=
  rdfsAxiomaticBase ++ rdfsAxiomaticMem m ++ occurring.flatMap rdfsAxiomaticMem

/-- Every finite-axiomatic triple is axiomatic (for positive indices). -/
theorem rdfFiniteAxiomatic_sub (occ : List Nat) (m : Nat) (hm : 1 ≤ m) (hocc : ∀ j ∈ occ, 1 ≤ j)
    (t : ITriple) (ht : t ∈ rdfFiniteAxiomatic occ m) : IsRDFAxiomatic t := by
  unfold rdfFiniteAxiomatic at ht
  simp only [List.mem_append, List.mem_singleton, List.mem_map] at ht
  rcases ht with (h | h) | ⟨j, hj, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, h⟩
  · exact Or.inr ⟨j, hocc j hj, rfl⟩

/-- `tr(s p o .)` for an IRI-only triple (§9.1.2). -/
def trITriple (t : ITriple) : RTerm := fr (iriT t.1) (iriT t.2.1) (iriT t.2.2)

/-- §9.1.4 RRDF with the finite-axiomatic triples transcribed: `RRDF` of `Swc.lean`
applied to `tr` of `rdfFiniteAxiomatic occurring m`. `illXML` / `wellXML`: the
embeddings `tr("s"^^rdf:XMLLiteral)` of the non-well-typed / well-typed XML literals
of VTL; `guards`: the positive guard predicates of [RIF-DTB] written
"pred:is-literal-anyURI ... pred:is-literal-XMLLiteral" (the text elides the list). -/
def RRDFfin (occurring : List Nat) (m : Nat) (illXML wellXML : List RTerm) (guards : List String) : RDoc :=
  RRDF ((rdfFiniteAxiomatic occurring m).map trITriple) illXML wellXML guards

/-- §9.1.5 RRDFS with the finite-axiomatic triples transcribed. `wellLits`:
`tr("s"^^u)` for the well-typed literals of VTL; `names`: `sk(tr(s))` for every name
or blank node s. -/
def RRDFSfin (occurring : List Nat) (m : Nat) (illXML wellXML : List RTerm) (guards : List String)
    (wellLits names : List RTerm) : RDoc :=
  RRDFS (RRDFfin occurring m illXML wellXML guards) ((rdfsFiniteAxiomatic occurring m).map trITriple) wellLits names

/-- RRDF contains the fact `rdf:type[rdf:type -> rdf:Property]` (first RDF axiomatic
triple), as a member of its group. -/
theorem RRDFfin_has_type_fact (occ : List Nat) (m : Nat) (il wl : List RTerm) (g : List String) :
    ∃ items, (RRDFfin occ m il wl g).group = some (.mk none items) ∧
      Sum.inl (trITriple (rdf "type", rdf "type", rdf "Property")) ∈ items := by
  refine ⟨_, rfl, ?_⟩
  simp [RRDFfin, RRDF, merge, rdfFiniteAxiomatic, rdfAxiomaticBase]

/-- 15 rules in RRDFS, 4 in RRDF, as printed. -/
theorem rule_counts : RRDFSrules.length = 15 ∧ (RRDFrules []).length = 4 := by decide

/-! ## §9.1.3–§9.1.5 Stated theorems (not proved) -/

/-- §9.1.3 second theorem: "A list-free RIF-RDF combination <R,{S1,...,Sn}> is
satisfiable iff there is a semantic multi-structure Î that is a model of merge({R,
RSimple, trR(S1), ..., trR(Sn)})." `rifSat`: RIF-BLD satisfiability (parameter). -/
def ClaimSimpleSat {Val B : Type} (P : Params Val) (Dm : DatatypeMap Val) (rifSat : RDoc → Prop)
    (C : Combination B) (Ss : List (List (GTriple B))) (trRS : List (GTriple B) → RDoc) : Prop :=
  (∀ S, C.S S ↔ ∃ l ∈ Ss, S = fun t => t ∈ l) →
  (Satisfiable P .simple Dm C ↔ rifSat (merge (.inl C.R :: .inl RSimple :: Ss.map (fun S => .inl (trRS S)))))

/-- §9.1.4 "An RIF-RDF-satisfiable list-free RIF-RDF combination C=<R,{S1,...,Sn}>
RIF-RDF-entails a generalized RDF graph T iff merge({RRDF, R, trR(S1), ..., trR(Sn)})
entails trQ(T). C RIF-RDF-entails a condition formula φ iff merge(...) entails φ." -/
def ClaimRDF {Val B : Type} (P : Params Val) (Dm : DatatypeMap Val) (rifEntails : RDoc → RTerm → Prop)
    (rrdf : RDoc) (C : Combination B) (Ss : List (List (GTriple B))) (trRS : List (GTriple B) → RDoc)
    (T : List (GTriple B)) (trQT φ : RTerm) : Prop :=
  (∀ S, C.S S ↔ ∃ l ∈ Ss, S = fun t => t ∈ l) → Satisfiable P .rdf Dm C →
  let R' := merge (.inl rrdf :: .inl C.R :: Ss.map (fun S => .inl (trRS S)))
  (EntailsGraph P .rdf Dm C (fun t => t ∈ T) ↔ rifEntails R' trQT) ∧ (EntailsCond P .rdf Dm C φ ↔ rifEntails R' φ)

/-- §9.1.4 "A list-free RIF-RDF combination <R,{S1,...,Sn}> is RIF-RDF-satisfiable iff
merge({RRDF, R, trR(S1), ..., trR(Sn)}) does not entail rif:error." -/
def ClaimRDFSat {Val B : Type} (P : Params Val) (Dm : DatatypeMap Val) (rifEntails : RDoc → RTerm → Prop)
    (rrdf : RDoc) (C : Combination B) (Ss : List (List (GTriple B))) (trRS : List (GTriple B) → RDoc) : Prop :=
  (∀ S, C.S S ↔ ∃ l ∈ Ss, S = fun t => t ∈ l) →
  (Satisfiable P .rdf Dm C ↔ ¬ rifEntails (merge (.inl rrdf :: .inl C.R :: Ss.map (fun S => .inl (trRS S)))) rifError)

/-- §9.1.5 the RDFS embedding theorem (same shape, with RRDFS and the assumptions on
rdfs:Resource, given as the hypothesis `noResource`). -/
def ClaimRDFS {Val B : Type} (P : Params Val) (Dm : DatatypeMap Val) (rifEntails : RDoc → RTerm → Prop)
    (rrdfs : RDoc) (noResource : Prop) (C : Combination B) (Ss : List (List (GTriple B)))
    (trRS : List (GTriple B) → RDoc) (T : List (GTriple B)) (trQT φ : RTerm) : Prop :=
  (∀ S, C.S S ↔ ∃ l ∈ Ss, S = fun t => t ∈ l) → noResource → Satisfiable P .rdfs Dm C →
  let R' := merge (.inl C.R :: .inl rrdfs :: Ss.map (fun S => .inl (trRS S)))
  (EntailsGraph P .rdfs Dm C (fun t => t ∈ T) ↔ rifEntails R' trQT) ∧ (EntailsCond P .rdfs Dm C φ ↔ rifEntails R' φ)

/-- §9.1.5 "A list-free RIF-RDF combination <R,{S1,...,Sn}> is RIF-RDFS-satisfiable if
and only if merge({R, RRDFS, trR(S1), ..., trR(Sn)}) does not entail rif:error." -/
def ClaimRDFSSat {Val B : Type} (P : Params Val) (Dm : DatatypeMap Val) (rifEntails : RDoc → RTerm → Prop)
    (rrdfs : RDoc) (C : Combination B) (Ss : List (List (GTriple B))) (trRS : List (GTriple B) → RDoc) : Prop :=
  (∀ S, C.S S ↔ ∃ l ∈ Ss, S = fun t => t ∈ l) →
  (Satisfiable P .rdfs Dm C ↔ ¬ rifEntails (merge (.inl C.R :: .inl rrdfs :: Ss.map (fun S => .inl (trRS S)))) rifError)

/-! ## §9.2.1 DL-document embedding and dl-entailment -/

mutual
/-- §9.2.1 "tr(Group(φ1 ... φn))=Group(tr(φ1) ... tr(φn))" -/
def trDLGroup (tr' : RConst → RConst) : Fld.Group StdAlph → Fld.Group StdAlph
  | .mk a items => .mk a (trDLItems tr' items)
def trDLItems (tr' : RConst → RConst) : List (Sum RTerm (Fld.Group StdAlph)) → List (Sum RTerm (Fld.Group StdAlph))
  | [] => []
  | .inl t :: rest => .inl (trDL tr' t) :: trDLItems tr' rest
  | .inr g :: rest => .inr (trDLGroup tr' g) :: trDLItems tr' rest
end

/-- §9.2.1 "tr(Document(directive1 ... directiven Γ))=Document(directive1 ...
directiven tr(Γ))" -/
def trDLDoc (tr' : RConst → RConst) (R : RDoc) : RDoc :=
  { R with group := R.group.map (trDLGroup tr') }

/-- §9.2.1 Definition. "A RIF-BLD DL-document formula R dl-entails a DL-condition φ if
for every dl-semantic multi-structure Î that is a model of R it holds that
TValÎ(φ)=t." (`dlOK`: the views that arise from dl-semantic multi-structures.) -/
def DlEntails (dlOK : ∀ {D : Type}, DlSide D → Prop) (R : RDoc) (φ : RTerm) : Prop :=
  ∀ (D : Type) (S : DlSide D), dlOK S → S.models R → S.holds φ

/-- §9.2.1 "RIF-BLD DL-document formula Lemma: A RIF-BLD DL-document formula R
dl-entails a DL-condition φ if and only if tr(R) entails tr(φ)." -/
def ClaimDLDocLemma (dlOK : ∀ {D : Type}, DlSide D → Prop) (rifEntails : RDoc → RTerm → Prop)
    (tr' : RConst → RConst) (R : RDoc) (φ : RTerm) : Prop :=
  isDLDocument R = true → isDLCondition φ = true → (DlEntails dlOK R φ ↔ rifEntails (trDLDoc tr' R) (trDL tr' φ))

/-! ## §9.2.2 OWL 2 functional-syntax fragment -/

/-- Object or data constructor (`[Object|Data]` in the tables). -/
inductive OD where
  | obj | data
  deriving DecidableEq, Repr

/-- Property expressions: a property IRI or `ObjectInverseOf(P)`. -/
inductive PE where
  | prop (iri : String)
  | inv (iri : String)
  deriving DecidableEq, Repr

/-- Individuals and data values: an IRI or a typed literal. -/
inductive Ind where
  | iri (s : String)
  | lit (l : TypedLit)
  deriving DecidableEq

/-- Class expressions and data ranges, with the constructors the two tables mention. -/
inductive CE where
  | named (iri : String)
  | inter (k : OD) (cs : List CE)
  | union (cs : List CE)
  | compl (c : CE)
  | oneOf (k : OD) (is : List Ind)
  | some_ (k : OD) (p : PE) (c : CE)
  | all (k : OD) (p : PE) (c : CE)
  | hasValue (k : OD) (p : PE) (v : Ind)
  | maxCard (k : OD) (n : Nat) (p : PE) (c : Option CE)

def owlThing : CE := .named "http://www.w3.org/2002/07/owl#Thing"
def owlNothing : CE := .named "http://www.w3.org/2002/07/owl#Nothing"

/-- OWL 2 axioms of a simplified OWL 2 RL ontology ("removes ... annotations, import
statements, entity declarations, and annotation axioms"). -/
inductive Axiom where
  | subClassOf (sub sup : CE)
  | equivalentClasses (cs : List CE)
  | disjointClasses (cs : List CE)
  | subObjectPropertyOf (sub sup : PE)
  | subObjectPropertyChain (chain : List PE) (sup : PE)
  | subDataPropertyOf (sub sup : PE)
  | equivalentObjectProperties (ps : List PE)
  | equivalentDataProperties (ps : List PE)
  | disjointObjectProperties (ps : List PE)
  | disjointDataProperties (ps : List PE)
  | inverseObjectProperties (p q : PE)
  | objectPropertyDomain (p : PE) (c : CE)
  | dataPropertyDomain (p : PE) (c : CE)
  | objectPropertyRange (p : PE) (c : CE)
  | dataPropertyRange (p : PE) (c : CE)
  | functionalObjectProperty (p : PE)
  | functionalDataProperty (p : PE)
  | inverseFunctionalObjectProperty (p : PE)
  | irreflexiveObjectProperty (p : PE)
  | symmetricObjectProperty (p : PE)
  | asymmetricObjectProperty (p : PE)
  | transitiveObjectProperty (p : PE)
  | datatypeDefinition (dt : String) (dr : CE)
  | hasKey (c : CE) (ps : List PE)
  | sameIndividual (is : List Ind)
  | differentIndividuals (is : List Ind)
  | classAssertion (c : CE) (i : Ind)
  | objectPropertyAssertion (p : PE) (s t : Ind)
  | negativeObjectPropertyAssertion (p : PE) (s t : Ind)
  | dataPropertyAssertion (p : PE) (s t : Ind)
  | negativeDataPropertyAssertion (p : PE) (s t : Ind)

/-- `Ontology( [ ontologyIRI [ versionIRI ] ] axiom1 ... axiomn )` (IRIs dropped). -/
abbrev Ontology := List Axiom

/-- Printed table versus evident intent for the rows with typos. -/
inductive Reading where
  | printed | repaired
  deriving DecidableEq

/-! ### §9.2.2.1 Normalisation `trN` -/

/-- Consecutive pairs with wrap-around: (x1,x2), ..., (xm-1,xm), (xm,x1) (rows 5, 9,
10, 28). -/
def cyclicPairs {α : Type} (l : List α) : List (α × α) :=
  match l with
  | [] => []
  | x :: _ => (l.zip (l.drop 1)) ++ (match l.getLast? with | some y => [(y, x)] | none => [])

/-- All pairs (xi, xj) with i < j (rows 6, 11, 12, 29). -/
def allPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ allPairs xs

/-- Row 2's context "...ObjectIntersectionOf(C1 ... Cn)...": an intersection inside the
super-class expression, reached through `[Object|Data]AllValuesFrom` (the only OWL 2 RL
super-class constructor with a super-class argument). `splitSup` returns the expressions
obtained by replacing the intersection with each conjunct, recursively; `none` if there
is no such intersection. -/
def splitSup : CE → Option (List CE)
  | .inter _ cs => some cs
  | .all k p c => (splitSup c).map (fun cs => cs.map (CE.all k p))
  | _ => none

/-- Row 3 applies to a super-class expression `ObjectComplementOf(C)` at the top. -/
def isCompl : CE → Option CE
  | .compl c => some c
  | _ => none

/-- §9.2.2.1 the normalisation of one axiom, rows 2–34 (fuel `n`, since rows 2, 3, 5,
6, 14–17 call trN again on their results). -/
def trNAx (rd : Reading) : Nat → Axiom → List Axiom
  | 0, a => [a]
  | n + 1, a =>
    match a with
    -- row 2
    | .subClassOf sub sup =>
      match splitSup sup with
      | some parts => parts.flatMap (fun c => trNAx rd n (.subClassOf sub c))
      | none =>
        match isCompl sup with
        -- row 3: SubClassOf(C1 ObjectComplementOf(C2)) ↦ trN(SubClassOf(ObjectIntersectionOf(C1 C2) owl:Nothing))
        | some c2 => trNAx rd n (.subClassOf (.inter .obj [sub, c2]) owlNothing)
        -- row 4
        | none => [.subClassOf sub sup]
    -- row 5
    | .equivalentClasses cs => (cyclicPairs cs).flatMap (fun p => trNAx rd n (.subClassOf p.1 p.2))
    -- row 6
    | .disjointClasses cs => (allPairs cs).flatMap (fun p => trNAx rd n (.subClassOf (.inter .obj [p.1, p.2]) owlNothing))
    -- rows 7, 8
    | .subObjectPropertyOf p q => [.subObjectPropertyOf p q]
    | .subObjectPropertyChain ch q => [.subObjectPropertyChain ch q]
    | .subDataPropertyOf p q => [.subDataPropertyOf p q]
    -- rows 9, 10
    | .equivalentObjectProperties ps => (cyclicPairs ps).map (fun p => .subObjectPropertyOf p.1 p.2)
    | .equivalentDataProperties ps => (cyclicPairs ps).map (fun p => .subDataPropertyOf p.1 p.2)
    -- rows 11, 12
    | .disjointObjectProperties ps => (allPairs ps).map (fun p => .disjointObjectProperties [p.1, p.2])
    | .disjointDataProperties ps => (allPairs ps).map (fun p => .disjointDataProperties [p.1, p.2])
    -- row 13
    | .inverseObjectProperties p q => [.inverseObjectProperties p q]
    -- row 14
    | .objectPropertyDomain p c => trNAx rd n (.subClassOf (.some_ .obj p owlThing) c)
    -- row 15, as printed "ObjectSomeValuesFrom(DataProperty owl:Thing)"; repaired:
    -- DataSomeValuesFrom(DataProperty rdfs:Literal)
    | .dataPropertyDomain p c =>
      if rd = .printed then trNAx rd n (.subClassOf (.some_ .obj p owlThing) c)
      else trNAx rd n (.subClassOf (.some_ .data p (.named (rdfs "Literal"))) c)
    -- rows 16, 17
    | .objectPropertyRange (.inv q) c => trNAx rd n (.subClassOf (.some_ .obj (.prop q) owlThing) c)
    | .objectPropertyRange (.prop q) c => trNAx rd n (.subClassOf (.some_ .obj (.inv q) owlThing) c)
    -- row 18 (no trN on the result)
    | .dataPropertyRange p c => [.subClassOf owlThing (.all .data p c)]
    -- rows 19–27
    | .functionalObjectProperty p => [.functionalObjectProperty p]
    | .functionalDataProperty p => [.functionalDataProperty p]
    | .inverseFunctionalObjectProperty p => [.inverseFunctionalObjectProperty p]
    | .irreflexiveObjectProperty p => [.irreflexiveObjectProperty p]
    | .symmetricObjectProperty p => [.symmetricObjectProperty p]
    | .asymmetricObjectProperty p => [.asymmetricObjectProperty p]
    | .transitiveObjectProperty p => [.transitiveObjectProperty p]
    | .datatypeDefinition d r => [.datatypeDefinition d r]
    | .hasKey c ps => [.hasKey c ps]
    -- row 28
    | .sameIndividual is => (cyclicPairs is).map (fun p => .sameIndividual [p.1, p.2])
    -- row 29, as printed: the first pair DifferentIndividuals, all later pairs SameIndividual
    | .differentIndividuals is =>
      if rd = .printed then
        (allPairs is).zipIdx.map (fun (p, i) => if i = 0 then .differentIndividuals [p.1, p.2] else .sameIndividual [p.1, p.2])
      else (allPairs is).map (fun p => .differentIndividuals [p.1, p.2])
    -- row 30
    | .classAssertion c i => [.subClassOf (.oneOf .obj [i]) c]
    -- row 31
    | .objectPropertyAssertion p s t => [.subClassOf (.oneOf .obj [s]) (.hasValue .obj p t)]
    -- row 32 (printed: result not normalised again; repaired: trN applied to it)
    | .negativeObjectPropertyAssertion p s t =>
      let r := Axiom.subClassOf (.oneOf .obj [s]) (.compl (.hasValue .obj p t))
      if rd = .printed then [r] else trNAx rd n r
    -- row 33
    | .dataPropertyAssertion p s t => [.subClassOf (.oneOf .obj [s]) (.hasValue .data p t)]
    -- row 34
    | .negativeDataPropertyAssertion p s t =>
      let r := Axiom.subClassOf (.oneOf .obj [s]) (.compl (.hasValue .data p t))
      if rd = .printed then [r] else trNAx rd n r

mutual
/-- Size of a class expression (fuel for `trNAx`, bounding the nesting of row 2). -/
def CE.size : CE → Nat
  | .named _ => 1
  | .inter _ cs => 1 + CE.sizeL cs
  | .union cs => 1 + CE.sizeL cs
  | .compl c => 1 + c.size
  | .oneOf _ _ => 1
  | .some_ _ _ c => 1 + c.size
  | .all _ _ c => 1 + c.size
  | .hasValue _ _ _ => 1
  | .maxCard _ _ _ none => 1
  | .maxCard _ _ _ (some c) => 1 + c.size
def CE.sizeL : List CE → Nat
  | [] => 0
  | c :: cs => c.size + CE.sizeL cs
end

def Axiom.fuel : Axiom → Nat
  | .subClassOf a b => a.size + b.size + 4
  | .equivalentClasses cs | .disjointClasses cs => CE.sizeL cs + 4
  | .objectPropertyDomain _ c | .dataPropertyDomain _ c | .objectPropertyRange _ c => c.size + 6
  | _ => 6

/-- §9.2.2.1 row 1: "trN(Ontology([ontologyIRI [versionIRI]] axiom1 ... axiomn)) =
Ontology(trN(axiom1) ... trN(axiomn))". -/
def trN (rd : Reading) (O : Ontology) : Ontology := O.flatMap (fun a => trNAx rd a.fuel a)

/-! ### §9.2.2.2 Embedding `trO` -/

/-- `tr` on IRIs and literals (§9.1.1): `<i>` and `"s"^^u` (well-typed). -/
def trInd : Ind → RTerm
  | .iri s => iriT s
  | .lit l => .const ⟨l.lex, l.dt⟩

/-- Rows 11, 12: "trO(X, ?x, ?y) = ?x[tr(X) -> ?y]", "trO(ObjectInverseOf(X), ?x, ?y) =
?y[tr(X) -> ?x]". -/
def trOP (p : PE) (s o : RTerm) : RTerm :=
  match p with
  | .prop x => fr s (iriT x) o
  | .inv x => fr o (iriT x) s

/-- Fresh variable names (the table writes ?y for the existential of row 10; nested
existentials get distinct names). -/
def fv (base : String) (d : Nat) : RTerm := .var (base ++ toString d)

mutual
/-- Rows 6–10, 13: `trO(C, ?x)` for class expressions in sub-class position (`d`:
nesting depth, for fresh names). `none` when no row applies. -/
def trOC (d : Nat) (x : RTerm) : CE → Option RTerm
  -- row 6
  | .named a => some (fr x (iriT rdfType) (iriT a))
  -- row 7
  | .inter _ cs => (trOCL d x cs).map Term.And
  -- row 8
  | .union cs => (trOCL d x cs).map Term.Or
  -- row 9
  | .oneOf _ is => some (Term.Or (is.map (fun i => Term.eq x (trInd i))))
  -- row 10
  | .some_ _ p c =>
    (trOC (d + 1) (fv "y" d) c).map (fun b => Term.Exists ["y" ++ toString d] (Term.And [trOP p x (fv "y" d), b]))
  -- row 13
  | .hasValue _ p v => some (trOP p x (trInd v))
  | .compl _ => none
  | .all _ _ _ => none
  | .maxCard _ _ _ _ => none
def trOCL (d : Nat) (x : RTerm) : List CE → Option (List RTerm)
  | [] => some []
  | c :: cs => match trOC d x c, trOCL d x cs with
    | some t, some ts => some (t :: ts)
    | _, _ => none
end

/-- Decompose `[Object|Data]AllValuesFrom(property1 ... AllValuesFrom(propertyn X) ...)`
into the properties and X. -/
def allChain : CE → List PE × CE
  | .all _ p c => let r := allChain c; (p :: r.1, r.2)
  | c => ([], c)

/-- `trO(property1, ?x, ?y1) ... trO(propertyn, ?yn-1, ?yn)` -/
def chainAtoms (x : RTerm) (ps : List PE) (i : Nat) : List RTerm :=
  match ps with
  | [] => []
  | p :: rest => trOP p x (fv "y" i) :: chainAtoms (fv "y" i) rest (i + 1)

def yVars (n : Nat) : List String := (List.range n).map (fun i => "y" ++ toString (i + 1))

/-- Rows 2–5a: `trO(subClassExpression, superClassExpression)`. -/
def trOSub (rd : Reading) (sub sup : CE) : Option RTerm :=
  let (ps, X) := allChain sup
  let n := ps.length
  let x := rv "x"
  let yn : RTerm := if n = 0 then x else fv "y" n
  match trOC 100 x sub with
  | none => none
  | some s =>
    let chain := chainAtoms x ps 1
    match X with
    -- rows 4, 4a: MaxCardinality(0 PE CE)
    | .maxCard _ 0 pe c =>
      let z := rv "z"
      let cz := match c with | some c => (trOC 200 z c).map (fun t => [t]) | none => some []
      cz.map (fun cz => Term.Forall (["x"] ++ yVars n ++ ["z"])
        (Term.Imp rifError (Term.And ([s] ++ chain ++ [trOP pe yn z] ++ cz))))
    -- rows 5, 5a: MaxCardinality(1 PE CE)
    | .maxCard _ 1 pe c =>
      let z1 := rv "z1"
      let z2 := rv "z2"
      let cz := match c with
        | some c => match trOC 200 z1 c, trOC 300 z2 c with
          | some a, some b => some [a, b]
          | _, _ => none
        | none => some []
      cz.map (fun cz => Term.Forall (["x"] ++ yVars n ++ ["z1", "z2"])
        (Term.Imp (Term.eq z1 z2) (Term.And ([s] ++ chain ++ [trOP pe yn z1, trOP pe yn z2] ++ cz))))
    | .maxCard _ _ _ _ => none
    -- rows 3, 3a
    | _ =>
      match trOC 400 yn X with
      | none => none
      | some hx =>
        if n = 0 then
          -- row 3a, printed: "Forall ?x (trO(X, ?yn) :- And(trO(subClassExpression1, ?x) trO(X, ?x)))"
          if rd = .printed then
            (trOC 400 (fv "y" n) X).map (fun h => Term.Forall ["x"] (Term.Imp h (Term.And [s, hx])))
          else some (Term.Forall ["x"] (Term.Imp hx s))
        else
          -- row 3, printed: the body ends with trO(X, ?yn) as well
          if rd = .printed then some (Term.Forall (["x"] ++ yVars n) (Term.Imp hx (Term.And ([s] ++ chain ++ [hx]))))
          else some (Term.Forall (["x"] ++ yVars n) (Term.Imp hx (Term.And ([s] ++ chain))))

/-- Rows 14–27 and row 2 (via `trOSub`): the RIF formulas for one normalised axiom;
`none` when no row applies (for instance a non-normalised axiom). -/
def trOAx (rd : Reading) : Axiom → Option (List RTerm)
  | .subClassOf a b => (trOSub rd a b).map (fun t => [t])
  -- row 14 (printed head: trO(PropertyExpression1, ?x, ?ym); repaired: PropertyExpression0)
  | .subObjectPropertyChain ch p0 =>
    let m := ch.length
    let x := rv "x"
    let ym := fv "y" m
    let head := if rd = .printed then (match ch with | p1 :: _ => trOP p1 x ym | [] => trOP p0 x ym) else trOP p0 x ym
    some [Term.Forall (["x"] ++ yVars m) (Term.Imp head (Term.And (chainAtoms x ch 1)))]
  -- row 15
  | .subObjectPropertyOf p q | .subDataPropertyOf p q =>
    some [Term.Forall ["x", "y"] (Term.Imp (trOP q (.var "x") (.var "y")) (trOP p (.var "x") (.var "y")))]
  -- row 16
  | .disjointObjectProperties [p, q] | .disjointDataProperties [p, q] =>
    some [Term.Forall ["x", "y"] (Term.Imp rifError (Term.And [trOP p (.var "x") (.var "y"), trOP q (.var "x") (.var "y")]))]
  -- row 17
  | .inverseObjectProperties p q =>
    some [Term.Forall ["x", "y"] (Term.Imp (trOP q (.var "y") (.var "x")) (trOP p (.var "x") (.var "y"))),
          Term.Forall ["x", "y"] (Term.Imp (trOP p (.var "y") (.var "x")) (trOP q (.var "x") (.var "y")))]
  -- row 18
  | .functionalObjectProperty p | .functionalDataProperty p =>
    some [Term.Forall ["x", "y1", "y2"] (Term.Imp (Term.eq (.var "y1") (.var "y2"))
      (Term.And [trOP p (.var "x") (.var "y1"), trOP p (.var "x") (.var "y2")]))]
  -- row 19
  | .inverseFunctionalObjectProperty p =>
    some [Term.Forall ["x1", "x2", "y"] (Term.Imp (Term.eq (.var "x1") (.var "x2"))
      (Term.And [trOP p (.var "x1") (.var "y"), trOP p (.var "x2") (.var "y")]))]
  -- row 20
  | .irreflexiveObjectProperty p => some [Term.Forall ["x"] (Term.Imp rifError (trOP p (.var "x") (.var "x")))]
  -- row 21
  | .symmetricObjectProperty p =>
    some [Term.Forall ["x", "y"] (Term.Imp (trOP p (.var "y") (.var "x")) (trOP p (.var "x") (.var "y")))]
  -- row 22
  | .asymmetricObjectProperty p =>
    some [Term.Forall ["x", "y"] (Term.Imp rifError (Term.And [trOP p (.var "x") (.var "y"), trOP p (.var "y") (.var "x")]))]
  -- row 23
  | .transitiveObjectProperty p =>
    some [Term.Forall ["x", "y", "z"] (Term.Imp (trOP p (.var "x") (.var "z"))
      (Term.And [trOP p (.var "x") (.var "y"), trOP p (.var "y") (.var "z")]))]
  -- row 24
  | .datatypeDefinition d r =>
    (trOC 0 (.var "x") r).map (fun t =>
      [Term.Forall ["x"] (Term.Imp (fr (.var "x") (iriT rdfType) (iriT d)) t),
       Term.Forall ["x"] (Term.Imp t (fr (.var "x") (iriT rdfType) (iriT d)))])
  -- row 25 (printed: PropertyExpression1 in every key atom; repaired: PropertyExpressioni)
  | .hasKey c ps =>
    let m := ps.length
    let zs := (List.range m).map (fun i => "z" ++ toString (i + 1))
    let pi := fun (i : Nat) => if rd = .printed then ps.head? else ps[i]?
    let keyAtoms := fun (v : RTerm) => (List.range m).filterMap (fun i => (pi i).map (fun p => trOP p v (fv "z" (i + 1))))
    match trOC 0 (.var "x") c, trOC 0 (.var "y") c with
    | some cx, some cy =>
      some [Term.Forall (["x", "y"] ++ zs) (Term.Imp (Term.eq (.var "x") (.var "y"))
        (Term.And ([cx, cy] ++ keyAtoms (.var "x") ++ keyAtoms (.var "y"))))]
    | _, _ => none
  -- row 26
  | .sameIndividual [a, b] => some [Term.eq (trInd a) (trInd b)]
  -- row 27
  | .differentIndividuals [a, b] => some [Term.Imp rifError (Term.eq (trInd a) (trInd b))]
  | _ => none

/-- Row 1: "trO(Ontology(axiom1 ... axiomn)) = Document(Group(trO(axiom1) ...
trO(axiomn)))". -/
def trO (rd : Reading) (O : Ontology) : Option RDoc :=
  (O.mapM (trOAx rd)).map (fun fs =>
    { ann := none, directives := [], group := some (.mk none (fs.flatten.map Sum.inl)) })

/-- §9.2.2.2 "We call an OWL 2 RL ontology O normalized if it is the same as its
normalization, i.e., O=trN(O)." -/
def Normalized (rd : Reading) (O : Ontology) : Prop := trN rd O = O

mutual
/-- §9.2.2.2 "R' is like R, except that every subformula of the form a#b has been
replaced with a[rdf:type -> b]". -/
def memToFrameT : RTerm → RTerm
  | .mem a b => fr (memToFrameT a) (iriT rdfType) (memToFrameT b)
  | .fml S args => .fml S (memToFrameL args)
  | .frame o sl => .frame (memToFrameT o) (memToFrameP sl)
  | .pos f args => .pos (memToFrameT f) (memToFrameL args)
  | .eq a b => .eq (memToFrameT a) (memToFrameT b)
  | .annot i m t => .annot i m (memToFrameT t)
  | t => t
def memToFrameL : List RTerm → List RTerm
  | [] => []
  | t :: ts => memToFrameT t :: memToFrameL ts
def memToFrameP : List (RTerm × RTerm) → List (RTerm × RTerm)
  | [] => []
  | (a, b) :: rest => (memToFrameT a, memToFrameT b) :: memToFrameP rest
end

mutual
def memToFrameG : Fld.Group StdAlph → Fld.Group StdAlph
  | .mk a items => .mk a (memToFrameI items)
def memToFrameI : List (Sum RTerm (Fld.Group StdAlph)) → List (Sum RTerm (Fld.Group StdAlph))
  | [] => []
  | .inl t :: rest => .inl (memToFrameT t) :: memToFrameI rest
  | .inr g :: rest => .inr (memToFrameG g) :: memToFrameI rest
end

def memToFrameDoc (R : RDoc) : RDoc := { R with group := R.group.map memToFrameG }

/-- The ROWL-Direct(V) document: `merge` of the rules (i)–(xi). -/
def ROWLDirectDoc (classes props objProps dataProps iris dtIRIs : List String)
    (litFacts litErrors : List (RTerm × String)) : RDoc :=
  merge ((ROWLDirect classes props objProps dataProps iris dtIRIs litFacts litErrors).map .inr)

/-- The DL-combination of a document and functional-syntax ontologies; `ontOf` connects
the functional syntax to the abstract ontologies that OWL 2 Direct interpretations
model (OWL 2 Direct Semantics is a parameter). -/
def combOf (ontOf : Ontology → OWLOntology) (R : RDoc) (hR : isDLDocument R = true) (Os : List Ontology) :
    DLCombination :=
  ⟨R, fun o => ∃ O ∈ Os, ontOf O = o, hR⟩

/-- §9.2.2.1 Normalization Lemma: "Given a combination C=<R,{O1,...,On}>, where
O1,...,On are simplified OWL 2 RL ontologies that do not import ontologies, C RIF-OWL
Direct-entails φ iff C'=<R,{trN(O1),...,trN(On)}> RIF-OWL Direct-entails φ." -/
def ClaimNormalizationLemma {Val : Type} (dlOK : ∀ {D : Type}, DlSide D → Prop) (V : OWLVocab)
    (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val)) (ontOf : Ontology → OWLOntology) (rd : Reading)
    (R : RDoc) (hR : isDLDocument R = true) (Os : List Ontology) (φ : RTerm) : Prop :=
  DirectEntailsCond dlOK V Dm DTS (combOf ontOf R hR Os) φ ↔
    DirectEntailsCond dlOK V Dm DTS (combOf ontOf R hR (Os.map (trN rd))) φ

/-- §9.2.2.2 Normalized Combination Embedding Lemma: "... RIF-OWL Direct-entails a
DL-condition φ with respect to D iff merge({R', ROWL-Direct(V), trO(O1), ...,
trO(On)}) dl-entails φ". `rowl`: ROWL-Direct(V) for the vocabulary of the ontologies. -/
def ClaimNormalizedEmbedding {Val : Type} (dlOK : ∀ {D : Type}, DlSide D → Prop) (V : OWLVocab)
    (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val)) (ontOf : Ontology → OWLOntology) (rd : Reading)
    (rowl : RDoc) (R : RDoc) (hR : isDLDocument R = true) (Os : List Ontology) (φ : RTerm) : Prop :=
  Conforming Dm DTS → (∀ O ∈ Os, Normalized rd O) → ∀ docs, Os.mapM (trO rd) = some docs →
    (DirectEntailsCond dlOK V Dm DTS (combOf ontOf R hR Os) φ ↔
      DlEntails dlOK (merge (.inl (memToFrameDoc R) :: .inl rowl :: docs.map .inl)) φ)

/-- §9.2.2.2 Theorem: "... RIF-OWL Direct-entails a DL-condition formula φ with respect
to D iff tr(merge({R, ROWL-Direct(V), trO(trN(O1)), ..., trO(trN(On))})) entails
tr(φ)." -/
def ClaimOWLRLEntailment {Val : Type} (dlOK : ∀ {D : Type}, DlSide D → Prop) (V : OWLVocab)
    (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val)) (ontOf : Ontology → OWLOntology) (rd : Reading)
    (rifEntails : RDoc → RTerm → Prop) (tr' : RConst → RConst)
    (rowl : RDoc) (R : RDoc) (hR : isDLDocument R = true) (Os : List Ontology) (φ : RTerm) : Prop :=
  Conforming Dm DTS → ∀ docs, (Os.map (trN rd)).mapM (trO rd) = some docs →
    (DirectEntailsCond dlOK V Dm DTS (combOf ontOf R hR Os) φ ↔
      rifEntails (trDLDoc tr' (merge (.inl R :: .inl rowl :: docs.map .inl))) (trDL tr' φ))

/-- §9.2.2.2 Theorem: "... is RIF-OWL Direct-satisfiable with respect to D iff
tr(merge({R, ROWL-Direct(V), trO(trN(O1)), ..., trO(trN(On))}) does not entail
rif:error." -/
def ClaimOWLRLSatisfiable {Val : Type} (dlOK : ∀ {D : Type}, DlSide D → Prop) (V : OWLVocab)
    (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val)) (ontOf : Ontology → OWLOntology) (rd : Reading)
    (rifEntails : RDoc → RTerm → Prop) (tr' : RConst → RConst)
    (rowl : RDoc) (R : RDoc) (hR : isDLDocument R = true) (Os : List Ontology) : Prop :=
  Conforming Dm DTS → ∀ docs, (Os.map (trN rd)).mapM (trO rd) = some docs →
    (DirectSatisfiable dlOK V Dm DTS (combOf ontOf R hR Os) ↔
      ¬ rifEntails (trDLDoc tr' (merge (.inl R :: .inl rowl :: docs.map .inl))) (trDL tr' rifError))

/-! ## §4.1.2 The OWL 2 datatype map (OWL 2 Structural Specification §4) -/

def xsd (l : String) : String := xsNS ++ l
def owlNS : String := "http://www.w3.org/2002/07/owl#"

/-- The datatypes of the OWL 2 datatype map, OWL 2 Structural Specification §4.1–§4.8:
owl:real, owl:rational, xsd:decimal, xsd:integer, the eleven derived integer types,
xsd:double, xsd:float, rdf:PlainLiteral, xsd:string and its six derived types,
xsd:boolean, xsd:hexBinary, xsd:base64Binary, xsd:anyURI, xsd:dateTime,
xsd:dateTimeStamp, rdf:XMLLiteral. -/
def owl2DatatypeIRIs : List String :=
  [owlNS ++ "real", owlNS ++ "rational", xsd "decimal", xsd "integer", xsd "nonNegativeInteger",
   xsd "nonPositiveInteger", xsd "positiveInteger", xsd "negativeInteger", xsd "long", xsd "int",
   xsd "short", xsd "byte", xsd "unsignedLong", xsd "unsignedInt", xsd "unsignedShort", xsd "unsignedByte",
   xsd "double", xsd "float",
   rdf "PlainLiteral", xsd "string", xsd "normalizedString", xsd "token", xsd "language", xsd "Name",
   xsd "NCName", xsd "NMTOKEN",
   xsd "boolean", xsd "hexBinary", xsd "base64Binary", xsd "anyURI", xsd "dateTime", xsd "dateTimeStamp",
   rdf "XMLLiteral"]

/-- §4.1.2 "An OWL 2 datatype map D is a datatype map that maps the IRIs of the
datatypes specified in Section 4 of [OWL2-Syntax] to the corresponding datatypes such
that the domain of D does not include rdfs:Literal" (the datatypes themselves, value
spaces and facets, are those of the respective specifications: parameters). -/
def IsOWL2DatatypeMapStd {Val : Type} (Dm : DatatypeMap Val) : Prop :=
  IsOWL2DatatypeMap (· ∈ owl2DatatypeIRIs) Dm

theorem owl2Datatypes_count : owl2DatatypeIRIs.length = 33 ∧ owl2DatatypeIRIs.Nodup := by decide

/-! ## Validation -/

section Validation

def A : CE := .named "http://ex/A"
def B : CE := .named "http://ex/B"
def Cc : CE := .named "http://ex/C"
def P : PE := .prop "http://ex/p"

/-- Row 2 with nesting: `SubClassOf(A ObjectAllValuesFrom(p ObjectIntersectionOf(B C)))`
normalises to the two axioms with `B` and `C`. -/
theorem trN_row2 :
    (trN .repaired [.subClassOf A (.all .obj P (.inter .obj [B, Cc]))]).length = 2 := by decide

/-- Row 5: `EquivalentClasses(A B C)` gives the three cyclic subclass axioms; row 6:
`DisjointClasses(A B C)` gives three pairwise axioms. -/
theorem trN_rows5_6 :
    (trN .repaired [.equivalentClasses [A, B, Cc]]).length = 3 ∧
    (trN .repaired [.disjointClasses [A, B, Cc]]).length = 3 := by decide

/-- Row 29 as printed: `DifferentIndividuals(a b c)` normalises to
`DifferentIndividuals(a b)`, `SameIndividual(a c)`, `SameIndividual(b c)`; the
repaired reading gives three DifferentIndividuals axioms. -/
theorem trN_row29 :
    (trN .printed [.differentIndividuals [.iri "a", .iri "b", .iri "c"]]).map
      (fun x => match x with | .sameIndividual _ => 1 | .differentIndividuals _ => 2 | _ => 0) = [2, 1, 1] ∧
    (trN .repaired [.differentIndividuals [.iri "a", .iri "b", .iri "c"]]).map
      (fun x => match x with | .sameIndividual _ => 1 | .differentIndividuals _ => 2 | _ => 0) = [2, 2, 2] := by
  decide

/-- Row 32 as printed leaves `ObjectComplementOf` in the result, which `trO` has no row
for; repaired (normalising the result again) it embeds. -/
theorem trN_row32 :
    (trO .printed (trN .printed [.negativeObjectPropertyAssertion P (.iri "s") (.iri "t")])).isNone = true ∧
    (trO .repaired (trN .repaired [.negativeObjectPropertyAssertion P (.iri "s") (.iri "t")])).isSome = true := by
  decide

/-- Rows 3a and 6: `SubClassOf(A B)` embeds (repaired reading) as
`Forall ?x (?x[rdf:type -> B] :- ?x[rdf:type -> A])`. -/
theorem trO_row3a_repaired :
    trOSub .repaired A B = some (Term.Forall ["x"] (Term.Imp (fr (.var "x") (iriT rdfType) (iriT "http://ex/B"))
      (fr (.var "x") (iriT rdfType) (iriT "http://ex/A")))) := by rfl

/-- Row 3a as printed: the head is `trO(X, ?yn)` with `?yn` not bound by the rule, and
the body contains `trO(X, ?x)` (the head instance) as a conjunct. -/
theorem trO_row3a_printed :
    trOSub .printed A B = some (Term.Forall ["x"] (Term.Imp (fr (fv "y" 0) (iriT rdfType) (iriT "http://ex/B"))
      (Term.And [fr (.var "x") (iriT rdfType) (iriT "http://ex/A"),
                 fr (.var "x") (iriT rdfType) (iriT "http://ex/B")]))) := by rfl

/-- Row 3 as printed: for `SubClassOf(A ObjectAllValuesFrom(p B))` the rule's head
`?y1[rdf:type -> B]` is also the last conjunct of its body, so the rule is a tautology
and the axiom has no effect (see Observations). -/
theorem trO_row3_printed_tautology :
    trOSub .printed A (.all .obj P B) = some (Term.Forall ["x", "y1"]
      (Term.Imp (fr (fv "y" 1) (iriT rdfType) (iriT "http://ex/B"))
        (Term.And [fr (.var "x") (iriT rdfType) (iriT "http://ex/A"),
                   fr (.var "x") (iriT "http://ex/p") (fv "y" 1),
                   fr (fv "y" 1) (iriT rdfType) (iriT "http://ex/B")]))) := by rfl

/-- Row 18 (functional property) as in the table. -/
theorem trO_row18 :
    trOAx .repaired (.functionalObjectProperty P) = some [Term.Forall ["x", "y1", "y2"]
      (Term.Imp (Term.eq (.var "y1") (.var "y2"))
        (Term.And [fr (.var "x") (iriT "http://ex/p") (.var "y1"), fr (.var "x") (iriT "http://ex/p") (.var "y2")]))] := by
  rfl

/-- Row 15 of the normalisation as printed turns `DataPropertyDomain(dp C)` into
`SubClassOf(ObjectSomeValuesFrom(dp owl:Thing) C)`, whose embedding requires the data
value to be in `owl:Thing`; ROWL-Direct rules (ii) and (vi) make that an error, so the
domain axiom can never fire for a data value (see Observations). -/
theorem trN_row15_printed :
    trN .printed [.dataPropertyDomain P A] = [.subClassOf (.some_ .obj P owlThing) A] := by rfl

/-- The whole pipeline on a small OWL 2 RL ontology: `ClassAssertion(A a)`,
`SubClassOf(A B)`, `ObjectPropertyDomain(p C)` embeds (repaired reading) into a document
with three formulas. -/
theorem trO_trN_pipeline :
    (match trO .repaired (trN .repaired [.classAssertion A (.iri "a"), .subClassOf A B, .objectPropertyDomain P Cc]) with
     | some d => match d.group with | some (.mk _ items) => items.length | none => 0
     | none => 0) = 3 := by decide

/-- §9.2.1 the DL embedding on documents leaves the directives alone. -/
theorem trDLDoc_directives (tr' : RConst → RConst) (R : RDoc) : (trDLDoc tr' R).directives = R.directives := rfl

end Validation

end Owl2Verify.SemWeb.Full.RifFldSwc.Swc
