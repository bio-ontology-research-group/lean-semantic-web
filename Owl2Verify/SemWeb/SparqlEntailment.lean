/-!
  Owl2Verify.SemWeb.SparqlEntailment

  Audit of W3C SPARQL 1.1 Entailment Regimes (REC 21 March 2013) and of the
  formal model of SPARQL 1.1 Update (REC 21 March 2013, Section 4).

  Findings certified here (see audit/semweb/sparql-entailment.md):

  * SE-1  D-entailment regime, Section 5.1 (normative table): condition (C2) as written
          only asks that the *canonical form* of a literal binding be in Lit(SG); it does
          not ask that the binding itself be canonical.  Taken alone, the table condition
          therefore admits infinitely many solutions for `ex:s ex:p ?x` over
          `{ex:s ex:p "100"^^xsd:decimal}`.  The Section 5.1 prose sentence "all literals
          in solutions must be the canonical representation" closes the gap if read as
          part of the definition; the theorems below are about the table condition only
          and do not show the regime read as a whole is infinite.
  * SE-2  All regimes (RDF, RDFS, D, OWL RDF-Based, OWL Direct, RIF): (C2) restricts
          only the solution mapping mu, never the RDF instance mapping sigma of the
          blank nodes of the BGP, but the multiplicity of mu is defined as "the maximal
          number of distinct RDF instance mappings sigma".  Under RDF entailment,
          `{ _:b rdf:type rdf:Property }` over the empty graph admits the infinite
          family sigma_n(_:b) = rdf:_n, so the multiplicity has no maximum.
  * SE-3  RIF Core regime, Section 8.1 / Appendix C: there is no vocabulary condition
          at all, and the RIF-RDF compatibility semantics interprets well-typed
          literals by value, so even with an empty (trivially safe) rule set the
          answers to `ex:s ex:p ?x` are infinite, contradicting Appendix C
          ("For the RIF entailment regime finiteness and uniqueness follows from the
          safety conditions").  Section 1.3 already concedes RIF finiteness is not always
          guaranteed (partly known).
  * SE-4  Update, Sections 4.2.3-4.2.4: the formal model does not say whether duplicate
          WHERE solutions get separate fresh blank nodes.  Reading the set-builder
          `{ Dataset(QuadPattern, mu, ...) | mu in eval'(...) }` as a set with sk_mu a
          function of mu gives one blank node; the CONSTRUCT-aligned multiset reading
          gives one per duplicate.  We model both readings and show they differ
          (the resulting stores are RDF-equivalent but not isomorphic).  We do NOT claim
          the text forces either reading.

  (An earlier SE-5 about request failure/abort was refuted on review: the divergence
  is licensed by a SHOULD; its Lean model has been removed.)

  Modelling approach for entailment.  We do not formalise the full RDF/RDFS/D
  model theory.  We use a *weak* interpretation that keeps only the semantic
  conditions our witnesses rely on: IRIs denote domain elements, a well-typed
  numeric literal denotes its value (the D-interpretation condition
  IL("s"^^d) = L2V(d)(s), and condition 6 of common RIF-RDF interpretations),
  and, for RDF, the axiomatic triples `rdf:_n rdf:type rdf:Property` hold.
  Every RDF-, RDFS-, D-interpretation (resp. common RIF-RDF interpretation)
  restricts to such a weak interpretation, so every weak entailment proved here is
  also a genuine entailment of the regime (fewer models => more entailments).
  Our theorems only use this sound direction.

  Zero external dependencies; no sorry / axiom / native_decide.
-/

namespace Owl2Verify.SemWeb.SparqlEntailment

/-! ## RDF terms, triples, graphs -/

/-- RDF terms.
  * `iri n`     : ordinary IRI number `n`.
  * `cm n`      : the container-membership IRI `rdf:_n` (n ≥ 1 intended).
  * `bnode n`   : blank node.
  * `lit d z v` : a typed literal of a numeric XSD datatype `d`
                  (0 = xsd:decimal, 1 = xsd:integer) whose lexical form is
                  `z` leading zeros followed by the decimal digits of `v`
                  (we use `v ≥ 1`).  Its value is `v`.  Distinct `(d,z,v)` are
                  distinct literals (distinct lexical forms or datatypes).
  Modelling simplification: only non-negative integer values are represented;
  that suffices for all witnesses. -/
inductive Term where
  | iri (n : Nat)
  | cm (n : Nat)
  | bnode (n : Nat)
  | lit (d : Nat) (z : Nat) (v : Nat)
  deriving DecidableEq, Repr

/-- Fixed IRIs used in the witnesses. -/
def rdfType : Term := .iri 0
def rdfProperty : Term := .iri 1
def exS : Term := .iri 2
def exP : Term := .iri 3
def exQ : Term := .iri 4

abbrev Triple := Term × Term × Term
abbrev Graph := List Triple

def Term.isBNode : Term → Bool
  | .bnode _ => true
  | _ => false

def Term.isLit : Term → Bool
  | .lit _ _ _ => true
  | _ => false

def Term.isIRI : Term → Bool
  | .iri _ => true
  | .cm _ => true
  | _ => false

/-- RDF well-formedness of a triple: subject not a literal, predicate an IRI. -/
def wellFormed (t : Triple) : Bool := !t.1.isLit && t.2.1.isIRI

def groundT (t : Triple) : Bool := !t.1.isBNode && !t.2.1.isBNode && !t.2.2.isBNode

/-- Terms occurring in a graph. -/
def termsOf (G : Graph) : List Term := G.flatMap fun t => [t.1, t.2.1, t.2.2]

/-! ## Weak interpretations and entailment -/

/-- Weak interpretation over domain `D`: `val v` is the data value `v`
  (the denotation of every well-typed numeric literal with value `v`,
  whatever its datatype and lexical form), `ext s p o` is the triple relation. -/
structure Interp (D : Type) where
  iri : Nat → D
  cm : Nat → D
  val : Nat → D
  ext : D → D → D → Prop

/-- Denotation of a term under a blank-node assignment. -/
def den {D : Type} (I : Interp D) (A : Nat → D) : Term → D
  | .iri n => I.iri n
  | .cm n => I.cm n
  | .bnode n => A n
  | .lit _ _ v => I.val v

def holds {D : Type} (I : Interp D) (A : Nat → D) (t : Triple) : Prop :=
  I.ext (den I A t.1) (den I A t.2.1) (den I A t.2.2)

/-- Simple-style satisfaction: some assignment of the blank nodes satisfies all triples. -/
def sat {D : Type} (I : Interp D) (G : Graph) : Prop :=
  ∃ A : Nat → D, ∀ t ∈ G, holds I A t

/-- The RDF axiomatic triples `rdf:_n rdf:type rdf:Property` (n ≥ 1). -/
def rdfAxioms {D : Type} (I : Interp D) : Prop :=
  ∀ n, I.ext (I.cm (n + 1)) (I.iri 0) (I.iri 1)

/-- Weak datatype entailment (sound under-approximation of D-entailment and of
  RIF-Simple entailment of a combination with an empty rule set; see header). -/
def entailsD (G H : Graph) : Prop :=
  ∀ (D : Type) (I : Interp D), sat I G → sat I H

/-- Weak RDF entailment (sound under-approximation of RDF entailment: every RDF
  interpretation satisfies the axiomatic triples). -/
def entailsRDF (G H : Graph) : Prop :=
  ∀ (D : Type) (I : Interp D), rdfAxioms I → sat I G → sat I H

/-! ## Basic graph patterns, solution mappings, pattern instance mappings -/

/-- Pattern terms: an RDF term (possibly a BGP blank node) or a variable. -/
inductive PTerm where
  | t (x : Term)
  | v (n : Nat)
  deriving DecidableEq, Repr

abbrev PTriple := PTerm × PTerm × PTerm
abbrev BGP := List PTriple

/-- `P(x) = μ(σ(x))`: blank nodes of the BGP are replaced by `σ`, variables by `μ`
  (μ is total here; `dom(μ) = V(BGP)` is implicit since only variables of the BGP
  are ever looked up). -/
def instT (μ σ : Nat → Term) : PTerm → Term
  | .t (.bnode b) => σ b
  | .t x => x
  | .v n => μ n

def inst (μ σ : Nat → Term) (B : BGP) : Graph :=
  B.map fun p => (instT μ σ p.1, instT μ σ p.2.1, instT μ σ p.2.2)

def varsOf (B : BGP) : List Nat :=
  B.flatMap fun p => [p.1, p.2.1, p.2.2].filterMap fun
    | .v n => some n
    | _ => none

/-! ### Skolemization.
  In all witnesses below the scoping graph SG is ground, so the Skolemization
  `sk` of SG (a map from the blank nodes of SG to fresh IRIs) is the empty map,
  `sk(SG) = SG`, and `sk(P(BGP)) = P(BGP)`; condition (C1) then reads
  "P(BGP) is ground and entailed by SG".  We state this specialisation directly. -/

/-! ## SE-1: the D-entailment regime (Section 5.1) -/

/-- Canonical literal for a numeric literal: datatype xsd:decimal (the primitive
  type, as Section 5.1 suggests), canonical lexical form (no leading zeros,
  XSD 1.1). -/
def canon : Term → Term
  | .lit _ _ v => .lit 0 0 v
  | x => x

/-- `Lit(SG)`: canonical literals of all literals occurring in SG. -/
def LitSG (SG : Graph) : List Term :=
  (termsOf SG).filter Term.isLit |>.map canon

/-- Condition (C2) of the D-entailment regime, transcribed:
  "For each variable x in V(BGP), if μ(x) is a literal with "lc"^^dc the canonical
   literal for μ(x), then "lc"^^dc is in Lit(SG) and μ(x) occurs in SG or in
   dV-Minus otherwise."  `dVMinus` is the (finite) list of vocabulary IRIs. -/
def C2_D (dVMinus : List Term) (SG : Graph) (B : BGP) (μ : Nat → Term) : Prop :=
  ∀ x ∈ varsOf B,
    (μ x).isLit = true ∧ canon (μ x) ∈ LitSG SG ∨
    (μ x).isLit = false ∧ (μ x ∈ termsOf SG ∨ μ x ∈ dVMinus)

/-- A solution under the D-entailment regime for a BGP without blank nodes over a
  ground SG (σ irrelevant): possible solution (well-formed, entailed) + (C1) + (C2). -/
def solD (dVMinus : List Term) (SG : Graph) (B : BGP) (μ : Nat → Term) : Prop :=
  let PB := inst μ (fun _ => .iri 0) B
  (∀ t ∈ PB, wellFormed t = true) ∧ entailsD SG PB ∧          -- possible solution
  (∀ t ∈ PB, groundT t = true) ∧ entailsD SG PB ∧             -- (C1)
  C2_D dVMinus SG B μ                                          -- (C2)

/-- The witness graph `ex:s ex:p "100"^^xsd:decimal`. -/
def SG1 : Graph := [(exS, exP, .lit 0 0 100)]

/-- The BGP `ex:s ex:p ?x` (variable number 0). -/
def BGP1 : BGP := [(.t exS, .t exP, .v 0)]

/-- `μ_n(?x) = "0…0100"^^xsd:decimal` with `n` leading zeros. -/
def muD (n : Nat) : Nat → Term := fun _ => .lit 0 n 100

theorem entails_lexical_variant (n : Nat) :
    entailsD SG1 [(exS, exP, .lit 0 n 100)] := by
  intro D I ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro t ht
  simp at ht
  subst ht
  exact hA (exS, exP, .lit 0 0 100) (by simp [SG1])

/-- SE-1 (main): every `μ_n` satisfies the D-entailment regime's table definition
  (possible solution, (C1), (C2) as written), for any vocabulary `dVMinus`.
  The Section 5.1 prose canonicity sentence is not part of `solD`. -/
theorem D_regime_every_variant_is_solution (dVMinus : List Term) (n : Nat) :
    solD dVMinus SG1 BGP1 (muD n) := by
  have hE : entailsD SG1 (inst (muD n) (fun _ => .iri 0) BGP1) := by
    simpa [inst, BGP1, instT, muD, exS, exP] using entails_lexical_variant n
  refine ⟨?_, hE, ?_, hE, ?_⟩
  · intro t ht; simp [inst, BGP1, instT, muD, exS, exP] at ht; subst ht; rfl
  · intro t ht; simp [inst, BGP1, instT, muD, exS, exP] at ht; subst ht; rfl
  · intro x hx
    left
    refine ⟨rfl, ?_⟩
    show Term.lit 0 0 100 ∈ LitSG SG1
    decide

/-- The family `μ_n` is injective: infinitely many distinct solutions. -/
theorem muD_injective : Function.Injective (fun n => muD n 0) := by
  intro a b h
  simp [muD] at h
  exact h

/-- SE-1 (headline): under the table condition (C2) alone, the D-entailment answer
  set for `ex:s ex:p ?x` over SG1 is infinite — an injective ℕ-indexed family of
  solutions.  (With the 5.1 prose canonicity requirement added, see `C2_fixed_*`,
  only μ_0 survives.) -/
theorem D_regime_infinite_answers (dVMinus : List Term) :
    ∃ f : Nat → (Nat → Term),
      Function.Injective (fun n => f n 0) ∧ ∀ n, solD dVMinus SG1 BGP1 (f n) :=
  ⟨muD, muD_injective, D_regime_every_variant_is_solution dVMinus⟩

/-- The prose of Section 5.1 ("all literals in solutions must be the canonical
  representation") is violated by every μ_n with n ≥ 1. -/
theorem D_regime_solutions_not_canonical (n : Nat) (h : 0 < n) :
    canon (muD n 0) ≠ muD n 0 := by
  intro heq
  simp [canon, muD] at heq
  omega

/-- Repaired (C2), as the prose intends and as the RDF-Based regime writes it:
  a literal binding must itself be in Lit(SG). -/
def C2_fixed (dVMinus : List Term) (SG : Graph) (B : BGP) (μ : Nat → Term) : Prop :=
  ∀ x ∈ varsOf B,
    (μ x).isLit = true ∧ μ x ∈ LitSG SG ∨
    (μ x).isLit = false ∧ (μ x ∈ termsOf SG ∨ μ x ∈ dVMinus)

/-- Under the repaired condition every binding lies in a fixed finite list. -/
theorem C2_fixed_finite (dVMinus : List Term) (SG : Graph) (B : BGP) (μ : Nat → Term)
    (h : C2_fixed dVMinus SG B μ) :
    ∀ x ∈ varsOf B, μ x ∈ LitSG SG ++ termsOf SG ++ dVMinus := by
  intro x hx
  rcases h x hx with ⟨_, h1⟩ | ⟨_, h2⟩
  · simp [h1]
  · rcases h2 with h2 | h2 <;> simp [h2]

/-- Under the repaired condition only μ_0 survives among the μ_n. -/
theorem C2_fixed_rejects_variants (dVMinus : List Term) (n : Nat) (h : 0 < n) :
    ¬ C2_fixed dVMinus SG1 BGP1 (muD n) := by
  intro hc
  have := hc 0 (by simp [varsOf, BGP1])
  rcases this with ⟨_, hm⟩ | ⟨hl, _⟩
  · have hL : LitSG SG1 = [Term.lit 0 0 100] := by decide
    rw [hL] at hm
    simp [muD] at hm
    omega
  · simp [muD, Term.isLit] at hl

/-! ## SE-2: multiplicity counts σ, which (C2) never restricts (RDF regime, Section 2) -/

/-- RDF-regime test for one pattern instance mapping `P = (μ, σ)` over a ground SG:
  possible-solution part (well-formed, RDF-entailed) and (C1) (ground, entailed by
  sk(SG) = SG).  (C2) constrains only `μ` on V(BGP); for a BGP without variables it
  is vacuous, so it is omitted.  The multiplicity of μ is "the maximal number of
  distinct RDF instance mappings σ" passing this test. -/
def qualifiesRDF (SG : Graph) (B : BGP) (μ σ : Nat → Term) : Prop :=
  let PB := inst μ σ B
  (∀ t ∈ PB, wellFormed t = true) ∧ entailsRDF SG PB ∧
  (∀ t ∈ PB, groundT t = true) ∧ entailsRDF SG PB

/-- BGP `{ _:b rdf:type rdf:Property }` (one BGP blank node, no variables). -/
def BGP2 : BGP := [(.t (.bnode 0), .t rdfType, .t rdfProperty)]

def sigmaN (n : Nat) : Nat → Term := fun _ => .cm (n + 1)

theorem BGP2_has_no_variables : varsOf BGP2 = [] := by decide

/-- SE-2 (headline): over the *empty* graph, infinitely many distinct σ qualify for
  the empty solution mapping, so "the maximal number of distinct RDF instance
  mappings σ" does not exist; the multiplicity of the single solution is infinite. -/
theorem RDF_multiplicity_unbounded (μ : Nat → Term) :
    Function.Injective (fun n => sigmaN n 0) ∧
    ∀ n, qualifiesRDF [] BGP2 μ (sigmaN n) := by
  refine ⟨?_, ?_⟩
  · intro a b h; simp [sigmaN] at h; exact h
  · intro n
    have hE : entailsRDF [] (inst μ (sigmaN n) BGP2) := by
      intro D I hax _
      refine ⟨fun _ => I.iri 0, ?_⟩
      intro t ht
      simp [inst, BGP2, instT, sigmaN, rdfType, rdfProperty] at ht
      subst ht
      exact hax n
    refine ⟨?_, hE, ?_, hE⟩
    · intro t ht; simp [inst, BGP2, instT, sigmaN, rdfType, rdfProperty] at ht; subst ht; rfl
    · intro t ht; simp [inst, BGP2, instT, sigmaN, rdfType, rdfProperty] at ht; subst ht; rfl

/-- Consequently no natural number bounds the number of qualifying σ. -/
theorem RDF_multiplicity_no_maximum (μ : Nat → Term) (m : Nat) :
    ∃ L : List Nat, L.length = m + 1 ∧
      (∀ i ∈ L, ∀ j ∈ L, sigmaN i 0 = sigmaN j 0 → i = j) ∧
      ∀ i ∈ L, qualifiesRDF [] BGP2 μ (sigmaN i) := by
  refine ⟨List.range (m + 1), by simp, ?_, ?_⟩
  · intro i _ j _ h; exact (RDF_multiplicity_unbounded μ).1 h
  · intro i _; exact (RDF_multiplicity_unbounded μ).2 i

/-- The same phenomenon under D-entailment without any axiomatic triple:
  BGP `{ ex:s ex:p _:b }` over SG1; σ ranges over lexical variants of 100. -/
def BGP3 : BGP := [(.t exS, .t exP, .t (.bnode 0))]

def qualifiesD (SG : Graph) (B : BGP) (μ σ : Nat → Term) : Prop :=
  let PB := inst μ σ B
  (∀ t ∈ PB, wellFormed t = true) ∧ entailsD SG PB ∧
  (∀ t ∈ PB, groundT t = true) ∧ entailsD SG PB

theorem D_multiplicity_unbounded (μ : Nat → Term) :
    ∀ n, qualifiesD SG1 BGP3 μ (muD n) := by
  intro n
  have hE : entailsD SG1 (inst μ (muD n) BGP3) := by
    simpa [inst, BGP3, instT, muD, exS, exP] using entails_lexical_variant n
  refine ⟨?_, hE, ?_, hE⟩
  · intro t ht; simp [inst, BGP3, instT, muD, exS, exP] at ht; subst ht; rfl
  · intro t ht; simp [inst, BGP3, instT, muD, exS, exP] at ht; subst ht; rfl

/-! ## SE-3: the RIF Core regime (Section 8.1) has no finiteness condition -/

/-- RIF-Simple solution (Section 8.1), for a ground SG and a BGP without blank
  nodes: "sk(P(BGP)) are ground, well-formed RDF triples that are RIF-Simple
  entailed by the RIF-RDF combination".  Entailment by the combination of SG with
  an *empty* safe rule set is modelled by `entailsD`: condition 6 of common
  RIF-RDF interpretations, IL((s,d)) = IC("s"^^d), makes value-equal well-typed
  literals of the RIF-required datatype xsd:integer co-denote. -/
def solRIF (SG : Graph) (B : BGP) (μ : Nat → Term) : Prop :=
  let PB := inst μ (fun _ => .iri 0) B
  (∀ t ∈ PB, wellFormed t = true) ∧ (∀ t ∈ PB, groundT t = true) ∧ entailsD SG PB

/-- `ex:s ex:p "1"^^xsd:integer`. -/
def SGrif : Graph := [(exS, exP, .lit 1 0 1)]

def muRIF (n : Nat) : Nat → Term := fun _ => .lit 1 n 1

/-- SE-3 (headline): infinitely many distinct RIF-regime solutions
  ("1", "01", "001", ... ^^xsd:integer) for `ex:s ex:p ?x`. -/
theorem RIF_regime_infinite_answers :
    Function.Injective (fun n => muRIF n 0) ∧ ∀ n, solRIF SGrif BGP1 (muRIF n) := by
  refine ⟨?_, ?_⟩
  · intro a b h; simp [muRIF] at h; exact h
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro t ht; simp [inst, BGP1, instT, muRIF, exS, exP] at ht; subst ht; rfl
    · intro t ht; simp [inst, BGP1, instT, muRIF, exS, exP] at ht; subst ht; rfl
    · intro D I ⟨A, hA⟩
      refine ⟨A, ?_⟩
      intro t ht
      simp [inst, BGP1, instT, muRIF, exS, exP] at ht
      subst ht
      exact hA (exS, exP, .lit 1 0 1) (by simp [SGrif])

/-! ## SE-4: SPARQL Update, blank nodes in INSERT templates with duplicate solutions
  Two readings of Sections 4.2.3-4.2.4; neither is claimed to be forced by the text. -/

/-- A solution of the WHERE clause binds `?v` to a value (we only need one variable).
  Solution sequences are lists (multisets with order). -/
abbrev Sol := Nat

/-- Template `{ _:x ex:q ?v }` instantiated with blank node `b` and solution `μ`. -/
def templ (b : Nat) (μ : Sol) : Triple := (.bnode b, exQ, .lit 1 0 μ)

/-- Reading A (set reading) of Section 4.2.3/4.2.4: Dataset(QuadPattern, P, DS, GS) is
  the union over the *set* `{ Dataset(QuadPattern, μ, DS, GS) | μ in eval'(DS(DG), P) }`,
  with sk_μ "unique to the current update request and to each μ" read as a function
  of μ.  We take sk_μ(_:x) = bnode (1000 + μ), injective in μ. -/
def insertSetReading (sols : List Sol) : Graph := sols.map fun μ => templ (1000 + μ) μ

/-- Reading B (multiset / CONSTRUCT-aligned reading; Section 3.1.3: blank nodes in
  INSERT "operate similarly to blank nodes in the template of a CONSTRUCT query";
  Query 16.2: "taking each query solution in the solution sequence"): one fresh
  blank node per element of the sequence; position i gets bnode (1000 + i). -/
def insertMultisetReading (sols : List Sol) : Graph :=
  (List.range sols.length).zip sols |>.map fun (i, μ) => templ (1000 + i) μ

/-- `INSERT { _:x ex:q ?v } WHERE { { SELECT ?v { ?s ex:p ?v } } }` over
  `{ex:a ex:p 1 . ex:b ex:p 1}` gives the solution sequence [1, 1]. -/
def dupSols : List Sol := [1, 1]

/-- SE-4 (headline): the two readings diverge — reading A inserts exactly one distinct
  triple (all instantiated triples coincide), reading B inserts two distinct triples
  with distinct fresh blank nodes. -/
theorem update_insert_two_readings_differ :
    (∀ t ∈ insertSetReading dupSols, t = templ 1001 1) ∧
    templ 1000 1 ∈ insertMultisetReading dupSols ∧ templ 1001 1 ∈ insertMultisetReading dupSols ∧
    templ 1000 1 ≠ templ 1001 1 := by
  decide

/-!
## Headline theorems
* `D_regime_infinite_answers`          (SE-1, table condition alone)
* `D_regime_solutions_not_canonical`   (SE-1, prose vs formal)
* `C2_fixed_finite`, `C2_fixed_rejects_variants` (SE-1 repair)
* `RDF_multiplicity_unbounded`, `RDF_multiplicity_no_maximum` (SE-2)
* `D_multiplicity_unbounded`           (SE-2, D variant)
* `RIF_regime_infinite_answers`        (SE-3)
* `update_insert_two_readings_differ`  (SE-4, two readings)
-/

end Owl2Verify.SemWeb.SparqlEntailment
