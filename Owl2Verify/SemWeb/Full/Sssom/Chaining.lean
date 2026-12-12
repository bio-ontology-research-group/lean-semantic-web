import Owl2Verify.SemWeb.Full.Sssom.Owl
/-!
  Owl2Verify.SemWeb.Full.Sssom.Chaining

  "Applying Chaining Rules" (chaining-rules, listed among the supporting functions) and
  "Inference" (inference): mapping quadruples, the transitivity rule T1, the role-chain rules
  RCE1, RCE2 and the rules RCE-N1..N4 "left to a reasoner", the inverse rules RI1..RI5, the
  generalisation rules RG1, RG2; the justification and `derived_from` of inferred records.

  * `Derives` is the rule set as an inductive relation; `chainStep` applies the rules the tool
    is meant to apply (T, RCE1, RCE2, RI, RG; not RCE-N) once, executably, and
    `chainStep_sound` shows that everything it returns is derivable.
  * Soundness under the OWL reading: T1 for `owl:equivalentClass` and `rdfs:subClassOf`, and
    RCE-N1, RCE-N2, are valid in every interpretation (`*_sound`).
  * The examples T1-EX and the inference page's chaining and inversion are checked.

  Choice: the rules are stated over positive quadruples (the page does not mention the
  predicate modifier); the negative chaining of the inference page is a separate rule
  `negChain` (see Observations).
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-- A mapping quadruple: subject, predicate, object, and whether the predicate is negated
(`predicate_modifier: Not`). -/
structure Quad where
  s : String
  p : String
  o : String
  neg : Bool := false
  deriving DecidableEq, Repr

namespace Pred
def exact := "skos:exactMatch"
def narrow := "skos:narrowMatch"
def broad := "skos:broadMatch"
def close := "skos:closeMatch"
def related := "skos:relatedMatch"
def eqClass := "owl:equivalentClass"
def eqProp := "owl:equivalentProperty"
def subClass := "rdfs:subClassOf"
def subProp := "rdfs:subPropertyOf"
def sameAs := "owl:sameAs"
end Pred

/-- "We consider the following predicates transitive". -/
def transitivePreds : List String :=
  [Pred.exact, Pred.narrow, Pred.broad, Pred.eqClass, Pred.eqProp, Pred.subClass, Pred.subProp,
   Pred.sameAs]

/-- "Predicates we do not consider transitive include". -/
def nonTransitivePreds : List String :=
  [Pred.related, "oboInOwl:hasDbXref", Pred.close, "rdfs:seeAlso", "rdf:type"]

/-- "Predicates applicable in transitity rules" of the role chains. -/
def roleChainPreds : List String := [Pred.narrow, Pred.broad, Pred.close, Pred.related]

/-- The inverse pairs of RI1..RI5. -/
def inversePairs : List (String × String) :=
  [(Pred.narrow, Pred.broad), (Pred.broad, Pred.narrow),
   ("semapv:crossSpeciesExactMatch", "semapv:crossSpeciesExactMatch"),
   ("semapv:crossSpeciesNarrowMatch", "semapv:crossSpeciesBroadMatch"),
   ("semapv:crossSpeciesBroadMatch", "semapv:crossSpeciesNarrowMatch")]

/-- The generalisation pairs RG1, RG2, with the predicate names as written. -/
def generalisationPairs : List (String × String) :=
  [("owl:equivalentTo", Pred.exact), ("owl:subClassOf", Pred.broad)]

/-- Positive quadruple. -/
def pos (s p o : String) : Quad := ⟨s, p, o, false⟩

/-- The rules, as a derivation relation over a set of quadruples `M`. -/
inductive Derives (M : List Quad) : Quad → Prop
  | given (q : Quad) : q ∈ M → Derives M q
  /-- T1: `(:A)-[p]->(:B)-[p]->(:C)` → `(:A)-[p]->(:C)` for transitive `p`. -/
  | t1 (a b c p : String) : p ∈ transitivePreds → Derives M (pos a p b) → Derives M (pos b p c) →
      Derives M (pos a p c)
  /-- RCE1: `(:A)-[skos:exactMatch|owl:equivalentClass]->(:B)-[p]->(:C)` → `(:A)-[p]->(:C)`. -/
  | rce1 (a b c e p : String) : e ∈ [Pred.exact, Pred.eqClass] → p ∈ roleChainPreds →
      Derives M (pos a e b) → Derives M (pos b p c) → Derives M (pos a p c)
  /-- RCE2: `(:A)-[p]->(:B)-[skos:exactMatch]->(:C)` → `(:A)-[p]->(:C)`. -/
  | rce2 (a b c p : String) : p ∈ roleChainPreds → Derives M (pos a p b) →
      Derives M (pos b Pred.exact c) → Derives M (pos a p c)
  /-- RI1..RI5: `(:A)-[r]->(:B)` → `(:B)-[r']->(:A)`. -/
  | inv (a b r r' : String) : (r, r') ∈ inversePairs → Derives M (pos a r b) → Derives M (pos b r' a)
  /-- RG1, RG2: weaken a mapping. -/
  | gen (a b r r' : String) : (r, r') ∈ generalisationPairs → Derives M (pos a r b) →
      Derives M (pos a r' b)

/-- RCE-N1..N4: "The following rules hold true, but will be left to a reasoner to be inferred". -/
inductive ReasonerOnly (M : List Quad) : Quad → Prop
  | n1 (a b c : String) : pos a Pred.eqClass b ∈ M → pos b Pred.subClass c ∈ M → ReasonerOnly M (pos a Pred.subClass c)
  | n2 (a b c : String) : pos a Pred.subClass b ∈ M → pos b Pred.eqClass c ∈ M → ReasonerOnly M (pos a Pred.subClass c)
  | n3 (a b c : String) : pos a Pred.eqProp b ∈ M → pos b Pred.subProp c ∈ M → ReasonerOnly M (pos a Pred.subProp c)
  | n4 (a b c : String) : pos a Pred.subProp b ∈ M → pos b Pred.eqProp c ∈ M → ReasonerOnly M (pos a Pred.subProp c)

/-- The negative chaining of the inference page's "Example with Negative Mappings":
`A exactMatch B` and `B NOT exactMatch C` give `A NOT exactMatch C`. -/
def negChain (q1 q2 : Quad) : Option Quad :=
  if !q1.neg && q1.p == Pred.exact && q2.neg && q2.p == Pred.exact && q1.o == q2.s
  then some ⟨q1.s, Pred.exact, q2.o, true⟩ else none

/-! ## One application step -/

/-- One-step consequences of a list of quadruples under T1, RCE1, RCE2, RI, RG. -/
def chainStep (M : List Quad) : List Quad :=
  let P := M.filter (fun q => !q.neg)
  (P.flatMap fun q1 => P.filterMap fun q2 =>
      if q1.o == q2.s && q1.p == q2.p && transitivePreds.contains q1.p then some (pos q1.s q1.p q2.o)
      else none) ++
  (P.flatMap fun q1 => P.filterMap fun q2 =>
      if q1.o == q2.s && [Pred.exact, Pred.eqClass].contains q1.p && roleChainPreds.contains q2.p
      then some (pos q1.s q2.p q2.o) else none) ++
  (P.flatMap fun q1 => P.filterMap fun q2 =>
      if q1.o == q2.s && roleChainPreds.contains q1.p && q2.p == Pred.exact
      then some (pos q1.s q1.p q2.o) else none) ++
  (P.flatMap fun q => inversePairs.filterMap fun (r, r') =>
      if q.p == r then some (pos q.o r' q.s) else none) ++
  (P.flatMap fun q => generalisationPairs.filterMap fun (r, r') =>
      if q.p == r then some (pos q.s r' q.o) else none)

theorem pos_of_filter {M : List Quad} {q : Quad} (h : q ∈ M.filter (fun q => !q.neg)) :
    Derives M (pos q.s q.p q.o) := by
  simp only [List.mem_filter, Bool.not_eq_true'] at h
  have : q = pos q.s q.p q.o := by cases q; simp_all [pos]
  rw [← this]; exact .given _ h.1

/-- Everything `chainStep` returns is derivable by the rules. -/
theorem chainStep_sound (M : List Quad) : ∀ q ∈ chainStep M, Derives M q := by
  intro q hq
  simp only [chainStep, List.mem_append, List.mem_flatMap, List.mem_filterMap] at hq
  rcases hq with (((h | h) | h) | h) | h
  · obtain ⟨q1, h1, q2, h2, he⟩ := h
    split at he
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨⟨ho, hp⟩, ht⟩ := hc
      cases he
      have d1 := pos_of_filter h1; have d2 := pos_of_filter h2
      rw [← ho, ← hp] at d2
      exact .t1 _ _ _ _ ht d1 d2
    · cases he
  · obtain ⟨q1, h1, q2, h2, he⟩ := h
    split at he
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨⟨ho, he1⟩, hr⟩ := hc
      cases he
      have d1 := pos_of_filter h1; have d2 := pos_of_filter h2
      rw [ho] at d1
      exact .rce1 _ _ _ _ _ he1 hr d1 d2
    · cases he
  · obtain ⟨q1, h1, q2, h2, he⟩ := h
    split at he
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
      obtain ⟨⟨ho, hr⟩, hx⟩ := hc
      cases he
      have d1 := pos_of_filter h1; have d2 := pos_of_filter h2
      rw [← ho, hx] at d2
      exact .rce2 _ _ _ _ hr d1 d2
    · cases he
  · obtain ⟨q1, h1, ⟨r, r'⟩, hr, he⟩ := h
    split at he
    · rename_i hc; simp only [beq_iff_eq] at hc
      cases he
      have d1 := pos_of_filter h1
      rw [hc] at d1
      exact .inv _ _ _ _ hr d1
    · cases he
  · obtain ⟨q1, h1, ⟨r, r'⟩, hr, he⟩ := h
    split at he
    · rename_i hc; simp only [beq_iff_eq] at hc
      cases he
      have d1 := pos_of_filter h1
      rw [hc] at d1
      exact .gen _ _ _ _ hr d1
    · cases he

/-! ## Soundness under the OWL reading -/

/-- The OWL reading of a positive class-level quadruple. -/
def classMeaning (I : Interp) (q : Quad) : Prop :=
  if q.p = Pred.eqClass then ∀ x, I.cls q.s x ↔ I.cls q.o x
  else if q.p = Pred.subClass then ∀ x, I.cls q.s x → I.cls q.o x
  else True

/-- T1 for `owl:equivalentClass` is valid. -/
theorem t1_equivalentClass_sound (I : Interp) (a b c : String)
    (h1 : ∀ x, I.cls a x ↔ I.cls b x) (h2 : ∀ x, I.cls b x ↔ I.cls c x) :
    ∀ x, I.cls a x ↔ I.cls c x := fun x => (h1 x).trans (h2 x)

/-- T1 for `rdfs:subClassOf` is valid. -/
theorem t1_subClassOf_sound (I : Interp) (a b c : String)
    (h1 : ∀ x, I.cls a x → I.cls b x) (h2 : ∀ x, I.cls b x → I.cls c x) :
    ∀ x, I.cls a x → I.cls c x := fun x h => h2 x (h1 x h)

/-- RCE-N1 ("hold true"): A ≡ B, B ⊑ C ⊨ A ⊑ C. -/
theorem rceN1_sound (I : Interp) (a b c : String)
    (h1 : ∀ x, I.cls a x ↔ I.cls b x) (h2 : ∀ x, I.cls b x → I.cls c x) :
    ∀ x, I.cls a x → I.cls c x := fun x h => h2 x ((h1 x).1 h)

/-- RCE-N2 ("hold true"): A ⊑ B, B ≡ C ⊨ A ⊑ C. -/
theorem rceN2_sound (I : Interp) (a b c : String)
    (h1 : ∀ x, I.cls a x → I.cls b x) (h2 : ∀ x, I.cls b x ↔ I.cls c x) :
    ∀ x, I.cls a x → I.cls c x := fun x h => (h2 x).1 (h1 x h)

/-! ## Examples -/

/-- T1-EX: `(:A)-[skos:broadMatch]->(:B)-[skos:broadMatch]->(:C)` → `(:A)-[skos:broadMatch]->(:C)`. -/
theorem t1_example : pos "A" Pred.broad "C" ∈ chainStep [pos "A" Pred.broad "B", pos "B" Pred.broad "C"] := by
  decide +kernel

/-- RI1: a narrow match walks back as a broad match. -/
example : pos "B" Pred.broad "A" ∈ chainStep [pos "A" Pred.narrow "B"] := by decide +kernel

/-- Non-transitive predicates do not chain (here `skos:closeMatch`). -/
example : pos "A" Pred.close "C" ∉ chainStep [pos "A" Pred.close "B", pos "B" Pred.close "C"] := by
  decide +kernel

/-- The inference page's chaining: `mesh:C000089 exactMatch CHEBI:28646` and
`CHEBI:28646 exactMatch cas:645-92-1` give `mesh:C000089 exactMatch cas:645-92-1`. -/
theorem inference_chain :
    pos "mesh:C000089" Pred.exact "cas:645-92-1" ∈
      chainStep [pos "mesh:C000089" Pred.exact "CHEBI:28646", pos "CHEBI:28646" Pred.exact "cas:645-92-1"] := by
  decide +kernel

/-- The inference page's inversion row (`CHEBI:28646 exactMatch mesh:C000089`, justification
`semapv:MappingInversion`) is not produced by the inverse rules, which exclude "the exact
predicates for which inverse rules are redundant". -/
theorem inference_inversion_not_a_rule :
    pos "CHEBI:28646" Pred.exact "mesh:C000089" ∉ chainStep [pos "mesh:C000089" Pred.exact "CHEBI:28646"] := by
  decide +kernel

/-- The negative example: `cas:92-83-1 exactMatch CHEBI:10057` and
`CHEBI:10057 NOT exactMatch mesh:C002563` give `cas:92-83-1 NOT exactMatch mesh:C002563`; the
chaining rules themselves (positive only) give nothing. -/
theorem inference_negative :
    negChain (pos "cas:92-83-1" Pred.exact "CHEBI:10057") ⟨"CHEBI:10057", Pred.exact, "mesh:C002563", true⟩ =
      some ⟨"cas:92-83-1", Pred.exact, "mesh:C002563", true⟩ ∧
    chainStep [pos "cas:92-83-1" Pred.exact "CHEBI:10057", ⟨"CHEBI:10057", Pred.exact, "mesh:C002563", true⟩] = [] := by
  decide +kernel

/-! ## Recording an inferred mapping -/

/-- "Inference via chaining ... should be tagged with semapv:MappingChaining as a justification";
"via mapping inversion ... semapv:MappingInversion"; `derived_from` lists the identifiers of
the quadruples used (how such identifiers are assigned is not prescribed: a parameter). -/
def inferredRecord (quadId : Quad → String) (q : Quad) (inversion : Bool) (from_ : List Quad) : Rec :=
  { slots := [(.subject_id, [.ref q.s]), (.predicate_id, [.ref q.p])] ++
      (if q.neg then [(.predicate_modifier, [.enum "Not"])] else []) ++
      [(.object_id, [.ref q.o]),
       (.mapping_justification, [.ref (if inversion then "semapv:MappingInversion" else "semapv:MappingChaining")]),
       (.derived_from, from_.map fun x => .ref (quadId x))] }

/-- The inferred records satisfy the justification pattern and the mapping rules. -/
example :
    justificationOk (inferredRecord (fun _ => "mapping:x") (pos "a:1" Pred.exact "b:1") false []) = true ∧
    justificationOk (inferredRecord (fun _ => "mapping:x") (pos "a:1" Pred.exact "b:1") true []) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Sssom
