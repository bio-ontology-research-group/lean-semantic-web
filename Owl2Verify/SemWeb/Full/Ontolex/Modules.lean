import Owl2Verify.SemWeb.Full.Ontolex.Semantics

/-!
  Owl2Verify.SemWeb.Full.Ontolex.Modules
  The normative content of Sections 3-8 that is stated in prose rather than in definition
  blocks: the "chain is equivalent" reading of 3.4, the predicate table and the reading of
  ontology mappings of 4.2-4.3, component order and phrase-structure yield of 5.2-5.3, the
  reification of translations of 6.2.2, the translation conditions of 6.2, the lime counts,
  ratios and formulas of 7.2 and 7.6, the language-consistency condition of 7.1, the
  publication scenarios of 7.7, the default inheritance of 8.1, and the mapping tables of
  7.5 and 9.1.
-/

namespace Owl2Verify.SemWeb.Full.Ontolex

open Term

/-! ## 3.3-3.4 denotes and the chain sense o reference -/

/-- 3.4: "The chain sense ∘ reference is equivalent to the property denotes introduced
    above."  (Stronger than the block's "PropertyChain: sense o reference", which only gives
    the inclusion `Ax.chain`; see Observations.) -/
def denotesEquivalence (I : Interp) : Prop :=
  ∀ x y, I.rel (.t denotes) x y ↔ chainRel I [.t sense, .t reference] x y

/-- 3.6: the analogous equivalence for evokes ("The lexical entry is said to evoke a
    particular lexical concept, similar to how a lexical entry denotes an ontology
    reference"); the block itself only gives the chain inclusion. -/
def evokesEquivalence (I : Interp) : Prop :=
  ∀ x y, I.rel (.t evokes) x y ↔ chainRel I [.t sense, .t isLexicalizedSenseOf] x y

/-- 3.3: "Properties in the model for linking to ontologies have an inverse property named as
    "is x-ed by"": the six (property, inverse) pairs. -/
def inversePairs : List (Term × Term) :=
  [(denotes, isDenotedBy), (sense, isSenseOf), (reference, isReferenceOf),
   (evokes, isEvokedBy), (lexicalizedSense, isLexicalizedSenseOf), (concept, isConceptOf)]

/-- Every pair is stated as an `InverseOf` axiom in the ontology. -/
theorem inversePairs_in_ontology :
    inversePairs.all (fun pq => ontology.contains (.inverse (.t pq.1) (.t pq.2))) = true := by
  decide +kernel

/-! ## 4.1 Syntactic frames -/

/-- 4.1: "if an external ontology is used to describe the type of arguments in more detail
    ... the external property used needs to be a sub-property of synArg."  `argProps` are the
    properties (synArg and those declared as its sub-properties by the external ontology, a
    parameter); every property linking a syntactic frame of `g` to a node typed
    SyntacticArgument must be one of them. -/
def frameArgPropsOk (argProps : List Node) (g : Graph) : Bool :=
  g.all fun t =>
    !(g.contains (ty t.s (.t SyntacticFrame)) && g.contains (ty t.o (.t SyntacticArgument)))
      || argProps.contains t.p

/-- The syntactic arguments of a frame, through the argument properties `argProps`. -/
def frameArgs (argProps : List Node) (g : Graph) (f : Node) : List Node :=
  dedup (g.filterMap fun t => if t.s = f ∧ argProps.contains t.p then some t.o else none)

/-! ## 4.2 Ontology mappings: the predicate table -/

/-- 4.2 table "Type / Predicate / Predicate Logic Notation / RDF Notation". -/
inductive PredType where
  | cls | property | individual
  deriving DecidableEq, Repr

/-- 4.2 table, column "Predicate": unary, binary, constant (null-ary). -/
def PredType.arity : PredType → Nat
  | .cls => 1 | .property => 2 | .individual => 0

/-- 4.2 table, the three rows verbatim (type, predicate, predicate logic, RDF notation). -/
def predicateTable : List (String × String × String × String) :=
  [("Class", "Unary predicate", "City(x)", "?x rdf:type dbo:City"),
   ("Object, Datatype or Annotation Property", "Binary predicate", "knows(x,y),",
    "?x foaf:knows ?y"),
   ("Individual", "Constant (null-ary predicate)", "London,", "dbr:London")]

/-- 4.2: the argument position a sub-property of ontoCorrespondence refers to:
    isA "the single argument of a class or unary predicate"; subjOfProp "the 1st argument or
    subject of a binary predicate"; objOfProp "the 2nd argument or object". -/
def correspondencePosition : Term → Option (PredType × Nat)
  | .isA => some (.cls, 1)
  | .subjOfProp => some (.property, 1)
  | .objOfProp => some (.property, 2)
  | _ => none

theorem correspondencePosition_within_arity :
    [isA, subjOfProp, objOfProp].all (fun t => match correspondencePosition t with
      | some (pt, k) => decide (1 ≤ k ∧ k ≤ pt.arity) | none => false) = true := by decide

/-! ## 4.2-4.3 The reading of an ontology mapping -/

/-- An atom of the logical reading: `unary r x` (r(x)), `binary r x y` (r(x,y)), `const r`
    (a reference with no bound argument). -/
inductive Atom where
  | unary (r x : Node)
  | binary (r x y : Node)
  | const (r : Node)
  deriving DecidableEq, Repr

/-- A reading: existentially quantified variables and a conjunction of atoms. -/
structure Reading where
  exists_ : List Node
  atoms : List Atom
  deriving DecidableEq, Repr

/-- Atoms contributed by one (sub)mapping `m` whose arguments are restricted to `keep`
    (4.2: isA binds the argument of a unary predicate, subjOfProp / objOfProp the 1st / 2nd
    argument of a binary predicate). -/
def mapAtoms (g : Graph) (keep : Node → Bool) (m : Node) : List Atom :=
  (objs g (.t reference) m).flatMap fun r =>
    let as := (objs g (.t isA) m).filter keep
    let ss := (objs g (.t subjOfProp) m).filter keep
    let os := (objs g (.t objOfProp) m).filter keep
    if !as.isEmpty then as.map (Atom.unary r)
    else if !ss.isEmpty || !os.isEmpty then
      ss.flatMap fun s => os.map fun o => Atom.binary r s o
    else [Atom.const r]

/-- Variables of an atom. -/
def Atom.vars : Atom → List Node
  | .unary _ x => [x]
  | .binary _ x y => [x, y]
  | .const _ => []

/-- The reading of mapping `m` for frame `f` with the optional arguments `omitted` left
    unrealised (Sections 4.2-4.3).  The text: a submap "relates a (complex) ontological
    mapping to a set of bindings that together bind the arguments of the involved
    predicates" (read as conjunction); "Indicating that an argument is optional means that it
    does not have to be realized syntactically in which case from a semantic point of view the
    corresponding argument of the ontological predicate is existentially quantifier over".
    Modelling choices (simplified): arguments bound in a mapping that belong to another frame
    of the entry are dropped (the "give" example binds the arguments of both frames in one
    submap); arguments that belong to no frame (the event variable of "give") and omitted
    optional arguments are existentially quantified; submaps are followed one level deep, as
    in every example. -/
def reading (argProps : List Node) (g : Graph) (frames : List Node) (f m : Node)
    (omitted : List Node) : Reading :=
  let mine := frameArgs argProps g f
  let allArgs := frames.flatMap (frameArgs argProps g)
  let keep : Node → Bool := fun a => mine.contains a || !allArgs.contains a
  let atoms := mapAtoms g keep m ++ (objs g (.t submap) m).flatMap (mapAtoms g keep)
  let vars := dedup (atoms.flatMap Atom.vars)
  ⟨vars.filter (fun v => !mine.contains v || omitted.contains v), atoms⟩

/-- Omitting an argument is allowed only for arguments marked `synsem:optional true` (4.3). -/
def omissionAllowed (g : Graph) (omitted : List Node) : Bool :=
  omitted.all fun a => g.contains ⟨a, .t optional, .bool true⟩

/-! ## 4.4 Conditions -/

/-- 4.4: "the propertyDomain or propertyRange properties do not modify in any way the
    ontological status or commitment of the corresponding property": no axiom of the
    ontology relates propertyDomain / propertyRange to rdfs:domain / rdfs:range; their only
    axioms are domain and range. -/
theorem conditions_do_not_commit :
    ontology.filter (fun a => a.about == .t propertyDomain || a.about == .t propertyRange) =
      axPropertyDomain ++ axPropertyRange := by decide +kernel

/-! ## 5.2-5.3 Components, order and phrase structure -/

/-- 5.2: "If we want to specify the order of the components, we can use the RDF properties
    rdf:_1, rdf:_2, etc. ... Note that the property constituent alone is not sufficient to
    specify the order of components."  The ordered constituents of `x`: `some` list if every
    constituent has exactly one position and positions are 1..n; `none` otherwise. -/
def orderedConstituents (g : Graph) (x : Node) : Option (List Node) :=
  let cs := objs g (.t constituent) x
  let ordered := (List.range cs.length).filterMap fun i =>
    match objs g (.e (.rdfN (i + 1))) x with
    | [c] => if cs.contains c then some c else none
    | _ => none
  if ordered.length = cs.length ∧ cs.all (ordered.contains ·) then some ordered else none

/-- 5.3: "each of the components represents a node in the phrase structure tree": the yield
    of a component, i.e. the corresponding entries / arguments of its leaves in order
    (fuel bounds the tree depth; modelling note).  A leaf is a component without
    constituents; its value is its correspondsTo target. -/
def phraseYield (g : Graph) : Nat → Node → Option (List Node)
  | 0, _ => none
  | fuel + 1, x =>
    if (objs g (.t constituent) x).isEmpty then some (objs g (.t correspondsTo) x)
    else match orderedConstituents g x with
      | none => none
      | some cs => (cs.mapM (phraseYield g fuel)).map List.flatten

/-! ## 6.1 Lexico-semantic relations -/

/-- The (source, target) pairs of reified relations of class `c` (6.1: "it is possible to
    create an individual that 'reifies' the relationship"). -/
def reifiedPairs (g : Graph) (c : Node) : List (Node × Node) :=
  dedup ((nodesOf g).filter (fun r => g.contains (ty r c)) |>.flatMap fun r =>
    (objs g (.t source) r).flatMap fun s => (objs g (.t target) r).map fun t => (s, t))

/-- Pairs of a direct property. -/
def directPairs (g : Graph) (p : Node) : List (Node × Node) :=
  dedup (g.filterMap fun t => if t.p = p then some (t.s, t.o) else none)

/-- Same set of pairs. -/
def samePairs (a b : List (Node × Node)) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-! ## 6.2 Translation -/

/-- 6.2.2: the translation property "is regarded as equivalent to the reification". -/
def translationEquivalence (I : Interp) : Prop :=
  ∀ x y, I.rel (.t translation) x y ↔
    ∃ r, I.inst (.t Translation) r ∧ I.rel (.t source) r x ∧ I.rel (.t target) r y

/-- Closed-world reading of the equivalence on a graph. -/
def translationEquivalenceCW (g : Graph) : Bool :=
  samePairs (directPairs g (.t translation)) (reifiedPairs g (.t Translation))

/-- The language(s) of an entry: its dct:language and lime:language values. -/
def entryLanguages (g : Graph) (e : Node) : List Node :=
  objs g (.e .dctLanguage) e ++ objs g (.t language) e

/-- 6.2 / 6.2.2: a translation relates "two lexical senses corresponding to two lexical
    entries in different languages": the entries of the two senses have no language value in
    common (and both have one). -/
def differentLanguages (g : Graph) (s1 s2 : Node) : Bool :=
  let l1 := (objs g (.t isSenseOf) s1).flatMap (entryLanguages g)
  let l2 := (objs g (.t isSenseOf) s2).flatMap (entryLanguages g)
  !l1.isEmpty && !l2.isEmpty && l1.all (fun l => !l2.contains l)

/-- 6.2.1 "Translation as shared reference": two entries whose senses have the same reference
    ("they are clearly translations as they have the same interpretation"). -/
def sharedReference (g : Graph) (e1 e2 : Node) : Bool :=
  (objs g (.t sense) e1).any fun s1 => (objs g (.t sense) e2).any fun s2 =>
    (objs g (.t reference) s1).any fun r => (objs g (.t reference) s2).contains r

/-- 6.2.3: the typed composition sense o translation o isSenseOf, from entry to entry (the
    reading under which "translatableAs" relates entries; see Observations). -/
def translatableAsTypedChain : List Node := [.t sense, .t translation, .t isSenseOf]

/-! ## 7.6 lime: counts and ratios over finite relations -/

/-- A non-negative ratio num/den (den = 0 means undefined). -/
structure Ratio where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

/-- `r` truncated to `k` decimal digits is m / 10^k. -/
def Ratio.truncatesTo (r : Ratio) (m k : Nat) : Bool :=
  r.den > 0 && m * r.den ≤ r.num * 10 ^ k && r.num * 10 ^ k < (m + 1) * r.den

/-- `r` rounded to `k` decimal digits is m / 10^k (|r − m/10^k| ≤ 1/2 · 10^−k). -/
def Ratio.roundsTo (r : Ratio) (m k : Nat) : Bool :=
  r.den > 0 &&
  (if r.num * 10 ^ k ≥ m * r.den then 2 * (r.num * 10 ^ k - m * r.den) ≤ r.den
   else 2 * (m * r.den - r.num * 10 ^ k) ≤ r.den)

/-- 7.6: "R ⊆ A × B": every pair is in A × B. -/
def relWithin {α β : Type} [DecidableEq α] [DecidableEq β] (R : List (α × β)) (A : List α)
    (B : List β) : Bool := R.all fun p => A.contains p.1 && B.contains p.2

/-- 7.6 "cardinality(Ri): the total number of pairs in the relation Ri". -/
def cardinality {α β : Type} [DecidableEq α] [DecidableEq β] (R : List (α × β)) : Nat :=
  (dedup R).length

/-- 7.6 "count(πA(Ri)) ... = |{a ∈ A | ∃ b ∈ B . (a,b) ∈ R}|". -/
def countA {α β : Type} [DecidableEq α] (R : List (α × β)) : Nat := (dedup (R.map Prod.fst)).length

/-- 7.6 "count(πB(Ri)) ... = |{b ∈ B | ∃ a ∈ A . (a,b) ∈ R}|". -/
def countB {α β : Type} [DecidableEq β] (R : List (α × β)) : Nat := (dedup (R.map Prod.snd)).length

/-- |A| for a finite set given as a list. -/
def card {α : Type} [DecidableEq α] (A : List α) : Nat := (dedup A).length

/-- 7.6 "coverageA(Ri) = |{a ∈ A | ∃ b ∈ B . (a,b) ∈ R}| / |A|". -/
def coverageA {α β : Type} [DecidableEq α] (R : List (α × β)) (A : List α) : Ratio :=
  ⟨countA R, card A⟩

/-- 7.6 "averageA(Ri) = |R| / |A|". -/
def averageA {α β : Type} [DecidableEq α] [DecidableEq β] (R : List (α × β)) (A : List α) :
    Ratio := ⟨cardinality R, card A⟩

/-- 7.6 "averageB(Ri) = |R| / |B|". -/
def averageB {α β : Type} [DecidableEq α] [DecidableEq β] (R : List (α × β)) (B : List β) :
    Ratio := ⟨cardinality R, card B⟩

/-- 7.6: the three relations. -/
inductive LimeRel where
  | Rlex | Rcon | Rlink
  deriving DecidableEq, Repr

/-- 7.6: the six measures. -/
inductive Measure where
  | cardinality | countA | countB | coverageA | averageA | averageB
  deriving DecidableEq, Repr

/-- 7.6 table: "Related Dataset" column. -/
def LimeRel.dataset : LimeRel → Term
  | .Rlex => LexicalizationSet | .Rcon => ConceptualizationSet | .Rlink => LexicalLinkset

/-- 7.6 table: the lime property for each (relation, measure), `none` for "---- N/A ----".
    Transcribed row by row. -/
def limeTable : LimeRel → Measure → Option Term
  | .Rlex, .cardinality => some lexicalizations
  | .Rlex, .countA => some references
  | .Rlex, .countB => some lexicalEntries
  | .Rlex, .coverageA => some percentage
  | .Rlex, .averageA => some avgNumOfLexicalizations
  | .Rlex, .averageB => none
  | .Rcon, .cardinality => some conceptualizations
  | .Rcon, .countA => some lexicalEntries
  | .Rcon, .countB => some concepts
  | .Rcon, .coverageA => none
  | .Rcon, .averageA => some avgAmbiguity
  | .Rcon, .averageB => some avgSynonymy
  | .Rlink, .cardinality => some links
  | .Rlink, .countA => some references
  | .Rlink, .countB => some concepts
  | .Rlink, .coverageA => some percentage
  | .Rlink, .averageA => some avgNumOfLinks
  | .Rlink, .averageB => none

/-- Every property in the table has its row's dataset in its domain (checked against the
    "Domain:" lines of the blocks). -/
def ceMentions : CE → Node → Bool
  | .named c, n => c == n
  | .union a b, n => ceMentions a n || ceMentions b n
  | _, _ => false

theorem limeTable_domains :
    [LimeRel.Rlex, .Rcon, .Rlink].all (fun r =>
      [Measure.cardinality, .countA, .countB, .coverageA, .averageA, .averageB].all fun m =>
        match limeTable r m with
        | none => true
        | some p => p.axioms.any fun a => match a with
          | .domain _ d => ceMentions d (.t r.dataset)
          | _ => false) = true := by decide +kernel

/-- 7.2 Figure 6: "avgNumOfLexicalizations = |LexicalizationSet| / |Ontology|". -/
def avgNumOfLexicalizationsFormula {α β : Type} [DecidableEq α] [DecidableEq β]
    (Rlex : List (α × β)) (O : List α) : Ratio := ⟨cardinality Rlex, card O⟩

/-- 7.2 Figure 7: "percentage = |{o ∈ Ontology | ∃ l : LexicalEntry(l) ∧ (o, l) ∈
    LexicalizationSet}| / |Ontology|" (a ratio, not multiplied by 100). -/
def percentageFormula {α β : Type} [DecidableEq α] [DecidableEq β]
    (Rlex : List (α × β)) (O : List α) (L : List β) : Ratio :=
  ⟨card ((Rlex.filter fun p => O.contains p.1 && L.contains p.2).map Prod.fst), card O⟩

/-- The formulas of Figures 6 and 7 agree with the table of 7.6 (averageA and coverageA). -/
theorem figure6_eq_averageA {α β : Type} [DecidableEq α] [DecidableEq β]
    (R : List (α × β)) (O : List α) : avgNumOfLexicalizationsFormula R O = averageA R O := rfl

/-- The lime statistics of the three relations (7.6), computed from finite sets. -/
structure LimeStats where
  lexicalizations : Nat
  references : Nat
  lexicalEntries : Nat
  percentage : Ratio
  avgNumOfLexicalizations : Ratio
  deriving DecidableEq, Repr

/-- 7.6: statistics of a lexicalization set Rlex ⊆ O × L. -/
def lexStats {α β : Type} [DecidableEq α] [DecidableEq β] (R : List (α × β)) (O : List α) :
    LimeStats :=
  ⟨cardinality R, countA R, countB R, coverageA R O, averageA R O⟩

/-- 7.6: statistics of a conceptualization set Rcon ⊆ L × C:
    (conceptualizations, lexicalEntries, concepts, avgAmbiguity, avgSynonymy). -/
def conStats {α β : Type} [DecidableEq α] [DecidableEq β] (R : List (α × β)) (L : List α)
    (C : List β) : Nat × Nat × Nat × Ratio × Ratio :=
  (cardinality R, countA R, countB R, averageA R L, averageB R C)

/-- 7.6: statistics of a lexical linkset Rlink ⊆ O × C:
    (links, references, concepts, percentage, avgNumOfLinks). -/
def linkStats {α β : Type} [DecidableEq α] [DecidableEq β] (R : List (α × β)) (O : List α) :
    Nat × Nat × Nat × Ratio × Ratio :=
  (cardinality R, countA R, countB R, coverageA R O, averageA R O)

/-! ### Relations read off an OntoLex graph (7.2) -/

/-- 7.2: "In lemon, the pairs are indicated by relating a lexical entry to a reference
    through the denotes property or via the chain sense o reference": Rlex ⊆ O × L. -/
def rlexOf (g : Graph) : List (Node × Node) :=
  dedup ((g.filterMap fun t => if t.p = .t denotes then some (t.o, t.s) else none) ++
    (g.flatMap fun t1 => if t1.p = .t sense then
      (objs g (.t reference) t1.o).map fun r => (r, t1.s) else []))

/-- 7.5: conceptualizations, "pairs formed by a single lexical entry and its associated
    lexical concept": Rcon ⊆ L × C via evokes. -/
def rconOf (g : Graph) : List (Node × Node) :=
  dedup (g.filterMap fun t => if t.p = .t evokes then some (t.s, t.o) else none)

/-- 7.6: Rlinks ⊆ O × C via concept ("relates an ontological entity to a lexical concept"). -/
def rlinkOf (g : Graph) : List (Node × Node) :=
  dedup (g.filterMap fun t => if t.p = .t concept then some (t.s, t.o) else none)

/-- 7.2: "When counting the entities in the ontology ... we recommend to ignore the resources
    describing the ontology itself (that is an instance of the class owl:Ontology)": the
    entities of a reference dataset given as a node list. -/
def countableEntities (g : Graph) (O : List Node) : List Node :=
  dedup (O.filter fun o => !g.contains (ty o (.e .owlOntology)))

/-! ### Structural facts the document relies on -/

theorem dedup_nodup {α : Type} [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedup
    split
    · exact dedup_nodup xs
    · next h => exact List.nodup_cons.2 ⟨fun h' => h (mem_dedup.1 h'), dedup_nodup xs⟩

/-- Pigeonhole: a duplicate-free list contained in `m` is not longer than `m`. -/
theorem nodup_subset_length {α : Type} [DecidableEq α] :
    ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, m, hn, hs => by
    have ⟨hx, hxs⟩ := List.nodup_cons.1 hn
    have hxm : x ∈ m := hs x (List.mem_cons_self ..)
    have ih := nodup_subset_length xs (m.erase x) hxs (by
      intro y hy
      have hne : y ≠ x := fun h => hx (h ▸ hy)
      exact (List.mem_erase_of_ne hne).2 (hs y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hxm] at ih
    have : 0 < m.length := List.length_pos_of_mem hxm
    simp only [List.length_cons]
    omega

/-- 7.2: "This number [references] can be obviously smaller than the number of entities in
    the ontology": count(πA(R)) ≤ |A| when R ⊆ A × B, i.e. coverage ≤ 1. -/
theorem countA_le_card {α β : Type} [DecidableEq α] [DecidableEq β] (R : List (α × β))
    (A : List α) (h : ∀ p ∈ R, p.1 ∈ A) : countA R ≤ card A := by
  apply nodup_subset_length _ _ (dedup_nodup _)
  intro x hx
  rw [mem_dedup] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact h p hp

/-- 7.6: count(πA(R)) ≤ cardinality(R). -/
theorem countA_le_cardinality {α β : Type} [DecidableEq α] [DecidableEq β]
    (R : List (α × β)) : countA R ≤ cardinality R := by
  unfold countA cardinality
  have := nodup_subset_length (dedup (R.map Prod.fst)) ((dedup R).map Prod.fst)
    (dedup_nodup _) (by
      intro x hx
      rw [mem_dedup] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨p, mem_dedup.2 hp, rfl⟩)
  simpa using this

/-- 7.6: count(πB(R)) ≤ cardinality(R). -/
theorem countB_le_cardinality {α β : Type} [DecidableEq α] [DecidableEq β]
    (R : List (α × β)) : countB R ≤ cardinality R := by
  unfold countB cardinality
  have := nodup_subset_length (dedup (R.map Prod.snd)) ((dedup R).map Prod.snd)
    (dedup_nodup _) (by
      intro x hx
      rw [mem_dedup] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map.2 ⟨p, mem_dedup.2 hp, rfl⟩)
  simpa using this

/-- 7.3: a partition "contains lexicalizations for a given ontological type only", a subset:
    its references count cannot exceed that of the whole set. -/
theorem partition_references_le {α β : Type} [DecidableEq α] (R P : List (α × β))
    (h : ∀ p ∈ P, p ∈ R) : countA P ≤ countA R := by
  apply nodup_subset_length _ _ (dedup_nodup _)
  intro x hx
  rw [mem_dedup] at hx ⊢
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact List.mem_map.2 ⟨p, h p hp, rfl⟩

/-! ## 7.1 Lexicon language consistency -/

/-- 7.1: "all entries in the same lexicon should be in the same language and ... the language
    of the lexicon and entry should be consistent with the language tags used on all forms".
    The lexicon's lime:language is a simple literal `str L`; every entry's own lime:language
    (if any) equals it, and every written/phonetic representation of every form of every
    entry has primary subtag L (case-insensitive). -/
def lexiconLanguageConsistent (g : Graph) (lex : Node) : Bool :=
  match objs g (.t language) lex with
  | [.str L] =>
    (objs g (.t entry) lex).all fun e =>
      (objs g (.t language) e).all (· == .str L) &&
      (objs g (.t lexicalForm) e).all fun f =>
        ((objs g (.t writtenRep) f) ++ (objs g (.t phoneticRep) f)).all fun r =>
          match r with
          | .lang _ tag => primaryTag tag == primaryTag L
          | _ => false
  | _ => false

/-! ## 7.7 Publication scenarios -/

/-- 7.7: the three entity types ("lexicons", "lexicalizations", "reference dataset"). -/
inductive PubEntity where
  | lexicon | lexicalizationSet | referenceDataset
  deriving DecidableEq, Repr

/-- 7.7: the four publication scenarios, each as the grouping of entities into data sources. -/
inductive Scenario where
  | independent | thirdPartyLexicon | thirdPartyOntology | integrated
  deriving DecidableEq, Repr

/-- 7.7: which entities are published together (as a partition into data sources).
    1 "published as independent data sources"; 2 reference dataset "together with a
    lexicalization set", lexicon separate; 3 "A lexicon ... is published together with a
    lexicalization set"; 4 "combined into a single data source". -/
def Scenario.sources : Scenario → List (List PubEntity)
  | .independent => [[.referenceDataset], [.lexicon], [.lexicalizationSet]]
  | .thirdPartyLexicon => [[.lexicon], [.referenceDataset, .lexicalizationSet]]
  | .thirdPartyOntology => [[.referenceDataset], [.lexicon, .lexicalizationSet]]
  | .integrated => [[.referenceDataset, .lexicon, .lexicalizationSet]]

/-- Each scenario places each entity in exactly one data source. -/
theorem scenarios_partition :
    [Scenario.independent, .thirdPartyLexicon, .thirdPartyOntology, .integrated].all (fun s =>
      [PubEntity.lexicon, .lexicalizationSet, .referenceDataset].all fun e =>
        (s.sources.filter (·.contains e)).length == 1) = true := by decide

/-! ## 8.1 Default inheritance of entry properties to forms -/

/-- 8.1: "By default, it should be assumed that a property of a lexical entry also holds for
    all its forms."  For each property in `props` (linguistic properties from an external
    catalogue: a parameter), copy (e p v) to each form f of e, unless f already has a value
    for p (the "by default" reading; simplified). -/
def inheritToForms (props : List Node) (g : Graph) : Graph :=
  g ++ g.flatMap fun t =>
    if props.contains t.p then
      (objs g (.t lexicalForm) t.s).filterMap fun f =>
        if (objs g t.p f).isEmpty then some ⟨f, t.p, t.o⟩ else none
    else []

/-! ## 7.5, 9.1 Mapping tables (data) -/

/-- 7.5: the WordNet mapping "synsets -> lexical concepts, words -> lexical entries, senses ->
    conceptualizations". -/
def wordnetMapping75 : List (String × String) :=
  [("synsets", "lexical concepts"), ("words", "lexical entries"),
   ("senses", "conceptualizations")]

/-- 9.1: "Synset: Lexical Concept, Word: Lexical Entry, (Word) Sense: Lexical Sense, Lemma:
    Canonical Form". -/
def lexicalNetMapping91 : List (String × Term) :=
  [("Synset", LexicalConcept), ("Word", LexicalEntry), ("(Word) Sense", LexicalSense),
   ("Lemma", canonicalForm)]

end Owl2Verify.SemWeb.Full.Ontolex
