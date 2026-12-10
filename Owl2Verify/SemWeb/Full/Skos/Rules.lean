import Owl2Verify.SemWeb.Full.Skos.Semantics

/-!
  Owl2Verify.SemWeb.Full.Skos.Rules
  A decidable forward-chaining procedure for the data model of the SKOS Reference: the
  statements S1-S62 and the RDFS/OWL meaning of the vocabulary (`BaseSem`) are turned into
  Horn rules over triples, executed on finite graphs with a fuel bound (modelling note: the
  fuel is the number of saturation rounds; every round only adds triples that hold in every
  model).  Soundness: every triple of the closure holds in every interpretation of the data
  model that satisfies the graph (`closure_sound`).  Inconsistency detection on the closure
  (`Clashes`) is sound (`not_consistent_of_clashes`); entailment by membership in the closure
  is sound (`entails_of_mem_closure`).
-/

namespace Owl2Verify.SemWeb.Full.Skos

/-! ## Constants -/

namespace T
abbrev type : Term := (Voc.rdf .type).term
abbrev first : Term := (Voc.rdf .first).term
abbrev rest : Term := (Voc.rdf .rest).term
abbrev subProp : Term := (Voc.rdfs .subPropertyOf).term
abbrev subClass : Term := (Voc.rdfs .subClassOf).term
abbrev domain : Term := (Voc.rdfs .domain).term
abbrev range : Term := (Voc.rdfs .range).term
abbrev inverseOf : Term := (Voc.owl .inverseOf).term
abbrev symProp : Term := (Voc.owl .SymmetricProperty).term
abbrev transProp : Term := (Voc.owl .TransitiveProperty).term
abbrev funcProp : Term := (Voc.owl .FunctionalProperty).term
abbrev disjointWith : Term := (Voc.owl .disjointWith).term
abbrev differentFrom : Term := (Voc.owl .differentFrom).term
abbrev sameAs : Term := (Voc.owl .sameAs).term
abbrev memberList : Term := (Voc.skos .memberList).term
abbrev member : Term := (Voc.skos .member).term
abbrev pref : Term := (Voc.skos .prefLabel).term
end T

/-! ## Generic join rule and set union -/

/-- Add the elements of `b` to `a` that are not yet there. -/
def union {α : Type} [DecidableEq α] (a b : List α) : List α :=
  b.foldl (fun acc x => if x ∈ acc then acc else x :: acc) a

theorem mem_union_aux {α : Type} [DecidableEq α] (b a : List α) (x : α) :
    x ∈ b.foldl (fun acc y => if y ∈ acc then acc else y :: acc) a ↔ x ∈ a ∨ x ∈ b := by
  induction b generalizing a with
  | nil => simp
  | cons y b ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hy : y ∈ a
    · rw [if_pos hy, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl hy
        · exact Or.inr h
    · rw [if_neg hy, List.mem_cons, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h

theorem mem_union {α : Type} [DecidableEq α] {a b : List α} {x : α} :
    x ∈ union a b ↔ x ∈ a ∨ x ∈ b := mem_union_aux b a x

/-- `isP p t`: the predicate of `t` is `p`. -/
def isP (p : Term) (t : Triple) : Bool := decide (t.p = p)

/-- A two-premise rule: for `t ∈ ts`, `u ∈ us` with `cond t u`, conclude `f t u`. -/
def rule2 (ts us : Graph) (cond : Triple → Triple → Bool) (f : Triple → Triple → Triple) :
    Graph :=
  ts.flatMap fun t => (us.filter (cond t)).map (f t)

theorem mem_rule2 {ts us : Graph} {cond : Triple → Triple → Bool}
    {f : Triple → Triple → Triple} {r : Triple} :
    r ∈ rule2 ts us cond f ↔ ∃ t ∈ ts, ∃ u ∈ us, cond t u = true ∧ f t u = r := by
  simp only [rule2, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨t, ht, u, ⟨hu, hc⟩, rfl⟩
    exact ⟨t, ht, u, hu, hc, rfl⟩
  · rintro ⟨t, ht, u, hu, hc, rfl⟩
    exact ⟨t, ht, u, ⟨hu, hc⟩, rfl⟩

theorem rule2_intro {ts us : Graph} {cond : Triple → Triple → Bool}
    {f : Triple → Triple → Triple} {t u : Triple} (ht : t ∈ ts) (hu : u ∈ us)
    (hc : cond t u = true) : f t u ∈ rule2 ts us cond f :=
  mem_rule2.2 ⟨t, ht, u, hu, hc, rfl⟩

/-! ## The rules -/

/-! Every rule takes two graphs: `ax` (the static part: the statements of the data model that
    are RDF triples) and `g` (the working graph).  Rule instances use a triple of `g` as first
    premise and a triple of `ax ++ g` as second premise.  With `ax = []` and `g = c` this is
    the plain saturation test of `c`. -/

/-- RDFS: `p rdfs:subPropertyOf q`, `x p y` ⟹ `x q y`. -/
def rSub (ax g : Graph) : Graph :=
  rule2 g ((ax ++ g).filter (isP T.subProp)) (fun t u => decide (u.s = t.p))
    (fun t u => ⟨t.s, u.o, t.o⟩)
/-- RDFS: `c rdfs:subClassOf d`, `x rdf:type c` ⟹ `x rdf:type d`. -/
def rSubClass (ax g : Graph) : Graph :=
  rule2 (g.filter (isP T.type)) ((ax ++ g).filter (isP T.subClass))
    (fun t u => decide (u.s = t.o)) (fun t u => ⟨t.s, T.type, u.o⟩)
/-- RDFS: `p rdfs:domain c`, `x p y` ⟹ `x rdf:type c`. -/
def rDom (ax g : Graph) : Graph :=
  rule2 g ((ax ++ g).filter (isP T.domain)) (fun t u => decide (u.s = t.p))
    (fun t u => ⟨t.s, T.type, u.o⟩)
/-- RDFS: `p rdfs:range c`, `x p y` ⟹ `y rdf:type c`. -/
def rRng (ax g : Graph) : Graph :=
  rule2 g ((ax ++ g).filter (isP T.range)) (fun t u => decide (u.s = t.p))
    (fun t u => ⟨t.o, T.type, u.o⟩)
/-- OWL: `p owl:inverseOf q`, `x p y` ⟹ `y q x`. -/
def rInv1 (ax g : Graph) : Graph :=
  rule2 g ((ax ++ g).filter (isP T.inverseOf)) (fun t u => decide (u.s = t.p))
    (fun t u => ⟨t.o, u.o, t.s⟩)
/-- OWL: `q owl:inverseOf p`, `x p y` ⟹ `y q x`. -/
def rInv2 (ax g : Graph) : Graph :=
  rule2 g ((ax ++ g).filter (isP T.inverseOf)) (fun t u => decide (u.o = t.p))
    (fun t u => ⟨t.o, u.s, t.s⟩)
/-- OWL: `p rdf:type owl:SymmetricProperty`, `x p y` ⟹ `y p x`. -/
def rSym (ax g : Graph) : Graph :=
  rule2 g ((ax ++ g).filter (fun u => decide (u.p = T.type ∧ u.o = T.symProp)))
    (fun t u => decide (u.s = t.p)) (fun t u => ⟨t.o, t.p, t.s⟩)
/-- The properties declared transitive in `all`. -/
def transProps (all : Graph) : List Term :=
  (all.filter fun u => decide (u.p = T.type ∧ u.o = T.transProp)).map Triple.s

/-- OWL: `p rdf:type owl:TransitiveProperty`, `x p y`, `y p z` ⟹ `x p z`. -/
def rTrans (ax g : Graph) : Graph :=
  rule2 (g.filter fun t => decide (t.p ∈ transProps (ax ++ g))) (ax ++ g)
    (fun t u => decide (u.p = t.p ∧ u.s = t.o)) (fun t u => ⟨t.s, t.p, u.o⟩)
/-- OWL Full: `owl:disjointWith` is symmetric. -/
def rDisjSym (g : Graph) : Graph :=
  (g.filter (isP T.disjointWith)).map fun t => ⟨t.o, T.disjointWith, t.s⟩
/-- `owl:sameAs` is symmetric. -/
def rSameSym (g : Graph) : Graph :=
  (g.filter (isP T.sameAs)).map fun t => ⟨t.o, T.sameAs, t.s⟩
/-- `x owl:sameAs y`, `x p z` ⟹ `y p z`. -/
def rSameS (ax g : Graph) : Graph :=
  rule2 (g.filter (isP T.sameAs)) (ax ++ g) (fun t u => decide (u.s = t.s))
    (fun t u => ⟨t.o, u.p, u.o⟩)
/-- `x owl:sameAs y`, `z p x` ⟹ `z p y`. -/
def rSameO (ax g : Graph) : Graph :=
  rule2 (g.filter (isP T.sameAs)) (ax ++ g) (fun t u => decide (u.o = t.s))
    (fun t u => ⟨u.s, u.p, t.o⟩)
/-- `p owl:sameAs q`, `x p z` ⟹ `x q z`. -/
def rSameP (ax g : Graph) : Graph :=
  rule2 (g.filter (isP T.sameAs)) (ax ++ g) (fun t u => decide (u.p = t.s))
    (fun t u => ⟨u.s, t.o, u.o⟩)
/-- The rules for the RDFS/OWL vocabulary. -/
def baseRules (ax g : Graph) : Graph :=
  List.flatten [rSub ax g, rSubClass ax g, rDom ax g, rRng ax g, rInv1 ax g, rInv2 ax g,
    rSym ax g, rTrans ax g, rDisjSym g, rSameSym g, rSameS ax g, rSameO ax g, rSameP ax g]

/-- S55-S57 (and any other `chain` axiom): `(p, q)` chain is a sub-property of `r`. -/
def rChain (axs : List Axiom) (g : Graph) : Graph :=
  axs.flatMap fun a => match a with
    | .chain p q r =>
        rule2 (g.filter (isP p.term)) (g.filter (isP q.term)) (fun t u => decide (u.s = t.o))
          (fun t u => ⟨t.s, r.term, u.o⟩)
    | _ => []

/-- Initial pairs `(collection, list)` of the S36 rule: `c skos:memberList l`. -/
def lpInit (g : Graph) : List (Term × Term) :=
  (g.filter (isP T.memberList)).map fun t => (t.s, t.o)

/-- One round of following `rdf:rest`. -/
def lpStep (g : Graph) (P : List (Term × Term)) : List (Term × Term) :=
  union P (P.flatMap fun pr =>
    (g.filter fun t => decide (t.p = T.rest ∧ t.s = pr.2)).map fun t => (pr.1, t.o))

/-- Pairs `(collection, cell)` such that `cell` is reached from the memberList value of the
    collection by `rdf:rest` steps (fuel: number of rounds; modelling note: lists longer than
    the fuel are only partly followed, which loses entailments but never soundness). -/
def lpairs (g : Graph) : Nat → List (Term × Term)
  | 0 => lpInit g
  | n + 1 => lpStep g (lpairs g n)

/-- Fuel for list following in the closure and in the certificate check. -/
def listFuel : Nat := 8

/-- S36: `c skos:memberList l`, `l rdf:rest* l'`, `l' rdf:first x` ⟹ `c skos:member x`. -/
def rList (axs : List Axiom) (g : Graph) : Graph :=
  if Axiom.memberListItems ∈ axs then
    (lpairs g listFuel).flatMap fun pr =>
      (g.filter fun t => decide (t.p = T.first ∧ t.s = pr.2)).map fun t =>
        (⟨pr.1, T.member, t.o⟩ : Triple)
  else []

/-- The triples among the statements ("could be stated as RDF triples"). -/
def tripleGraph (axs : List Axiom) : Graph :=
  axs.filterMap fun a => match a with
    | .triple s p o => some ⟨s.term, p.term, o.term⟩
    | _ => none

/-- One saturation round of the working graph `g` against the static triples `ax`. -/
def step (axs : List Axiom) (ax g : Graph) : Graph :=
  union g (baseRules ax g ++ rChain axs (ax ++ g) ++ rList axs (ax ++ g))

/-- Iterate a function. -/
def iter (f : Graph → Graph) : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g => iter f n (f g)

/-- The closure of the graph `g` under the data model `stmts`: the statements that are RDF
    triples (with the symmetric copies of their `owl:disjointWith` triples) are added, and the
    working graph is saturated for `fuel` rounds (modelling note: `fuel` bounds the number of
    rounds; the examples need at most 3). -/
def closure (stmts : List Statement) (fuel : Nat) (g : Graph) : Graph :=
  let ax := tripleGraph (axiomsOf stmts)
  union ax (iter (step (axiomsOf stmts) ax) fuel (union g (rDisjSym ax)))

end Owl2Verify.SemWeb.Full.Skos
