import Owl2Verify.SemWeb.Full.Shex.Semantics

/-!
  Owl2Verify.SemWeb.Full.Shex.Validation

  Part 3 of the ShEx 2.1 translation: Sec. 5.7 schema requirements (5.7.1 schema validation
  requirement, 5.7.2 shape expression reference requirement, 5.7.3 triple expression
  reference requirement, 5.7.4 negation requirement: atomicShapes, references, negated
  references, the dependency graph), Sec. 5.2 (correct typings, strongly connected
  components, stratifications, completeTypingOn / completeTyping, isValid), and Sec. 5.6
  imports.

  Three versions of completeTyping are given:
  * `completeTypingOn` — the declarative definition (a `Prop`: "the union of all correct
    typings that ..."), using the declarative `matchesShapeP`;
  * `completeTypingOnBrute` — the same definition made executable by enumerating every
    candidate typing over the finite universe nodes(G) × Shapes(Sch) (exponential; used to
    check the other one on the small examples);
  * `completeTypingOnGfp` — the usual algorithm: per stratum, start from all pairs and delete
    pairs that fail matchesShape until nothing changes (a greatest fixed point; it is the
    union of all correct typings when matchesShape is monotone in the typing within a
    stratum, which is what the negation requirement is for; not proved here).
-/

namespace Owl2Verify.SemWeb.Full.Shex

/-! ## Sec. 5.7.2 Shape expression reference requirement -/

/-- All shape expressions of a schema (top level, nested, and in `start`). -/
def Schema.allShapeExprs (Sch : Schema) : List ShapeExpr :=
  ShapeExpr.allShapeExprsL Sch.shapes ++ (Sch.start.map ShapeExpr.allShapeExprs).getD []

/-- Every shapeExprRef label used anywhere in the schema. -/
def Schema.shapeRefsUsed (Sch : Schema) : List Label :=
  Sch.allShapeExprs.filterMap (fun | .ref l => some l | _ => none)

/-- Sec. 5.7.2 "A shapeExprRef MUST appear in the schema's shapes map (or an imported schema's
    map)" (imports are merged beforehand by `Schema.withImports`). -/
def shapeRefsResolve (Sch : Schema) : Bool :=
  Sch.shapeRefsUsed.all (fun l => (shapeExprWithId Sch l).isSome)

/-- Sec. 5.7.2, word for word: "... and the corresponding shape expression MUST be a Shape with
    a shapeExpr".  Kept separately because the spec's own examples violate it
    (Observation 9); it is not part of `shapeRefRequirement`. -/
def shapeRefsTargetShapes (Sch : Schema) : Bool :=
  Sch.shapeRefsUsed.all (fun l => match shapeExprWithId Sch l with
    | some (.shape _) => true
    | _ => false)

/-- Sec. 5.7.2 "A shapes schema MUST NOT define a shape label sl that belongs to the
    shapeExprRef closure of its definition shapeExprWithId(sl)." -/
def noShapeSelfRef (Sch : Schema) (fuel : Nat) : Bool :=
  Sch.shapes.all (fun se => match se.id with
    | some l => !(shapeExprRefClosure Sch fuel se).contains l
    | none => true)

/-- Sec. 5.7.2, the requirement as applied (resolution and no reference cycle). -/
def shapeRefRequirement (Sch : Schema) (fuel : Nat) : Bool :=
  shapeRefsResolve Sch && noShapeSelfRef Sch fuel

/-! ## Sec. 5.7.3 Triple expression reference requirement -/

/-- Every tripleExprRef label used anywhere in the schema. -/
def Schema.tripleRefsUsed (Sch : Schema) : List Label :=
  Sch.allTripleExprs.filterMap (fun | .ref l => some l | _ => none)

/-- Sec. 5.7.3 "An tripleExprRef MUST identify a triple expression in the schema." -/
def tripleRefsResolve (Sch : Schema) : Bool :=
  Sch.tripleRefsUsed.all (fun l => (tripleExprWithId Sch l).isSome)

/-- Sec. 5.7.3 "A shapes schema MUST NOT define a triple expression label tl that belongs to
    the tripleExprRef closure of its definition tripleExprWithId(tl)." -/
def noTripleSelfRef (Sch : Schema) (fuel : Nat) : Bool :=
  Sch.allTripleExprs.all (fun te => match te.id with
    | some l => !(tripleExprRefClosure Sch fuel te).contains l
    | none => true)

def tripleRefRequirement (Sch : Schema) (fuel : Nat) : Bool :=
  tripleRefsResolve Sch && noTripleSelfRef Sch fuel

/-! ## Sec. 5.7.4 Negation requirement -/

mutual
/-- Atomic shapes occurring directly in a shape expression tree, with the parity of the
    ShapeNot operators above them (`true` = odd). -/
def ShapeExpr.directShapesPol : ShapeExpr → Bool → List (Shape × Bool)
  | .shapeOr _ xs, ng | .shapeAnd _ xs, ng => ShapeExpr.directShapesPolL xs ng
  | .shapeNot _ x, ng => ShapeExpr.directShapesPol x (!ng)
  | .shape s, ng => [(s, ng)]
  | .nodeConstraint _, _ | .shapeExternal _, _ | .ref _, _ => []
def ShapeExpr.directShapesPolL : List ShapeExpr → Bool → List (Shape × Bool)
  | [], _ => []
  | x :: xs, ng => ShapeExpr.directShapesPol x ng ++ ShapeExpr.directShapesPolL xs ng
end

mutual
/-- Atomic shapeExprRefs occurring directly in a shape expression tree, with parity. -/
def ShapeExpr.directRefsPol : ShapeExpr → Bool → List (Label × Bool)
  | .shapeOr _ xs, ng | .shapeAnd _ xs, ng => ShapeExpr.directRefsPolL xs ng
  | .shapeNot _ x, ng => ShapeExpr.directRefsPol x (!ng)
  | .ref l, ng => [(l, ng)]
  | .nodeConstraint _, _ | .shapeExternal _, _ | .shape _, _ => []
def ShapeExpr.directRefsPolL : List ShapeExpr → Bool → List (Label × Bool)
  | [], _ => []
  | x :: xs, ng => ShapeExpr.directRefsPol x ng ++ ShapeExpr.directRefsPolL xs ng
end

/-- Sec. 5.7.4 atomicShapes(se), with the number of enclosing ShapeNot (mod 2) counted along
    the chain of references: "s appears as an atomic shape in se, or sid is the id of s and
    sid appears as an atomic shapeExprRef in se, or s belongs to atomicShapes(se2) for some
    shape expression se2 such that the id of se2 belongs to the shapeExprRefClosure of se". -/
def atomicShapesPol (Sch : Schema) : Nat → ShapeExpr → Bool → List (Shape × Bool)
  | 0, se, ng => se.directShapesPol ng
  | f + 1, se, ng =>
    se.directShapesPol ng ++
      (se.directRefsPol ng).flatMap (fun lp => match shapeExprWithId Sch lp.1 with
        | some se2 => atomicShapesPol Sch f se2 lp.2
        | none => [])

/-- Sec. 5.7.4 atomicShapes(se) (polarity forgotten). -/
def atomicShapes (Sch : Schema) (fuel : Nat) (se : ShapeExpr) : List Shape :=
  (atomicShapesPol Sch fuel se false).map (·.1)

/-- Sec. 5.7.4 references of a Shape s1: pairs (s2, negated) such that "s1.expression is
    present, and there is a triple constraint tc that belongs to
    atomicTripleConstraints(s1.expression), and tc.valueExpr is present, and s2 belongs to
    atomicShapes(tc.valueExpr)"; negated when "s2 appears under an odd number of ShapeNot in
    the shapeExprRef closure of tc.valueExpr, or tc has predicate p and s1 has extra p". -/
def referencesOf (Sch : Schema) (fuel : Nat) (s1 : Shape) : List (Shape × Bool) :=
  match s1.expression with
  | none => []
  | some e =>
    (atomicTripleConstraints Sch fuel e).flatMap (fun tc => match tc with
      | .tripleConstraint _ _ p (some ve) .. =>
        (atomicShapesPol Sch fuel ve false).map (fun sp => (sp.1, sp.2 || s1.extra.contains p))
      | _ => [])

/-- Sec. 5.7.4 "The Shape s1 has a reference to the Shape s2". -/
def hasReference (Sch : Schema) (fuel : Nat) (s1 s2 : Shape) : Bool :=
  (referencesOf Sch fuel s1).any (fun r => Shape.beq r.1 s2)

/-- Sec. 5.7.4 "The reference from s1 to s2 is a negated reference". -/
def hasNegatedReference (Sch : Schema) (fuel : Nat) (s1 s2 : Shape) : Bool :=
  (referencesOf Sch fuel s1).any (fun r => Shape.beq r.1 s2 && r.2)

/-- Sec. 5.7.4 "the graph which vertices are all the Shapes that appear in some shape
    expression in the shapes of Sch". -/
def Schema.allShapes (Sch : Schema) : List Shape :=
  dedupB Shape.beq (ShapeExpr.allShapesL Sch.shapes)

/-- Index of the first element satisfying a test (kernel-reducible). -/
def findIdxB {α : Type} (f : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if f x then some 0 else (findIdxB f xs).map (· + 1)

/-- Index of a Shape among the vertices. -/
def shapeIdx (V : List Shape) (s : Shape) : Option Nat := findIdxB (Shape.beq s) V

/-- Sec. 5.7.4 dependency graph edges on vertex indices: `(i, j, true)` a negative edge
    ("s1 has a negated reference to s2"), `(i, j, false)` a positive edge ("s1 has a
    reference but not a negated reference to s2"). -/
def depEdges (Sch : Schema) (fuel : Nat) : List (Nat × Nat × Bool) :=
  let V := Sch.allShapes
  dedupL <| (List.range V.length).flatMap (fun i =>
    match V[i]? with
    | none => []
    | some s1 => V.zipIdx.filterMap (fun sj =>
        if hasReference Sch fuel s1 sj.1 then
          some (i, sj.2, hasNegatedReference Sch fuel s1 sj.1)
        else none))

/-- Transitive closure step on index pairs. -/
def reachStep (E : List (Nat × Nat)) (R : List (Nat × Nat)) : List (Nat × Nat) :=
  dedupL (R ++ R.flatMap (fun ab => E.filterMap (fun bc => if bc.1 == ab.2 then some (ab.1, bc.2) else none)))

/-- Paths of length ≥ 1 in the dependency graph (closure after |V| steps). -/
def depReach (Sch : Schema) (fuel : Nat) : List (Nat × Nat) :=
  let E := (depEdges Sch fuel).map (fun e => (e.1, e.2.1))
  iterateN (reachStep E) Sch.allShapes.length (dedupL E)

/-- Sec. 5.7.4 "the dependency graph of a schema MUST NOT have a cycle that traverses some
    negated reference": no negative edge i → j with a path back from j to i (or i = j). -/
def negationRequirement (Sch : Schema) (fuel : Nat) : Bool :=
  let R := depReach Sch fuel
  (depEdges Sch fuel).all (fun e => !(e.2.2 && (e.1 == e.2.1 || R.contains (e.2.1, e.1))))

/-- Sec. 5.7 "The semantics defined above assume three structural requirements". -/
def schemaRequirements (Sch : Schema) (fuel : Nat) : Bool :=
  shapeRefRequirement Sch fuel && tripleRefRequirement Sch fuel && negationRequirement Sch fuel

/-! ## Sec. 5.2 Strongly connected components and stratification -/

/-- Same maximal strongly connected component. -/
def sameSCC (R : List (Nat × Nat)) (a b : Nat) : Bool :=
  a == b || (R.contains (a, b) && R.contains (b, a))

/-- Sec. 5.2 "The number of strata of Sch is the number of maximal strongly connected
    components of the dependency graph of Sch" (count SCC representatives = least index). -/
def numStrata (Sch : Schema) (fuel : Nat) : Nat :=
  let R := depReach Sch fuel
  let n := Sch.allShapes.length
  ((List.range n).filter (fun v => (List.range v).all (fun w => !sameSCC R w v))).length

/-- Sec. 5.2 "A stratification of a schema Sch with k strata is a function stratum that
    associates with every Shape in Sch a natural number between 1 and k such that: If s1 and
    s2 belong to the same maximal strongly connected component, then stratum(s1) =
    stratum(s2). If there is a reference from s1 to s2 and s1 and s2 do not belong to the same
    maximal strongly connected component, then stratum(s2) < stratum(s1)."  (Decidable check
    on vertex indices; `stratum` given as a function on indices.) -/
def isStratification (Sch : Schema) (fuel : Nat) (stratum : Nat → Nat) : Bool :=
  let R := depReach Sch fuel
  let n := Sch.allShapes.length
  let k := numStrata Sch fuel
  (List.range n).all (fun v => decide (1 ≤ stratum v) && decide (stratum v ≤ k)) &&
  (List.range n).all (fun a => (List.range n).all (fun b =>
    !sameSCC R a b || stratum a == stratum b)) &&
  (depEdges Sch fuel).all (fun e => sameSCC R e.1 e.2.1 || decide (stratum e.2.1 < stratum e.1))

/-- One step of computing a stratification: 1 + the largest stratum reachable by a
    reference leaving the strongly connected component. -/
def stratStep (R : List (Nat × Nat)) (E : List (Nat × Nat × Bool)) (n : Nat)
    (cur : List Nat) : List Nat :=
  (List.range n).map (fun v =>
    1 + ((E.filter (fun e => sameSCC R v e.1 && !sameSCC R e.1 e.2.1)).map
      (fun e => cur.getD e.2.1 0)).foldl max 0)

/-- A stratification (the height in the condensation, computed by |V| + 1 steps). -/
def computeStratification (Sch : Schema) (fuel : Nat) : List Nat :=
  let n := Sch.allShapes.length
  iterateN (stratStep (depReach Sch fuel) (depEdges Sch fuel) n) (n + 1) (List.replicate n 1)

/-- The computed stratum of a Shape (0 if the shape is not a vertex). -/
def stratumOf (Sch : Schema) (fuel : Nat) (s : Shape) : Nat :=
  match shapeIdx Sch.allShapes s with
  | some i => (computeStratification Sch fuel).getD i 0
  | none => 0

/-! ## Sec. 5.2 correct typings and completeTyping -/

/-- Sec. 5.2 "a typing is a set of pairs of the form (n, s) where n is a node in G and s is a
    Shape that appears in some shape expression in the shapes mapping of Sch". -/
def IsTyping (G : Graph) (Sch : Schema) (t : Typing) : Prop :=
  ∀ p ∈ t, p.1 ∈ nodesOf G ∧ Sch.allShapes.any (Shape.beq p.2) = true

/-- Sec. 5.2 "A correct typing is a typing such that for every RDFnode/shape pair (n,s) in
    typing, matchesShape(n, s, G, Sch, typing) holds." (declarative) -/
def CorrectTyping {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (t : Typing) : Prop :=
  IsTyping G Sch t ∧ ∀ p ∈ t, matchesShapeP P G Sch t fuel p.1 p.2

/-- Sec. 5.2 completeTypingOn(i, G, Sch), declarative, for a stratification `σ`:
    "completeTypingOn(1, G, Sch) is the union of all correct typings that contain only
    RDFnode/shape pairs (n,s) with stratum(s) = 1; for every i between 2 and k,
    completeTypingOn(i, G, Sch) is the union of all correct typings that contain only
    RDFnode/shape pairs (n,s) with stratum(s) ≤ i [and] are equal to completeTypingOn(i-1, G,
    Sch) when restricted to their RDFnode/shape pairs (n1,s1) for which stratum(s1) < i." -/
def completeTypingOn {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (σ : Shape → Nat) : Nat → Term → Shape → Prop
  | 0 => fun _ _ => False
  | 1 => fun n s => ∃ t : Typing, CorrectTyping P G Sch fuel t ∧
      (∀ p ∈ t, σ p.2 = 1) ∧ inTyping t n s = true
  | i + 2 => fun n s => ∃ t : Typing, CorrectTyping P G Sch fuel t ∧
      (∀ p ∈ t, σ p.2 ≤ i + 2) ∧
      (∀ n1 s1, σ s1 < i + 2 →
        (inTyping t n1 s1 = true ↔ completeTypingOn P G Sch fuel σ (i + 1) n1 s1)) ∧
      inTyping t n s = true

/-- Sec. 5.2 "Then completeTyping(G, Sch) = completeTypingOn(k, G, Sch)". -/
def completeTyping {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (σ : Shape → Nat) (k : Nat) : Term → Shape → Prop :=
  completeTypingOn P G Sch fuel σ k

/-- Sec. 5.2 isValid(G, Sch, ism), declarative: "for every RDFnode/shapeLabel pair (n, sl) in
    ism, the node n satisfies the shape expression identified by sl ... satisfies(n, s, G,
    Sch, completeTyping(G, Sch))".  The typing is the finite set completeTyping, given by any
    list `t` with the same members. -/
def isValid {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (σ : Shape → Nat) (k : Nat) (ism : FixedShapeMap) : Prop :=
  ∃ t : Typing, (∀ n s, inTyping t n s = true ↔ completeTyping P G Sch fuel σ k n s) ∧
    ∀ p ∈ ism, match p.2 with
      | .label l => (shapeExprWithId Sch l).any (satisfies P Sch t fuel p.1) = true
      | .start => Sch.start.any (satisfies P Sch t fuel p.1) = true

/-! ### Executable completeTyping -/

/-- The universe of typing pairs: nodes(G) × Shapes(Sch). -/
def typingUniverse (G : Graph) (Sch : Schema) : Typing :=
  (nodesOf G).flatMap (fun n => Sch.allShapes.map (fun s => (n, s)))

/-- All sublists (subsets) of a list. -/
def sublistsL {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (sublistsL xs).flatMap (fun ys => [ys, x :: ys])

/-- Executable correctness of a typing. -/
def correctTypingB {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (t : Typing) : Bool :=
  t.all (fun p => matchesShapeB P G Sch t fuel p.1 p.2)

/-- completeTypingOn by brute force: the union of all correct sub-typings of the universe
    meeting the stratum conditions (exponential in |nodes(G)| · |Shapes(Sch)|). -/
def completeTypingOnBrute {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (σ : Shape → Nat) : Nat → Typing
  | 0 => []
  | i + 1 =>
    let prev := completeTypingOnBrute P G Sch fuel σ i
    let U := typingUniverse G Sch
    let ok := (sublistsL U).filter (fun t =>
      t.all (fun p => decide (σ p.2 ≤ i + 1)) &&
      U.all (fun q => !decide (σ q.2 < i + 1) || (inTyping t q.1 q.2 == inTyping prev q.1 q.2)) &&
      correctTypingB P G Sch fuel t)
    U.filter (fun q => ok.any (fun t => inTyping t q.1 q.2))

/-- One refinement step in stratum i: delete pairs of stratum i that fail matchesShape. -/
def refineStep {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (σ : Shape → Nat) (i : Nat) (cur : Typing) : Typing :=
  cur.filter (fun p => σ p.2 != i || matchesShapeB P G Sch cur fuel p.1 p.2)

/-- completeTypingOn by greatest fixed point, stratum by stratum (|U| + 1 refinement steps per
    stratum, enough since each step that changes anything deletes a pair). -/
def completeTypingOnGfp {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (σ : Shape → Nat) : Nat → Typing
  | 0 => []
  | i + 1 =>
    let prev := completeTypingOnGfp P G Sch fuel σ i
    let U := typingUniverse G Sch
    iterateN (refineStep P G Sch fuel σ (i + 1)) (U.length + 1)
      (prev ++ U.filter (fun q => σ q.2 == i + 1))

/-- Executable completeTyping with the computed stratification. -/
def completeTypingB {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat) : Typing :=
  completeTypingOnGfp P G Sch fuel (stratumOf Sch fuel) (numStrata Sch fuel)

/-- Look up the shape expression selected by a ShapeMap shapeLabel. -/
def selectShapeExpr (Sch : Schema) : ShapeLabelSel → Option ShapeExpr
  | .label l => shapeExprWithId Sch l
  | .start => Sch.start

/-- Executable isValid. -/
def isValidB {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (ism : FixedShapeMap) : Bool :=
  let t := completeTypingB P G Sch fuel
  ism.all (fun p => (selectShapeExpr Sch p.2).any (satisfies P Sch t fuel p.1))

/-- Sec. 2.5 result ShapeMap produced by the executable validator. -/
def validate {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (ism : FixedShapeMap) : ResultShapeMap :=
  let t := completeTypingB P G Sch fuel
  ism.map (fun p => ⟨p.1, p.2,
    if (selectShapeExpr Sch p.2).any (satisfies P Sch t fuel p.1) then .pass else .fail, none⟩)

/-! ## Sec. 5.7.1 Schema validation requirement -/

/-- The typing read off a ShapeMap (pairs whose label names a Shape), as 5.7.1 and the
    examples of 5.10 pass the ShapeMap `m` in the typing position of satisfies. -/
def typingOfMap (Sch : Schema) (m : FixedShapeMap) : Typing :=
  m.filterMap (fun p => match selectShapeExpr Sch p.2 with
    | some (.shape s) => some (p.1, s)
    | _ => none)

/-- Sec. 5.7.1 word for word: "A graph G is said to conform with a schema S with a ShapeMap m
    when: 1. Every, SemAct in the startActs of S has a successful evaluation of
    semActsSatisfied. 2. Every node n in m conforms to its associated shapeExprRefs se[n]
    where for each shapeExprRef se[i] in se[n]: 1. se[i] references a ShapeExpr in shapes,
    and 2. satisfies(n, se[i], G, Sch, m) for each shape se[i] in se[n]." -/
def conformsLiteral {ν : Type} (P : Params ν) (_G : Graph) (Sch : Schema) (fuel : Nat)
    (m : FixedShapeMap) : Prop :=
  P.semActsSatisfied Sch.startActs = true ∧
  ∀ p ∈ m, ∃ se, selectShapeExpr Sch p.2 = some se ∧
    satisfies P Sch (typingOfMap Sch m) fuel p.1 se = true

/-- Sec. 5.7.1 as presumably intended: startActs succeed, every label resolves, and
    isValid (satisfies against completeTyping). -/
def conforms {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (σ : Shape → Nat) (k : Nat) (m : FixedShapeMap) : Prop :=
  P.semActsSatisfied Sch.startActs = true ∧
  (∀ p ∈ m, (selectShapeExpr Sch p.2).isSome) ∧ isValid P G Sch fuel σ k m

/-! ## Sec. 5.6 Imports -/

/-- Sec. 5.6 "each IRI in imports be resolved and the returned representation of that IRI be
    interpreted as a ShEx S": dereferencing and parsing are a parameter. -/
abbrev Resolver := IRI → Option Schema

/-- Transitive import closure; "Redundant imports are treated as a single import. This
    includes circular imports"; the importing schema's own IRI (if known) is excluded. -/
def importClosure (resolve : Resolver) (self : Option IRI) : Nat → List IRI → List IRI
  | 0, acc => acc
  | f + 1, acc =>
    let next := dedupL (acc ++ acc.flatMap (fun i => ((resolve i).map (·.imports)).getD []))
    importClosure resolve self f (next.filter (fun i => some i != self))

/-- The schemas imported directly or indirectly. -/
def importedSchemas (resolve : Resolver) (self : Option IRI) (fuel : Nat) (Sch : Schema) :
    List Schema :=
  (importClosure resolve self fuel (Sch.imports.filter (fun i => some i != self))).filterMap resolve

/-- Sec. 5.6: shape expressions of imported schemas are "in scope for resolving shape
    expression references" and their labelled triple expressions for triple expression
    references; "When some schema A imports schema B, B's start member is ignored" (and B's
    startActs are not used). -/
def Schema.withImports (resolve : Resolver) (self : Option IRI) (fuel : Nat) (Sch : Schema) :
    Schema :=
  { Sch with shapes := Sch.shapes ++ (importedSchemas resolve self fuel Sch).flatMap (·.shapes) }

/-- Shape and triple expression labels defined by a schema. -/
def Schema.definedLabels (Sch : Schema) : List Label :=
  Sch.shapes.filterMap ShapeExpr.id ++ Sch.allTripleExprs.filterMap TripleExpr.id

/-- Sec. 5.6 import errors: an unresolvable import IRI; "It is an error if A and B share any
    labels for shape expressions or triple expressions or if schema B has a startActs
    member"; and (Import example 4) a reference that "is not resolvable after imports". -/
def importError (resolve : Resolver) (self : Option IRI) (fuel : Nat) (Sch : Schema) : Bool :=
  let iris := importClosure resolve self fuel (Sch.imports.filter (fun i => some i != self))
  let bs := importedSchemas resolve self fuel Sch
  let merged := Sch.withImports resolve self fuel
  iris.any (fun i => (resolve i).isNone) ||
  (let ls := Sch.definedLabels ++ bs.flatMap Schema.definedLabels
   (dedupL ls).length != ls.length) ||
  bs.any (fun b => !b.startActs.isEmpty) ||
  !(shapeRefsResolve merged && tripleRefsResolve merged)

end Owl2Verify.SemWeb.Full.Shex
