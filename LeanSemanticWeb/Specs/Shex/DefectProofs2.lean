import LeanSemanticWeb.Specs.Shex.SchemaExamples
/-!
  LeanSemanticWeb.Specs.Shex.DefectProofs2

  Statements of specification defects of ShEx 2.1 (batch d12): NSHEX-22 and NSHEX-23.
  (`DefectProofs.lean` of this module is another agent's; NSHEX-28, a typing slip, is recorded as
  not formalisable.)  Readings and helpers defined here are named in the doc comments.
-/

namespace LeanSemanticWeb.Specs.Shex.DefectProofs2

open LeanSemanticWeb.Specs.Shex

/-! ## NSHEX-22: the shapeExprRef closure and Shapes -/

/-- The shapeExprRefs used in a shape expression read literally (helper defined here): "the set
of shape expression labels used as references in se", including the references inside the
value expressions of the Shapes that occur in `se`.  The module's `directRefs` stops at
Shapes. -/
def literalRefs (se : ShapeExpr) : List Label :=
  se.allShapeExprs.filterMap (fun | .ref l => some l | _ => none)

/-- The closure on the literal reading (helper defined here): as `shapeExprRefClosure`, with
`literalRefs` for the direct references. -/
def literalClosure (Sch : Schema) (fuel : Nat) (se : ShapeExpr) : List Label :=
  iterateN (closeStep (fun l => ((shapeExprWithId Sch l).map literalRefs).getD []))
    fuel (dedupL (literalRefs se))

/-- Sec. 5.7.2 "MUST NOT define a shape label sl that belongs to the closure of its definition",
on the literal reading of the closure (helper defined here). -/
def noShapeSelfRefLiteral (Sch : Schema) (fuel : Nat) : Bool :=
  Sch.shapes.all (fun se => match se.id with
    | some l => !(literalClosure Sch fuel se).contains l
    | none => true)

/-- NSHEX-22 (ShEx 5.7.2): the document's own recursion example of 5.10.4 (`IssueShape` with
`ex:related @<IssueShape>*`, which the document validates, existing example in
`SchemaExamples`) satisfies the requirement on the module's reading (closure stops at Shapes)
and violates it when the closure is read literally (helper `noShapeSelfRefLiteral`), as the
text does not say that the closure stops at a Shape. -/
theorem nshex_22_closure_inside_shapes :
    noShapeSelfRef Sec5104.sch F = true ∧ noShapeSelfRefLiteral Sec5104.sch F = false ∧
    statuses exParams Sec5104.G Sec5104.sch F
      [(Sec5104.i "1", .label (exL "IssueShape"))] = [.pass] := by
  decide +kernel

/-! ## NSHEX-23: parity of ShapeNot through references -/

/-- The module's `atomicShapesPol` counts the ShapeNot operators along the whole chain of
references.  The local reading (helper defined here) counts only those inside the shape
expression in which the shape is found: the parity restarts at every reference. -/
def atomicShapesPolLocal (Sch : Schema) : Nat → ShapeExpr → Bool → List (Shape × Bool)
  | 0, se, ng => se.directShapesPol ng
  | f + 1, se, ng =>
    se.directShapesPol ng ++
      (se.directRefsPol ng).flatMap (fun lp => match shapeExprWithId Sch lp.1 with
        | some se2 => atomicShapesPolLocal Sch f se2 false
        | none => [])

/-- `referencesOf` with the local reading (helper defined here). -/
def referencesOfLocal (Sch : Schema) (fuel : Nat) (s1 : Shape) : List (Shape × Bool) :=
  match s1.expression with
  | none => []
  | some e =>
    (atomicTripleConstraints Sch fuel e).flatMap (fun tc => match tc with
      | .tripleConstraint _ _ p (some ve) .. =>
        (atomicShapesPolLocal Sch fuel ve false).map (fun sp => (sp.1, sp.2 || s1.extra.contains p))
      | _ => [])

/-- `depEdges` with the local reading (helper defined here). -/
def depEdgesLocal (Sch : Schema) (fuel : Nat) : List (Nat × Nat × Bool) :=
  let V := Sch.allShapes
  dedupL <| (List.range V.length).flatMap (fun i =>
    match V[i]? with
    | none => []
    | some s1 => V.zipIdx.filterMap (fun sj =>
        if (referencesOfLocal Sch fuel s1).any (fun r => Shape.beq r.1 sj.1) then
          some (i, sj.2, (referencesOfLocal Sch fuel s1).any (fun r => Shape.beq r.1 sj.1 && r.2))
        else none))

/-- The negation requirement with the local reading (helper defined here; the rest as in
`negationRequirement`). -/
def negationRequirementLocal (Sch : Schema) (fuel : Nat) : Bool :=
  let E := (depEdgesLocal Sch fuel).map (fun e => (e.1, e.2.1))
  let R := iterateN (reachStep E) Sch.allShapes.length (dedupL E)
  (depEdgesLocal Sch fuel).all (fun e => !(e.2.2 && (e.1 == e.2.1 || R.contains (e.2.1, e.1))))

/-- Shape `S` has `ex:p @<B>` under a ShapeNot via the label `B`, and `B` refers back to `S`. -/
def sch23 : Schema := schemaOf
  [shapeE (some (exL "S")) (some (tcE (exI "p") (some (.shapeNot none (.ref (exL "B")))))),
   shapeE (some (exL "B")) (some (tcE (exI "q") (some (.ref (exL "S")))))]

/-- NSHEX-23 (ShEx 5.7.4): "s2 appears under an odd number of ShapeNot in the shapeExprRef
closure of tc.valueExpr" does not say whether nots are counted along the whole chain of
references (the module's reading) or only inside the shape expression where the shape is found
(`atomicShapesPolLocal`, helper defined here).  On `sch23` the reference from S to B is
negated on the first reading and not on the second, so the first reading puts a negated
reference on a cycle (the schema violates the negation requirement) and the second does not. -/
theorem nshex_23_parity_per_chain_or_local :
    depEdges sch23 F = [(0, 1, true), (1, 0, false)] ∧
    depEdgesLocal sch23 F = [(0, 1, false), (1, 0, false)] ∧
    negationRequirement sch23 F = false ∧ negationRequirementLocal sch23 F = true := by
  decide +kernel

end LeanSemanticWeb.Specs.Shex.DefectProofs2
