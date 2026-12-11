import Owl2Verify.SemWeb.Full.RifPrd.Conformance
import Owl2Verify.SemWeb.Full.RifPrd.Schema

/-!
# RIF-PRD Part 16 (completion pass): XML serialisation, and the RIF-Core form of §7.3

An XML serialiser for the abstract syntax of conditions (§8.3) and for the RIF-Core rules
produced by the steps of §7.3 (`Rule.toCore`, `Conformance.lean`): step 4 "Convert action blocks.
The action block, in each rule, should be replaced by a conjunction, and, inside the conjunction,
each assert action should be replaced by its target atomic formula" yields `<then><And><formula>
... </formula>...</And></then>`, step 1 drops the `behavior` element, steps 2–3 give one `Forall`
with all declarations and no `pattern`. The character content of `Const` and `Var` is built by the
PARAMETERS `mkC` and `mkV`. Attributes (`type`, `ordered`) are not represented (see `Schema.lean`).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

section ToXml
variable {A C : Type} (mkC : C → A) (mkV : Var → A)

/-- `<Const>`. -/
def constX (c : C) : XNode A := .elem .Const [.leaf (mkC c)]

mutual
/-- §8.3.1 TERM: Const, Var, `<List><items>...</items></List>`, `<External><content><Expr><op>
Const </op><args> TERM+ </args>?</Expr></content></External>`. -/
def termX : Term C → XNode A
  | .const c => constX mkC c
  | .var x => .elem .Var [.leaf (mkV x)]
  | .list ts => .elem .List [.elem .items (termXL ts)]
  | .pos f args => .elem .External [.elem .content [.elem .Expr
      (.elem .op [constX mkC f] :: (match args with
        | [] => []
        | _ => [.elem .args (termXL args)]))]]
/-- Over a list. -/
def termXL : List (Term C) → List (XNode A)
  | [] => []
  | t :: ts => termX t :: termXL ts
end

/-- `op` and optional `args` of an Atom. -/
def unitermX (p : C) (args : List (Term C)) : List (XNode A) :=
  .elem .op [constX mkC p] :: (match args with
    | [] => []
    | _ => [.elem .args (termXL mkC mkV args)])

/-- §8.3.2 ATOMIC. -/
def atomicX : Atomic C → XNode A
  | .atom p args => .elem .Atom (unitermX mkC mkV p args)
  | .equal a b => .elem .Equal [.elem .left [termX mkC mkV a], .elem .right [termX mkC mkV b]]
  | .member a b => .elem .Member [.elem .instance_ [termX mkC mkV a], .elem .class_ [termX mkC mkV b]]
  | .subclass a b => .elem .Subclass [.elem .sub [termX mkC mkV a], .elem .super [termX mkC mkV b]]
  | .frame o s => .elem .Frame (.elem .object [termX mkC mkV o] ::
      s.map fun kv => .elem .slot [termX mkC mkV kv.1, termX mkC mkV kv.2])
  | .external p args => .elem .External [.elem .content [.elem .Atom (unitermX mkC mkV p args)]]

mutual
/-- §8.3.3 FORMULA (negation as `INeg`). -/
def formulaX : Formula C → XNode A
  | .atomic a => atomicX mkC mkV a
  | .and fs => .elem .And (formulaXL fs)
  | .or fs => .elem .Or (formulaXL fs)
  | .not f => .elem .INeg [.elem .formula [formulaX f]]
  | .ex xs f => .elem .Exists (xs.map (fun x => .elem .declare [.elem .Var [.leaf (mkV x)]]) ++
      [.elem .formula [formulaX f]])
/-- Each formula wrapped in a `formula` element. -/
def formulaXL : List (Formula C) → List (XNode A)
  | [] => []
  | f :: fs => .elem .formula [formulaX f] :: formulaXL fs
end

/-- §7.3 the RIF-Core XML form of a core rule: `<Forall><declare>...</declare>* <formula>
<Implies><if> body </if><then><And><formula> head[i] </formula>*</And></then></Implies>
</formula></Forall>` (no `Forall` without variables, no `Implies` without a body). -/
def CoreRule.toXml (r : CoreRule C) : XNode A :=
  let head : XNode A := .elem .And (r.head.map fun a => .elem .formula [atomicX mkC mkV a])
  let clause : XNode A := match r.body with
    | some b => .elem .Implies [.elem .if_ [formulaX mkC mkV b], .elem .then_ [head]]
    | none => head
  match r.vars with
  | [] => clause
  | vs => .elem .Forall (vs.map (fun x => .elem .declare [.elem .Var [.leaf (mkV x)]]) ++
      [.elem .formula [clause]])

/-- The tags of the children of an element (a skeleton used in checks). -/
def XNode.childTags : XNode A → List Tag
  | .elem _ cs => cs.filterMap fun n => match n with
    | .elem t _ => some t
    | .leaf _ => none
  | .leaf _ => []

end ToXml

end Owl2Verify.SemWeb.Full.RifPrd
