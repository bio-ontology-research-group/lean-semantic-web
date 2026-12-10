import Owl2Verify.SemWeb.Full.RifPrd.Syntax

/-!
# RIF-PRD Part 9: XML syntax (Section 8) and the XML schema (Appendix 13)

The XML syntax is modelled as trees of elements whose tags are the element names of the
pseudo-schemas, with leaves carrying the character content. PARAMETERS: XML parsing itself, the
character content (type `A`), and its interpretation: constants (`Const type="..."` with its
literal, including relative IRIs made absolute with xml:base, §8.2), variable names, IRIs of
locations/profiles/strategies, and the Priority integer. The `id` and `meta` sub-elements
(annotations, §8.7) carry no semantics and are skipped. Parsing functions take fuel (the depth
of the tree suffices). `parseDocument` maps an XML document to the abstract syntax of §§2–5.
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

/-- Element names of the RIF-PRD XML syntax (§8.3–8.7, Appendix 13). -/
inductive Tag where
  | Document | directive | payload | Import | location | profile
  | Group | behavior | ConflictResolution | Priority | sentence
  | Forall | declare | pattern | formula | Implies | if_ | then_
  | Do | actionVar | actions | New | Assert | Retract | Modify | Execute | target
  | And | Or | INeg | Exists
  | Atom | Equal | Member | Subclass | Frame | External | content | Expr | op | args
  | left | right | instance_ | class_ | sub | super | object | slot | List | items
  | Const | Var | id | meta_
  deriving DecidableEq, Repr

/-- An XML element tree; `leaf a` is character content (e.g. the literal of a `Const`, with its
`type` attribute folded into `a`). -/
inductive XNode (A : Type) where
  | elem : Tag → List (XNode A) → XNode A
  | leaf : A → XNode A

/-- PARAMETERS: interpretation of character content. -/
structure XmlParams (A C : Type) where
  const : A → Option C
  var : A → Option Var
  iri : A → Option C
  int : A → Option Int

section Parse
variable {A C : Type} (X : XmlParams A C)

/-- Drop the annotation sub-elements `id` and `meta` (§8.7.1). -/
def dropMeta : List (XNode A) → List (XNode A)
  | [] => []
  | .elem .id _ :: ns => dropMeta ns
  | .elem .meta_ _ :: ns => dropMeta ns
  | n :: ns => n :: dropMeta ns

/-- Sequence a list of options. -/
def optAll {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: as => (optAll as).map (a :: ·)

/-- The single leaf of an element's content. -/
def leafOf : List (XNode A) → Option A
  | [.leaf a] => some a
  | _ => none

/-- §8.3.1 TERM ::= [ Const | Var | List | External ] (fuel-bounded). -/
def parseTerm : Nat → XNode A → Option (Term C)
  | 0, _ => none
  | _ + 1, .elem .Const cs => (leafOf (dropMeta cs)).bind X.const |>.map Term.const
  | _ + 1, .elem .Var cs => (leafOf (dropMeta cs)).bind X.var |>.map Term.var
  -- §8.3.1.3 "<List> <items ordered="yes"> GROUNDTERM+ </items>? </List>"
  | k + 1, .elem .List cs => match dropMeta cs with
      | [] => some (.list [])
      | [.elem .items ts] => (optAll (ts.map (parseTerm k))).map Term.list
      | _ => none
  -- §8.3.1.4 "<External> <content> <Expr> <op> Const </op> <args ordered="yes"> TERM+ </args>?"
  | k + 1, .elem .External cs => match dropMeta cs with
      | [.elem .content [.elem .Expr ecs]] => match dropMeta ecs with
        | [.elem .op [c]] => match parseTerm k c with
          | some (.const f) => some (.pos f [])
          | _ => none
        | [.elem .op [c], .elem .args ts] => match parseTerm k c, optAll (ts.map (parseTerm k)) with
          | some (.const f), some as => some (.pos f as)
          | _, _ => none
        | _ => none
      | _ => none
  | _, _ => none

/-- `op` and optional `args` of an Atom (or Expr): §8.3.2.1. -/
def parseUniterm (k : Nat) (cs : List (XNode A)) : Option (C × List (Term C)) :=
  match dropMeta cs with
  | [.elem .op [c]] => match parseTerm X k c with
    | some (.const p) => some (p, [])
    | _ => none
  | [.elem .op [c], .elem .args ts] => match parseTerm X k c, optAll (ts.map (parseTerm X k)) with
    | some (.const p), some as => some (p, as)
    | _, _ => none
  | _ => none

/-- Frame slots "<slot ordered="yes"> TERM TERM </slot>*". -/
def parseSlots (k : Nat) : List (XNode A) → Option (List (Term C × Term C))
  | [] => some []
  | .elem .slot [a, b] :: ns => match parseTerm X k a, parseTerm X k b, parseSlots k ns with
    | some a', some b', some s => some ((a', b') :: s)
    | _, _, _ => none
  | _ => none

/-- §8.3.2 ATOMIC ::= [ Atom | Equal | Member | Subclass | Frame | External ]. -/
def parseAtomic (k : Nat) : XNode A → Option (Atomic C)
  | .elem .Atom cs => (parseUniterm X k cs).map fun pa => .atom pa.1 pa.2
  | .elem .Equal cs => match dropMeta cs with
    | [.elem .left [a], .elem .right [b]] => match parseTerm X k a, parseTerm X k b with
      | some a', some b' => some (.equal a' b')
      | _, _ => none
    | _ => none
  | .elem .Member cs => match dropMeta cs with
    | [.elem .instance_ [a], .elem .class_ [b]] => match parseTerm X k a, parseTerm X k b with
      | some a', some b' => some (.member a' b')
      | _, _ => none
    | _ => none
  | .elem .Subclass cs => match dropMeta cs with
    | [.elem .sub [a], .elem .super [b]] => match parseTerm X k a, parseTerm X k b with
      | some a', some b' => some (.subclass a' b')
      | _, _ => none
    | _ => none
  | .elem .Frame cs => match dropMeta cs with
    | .elem .object [o] :: slots => match parseTerm X k o, parseSlots X k slots with
      | some o', some s => some (.frame o' s)
      | _, _ => none
    | _ => none
  -- §8.3.2.6 "<External> <content> Atom </content> </External>"
  | .elem .External cs => match dropMeta cs with
    | [.elem .content [.elem .Atom acs]] => (parseUniterm X k acs).map fun pa => .external pa.1 pa.2
    | _ => none
  | _ => none

/-- §8.3.3 FORMULA ::= [ ATOMIC | And | Or | INeg | Exists ]. -/
def parseFormula : Nat → XNode A → Option (Formula C)
  | 0, _ => none
  | k + 1, .elem .And cs => (optAll ((dropMeta cs).map fun n => match n with
      | .elem .formula [f] => parseFormula k f
      | _ => none)).map Formula.and
  | k + 1, .elem .Or cs => (optAll ((dropMeta cs).map fun n => match n with
      | .elem .formula [f] => parseFormula k f
      | _ => none)).map Formula.or
  | k + 1, .elem .INeg cs => match dropMeta cs with
    | [.elem .formula [f]] => (parseFormula k f).map Formula.not
    | _ => none
  | k + 1, .elem .Exists cs =>
      let ds := (dropMeta cs).filter fun n => match n with | .elem .declare _ => true | _ => false
      let fs := (dropMeta cs).filter fun n => match n with | .elem .formula _ => true | _ => false
      match fs with
      | [.elem .formula [f]] =>
          match optAll (ds.map fun d => match d with
              | .elem .declare [v] => match parseTerm X k v with
                | some (.var x) => some x
                | _ => none
              | _ => none), parseFormula k f with
          | some xs, some f' => if xs.isEmpty then none else some (.ex xs f')
          | _, _ => none
      | _ => none
  | k + 1, n => (parseAtomic X k n).map Formula.atomic

/-- §8.4.1 ACTION ::= [ Assert | Retract | Modify | Execute ]. -/
def parseAction (k : Nat) : XNode A → Option (Action C)
  -- "<Assert> <target> [ Atom | Frame | Member ] </target> </Assert>"
  | .elem .Assert cs => match dropMeta cs with
    | [.elem .target [n@(.elem .Atom _)]] | [.elem .target [n@(.elem .Frame _)]]
    | [.elem .target [n@(.elem .Member _)]] => (parseAtomic X k n).map Action.assert
    | _ => none
  -- "<Retract> <target ordered="yes"?> [ Atom | Frame | TERM | TERM TERM ] </target>"
  | .elem .Retract cs => match dropMeta cs with
    | [.elem .target [n@(.elem .Atom _)]] | [.elem .target [n@(.elem .Frame _)]] =>
        (parseAtomic X k n).map Action.retract
    | [.elem .target [t]] => (parseTerm X k t).map Action.retractObj
    | [.elem .target [o, s]] => match parseTerm X k o, parseTerm X k s with
      | some o', some s' => some (.retractSlot o' s')
      | _, _ => none
    | _ => none
  -- "<Modify> <target> Frame </target> </Modify>"
  | .elem .Modify cs => match dropMeta cs with
    | [.elem .target [n@(.elem .Frame _)]] => (parseAtomic X k n).map Action.modify
    | _ => none
  -- "<Execute> <target> Atom </target> </Execute>"
  | .elem .Execute cs => match dropMeta cs with
    | [.elem .target [.elem .Atom acs]] => (parseUniterm X k acs).map fun pa => .execute pa.1 pa.2
    | _ => none
  | _ => none

/-- §8.4.2 ACTION_BLOCK ::= [ Do | And | Atom | Frame ]; "simple action blocks that contain only
one or more assert actions SHOULD be serialized ... as a single asserted Atom or Frame, or as a
conjunction of the asserted facts" (read as Do with Assert actions). -/
def parseActionBlock (k : Nat) : XNode A → Option (ActionBlock C)
  | .elem .Do cs =>
      let avs := (dropMeta cs).filter fun n => match n with | .elem .actionVar _ => true | _ => false
      let acts := (dropMeta cs).filter fun n => match n with | .elem .actions _ => true | _ => false
      match acts with
      | [.elem .actions as] =>
          match optAll (avs.map fun n => match n with
              -- "<actionVar ordered="yes"> Var [ New | Frame ] </actionVar>"
              | .elem .actionVar [v, .elem .New _] => match parseTerm X k v with
                | some (.var x) => some (x, Binding.new)
                | _ => none
              | .elem .actionVar [v, f@(.elem .Frame _)] => match parseTerm X k v, parseAtomic X k f with
                | some (.var x), some (.frame o s) => some (x, Binding.frame o s)
                | _, _ => none
              | _ => none), optAll (as.map (parseAction X k)) with
          | some ds, some as' => some ⟨ds, as'⟩
          | _, _ => none
      | _ => none
  -- "And (' ( IRIMETA? (Atom | Frame) )* ')'": formulas MUST be Atoms and/or Frames
  | .elem .And cs => (optAll ((dropMeta cs).map fun n => match n with
      | .elem .formula [a@(.elem .Atom _)] | .elem .formula [a@(.elem .Frame _)] =>
          (parseAtomic X k a).map Action.assert
      | _ => none)).map fun as => ⟨[], as⟩
  | n@(.elem .Atom _) | n@(.elem .Frame _) => (parseAtomic X k n).map fun a => ⟨[], [.assert a]⟩
  | _ => none

/-- §8.5.1 RULE ::= [ Implies | Forall | ACTION_BLOCK ]. -/
def parseRule : Nat → XNode A → Option (Rule C)
  | 0, _ => none
  -- "<Implies> <if> FORMULA </if> <then> ACTION_BLOCK </then> </Implies>"
  | k + 1, .elem .Implies cs => match dropMeta cs with
    | [.elem .if_ [c], .elem .then_ [a]] => match parseFormula X k c, parseActionBlock X k a with
      | some c', some a' => some (.cond c' a')
      | _, _ => none
    | _ => none
  -- "<Forall> <declare> Var </declare>+ <pattern> FORMULA </pattern>* <formula> RULE </formula>"
  | k + 1, .elem .Forall cs =>
      let ds := (dropMeta cs).filter fun n => match n with | .elem .declare _ => true | _ => false
      let ps := (dropMeta cs).filter fun n => match n with | .elem .pattern _ => true | _ => false
      let fs := (dropMeta cs).filter fun n => match n with | .elem .formula _ => true | _ => false
      match fs with
      | [.elem .formula [r]] =>
          match optAll (ds.map fun d => match d with
              | .elem .declare [v] => match parseTerm X k v with
                | some (.var x) => some x
                | _ => none
              | _ => none),
            optAll (ps.map fun p => match p with
              | .elem .pattern [f] => parseFormula X k f
              | _ => none), parseRule k r with
          | some xs, some ps', some r' => if xs.isEmpty then none else some (.forallR xs ps' r')
          | _, _, _ => none
      | _ => none
  | k + 1, n => (parseActionBlock X k n).map Rule.uncond

/-- §8.5.2 Group: "<behavior> <ConflictResolution> xsd:anyURI </ConflictResolution>? <Priority>
-10,000 ≤ xsd:int ≤ 10,000 </Priority>? </behavior>? <sentence> [ RULE | Group ] </sentence>*". -/
def parseGroup : Nat → XNode A → Option (Sentence C)
  | 0, _ => none
  | k + 1, .elem .Group cs =>
      let bs := (dropMeta cs).filter fun n => match n with | .elem .behavior _ => true | _ => false
      let ss := (dropMeta cs).filter fun n => match n with | .elem .sentence _ => true | _ => false
      let beh : Option (Option C × Option Int) := match bs with
        | [] => some (none, none)
        | [.elem .behavior b] => match b with
          | [] => some (none, none)
          | [.elem .ConflictResolution [.leaf s]] => (X.iri s).map fun i => (some i, none)
          | [.elem .Priority [.leaf p]] => (X.int p).bind fun i =>
              if -10000 ≤ i ∧ i ≤ 10000 then some (none, some i) else none
          | [.elem .ConflictResolution [.leaf s], .elem .Priority [.leaf p]] =>
              match X.iri s, X.int p with
              | some i, some q => if -10000 ≤ q ∧ q ≤ 10000 then some (some i, some q) else none
              | _, _ => none
          | _ => none
        | _ => none
      match beh, optAll (ss.map fun n => match n with
          | .elem .sentence [g@(.elem .Group _)] => parseGroup k g
          | .elem .sentence [r] => (parseRule X k r).map Sentence.rule
          | _ => none) with
      | some (st, pr), some ss' => some (.group st pr ss')
      | _, _ => none
  | _, _ => none

/-- §8.6.2 Document: "<Document> <directive> Import </directive>* <payload> Group </payload>?
</Document>", §8.6.1 "<Import> <location> xsd:anyURI </location> <profile> xsd:anyURI
</profile>? </Import>". -/
def parseDocument (k : Nat) : XNode A → Option (Document C)
  | .elem .Document cs =>
      let dirs := (dropMeta cs).filter fun n => match n with | .elem .directive _ => true | _ => false
      let pls := (dropMeta cs).filter fun n => match n with | .elem .payload _ => true | _ => false
      let imps := optAll (dirs.map fun d => match d with
        | .elem .directive [.elem .Import ics] => match dropMeta ics with
          | [.elem .location [.leaf l]] => (X.iri l).map fun i => (⟨i, none⟩ : Import C)
          | [.elem .location [.leaf l], .elem .profile [.leaf p]] =>
              match X.iri l, X.iri p with
              | some i, some q => some ⟨i, some q⟩
              | _, _ => none
          | _ => none
        | _ => none)
      let grp : Option (Option (Group C)) := match pls with
        | [] => some none
        | [.elem .payload [g]] => match parseGroup X k g with
          | some (.group st pr ss) => some (some ⟨st, pr, ss⟩)
          | _ => none
        | _ => none
      match imps, grp with
      | some is, some g => some ⟨is, g⟩
      | _, _ => none
  | _ => none

end Parse

end Owl2Verify.SemWeb.Full.RifPrd
