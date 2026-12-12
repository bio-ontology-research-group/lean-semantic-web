import Owl2Verify.SemWeb.Full.RifFldSwc.FldEbnf

/-!
# RIF-FLD §4 and Appendix 8: XML serialisation framework and XML Schema

Lean translation of Section 4 ("XML Serialization Framework": Definitions of
specialised schema, valid and admissible XML documents; §4.1 tags; §4.2 the mapping
χfld, both tables) and of Appendix 8 (the Baseline and Skyline XML Schema modules) of
<https://www.w3.org/TR/rif-fld/>.

* XML documents are trees (`XNode`); namespaces, DTDs and entity references are
  outside the model (entities are taken as expanded). Whitespace-only text between
  elements is not represented.
* χfld (`chiDocument`, `chiFormula`, ...) is defined on the derivation trees of the
  EBNF (`Fld.Ebnf`), because the tables map "the presentation syntax of Section EBNF
  Grammar" and must "differentiate between the terms that occur in the position of the
  individuals and the terms that occur as atomic formulas" (Atom vs Expr), which the
  derivation records. Constants are expanded to `"s"^^space` first, as the table
  assumes.
* The XML Schema is transcribed as content models (`CM`) per complex type and a
  validator (`valid`). Element types depend on the model group they occur in
  (`And-FORMULA.type`, `And-TERMULA.type`, `And-meta.type` are different types of the
  element `And`), so the validator works on (element, type) pairs. Attribute checks:
  `type` required on `Const` (xs:anyURI, taken as any string), `ordered` fixed to
  `yes`, `dialect` on `Document`, `xml:lang` on `Const`; no other attributes are
  declared, so others make an element invalid.
-/

namespace Owl2Verify.SemWeb.Full.RifFldSwc.Fld.Xml

open Fld.Ebnf
open Fld (SigCtx DocumentWF StdAlph)

/-- An XML element tree. -/
inductive XNode where
  | elem (name : String) (attrs : List (String × String)) (children : List XNode)
  | text (s : String)
  deriving Repr

mutual
def XNode.beq : XNode → XNode → Bool
  | .elem n a c, .elem n' a' c' => n == n' && a == a' && XNode.beqL c c'
  | .text s, .text s' => s == s'
  | _, _ => false
def XNode.beqL : List XNode → List XNode → Bool
  | [], [] => true
  | x :: xs, y :: ys => XNode.beq x y && XNode.beqL xs ys
  | _, _ => false
end

instance : BEq XNode := ⟨XNode.beq⟩

def el (n : String) (cs : List XNode) : XNode := .elem n [] cs
def elA (n : String) (as : List (String × String)) (cs : List XNode) : XNode := .elem n as cs
def ord : List (String × String) := [("ordered", "yes")]

/-! ## §4.2 The mapping χfld -/

/-- "The function remove-outer-quotes used in the translation removes enclosing double
quotes from a string and leaves unquoted strings untouched" (a quoted Name is stored
without its quotes). -/
def removeOuterQuotes : Name → String
  | .nc s => s
  | .quoted s => s

/-- `"unicodestring"^^space` ↦ `<Const type="space">unicodestring</Const>`, with the
annotation children of §4.2.2 first. -/
def chiConst (E : Env) (ann : List XNode) (c : Const) : XNode :=
  let r := c.expand E
  elA "Const" [("type", r.space)] (ann ++ [.text r.lit])

/-- `?name1` ↦ `<Var>χbld(name1)</Var>` as in §4.2.2 and Example 5. (The §4.2.1 table
prints `<Name>χbld(name1)</Name>`; see `chiVarAsPrinted` and Observations.) -/
def chiVar (ann : List XNode) (v : Name) : XNode := el "Var" (ann ++ [.text (removeOuterQuotes v)])

/-- The §4.2.1 row for variables, as printed. -/
def chiVarAsPrinted (v : Name) : XNode := el "Name" [.text (removeOuterQuotes v)]

def chiLoc (l : String) : XNode := el "location" [.text l]

mutual
/-- §4.2.2 `(* const? frameconj? *)` ↦ `<id>χfld(const)</id>? <meta>χfld(frameconj)</meta>?` -/
def chiMeta (E : Env) : Option Meta → List XNode
  | none => []
  | some (.mk id b) =>
    (match id with | some c => [el "id" [chiConst E [] c]] | none => []) ++
    (match b with
      | some (.frame f) => [el "meta" [chiFrame E [] f]]
      | some (.and_ fs) => [el "meta" [el "And" (chiMetaFrames E fs)]]
      | none => [])
def chiMetaFrames (E : Env) : List FrameP → List XNode
  | [] => []
  | f :: fs => el "formula" [chiFrame E [] f] :: chiMetaFrames E fs
/-- FORMULA rows: quantifiers, Implies, And/Or, Neg/Naf, `@`, External, atoms. -/
def chiFormula (E : Env) : Ebnf.Formula → XNode
  | .implies i => chiImplies E i
  | .conn m c args => el (match c with | .and_ => "And" | .or_ => "Or")
      (chiMeta E m ++ chiFormulaRoles E args)
  | .quant m q vs b => el (match q with | .exists_ => "Exists" | .forall_ => "Forall")
      (chiMeta E m ++ vs.map (fun v => el "declare" [chiVar [] v]) ++ [el "formula" [chiFormula E b]])
  | .neg m f => el "Neg" (chiMeta E m ++ [el "formula" [chiFormula E f]])
  | .naf m f => el "Naf" (chiMeta E m ++ [el "formula" [chiFormula E f]])
  | .remote m f r => el "Remote" (chiMeta E m ++ [el "formula" [chiFormula E f], el "internal" [chiModRef E r]])
  | .form f => chiForm E f
def chiFormulaRoles (E : Env) : List Ebnf.Formula → List XNode
  | [] => []
  | f :: fs => el "formula" [chiFormula E f] :: chiFormulaRoles E fs
/-- `conclusion :- condition` ↦ `<Implies><if>χfld(condition)</if><then>χfld(conclusion)</then></Implies>` -/
def chiImplies (E : Env) : Implies → XNode
  | .mk m h b => el "Implies" (chiMeta E m ++ [el "if" [chiFormula E b], el "then" [chiFormula E h]])
def chiForm (E : Env) : Form → XNode
  | .var m v => chiVar (chiMeta E m) v
  | .atomic m a => chiAtomic E (chiMeta E m) a
  | .external m a l => el "External" (chiMeta E m ++ [el "content" [chiAtomic E [] a]] ++
      (match l with | some l => [chiLoc (E.iri l)] | none => []))
/-- ATOMIC in formula position: `pred(...)` ↦ `<Atom>`. -/
def chiAtomic (E : Env) (ann : List XNode) : Atomic → XNode
  | .const c => chiConst E ann c
  | .atom u => chiUniterm E "Atom" ann u
  | .equal l r => el "Equal" (ann ++ [el "left" [chiTermula E l], el "right" [chiTermula E r]])
  | .member l r => el "Member" (ann ++ [el "instance" [chiTermula E l], el "class" [chiTermula E r]])
  | .subclass l r => el "Subclass" (ann ++ [el "sub" [chiTermula E l], el "super" [chiTermula E r]])
  | .frame f => chiFrame E ann f
/-- `pred ( )` ↦ `<Atom><op>χfld(pred)</op></Atom>`; with m ≥ 1 arguments an
`<args ordered="yes">`; with named arguments one `<slot ordered="yes"><Name>..</Name>
χfld(filler)</slot>` per argument. `tag` is `Atom` or `Expr`. -/
def chiUniterm (E : Env) (tag : String) (ann : List XNode) : Uniterm → XNode
  | .pos op args => el tag (ann ++ [el "op" [chiTermula E op]] ++
      (match args with
        | [] => []
        | _ => [elA "args" ord (chiTermulas E args)]))
  | .named op args => el tag (ann ++ [el "op" [chiTermula E op]] ++ chiNamedSlots E args)
def chiNamedSlots (E : Env) : List (Name × Termula) → List XNode
  | [] => []
  | (n, t) :: rest => elA "slot" ord [el "Name" [.text (removeOuterQuotes n)], chiTermula E t] :: chiNamedSlots E rest
/-- `inst [ key1 -> filler1 ... ]` ↦ `<Frame><object>χfld(inst)</object><slot ordered="yes">
χfld(key1) χfld(filler1)</slot> ...</Frame>` -/
def chiFrame (E : Env) (ann : List XNode) : FrameP → XNode
  | .mk o sl => el "Frame" (ann ++ [el "object" [chiTermula E o]] ++ chiFrameSlots E sl)
def chiFrameSlots (E : Env) : List (Termula × Termula) → List XNode
  | [] => []
  | (a, b) :: rest => elA "slot" ord [chiTermula E a, chiTermula E b] :: chiFrameSlots E rest
/-- TERMULA rows (same tags as FORMULA; the tables use the role `formula` in both). -/
def chiTermula (E : Env) : Termula → XNode
  | .implies i => chiImplies E i
  | .conn m c args => el (match c with | .and_ => "And" | .or_ => "Or")
      (chiMeta E m ++ chiTermulaRoles E args)
  | .quant m q vs b => el (match q with | .exists_ => "Exists" | .forall_ => "Forall")
      (chiMeta E m ++ vs.map (fun v => el "declare" [chiVar [] v]) ++ [el "formula" [chiTermula E b]])
  | .neg m t => el "Neg" (chiMeta E m ++ [el "formula" [chiTermula E t]])
  | .naf m t => el "Naf" (chiMeta E m ++ [el "formula" [chiTermula E t]])
  | .remote m t r => el "Remote" (chiMeta E m ++ [el "formula" [chiTermula E t], el "internal" [chiModRef E r]])
  | .term t => chiTermN E t
def chiTermulaRoles (E : Env) : List Termula → List XNode
  | [] => []
  | t :: ts => el "formula" [chiTermula E t] :: chiTermulaRoles E ts
def chiTermulas (E : Env) : List Termula → List XNode
  | [] => []
  | t :: ts => chiTermula E t :: chiTermulas E ts
def chiTermN (E : Env) : TermN → XNode
  | .var m v => chiVar (chiMeta E m) v
  | .expric m e => chiExpric E (chiMeta E m) e
  | .list m l => chiList E (chiMeta E m) l
  | .external m e l => el "External" (chiMeta E m ++ [el "content" [chiExpric E [] e]] ++
      (match l with | some l => [chiLoc (E.iri l)] | none => []))
  | .aggregate m a => chiAggregate E (chiMeta E m) a
def chiTerms (E : Env) : List TermN → List XNode
  | [] => []
  | t :: ts => chiTermN E t :: chiTerms E ts
/-- EXPRIC in term position: `func(...)` ↦ `<Expr>`. -/
def chiExpric (E : Env) (ann : List XNode) : Expric → XNode
  | .const c => chiConst E ann c
  | .expr u => chiUniterm E "Expr" ann u
  | .equal l r => el "Equal" (ann ++ [el "left" [chiTermula E l], el "right" [chiTermula E r]])
  | .member l r => el "Member" (ann ++ [el "instance" [chiTermula E l], el "class" [chiTermula E r]])
  | .subclass l r => el "Subclass" (ann ++ [el "sub" [chiTermula E l], el "super" [chiTermula E r]])
  | .frame f => chiFrame E ann f
/-- `List(element1 ... elementn)` ↦ `<List><items ordered="yes">...</items></List>` (n ≥ 0)
and with `| remainder` an extra `<rest>`. -/
def chiList (E : Env) (ann : List XNode) : ListT → XNode
  | .closed ts => el "List" (ann ++ [elA "items" ord (chiTerms E ts)])
  | .open_ t ts r => el "List" (ann ++ [elA "items" ord (chiTermN E t :: chiTerms E ts), el "rest" [chiTermN E r]])
/-- `AGGRFUNC { variable variable1 ... variablem | compform }` ↦ `<AGGRFUNC><declare>..
</declare> <declare>..</declare>* <formula>χfld(compform)</formula></AGGRFUNC>` -/
def chiAggregate (E : Env) (ann : List XNode) : Aggregate → XNode
  | .mk f v g b => el (match f with
      | .min => "Min" | .max => "Max" | .sum => "Sum" | .prod => "Prod"
      | .avg => "Avg" | .count => "Count" | .set => "Set" | .bag => "Bag")
      (ann ++ [el "declare" [chiVar [] v]] ++
        (match g with | some (g1, gs) => (g1 :: gs).map (fun x => el "declare" [chiVar [] x]) | none => []) ++
        [el "formula" [chiFormula E b]])
def chiModRef (E : Env) : ModRef → XNode
  | .var v => chiVar [] v
  | .const c => chiConst E [] c
  | .expr u => chiUniterm E "Expr" [] u
end

mutual
/-- `Group(clause1 ... clausen)` ↦ `<Group><sentence>χfld(clause1)</sentence> ...</Group>` -/
def chiGroup (E : Env) : Ebnf.Group → XNode
  | .mk m items => el "Group" (chiMeta E m ++ chiSentences E items)
def chiSentences (E : Env) : List (Sum Ebnf.Formula Ebnf.Group) → List XNode
  | [] => []
  | .inl f :: rest => el "sentence" [chiFormula E f] :: chiSentences E rest
  | .inr g :: rest => el "sentence" [chiGroup E g] :: chiSentences E rest
end

/-- The Document row: `<Document dialect="name"?>`, one `<directive>` per Import
(`<Import><location>..</location><profile>..</profile>?</Import>`) and per Module
(`<Module><internal>χfld(name)</internal><location>..</location></Module>`), then
`<payload>χfld(group)</payload>`. "the Prefix and Base directives are not handled by
this mapping but by expanding the associated shortcuts": `E` is built from them. -/
def chiDocument (resolve : String → String → String) (d : Ebnf.Document) : XNode :=
  let E : Env := ⟨d.prefixes, d.base, resolve⟩
  elA "Document" (match d.dialect with | some n => [("dialect", removeOuterQuotes n)] | none => [])
    (chiMeta E d.m ++
     d.imports.map (fun i => el "directive" [el "Import" (chiMeta E i.m ++ [chiLoc (E.iri i.loc)] ++
        (match i.profile with | some p => [el "profile" [.text (E.iri p)]] | none => []))]) ++
     d.modules.map (fun md => el "directive" [el "Module" (chiMeta E md.m ++
        [el "internal" [match md.name with
          | .const c => chiConst E [] c
          | .expr u => chiUniterm E "Expr" [] u], chiLoc (E.iri md.loc)])]) ++
     (match d.group with | some g => [el "payload" [chiGroup E g]] | none => []))

/-! ## Appendix 8: the XML Schema (Baseline and Skyline modules) -/

/-- Complex types and simple-content elements of the schema. Types named `...F` are
the `-FORMULA.type`s, `...T` the `-TERMULA.type`s. -/
inductive XT where
  | Document | directive | DIRECTIVE_IMPORT | DIRECTIVE_MODULE | payload | Import | Module
  | location | profile | Group | sentence | Implies | if_ | then_
  | AndF | OrF | ExistsF | ForallF | NegF | NafF | RemoteF
  | AndT | OrT | ExistsT | ForallT | NegT | NafT | RemoteT
  | formula | termula | declare | internal
  | ExternalForm | contentForm | ExternalTerm | contentTerm
  | Atom | Expr | op | args | slotUniterm | Equal | left | right | Member | Subclass
  | instance_ | class_ | sub | super | Frame | object | slotFrame
  | List | items | rest | AGGREGATE | Const | Name | Var | id | meta_ | AndMeta | formulaMeta
  deriving DecidableEq, Repr

/-- Model groups `FORMULA`, `FORM`, `ATOMIC`, `TERMULA`, `TERM`, `EXPRIC`, `IRIMETA`,
`UNITERM`, `LISTELEMENTS` (Skyline: FORMULA and TERMULA redefined to add `Implies`). -/
inductive G where
  | FORMULA | FORM | ATOMIC | TERMULA | TERM | EXPRIC
  deriving DecidableEq, Repr

/-- Content-model particles. `el n t min max`: element `n` of type `t`; `grp g min max`;
`seq`, `choice`; `max = none` is "unbounded". -/
inductive CM where
  | el (n : String) (t : XT) (min : Nat) (max : Option Nat)
  | grp (g : G) (min : Nat) (max : Option Nat)
  | seq (ps : List CM)
  | choice (ps : List CM) (min : Nat) (max : Option Nat)

/-- The (element name, type) choices of a model group. -/
def G.members : G → List (Sum (String × XT) G)
  | .FORMULA => [.inl ("And", .AndF), .inl ("Or", .OrF), .inl ("Exists", .ExistsF),
      .inl ("Forall", .ForallF), .inl ("Neg", .NegF), .inl ("Naf", .NafF), .inl ("Remote", .RemoteF),
      .inr .FORM, .inl ("Implies", .Implies)]
  | .FORM => [.inl ("Var", .Var), .inr .ATOMIC, .inl ("External", .ExternalForm)]
  | .ATOMIC => [.inl ("Const", .Const), .inl ("Atom", .Atom), .inl ("Equal", .Equal),
      .inl ("Member", .Member), .inl ("Subclass", .Subclass), .inl ("Frame", .Frame)]
  | .TERMULA => [.inl ("And", .AndT), .inl ("Or", .OrT), .inl ("Exists", .ExistsT),
      .inl ("Forall", .ForallT), .inl ("Neg", .NegT), .inl ("Naf", .NafT), .inl ("Remote", .RemoteT),
      .inr .TERM, .inl ("Implies", .Implies)]
  | .TERM => [.inl ("Var", .Var), .inr .EXPRIC, .inl ("List", .List), .inl ("External", .ExternalTerm),
      .inl ("Min", .AGGREGATE), .inl ("Max", .AGGREGATE), .inl ("Sum", .AGGREGATE),
      .inl ("Prod", .AGGREGATE), .inl ("Avg", .AGGREGATE), .inl ("Count", .AGGREGATE),
      .inl ("Set", .AGGREGATE), .inl ("Bag", .AGGREGATE)]
  | .EXPRIC => [.inl ("Const", .Const), .inl ("Expr", .Expr), .inl ("Equal", .Equal),
      .inl ("Member", .Member), .inl ("Subclass", .Subclass), .inl ("Frame", .Frame)]

/-- The type an element named `n` gets in group `g` (groups nest at most three deep). -/
def G.typeOf (g : G) (n : String) : Option XT :=
  let look := fun (l : List (Sum (String × XT) G)) (k : G → Option XT) =>
    l.foldr (fun m acc => match acc with
      | some t => some t
      | none => match m with
        | .inl (n', t) => if n' = n then some t else none
        | .inr g' => k g') none
  look g.members (fun g1 => look g1.members (fun g2 => look g2.members (fun _ => none)))

/-- `<xs:group ref="IRIMETA" minOccurs="0" maxOccurs="1"/>` = `id? meta?` -/
def iriMeta : CM := .seq [.el "id" .id 0 (some 1), .el "meta" .meta_ 0 (some 1)]

def one (n : String) (t : XT) : CM := .el n t 1 (some 1)

/-- The content model of each complex type, transcribed from Appendix 8. `none` marks
simple or mixed content, handled by `textType`. -/
def XT.content : XT → Option CM
  -- Skyline
  | .Document => some (.seq [iriMeta, .el "directive" .directive 0 none, .el "payload" .payload 0 (some 1)])
  | .directive => some (.choice [one "DIRECTIVE-IMPORT" .DIRECTIVE_IMPORT, one "DIRECTIVE-MODULE" .DIRECTIVE_MODULE] 1 (some 1))
  | .DIRECTIVE_IMPORT => some (one "Import" .Import)
  | .DIRECTIVE_MODULE => some (one "Module" .Module)
  | .payload => some (one "Group" .Group)
  | .Import => some (.seq [iriMeta, one "location" .location, .el "profile" .profile 0 (some 1)])
  | .Module => some (.seq [iriMeta, .choice [one "Const" .Const, one "Expr" .Expr] 1 (some 1), one "location" .location])
  | .Group => some (.seq [iriMeta, .el "sentence" .sentence 0 none])
  | .sentence => some (.choice [.grp .FORMULA 1 (some 1), one "Group" .Group] 1 (some 1))
  | .Implies => some (.seq [iriMeta, one "if" .if_, one "then" .then_])
  | .if_ => some (.grp .FORMULA 1 (some 1))
  | .then_ => some (.grp .FORMULA 1 (some 1))
  -- Baseline, FORMULA types
  | .AndF => some (.seq [iriMeta, .el "formula" .formula 0 none])
  | .OrF => some (.seq [iriMeta, .el "formula" .formula 0 none])
  | .ExistsF => some (.seq [iriMeta, .el "declare" .declare 0 none, one "formula" .formula])
  | .ForallF => some (.seq [iriMeta, .el "declare" .declare 0 none, one "formula" .formula])
  | .NegF => some (.seq [iriMeta, one "formula" .formula])
  | .NafF => some (.seq [iriMeta, one "formula" .formula])
  | .RemoteF => some (.seq [iriMeta, one "formula" .formula, one "internal" .internal])
  | .internal => some (.grp .TERM 1 (some 1))
  | .formula => some (.grp .FORMULA 1 (some 1))
  | .declare => some (one "Var" .Var)
  | .ExternalForm => some (.seq [iriMeta, one "content" .contentForm, .el "location" .location 0 (some 1)])
  | .contentForm => some (.grp .ATOMIC 1 (some 1))
  | .Atom => some (.seq [iriMeta, one "op" .op,
      .choice [.el "args" .args 0 (some 1), .el "slot" .slotUniterm 0 none] 1 (some 1)])
  | .Expr => some (.seq [iriMeta, one "op" .op,
      .choice [.el "args" .args 0 (some 1), .el "slot" .slotUniterm 0 none] 1 (some 1)])
  | .op => some (.grp .TERMULA 1 (some 1))
  | .args => some (.grp .TERMULA 1 none)
  | .slotUniterm => some (.seq [one "Name" .Name, .grp .TERMULA 1 (some 1)])
  | .Equal => some (.seq [iriMeta, one "left" .left, one "right" .right])
  | .left => some (.grp .TERMULA 1 (some 1))
  | .right => some (.grp .TERMULA 1 (some 1))
  | .Member => some (.seq [iriMeta, one "instance" .instance_, one "class" .class_])
  | .Subclass => some (.seq [iriMeta, one "sub" .sub, one "super" .super])
  | .instance_ => some (.grp .TERMULA 1 (some 1))
  | .class_ => some (.grp .TERMULA 1 (some 1))
  | .sub => some (.grp .TERMULA 1 (some 1))
  | .super => some (.grp .TERMULA 1 (some 1))
  | .Frame => some (.seq [iriMeta, one "object" .object, .el "slot" .slotFrame 0 none])
  | .object => some (.grp .TERMULA 1 (some 1))
  | .slotFrame => some (.seq [.grp .TERMULA 1 (some 1), .grp .TERMULA 1 (some 1)])
  -- Baseline, TERMULA types
  | .AndT => some (.seq [iriMeta, .el "termula" .termula 0 none])
  | .OrT => some (.seq [iriMeta, .el "termula" .termula 0 none])
  | .ExistsT => some (.seq [iriMeta, .el "declare" .declare 0 none, one "termula" .termula])
  | .ForallT => some (.seq [iriMeta, .el "declare" .declare 0 none, one "termula" .termula])
  | .NegT => some (.seq [iriMeta, one "termula" .termula])
  | .NafT => some (.seq [iriMeta, one "termula" .termula])
  | .RemoteT => some (.seq [iriMeta, one "termula" .termula, one "internal" .internal])
  | .termula => some (.grp .TERMULA 1 (some 1))
  | .List => some (.seq [iriMeta, .seq [.el "items" .items 0 (some 1), .el "rest" .rest 0 (some 1)]])
  | .items => some (.grp .TERM 1 none)
  | .rest => some (.grp .TERM 1 (some 1))
  | .ExternalTerm => some (.seq [iriMeta, one "content" .contentTerm, .el "location" .location 0 (some 1)])
  | .contentTerm => some (.grp .EXPRIC 1 (some 1))
  | .AGGREGATE => some (.seq [iriMeta, .el "declare" .declare 2 none, one "formula" .formula])
  | .id => some (one "Const" .Const)
  | .meta_ => some (.choice [one "Frame" .Frame, one "And" .AndMeta] 1 (some 1))
  | .AndMeta => some (.el "formula" .formulaMeta 0 none)
  | .formulaMeta => some (one "Frame" .Frame)
  | _ => none

/-- Attributes each type declares (name, fixed value if any). -/
def XT.attrs : XT → _root_.List (String × Option String)
  | .Document => [("dialect", none)]
  | .args | .slotUniterm | .slotFrame | .items => [("ordered", some "yes")]
  | .Const => [("type", none), ("xml:lang", none)]
  | _ => []

def attrsOK (t : XT) (as : _root_.List (String × String)) : Bool :=
  as.all (fun a => (t.attrs.find? (fun d => d.1 == a.1)).any (fun d => d.2.all (· == a.2))) &&
  (t != .Const || as.any (fun a => a.1 == "type"))

/-- Element children (text skipped) and the text children. -/
def elems : List XNode → List (String × XNode)
  | [] => []
  | .elem n a c :: rest => (n, .elem n a c) :: elems rest
  | .text _ :: rest => elems rest

def hasText : List XNode → Bool
  | [] => false
  | .text _ :: _ => true
  | _ :: rest => hasText rest

mutual
/-- `valid n t x`: element `x` is valid as an instance of type `t` (fuel `n`). Mixed
types `Const` and `Var` (`mixed="true"`, IRIMETA children); simple types `Name`
(xs:string), `location`, `profile` (xs:anyURI): text only. -/
def valid : Nat → XT → XNode → Bool
  | 0, _, _ => false
  | n + 1, t, .elem _ as cs =>
    attrsOK t as &&
    match t with
    | .Const | .Var => (matchCM n iriMeta (elems cs)).any (·.isEmpty)
    | .Name | .location | .profile => (elems cs).isEmpty
    | _ => match t.content with
      | some cm => !hasText cs && (matchCM n cm (elems cs)).any (·.isEmpty)
      | none => false
  | _ + 1, _, .text _ => false
/-- All possible remainders after matching a particle against a prefix of the children. -/
def matchCM : Nat → CM → List (String × XNode) → List (List (String × XNode))
  | 0, _, _ => []
  | n + 1, .el nm t mn mx, cs => matchRep n (.el nm t 1 (some 1)) mn mx cs
  | n + 1, .grp g mn mx, cs => matchRep n (.grp g 1 (some 1)) mn mx cs
  | n + 1, .seq ps, cs => matchSeq n ps cs
  | n + 1, .choice ps mn mx, cs => matchRep n (.choice ps 1 (some 1)) mn mx cs
/-- one occurrence of a particle -/
def matchOne : Nat → CM → List (String × XNode) → List (List (String × XNode))
  | 0, _, _ => []
  | n + 1, .el nm t _ _, (nm', x) :: rest => if nm == nm' && valid n t x then [rest] else []
  | _ + 1, .el _ _ _ _, [] => []
  | n + 1, .grp g _ _, (nm', x) :: rest => match g.typeOf nm' with
    | some t => if valid n t x then [rest] else []
    | none => []
  | _ + 1, .grp _ _ _, [] => []
  | n + 1, .seq ps, cs => matchSeq n ps cs
  | n + 1, .choice ps _ _, cs => matchAlts n ps cs
/-- `min`..`max` repetitions of one occurrence -/
def matchRep : Nat → CM → Nat → Option Nat → List (String × XNode) → List (List (String × XNode))
  | 0, _, _, _, _ => []
  | n + 1, p, mn, mx, cs =>
    let stop := if mn = 0 then [cs] else []
    let more := if mx = some 0 then [] else
      (matchOne n p cs).flatMap (fun r =>
        if r.length < cs.length || mn > 0 then matchRep n p (mn - 1) (mx.map (· - 1)) r else [])
    stop ++ more
def matchSeq : Nat → List CM → List (String × XNode) → List (List (String × XNode))
  | 0, _, _ => []
  | _ + 1, [], cs => [cs]
  | n + 1, p :: ps, cs => (matchCM n p cs).flatMap (fun r => matchSeq n ps r)
def matchAlts : Nat → List CM → List (String × XNode) → List (List (String × XNode))
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | n + 1, p :: ps, cs => matchCM n p cs ++ matchAlts n ps cs
end

mutual
def XNode.size : XNode → Nat
  | .elem _ _ cs => 1 + XNode.sizeL cs
  | .text _ => 1
def XNode.sizeL : List XNode → Nat
  | [] => 0
  | x :: xs => XNode.size x + XNode.sizeL xs
end

/-- §4 Definition (Valid XML document in RIF-FLD): "valid with respect to the XML
schema in Appendix XML Schema for RIF-FLD" (root element `Document`; the extension
points are specialised to no elements). The fuel `4 * size + 8` bounds the recursion
depth of the validator. -/
def ValidDoc (x : XNode) : Bool :=
  match x with
  | .elem "Document" _ _ => valid (4 * x.size + 8) .Document x
  | _ => false

/-- §4 Definition (Admissible XML document): "a valid FLD document in that syntax that
is the image of a well-formed RIF-FLD document in the presentation syntax ... under the
presentation-to-XML syntax mapping χfld". Well-formedness (§2.8) is relative to a
signature context `G` (the dialect's choices). -/
def Admissible {N : Type} (G : SigCtx StdAlph N) (isAbsIRI : String → Prop)
    (resolve : String → String → String) (x : XNode) : Prop :=
  ValidDoc x = true ∧ ∃ d : Ebnf.Document, DocumentWF G isAbsIRI (d.toFld resolve) ∧ chiDocument resolve d = x

/-- §4 Definition (Specialization of RIF-FLD schema to a dialect schema): "elimination of
some elements and attributes, restriction of the XML types of the others, and
replacement of the extension points": a dialect schema is a validator that accepts only
documents the FLD schema accepts. -/
def SpecialisesSchema (dialectValid : XNode → Bool) : Prop :=
  ∀ x, dialectValid x = true → ValidDoc x = true

/-- §4 "If a dialect, D, specializes RIF-FLD then an XML document is admissible with
respect to D if and only if it is a valid document in D and it is an image under χD of a
well-formed document in the presentation syntax of D". -/
def AdmissibleIn {Doc : Type} (validD : XNode → Bool) (wfD : Doc → Prop) (chiD : Doc → XNode) (x : XNode) : Prop :=
  validD x = true ∧ ∃ d, wfD d ∧ chiD d = x

/-- §4 "each mapping for a logic RIF dialect must be a restriction of the corresponding
mapping for RIF-FLD". -/
def RestrictsChi {Doc : Type} (embed : Doc → Ebnf.Document) (chiD : Doc → XNode)
    (resolve : String → String → String) : Prop :=
  ∀ d, chiD d = chiDocument resolve (embed d)

/-! ## Validation -/

section Validation

mutual
/-- Remove the attributes `ordered` and `xml:base` everywhere (used to compare with
Example 5, which omits `ordered` on two `args` and uses `xml:base`). -/
def XNode.strip : XNode → XNode
  | .elem n as cs => .elem n (as.filter (fun a => a.1 != "ordered" && a.1 != "xml:base")) (XNode.stripL cs)
  | .text s => .text s
def XNode.stripL : List XNode → List XNode
  | [] => []
  | x :: xs => XNode.strip x :: XNode.stripL xs
end

def C (ty v : String) : XNode := elA "Const" [("type", ty)] [.text v]
def rifIri (v : String) : XNode := C "http://www.w3.org/2007/rif#iri" v
def xsString (v : String) : XNode := C "http://www.w3.org/2001/XMLSchema#string" v
def Vx (v : String) : XNode := el "Var" [.text v]
def mem (i : XNode) (c : XNode) : XNode := el "Member" [el "instance" [i], el "class" [c]]
def atom (o : XNode) (as : List XNode) (ordered : Bool := true) : XNode :=
  el "Atom" [el "op" [o], elA "args" (if ordered then ord else []) as]
def fml (x : XNode) : XNode := el "formula" [x]

def dc := "http://purl.org/dc/terms/"
def exo := "http://example.org/ontology#"

/-- Example 5 (Serialization of a nested RIF-FLD group with annotations), transcribed
with the entities `&dc;`, `&rif;`, `&xs;` of its DTD expanded (so `&dc;title` is
`http://purl.org/dc/terms/title`; the constants written `ex:RottenThing` etc. are not
entity references and stay as printed), and with the start tag read as `<Document
xml:base="..." dialect="FOL">`. That is the intended reading, not the literal one: the
printed start tag closes after `xml:base`, so the printed text is well-formed XML in which
` dialect="FOL">` is character content of `Document` and there is no `dialect` attribute
(that literal reading is `example5Literal`; see Observation 20). Namespaces are not
modelled (local names only), so the missing `xmlns` declaration of the example is not
represented. `example5Gen false false` is the example as printed apart from the start
tag; the flags add the
`<id>` of the outer annotation `(* <assertions> ... *)`, which Example 5 omits, and
render the inner annotation `(* <facts> *)` as an `<id>` (as the §4.2.2 table does)
instead of the printed `<meta><Frame><object>facts</object></Frame></meta>`. -/
def example5Gen (outerId innerAsId : Bool) : XNode :=
  elA "Document" [("xml:base", "http://www.shakespeare-literature.com/Hamlet/"), ("dialect", "FOL")] [
   el "payload" [
    el "Group" ((if outerId then [el "id" [rifIri "assertions"]] else []) ++ [
     el "meta" [el "Frame" [
        el "object" [rifIri "assertions"],
        elA "slot" ord [rifIri (dc ++ "title"), xsString "Hamlet"],
        elA "slot" ord [rifIri (dc ++ "creator"), xsString "Shakespeare"]]],
     el "sentence" [el "Exists" [
       el "declare" [Vx "X"],
       fml (el "And" [
         fml (mem (Vx "X") (rifIri "ex:RottenThing")),
         fml (atom (rifIri "ex:partof") [Vx "X", rifIri "http://www.denmark.dk"])])]],
     el "sentence" [el "Forall" [
       el "declare" [Vx "X"],
       fml (el "Or" [
         fml (atom (rifIri "tobe") [Vx "X"]),
         fml (el "Naf" [fml (atom (rifIri "tobe") [Vx "X"])])])]],
     el "sentence" [el "Forall" [
       el "declare" [Vx "X"],
       fml (el "Implies" [
         el "if" [mem (Vx "X") (rifIri "ex:man")],
         el "then" [el "And" [
           fml (el "Exists" [el "declare" [Vx "B"], fml (el "And" [
             fml (atom (rifIri "ex:has") [Vx "X", Vx "B"] false),
             fml (mem (Vx "B") (rifIri "ex:business"))])]),
           fml (el "Exists" [el "declare" [Vx "D"], fml (el "And" [
             fml (atom (rifIri "ex:has") [Vx "X", Vx "D"] false),
             fml (mem (Vx "D") (rifIri "ex:desire"))])])]]])]],
     el "sentence" [el "Group" [
       (if innerAsId then el "id" [rifIri "facts"] else el "meta" [el "Frame" [el "object" [rifIri "facts"]]]),
       el "sentence" [mem (rifIri "Yorick") (rifIri "ex:poor")],
       el "sentence" [mem (rifIri "Hamlet") (rifIri "ex:prince")]]]])]]

/-- Example 5 as printed, with the start tag read as intended (`dialect` an attribute). -/
def example5 : XNode := example5Gen false false

/-- Example 5 read literally: the start tag ends after `xml:base`, so there is no `dialect`
attribute and the text ` dialect="FOL">` is the first child of `Document`. -/
def example5Literal : XNode :=
  match example5 with
  | .elem n _ cs => .elem n [("xml:base", "http://www.shakespeare-literature.com/Hamlet/")]
      (.text " dialect=\"FOL\">" :: cs)
  | x => x

/-- Observation 20 (corrected after review XRULE-20): the literal reading of Example 5 is
well-formed XML but not schema-valid even without `xml:base`, because `Document` has
element-only content and the stray text ` dialect="FOL">` is character content. -/
theorem example5_literal_text_invalid : ValidDoc example5Literal.strip = false := by decide +kernel

/-- Example 5 is valid against the schema once the undeclared `xml:base` attribute is
removed; with it, it is not (the Document type declares only `dialect`). -/
theorem example5_valid_without_base : ValidDoc example5.strip = true := by decide +kernel
theorem example5_xmlbase_not_declared : ValidDoc example5 = false := by decide +kernel

/-- Example 3's derivation with a `Dialect(FOL)` directive, no Base expansion, `dc`
expanded as Example 5's DTD does and `ex` left in place (Example 5 writes `ex:man`
literally). -/
def asExample5 (d : Ebnf.Document) : Ebnf.Document :=
  ⟨d.m, some (.nc "FOL"), none, [("dc", "http://purl.org/dc/terms/"), ("ex", "ex:")], d.imports, d.modules, d.group⟩

/-- χfld applied to the derivation of Example 3 (with the treatment of prefixes and
base that Example 5 uses) gives Example 5 up to the `ordered`/`xml:base` attributes,
except for the two annotations: the table maps the identifier `<assertions>` of
`(* <assertions> <assertions>[...] *)` to an `<id>`, which Example 5 omits, and the
identifier-only annotation `(* <facts> *)` to `<id>`, which Example 5 renders as a
metadata frame. -/
theorem chi_example3_is_example5_up_to_ids :
    (match parseDocument ex3Toks with
     | some d => (chiDocument (fun _ r => r) (asExample5 d)).strip == (example5Gen true true).strip
     | none => false) = true := by
  decide +kernel

theorem chi_example3_not_example5_as_printed :
    (match parseDocument ex3Toks with
     | some d => (chiDocument (fun _ r => r) (asExample5 d)).strip == example5.strip
     | none => true) = false := by
  decide +kernel

/-- The χfld image of Example 3 (with its own Prefix and Base directives expanded) is
a valid document. -/
theorem chi_example3_valid :
    (match parseDocument ex3Toks with
     | some d => ValidDoc (chiDocument simpleResolve d)
     | none => false) = true := by decide +kernel

/-- Example 4 under χfld is NOT schema-valid: the table puts `<Import>` and `<Module>`
directly inside `<directive>`, and the module name inside `<internal>`, while the
Skyline schema requires `<directive><DIRECTIVE-IMPORT><Import>` /
`<DIRECTIVE-MODULE><Module>` and a `Const` or `Expr` directly inside `Module`. -/
theorem chi_example4_not_valid :
    (match parseDocument ex4Toks with
     | some d => ValidDoc (chiDocument simpleResolve d)
     | none => true) = false := by decide +kernel

/-- Example 4 without its Import and Module directives is valid: the failure above is
exactly the directive markup. -/
theorem chi_example4_group_valid :
    (match parseDocument ex4Toks with
     | some d => ValidDoc (chiDocument simpleResolve { d with imports := [], modules := [] })
     | none => false) = true := by decide +kernel

/-- `?N = Count{?X | _p(?X)}`: an aggregate without grouping variables (allowed by the
EBNF `('[' Var+ ']')?` and by the §4.2.1 row "m ≥ 0"). -/
def aggrNoGroup : Ebnf.Formula :=
  .form (.atomic none (.equal (.term (.var none (.nc "N")))
    (.term (.aggregate none (.mk .count (.nc "X") none
      (.form (.atomic none (.atom (.pos (.term (.expric none (.const (.loc "p"))))
        [.term (.var none (.nc "X"))])))))))))

/-- `?N = List()` -/
def emptyListEq : Ebnf.Formula :=
  .form (.atomic none (.equal (.term (.var none (.nc "N"))) (.term (.list none (.closed [])))))

def docOf (f : Ebnf.Formula) : Ebnf.Document := ⟨none, none, none, [], [], [], some (.mk none [.inl f])⟩

/-- The aggregate without grouping variables maps to an aggregate element with one
`declare`, which the schema rejects (`declare minOccurs="2"`); `List()` maps to an
`items` element with no children, which the schema rejects (`items` needs at least one
TERM). -/
theorem chi_aggregate_list_not_valid :
    ValidDoc (chiDocument simpleResolve (docOf aggrNoGroup)) = false ∧
    ValidDoc (chiDocument simpleResolve (docOf emptyListEq)) = false := by
  decide +kernel

/-- The §4.2.1 variable row as printed (`<Name>`) gives a `declare` element that the
schema rejects; the `<Var>` form of §4.2.2 and Example 5 is accepted. -/
theorem chi_var_row :
    valid 10 .declare (el "declare" [chiVarAsPrinted (.nc "X")]) = false ∧
    valid 10 .declare (el "declare" [chiVar [] (.nc "X")]) = true := by decide +kernel

end Validation

end Owl2Verify.SemWeb.Full.RifFldSwc.Fld.Xml
