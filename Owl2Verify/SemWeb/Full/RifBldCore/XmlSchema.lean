import Owl2Verify.SemWeb.Full.RifBldCore.Examples

/-!
# RIF-BLD Appendix 9 and RIF-Core Appendix 10: the XML Schemas, transcribed as validators

RIF-BLD §4: "a normative XML schema for the XML syntax (Appendix XML Schema for BLD)";
Definition (Valid BLD document in XML syntax): "an XML document that is valid with respect to the
XML schema in Appendix XML Schema for BLD". RIF-Core §5: "the XML schema of RIF-Core restricts
their context with respect to what is allowed by the XML schema of RIF-BLD" (Appendix 10).

The four schema documents (BLDCond.xsd v1.6, BLDRule.xsd v1.6, CoreCond.xsd v1.4,
CoreRule.xsd v1.5, as printed in the Recommendations) are transcribed declaration by declaration:
every global element, named complex type, local element and model group becomes a constructor
of `Ty` or a choice list (`FORMULA`, `ATOMIC`, `TERM`, `GROUNDTERM`, `CLAUSE`, `RULE`), and each
complex type's content model becomes a list of particles (`decl`). Validation follows XML Schema
1.0 Part 1 ("Element Locally Valid (Complex Type)"): the children must match the content model,
the attributes must be declared (namespace declarations and `xsi:schemaLocation` /
`xsi:noNamespaceSchemaLocation` excepted), required attributes present, fixed values respected.

Modelling notes.
* Element names are the local names in the RIF namespace `http://www.w3.org/2007/rif#`
  (`elementFormDefault="qualified"`, every element is in the target namespace); attribute names
  are written with their conventional prefixes (`xml:lang`, `xml:base`).
* All the content models of these schemas are deterministic (Unique Particle Attribution), so a
  greedy left-to-right matcher (`matchItems`) decides them.
* The lexical spaces of `xs:anyURI` and `xs:language` (the latter from `xml.xsd`) are
  parameters (`Lex`). `xs:string` accepts every string.
* Trees carry no white-space text nodes; text in element-only content is therefore rejected.
* The element `GROUNDUNITERM` of CoreCond.xsd has no type, i.e. `xs:anyType`, which accepts any
  attributes and content (`Content.any`).
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore
namespace XmlSchema

open Examples

/-- Which of the two schema sets. -/
inductive Dialect where
  | bld
  | core
  deriving DecidableEq, Repr

/-- The element declarations / complex types of the four schema documents. Names follow the
schema: global element `X` ↦ `xE`; local elements with an anonymous or named local type get the
name of that type (`slotU` = `slot-UNITERM.type`, `slotF` = `slot-Frame.type`, `extF` =
`External-FORMULA.type`, `contentF` = `content-FORMULA.type`, `extT` = `External-TERM.type`,
`contentT` = `content-TERM.type`, `iriConstE` = `IRICONST.type`, `andMeta` = `And-meta.type`,
`formulaMeta` = `formula-meta.type`, `formulaForall` = the local `formula` of `Forall`,
`andThen` = `And-then.type`, `formulaThen` = `formula-then.type`; Core only: `extG` =
`External-GROUNDUNITERM.type`, `contentG` = `content-GROUNDUNITERM.type`, `groundExprE` =
`content-GROUNDEXPR.type`, `anyE` = the untyped element `GROUNDUNITERM`). -/
inductive Ty where
  | andF | orF | existsF | formulaG | declareE | extF | contentF
  | atomE | exprE | opE | argsE | slotU
  | equalE | leftE | rightE | memberE | subclassE | instanceE | classE | subE | superE
  | frameE | objectE | slotF | listE | itemsE | restE | extT | contentT
  | constE | nameE | varE | idE | iriConstE | metaE | andMeta | formulaMeta
  | documentE | directiveE | payloadE | importE | locationE | profileE
  | groupE | sentenceE | forallE | formulaForall | impliesE | ifE | thenE | andThen | formulaThen
  | extG | contentG | groundExprE | anyE
  deriving DecidableEq, Repr

/-- Lexical spaces delegated to XML Schema Part 2 and to `xml.xsd`. -/
structure Lex where
  anyURI : String → Bool
  language : String → Bool

/-- A permissive instance (XML Schema 1.0 puts almost no constraint on `xs:anyURI`). -/
def lex0 : Lex := ⟨fun _ => true, fun _ => true⟩

/-- A particle: a choice among element names (each with its declaration), with occurrence
bounds `minOccurs`/`maxOccurs` (`none` = `unbounded`). -/
structure Particle where
  choices : List (String × Ty)
  min : Nat
  max : Option Nat

/-- An item of a sequence content model. `alt a b` is an `xs:choice` between two particles with
disjoint names; `optPair a b` is an optional sequence `(a b)?` (the `LISTELEMENTS` group of
BLDCond.xsd: `items` followed by an optional `rest`, the whole group `minOccurs="0"`). -/
inductive Item where
  | p (x : Particle)
  | alt (a b : Particle)
  | optPair (a b : Particle)

/-- Content of a complex type: element-only, mixed (`mixed="true"`), simple (text checked by a
lexical predicate), or `xs:anyType`. -/
inductive Content where
  | elems (m : List Item)
  | mixed (m : List Item)
  | simple (ok : String → Bool)
  | any

/-- An attribute declaration: name, `use="required"`, value check (type and `fixed`). -/
structure AttrDecl where
  name : String
  required : Bool
  ok : String → Bool

/-- `exactly one`. -/
def one (c : List (String × Ty)) : Item := .p ⟨c, 1, some 1⟩
/-- `minOccurs="0" maxOccurs="1"`. -/
def opt (c : List (String × Ty)) : Item := .p ⟨c, 0, some 1⟩
/-- `minOccurs="0" maxOccurs="unbounded"`. -/
def star (c : List (String × Ty)) : Item := .p ⟨c, 0, none⟩
/-- `minOccurs="1" maxOccurs="unbounded"`. -/
def plus (c : List (String × Ty)) : Item := .p ⟨c, 1, none⟩

/-- Group `IRIMETA`: `<xs:element ref="id" minOccurs="0"/> <xs:element ref="meta" minOccurs="0"/>`
(used with `minOccurs="0" maxOccurs="1"` everywhere, which adds nothing). -/
def IRIMETA : List Item := [opt [("id", .idE)], opt [("meta", .metaE)]]

/-- Group `ATOMIC`. BLDCond.xsd: `Atom | Equal | Member | Subclass | Frame`; CoreCond.xsd:
`ATOMIC ::= IRIMETA? (Atom | Frame)`. -/
def ATOMIC : Dialect → List (String × Ty)
  | .bld => [("Atom", .atomE), ("Equal", .equalE), ("Member", .memberE),
             ("Subclass", .subclassE), ("Frame", .frameE)]
  | .core => [("Atom", .atomE), ("Frame", .frameE)]

/-- Group `FORMULA`: `And | Or | Exists | ATOMIC | External` (with `External-FORMULA.type`);
CoreCond.xsd adds `Equal | Member` here (they left `ATOMIC`). -/
def FORMULA (d : Dialect) : List (String × Ty) :=
  [("And", .andF), ("Or", .orF), ("Exists", .existsF)] ++ ATOMIC d ++
  (match d with | .bld => [] | .core => [("Equal", .equalE), ("Member", .memberE)]) ++
  [("External", .extF)]

/-- Group `TERM`: BLD `Const | Var | Expr | List | External` (with `External-TERM.type`);
Core `Const | Var | List | External` (no `Expr`). -/
def TERM : Dialect → List (String × Ty)
  | .bld => [("Const", .constE), ("Var", .varE), ("Expr", .exprE), ("List", .listE),
             ("External", .extT)]
  | .core => [("Const", .constE), ("Var", .varE), ("List", .listE), ("External", .extT)]

/-- CoreCond.xsd group `GROUNDTERM`: `Const | List | External` (with
`External-GROUNDUNITERM.type`). -/
def GROUNDTERM : List (String × Ty) :=
  [("Const", .constE), ("List", .listE), ("External", .extG)]

/-- Group `CLAUSE`: `Implies | ATOMIC`. -/
def CLAUSE (d : Dialect) : List (String × Ty) := ("Implies", .impliesE) :: ATOMIC d

/-- Group `RULE`: `Forall | CLAUSE`. -/
def RULE (d : Dialect) : List (String × Ty) := ("Forall", .forallE) :: CLAUSE d

/-- `ordered` attribute: `<xs:attribute name="ordered" type="xs:string" fixed="yes"/>`. -/
def orderedAttr : AttrDecl := ⟨"ordered", false, (· == "yes")⟩

/-- `rif:iri` as a string. -/
def rifIriS : String := "http://www.w3.org/2007/rif#iri"

/-- The declarations: content model and attributes of each type, transcribed from the schemas.
-/
def decl (lx : Lex) (d : Dialect) : Ty → Content × List AttrDecl
  -- BLDCond.xsd / CoreCond.xsd
  | .andF => (.elems (IRIMETA ++ [star [("formula", .formulaG)]]), [])
  | .orF => (.elems (IRIMETA ++ [star [("formula", .formulaG)]]), [])
  | .existsF => (.elems (IRIMETA ++ [plus [("declare", .declareE)], one [("formula", .formulaG)]]),
      [])
  | .formulaG => (.elems [one (FORMULA d)], [])
  | .declareE => (.elems [one [("Var", .varE)]], [])
  | .extF => (.elems (IRIMETA ++ [one [("content", .contentF)]]), [])
  | .contentF => (.elems [one [("Atom", .atomE)]], [])
  | .atomE => (uniterm d, [])
  | .exprE => (uniterm d, [])
  | .opE => (.elems [one [("Const", .constE)]], [])
  | .argsE => (.elems [plus (TERM d)], [orderedAttr])
  | .slotU => (.elems [one [("Name", .nameE)], one (TERM d)], [orderedAttr])
  | .equalE => (.elems (IRIMETA ++ [one [("left", .leftE)], one [("right", .rightE)]]), [])
  | .leftE => (.elems [one (TERM d)], [])
  | .rightE => (.elems [one (TERM d)], [])
  | .memberE => (.elems (IRIMETA ++ [one [("instance", .instanceE)], one [("class", .classE)]]),
      [])
  | .subclassE => (.elems (IRIMETA ++ [one [("sub", .subE)], one [("super", .superE)]]), [])
  | .instanceE => (.elems [one (TERM d)], [])
  | .classE => (.elems [one (TERM d)], [])
  | .subE => (.elems [one (TERM d)], [])
  | .superE => (.elems [one (TERM d)], [])
  | .frameE => (.elems (IRIMETA ++ [one [("object", .objectE)], star [("slot", .slotF)]]), [])
  | .objectE => (.elems [one (TERM d)], [])
  | .slotF => (.elems [one (TERM d), one (TERM d)], [orderedAttr])
  | .listE => match d with
      | .bld => (.elems (IRIMETA ++ [.optPair ⟨[("items", .itemsE)], 1, some 1⟩
                                              ⟨[("rest", .restE)], 0, some 1⟩]), [])
      | .core => (.elems (IRIMETA ++ [opt [("items", .itemsE)]]), [])
  | .itemsE => match d with
      | .bld => (.elems [plus (TERM d)], [orderedAttr])
      | .core => (.elems [plus GROUNDTERM], [orderedAttr])
  | .restE => (.elems [one (TERM d)], [])
  | .extT => (.elems (IRIMETA ++ [one [("content", .contentT)]]), [])
  | .contentT => (.elems [one [("Expr", .exprE)]], [])
  | .constE => (.mixed IRIMETA,
      [⟨"type", true, lx.anyURI⟩, ⟨"xml:lang", false, lx.language⟩])
  | .nameE => (.simple (fun _ => true), [])
  | .varE => (.mixed IRIMETA, [])
  | .idE => (.elems [one [("Const", .iriConstE)]], [])
  | .iriConstE => (.mixed [], [⟨"type", true, fun v => lx.anyURI v && v == rifIriS⟩])
  | .metaE => (.elems [one [("Frame", .frameE), ("And", .andMeta)]], [])
  | .andMeta => (.elems [star [("formula", .formulaMeta)]], [])
  | .formulaMeta => (.elems [one [("Frame", .frameE)]], [])
  -- BLDRule.xsd / CoreRule.xsd
  | .documentE => (.elems (IRIMETA ++ [star [("directive", .directiveE)],
      opt [("payload", .payloadE)]]), [])
  | .directiveE => (.elems [one [("Import", .importE)]], [])
  | .payloadE => (.elems [one [("Group", .groupE)]], [])
  | .importE => (.elems (IRIMETA ++ [one [("location", .locationE)],
      opt [("profile", .profileE)]]), [])
  | .locationE => (.simple lx.anyURI, [])
  | .profileE => (.simple lx.anyURI, [])
  | .groupE => (.elems (IRIMETA ++ [star [("sentence", .sentenceE)]]), [])
  | .sentenceE => (.elems [one (RULE d ++ [("Group", .groupE)])], [])
  | .forallE => (.elems (IRIMETA ++ [plus [("declare", .declareE)],
      one [("formula", .formulaForall)]]), [])
  | .formulaForall => (.elems [one (CLAUSE d)], [])
  | .impliesE => (.elems (IRIMETA ++ [one [("if", .ifE)], one [("then", .thenE)]]), [])
  | .ifE => (.elems [one (FORMULA d)], [])
  | .thenE => (.elems [one (ATOMIC d ++ [("And", .andThen)])], [])
  | .andThen => (.elems [star [("formula", .formulaThen)]], [])
  | .formulaThen => (.elems [one (ATOMIC d)], [])
  -- CoreCond.xsd only
  | .extG => (.elems (IRIMETA ++ [one [("content", .contentG)]]), [])
  | .contentG => (.elems [one [("Expr", .groundExprE)]], [])
  | .groundExprE => (.elems [one [("GROUNDUNITERM", .anyE)]], [])
  | .anyE => (.any, [])
where
  /-- Group `UNITERM`. BLDCond.xsd: `IRIMETA? op (args? | slot*)` (an `xs:choice` of
  `args minOccurs="0"` and `slot minOccurs="0" maxOccurs="unbounded"` of `slot-UNITERM.type`);
  CoreCond.xsd: `IRIMETA? op args?` (`args-UNITERM.type`). -/
  uniterm : Dialect → Content
    | .bld => .elems (IRIMETA ++ [one [("op", .opE)],
        .alt ⟨[("args", .argsE)], 0, some 1⟩ ⟨[("slot", .slotU)], 0, none⟩])
    | .core => .elems (IRIMETA ++ [one [("op", .opE)], opt [("args", .argsE)]])

/-- The global element declarations (possible document elements). BLD: all elements declared at
top level of BLDCond.xsd and BLDRule.xsd; Core: those of CoreCond.xsd and CoreRule.xsd (no
`args`, `Subclass`, `sub`, `super`, `rest`). -/
def globals : Dialect → List (String × Ty)
  | .bld => common ++ [("args", .argsE), ("Subclass", .subclassE), ("sub", .subE),
      ("super", .superE), ("rest", .restE)]
  | .core => common
where
  common : List (String × Ty) :=
    [("And", .andF), ("Or", .orF), ("Exists", .existsF), ("formula", .formulaG),
     ("declare", .declareE), ("Atom", .atomE), ("op", .opE), ("Equal", .equalE),
     ("left", .leftE), ("right", .rightE), ("Member", .memberE), ("instance", .instanceE),
     ("class", .classE), ("Frame", .frameE), ("object", .objectE), ("List", .listE),
     ("items", .itemsE), ("Expr", .exprE), ("Const", .constE), ("Name", .nameE),
     ("Var", .varE), ("id", .idE), ("meta", .metaE),
     ("Document", .documentE), ("directive", .directiveE), ("payload", .payloadE),
     ("Import", .importE), ("location", .locationE), ("profile", .profileE),
     ("Group", .groupE), ("sentence", .sentenceE), ("Forall", .forallE),
     ("Implies", .impliesE), ("if", .ifE), ("then", .thenE)]

/-! ### Matching -/

/-- The declaration of a child named `t` among the choices. -/
def lookup (t : String) (cs : List (String × Ty)) : Option Ty :=
  (cs.find? (·.1 == t)).map (·.2)

/-- Greedy consumption of a particle (at most `max` children whose names are among the
choices). -/
def greedy (cs : List (String × Ty)) : Option Nat → List String → List Ty × List String
  | _, [] => ([], [])
  | some 0, ts => ([], ts)
  | mx, t :: ts => match lookup t cs with
      | none => ([], t :: ts)
      | some ty => let r := greedy cs (mx.map (· - 1)) ts; (ty :: r.1, r.2)

/-- One particle: consume greedily, then check `minOccurs`. -/
def takeP (x : Particle) (ts : List String) : Option (List Ty × List String) :=
  let r := greedy x.choices x.max ts
  if r.1.length < x.min then none else some r

/-- Match a sequence content model against the names of the element children; on success, the
declaration assigned to each child. -/
def matchItems : List Item → List String → Option (List Ty)
  | [], [] => some []
  | [], _ :: _ => none
  | .p x :: rest, ts => match takeP x ts with
      | none => none
      | some (a, r) => (matchItems rest r).map (a ++ ·)
  | .alt a b :: rest, ts =>
      let x := match ts with
        | t :: _ => if (lookup t a.choices).isSome then a else b
        | [] => a
      match takeP x ts with
      | none => none
      | some (u, r) => (matchItems rest r).map (u ++ ·)
  | .optPair a b :: rest, ts =>
      match ts with
      | t :: _ =>
          if (lookup t a.choices).isSome then
            match takeP a ts with
            | none => none
            | some (u, r) => match takeP b r with
                | none => none
                | some (v, r') => (matchItems rest r').map (u ++ v ++ ·)
          else matchItems rest ts
      | [] => matchItems rest ts

/-- Namespace declarations and the two schema-location hints are not attributes subject to
validation (XML Schema 1.0 Part 1, §3.4.4 "Element Locally Valid (Complex Type)" 3.2 /
Namespaces in XML). -/
def ignorable (n : String) : Bool :=
  n == "xmlns" || "xmlns:".toList.isPrefixOf n.toList || n == "xsi:schemaLocation" ||
  n == "xsi:noNamespaceSchemaLocation"

/-- Attribute validity: every attribute declared (or ignorable) with a valid value, every
required attribute present, no attribute repeated. -/
def attrsOK (ds : List AttrDecl) (as : List (String × String)) : Bool :=
  as.all (fun a => ignorable a.1 || ds.any (fun dcl => dcl.name == a.1 && dcl.ok a.2)) &&
  ds.all (fun dcl => !dcl.required || as.any (·.1 == dcl.name)) &&
  distinct (as.map (·.1))

/-- Name of an element child, or `none` for text. -/
def tagOf : XNode → Option String
  | .elem t _ _ => some t
  | .text _ => none

/-- Text of a child, or `""`. -/
def textOf : XNode → String
  | .text s => s
  | .elem _ _ _ => ""

mutual
/-- `vNode lx d ty x`: element `x` is locally valid with respect to declaration `ty`. -/
def vNode (lx : Lex) (d : Dialect) (ty : Ty) : XNode → Bool
  | .text _ => false
  | .elem _ as ks =>
      attrsOK (decl lx d ty).2 as &&
      match (decl lx d ty).1 with
      | .any => true
      | .simple ok => ks.all (fun k => (tagOf k).isNone) && ok (String.join (ks.map textOf))
      | .elems m => match matchItems m (ks.filterMap tagOf) with
          | some tys => vKids lx d false tys ks
          | none => false
      | .mixed m => match matchItems m (ks.filterMap tagOf) with
          | some tys => vKids lx d true tys ks
          | none => false
termination_by structural x => x
/-- Check each element child against its assigned declaration; text children are allowed only
in mixed content. -/
def vKids (lx : Lex) (d : Dialect) (mixed : Bool) : List Ty → List XNode → Bool
  | tys, [] => tys.isEmpty
  | tys, k :: ks => match k with
      | .text _ => mixed && vKids lx d mixed tys ks
      | .elem _ _ _ => match tys with
          | [] => false
          | ty :: tys' => vNode lx d ty k && vKids lx d mixed tys' ks
termination_by structural _ ks => ks
end

/-- Schema validity of a document element: it is declared globally and locally valid. -/
def valid (lx : Lex) (d : Dialect) (x : XNode) : Bool :=
  match x with
  | .elem t _ _ => match lookup t (globals d) with
      | some ty => vNode lx d ty x
      | none => false
  | .text _ => false

/-- RIF-BLD §4 Definition (Valid BLD document in XML syntax), with the schema of Appendix 9
transcribed; the lexical spaces of `xs:anyURI`/`xs:language` are the parameter `lx`. -/
def ValidBLD (lx : Lex) (x : XNode) : Prop := valid lx .bld x = true

/-- Valid RIF-Core document in XML syntax (RIF-Core §5, Appendix 10). -/
def ValidCore (lx : Lex) (x : XNode) : Prop := valid lx .core x = true

/-- RIF-BLD §4 Definition (Admissible BLD document in XML syntax), with the transcribed schema:
`AdmissibleXML` instantiated at `ValidBLD`. -/
def AdmissibleBLD (lx : Lex) (r : Reading) (L : Lang) (x : XNode) : Prop :=
  AdmissibleXML (ValidBLD lx) r L x

/-- Admissible RIF-Core XML: Core-schema valid and the χ image of a well-formed RIF-Core
document (RIF-Core §5 "The semantics of the XML syntax for RIF-Core is defined through the same
RIF-BLD XML-to-presentation syntax mapping"). -/
def AdmissibleCore (lx : Lex) (r : Reading) (L : Lang) (x : XNode) : Prop :=
  ValidCore lx x ∧ ∃ Δ, WFDocument r L Δ ∧ Core.coreDocument Δ = true ∧ chiDoc Δ = x

/-! ### Checks: the document's own XML examples -/

/-- Example 6 (the XML serialization as printed, entities expanded) is valid against the BLD
schema; it is not RIF-Core XML (`cpt:book(...)` is an uninterpreted function term, `<Expr>` is
not in Core's `TERM`). -/
theorem example6_valid : valid lex0 .bld ex6xml = true ∧ valid lex0 .core ex6xml = false := by
  decide

/-- Example 7's frame (with a named-argument `Expr`) is BLD-valid and not Core-valid (no
`slot` in Core's `UNITERM`). -/
theorem example7_frame_valid :
    valid lex0 .bld (chi true ex7frame) = true ∧ valid lex0 .core (chi true ex7frame) = false := by
  decide

/-- χ of Example 3/4 style formulas: Example 4's rule as a sentence is valid in both. -/
example : vNode lex0 .bld .sentenceE (el "sentence" [chi true ex4a]) = true ∧
    vNode lex0 .core .sentenceE (el "sentence" [chi true ex4a]) = true := by decide

/-- Example 5 (the annotated group) under χ: valid in both schemas. -/
example : valid lex0 .bld (chi true ex5) = true ∧ valid lex0 .core (chi true ex5) = true := by
  decide

/-- Some negative checks on single declarations: `args` must not be empty, `ordered` is fixed
to `yes`, `Const` needs `type`, an `id` constant must be of type `rif:iri`, `Exists` needs a
`declare`, a `Subclass` is not RIF-Core XML. -/
example :
    vNode lex0 .bld .argsE (elo "args" []) = false ∧
    vNode lex0 .bld .argsE (.elem "args" [("ordered", "no")] [xv "x"]) = false ∧
    vNode lex0 .bld .constE (el "Const" [.text "a"]) = false ∧
    vNode lex0 .bld .idE (el "id" [.elem "Const" [("type", rifLocal)] [.text "a"]]) = false ∧
    vNode lex0 .bld .idE (el "id" [xc "http://sample.org"]) = true ∧
    valid lex0 .bld (el "Exists" [el "formula" [chi true (.pos (cpt "p") [])]]) = false ∧
    valid lex0 .bld (chi true (.subclass (.var "x") (.var "y"))) = true ∧
    valid lex0 .core (chi true (.subclass (.var "x") (.var "y"))) = false := by decide

/-- UNITERM: positional `args` and named `slot`s cannot be mixed (BLD `xs:choice`). -/
example :
    vNode lex0 .bld .atomE (el "Atom" [el "op" [xc "p"], elo "args" [xv "x"],
      elo "slot" [el "Name" [.text "a"], xv "y"]]) = false ∧
    vNode lex0 .bld .atomE (el "Atom" [el "op" [xc "p"],
      elo "slot" [el "Name" [.text "a"], xv "y"], elo "slot" [el "Name" [.text "b"], xv "z"]])
      = true := by decide

/-- BLD lists: `rest` only after `items` (`LISTELEMENTS ::= TERM+ ('|' TERM)?`); Core lists
have no `rest` and only ground items. -/
example :
    vNode lex0 .bld .listE (el "List" [el "rest" [xv "t"]]) = false ∧
    vNode lex0 .bld .listE (el "List" [elo "items" [xv "h"], el "rest" [xv "t"]]) = true ∧
    vNode lex0 .bld .listE (el "List" []) = true ∧
    vNode lex0 .core .listE (el "List" [elo "items" [xv "h"]]) = false ∧
    vNode lex0 .core .listE (el "List" [elo "items" [xc "h"]]) = true := by decide

/-- Rule heads: the BLD and Core schemas allow `ATOMIC` or `And` of `ATOMIC`s in `<then>`;
Core's `ATOMIC` has no `Equal`/`Member` (Core §2.3 "Equality terms and class membership terms
cannot occur in rule conclusions"), so an equality head is BLD-valid only. -/
example :
    let r := chi true (.implies (.equal (.var "x") (.var "y")) (.pos (cpt "p") [.var "x", .var "y"]))
    vNode lex0 .bld .impliesE r = true ∧ vNode lex0 .core .impliesE r = false := by decide

/-! ### Agreement between χ, the well-formedness definition and the schema on Core -/

/-- RIF-Core: the ground term `List(External(func:numeric-add(1 2)))` in an atom. -/
def groundExtAtom : Expr :=
  .pos (cpt "p") [.list [.external (.pos (func "numeric-add") [Expr.int "1", Expr.int "2"])]]

/-- Observation (new): the Core schema cannot serialise an external function call inside a
list. RIF-Core §2.2 allows "closed ground lists" whose items are "ground terms", and §2.3 allows
"external positional terms" as subterms, so `p(List(External(func:numeric-add(1 2))))` is a
RIF-Core formula (well-formed under the reading that lists are base terms, which RIF-Core
itself requires; see observation 1), and the informative Core EBNF accepts it
(`GROUNDTERM ::= ... 'External' '(' GROUNDUNITERM ')'`). Its χ image
`<List><items><External><content><Expr><op>..</op><args>..</args></Expr>...` is BLD-schema valid
but not Core-schema valid: in CoreCond.xsd `content-GROUNDUNITERM.type` requires an element
`Expr` of type `content-GROUNDEXPR.type`, whose only child is an element literally named
`GROUNDUNITERM` (`<xs:element name="GROUNDUNITERM"/>`, written where the group reference
`<xs:group ref="GROUNDUNITERM"/>` was evidently meant). -/
theorem core_ground_external_schema_gap :
    Core.wfCore Reading.intended L0 groundExtAtom = true ∧
    Core.Ebnf.ATOMIC groundExtAtom = true ∧
    vNode lex0 .bld .atomE (chi true groundExtAtom) = true ∧
    vNode lex0 .core .atomE (chi true groundExtAtom) = false := by decide

/-- The same at document level: a Core document whose χ image is not a valid RIF-Core XML
document, so it has no admissible Core serialisation. -/
theorem core_ground_external_document :
    let Δ : Document := { group := some (.group [groundExtAtom]) }
    wfDocumentB Reading.intended L0 1 Δ = true ∧ Core.coreDocument Δ = true ∧
    valid lex0 .bld (chiDoc Δ) = true ∧ valid lex0 .core (chiDoc Δ) = false := by decide

/-- What CoreCond.xsd accepts instead: an `Expr` whose only child is a `GROUNDUNITERM` element
with arbitrary content. -/
example : vNode lex0 .core .extG (el "External" [el "content" [el "Expr" [el "GROUNDUNITERM"
    [.text "anything", el "x" []]]]]) = true := by decide

/-- Review NRULE-1 restated: the normative BLD schema accepts a list as an argument and lists on
both sides of an equality, which the literal §2.2 definition of base terms rejects. -/
theorem lists_schema_vs_literal :
    let a : Expr := .pos (cpt "p") [.list [Expr.int "1", Expr.int "2"]]
    let e : Expr := .equal (.list [.var "X"]) (.list [Expr.int "1"])
    valid lex0 .bld (chi true a) = true ∧ valid lex0 .bld (chi true e) = true ∧
    wfFormula Reading.literal L0 a = false ∧ wfFormula Reading.literal L0 e = false ∧
    wfFormula Reading.intended L0 a = true ∧ wfFormula Reading.intended L0 e = true := by
  decide

/-- Observation (new, minor): the χ row `<location>χ[bld](loc[1])</location>` cannot be read as
the constant mapping, since `location` is `xs:anyURI` simple content in BLDRule.xsd: a
`<Const>` child is invalid there, the bare IRI text is valid. -/
theorem location_is_text :
    vNode lex0 .bld .locationE (el "location" [chiConst (iriC "http://example.org/d")]) = false ∧
    vNode lex0 .bld .locationE (el "location" [.text "http://example.org/d"]) = true := by decide

/-- Observation (new, minor): an annotated conjunction in a rule head. χ puts `<id>` first in the
`<And>` inside `<then>` (§4.3.3), but `And-then.type` has no `IRIMETA`, so the image is invalid
in both schemas, although the presentation formula is well-formed (§2.4: "every term and
formula ... may be annotated"). -/
theorem annotated_head_conjunction :
    let r : Expr := .implies (.annot (some (iriC "http://example.org/h")) none
      (.and [.pos (cpt "p") [], .pos (cpt "q") []])) (.pos (cpt "r") [])
    isRuleImpl Reading.literal r = true ∧
    vNode lex0 .bld .impliesE (chi true r) = false ∧
    vNode lex0 .bld .impliesE (chi true (.implies (.and [.pos (cpt "p") [], .pos (cpt "q") []])
      (.pos (cpt "r") []))) = true := by decide

end XmlSchema
end Owl2Verify.SemWeb.Full.RifBldCore
