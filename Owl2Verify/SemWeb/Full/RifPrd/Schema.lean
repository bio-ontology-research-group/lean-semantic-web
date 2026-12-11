import Owl2Verify.SemWeb.Full.RifPrd.Xml
import Owl2Verify.SemWeb.Full.RifPrd.Completion

/-!
# RIF-PRD Part 13 (completion pass): the XML schema of Appendix 13 as a validator

Appendix 13 gives the RIF-PRD XML Schema (a redefinition and extension of the RIF-Core schema).
Here every element declaration, named group and complex type of that schema is transcribed as a
content model (`Part`: element particles, sequences, choices, `minOccurs="0"`, `maxOccurs=
"unbounded"`), indexed by the type of the element in its context (`Ty`: the schema gives the same
element name different types in different contexts, e.g. `External` in TERM, GROUNDTERM and
ATOMIC, `And` as formula, action block and annotation). `valid` checks an element tree against the
content models with backtracking (all ways of matching a particle are kept), `schemaValid` checks a
`Document` root element.

Modelling notes (the limits of this transcription):
* Attributes are not represented in `XNode`: `ordered="yes"` (fixed), `type` (required on `Const`),
  `xml:lang`, `xml:base` are not checked.
* Simple types (`xs:anyURI` of `location`, `profile`, `ConflictResolution`, `xs:int` with the range
  −10,000 … 10,000 of `Priority`) are checked only as "character content"; their lexical spaces are
  delegated, like the rest of the character content, to `XmlParams`. The priority range is checked
  on the abstract syntax by `Sentence.prioritiesInRange`.
* Mixed content (`Const`, `Var`, the IRI constant of `id`) is checked by removing the character
  content and matching the element children.
* Namespaces are not represented (every tag is in the RIF namespace).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false

/-- The element types of the schema (one per element declaration in context). Names follow the
schema: global elements by their name, local ones by the name of their complex type or by
"parent/child". -/
inductive Ty where
  | Document | directive | payload | Import | anyURI | int
  | GroupContents | behavior | sentence | ForallPremises | declare | pattern | formulaRule
  | Implies | if_ | thenPart | AndThen | formulaThen
  | Do | actionVar | actions | New | Assert | assertTarget | Retract | retractTarget
  | Modify | modifyTarget | Execute | executeTarget
  | And | Or | INeg | Exists | formula
  | Atom | Equal | Member | Subclass | Frame | termWrap | slot
  | ExternalFormula | contentFormula | ExternalTerm | contentTerm | Expr | argsExpr
  | ExternalGround | contentGround | groundExpr | argsUniterm | argsGround | op
  | List | items | Const | Var | id | iriConst | meta_ | AndMeta | formulaMeta
  deriving DecidableEq, Repr

/-- Content-model particles of XML Schema. -/
inductive Part where
  /-- an element with the given tag, whose content must be valid for the given type -/
  | el : Tag → Ty → Part
  /-- character content (zero or one text node) -/
  | text : Part
  /-- `xs:sequence` -/
  | seq : List Part → Part
  /-- `xs:choice` -/
  | alt : List Part → Part
  /-- `minOccurs="0" maxOccurs="1"` -/
  | opt : Part → Part
  /-- `minOccurs="0" maxOccurs="unbounded"` -/
  | star : Part → Part
  /-- `minOccurs="1" maxOccurs="unbounded"` -/
  | plus : Part → Part

/-! ### Named groups of Appendix 13 -/

/-- `<xs:group name="IRIMETA">`: `id` and `meta`, each optional. -/
def IRIMETA : Part := .seq [.opt (.el .id .id), .opt (.el .meta_ .meta_)]

/-- `<xs:group name="TERM">`: Const | Var | External (External-TERM.type) | List. -/
def TERM : Part := .alt [.el .Const .Const, .el .Var .Var, .el .External .ExternalTerm, .el .List .List]

/-- `<xs:group name="GROUNDTERM">`: Const | List | External (External-GROUNDUNITERM.type). -/
def GROUNDTERM : Part := .alt [.el .Const .Const, .el .List .List, .el .External .ExternalGround]

/-- `<xs:group name="UNITERM">`: IRIMETA? op args(args-UNITERM.type)?. -/
def UNITERM : Part := .seq [IRIMETA, .el .op .op, .opt (.el .args .argsUniterm)]

/-- `<xs:group name="GROUNDUNITERM">`: IRIMETA? op args(args-GROUNDUNITERM.type)?. -/
def GROUNDUNITERM : Part := .seq [IRIMETA, .el .op .op, .opt (.el .args .argsGround)]

/-- `<xs:group name="ATOMIC">` (redefined for PRD): Atom | Frame | Member | Equal | Subclass |
External (External-FORMULA.type). -/
def ATOMIC : Part := .alt [.el .Atom .Atom, .el .Frame .Frame, .el .Member .Member,
  .el .Equal .Equal, .el .Subclass .Subclass, .el .External .ExternalFormula]

/-- `<xs:group name="FORMULA">` (redefined for PRD): ATOMIC | And | Or | Exists | INeg. -/
def FORMULA : Part := .alt [ATOMIC, .el .And .And, .el .Or .Or, .el .Exists .Exists, .el .INeg .INeg]

/-- `<xs:group name="ACTION">`: Assert | Retract | Modify | Execute. -/
def ACTION : Part := .alt [.el .Assert .Assert, .el .Retract .Retract, .el .Modify .Modify,
  .el .Execute .Execute]

/-- `<xs:group name="ACTION_BLOCK">`: Do | And (And-then.type) | Atom | Frame. -/
def ACTION_BLOCK : Part := .alt [.el .Do .Do, .el .And .AndThen, .el .Atom .Atom, .el .Frame .Frame]

/-- `<xs:group name="CLAUSE">`: Implies | ACTION_BLOCK. -/
def CLAUSE : Part := .alt [.el .Implies .Implies, ACTION_BLOCK]

/-- `<xs:group name="RULE">`: Forall (Forall-premises) | CLAUSE. -/
def RULE : Part := .alt [.el .Forall .ForallPremises, CLAUSE]

/-- `<xs:group name="INITIALIZATION">`: New | Frame. -/
def INITIALIZATION : Part := .alt [.el .New .New, .el .Frame .Frame]

/-- The content model of each element type, transcribed from Appendix 13. -/
def Ty.content : Ty → Part
  -- <xs:element name="Document">: IRIMETA? directive* payload?
  | .Document => .seq [IRIMETA, .star (.el .directive .directive), .opt (.el .payload .payload)]
  -- <xs:element name="directive">: Import
  | .directive => .el .Import .Import
  -- <xs:element name="payload">: Group (Group-contents)
  | .payload => .el .Group .GroupContents
  -- <xs:element name="Import">: IRIMETA? location profile?
  | .Import => .seq [IRIMETA, .el .location .anyURI, .opt (.el .profile .anyURI)]
  -- location, profile, ConflictResolution: xs:anyURI; Priority: xs:int restricted
  | .anyURI => .text
  | .int => .text
  -- <xs:complexType name="Group-contents">: IRIMETA? behavior? sentence*
  | .GroupContents => .seq [IRIMETA, .opt (.el .behavior .behavior), .star (.el .sentence .sentence)]
  -- <xs:element name="behavior">: ConflictResolution? Priority?
  | .behavior => .seq [.opt (.el .ConflictResolution .anyURI), .opt (.el .Priority .int)]
  -- <xs:element name="sentence">: Group (Group-contents) | RULE
  | .sentence => .alt [.el .Group .GroupContents, RULE]
  -- <xs:complexType name="Forall-premises">: IRIMETA? declare+ pattern* formula
  | .ForallPremises => .seq [IRIMETA, .plus (.el .declare .declare), .star (.el .pattern .pattern),
      .el .formula .formulaRule]
  -- <xs:element name="declare">: Var
  | .declare => .el .Var .Var
  -- Forall/pattern: FORMULA
  | .pattern => FORMULA
  -- Forall/formula: RULE
  | .formulaRule => RULE
  -- <xs:element name="Implies">: IRIMETA? if then (then-part)
  | .Implies => .seq [IRIMETA, .el .if_ .if_, .el .then_ .thenPart]
  -- <xs:element name="if">: FORMULA
  | .if_ => FORMULA
  -- <xs:complexType name="then-part">: ACTION_BLOCK
  | .thenPart => ACTION_BLOCK
  -- <xs:complexType name="And-then.type">: formula (formula-then.type)*
  | .AndThen => .star (.el .formula .formulaThen)
  -- <xs:complexType name="formula-then.type">: Atom | Frame
  | .formulaThen => .alt [.el .Atom .Atom, .el .Frame .Frame]
  -- <xs:element name="Do">: IRIMETA? actionVar* actions
  | .Do => .seq [IRIMETA, .star (.el .actionVar .actionVar), .el .actions .actions]
  -- Do/actionVar: Var INITIALIZATION
  | .actionVar => .seq [.el .Var .Var, INITIALIZATION]
  -- Do/actions: ACTION+
  | .actions => .plus ACTION
  -- <xs:element name="New">: IRIMETA?
  | .New => IRIMETA
  -- <xs:element name="Assert">: IRIMETA? target(Atom | Frame | Member)
  | .Assert => .seq [IRIMETA, .el .target .assertTarget]
  | .assertTarget => .alt [.el .Atom .Atom, .el .Frame .Frame, .el .Member .Member]
  -- <xs:element name="Retract">: IRIMETA? target(Atom | Frame | TERM | TERM TERM)
  | .Retract => .seq [IRIMETA, .el .target .retractTarget]
  | .retractTarget => .alt [.el .Atom .Atom, .el .Frame .Frame, TERM, .seq [TERM, TERM]]
  -- <xs:element name="Modify">: IRIMETA? target(Frame)
  | .Modify => .seq [IRIMETA, .el .target .modifyTarget]
  | .modifyTarget => .el .Frame .Frame
  -- <xs:element name="Execute">: IRIMETA? target(Atom)
  | .Execute => .seq [IRIMETA, .el .target .executeTarget]
  | .executeTarget => .el .Atom .Atom
  -- <xs:element name="And"> / "Or" (formulas): IRIMETA? formula*
  | .And => .seq [IRIMETA, .star (.el .formula .formula)]
  | .Or => .seq [IRIMETA, .star (.el .formula .formula)]
  -- <xs:element name="INeg">: IRIMETA? formula
  | .INeg => .seq [IRIMETA, .el .formula .formula]
  -- <xs:element name="Exists">: IRIMETA? declare+ formula
  | .Exists => .seq [IRIMETA, .plus (.el .declare .declare), .el .formula .formula]
  -- <xs:element name="formula">: FORMULA
  | .formula => FORMULA
  -- <xs:element name="Atom">: UNITERM
  | .Atom => UNITERM
  -- <xs:element name="Equal">: IRIMETA? left right
  | .Equal => .seq [IRIMETA, .el .left .termWrap, .el .right .termWrap]
  -- <xs:element name="Member">: IRIMETA? instance class
  | .Member => .seq [IRIMETA, .el .instance_ .termWrap, .el .class_ .termWrap]
  -- <xs:element name="Subclass">: IRIMETA? sub super
  | .Subclass => .seq [IRIMETA, .el .sub .termWrap, .el .super .termWrap]
  -- <xs:element name="Frame">: IRIMETA? object slot(slot-Frame.type)*
  | .Frame => .seq [IRIMETA, .el .object .termWrap, .star (.el .slot .slot)]
  -- left, right, instance, class, sub, super, object: TERM
  | .termWrap => TERM
  -- <xs:complexType name="slot-Frame.type">: TERM TERM
  | .slot => .seq [TERM, TERM]
  -- <xs:complexType name="External-FORMULA.type">: IRIMETA? content(Atom)
  | .ExternalFormula => .seq [IRIMETA, .el .content .contentFormula]
  | .contentFormula => .el .Atom .Atom
  -- <xs:complexType name="External-TERM.type">: IRIMETA? content(Expr)
  | .ExternalTerm => .seq [IRIMETA, .el .content .contentTerm]
  | .contentTerm => .el .Expr .Expr
  -- <xs:element name="Expr">: op args(args-Expr.type)?
  | .Expr => .seq [.el .op .op, .opt (.el .args .argsExpr)]
  -- <xs:complexType name="args-Expr.type">: (TERM)+
  | .argsExpr => .plus TERM
  -- <xs:complexType name="External-GROUNDUNITERM.type">: IRIMETA? content(Expr: GROUNDUNITERM)
  | .ExternalGround => .seq [IRIMETA, .el .content .contentGround]
  | .contentGround => .el .Expr .groundExpr
  | .groundExpr => GROUNDUNITERM
  -- <xs:complexType name="args-UNITERM.type">: TERM+; "args-GROUNDUNITERM.type": GROUNDTERM+
  | .argsUniterm => .plus TERM
  | .argsGround => .plus GROUNDTERM
  -- <xs:element name="op">: Const
  | .op => .el .Const .Const
  -- <xs:element name="List">: IRIMETA? items(GROUNDTERM*)
  | .List => .seq [IRIMETA, .el .items .items]
  | .items => .star GROUNDTERM
  -- <xs:element name="Const"> (mixed): IRIMETA?; <xs:element name="Var"> (mixed): IRIMETA?
  | .Const => IRIMETA
  | .Var => IRIMETA
  -- <xs:element name="id">: Const (IRICONST.type, mixed, no element content)
  | .id => .el .Const .iriConst
  | .iriConst => .seq []
  -- <xs:element name="meta">: Frame | And (And-meta.type)
  | .meta_ => .alt [.el .Frame .Frame, .el .And .AndMeta]
  | .AndMeta => .star (.el .formula .formulaMeta)
  | .formulaMeta => .el .Frame .Frame

/-- The complex types declared `mixed="true"` (character content allowed between children). -/
def Ty.mixed : Ty → Bool
  | .Const | .Var | .iriConst => true
  | _ => false

section Validate
variable {A : Type}

/-- Is this node an element? -/
def XNode.isElem : XNode A → Bool
  | .elem _ _ => true
  | .leaf _ => false

/-- Repetition: all the ways of matching zero or more times with matcher `m`, each iteration
consuming at least one node (fuel `k` = length of the input). -/
def starAux (m : List (XNode A) → List (List (XNode A))) : Nat → List (XNode A) → List (List (XNode A))
  | 0, l => [l]
  | k + 1, l => l :: ((m l).filter (fun r => r.length < l.length)).flatMap (starAux m k)

mutual
/-- All the remainders after matching a particle at the front of a list of children, given a
validity check `ok` for the content of child elements. -/
def matchP (ok : Ty → List (XNode A) → Bool) : Part → List (XNode A) → List (List (XNode A))
  | .el t ty, .elem t' cs :: rest => if t = t' ∧ ok ty cs = true then [rest] else []
  | .el _ _, _ => []
  | .text, .leaf a :: rest => [.leaf a :: rest, rest]
  | .text, l => [l]
  | .seq ps, l => matchSeq ok ps l
  | .alt ps, l => matchAlt ok ps l
  | .opt p, l => l :: matchP ok p l
  | .star p, l => starAux (matchP ok p) l.length l
  | .plus p, l => (matchP ok p l).flatMap fun r => starAux (matchP ok p) r.length r
/-- Sequence. -/
def matchSeq (ok : Ty → List (XNode A) → Bool) : List Part → List (XNode A) → List (List (XNode A))
  | [], l => [l]
  | p :: ps, l => (matchP ok p l).flatMap (matchSeq ok ps)
/-- Choice. -/
def matchAlt (ok : Ty → List (XNode A) → Bool) : List Part → List (XNode A) → List (List (XNode A))
  | [], _ => []
  | p :: ps, l => matchP ok p l ++ matchAlt ok ps l
end

/-- Validity of the content `cs` of an element of type `ty` (fuel `k` bounds the depth). -/
def valid : Nat → Ty → List (XNode A) → Bool
  | 0, _, _ => false
  | k + 1, ty, cs =>
      let cs' := if ty.mixed then cs.filter XNode.isElem else cs
      (matchP (valid k) ty.content cs').any List.isEmpty

/-- Depth of an element tree (the fuel that suffices for `valid`). -/
def XNode.depth : XNode A → Nat
  | .leaf _ => 0
  | .elem _ cs => 1 + depthL cs
where
  /-- Maximal depth of a list of trees. -/
  depthL : List (XNode A) → Nat
    | [] => 0
    | n :: ns => max (XNode.depth n) (depthL ns)

/-- Appendix 13: an XML document (root element `Document`) is valid with respect to the RIF-PRD
XML schema (up to attributes, simple-type lexical spaces and namespaces, see the module note). -/
def schemaValid (x : XNode A) : Bool :=
  match x with
  | .elem .Document cs => valid (x.depth + 1) .Document cs
  | _ => false

end Validate

/-! ### §7.2 admissible documents -/

section Admissible
variable {A C : Type} [DecidableEq C]

/-- §7.2 "An admissible document is an XML document that conforms to all the syntactic
constraints of RIF-PRD, including ones that cannot be checked by an XML Schema validator": it is
valid for the schema of Appendix 13, it maps to an abstract RIF-PRD document, its priorities are in
range, and that document is well formed (§5.1.3, `DocWF`). -/
def Admissible (X : XmlParams A C) (P : BindingPatterns C) (E : ExtSchemas C) (fc : C)
    (isLocal : C → Bool) (res : Resolver C) (x : XNode A) : Prop :=
  schemaValid x = true ∧ ∃ D : Document C, parseDocument X (x.depth + 1) x = some D ∧
    (∀ g, D.group = some g → g.prioritiesInRange = true) ∧ DocWF P E fc isLocal res D

end Admissible

end Owl2Verify.SemWeb.Full.RifPrd
