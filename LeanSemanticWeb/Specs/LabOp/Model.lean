import LeanSemanticWeb.Specs.LabOp.Basic
/-!
  LeanSemanticWeb.Specs.LabOp.Model

  The form in which §3.6 to §3.8, §4 and §5 describe classes ("It is derived from …", "The …
  property is REQUIRED and contains a URI reference to an associated object of type …"), and
  what such a description requires of a document: §2.2 cardinalities and §3.1 "the value of an
  association property MUST be a URI or set of URIs that refer to LabOP objects belonging to the
  class at the tip of the arrow".
-/

namespace LeanSemanticWeb.Specs.LabOp

/-- The two ways in which a property statement introduces its value: "has a singleton value of
type T" (a value) or "contains a URI reference to an associated object of type T" /
"contains URI references to associated objects of type T" (a reference). -/
inductive ValKind where
  | value | reference
  deriving DecidableEq, Repr

/-- The type named in a property statement. -/
inductive TypeRef where
  | prim (p : Prim)
  | uri
  | dateTime
  | cls (c : ClassId)
  deriving DecidableEq, Repr

/-- One property statement of a class description. -/
structure PropSpec where
  id : PropId
  card : Card
  kind : ValKind
  type : TypeRef
  deriving DecidableEq, Repr

/-- One class description. `sec` is the section number, `parent` the class it "is derived
from", `specializations` the names listed after "includes the following specializations". -/
structure ClassSpec where
  id : ClassId
  sec : Str
  parent : Option ClassId
  specializations : List Str
  props : List PropSpec
  deriving DecidableEq, Repr

section
variable (tbl : List ClassSpec)

/-- The description of a class, if the table has one. -/
def specOf (c : ClassId) : Option ClassSpec := tbl.find? fun s => decide (s.id = c)

/-- The stated parent of a class. -/
def parentOf (c : ClassId) : Option ClassId := (specOf tbl c).bind (·.parent)

/-- The chain of stated parents, nearest first (fuel: the size of the table). -/
def ancestorsAux : Nat → ClassId → List ClassId
  | 0, _ => []
  | n + 1, c =>
    match parentOf tbl c with
    | none => []
    | some p => p :: ancestorsAux n p

def ancestors (c : ClassId) : List ClassId := ancestorsAux tbl tbl.length c

/-- "Classes can inherit the properties of other classes" (§2.2): `c` is `d` or derived from it. -/
def isA (c d : ClassId) : Bool := decide (c = d) || (ancestors tbl c).contains d

/-- §2.2 The property statements that apply to a class: its own and the inherited ones. -/
def allProps (c : ClassId) : List PropSpec :=
  (c :: ancestors tbl c).flatMap fun a => match specOf tbl a with
    | some s => s.props
    | none => []

/-- Does a value have the stated type? A reference to an object that the document does not
contain cannot be checked (§3.5: a document need not contain the TopLevel objects it refers to)
and is accepted. A "URI reference to an associated object of type string" (§5.9) is read
literally: a reference whose target belongs to a class; no object belongs to a primitive type,
and a string value is not a reference, so nothing fits. -/
def valueFits (d : Doc) (k : ValKind) (t : TypeRef) (v : Value) : Bool :=
  match k, t, v with
  | .value, .prim p, .lit dt _ => decide (dt = p.datatype)
  | .value, .dateTime, .lit dt _ => decide (dt = xsdNS ++ lcs% "dateTime")
  | _, .uri, .ref _ => true
  | .reference, .cls c, .ref u =>
    match d.lookup u with
    | some o => o.types.any fun t => isA tbl t c
    | none => true
  | _, _, _ => false

/-- §2.2 and §3.1 for one property statement and one object. -/
def propOk (d : Doc) (o : Obj) (ps : PropSpec) : Bool :=
  ps.card.admits (o.values ps.id).length &&
  (o.values ps.id).all (valueFits tbl d ps.kind ps.type)

/-- An object agrees with "the type and form of their data as dictated by their common class"
(§2.2) for every class it is given. -/
def objOk (d : Doc) (o : Obj) : Bool :=
  o.types.all fun c => (allProps tbl c).all (propOk tbl d o)

/-- Every object of the document does. -/
def docOk (d : Doc) : Bool := d.all (objOk tbl d)

/-- Every property statement of the table, with the class that makes it. -/
def allStatements : List (ClassId × PropSpec) :=
  tbl.flatMap fun s => s.props.map fun p => (s.id, p)

end

end LeanSemanticWeb.Specs.LabOp
