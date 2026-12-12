import Owl2Verify.SemWeb.Full.WotTd.Json
/-!
  Owl2Verify.SemWeb.Full.WotTd.InfoModel

  WoT Thing Description 1.1, 5.2 Preliminaries and 6.1 Mapping to JSON Types: Objects, Terms,
  Classes (Signature, Assignment Function, Type Function), the Instance Relation, Simple Types,
  Parameterized Classes (Map of / Array of), Subclasses and the global Default Value function,
  as a generic interpreter over class tables given as data (the tables themselves are in
  `Classes`).
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- 5.2: "the TD Information Model references the following Simple Types defined in XML Schema:
string, anyURI, dateTime, integer, unsignedInt, double, and boolean". -/
inductive SimpleType where
  | string | anyURI | dateTime | integer | unsignedInt | double | boolean
  deriving DecidableEq, Repr

/-- 5.2: the name of a name-value pair is a Term; "An Object whose elements only have numbers as
names is called an Array". -/
inductive Key where
  | term (s : String)
  | idx (n : Nat)
  deriving DecidableEq, Repr

/-- 5.2: a Term "with a given lexical form".  The lexical forms are kept as they appear in the
JSON serialisation (6.1): strings, numbers, booleans and `null`. -/
inductive Lit where
  | str (s : String)
  | num (n : JNum)
  | bool (b : Bool)
  | null
  deriving DecidableEq, Repr

/-- 5.2: "an Object is a data structure recursively defined as follows: a Term ... is an Object;
a set of name-value pairs where the name is a Term and the value is another Object, is also an
Object."  The set is a list; duplicate names are representable ("though this definition does not
prevent Objects to include multiple name-value pairs with the same name, they are generally not
considered"). -/
inductive Obj where
  | term (l : Lit)
  | pairs (ps : List (Key × Obj))
  deriving Repr, Inhabited

namespace Obj

/-- Names of the pairs (a Term has none). -/
def keys : Obj → List Key
  | .term _ => []
  | .pairs ps => ps.map (·.1)

/-- The value of the first pair named `k`. -/
def get? : Obj → Key → Option Obj
  | .term _, _ => none
  | .pairs ps, k => (ps.find? (fun p => p.1 == k)).map (·.2)

/-- The Object includes a name-value pair with the Term `t` as name. -/
def hasTerm (o : Obj) (t : String) : Bool := o.keys.contains (.term t)

/-- 5.2 "An Object whose elements only have numbers as names is called an Array." -/
def isArray : Obj → Bool
  | .pairs ps => ps.all (fun p => match p.1 with | .idx _ => true | .term _ => false)
  | .term _ => false

/-- 5.2 "an Object whose elements only have Terms (that do not belong to any Vocabulary) as names
is called a Map.  All names appearing in some name-value pair in a Map are assumed to be unique".
`isVocab` decides membership in some Vocabulary; `strict = false` drops that condition (see
Observation on Example 34 in the coverage file). -/
def isMap (isVocab : String → Bool) (strict : Bool) : Obj → Bool
  | .pairs ps =>
    ps.all (fun p => match p.1 with
      | .term s => !strict || !isVocab s
      | .idx _ => false) &&
    (ps.map (·.1)).eraseDups.length == ps.length
  | .term _ => false

end Obj

/-- 5.2 Assignment column: "mandatory" (Assignment Function returns true), "optional" (false),
"with default" (a Default Value exists for the Class and Term). -/
inductive Assign where
  | mandatory | optional | withDefault
  deriving DecidableEq, Repr, Inhabited

/-- The Type column: a Class, a Simple Type, a Parameterized Class (`Map of`, `Array of`), an
alternative (`A or B`), "any type", or a string restricted to listed values ("string (one of
...)"). -/
inductive TExpr where
  | simple (t : SimpleType)
  | cls (c : String)
  | mapOf (t : TExpr)
  | arrayOf (t : TExpr)
  | alt (a b : TExpr)
  | anyType
  | enumStr (vals : List String)
  deriving Repr, Inhabited

/-- One row of a class table: Vocabulary Term, Assignment, Type. -/
structure Row where
  term : String
  assign : Assign
  type : TExpr
  deriving Repr, Inhabited

/-- 5.2 Class definition: "a Class name (a Vocabulary Term), a Signature (a set of Vocabulary
Terms), an Assignment Function, and a Type Function", given by its table (`rows`).  `supers` are
the stated superclasses (their Signatures are inherited, 6.3.5 / 6.3.10).  `disc` records "This
Subclass is indicated by the value v assigned to t": the term `t` and the value-to-subclass
table. -/
structure ClassDef where
  name : String
  rows : List Row
  supers : List String := []
  disc : Option (String × List (String × String)) := none
  deriving Repr, Inhabited

/-- A TD Information Model: a list of Class definitions. -/
abbrev Model := List ClassDef

namespace Model

/-- Look a Class up by name. -/
def find? (M : Model) (c : String) : Option ClassDef := List.find? (fun d => d.name == c) M

/-- The rows of `c` and of all its (transitive) superclasses (fuel bounds the hierarchy depth). -/
def allRows (M : Model) : Nat → String → List Row
  | 0, _ => []
  | n + 1, c =>
    match M.find? c with
    | none => []
    | some d => d.rows ++ d.supers.flatMap (allRows M n)

/-- All (transitive) superclasses of `c`, including `c`. -/
def ancestors (M : Model) : Nat → String → List String
  | 0, c => [c]
  | n + 1, c =>
    match M.find? c with
    | none => [c]
    | some d => c :: d.supers.flatMap (ancestors M n)

/-- Fuel for the hierarchy: the number of classes. -/
def depth (M : Model) : Nat := M.length + 1

/-- 5.2 Signature of `c` (with inherited terms). -/
def signature (M : Model) (c : String) : List String :=
  (M.allRows M.depth c).map (·.term)

/-- 5.2 Assignment Function: partial, defined on the Signature only.  "with default" is
mandatory-with-default; see `assignRelaxed` for the relaxation of 5.2. -/
def assignFn (M : Model) (c t : String) : Option Bool :=
  ((M.allRows M.depth c).find? (·.term == t)).map (fun r => r.assign != .optional)

/-- 5.2 Type Function: partial, defined on the Signature only. -/
def typeFn (M : Model) (c t : String) : Option TExpr :=
  ((M.allRows M.depth c).find? (·.term == t)).map (·.type)

/-- The subclasses selected by discriminating terms of `c` or its ancestors for the object `o`
("This Subclass is indicated by the value array assigned to type in DataSchema instances"). -/
def selected (M : Model) (o : Obj) (c : String) : List String :=
  (M.ancestors M.depth c).filterMap (fun a =>
    match M.find? a with
    | some { disc := some (t, tbl), .. } =>
      match o.get? (.term t) with
      | some (.term (.str v)) => (tbl.find? (·.1 == v)).map (·.2)
      | _ => none
    | _ => none)

/-- The rows that apply to object `o` checked against class `c`: those of `c` and of the
subclasses its discriminating values select. -/
def rowsFor (M : Model) (o : Obj) (c : String) : List Row :=
  M.allRows M.depth c ++ (M.selected o c).flatMap (M.allRows M.depth)

end Model

/-- Parameters of the Instance Relation: the lexical forms of the Simple Types (delegated to
XML Schema, 5.2 "outside of the scope of the TD Information Model"; `lexJson` gives the JSON
mapping of 6.1), the Vocabulary membership test used by "Map", and two modes. -/
structure InstParams where
  lex : SimpleType → Lit → Bool
  isVocab : String → Bool
  /-- 6.1 "A Class instance MUST be serialized as a JSON object": a Class instance must be a set of
  name-value pairs (with `false`, the literal 5.2 definition, a Term can be a Class instance). -/
  requireObject : Bool := true
  /-- 5.2 relaxation by Default Values: "an Object is an instance of a Class if it includes all
  mandatory assignments or if Default Value exist for the missing assignments". -/
  relaxed : Bool := true
  /-- Map names must not be Vocabulary Terms (5.2, literally). -/
  strictMap : Bool := false
  /-- 9.1 Thing Models: "a Thing Model cannot be validated in the same way as Thing Description
  instances due to some missing mandatory terms": with `true` no Term is mandatory. -/
  ignoreMandatory : Bool := false
  /-- 9.1 / 9.3.5: "any term that is not using the placeholder type, still uses the types
  declared": a string accepted at every type position (a placeholder). -/
  anyTypeStr : String → Bool := fun _ => false

/-- The 5.2 Instance Relation, as a decidable interpreter with fuel (bounded by the depth of the
Object; `Obj.depthFuel`).  For a Class: (1) every Term whose Assignment is mandatory (and, when
not relaxed, every Term with a Default Value) occurs as a name; (2) every Signature Term used as a
name has a value that is an instance of the Type Function's result.  For a Simple Type: the
Object is a Term of the right lexical form.  For `Map of C` / `Array of C`: a Map / Array all of
whose values are instances of `C`. -/
def instOf (P : InstParams) (M : Model) : Nat → Obj → TExpr → Bool
  | 0, _, _ => false
  | _ + 1, .term l, .simple t => P.lex t l || isPh P (.term l)
  | _ + 1, .pairs _, .simple _ => false
  | _ + 1, _, .anyType => true
  | _ + 1, .term (.str s), .enumStr vs => vs.contains s || P.anyTypeStr s
  | _ + 1, _, .enumStr _ => false
  | n + 1, o, .alt a b => instOf P M n o a || instOf P M n o b
  | n + 1, o, .mapOf t =>
    isPh P o ||
    (o.isMap P.isVocab P.strictMap &&
      (match o with
       | .pairs ps => ps.all (fun p => instOf P M n p.2 t)
       | .term _ => false))
  | n + 1, o, .arrayOf t =>
    isPh P o ||
    (o.isArray &&
      (match o with
       | .pairs ps => ps.all (fun p => instOf P M n p.2 t)
       | .term _ => false))
  | n + 1, o, .cls c =>
    let rows := M.rowsFor o c
    isPh P o ||
    ((!P.requireObject || (match o with | .pairs _ => !o.isArray || o.keys.isEmpty | .term _ => false)) &&
    rows.all (fun r =>
      (!P.ignoreMandatory && (r.assign == .mandatory || (!P.relaxed && r.assign == .withDefault))) →
        o.hasTerm r.term) &&
    (match o with
     | .pairs ps => ps.all (fun p =>
         match p.1 with
         | .term t => match rows.find? (·.term == t) with
           | some r => instOf P M n p.2 r.type
           | none => true
         | .idx _ => true)
     | .term _ => true))
where
  /-- The Object is a string accepted at every type position (a placeholder, 9.3.5). -/
  isPh (P : InstParams) : Obj → Bool
    | .term (.str s) => P.anyTypeStr s
    | _ => false

/-- Depth of an Object (fuel for `instOf`: two steps per level cover `alt` and `Map of`). -/
def Obj.depth : Obj → Nat
  | .term _ => 1
  | .pairs ps => 1 + depthL ps
where
  depthL : List (Key × Obj) → Nat
    | [] => 0
    | (_, o) :: rest => max o.depth (depthL rest)

/-- Fuel sufficient for every nesting of type expressions in the tables. -/
def Obj.fuel (o : Obj) : Nat := 8 * o.depth + 8

/-- 5.2 Instance Relation between an Object and a Class. -/
def isInstance (P : InstParams) (M : Model) (o : Obj) (c : String) : Bool :=
  instOf P M o.fuel o (.cls c)

/-- 5.2 "a Class is a Subclass of some other Class if every instance of the former is also an
instance of the latter" (semantic definition, a `Prop`). -/
def IsSubclass (P : InstParams) (M : Model) (c d : String) : Prop :=
  ∀ o : Obj, isInstance P M o c = true → isInstance P M o d = true

/-- 5.2 "A Class whose Signature is empty is called a Simple Type" (as a property of a Class
definition in the model). -/
def isSimpleTypeClass (M : Model) (c : String) : Bool := (M.signature c).isEmpty

/-! ## 6.1 Mapping to JSON Types -/

/-- 6.1 lexical forms of the Simple Types in JSON: string and anyURI as JSON strings,
dateTime as an RFC 3339 "date-time" string, integer and unsignedInt as numbers without fraction
or exponent part, double as a number, boolean as a JSON boolean.  URI syntax and RFC 3339 are
parameters. -/
def lexJson (isUri isDateTime : String → Bool) : SimpleType → Lit → Bool
  | .string, .str _ => true
  | .anyURI, .str s => isUri s
  | .dateTime, .str s => isDateTime s
  | .integer, .num n => n.lexInteger
  | .unsignedInt, .num n => n.lexInteger && n.nonneg
  | .double, .num _ => true
  | .boolean, .bool _ => true
  | _, _ => false

mutual
/-- 6.1 read backwards: a JSON value as an Object.  Array elements get the numeric names 0, 1,
...; object members become name-value pairs. -/
def Json.toObj : Json → Obj
  | .null => .term .null
  | .bool b => .term (.bool b)
  | .num n => .term (.num n)
  | .str s => .term (.str s)
  | .arr xs => .pairs (Json.toObjL 0 xs)
  | .obj kvs => .pairs (Json.toObjO kvs)
/-- Array elements with their positions. -/
def Json.toObjL : Nat → List Json → List (Key × Obj)
  | _, [] => []
  | i, x :: xs => (.idx i, x.toObj) :: Json.toObjL (i + 1) xs
/-- Object members. -/
def Json.toObjO : List (String × Json) → List (Key × Obj)
  | [] => []
  | (k, v) :: rest => (.term k, v.toObj) :: Json.toObjO rest
end

/-- Insert a pair into a list sorted by numeric name. -/
def insertByIdx (p : Nat × Json) : List (Nat × Json) → List (Nat × Json)
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: insertByIdx p qs

/-- The pairs all have numeric names. -/
def idxPairs : List (Key × Json) → Option (List (Nat × Json))
  | [] => some []
  | (.idx i, o) :: rest => (idxPairs rest).map ((i, o) :: ·)
  | (.term _, _) :: _ => none

/-- Name of a member (numeric names written in decimal). -/
def Key.render : Key → String
  | .term k => k
  | .idx i => toString i

/-- 6.1 for a set of serialised pairs: an Array (all names numeric) becomes a JSON array ordered
by the numeric names, anything else a JSON object; the empty Object becomes `{}`. -/
def pairsToJson : List (Key × Json) → Json
  | [] => .obj []
  | p :: ps =>
    match idxPairs (p :: ps) with
    | some ips => .arr ((ips.foldr insertByIdx []).map (·.2))
    | none => .obj ((p :: ps).map (fun q => (q.1.render, q.2)))

mutual
/-- 6.1 "A value of type Array MUST be serialized as JSON array, with each value of the
name-value pairs as element of the JSON array ordered by the numeric name of the pair.  A value
of type Map MUST be serialized as a JSON object ... A Class instance MUST be serialized as a JSON
object."  Simple Types become JSON primitives. -/
def Obj.toJson : Obj → Json
  | .term .null => .null
  | .term (.bool b) => .bool b
  | .term (.num n) => .num n
  | .term (.str s) => .str s
  | .pairs ps => pairsToJson (Obj.toJsonP ps)
/-- Serialise the values of name-value pairs. -/
def Obj.toJsonP : List (Key × Obj) → List (Key × Json)
  | [] => []
  | (k, o) :: rest => (k, o.toJson) :: Obj.toJsonP rest
end

/-- Instance check of a JSON value against a Class (via 6.1). -/
def jsonInstance (P : InstParams) (M : Model) (j : Json) (c : String) : Bool :=
  isInstance P M j.toObj c

end Owl2Verify.SemWeb.Full.WotTd
