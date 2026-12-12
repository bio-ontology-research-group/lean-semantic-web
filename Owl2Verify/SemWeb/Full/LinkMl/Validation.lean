import Owl2Verify.SemWeb.Full.LinkMl.Derivation
/-!
  Owl2Verify.SemWeb.Full.LinkMl.Validation

  LinkML specification, Part 5 (Validation using Schemas): the output requirements, the table
  "Types of checks", the procedure `Validate`, the check tables (core, deprecation, atomic,
  class, enum), the `Norm` table of the DesignatedType check, Boolean combinations, rule
  evaluation, validation of TypeDefinitions, schema validation against the metamodel, and
  annotation validation.

  Regular-expression matching, the evaluation of `equals_expression` and the ISO date/time
  syntax are parameters (`VEnv`).
-/

namespace Owl2Verify.SemWeb.Full.LinkMl

/-! ## Checks and their types -/

/-- The type of a check (table "Types of checks"); `unspecified` for checks that occur in the
check tables but not in that table (Observation 31). -/
inductive CheckType | error | warning | inference | unspecified
deriving DecidableEq, Repr

/-- The checks named in Part 5. -/
inductive Check
  | required | recommended | singlevalued | multivalued | inlined | referenced | classRange
  | datatype | nodeKind | minimumValue | maximumValue | pattern | equalsExpression
  | stringSerialization | typeDesignator
  | uniqueKey | deprecatedSlot | deprecatedType | deprecatedEnum | deprecatedClass
  | abstract | mixin | applicableSlot | designatedType | permissible | rule
deriving DecidableEq, Repr

/-- Table "Types of checks": the fifteen rows (check, type, SHACL constraint component). -/
def checkTypesTable : List (Check × CheckType × Option String) := [
  (.required, .error, some "MinCountConstraintComponent"),
  (.recommended, .warning, some "MinCountConstraintComponent"),
  (.singlevalued, .error, some "MaxCountConstraintComponent"),
  (.multivalued, .error, some "MinCountConstraintComponent"),
  (.inlined, .error, none), (.referenced, .error, none),
  (.classRange, .error, some "ClassConstraintComponent"),
  (.datatype, .error, some "DatatypeConstraintComponent"),
  (.nodeKind, .error, some "NodeKindConstraintComponent"),
  (.minimumValue, .error, some "MinInclusiveConstraintComponent"),
  (.maximumValue, .error, some "MaxInclusiveConstraintComponent"),
  (.pattern, .error, some "PatternConstraintComponent"),
  (.equalsExpression, .inference, some "EqualsConstraintComponent"),
  (.stringSerialization, .inference, some "EqualsConstraintComponent"),
  (.typeDesignator, .inference, none)]

theorem checkTypesTable_length : checkTypesTable.length = 15 := by decide

/-- The type of a check. `DesignatedType` is taken to be the table's `TypeDesignator`. -/
def Check.type (c : Check) : CheckType :=
  let c := if c == .designatedType then .typeDesignator else c
  ((checkTypesTable.find? (·.1 == c)).map (·.2.1)).getD .unspecified

/-- One validation result: the check, the slot path and a message. -/
structure Result where
  check : Check
  path : List String
  msg : String
deriving DecidableEq, Repr

/-- Validation output, Part 5 "The following holds for any validation procedure". -/
structure Report where
  /-- "MUST include a boolean slot indicating whether the input can be demonstrated to be
  false" (read: shown to be invalid, Observation 30). -/
  invalid : Bool
  /-- "SHOULD include additional information indicating types of validation errors and where
  they occur". -/
  results : List Result
  /-- "SHOULD return in its payload an indication of which profile and version is used". -/
  profile : Option String
deriving Repr

/-- The MUST requirement: the Boolean agrees with the presence of an ERROR result. -/
def Report.mustOk (r : Report) : Prop := r.invalid = r.results.any (·.check.type == .error)

/-- Build a report from results. -/
def mkReport (rs : List Result) : Report :=
  ⟨rs.any (·.check.type == .error), rs, some "SpecificationSubset"⟩

theorem mkReport_mustOk (rs : List Result) : (mkReport rs).mustOk := rfl

/-! ## Boolean combinations of expressions -/

/-- any_of: "true if there exists a member of the operands that evaluates to true". -/
def anyOf (xs : List Bool) : Bool := xs.any id
/-- exactly_one_of: "there exists a member ... true, and all other members evaluate to false". -/
def exactlyOneOf (xs : List Bool) : Bool := (xs.filter id).length == 1
/-- none_of: "true if there does not exist a member of the operands that evaluates to true". -/
def noneOf (xs : List Bool) : Bool := !xs.any id
/-- all_of: "true if there are no members that evaluate to false". -/
def allOf (xs : List Bool) : Bool := xs.all id

/-- The stated facts: any_of and exactly_one_of of `[]` are false; none_of and all_of of `[]`
are true; none_of of one operand is NOT. -/
theorem boolean_stated :
    anyOf [] = false ∧ exactlyOneOf [] = false ∧ noneOf [] = true ∧ allOf [] = true ∧
    (∀ b, noneOf [b] = !b) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro b; cases b <;> rfl

/-- "for lists of length 2 [none_of] is the same as the logical XOR operator" is false:
none_of `[false, false]` is true, XOR is false (Observation 32). -/
theorem noneOf_two_not_xor : ∃ a b : Bool, noneOf [a, b] ≠ (a ^^ b) :=
  ⟨false, false, by decide⟩

/-- none_of of two operands is NOR. -/
theorem noneOf_two (a b : Bool) : noneOf [a, b] = !(a || b) := by cases a <;> cases b <;> rfl

/-! ## Parameters of validation -/

/-- Parameters of validation. -/
structure VEnv extends Env where
  /-- `<Value> !~ <slot>.pattern`: regular-expression matching (value, pattern), delegated. -/
  regexMatch : String → String → Bool := fun _ _ => true
  /-- `Eval(<slot>.equals_expression(parent))`, delegated. -/
  eval : String → Instance → Option AtomicValue := fun _ _ => none
  /-- "a string conforming to the relevant ISO type" (type URI, string), delegated. -/
  isoOk : String → String → Bool := fun _ _ => true

/-! ## Validation of TypeDefinitions -/

/-- An XSD type CURIE among a list (CURIE `xsd:` or full namespace). -/
def xsdIn (u : String) (names : List String) : Bool :=
  names.any fun n => u == "xsd:" ++ n || u == "http://www.w3.org/2001/XMLSchema#" ++ n

/-- Section "Validation of TypeDefinitions": "for xsd floats, doubles, and decimals,
AtomicValue must be a decimal; for xsd ints, AtomicValue must be an Integer; for xsd dates,
datetimes, and times, AtomicValue must be a string conforming to the relevant ISO type; for
xsd booleans, AtomicValue must be True or False". Other types impose no condition. With
tag `decimal`, "a decimal" is the DecimalValue production (so `1.5e0f` is not a valid float);
otherwise any number (Observation 33). -/
def conforms (ve : VEnv) (v : AtomicValue) (uri : String) : Bool :=
  if xsdIn uri ["float", "double", "decimal"] then
    match v with
    | .num n => !ve.lit "decimal" || n.kind == .decimal
    | _ => false
  else if xsdIn uri ["integer", "int", "long", "short", "byte", "nonNegativeInteger",
      "positiveInteger", "negativeInteger", "nonPositiveInteger", "unsignedLong", "unsignedInt",
      "unsignedShort", "unsignedByte"] then
    match v with
    | .num n => n.kind == .integer
    | _ => false
  else if xsdIn uri ["date", "dateTime", "time"] then
    match v with
    | .str s => ve.isoOk uri s
    | _ => false
  else if xsdIn uri ["boolean"] then
    match v with
    | .bool _ => true
    | _ => false
  else true

/-! ## The check tables -/

/-- The lexical form of an atomic value used for pattern matching and string templates. -/
def atomText : AtomicValue → String
  | .str s => s
  | v => String.ofList v.render

/-- `Stringify(<slot>.string_serialization(parent))`: the template with every `{s}` replaced by
the parent's value for `s`. -/
def stringify (tmpl : String) (parent : Instance) : String :=
  String.ofList (interpolate (fun s => (atomOf (get parent s)).map atomText)
    (tmpl.length + 1) tmpl.toList)

/-- The value designated for a class by the `Norm` table, for the range of the
type-designator slot: `string` gives `c.name`; `curie` gives **CURIE**(`c.class_uri`); `uri`
gives **URI**(`c.class_uri`); `uriorcurie` gives both. -/
def normOne (env : Env) (mD : Instance) (range : String) (c : String) : List String :=
  let cu := (strOf (get (index mD "classes" c) "class_uri")).getD c
  if range == "curie" then [toCurie env mD cu]
  else if range == "uri" then [toUri env mD cu]
  else if range == "uriorcurie" then [toCurie env mD cu, toUri env mD cu]
  else [c]

/-- `Norm(classes, range)`. -/
def norm (env : Env) (mD : Instance) (cs : List String) (range : String) : List String :=
  cs.flatMap (normOne env mD range)

/-- The DesignatedType fail condition for a value list `vs` of slot `ts` in an instance of
`cls`. As written (tag `designatedType`): some `v ∈ L(V)` is not in `Norm(A*(<Class>), ts.range)`, which
asks for an ancestor of the instance's class. The example that follows computes `A*` of the
designated class instead and concludes that the check passes; that reading (the designated
class must have the instance's class among its ancestors) is used otherwise
(Observation 34). -/
def designatedTypeFails (env : Env) (mD : Instance) (cls : String) (ts : Instance)
    (vs : List Instance) : Bool :=
  let range := (strOf (get ts "range")).getD "string"
  if env.lit "designatedType" then
    vs.any fun v => match strOf v with
      | some x => !memS x (norm env mD (rancestors mD cls) range)
      | none => true
  else
    let allowed := (namesIn mD "classes").filter fun d => memS cls (rancestors mD d)
    vs.any fun v => match strOf v with
      | some x => !memS x (norm env mD allowed range)
      | none => true

/-- **Unique**: the primary-key values of the class instances of a list are distinct. -/
def uniqueOk (mD : Instance) (xs : List Instance) : Bool :=
  nodupS (xs.filterMap fun x => match x with
    | .obj c _ => (pk mD c).bind fun k => (atomOf (get x k)).map atomText
    | _ => none)

/-- A result constructor. -/
def res (c : Check) (path : List String) (msg : String) : Result := ⟨c, path, msg⟩

/-- The checks whose Element column matches a non-collection instance `i` (the `in` rows), for
slot `slot` in derived schema `mD`; `parent` is the object holding the assignment. -/
def memberChecks (ve : VEnv) (mD : Instance) (slot parent : Instance) (path : List String) :
    Instance → List Result
  | .typ t v =>
    let range := (strOf (get slot "range")).getD ""
    let td := index mD "types" t
    (if memS range (namesIn mD "types") then [] else [res .nodeKind path ("range " ++ range ++ " is not a type")]) ++
    (if boolOf (get td "deprecated") then [res .deprecatedType path t] else []) ++
    (match strOf (get td "uri") with
     | some u =>
        let c := conforms ve v u
        if (if ve.lit "datatype" then c else !c) then [res .datatype path (t ++ " / " ++ u)] else []
     | none => []) ++
    (match numOf (.typ t v), numOf (get slot "maximum_value") with
     | some a, some b => if b.lt a then [res .maximumValue path ""] else []
     | _, _ => []) ++
    (match numOf (.typ t v), numOf (get slot "minimum_value") with
     | some a, some b => if a.lt b then [res .minimumValue path ""] else []
     | _, _ => []) ++
    (match strOf (get slot "pattern") with
     | some p => if ve.regexMatch (atomText v) p then [] else [res .pattern path p]
     | none => []) ++
    (match strOf (get slot "equals_expression") with
     | some e => match ve.eval e parent with
       | some w => if w == v then [] else [res .equalsExpression path e]
       | none => []
     | none => []) ++
    (match strOf (get slot "string_serialization") with
     | some tm => if atomText v == stringify tm parent then [] else [res .stringSerialization path tm]
     | none => [])
  | .enum e pv =>
    let range := (strOf (get slot "range")).getD ""
    let ed := index mD "enums" e
    (if memS range (namesIn mD "enums") then [] else [res .nodeKind path ("range " ++ range ++ " is not an enum")]) ++
    (if boolOf (get ed "deprecated") then [res .deprecatedEnum path e] else []) ++
    (if memS (atomText pv) (pvs ve.toEnv mD (fuelOf mD) ed) then [] else [res .permissible path (atomText pv)])
  | .ref c r =>
    (if boolOf (get slot "inlined") then [res .inlined path c] else []) ++
    (if boolOf (get (index mD "classes" c) "deprecated") then [res .deprecatedClass path c] else []) ++
    (match strOf (get slot "pattern") with
     | some p => if ve.regexMatch (atomText r) p then [] else [res .pattern path p]
     | none => [])
  | .obj c as =>
    let range := (strOf (get slot "range")).getD ""
    let cd := index mD "classes" c
    let attrs := get cd "attributes"
    (match get slot "inlined" with
     | .typ _ (.bool false) => [res .referenced path c]
     | _ => []) ++
    (if range == "" || memS range (namesIn mD "classes") then [] else [res .nodeKind path ("range " ++ range ++ " is not a class")]) ++
    (if boolOf (get cd "deprecated") then [res .deprecatedClass path c] else []) ++
    (if boolOf (get cd "abstract") then [res .abstract path c] else []) ++
    (if boolOf (get cd "mixin") then [res .mixin path c] else []) ++
    (if range == "" || memS range (rancestors mD c) then [] else [res .classRange path (c ++ " / " ++ range)]) ++
    (as.filter (fun (s, _) => (nameOf (member attrs s)).isNone)).map (fun (s, _) => res .applicableSlot path s) ++
    (as.filter (fun (s, v) => boolOf (get (member attrs s) "designates_type") &&
        designatedTypeFails ve.toEnv mD c (member attrs s) (L v))).map
      (fun (s, _) => res .designatedType path s)
  | _ => []

/-- All checks for the value `i` of `slot` (core, deprecation, atomic, class, enum tables). The
`=` rows match `i` itself; the `in` rows match `i`, or every member if `i` is a collection.
The Recommended rows are written with the fail condition `<slot>.required=True`; with
tag `recommended` that is used, otherwise `<slot>.recommended=True` (Observation 35). -/
def checks (ve : VEnv) (mD : Instance) (slot parent : Instance) (path : List String)
    (i : Instance) : List Result :=
  let req := boolOf (get slot "required")
  let rec_ := if ve.lit "recommended" then req else boolOf (get slot "recommended")
  let mv := get slot "multivalued"
  let dep := if boolOf (get slot "deprecated") && !isNone i then [res .deprecatedSlot path ""] else []
  match i with
  | .none =>
      (if req then [res .required path ""] else []) ++ (if rec_ then [res .recommended path ""] else [])
  | .coll [] =>
      (if req then [res .required path ""] else []) ++ (if rec_ then [res .recommended path ""] else []) ++ dep
  | .coll xs =>
      (if boolOf mv then [] else [res .singlevalued path ""]) ++
      (if uniqueOk mD xs then [] else [res .uniqueKey path ""]) ++ dep ++
      xs.flatMap (memberChecks ve mD slot parent path)
  | _ =>
      (if boolOf mv then [res .multivalued path ""] else []) ++ dep ++
      memberChecks ve mD slot parent path i

/-! ## Class expressions and rules -/

/-- Does instance `i` satisfy a class expression (preconditions/postconditions of a rule)? An
expression holds if its `slot_conditions` hold (the value of each named slot passes the
checks of the condition, combined with the class's derived attribute, with no ERROR), and its `any_of`, `exactly_one_of`, `none_of` and
`all_of` operands combine as in "Boolean combinations of expressions"; absent combinators
impose nothing. The specification does not define satisfaction of a class expression;
this is a simplified reading. -/
def satisfies (ve : VEnv) (mD : Instance) : Nat → Instance → Instance → Bool
  | 0, _, _ => true
  | n + 1, i, e =>
    let attrs := match i with
      | .obj c _ => get (index mD "classes" c) "attributes"
      | _ => .none
    let conds := (L (get e "slot_conditions")).all fun sc =>
      let s := (nameOf sc).getD ""
      let d := combineSlots ve.toEnv mD sc (member attrs s)
      (checks ve mD d i [s] (get i s)).all (·.check.type != .error)
    let sub (k : String) := (L (get e k)).map (satisfies ve mD n i)
    conds &&
    (isNone (get e "any_of") || anyOf (sub "any_of")) &&
    (isNone (get e "exactly_one_of") || exactlyOneOf (sub "exactly_one_of")) &&
    (isNone (get e "none_of") || noneOf (sub "none_of")) &&
    (isNone (get e "all_of") || allOf (sub "all_of"))

/-- "Rule evaluation": for each rule `r` in *C*.rules, if `r.preconditions` is `None` or
satisfied then `r.postconditions` are applied; in validation, an instance that does not
satisfy the applied postconditions fails the rule. -/
def ruleChecks (ve : VEnv) (mD : Instance) (path : List String) (i : Instance) : List Result :=
  match i with
  | .obj c _ =>
    (L (get (index mD "classes" c) "rules")).filterMap fun r =>
      let pre := get r "preconditions"
      let post := get r "postconditions"
      if (isNone pre || satisfies ve mD 8 i pre) && !(isNone post || satisfies ve mD 8 i post)
      then some (res .rule path c) else none
  | _ => []

/-! ## The validation procedure -/

mutual
/-- `Validate`: run every check matching (slot, instance), then, for a class instance
`<Class>(a1, ..., an)`, validate each assigned value against `DerivedSlot(s', <Class>)`, which in
the derived schema is the class's derived attribute (a bare `SlotDefinition(name=s')` if the
slot is not applicable). The pseudo-code's recursive call passes a slot where a range is
expected and re-derives the schema (Observation 36). As written, members of a collection
are not descended into; with tag `collections` that is followed, otherwise class instances inside
collections are validated as well. -/
def validateI (ve : VEnv) (mD : Instance) (slot parent : Instance) (path : List String) :
    Instance → List Result
  | .obj c as =>
      checks ve mD slot parent path (.obj c as) ++ ruleChecks ve mD path (.obj c as) ++
      validateA ve mD c (.obj c as) path as
  | .coll xs =>
      checks ve mD slot parent path (.coll xs) ++
      (if ve.lit "collections" then [] else validateL ve mD slot parent path xs)
  | i => checks ve mD slot parent path i
/-- Validate the assignments of an instance of class `c`. -/
def validateA (ve : VEnv) (mD : Instance) (c : String) (parent : Instance) (path : List String) :
    List (String × Instance) → List Result
  | [] => []
  | (s, v) :: r =>
      let d := member (get (index mD "classes" c) "attributes") s
      let d := if isNone d then .obj "SlotDefinition" [("name", S s)] else d
      validateI ve mD d parent (path ++ [s]) v ++ validateA ve mD c parent path r
/-- Validate the class instances inside a collection (assignments only; the collection's own
checks have been run). -/
def validateL (ve : VEnv) (mD : Instance) (slot parent : Instance) (path : List String) :
    List Instance → List Result
  | [] => []
  | x :: xs =>
      (match x with
       | .obj c as => ruleChecks ve mD path (.obj c as) ++ validateA ve mD c (.obj c as) path as
       | _ => []) ++ validateL ve mD slot parent path xs
end

/-- `Validate(i, m, t)`: derive `m`, take `s = SlotDefinition(range=t)`, and validate. -/
def validate (ve : VEnv) (m : Instance) (t : String) (i : Instance) : Report :=
  match deriveSchema ve.toEnv 4 m with
  | .ok mD => mkReport (validateI ve mD (.obj "SlotDefinition" [("range", S t)]) .none [] i)
  | .error e => mkReport [res .nodeKind [] ("derivation failed: " ++ e)]

/-! ## Checks against the specification's examples -/

/-- A schema for the Combined Example of Part 2 (constructed here: the specification gives the
instance only). -/
def personSchema : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "http://example.org/person"), ("name", S "person"),
    ("prefixes", .coll [pfx "ex" "http://example.org/",
      pfx "xsd" "http://www.w3.org/2001/XMLSchema#"]), ("default_prefix", S "ex"),
    ("types", .coll [
      .obj "TypeDefinition" [("name", S "String"), ("uri", S "xsd:string")],
      .obj "TypeDefinition" [("name", S "PhoneNumber"), ("uri", S "xsd:string")],
      .obj "TypeDefinition" [("name", S "Decimal"), ("uri", S "xsd:decimal")],
      .obj "TypeDefinition" [("name", S "Integer"), ("uri", S "xsd:integer")]]),
    ("enums", .coll [
      .obj "EnumDefinition" [("name", S "UnitCode"),
        ("permissible_values", .coll [.obj "PermissibleValue" [("text", S "cm")]])],
      .obj "EnumDefinition" [("name", S "RelationshipType"),
        ("permissible_values", .coll [.obj "PermissibleValue" [("text", S "SIBLING_OF")]])]]),
    ("slots", .coll [
      slt "id" [("range", S "String"), ("identifier", Bo true)],
      slt "name" [("range", S "String")],
      slt "aliases" [("range", S "String"), ("multivalued", Bo true)],
      slt "address" [("range", S "String")],
      slt "phone" [("range", S "PhoneNumber")],
      slt "height" [("range", S "Measurement")],
      slt "relationships" [("range", S "FamilialRelationship"), ("multivalued", Bo true)],
      slt "value" [("range", S "Decimal")],
      slt "unit" [("range", S "UnitCode")],
      slt "type" [("range", S "RelationshipType")],
      slt "related_to" [("range", S "Person")],
      slt "age" [("range", S "Integer")]]),
    ("classes", .coll [
      cls "Person" [("slots", .coll [S "id", S "name", S "aliases", S "address", S "phone",
        S "height", S "relationships", S "age"])],
      cls "Measurement" [("slots", .coll [S "value", S "unit"])],
      cls "FamilialRelationship" [("slots", .coll [S "type", S "related_to"])]])]

/-- Validation parameters (intended readings). -/
def ve0 : VEnv := { envDefault with }
/-- Validation parameters with some readings taken literally. -/
def veLit (tags : List String) : VEnv := { ve0 with literal := tags }

/-- The checks reported for an instance. -/
def checksOf (ve : VEnv) (m : Instance) (t : String) (i : Instance) : List Check :=
  (validate ve m t i).results.map (·.check)

/-- The Combined Example validates against `personSchema` with no result. -/
theorem combined_valid : checksOf ve0 personSchema "Person" combinedExample = [] := by
  decide +kernel

/-- The relationship of the Combined Example, validated on its own. -/
def relationshipExample : Instance :=
  .obj "FamilialRelationship" [("type", .enum "RelationshipType" (sv "SIBLING_OF")),
    ("related_to", .ref "Person" (sv "SSN:456"))]

/-- Read literally, `AddMissingValues` marks every slot of `FamilialRelationship` (a class
without a primary key) as inlined, so the reference `Person&"SSN:456"` fails the Inlined
check (Observation 24); under the intended reading it passes. -/
theorem relationship_literal_inlined :
    checksOf (veLit ["addMissingValues"]) personSchema "FamilialRelationship" relationshipExample = [.inlined] ∧
    checksOf ve0 personSchema "FamilialRelationship" relationshipExample = [] := by
  decide +kernel

/-- Part 2: for `Integer^23` to be valid the schema must map `Integer` to an XSD integer
type, and `Integer^"ABC"` is then invalid. -/
theorem integer_examples :
    checksOf ve0 personSchema "Person" (.obj "Person" [("age", .typ "Integer" (iv 23))]) = [] ∧
    checksOf ve0 personSchema "Person" (.obj "Person" [("age", .typ "Integer" (sv "ABC"))]) =
      [.datatype] := by decide +kernel

/-- Read literally, the Datatype fail condition `Conforms(<Value>, <Type>.uri)` (without a
negation) rejects `Integer^23` and accepts `Integer^"ABC"` (Observation 37). -/
theorem integer_examples_literal :
    checksOf (veLit ["datatype"]) personSchema "Person" (.obj "Person" [("age", .typ "Integer" (iv 23))]) =
      [.datatype] ∧
    checksOf (veLit ["datatype"]) personSchema "Person" (.obj "Person" [("age", .typ "Integer" (sv "ABC"))]) =
      [] := by decide +kernel

/-- Core checks: a single value for a multivalued slot, a list for a single-valued slot, a
non-permissible enum value, a slot that is not applicable (its value is then also checked
against a slot without a range, which fails NodeKind). -/
theorem core_checks :
    checksOf ve0 personSchema "Person" (.obj "Person" [("aliases", S "A")]) = [.multivalued] ∧
    checksOf ve0 personSchema "Person" (.obj "Person" [("name", .coll [S "A"])]) = [.singlevalued] ∧
    checksOf ve0 personSchema "Person" (.obj "Person" [("height", .obj "Measurement"
      [("unit", .enum "UnitCode" (sv "km"))])]) = [.permissible] ∧
    checksOf ve0 personSchema "Person" (.obj "Person" [("color", S "red")]) =
      [.applicableSlot, .nodeKind] := by decide +kernel

/-- UniqueKey: two persons with the same identifier in one list. -/
example : (checksOf ve0 personSchema "Person" (.obj "Person" [("relationships", .coll [])])) = [] ∧
    uniqueOk (derived exEnv personSchema) [.obj "Person" [("id", S "1")], .obj "Person" [("id", S "1")]] =
      false := by decide +kernel

/-- Required and Recommended: with the Recommended rows read literally, a missing required
value is reported twice, once as Required and once as Recommended (Observation 35). -/
theorem required_recommended :
    let m := put personSchema "slots" (.coll ((L (get personSchema "slots")).map fun s =>
      if nameOf s == some "name" then put s "required" (Bo true) else s))
    checksOf ve0 m "Person" (.obj "Person" [("name", .none)]) = [.required] ∧
    checksOf (veLit ["recommended"]) m "Person" (.obj "Person" [("name", .none)]) = [.required, .recommended] := by
  decide +kernel

/-- The schema of the DesignatedType example: `Business` is_a `Organization`, which has a
`type` attribute (range `string`, designating the type) and a `name` attribute. -/
def orgSchema : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "http://example.org/org"), ("name", S "org"), ("default_prefix", S "ex"),
    ("prefixes", .coll [pfx "ex" "http://example.org/"]),
    ("types", get typesSchema "types"),
    ("classes", .coll [
      cls "Business" [("is_a", S "Organization")],
      cls "Organization" [("attributes", .coll [
        slt "type" [("range", S "string"), ("designates_type", Bo true)],
        slt "name" [("range", S "string")]])]])]

/-- The example instance `Organization(name="acme", type=String^"Business")`. -/
def orgInstance : Instance :=
  .obj "Organization" [("name", .typ "string" (sv "acme")), ("type", .typ "string" (sv "Business"))]

/-- "This will pass the `DesignatedType` check". -/
theorem designated_type_example : checksOf ve0 orgSchema "Organization" orgInstance = [] := by
  decide +kernel

/-- Read literally, the fail condition uses `A*(<Class>)` of the instance's class
(`Organization`), so `"Business"` fails (Observation 34). -/
theorem designated_type_example_literal :
    (checksOf (veLit ["designatedType"]) orgSchema "Organization" orgInstance).contains .designatedType = true := by
  decide +kernel

/-- A rule: if `name` is present (precondition: `name` required), `age` must be present. -/
example :
    let m := put personSchema "classes" (.coll ((L (get personSchema "classes")).map fun c =>
      if nameOf c == some "Person" then put c "rules" (.coll [.obj "ClassRule" [
        ("preconditions", .obj "AnonymousClassExpression" [("slot_conditions",
          .coll [slt "name" [("required", Bo true)]])]),
        ("postconditions", .obj "AnonymousClassExpression" [("slot_conditions",
          .coll [slt "age" [("required", Bo true)]])])]]) else c))
    checksOf ve0 m "Person" (.obj "Person" [("name", S "A")]) = [.rule] ∧
    checksOf ve0 m "Person" (.obj "Person" [("name", S "A"), ("age", .typ "Integer" (iv 3))]) = [] ∧
    checksOf ve0 m "Person" (.obj "Person" []) = [] := by decide +kernel

/-! ## Annotation validation -/

/-- An annotation list `annotations` of an element: (tag, value) pairs given as `Annotation`
objects with `tag` and `value`. -/
def annotationsOf (e : Instance) : List (String × Instance) :=
  (L (get e "annotations")).filterMap fun a =>
    (strOf (get a "tag")).map fun t => (t, get a "value")

/-- "Annotation validation": by default all annotation tags and values are valid; "If a schema
element instantiates at least one class then *all* annotations are validated": each tag must
be an applicable slot of a class of the extension schema whose `class_uri` is instantiated,
and its value must pass the checks of that slot. -/
def annotationsValid (ve : VEnv) (ext : Instance) (e : Instance) : Bool :=
  let inst := strsOf (get e "instantiates")
  if inst.isEmpty then true else
  let mD := derived ve.toEnv ext
  let classes := (L (get mD "classes")).filter fun c =>
    match strOf (get c "class_uri") with
    | some u => inst.any fun i => toUri ve.toEnv ext i == toUri ve.toEnv ext u
    | none => false
  (annotationsOf e).all fun (t, v) =>
    classes.any fun c =>
      let d := member (get c "attributes") t
      !isNone d && (checks ve mD d e [t] v).all (·.check.type != .error)

/-- The extension schema of the example: class `Reviewable` with class_uri
`mymetamodel:Reviewable`. Its `slots` are printed as a map (`description: ...`,
`review: string`), which is the form of `attributes`; they are read as attributes
(Observation 38). -/
def reviewSchema : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "http://example.org/mymetamodel"), ("name", S "mymetamodel"),
    ("prefixes", .coll [pfx "mymetamodel" "http://example.org/mymetamodel/"]),
    ("default_prefix", S "mymetamodel"), ("types", get typesSchema "types"),
    ("classes", .coll [cls "Reviewable" [("class_uri", S "mymetamodel:Reviewable"),
      ("attributes", .coll [slt "review" [("range", S "string")]])]])]

/-- `Person` with `instantiates: [mymetamodel:Reviewable]` and the annotation `review`. -/
def reviewedPerson (tag : String) : Instance :=
  cls "Person" [("instantiates", .coll [S "mymetamodel:Reviewable"]),
    ("annotations", .coll [.obj "Annotation" [("tag", S tag),
      ("value", .typ "string" (sv "A very useful class that is well defined"))]])]

/-- The example's annotation is valid; an annotation tag that the instantiated class does not
define is not; without `instantiates`, everything is valid. -/
theorem annotation_example :
    annotationsValid ve0 reviewSchema (reviewedPerson "review") = true ∧
    annotationsValid ve0 reviewSchema (reviewedPerson "rating") = false ∧
    annotationsValid ve0 reviewSchema (cls "Person" [("annotations", .coll [.obj "Annotation"
      [("tag", S "rating"), ("value", .typ "string" (sv "x"))]])]) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.LinkMl
