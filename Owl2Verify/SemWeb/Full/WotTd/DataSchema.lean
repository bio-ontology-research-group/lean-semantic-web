import Owl2Verify.SemWeb.Full.WotTd.Constraints
/-!
  Owl2Verify.SemWeb.Full.WotTd.DataSchema

  WoT Thing Description 1.1, data schemas as a validation language (5.3.2, 6.3.10, 8.2): a
  validator for the JSON Schema subset of 5.3.2 (draft 7 semantics, the document's delegate),
  the `format` rule, "default SHOULD validate", the readOnly / writeOnly views of Table 28 and
  6.3.10, the body security location of 5.3.3.1 (JSON Pointer insertion), and the data schemas
  of meta-interactions.  ECMA-262 regular expressions and the JSON Schema format checks are
  parameters.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- Parameters of data validation: ECMA-262 regular-expression matching (5.3.2.7 `pattern`:
"The regular expression must follow the [ECMA-262] dialect") and the defined formats of JSON
Schema §7.3 (`none` for a value outside the known set). -/
structure SchemaParams where
  patternMatch : String → String → Bool := fun _ _ => true
  knownFormat : String → Option (String → Bool) := fun _ => none

/-- The JSON type test of `type` (Table 10; JSON Schema draft 7: an integer is a number with zero
fractional part). -/
def typeMatches (t : String) (v : Json) : Bool :=
  match t, v with
  | "object", .obj _ => true
  | "array", .arr _ => true
  | "string", .str _ => true
  | "number", .num _ => true
  | "integer", .num n => n.isIntegral
  | "boolean", .bool _ => true
  | "null", .null => true
  | t, _ => !jsonTypeNames.contains t

/-- Numeric keywords (Tables 12, 13) on a number. -/
def numericOk (sch : Json) (x : JNum) : Bool :=
  (match sch.get? "minimum" with | some (.num m) => m.le x | _ => true) &&
  (match sch.get? "exclusiveMinimum" with | some (.num m) => m.lt x | _ => true) &&
  (match sch.get? "maximum" with | some (.num m) => x.le m | _ => true) &&
  (match sch.get? "exclusiveMaximum" with | some (.num m) => x.lt m | _ => true) &&
  (match sch.get? "multipleOf" with | some (.num m) => x.isMultipleOf m | _ => true)

/-- 5.3.2.1 `format`: "Servients MAY use the format value to perform additional validation
accordingly.  When a value that is not found in the known set of values is assigned to format,
such a validation SHOULD succeed." -/
def formatOk (SP : SchemaParams) (sch : Json) (s : String) : Bool :=
  match sch.strAt? "format" with
  | some f => match SP.knownFormat f with
    | some chk => chk s
    | none => true
  | none => true

/-- String keywords (Table 15) on a string; "The length of a string ... is defined as the number of
Unicode code points" (a Lean `Char` is a code point). -/
def stringOk (SP : SchemaParams) (sch : Json) (s : String) : Bool :=
  (match sch.get? "minLength" with | some (.num m) => decide ((m.mant : Int) ≤ s.toList.length) | _ => true) &&
  (match sch.get? "maxLength" with | some (.num m) => decide ((s.toList.length : Int) ≤ m.mant) | _ => true) &&
  (match sch.strAt? "pattern" with | some p => SP.patternMatch p s | none => true) &&
  formatOk SP sch s

/-- Validation of a JSON value against a TD data schema (5.3.2, JSON Schema draft 7 semantics
for the subset of Tables 10-15).  Additional object members and additional array items are
accepted (8.2: "This behaves as if "additionalProperties":true or "additionalItems":true");
terms outside the subset, `readOnly`, `writeOnly`, `unit` and the human-readable terms do not
affect validation ("otherwise these terms are semantically ignored", 5.3.2). -/
def validate (SP : SchemaParams) : Nat → Json → Json → Bool
  | 0, _, _ => false
  | n + 1, sch, v =>
    (match sch.strAt? "type" with | some t => typeMatches t v | none => true) &&
    (match sch.get? "const" with | some c => Json.beq c v | none => true) &&
    (match sch.get? "enum" with | some (.arr xs) => Json.memJ v xs | _ => true) &&
    (match sch.get? "oneOf" with
     | some (.arr xs) => (xs.filter (fun x => validate SP n x v)).length == 1
     | _ => true) &&
    (match v with
     | .num x => numericOk sch x
     | .str s => stringOk SP sch s
     | .arr ys =>
       (match sch.get? "items" with
        | some (.obj kvs) => ys.all (fun y => validate SP n (.obj kvs) y)
        | some (.arr ss) => (ys.zip ss).all (fun p => validate SP n p.2 p.1)
        | _ => true) &&
       (match sch.get? "minItems" with | some (.num m) => decide (m.mant ≤ ys.length) | _ => true) &&
       (match sch.get? "maxItems" with | some (.num m) => decide ((ys.length : Int) ≤ m.mant) | _ => true)
     | .obj kvs =>
       (sch.mapAt "properties").all (fun p => match kvs.find? (·.1 == p.1) with
         | some q => validate SP n p.2 q.2
         | none => true) &&
       (sch.strsAt "required").all (fun r => kvs.any (·.1 == r))
     | _ => true)

/-- Validation with fuel from the schema size. -/
def valid (SP : SchemaParams) (sch v : Json) : Bool := validate SP (sch.size + 1) sch v

/-- 5.3.2.1 `default`: "The value SHOULD validate against the data schema in which it resides"
(every JSON object of the TD with a `default` member is read as the data schema it resides in). -/
def defaultsValidate (SP : SchemaParams) (td : Json) : Bool :=
  (objectsIn td).all (fun kvs => match kvs.find? (·.1 == "default") with
    | some d => valid SP (.obj kvs) d.2
    | none => true)

/-- 5.3.2: "When the value of a content type in an instance of the Form is application/json, the
data schema can be processed directly by JSON Schema processors" -- Table 9 lists the content
types that MAY use a data schema (media type parameters after `;` ignored). -/
def contentTypeUsesSchema (ct : String) : Bool :=
  let base := trimSpaces (String.ofList ((ct.toList).takeWhile (· != ';')))
  dataSchemaContentTypes.any (·.2 == base)

/-! ## readOnly / writeOnly views (6.3.10, Table 28) -/

mutual
/-- Remove, at every nesting level, the members of `properties` maps whose schema sets `flag`
(`readOnly` or `writeOnly`) to true. -/
def viewJ (flag : String) : Json → Json
  | .obj kvs => .obj (viewMembers flag kvs)
  | .arr xs => .arr (viewL flag xs)
  | j => j
/-- Array elements. -/
def viewL (flag : String) : List Json → List Json
  | [] => []
  | x :: xs => viewJ flag x :: viewL flag xs
/-- Members of a schema object. -/
def viewMembers (flag : String) : List (String × Json) → List (String × Json)
  | [] => []
  | (k, .obj ps) :: rest =>
    (if k == "properties" then (k, .obj (viewProps flag ps)) else (k, .obj (viewMembers flag ps))) ::
      viewMembers flag rest
  | (k, .arr xs) :: rest => (k, .arr (viewL flag xs)) :: viewMembers flag rest
  | (k, v) :: rest => (k, v) :: viewMembers flag rest
/-- The entries of a `properties` map, dropping those flagged. -/
def viewProps (flag : String) : List (String × Json) → List (String × Json)
  | [] => []
  | (k, v) :: rest =>
    match v.get? flag with
    | some (.bool true) => viewProps flag rest
    | _ => (k, viewJ flag v) :: viewProps flag rest
end

/-- Table 28 "All fields in the Property Affordance without "writeOnly":true" (what the Thing
sends). -/
def readView (sch : Json) : Json := viewJ "writeOnly" sch

/-- Table 28 "All fields in the Property Affordance without "readOnly":true" (what the Consumer
sends). -/
def writeView (sch : Json) : Json := viewJ "readOnly" sch

/-- Table 28 Mapping op Values to Data Schemas (5.3.4.2.1, non-normative): for an affordance and
an operation, the data schema of the Consumer-to-Thing message and of the Thing-to-Consumer
message (`none`: "No correlation"). -/
def opDataSchemas (aff : Json) (op : String) : Option Json × Option Json :=
  match op with
  | "readproperty" => (none, some (readView aff))
  | "writeproperty" => (some (writeView aff), none)
  | "observeproperty" => (none, some (readView aff))
  | "unobserveproperty" => (none, none)
  | "invokeaction" => (aff.get? "input", aff.get? "output")
  | "queryaction" => (none, none)
  | "cancelaction" => (none, none)
  | "subscribeevent" => ((aff.get? "subscription").map writeView, (aff.get? "subscription").map readView)
  | "unsubscribeevent" => ((aff.get? "subscription").map writeView, (aff.get? "subscription").map readView)
  | _ => (none, none)

/-! ## 5.3.3.1 body security information location -/

/-- Add a name to the `required` array of a schema (if absent). -/
def addRequired (sch : Json) (t : String) : Json :=
  let req := sch.strsAt "required"
  if req.contains t then sch else sch.set "required" (.arr ((req ++ [t]).map Json.str))

/-- 5.3.3.1 body: "When an element of a data schema indicated by a JSON pointer indicated in a
body locator does not already exist in the indicated schema, it MUST be possible to insert the
indicated element at the location indicated by the pointer ... The element referenced (or
created) by a body security information location MUST be required and of type "string"."
Object levels are created as `{"type": "object"}`; on an array schema the token `-` appends a
new item schema ("to insert an element after the last element of an existing array") and an
index selects a positional item (the minimum length is raised to cover it). -/
def insertBody : List String → Json → Json
  | [], sch => sch
  | t :: ts, sch =>
    if sch.strAt? "type" == some "array" then
      let items := sch.arrAt "items"
      let fresh : Json := if ts.isEmpty then .obj [("type", .str "string")] else .obj [("type", .str "object")]
      match arrayIndex? t with
      | some i =>
        if i < items.length then
          let newItems := items.set i (insertBody ts (items[i]?.getD fresh))
          (sch.set "items" (.arr newItems)).set "minItems" (Json.int (max (i + 1) 0))
        else sch
      | none =>
        if t == "-" then
          let newItems := items ++ [insertBody ts fresh]
          (sch.set "items" (.arr newItems)).set "minItems" (Json.int newItems.length)
        else sch
    else
      let props := sch.mapAt "properties"
      let sub : Json := match props.find? (·.1 == t) with
        | some p => p.2
        | none => if ts.isEmpty then .obj [("type", .str "string")] else .obj [("type", .str "object")]
      let sch1 := if sch.has "type" then sch else sch.set "type" (.str "object")
      addRequired (sch1.set "properties" (.obj (Json.setL t (insertBody ts sub) props))) t

/-- The element a body locator points to, and whether its parent requires it. -/
def bodyTarget : List String → Json → Option (Json × Bool)
  | [], _ => none
  | [t], sch =>
    if sch.strAt? "type" == some "array" then
      match arrayIndex? t with
      | some i => (sch.arrAt "items")[i]?.map (fun e => (e, true))
      | none => none
    else ((sch.mapAt "properties").find? (·.1 == t)).map (fun p => (p.2, (sch.strsAt "required").contains t))
  | t :: ts, sch =>
    if sch.strAt? "type" == some "array" then
      match arrayIndex? t with
      | some i => ((sch.arrAt "items")[i]?).bind (bodyTarget ts)
      | none => none
    else ((sch.mapAt "properties").find? (·.1 == t)).bind (fun p => bodyTarget ts p.2)

/-- 5.3.3.1: the located element is required and of type string. -/
def bodyLocOk (toks : List String) (sch : Json) : Bool :=
  match bodyTarget toks sch with
  | some (e, req) => req && e.strAt? "type" == some "string"
  | none => false

/-- 5.3.3.1 "consequently the mechanism is not applicable to simple types": a schema into which
a body locator can insert (no type, object or array). -/
def bodyInsertable (sch : Json) : Bool :=
  match sch.strAt? "type" with
  | some t => t == "object" || t == "array"
  | none => true

end Owl2Verify.SemWeb.Full.WotTd
