import Owl2Verify.SemWeb.Full.LinkMl.Validation
/-!
  Owl2Verify.SemWeb.Full.LinkMl.Mapping

  LinkML specification, Part 6 (Mapping of instance graphs to trees and graphs): the mapping
  **tr**<sub>J</sub> to JSON with the four collection forms, the normalization table, the mapping
  **tr**<sup>-1</sup><sub>J</sub> from JSON with deepening, the CURIE syntax, the RDF mapping
  functions, the direct translation **Tr**<sub>R</sub> to RDF triples, the JSON-LD context
  generation, and the mapping to typed objects.

  JSON text (characters) is not parsed or printed: JSON values are a Lean datatype, with
  numbers kept as `Num` (the specification refers to json.org for `object`, `number`,
  `string`).
-/

namespace Owl2Verify.SemWeb.Full.LinkMl

/-! ## Introduction and terminology -/

/-- The concrete forms in which instances can be realized (Part 6, Introduction). -/
inductive Realization | treeSerialization | graphSerialization | typedObjects | relational
  | flatTable
deriving DecidableEq, Repr

/-- "This part of the LinkML specification only deals with 1-3." -/
def Realization.covered : Realization → Bool
  | .treeSerialization | .graphSerialization | .typedObjects => true
  | _ => false

/-! ## JSON -/

/-- JSON values (json.org): null, true/false, number, string, array, object. -/
inductive Json
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
deriving Repr, Inhabited

namespace Json
mutual
/-- Boolean equality of JSON values (object members in order). -/
def beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr xs, .arr ys => beqL xs ys
  | .obj a, .obj b => beqO a b
  | _, _ => false
/-- Equality of JSON lists. -/
def beqL : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqL xs ys
  | _, _ => false
/-- Equality of JSON member lists. -/
def beqO : List (String × Json) → List (String × Json) → Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => k == l && beq x y && beqO xs ys
  | _, _ => false
end
end Json

/-- The JSON form of an atomic value. -/
def atomJson : AtomicValue → Json
  | .str s => .str s
  | .num n => .num n
  | .bool b => .bool b

/-! ## Collection forms -/

/-- The four collection forms. -/
inductive Form | simpleDict | compactDict | expandedDict | list
deriving DecidableEq, Repr

/-- `inlined_as_dict`: the explicit value, else (the metaslot is in neither the normative
tables nor `meta.yaml`, Observation 39) true for an inlined slot not inlined as a list. -/
def inlinedAsDict (slot : Instance) : Bool :=
  match get slot "inlined_as_dict" with
  | .typ _ (.bool b) => b
  | _ => boolOf (get slot "inlined") && !boolOf (get slot "inlined_as_list")

/-- The form for parent slot `s`: `inlined_as_dict == False` gives List; otherwise
`inlined_as_simple_dict` gives SimpleDict, else `inlined_as_expanded_dict` gives
ExpandedDict, else CompactDict (unset counts as False). -/
def formOf (slot : Instance) : Form :=
  if !inlinedAsDict slot then .list
  else if boolOf (get slot "inlined_as_simple_dict") then .simpleDict
  else if boolOf (get slot "inlined_as_expanded_dict") then .expandedDict
  else .compactDict

/-- Before LinkML 1.5: `inlined_as_simple_dict` is true if `inlined_as_dict` is and the derived
class has two attributes; `inlined_as_expanded_dict` is false. -/
def formPre15 (slot : Instance) (nAttrs : Nat) : Form :=
  if !inlinedAsDict slot then .list
  else if nAttrs == 2 then .simpleDict else .compactDict

/-- The normalization table: (source, target, Repair?), twelve rows. -/
def normalizationTable : List (Form × Form × Bool) := [
  (.list, .simpleDict, true), (.list, .compactDict, true), (.list, .expandedDict, true),
  (.simpleDict, .list, true), (.simpleDict, .compactDict, false),
  (.simpleDict, .expandedDict, false), (.compactDict, .list, true),
  (.compactDict, .simpleDict, false), (.compactDict, .expandedDict, false),
  (.expandedDict, .list, true), (.expandedDict, .simpleDict, false),
  (.expandedDict, .compactDict, false)]

/-- "There are 12 non-identity normalizations possible": the table has twelve rows, no
identity row, every ordered pair of distinct forms once, and Repair holds exactly when the
list form is involved. -/
theorem normalization_table_facts :
    normalizationTable.length = 12 ∧
    normalizationTable.all (fun (a, b, _) => a != b) = true ∧
    normalizationTable.all (fun (a, b, r) => r == (a == .list || b == .list)) = true := by
  decide

/-- "the process of converting between a list of length 1 and a singleton, or the reverse
translation, is considered a Repair normalization". -/
def singletonRepair : Instance → Option Instance
  | .coll [x] => some x
  | _ => none

/-- Conformance of a JSON parser: "MUST implement normalizations where Repair=False"; "MAY
choose to implement Repair normalizations. If they choose to implement these, there SHOULD be
a way to allow the user to disable these repairs". -/
structure ParserCaps where
  nonRepair : Bool
  repair : Bool
  canDisableRepair : Bool

/-- The MUST of a parser. -/
def ParserCaps.mustOk (p : ParserCaps) : Prop := p.nonRepair = true
/-- The SHOULD of a parser. -/
def ParserCaps.shouldOk (p : ParserCaps) : Prop := p.repair = true → p.canDisableRepair = true

/-- Conformance of a validator taking JSON: "SHOULD perform normalizations where
Repair=False", reported but "MUST NOT be counted as validation errors"; Repair=True
normalizations, if performed, "MUST" be reported as errors. -/
structure ValidatorCaps where
  nonRepair : Bool
  nonRepairCountedAsError : Bool
  repair : Bool
  repairReportedAsError : Bool

/-- The MUSTs of a validator. -/
def ValidatorCaps.mustOk (v : ValidatorCaps) : Prop :=
  v.nonRepairCountedAsError = false ∧ (v.repair = true → v.repairReportedAsError = true)

/-! ## Mapping to JSON -/

/-- The derived attribute `s` of class `c` (a bare slot if absent). -/
def attrOf (mD : Instance) (c s : String) : Instance :=
  match member (get (index mD "classes" c) "attributes") s with
  | .none => .obj "SlotDefinition" [("name", S s)]
  | d => d

/-- The dictionary key **K**(*i*) of a class instance: the text of its primary-key value. -/
def keyOf (mD : Instance) (i : Instance) : Option String :=
  match i with
  | .obj c _ => (pk mD c).bind fun k => (atomOf (get i k)).map atomText
  | _ => none

/-- Remove a member from a JSON object. -/
def dropKey (k : String) : Json → Json
  | .obj kvs => .obj (kvs.filter (·.1 != k))
  | j => j

/-- The single non-key member of a JSON object (`V(i)` of SimpleDict, not defined in the
text; Observation 40). -/
def otherValue (k : String) : Json → Json
  | .obj kvs => match kvs.filter (·.1 != k) with
    | [(_, v)] => v
    | _ => .obj kvs
  | j => j

mutual
/-- **tr**<sub>J</sub>(*i*) for the value `i` of slot `slot`: `None` gives `null`; atomic
instances give the JSON string, number or Boolean of their value (the table writes
`<TypeDefinitionName>&...`, read as `^`, Observation 41); a class instance gives an object
of `string(s)=trJ(v)` members (a `None` value gives `null`); a collection gives the form
selected by the slot if all members are class instances with a key, else an array. -/
def trJ (mD : Instance) (slot : Instance) : Instance → Json
  | .none => .null
  | .typ _ v => atomJson v
  | .enum _ v => atomJson v
  | .ref _ v => atomJson v
  | .obj c as => .obj (trJA mD c as)
  | .coll xs =>
    let js := trJL mD slot xs
    let keyed := xs.all (fun x => (keyOf mD x).isSome)
    let ks := xs.filterMap (keyOf mD)
    let pkn := match xs with
      | .obj c _ :: _ => (pk mD c).getD ""
      | _ => ""
    if !keyed || xs.isEmpty then .arr js else
    match formOf slot with
    | .list => .arr js
    | .expandedDict => .obj (ks.zip js)
    | .compactDict => .obj (ks.zip (js.map (dropKey pkn)))
    | .simpleDict => .obj (ks.zip (js.map (otherValue pkn)))
/-- The members of an object. -/
def trJA (mD : Instance) (c : String) : List (String × Instance) → List (String × Json)
  | [] => []
  | (s, v) :: r => (s, trJ mD (attrOf mD c s) v) :: trJA mD c r
/-- The members of a collection (each a single value of the slot). -/
def trJL (mD : Instance) (slot : Instance) : List Instance → List Json
  | [] => []
  | x :: xs => trJ mD (put slot "multivalued" (Bo false)) x :: trJL mD slot xs
end

/-! ## Mapping from JSON -/

/-- The atomic instance for a JSON scalar and target element `r`: a type gives `r^v`, an enum
`r[v]`, a class a reference `r&v`. -/
def atomInst (mD : Instance) (r : String) (v : AtomicValue) : Instance :=
  if memS r (namesIn mD "enums") then .enum r v
  else if memS r (namesIn mD "classes") then .ref r v
  else .typ r v

/-- The range of a slot. -/
def rangeOf (slot : Instance) : String := (strOf (get slot "range")).getD ""

/-- The deepening procedure: if the target class has a derived attribute `st` with
`designates_type`, the object's value for it selects the class: by the class's URI or CURIE
for range `uriorcurie`, by URI for a type whose uri is `xsd:anyURI`, else by name. -/
def deepen (env : Env) (mD : Instance) (r : String) (kvs : List (String × Json)) : String :=
  let attrs := L (get (index mD "classes" r) "attributes")
  match attrs.find? (fun a => boolOf (get a "designates_type")) with
  | none => r
  | some st =>
    match kvs.lookup ((nameOf st).getD "") with
    | some (.str x) =>
      let rng := rangeOf st
      let cu (d : String) := (strOf (get (index mD "classes" d) "class_uri")).getD d
      let found := if rng == "uriorcurie" then
          (namesIn mD "classes").find? (fun d => toCurie env mD (cu d) == x || toUri env mD (cu d) == x)
        else if strOf (get (index mD "types" rng) "uri") == some "xsd:anyURI" then
          (namesIn mD "classes").find? (fun d => toUri env mD (cu d) == x)
        else if memS x (namesIn mD "classes") then some x else none
      found.getD r
    | _ => r

/-- Entries of a dictionary-form collection of class `r`, already read: an object entry is a
compact or expanded entry (the key is added as the primary-key value if absent); a scalar
entry is a simple entry (the key and the one other attribute). -/
def dictEntries (mD : Instance) (r : String) (es : List (String × Instance)) : List Instance :=
  let pkn := (pk mD r).getD ""
  let other := ((applicableSlots mD r).filter (· != pkn)).headD ""
  es.map fun (k, v) =>
    let keyI := atomInst mD (rangeOf (attrOf mD r pkn)) (.str k)
    match v with
    | .obj c as => .obj c (if (Instance.lookupA pkn as).isSome then as else (pkn, keyI) :: as)
    | _ => .obj r [(pkn, keyI), (other, v)]

mutual
/-- **tr**<sup>-1</sup><sub>J</sub>(*obj*, *target*), the target being the range of `slot`. For a
class target an object is deepened and each member read with the derived attribute's range
(`null` members are dropped: an assignment to `None` equals its absence); a multivalued
class-valued slot given as a JSON object is read as a dictionary (SimpleDict, CompactDict
or ExpandedDict, the normalizations a parser MUST implement), see `dictEntries`. -/
def fromJ (env : Env) (mD : Instance) (slot : Instance) : Json → Instance
  | .null => .none
  | .bool b => atomInst mD (rangeOf slot) (.bool b)
  | .num n => atomInst mD (rangeOf slot) (.num n)
  | .str s => atomInst mD (rangeOf slot) (.str s)
  | .arr xs => .coll (fromJL env mD slot xs)
  | .obj kvs =>
    let r := rangeOf slot
    if boolOf (get slot "multivalued") then
      let pkn := (pk mD r).getD ""
      let other := ((applicableSlots mD r).filter (· != pkn)).headD ""
      .coll (dictEntries mD r (fromJA env mD (fun _ v => match v with
        | .obj _ => .obj "SlotDefinition" [("range", S r)]
        | _ => attrOf mD r other) kvs))
    else
      let c := deepen env mD r kvs
      .obj c (fromJA env mD (fun k _ => attrOf mD c k) kvs)
/-- Members of an array. -/
def fromJL (env : Env) (mD : Instance) (slot : Instance) : List Json → List Instance
  | [] => []
  | x :: xs => fromJ env mD (put slot "multivalued" (Bo false)) x :: fromJL env mD slot xs
/-- Members of an object, each read with the slot `sl k v` (`null` members dropped). -/
def fromJA (env : Env) (mD : Instance) (sl : String → Json → Instance) :
    List (String × Json) → List (String × Instance)
  | [] => []
  | (k, v) :: r =>
    match v with
    | .null => fromJA env mD sl r
    | _ => (k, fromJ env mD (sl k v) v) :: fromJA env mD sl r
end

/-- Parse a JSON value with a target element. -/
def parseJson (env : Env) (mD : Instance) (target : String) (j : Json) : Instance :=
  fromJ env mD (.obj "SlotDefinition" [("range", S target)]) j

/-- Serialize a root instance. -/
def toJson (mD : Instance) (target : String) (i : Instance) : Json :=
  trJ mD (.obj "SlotDefinition" [("range", S target)]) i

/-! ### Checks -/

/-- The derived schema of `personSchema`. -/
def personD : Instance := derived exEnv personSchema

/-- The JSON of the Combined Example (`address=None` gives `null`). -/
theorem combined_json :
    (toJson personD "Person" combinedExample).beq (.obj [
      ("id", .str "SSN:123"), ("name", .str "Alex"), ("aliases", .arr [.str "Alexandra"]),
      ("address", .null), ("phone", .str "+1 800 555 0100"),
      ("height", .obj [("value", .num ⟨.decimal, 1702, -1⟩), ("unit", .str "cm")]),
      ("relationships", .arr [.obj [("type", .str "SIBLING_OF"), ("related_to", .str "SSN:456")]])])
    = true := by decide +kernel

/-- "Mapping to JSON is potentially lossy, as the definition names are not preserved", but
with the schema they are recovered: reading the JSON of the Combined Example back gives an
instance identical to it. -/
theorem combined_json_roundtrip :
    Instance.ident (parseJson exEnv personD "Person" (toJson personD "Person" combinedExample))
      combinedExample = true := by decide +kernel

/-- A container schema for the collection forms: `Container.persons` holds `Person`s keyed by
`id`, inlined as a dictionary. -/
def formSchema (extra : List (String × Instance)) : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "http://example.org/f"), ("name", S "f"), ("default_prefix", S "ex"),
    ("prefixes", .coll [pfx "ex" "http://example.org/"]), ("types", get typesSchema "types"),
    ("slots", .coll [slt "id" [("range", S "string"), ("identifier", Bo true)],
      slt "name" [("range", S "string")],
      slt "persons" ([("range", S "Person"), ("multivalued", Bo true), ("inlined", Bo true)] ++ extra)]),
    ("classes", .coll [cls "Person" [("slots", .coll [S "id", S "name"])],
      cls "Container" [("slots", .coll [S "persons"])]])]

/-- A container with two persons. -/
def containerEx : Instance :=
  .obj "Container" [("persons", .coll [
    .obj "Person" [("id", .typ "string" (sv "P1")), ("name", .typ "string" (sv "Alex"))],
    .obj "Person" [("id", .typ "string" (sv "P2")), ("name", .typ "string" (sv "Sam"))]])]

/-- The forms selected by the slot: CompactDict by default, SimpleDict, ExpandedDict, List. -/
theorem form_json :
    (toJson (derived exEnv (formSchema [])) "Container" containerEx).beq
      (.obj [("persons", .obj [("P1", .obj [("name", .str "Alex")]), ("P2", .obj [("name", .str "Sam")])])]) ∧
    (toJson (derived exEnv (formSchema [("inlined_as_simple_dict", Bo true)])) "Container" containerEx).beq
      (.obj [("persons", .obj [("P1", .str "Alex"), ("P2", .str "Sam")])]) ∧
    (toJson (derived exEnv (formSchema [("inlined_as_expanded_dict", Bo true)])) "Container" containerEx).beq
      (.obj [("persons", .obj [("P1", .obj [("id", .str "P1"), ("name", .str "Alex")]),
                               ("P2", .obj [("id", .str "P2"), ("name", .str "Sam")])])]) ∧
    (toJson (derived exEnv (formSchema [("inlined_as_list", Bo true)])) "Container" containerEx).beq
      (.obj [("persons", .arr [.obj [("id", .str "P1"), ("name", .str "Alex")],
                               .obj [("id", .str "P2"), ("name", .str "Sam")]])]) = true := by
  decide +kernel

/-- Normalization: whatever form the collection is written in, the parser reads the same
instance (the Repair=False normalizations a parser MUST implement, and the List form). -/
theorem forms_normalize :
    let mD := derived exEnv (formSchema [])
    [Json.obj [("persons", .obj [("P1", .obj [("name", .str "Alex")]), ("P2", .obj [("name", .str "Sam")])])],
     .obj [("persons", .obj [("P1", .str "Alex"), ("P2", .str "Sam")])],
     .obj [("persons", .obj [("P1", .obj [("id", .str "P1"), ("name", .str "Alex")]),
                             ("P2", .obj [("id", .str "P2"), ("name", .str "Sam")])])],
     .obj [("persons", .arr [.obj [("id", .str "P1"), ("name", .str "Alex")],
                             .obj [("id", .str "P2"), ("name", .str "Sam")]])]].all
      (fun j => Instance.ident (parseJson exEnv mD "Container" j) containerEx) = true := by decide +kernel

/-- Deepening: with `type` designating the type (range `string`), `{"name": "acme", "type":
"Business"}` read with target `Organization` is a `Business`. -/
example : (match parseJson exEnv (derived exEnv orgSchema) "Organization"
    (.obj [("name", .str "acme"), ("type", .str "Business")]) with
    | .obj c _ => c
    | _ => "") = "Business" := by decide +kernel

/-! ## Translation to RDF -/

/-- RDF terms. -/
inductive Term
  | iri (s : String)
  | blank (n : Nat)
  | lit (lex : String) (dt : String)
deriving DecidableEq, Repr

/-- RDF triples. -/
structure Triple where
  s : Term
  p : Term
  o : Term
deriving DecidableEq, Repr

/-- `Literal(v, T)` = `"<v>"^^T.uri` (the type's uri, expanded). -/
def literalT (env : Env) (mD : Instance) (v : AtomicValue) (t : String) : Term :=
  .lit (atomText v) (toUri env mD ((strOf (get (index mD "types" t) "uri")).getD t))

/-- `Node(v)` = `URI(<v>)`. -/
def nodeT (env : Env) (mD : Instance) (v : String) : Term := .iri (toUri env mD v)

/-- `Pred(p)` = `URI(p.slot_uri)`. -/
def predT (env : Env) (mD : Instance) (p : Instance) : Term :=
  .iri (toUri env mD ((strOf (get p "slot_uri")).getD ((nameOf p).getD "")))

mutual
/-- **Tr**<sub>R</sub>: the values returned for an instance (none for `None`, all members for a
collection) and the triples generated, threading a counter for blank nodes. `Subj(i)` is
`URI(K(i))` when the class has a primary key, otherwise a fresh blank node. An enum value
without `meaning` gives `Literal(V, Type)`, whose `V` and `Type` the table leaves unbound; the
permissible value as an `xsd:string` literal is used (Observation 42). -/
def trR (env : Env) (mD : Instance) : Nat → Instance → List Term × List Triple × Nat
  | n, .none => ([], [], n)
  | n, .typ t v => ([literalT env mD v t], [], n)
  | n, .enum e pv =>
    let pvd := (L (get (index mD "enums" e) "permissible_values")).find?
      (fun p => strOf (get p "text") == some (atomText pv))
    match pvd.bind (fun p => strOf (get p "meaning")) with
    | some mng => ([nodeT env mD mng], [], n)
    | none => ([.lit (atomText pv) (toUri env mD "xsd:string")], [], n)
  | n, .ref _ v => ([nodeT env mD (atomText v)], [], n)
  | n, .obj c as =>
    let (subj, n) := match keyOf mD (.obj c as) with
      | some k => (nodeT env mD k, n)
      | none => (Term.blank n, n + 1)
    let (ts, n) := trRA env mD c subj n as
    ([subj], ts, n)
  | n, .coll xs => trRL env mD n xs
/-- Triples `<Subj(i) Pred(si) o>` for every `o` in `L(tr(vi))`, plus the triples of the values. -/
def trRA (env : Env) (mD : Instance) (c : String) (subj : Term) :
    Nat → List (String × Instance) → List Triple × Nat
  | n, [] => ([], n)
  | n, (s, v) :: r =>
    let (os, ts, n) := trR env mD n v
    let p := predT env mD (attrOf mD c s)
    let (ts', n) := trRA env mD c subj n r
    (os.map (fun o => ⟨subj, p, o⟩) ++ ts ++ ts', n)
/-- The members of a collection. -/
def trRL (env : Env) (mD : Instance) : Nat → List Instance → List Term × List Triple × Nat
  | n, [] => ([], [], n)
  | n, x :: xs =>
    let (os, ts, n) := trR env mD n x
    let (os', ts', n) := trRL env mD n xs
    (os ++ os', ts ++ ts', n)
end

/-- The triples of a root instance. -/
def toTriples (env : Env) (mD : Instance) (i : Instance) : List Triple := (trR env mD 0 i).2.1

/-- The direct translation of the Combined Example: ten triples (six for the person, the
`None` address giving none, two for the measurement, two for the relationship), with
`Person&"SSN:456"` as a node and the person's name as an `xsd:string` literal. -/
theorem combined_rdf :
    (toTriples exEnv personD combinedExample).length = 10 ∧
    (toTriples exEnv personD combinedExample).contains
      ⟨.iri "SSN:123", .iri "http://example.org/name",
       .lit "Alex" "http://www.w3.org/2001/XMLSchema#string"⟩ = true ∧
    (toTriples exEnv personD combinedExample).contains
      ⟨.blank 1, .iri "http://example.org/related_to", .iri "SSN:456"⟩ = true := by
  decide +kernel

/-! ## JSON-LD -/

/-- A JSON-LD context entry: a prefix (`@id`, `@prefix=true`) or a term (`@id`, `@type`). -/
inductive CtxVal
  | prefix (iri : String)
  | term (id : Option String) (type : Option String)
deriving DecidableEq, Repr

/-- The entry of a slot: `@type=<s.type.uri>` (the range type's uri, when the range is a type)
and `@id=URI(<s.slot_uri>)`. The rows for inlined slots give the same `@id` as the general
row (Observation 43). -/
def slotCtx (env : Env) (mD : Instance) (s : Instance) : String × CtxVal :=
  let r := rangeOf s
  let ty := if memS r (namesIn mD "types") then
      (strOf (get (index mD "types" r) "uri")).map (toUri env mD) else none
  ((nameOf s).getD "", .term (some (toUri env mD ((strOf (get s "slot_uri")).getD ""))) ty)

/-- The context of a derived schema, by walking it with the table: prefixes, slots, classes
(`@id=URI(<c.class_uri>)`; the table writes `s.class_uri`), class attributes. -/
def contextOf (env : Env) (mD : Instance) : List (String × CtxVal) :=
  (prefixMap mD).map (fun (p, r) => (p, .prefix r)) ++
  (L (get mD "slots")).map (slotCtx env mD) ++
  (L (get mD "classes")).map (fun c => ((nameOf c).getD "",
    .term (some (toUri env mD ((strOf (get c "class_uri")).getD ""))) none)) ++
  (L (get mD "classes")).flatMap (fun c => (L (get c "attributes")).map (slotCtx env mD))

/-- The context as JSON. -/
def ctxJson (ctx : List (String × CtxVal)) : Json :=
  .obj (ctx.map fun (k, v) => (k, match v with
    | .prefix r => .obj [("@id", .str r), ("@prefix", .bool true)]
    | .term i t => .obj ((i.map (fun x => [("@id", .str x)])).getD [] ++
                         (t.map (fun x => [("@type", .str x)])).getD [])))

/-- The JSON-LD document: the JSON mapping with a `@context` member inserted into the top-level
object. -/
def toJsonLd (env : Env) (mD : Instance) (target : String) (i : Instance) : Json :=
  match toJson mD target i with
  | .obj kvs => .obj (("@context", ctxJson (contextOf env mD)) :: kvs)
  | j => j

/-- The context entry of `name` in `personSchema`. -/
example : (contextOf exEnv personD).lookup "name" = some (.term (some "http://example.org/name")
    (some "http://www.w3.org/2001/XMLSchema#string")) := by decide +kernel

/-- The context entry of a prefix. -/
example : (contextOf exEnv personD).lookup "ex" = some (.prefix "http://example.org/") := by
  decide +kernel

/-! ## Mapping to typed objects -/

/-- Typed objects: like JSON, each node with an element name. -/
inductive TObj
  | null
  | prim (t : String) (v : AtomicValue)
  | enumV (e : String) (v : AtomicValue)
  | ref (refName : String) (v : AtomicValue)
  | obj (c : String) (as : List (String × TObj))
  | coll (xs : List TObj)
deriving Repr, Inhabited

/-- `REF(c)`: the class name concatenated with the name of `PK(c)`, CamelCase. -/
def refName (mD : Instance) (c : String) : String :=
  c ++ safeCamelDefault ((pk mD c).getD "")

mutual
/-- **tr**<sub>O</sub>: `None` gives `null`; `T^v` gives `T(v)`; `E[pv]` gives `E(pv)`;
`C&v` gives `REF(C)(v)`; a class instance gives `C(s1=trO(v1), ...)`; collections are kept as
lists (the JSON forms are not repeated here). -/
def trO (mD : Instance) : Instance → TObj
  | .none => .null
  | .typ t v => .prim t v
  | .enum e v => .enumV e v
  | .ref c v => .ref (refName mD c) v
  | .obj c as => .obj c (trOA mD as)
  | .coll xs => .coll (trOL mD xs)
/-- Members of an object. -/
def trOA (mD : Instance) : List (String × Instance) → List (String × TObj)
  | [] => []
  | (s, v) :: r => (s, trO mD v) :: trOA mD r
/-- Members of a collection. -/
def trOL (mD : Instance) : List Instance → List TObj
  | [] => []
  | x :: xs => trO mD x :: trOL mD xs
end

/-- "if the class `Person` has an attribute `id` marked `identifier=True` then `REF(Person)`
returns `PersonId`". -/
theorem ref_person : refName personD "Person" = "PersonId" := by decide +kernel

end Owl2Verify.SemWeb.Full.LinkMl
