import Owl2Verify.SemWeb.Full.LinkMl.Functions
/-!
  Owl2Verify.SemWeb.Full.LinkMl.Derivation

  LinkML specification, Part 4 (Derived Schemas), sections "Derivation Rules" and
  "Structural Conformance Rules", and the informative example (`person.yaml`, `core.yaml`).
  `deriveSchema` runs the rules in document order: unique ids, schema metadata, combination
  of the import closure, derived attributes, derived class and slot URIs, patterns from
  structured patterns. ("Rule: Derived Permissible Values" is "TODO" in the specification.)
-/

namespace Owl2Verify.SemWeb.Full.LinkMl

/-! ## Rule: Ensure Metamodel ids are unique -/

/-- The rule's formula as written: "not exists m' in **I**(*m*) and m' in **I**(*m*) and
m'.id == m'.id". -/
def uniqueIdsLiteral (closure : List Instance) : Prop :=
  ¬ ∃ m', m' ∈ closure ∧ m' ∈ closure ∧ get m' "id" = get m' "id"

/-- As written the formula compares a schema with itself, so it fails for every schema: the
imports closure is reflexive and never empty (Observation 18). -/
theorem uniqueIdsLiteral_unsatisfiable (cl : List Instance) (h : cl ≠ []) :
    ¬ uniqueIdsLiteral cl := by
  intro hu
  match cl, h with
  | m' :: _, _ => exact hu ⟨m', List.mem_cons_self, List.mem_cons_self, rfl⟩

/-- The rule as intended: the schemas of **I**(*m*), retrieved from distinct locations, have
distinct `id`s. -/
def uniqueIds (cl : List (String × Instance)) : Bool :=
  nodupS (cl.map fun (_, s) => (strOf (get s "id")).getD "")

/-! ## Rule: Populate Schema Metadata -/

/-- Map a function over the members of `m.<coll>`. -/
def mapColl (m : Instance) (coll : String) (f : Instance → Instance) : Instance :=
  match get m coll with
  | .none => m
  | v => put m coll (.coll ((L v).map f))

/-- For each element `e` of `m'`, set `e.from_schema` to `m'` (its `id`, the metaslot's range
being `xsd:anyURI`); if `m'.default_range` is not set, set it to `string`. -/
def populateMetadata (m' : Instance) : Instance :=
  let sid := get m' "id"
  let m' := ["classes", "slots", "enums", "types"].foldl
    (fun m c => mapColl m c (fun e => put e "from_schema" sid)) m'
  if isNone (get m' "default_range") then put m' "default_range" (S "string") else m'

/-! ## Rule: Combine Import Closure -/

/-- **Aggregate**(**CombineSchemas**, **I**(*m*)): a left fold, starting with the root. -/
def aggregate : List Instance → Except String Instance
  | [] => .error "empty imports closure"
  | m :: ms => ms.foldlM combineSchemas m

/-- `combineSchemas` keeps only the five element lists, so the derived schema loses `id`,
`name`, `prefixes`, `default_prefix`, `default_range` and `settings`, which later rules need
(Observation 20). Unless tag `combineSchemas` is set, they are restored: the root's `id`, `name`,
`default_prefix`, `default_range`, and the prefixes and settings of all schemas of the
closure. -/
def restoreMetadata (env : Env) (root : Instance) (cl : List Instance) (md : Instance) :
    Instance :=
  if env.lit "combineSchemas" then md else
  let md := ["id", "name", "default_prefix", "default_range"].foldl
    (fun md k => if isNone (get root k) then md else put md k (get root k)) md
  let md := put md "prefixes" (.coll (cl.flatMap fun s => L (get s "prefixes")))
  put md "settings" (.coll (cl.flatMap fun s => L (get s "settings")))

/-! ## Rule: Derived Attributes -/

/-- "for c in m.classes: for s in ApplicableSlots(c): c.attributes[s] = DerivedSlot(m,s,c)". -/
def deriveAttributes (env : Env) (m : Instance) : Instance :=
  mapColl m "classes" fun c =>
    let cn := (nameOf c).getD ""
    put c "attributes" (.coll ((applicableSlots m cn).map fun s => derivedSlot env m s cn))

/-! ## Rule: Derived Class and Slot URIs -/

/-- "if a class_uri or slot_uri is not specified, then this is derived using the rules
specified for Element URIs". As written (tag `deriveUris`) only missing values are filled, with the
CURIE of the model URI; the rule's example instead shows every value expanded to a full URI
(`A.class_uri` = `http://example.org/bar/A` although `bar:A` was asserted), which is the
reading used otherwise (Observation 21). Class attributes are slots and are treated alike. -/
def deriveUris (env : Env) (m : Instance) : Instance :=
  let fix (k : ElemKind) (e : Instance) : Instance :=
    if env.lit "deriveUris" then
      (if isNone (get e k.uriSlot) then put e k.uriSlot (S (elementUri env m k e)) else e)
    else put e k.uriSlot (S (toUri env m (elementUri env m k e)))
  mapColl (mapColl m "classes" (fun c => mapColl (fix .classDef c) "attributes" (fix .slotDef)))
    "slots" (fix .slotDef)

/-! ## Rule: Generation of patterns from structured patterns -/

/-- Split at the first `}`. -/
def splitBrace : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => if c == '}' then some ([], cs) else
      match splitBrace cs with
      | some (a, b) => some (c :: a, b)
      | none => none

/-- Interpolation: every `{VAR}` is replaced by the value of `VAR`; an unknown `VAR` is left as
written (the text does not say). -/
def interpolate (lk : String → Option String) : Nat → List Char → List Char
  | 0, cs => cs
  | _ + 1, [] => []
  | n + 1, '{' :: cs => match splitBrace cs with
    | some (v, rest) =>
        (match lk (String.ofList v) with
         | some x => x.toList
         | none => '{' :: v ++ ['}']) ++ interpolate lk n rest
    | none => '{' :: interpolate lk n cs
  | n + 1, c :: cs => c :: interpolate lk n cs

/-- The settings of a schema, `m.settings[VAR]`. -/
def settingOf (m : Instance) (k : String) : Option String :=
  ((L (get m "settings")).find? (fun st => strOf (get st "setting_key") == some k)).bind
    fun st => strOf (get st "setting_value")

/-- The pattern generated from a structured pattern `p`: `p.syntax` (the text says
`s.syntax`, Observation 25), interpolated from `m.settings` if `p.interpolated`, anchored with
`^`...`$` unless `p.partial_match`. -/
def patternOf (m : Instance) (p : Instance) : Option String :=
  (strOf (get p "syntax")).map fun syn =>
    let x := if boolOf (get p "interpolated") then
        String.ofList (interpolate (settingOf m) (syn.length + 1) syn.toList) else syn
    if boolOf (get p "partial_match") then x else "^" ++ x ++ "$"

/-- Apply the rule to one slot. -/
def slotPattern (m : Instance) (s : Instance) : Instance :=
  match get s "structured_pattern" with
  | .none => s
  | p => match patternOf m p with
    | some x => put s "pattern" (S x)
    | none => s

/-- Apply the rule to every top-level slot and every class attribute. -/
def derivePatterns (m : Instance) : Instance :=
  mapColl (mapColl m "slots" (slotPattern m)) "classes" fun c =>
    mapColl c "attributes" (slotPattern m)

/-- Example (constructed from the rule's text): `{float} {unit}` with settings `float` and
`unit`, interpolated, not partial. -/
example : patternOf (.obj "SchemaDefinition" [("settings", .coll [
      .obj "Setting" [("setting_key", S "float"), ("setting_value", S "\\d+\\.\\d+")],
      .obj "Setting" [("setting_key", S "unit"), ("setting_value", S "(cm|mm)")]])])
    (.obj "PatternExpression" [("syntax", S "{float} {unit}"), ("interpolated", Bo true)]) =
  some "^\\d+\\.\\d+ (cm|mm)$" := by decide +kernel

/-! ## The derivation procedure -/

/-- The derived schema *m*<sup>D</sup>: the rules of Part 4 in document order; `fuel` bounds the
rounds of the imports closure. -/
def deriveSchema (env : Env) (fuel : Nat) (m : Instance) : Except String Instance := do
  let cl := importClosureL env fuel m
  if !uniqueIds cl then throw "schema ids are not unique"
  let schemas := cl.map fun (_, s) => populateMetadata s
  let md ← aggregate schemas
  let md := restoreMetadata env (populateMetadata m) schemas md
  let md := deriveAttributes env md
  let md := deriveUris env md
  return derivePatterns md

/-! ## Structural conformance rules -/

/-- All element names of a schema with their kinds. -/
def allNames (m : Instance) : List (DefKind × String) :=
  (namesIn m "classes").map (.classDef, ·) ++ (namesIn m "slots").map (.slotDef, ·) ++
  (namesIn m "types").map (.typeDef, ·) ++ (namesIn m "enums").map (.enumDef, ·)

/-- Names occurring more than once among all elements ("must have a unique name ... not
shared by any other class or element"; also Part 2 "Names MUST NOT be shared across
definition types"). -/
def duplicateNames (m : Instance) : List String :=
  let ns := (allNames m).map Prod.snd
  ns.filter (fun n => (ns.filter (· == n)).length > 1)

/-- Can a name be resolved within the schema (the builtin `Any` included)? -/
def resolvable (m : Instance) (n : String) : Bool :=
  n == "Any" || memS n ((allNames m).map Prod.snd)

/-- Rule "Each referenced entity must be present": names referenced from classes (`is_a`,
`mixins`, `slots`), slots (`is_a`, `mixins`, `range`, `domain`), types (`typeof`) and enums
(`inherits`) that cannot be resolved. -/
def unresolvedRefs (m : Instance) : List String :=
  let fromE (coll : String) (ks : List String) : List String :=
    (L (get m coll)).flatMap fun e => ks.flatMap fun k => strsOf (get e k)
  let refs := fromE "classes" ["is_a", "mixins", "slots"] ++
    fromE "slots" ["is_a", "mixins", "range", "domain"] ++ fromE "types" ["typeof"] ++
    fromE "enums" ["inherits"]
  refs.filter fun n => !resolvable m n

/-- Is the value single (not a collection)? -/
def single (v : Instance) : Bool :=
  match v with
  | .coll _ => false
  | _ => true

/-- A conformance finding: an error (MUST) or a warning (SHOULD), with a message. -/
structure Finding where
  isError : Bool
  msg : String
deriving Repr, DecidableEq

/-- "ClassDefinition Structural Conformance Rules" for one class: a ClassDefinition; slots
referring to `m.slots`; exactly one `class_uri`, a string; `is_a` a single reference;
"for any direct `is_a` parent `p` of `c`, if `p.mixin` is True, then `c.mixin` SHOULD be True". -/
def classFindings (m : Instance) (c : Instance) : List Finding :=
  let n := (nameOf c).getD ""
  (match c with
   | .obj "ClassDefinition" _ => []
   | _ => [⟨true, n ++ ": not a ClassDefinition"⟩]) ++
  ((strsOf (get c "slots")).filter (fun s => !memS s (namesIn m "slots"))).map
    (fun s => ⟨true, n ++ ": slot " ++ s ++ " not in m.slots"⟩) ++
  (if (strOf (get c "class_uri")).isSome then [] else [⟨true, n ++ ": no class_uri"⟩]) ++
  (if single (get c "is_a") then [] else [⟨true, n ++ ": is_a not single"⟩]) ++
  ((strsOf (get c "is_a")).filter (fun p => boolOf (get (index m "classes" p) "mixin") &&
      !boolOf (get c "mixin"))).map (fun p => ⟨false, n ++ ": is_a mixin " ++ p ++ " but not a mixin"⟩)

/-- "SlotDefinition Structural Conformance Rules" for one slot: a SlotDefinition; range
specified; exactly one `slot_uri`; `is_a` single; the mixin SHOULD rule. -/
def slotFindings (m : Instance) (s : Instance) : List Finding :=
  let n := (nameOf s).getD ""
  (match s with
   | .obj "SlotDefinition" _ => []
   | _ => [⟨true, n ++ ": not a SlotDefinition"⟩]) ++
  (if (strOf (get s "range")).isSome then [] else [⟨true, n ++ ": no range"⟩]) ++
  (if (strOf (get s "slot_uri")).isSome then [] else [⟨true, n ++ ": no slot_uri"⟩]) ++
  (if single (get s "is_a") then [] else [⟨true, n ++ ": is_a not single"⟩]) ++
  ((strsOf (get s "is_a")).filter (fun p => boolOf (get (index m "slots" p) "mixin") &&
      !boolOf (get s "mixin"))).map (fun p => ⟨false, n ++ ": is_a mixin " ++ p ++ " but not a mixin"⟩)

/-- An XSD datatype URI or CURIE. -/
def isXsd (u : String) : Bool :=
  (dropPre "xsd:".toList u.toList).isSome ||
  (dropPre "http://www.w3.org/2001/XMLSchema#".toList u.toList).isSome

/-- "TypeDefinition Structural Conformance Rules": a TypeDefinition; "`t` must have a mapping
to an xsd type provided via `t.uri`". -/
def typeFindings (t : Instance) : List Finding :=
  let n := (nameOf t).getD ""
  (match t with
   | .obj "TypeDefinition" _ => []
   | _ => [⟨true, n ++ ": not a TypeDefinition"⟩]) ++
  (match strOf (get t "uri") with
   | some u => if isXsd u then [] else [⟨true, n ++ ": uri " ++ u ++ " is not an xsd type"⟩]
   | none => [⟨true, n ++ ": no uri"⟩])

/-- "EnumDefinition Structural Conformance Rules": an EnumDefinition whose
`permissible_values` are PermissibleValue instances. -/
def enumFindings (e : Instance) : List Finding :=
  let n := (nameOf e).getD ""
  (match e with
   | .obj "EnumDefinition" _ => []
   | _ => [⟨true, n ++ ": not an EnumDefinition"⟩]) ++
  ((L (get e "permissible_values")).filter (fun pv => match pv with
      | .obj "PermissibleValue" _ => false
      | _ => true)).map (fun _ => ⟨true, n ++ ": permissible value is not a PermissibleValue"⟩)

/-- All structural conformance findings of a derived schema. The ClassDefinitionReference
rules range over `class_references`, which no schema or rule provides; they are vacuous here
(Observation 27). -/
def conformanceFindings (m : Instance) : List Finding :=
  (duplicateNames m).map (fun n => ⟨true, "duplicate name " ++ n⟩) ++
  (unresolvedRefs m).map (fun n => ⟨true, "unresolved reference " ++ n⟩) ++
  (L (get m "classes")).flatMap (classFindings m) ++
  (L (get m "slots")).flatMap (slotFindings m) ++
  (L (get m "types")).flatMap typeFindings ++
  (L (get m "enums")).flatMap enumFindings

/-- Two default types of `types.yaml` are not mapped to an XSD type, so the TypeDefinition
rule rejects the default type schema itself; so does `date_or_datetime` (Observation 15). -/
theorem default_types_not_all_xsd :
    (L (get typesSchema "types")).flatMap typeFindings =
      [⟨true, "date_or_datetime: uri linkml:DateOrDatetime is not an xsd type"⟩,
       ⟨true, "objectidentifier: uri shex:iri is not an xsd type"⟩,
       ⟨true, "nodeidentifier: uri shex:nonLiteral is not an xsd type"⟩] := by decide +kernel

/-! ## The informative example of Part 4 -/

/-- A class definition with a name and further assignments. -/
def cls (n : String) (as : List (String × Instance)) : Instance :=
  .obj "ClassDefinition" (("name", S n) :: as)
/-- A slot definition with a name and further assignments. -/
def slt (n : String) (as : List (String × Instance)) : Instance :=
  .obj "SlotDefinition" (("name", S n) :: as)
/-- A prefix. -/
def pfx (p r : String) : Instance :=
  .obj "Prefix" [("prefix_prefix", S p), ("prefix_reference", S r)]

/-- `person.yaml` of the informative example (with the class's `is_a` as printed, or with a
replacement). -/
def personYamlWith (isA : String) : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "https://w3id.org/linkml/examples/person"), ("name", S "person"),
    ("prefixes", .coll [pfx "person" "https://w3id.org/linkml/examples/person",
                        pfx "linkml" "https://w3id.org/linkml/"]),
    ("default_prefix", S "person"),
    ("imports", .coll [S "linkml:types", S "core"]),
    ("classes", .coll [cls "Person" [("is_a", S isA), ("description", S "A person, living or dead"),
        ("slots", .coll [S "age_in_years", S "vital_status"])]]),
    ("slots", .coll [
        slt "age_in_years" [("description", S "The age of a person in years"),
          ("range", S "integer"), ("multivalued", Bo false)],
        slt "vital_status" [("description", S "The vital status of a person"),
          ("range", S "VitalStatusEnum")]]),
    ("enums", .coll [.obj "EnumDefinition" [("name", S "VitalStatusEnum"),
        ("description", S "The vital status of a person"),
        ("permissible_values", .coll [.obj "PermissibleValue" [("text", S "ALIVE")],
                                      .obj "PermissibleValue" [("text", S "DECEASED")]])]])]

/-- `person.yaml` as printed (`is_a: NameThing`). -/
def personYaml : Instance := personYamlWith "NameThing"

/-- `core.yaml` of the informative example. -/
def coreYaml : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "https://w3id.org/linkml/examples/core"), ("name", S "person-core"),
    ("prefixes", .coll [pfx "person" "https://w3id.org/linkml/examples/person",
                        pfx "linkml" "https://w3id.org/linkml/"]),
    ("default_prefix", S "person"),
    ("imports", .coll [S "linkml:types"]),
    ("classes", .coll [cls "NamedThing" [("attributes", .coll [
        slt "id" [("range", S "string"), ("identifier", Bo true)],
        slt "name" [("range", S "string")]])]])]

/-- The local folder of the example and the type schema: a loader. -/
def exampleLoader (loc : String) : Option Instance :=
  if loc == "core.yaml" then some coreYaml
  else if loc == "https://w3id.org/linkml/types" then some typesSchema
  else none

/-- Parameters for the example (intended readings). -/
def exEnv : Env := { envDefault with loader := exampleLoader }

/-- The same, reading the text literally. -/
def exEnvLit : Env := { exEnv with literal := ["uri", "deriveUris"] }

/-- The derived schema of the example, or a dummy on error. -/
def derived (env : Env) (m : Instance) : Instance :=
  match deriveSchema env 4 m with
  | .ok md => md
  | .error _ => .none

/-- The imports closure of `person.yaml`: the root, `linkml:types` (expanded to
`https://w3id.org/linkml/types`) and `core.yaml`. -/
theorem example_imports :
    (importClosureL exEnv 4 personYaml).map Prod.fst =
      ["", "https://w3id.org/linkml/types", "core.yaml"] := by decide +kernel

/-- Read literally, `linkml:types` counts as a URL (it is a valid absolute URI) and is never
expanded, so the type schema cannot be found (Observation 16). -/
theorem example_imports_literal :
    memS "linkml:types" (unresolvedImports exEnvLit 4 personYaml) = true := by decide +kernel

/-- Applicable slots of `Person` in the derived schema: as printed, `is_a: NameThing` names a
class that does not exist (the class is `NamedThing`), so `id` and `name` are not inherited,
and the conformance rules report the unresolved reference (Observation 28). -/
theorem example_person_as_printed :
    applicableSlots (derived exEnv personYaml) "Person" = ["age_in_years", "vital_status"] ∧
    unresolvedRefs (derived exEnv personYaml) = ["NameThing"] := by decide +kernel

/-- With `is_a: NamedThing`, `Person` has the four slots and all references resolve. -/
theorem example_person_fixed :
    applicableSlots (derived exEnv (personYamlWith "NamedThing")) "Person" =
      ["age_in_years", "vital_status", "id", "name"] ∧
    unresolvedRefs (derived exEnv (personYamlWith "NamedThing")) = [] := by decide +kernel

/-- Derived attribute `age_in_years` of `Person`: range `integer`, single-valued, with
`from_schema` populated. -/
theorem example_derived_age :
    let a := member (get (index (derived exEnv (personYamlWith "NamedThing")) "classes" "Person")
      "attributes") "age_in_years"
    strOf (get a "range") = some "integer" ∧ boolOf (get a "multivalued") = false ∧
    strOf (get a "from_schema") = some "https://w3id.org/linkml/examples/person" := by
  decide +kernel

/-- `default_range` is populated with `string`. -/
example : strOf (get (derived exEnv personYaml) "default_range") = some "string" := by
  decide +kernel

/-- The class URI of `NamedThing`: the example's `person` prefix lacks a trailing `/`, so the
expanded URI runs the namespace and the name together (Observation 29). -/
theorem example_namedthing_uri :
    strOf (get (index (derived exEnv (personYamlWith "NamedThing")) "classes" "NamedThing")
      "class_uri") = some "https://w3id.org/linkml/examples/personNamedThing" := by decide +kernel

/-! ## The example of "Rule: Derived Class and Slot URIs" -/

/-- The schema of the example. -/
def uriExample : Instance :=
  .obj "SchemaDefinition" [
    ("id", S "http://example.org/x"), ("name", S "x"),
    ("prefixes", .coll [pfx "foo" "http://example.org/foo/", pfx "bar" "http://example.org/bar/"]),
    ("default_prefix", S "foo"),
    ("classes", .coll [cls "A" [("class_uri", S "bar:A")], cls "B" []])]

/-- `A.class_uri` = `http://example.org/bar/A`, `B.class_uri` = `http://example.org/foo/B`. -/
theorem uri_example :
    strOf (get (index (derived exEnv uriExample) "classes" "A") "class_uri") =
      some "http://example.org/bar/A" ∧
    strOf (get (index (derived exEnv uriExample) "classes" "B") "class_uri") =
      some "http://example.org/foo/B" := by decide +kernel

/-- Read literally, neither stated value is obtained (Observation 21). -/
theorem uri_example_literal :
    strOf (get (index (derived exEnvLit uriExample) "classes" "A") "class_uri") ≠
      some "http://example.org/bar/A" ∧
    strOf (get (index (derived exEnvLit uriExample) "classes" "B") "class_uri") ≠
      some "http://example.org/foo/B" := by decide +kernel

end Owl2Verify.SemWeb.Full.LinkMl
