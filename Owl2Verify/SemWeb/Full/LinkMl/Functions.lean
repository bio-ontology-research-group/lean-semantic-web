import Owl2Verify.SemWeb.Full.LinkMl.Metamodel
/-!
  Owl2Verify.SemWeb.Full.LinkMl.Functions

  LinkML specification, Part 4 (Derived Schemas), section "Functions": URI and CURIE functions,
  Resolve, lookup, closure, parents and ancestors, imports closure, element URIs, applicable
  slots, CombineSlots, CombineSchemas, DerivedSlot (with ApplySlotUsage and AddMissingValues)
  and the permissible-value calculation (PVs, ResolveQuery).

  What the specification delegates or leaves undefined is a field of `Env`: recognising an
  RFC 3987 URI, loading a schema from a location, the user's import map, `SafeCamel`,
  `SafeSnake`, `Safe`, `CombinePattern`, and the graph presentation of an external ontology.
  `Env.literal` (by tag) selects between the text as written and the evident intent where the two give
  different results (see the Observations of the coverage file); every such switch is
  documented where it is used.
-/

namespace Owl2Verify.SemWeb.Full.LinkMl

/-! ## Parameters -/

/-- Parameters of the derivation functions. -/
structure Env where
  /-- "a URI is a string that conforms to rfc3987" (delegated). -/
  isUri : String → Bool
  /-- "prefix := NCName" of the CURIE grammar: NCName of XML Namespaces (delegated). -/
  isNCNameP : String → Bool
  /-- "reference := irelative-ref" of the CURIE grammar: `irelative-ref` of RFC 3987
  (delegated). -/
  isIRelativeRef : String → Bool
  /-- Retrieve and parse the schema at a location (Part 4 "Resolve Functions" steps 1-2:
  file system, network and YAML parsing are delegated). -/
  loader : String → Option Instance
  /-- "a user-supplied *import map*". -/
  importMap : List (String × String) := []
  /-- `SafeCamel`, `SafeSnake`, `Safe` of the Element URI table (not defined in the text). -/
  safeCamel : String → String
  safeSnake : String → String
  safe : String → String
  /-- `CombinePattern` of the CombineSlots table (not defined in the text). -/
  combinePattern : String → String → String
  /-- The "graph presentation" of an external ontology: edges `(A, R, B)`. -/
  asGraph : String → List (String × String × String) := fun _ => []
  /-- The places where the text as written is followed rather than its evident intent, by
  tag: `uri`, `applySlotUsage`, `addMissingValues`, `combineSchemas`, `deriveUris`,
  `recommended`, `datatype`, `designatedType`, `collections`, `decimal`. Empty by default. -/
  literal : List String := []

/-- Is the reading tagged `tag` taken literally? -/
def Env.lit (env : Env) (tag : String) : Bool := memS tag env.literal

/-- All tags of `Env.literal`. -/
def allLiteralTags : List String := ["uri", "applySlotUsage", "addMissingValues",
  "combineSchemas", "deriveUris", "recommended", "datatype", "designatedType", "collections",
  "decimal"]

/-! ## Character helpers -/

/-- Split at the first `:`. -/
def splitColon : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => if c == ':' then some ([], cs) else
      match splitColon cs with
      | some (a, b) => some (c :: a, b)
      | none => none

/-- Simplified RFC 3986/3987 absolute-URI test: `scheme ":" rest` with
`scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. This is the default `Env.isUri`. -/
def absUriSimple (s : String) : Bool :=
  match splitColon s.toList with
  | some (c :: cs, _) =>
      (inRng c 0x41 0x5A || inRng c 0x61 0x7A) &&
      cs.all (fun d => inRng d 0x41 0x5A || inRng d 0x61 0x7A || isDigitC d || d == '+' ||
        d == '-' || d == '.')
  | _ => false

/-- XML Namespaces `NCName` (CURIE prefix), simplified to the SPARQL `PN_CHARS` classes:
first character a `PN_CHARS_BASE` letter or `_`, then `PN_CHARS` or `.`. -/
def isNCName : List Char → Bool
  | [] => false
  | c :: cs => (pnCharsBase c || c == '_') && cs.all (fun d => pnChars d || d == '.')

/-- Upper-case the first character (ASCII). -/
def capFirst : List Char → List Char
  | [] => []
  | c :: cs => (if inRng c 0x61 0x7A then Char.ofNat (c.toNat - 32) else c) :: cs

/-- Split at spaces and underscores. -/
def splitWords : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitWords cs with
    | [] => [[c]]
    | w :: ws => if c == ' ' || c == '_' then [] :: w :: ws else (c :: w) :: ws

/-- Default `SafeCamel`: capitalise each word and join (`job code` gives `JobCode`). -/
def safeCamelDefault (s : String) : String :=
  String.ofList ((splitWords s.toList).flatMap capFirst)

/-- Default `SafeSnake` and `Safe`: spaces become underscores. -/
def safeSnakeDefault (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == ' ' then '_' else c)

/-- The default parameters: simplified URI test, no loader. -/
def envDefault : Env where
  isUri := absUriSimple
  isNCNameP := fun s => isNCName s.toList
  isIRelativeRef := fun s => !s.toList.any Char.isWhitespace
  loader := fun _ => none
  safeCamel := safeCamelDefault
  safeSnake := safeSnakeDefault
  safe := safeSnakeDefault
  combinePattern := fun p1 p2 => "(?=" ++ p1 ++ ")(?=" ++ p2 ++ ")"

/-! ## URI and CURIE functions -/

/-- CURIE decomposition, `curie := [ [ prefix ] ':' ] reference`: `some (some p, r)` for
`p:r` with `p` an NCName, `some (some "", r)` for `:r`, `some (none, s)` without a prefix part. -/
def splitCurie (env : Env) (s : String) : Option String × String :=
  match splitColon s.toList with
  | some ([], r) => if env.isIRelativeRef (String.ofList r) then (some "", String.ofList r)
                    else (none, s)
  | some (p, r) => if env.isNCNameP (String.ofList p) && env.isIRelativeRef (String.ofList r)
                   then (some (String.ofList p), String.ofList r)
                   else (none, s)
  | none => (none, s)

/-- The prefix map of a schema: `prefix_prefix` to `prefix_reference`. -/
def prefixMap (m : Instance) : List (String × String) :=
  (L (get m "prefixes")).filterMap fun p =>
    match strOf (get p "prefix_prefix"), strOf (get p "prefix_reference") with
    | some a, some b => some (a, b)
    | _, _ => none

/-- Expansion: **URI**(`<prefix>:<reference>`) = `m.prefixes[prefix].prefix_reference` +
`<reference>`; the empty prefix uses `default_prefix` ("used for ':' identifiers"). -/
def expandCurie (env : Env) (m : Instance) (s : String) : Option String :=
  match splitCurie env s with
  | (some "", r) => (strOf (get m "default_prefix")).bind fun d =>
      ((prefixMap m).lookup d).map (· ++ r)
  | (some p, r) => ((prefixMap m).lookup p).map (· ++ r)
  | (none, _) => none

/-- **URI**(*s*, *v*): "if the input is already a URI, then return it; if the input is a CURIE,
then expand it". With tag `uri`, the URI test comes first, so a CURIE such as `bar:A`, which is
also a syntactically valid absolute URI, is returned unexpanded (Observation 16); otherwise a
CURIE whose prefix is declared is expanded first. Anything else is returned unchanged. -/
def toUri (env : Env) (m : Instance) (v : String) : String :=
  if env.lit "uri" then
    if env.isUri v then v else (expandCurie env m v).getD v
  else (expandCurie env m v).getD v

/-- A syntactic CURIE: has a colon and the part before it is empty or an NCName. -/
def isCurieSyntax (env : Env) (s : String) : Bool :=
  match splitCurie env s with
  | (some _, _) => true
  | (none, _) => false

/-- Contraction: among the prefixes whose reference starts the URI, the one leaving the
shortest reference ("The one with the shortest reference is chosen as the canonical"); ties go
to the first declared prefix. -/
def contract (m : Instance) (u : String) : Option String :=
  (prefixMap m).foldl (fun best (p, r) =>
    match dropPre r.toList u.toList with
    | some rest =>
        match best with
        | some (_, bl) => if rest.length < bl then some (p ++ ":" ++ String.ofList rest, rest.length)
                          else best
        | none => some (p ++ ":" ++ String.ofList rest, rest.length)
    | none => best) none |>.map Prod.fst

/-- **CURIE**(*s*, *v*): "if the input is already a CURIE, then return it; if the input is a
URI, then shorten it". With tag `uri` the CURIE test comes first, so `http://...`, which
matches the CURIE grammar (prefix `http`), is never contracted (Observation 16). -/
def toCurie (env : Env) (m : Instance) (v : String) : String :=
  if env.lit "uri" then
    if isCurieSyntax env v then v else (contract m v).getD v
  else (contract m v).getD v

/-! ## Resolve and lookup -/

/-- The schema collection a reference metaclass resolves into (Part 4 Resolve table). The
`<D>Reference` spellings used by the Part 3 examples are accepted as well. -/
def refColl (c : String) : Option String :=
  if c == "SlotDefinition" || c == "SlotDefinitionReference" then some "slots"
  else if c == "ClassDefinition" || c == "ClassDefinitionReference" then some "classes"
  else if c == "EnumDefinition" || c == "EnumDefinitionReference" then some "enums"
  else if c == "TypeDefinition" || c == "TypeDefinitionReference" then some "types"
  else none

/-- **Resolve** for element references: `SlotDefinition&V` gives `m.slots[V]`, and so on;
`None` if not found. A non-reference is returned unchanged. -/
def resolve (m : Instance) : Instance → Instance
  | .ref c (.str v) => match refColl c with
    | some coll => index m coll v
    | none => .ref c (.str v)
  | i => i

/-- Where a schema is retrieved from, Part 4 "rules for schema resolution", step 1. -/
inductive Location
  | mapped (s : String)
  | url (s : String)
  | curie (s : String)
  | file (s : String)
deriving DecidableEq, Repr

/-- The location string. -/
def Location.str : Location → String
  | .mapped s | .url s | .curie s | .file s => s

/-- Step 1: import map, then URL, then CURIE (expanded), otherwise a local file with a `.yaml`
suffix. With tag `uri`, a CURIE such as `linkml:types` is a URL by the URI test and never
expanded (Observation 16). -/
def locate (env : Env) (m : Instance) (v : String) : Location :=
  match env.importMap.lookup v with
  | some l => .mapped l
  | none =>
    if env.lit "uri" && env.isUri v then .url v else
    match expandCurie env m v with
    | some u => .curie u
    | none => if env.isUri v then .url v else .file (v ++ ".yaml")

/-- **Resolve**(`SchemaDefinition&V`): locate, then load (step 2). -/
def resolveSchema (env : Env) (m : Instance) (v : String) : Option Instance :=
  env.loader (locate env m v).str

/-- Part 4, "Lookup Functions": **i**.`slot`, resolving a reference first, and each member of a
collection of references. -/
def look (m : Instance) (i : Instance) (s : String) : Instance :=
  match i with
  | .ref _ _ => get (resolve m i) s
  | .coll xs => .coll (xs.map fun x => get (resolve m x) s)
  | _ => get i s

/-- Part 4 example table: `ClassDefinition&Person` resolves to the class named `Person`. -/
example : nameOf (resolve (.obj "SchemaDefinition"
    [("classes", .coll [.obj "ClassDefinition" [("name", S "Person")]])])
    (Rf "ClassDefinition" "Person")) = some "Person" := by decide +kernel

/-! ## Closure -/

/-- Union of string lists (no new duplicates). -/
def unionS (s t : List String) : List String := s ++ t.filter (fun x => !memS x s)

theorem mem_unionS {x : String} {s t : List String} (h : x ∈ unionS s t) : x ∈ s ∨ x ∈ t := by
  unfold unionS at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.mp h).1

/-- The closure, as an inductive definition: `C(e, f) = { f(e) } ∪ { f(e') | e' ∈ C(e, f) }`
(read as the least set containing the members of `f(e)` and closed under `f`). -/
inductive InClosure (f : String → List String) (e : String) : String → Prop
  | base {x : String} : x ∈ f e → InClosure f e x
  | step {x y : String} : InClosure f e y → x ∈ f y → InClosure f e x

/-- Iterate `S ↦ S ∪ f(S)`, `n` times. -/
def iterClosure (f : String → List String) : Nat → List String → List String
  | 0, s => s
  | n + 1, s => iterClosure f n (unionS s (s.flatMap f))

/-- **C**(*e*, *f*), computed with `fuel` rounds (a fixpoint is reached after at most as many
rounds as there are distinct elements; callers pass the number of schema elements plus 2). -/
def closure (f : String → List String) (fuel : Nat) (e : String) : List String :=
  iterClosure f fuel (f e)

/-- **C***(*e*, *f*) = **C**(*e*, *f*) ∪ { *e* } (with *e* first). -/
def rclosure (f : String → List String) (fuel : Nat) (e : String) : List String :=
  unionS [e] (closure f fuel e)

theorem iterClosure_sound (f : String → List String) (e : String) :
    ∀ (n : Nat) (s : List String), (∀ y ∈ s, InClosure f e y) →
      ∀ x ∈ iterClosure f n s, InClosure f e x := by
  intro n
  induction n with
  | zero => intro s hs x hx; exact hs x hx
  | succ n ih =>
    intro s hs x hx
    apply ih _ _ x hx
    intro y hy
    rcases mem_unionS hy with h | h
    · exact hs y h
    · rcases List.mem_flatMap.mp h with ⟨z, hz, hyz⟩
      exact InClosure.step (hs z hz) hyz

/-- The computed closure is sound for the inductive closure, for any fuel. -/
theorem closure_sound (f : String → List String) (fuel : Nat) (e x : String)
    (h : x ∈ closure f fuel e) : InClosure f e x :=
  iterClosure_sound f e fuel (f e) (fun _ hy => InClosure.base hy) x h

/-! ## Parents, ancestors, imports closure -/

/-- The collection an element name belongs to (classes, slots, enums, types). -/
def collOf (m : Instance) (n : String) : String :=
  if memS n (namesIn m "classes") then "classes"
  else if memS n (namesIn m "slots") then "slots"
  else if memS n (namesIn m "enums") then "enums"
  else "types"

/-- Number of elements of a schema, plus 2: the fuel used for closures. -/
def fuelOf (m : Instance) : Nat :=
  (namesIn m "classes").length + (namesIn m "slots").length + (namesIn m "enums").length +
  (namesIn m "types").length + 2

/-- **P**(*e*) = **L**(*e*.`is_a`) ∪ **L**(*e*.`mixins`) ∪ { `Any` }. -/
def parents (m : Instance) (n : String) : List String :=
  let e := index m (collOf m n) n
  unionS (unionS (strsOf (get e "is_a")) (strsOf (get e "mixins"))) ["Any"]

/-- **A**(*e*) = **C**(*e*, **P**). -/
def ancestors (m : Instance) (n : String) : List String := closure (parents m) (fuelOf m) n

/-- **A***(*e*) = **C***(*e*, **P**). -/
def rancestors (m : Instance) (n : String) : List String := rclosure (parents m) (fuelOf m) n

/-- The direct imports of a schema. -/
def importsOf (m : Instance) : List String := strsOf (get m "imports")

/-- One round of the imports closure: load every not yet visited import of every schema
reached so far (locations relative to the importing schema). -/
def importStep (env : Env) (acc : List (String × Instance)) : List (String × Instance) :=
  acc.foldl (fun acc (_, sch) =>
    (importsOf sch).foldl (fun acc v =>
      let loc := (locate env sch v).str
      if memS loc (acc.map Prod.fst) then acc else
      match env.loader loc with
      | some s => acc ++ [(loc, s)]
      | none => acc) acc) acc

/-- **I**(*s*) = **C***(*s*, *s*.imports), as (location, schema) pairs, the root first (with
location `""`), computed with `fuel` rounds. Imports that cannot be loaded are skipped and
reported by `unresolvedImports`. -/
def importClosureL (env : Env) (fuel : Nat) (root : Instance) : List (String × Instance) :=
  (List.range fuel).foldl (fun acc _ => importStep env acc) [("", root)]

/-- Imports that the loader cannot retrieve. -/
def unresolvedImports (env : Env) (fuel : Nat) (root : Instance) : List String :=
  (importClosureL env fuel root).flatMap fun (_, sch) =>
    (importsOf sch).filter fun v => (env.loader (locate env sch v).str).isNone

/-! ## Element URIs -/

/-- The element kinds of the Element URI table. -/
inductive ElemKind | classDef | slotDef | typeDef | enumDef
deriving DecidableEq, Repr

/-- The URI metaslot of each kind: `class_uri`, `slot_uri`, `uri` (as the table says; the
TypeDefinition metaslot table calls it `type_uri`, Observation 17), `enum_uri`. -/
def ElemKind.uriSlot : ElemKind → String
  | .classDef => "class_uri" | .slotDef => "slot_uri" | .typeDef => "uri" | .enumDef => "enum_uri"

/-- Model URI: `<m.default_prefix>:<SafeCamel(e.name)>` (`SafeSnake` for slots). -/
def modelUri (env : Env) (m : Instance) (k : ElemKind) (name : String) : String :=
  (strOf (get m "default_prefix")).getD "" ++ ":" ++
    (if k == .slotDef then env.safeSnake name else env.safeCamel name)

/-- Element URI: the URI metaslot if set, otherwise the model URI. -/
def elementUri (env : Env) (m : Instance) (k : ElemKind) (e : Instance) : String :=
  match strOf (get e k.uriSlot) with
  | some u => u
  | none => modelUri env m k ((nameOf e).getD "")

/-- Element URI of a permissible value: `e.meaning`, otherwise
`ModelURI(Enum) + "." + Safe(e.text)`. -/
def pvUri (env : Env) (m : Instance) (enumName : String) (pv : Instance) : String :=
  match strOf (get pv "meaning") with
  | some u => u
  | none => modelUri env m .enumDef enumName ++ "." ++ env.safe ((strOf (get pv "text")).getD "")

/-! ## Applicable slots -/

/-- **DirectSlots**(*c*) = **L**(c.`slots`) ∪ **L**(c.`attributes`) (attribute names). -/
def directSlots (m : Instance) (c : String) : List String :=
  let cd := index m "classes" c
  unionS (strsOf (get cd "slots")) ((L (get cd "attributes")).filterMap nameOf)

/-- **ApplicableSlots**(*c*) = ⋃ over *c'* ∈ **A***(*c*) of **DirectSlots**(*c'*). -/
def applicableSlots (m : Instance) (c : String) : List String :=
  (rancestors m c).foldl (fun acc c' => unionS acc (directSlots m c')) []

/-! ## CombineSlots -/

/-- Numeric value of an atomic instance. -/
def numOf : Instance → Option Num
  | .typ _ (.num n) => some n
  | _ => none

/-- Union of instance lists by `beq`. -/
def unionI (s t : List Instance) : List Instance :=
  s ++ t.filter (fun x => !s.any (Instance.beq · x))

/-- Intersection of string lists. -/
def interS (s t : List String) : List String := s.filter (memS · t)

/-- The range row of the CombineSlots table: **A***(*r1*) ∩ **A***(*r2*). The table gives a set,
but `range` holds one element; the most specific member of the set (one whose ancestors
include all members) is stored, else the set as a collection (Observation 22). -/
def rangeMeet (m : Instance) (v1 v2 : Instance) : Instance :=
  match strOf v1, strOf v2 with
  | some r1, some r2 =>
    let i := interS (rancestors m r1) (rancestors m r2)
    match i.find? (fun x => i.all (memS · (rancestors m x))) with
    | some x => S x
    | none => .coll (i.map S)
  | _, _ => v1

/-- `CombineSlotsMetaslots(ms, v1, v2)`, the table of Part 4 "Combine Slots", rows in order of
precedence. -/
def combineMeta (env : Env) (m : Instance) (ms : String) (v1 v2 : Instance) : Instance :=
  if Instance.beq v1 v2 then v1
  else if isNone v1 then v2
  else if isNone v2 then v1
  else if ms == "maximum_value" then
    (match numOf v1, numOf v2 with
     | some a, some b => if b.lt a then v2 else v1
     | _, _ => v1)
  else if ms == "minimum_value" then
    (match numOf v1, numOf v2 with
     | some a, some b => if a.lt b then v2 else v1
     | _, _ => v1)
  else if ms == "pattern" then
    (match strOf v1, strOf v2 with
     | some a, some b => S (env.combinePattern a b)
     | _, _ => v1)
  else if ms == "range" then rangeMeet m v1 v2
  else if metaslotMany ms then .coll (unionI (L v1) (L v2))
  else if metaslotBoolean ms then Bo (boolOf v1 || boolOf v2)
  else v1

/-- Assignment keys of an object. -/
def keysOf : Instance → List String
  | .obj _ as => as.map Prod.fst
  | _ => []

/-- `CombineSlots(s1, s2)`: a new SlotDefinition whose every metaslot is
`CombineSlotsMetaslots(ms, s1.ms, s2.ms)`; *s1* has precedence. Metaslots absent from both
stay absent (the table gives `None` for them). -/
def combineSlots (env : Env) (m : Instance) (s1 s2 : Instance) : Instance :=
  .obj "SlotDefinition" ((unionS (keysOf s1) (keysOf s2)).filterMap fun ms =>
    let v := combineMeta env m ms (get s1 ms) (get s2 ms)
    if isNone v then none else some (ms, v))

/-- Example: maximum values combine to the minimum, minimum values to the maximum, Booleans by
OR, multivalued metaslots by union. -/
example : Instance.beq (combineSlots envDefault (.obj "SchemaDefinition" [])
    (.obj "SlotDefinition" [("maximum_value", In 10), ("minimum_value", In 1),
      ("required", Bo false), ("mixins", .coll [S "a"])])
    (.obj "SlotDefinition" [("maximum_value", In 5), ("minimum_value", In 3),
      ("required", Bo true), ("mixins", .coll [S "b"])]))
    (.obj "SlotDefinition" [("maximum_value", In 5), ("minimum_value", In 3),
      ("required", Bo true), ("mixins", .coll [S "a", S "b"])]) = true := by decide +kernel

/-! ## CombineSchemas -/

/-- `CombineElements(E1, E2)`: an error if an identifier occurs in both, else `E1` then `E2`.
The pseudo-code uses `e.id`, which elements do not have; the identifier **K**(*e*) = `e.name`
is used (Observation 19). -/
def combineElements (e1 e2 : List Instance) : Except String (List Instance) :=
  let ids1 := e1.filterMap nameOf
  let ids2 := e2.filterMap nameOf
  match ids1.find? (memS · ids2) with
  | some n => .error ("duplicate element " ++ n)
  | none => .ok (e1 ++ e2)

/-- `CombineSchemas(m1, m2)`: a new SchemaDefinition with combined `classes`, `types`, `slots`,
`enums`, `subsets` and nothing else (as written; Observation 20). -/
def combineSchemas (m1 m2 : Instance) : Except String Instance := do
  let cs ← combineElements (L (get m1 "classes")) (L (get m2 "classes"))
  let ts ← combineElements (L (get m1 "types")) (L (get m2 "types"))
  let ss ← combineElements (L (get m1 "slots")) (L (get m2 "slots"))
  let es ← combineElements (L (get m1 "enums")) (L (get m2 "enums"))
  let sb ← combineElements (L (get m1 "subsets")) (L (get m2 "subsets"))
  return .obj "SchemaDefinition" [("classes", .coll cs), ("types", .coll ts),
    ("slots", .coll ss), ("enums", .coll es), ("subsets", .coll sb)]

/-! ## DerivedSlot -/

/-- The member of a collection with the given name (`c.slot_usage[s]`), `None` if absent. -/
def member (v : Instance) (n : String) : Instance :=
  ((L v).find? (fun e => nameOf e == some n)).getD .none

/-- `ApplySlotUsage(d, s, c)`: combine `d` with `c.slot_usage[s]` and `c.attributes[s]`, then
recurse into `c.mixins` and then `c.is_a` ("with mixins having priority": earlier
combinations take precedence). As written, the pseudo-code assigns the result to the loop
variable `s'` and so leaves `d` unchanged; with tag `applySlotUsage` that reading is taken
(Observation 23). -/
def applySlotUsage (env : Env) (m : Instance) : Nat → Instance → String → String → Instance
  | 0, d, _, _ => d
  | n + 1, d, s, c =>
    if env.lit "applySlotUsage" then d else
    let cd := index m "classes" c
    let d := combineSlots env m d (member (get cd "slot_usage") s)
    let d := combineSlots env m d (member (get cd "attributes") s)
    (strsOf (get cd "mixins") ++ strsOf (get cd "is_a")).foldl
      (fun d c' => applySlotUsage env m n d s c') d

/-- The slot that is identifier or key among the applicable slots of a class, using the
top-level slot definitions and the attributes of the class and its ancestors: **PK**(*c*)
(used but not defined in the text). -/
def pk (m : Instance) (c : String) : Option String :=
  (applicableSlots m c).find? fun s =>
    let defs := index m "slots" s :: (rancestors m c).map (fun c' =>
      member (get (index m "classes" c') "attributes") s)
    defs.any fun d => boolOf (get d "identifier") || boolOf (get d "key")

/-- `AddMissingValues(s, c)`: `s.inlined_as_dict=True` gives `s.inlined=True`; `PK(c)=None`
gives `s.inlined=True`. As written `c` is the class that owns the slot (tag `addMissingValues`); otherwise
the slot's range class is used, which is what inlining is about (Observation 24). -/
def addMissingValues (env : Env) (m : Instance) (s : Instance) (c : String) : Instance :=
  let s := if boolOf (get s "inlined_as_dict") then put s "inlined" (Bo true) else s
  let target := if env.lit "addMissingValues" then some c else
    match strOf (get s "range") with
    | some r => if memS r (namesIn m "classes") then some r else none
    | none => none
  match target with
  | some t => if (pk m t).isNone then put s "inlined" (Bo true) else s
  | none => s

/-- **DerivedSlot**(*m*, *s*, *c*): start from `SlotDefinition(name=s, alias=s)`, apply slot usage
and attributes of the class and its ancestors, then the top-level definition of *s* and the
inheritable metaslots of its ancestors, then `AddMissingValues`. -/
def derivedSlot (env : Env) (m : Instance) (s c : String) : Instance :=
  let d0 : Instance := .obj "SlotDefinition" [("name", S s), ("alias", S s)]
  let d := applySlotUsage env m (fuelOf m) d0 s c
  let d := if memS s (namesIn m "slots") then
      let d := combineSlots env m d (index m "slots" s)
      (ancestors m s).foldl (fun d s' =>
        let t := index m "slots" s'
        (keysOf t).foldl (fun d ms =>
          if inheritable ms then
            let v := combineMeta env m ms (get d ms) (get t ms)
            if isNone v then d else put d ms v
          else d) d) d
    else d
  addMissingValues env m d c

/-! ## Permissible values -/

/-- The graph closure along edges `A → B` from `n` ("Closure(G, parent, n)"). -/
def graphAncestors (g : List (String × String × String)) (n : String) : List String :=
  closure (fun x => g.filterMap fun (a, _, b) => if a == x then some b else none) (g.length + 1) n

/-- `ResolveQuery(q)`: the graph of `q.source_ontology`, edges filtered to
`q.relationship_types`, the closure from each source node, plus the node itself when
`q.reflexive`. -/
def resolveQuery (env : Env) (q : Instance) : List String :=
  let g0 := env.asGraph ((strOf (get q "source_ontology")).getD "")
  let rts := strsOf (get q "relationship_types")
  let g := g0.filter fun (_, r, _) => memS r rts
  (strsOf (get q "source_nodes")).foldl (fun pvs n =>
    let pvs := unionS pvs (graphAncestors g n)
    if boolOf (get q "reflexive") then unionS pvs [n] else pvs) []

/-- Set difference of string lists. -/
def diffS (s t : List String) : List String := s.filter (fun x => !memS x t)

/-- `PVs(e)`: texts of `e.permissible_values`, ∪ PVs of `e.inherits`, − PVs of `e.minus`,
∪ `e.concepts`, ∪ ResolveQuery of `e.reachable_from`, in this order (fuel bounds the depth of
`inherits`/`minus`). `include`, listed in the EnumDefinition table, is not used by the
algorithm (Observation 26). -/
def pvs (env : Env) (m : Instance) : Nat → Instance → List String
  | 0, _ => []
  | n + 1, e =>
    let base := (L (get e "permissible_values")).filterMap fun pv => strOf (get pv "text")
    let p := (strsOf (get e "inherits")).foldl (fun p e' => unionS p (pvs env m n (index m "enums" e'))) base
    let p := (L (get e "minus")).foldl (fun p e' => diffS p (pvs env m n e')) p
    let p := unionS p (strsOf (get e "concepts"))
    (L (get e "reachable_from")).foldl (fun p q => unionS p (resolveQuery env q)) p

end Owl2Verify.SemWeb.Full.LinkMl
