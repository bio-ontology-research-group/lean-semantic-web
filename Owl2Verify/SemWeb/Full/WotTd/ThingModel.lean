import Owl2Verify.SemWeb.Full.WotTd.DataSchema
/-!
  Owl2Verify.SemWeb.Full.WotTd.ThingModel

  WoT Thing Description 1.1, 9 Thing Model: declaration (9.2), relaxed validity (9.1),
  versioning (9.3.1), extension with `tm:extends` and import with `tm:ref` resolved by JSON Merge
  Patch (9.3.2), composition with `tm:submodel` (9.3.3), `tm:optional` (9.3.4), placeholders
  (9.3.5) and the TM-to-TD derivation algorithm (9.4).  Fetching a Thing Model from its URI is a
  parameter (`Resolver`); loops are cut by fuel and detected by `extendsCycleFree`.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-! ## 9.2 Thing Model Declaration -/

/-- 9.2 "Thing Model definitions MUST use the keyword @type at top level and a value of type string
or array that equals or respectively contains tm:ThingModel." -/
def isThingModel (j : Json) : Bool :=
  match j.get? "@type" with
  | some (.str t) => t == "tm:ThingModel"
  | some (.arr xs) => xs.any (fun x => Json.beq x (.str "tm:ThingModel"))
  | _ => false

/-- 9.2 the declaration: `@type` as above and "@context at top level with same rules as a Thing
Description". -/
def tmDeclOk (j : Json) : Bool := isThingModel j && ctxHasTd11 j

/-- 9.2 "It is intended that vocabulary from the tm context only be used in Thing Model
definitions": the document uses a `tm:` member name, a `tm:` relation type or the
`tm:ThingModel` type. -/
def usesTmVocab (j : Json) : Bool :=
  (objectsIn j).any (fun kvs => kvs.any (fun p => startsWith p.1 "tm:")) ||
  (valuesNamed "rel" j).any (fun v => (v.getStr?.map (startsWith · "tm:")).getD false) ||
  isThingModel j

/-! ## 9.3.5 Placeholder -/

/-- A printable ASCII character, the class `[ -~]` of 9.3.5. -/
def isPrintableAscii (c : Char) : Bool := ' ' ≤ c && c ≤ '~'

/-- Read a placeholder identifier after `{{`: the characters up to the first `}}` (shortest
match); `none` if there is no closing `}}`. -/
def readPhId : List Char → Option (List Char × List Char)
  | [] => none
  | '}' :: '}' :: rest => some ([], rest)
  | c :: rest => (readPhId rest).map (fun p => (c :: p.1, p.2))

/-- The pieces of a string: literal text and placeholder identifiers (9.3.5 "The characters between
{{ and }} are used as identifier name of the placeholder"); an unclosed `{{` stays literal. -/
inductive Piece where
  | lit (c : Char)
  | ph (id : String)
  deriving Repr

/-- Split into pieces (structural on a fuel bound, the list length). -/
def piecesAux : Nat → List Char → List Piece
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, '{' :: '{' :: rest =>
    match readPhId rest with
    | some (id, after) => .ph (String.ofList id) :: piecesAux n after
    | none => .lit '{' :: piecesAux n ('{' :: rest)
  | n + 1, c :: rest => .lit c :: piecesAux n rest

/-- The pieces of a string. -/
def pieces (s : String) : List Piece := piecesAux (s.toList.length + 1) s.toList

/-- The placeholder identifiers occurring in a string. -/
def placeholderIds (s : String) : List String :=
  (pieces s).filterMap (fun p => match p with | .ph i => some i | .lit _ => none)

/-- 9.3.5 "The string-based pattern of the placeholder MUST follow a valid pattern based on the
regular expression {{2}[ -~]+}{2}": every identifier is non-empty printable ASCII. -/
def placeholdersWellFormed (s : String) : Bool :=
  (placeholderIds s).all (fun i => !i.isEmpty && i.toList.all isPrintableAscii)

/-- The string contains a placeholder. -/
def hasPlaceholder (s : String) : Bool := !(placeholderIds s).isEmpty

/-- The string is exactly one placeholder (then the substituted value keeps its own type: "After
replacing the placeholder ... the original type is applied with the corresponding replaced
value"). -/
def soleplaceholder? (s : String) : Option String :=
  match pieces s with
  | [.ph i] => some i
  | _ => none

/-- Text of a JSON value substituted inside a longer string. -/
def renderInline : Json → Option String
  | .str s => some s
  | .num n => some n.render
  | .bool true => some "true"
  | .bool false => some "false"
  | .null => some "null"
  | _ => none

/-- Substitute placeholders inside a string with the textual form of their values. -/
def substString (m : String → Option Json) (s : String) : String :=
  String.join ((pieces s).map (fun p => match p with
    | .lit c => String.singleton c
    | .ph i => match (m i).bind renderInline with
      | some t => t
      | none => "{{" ++ i ++ "}}"))

mutual
/-- 9.3.5 "The placeholder labeling MUST be substituted with a concrete value (e.g., as JSON
number, JSON string, JSON object, etc) when TD instance is created": a value that is a single
placeholder becomes the mapped value itself; placeholders inside longer strings are replaced by
text.  Member names are not touched ("A placeholder MUST be applied within the value"). -/
def substJ (m : String → Option Json) : Json → Json
  | .str s => match soleplaceholder? s with
    | some i => (m i).getD (.str s)
    | none => .str (substString m s)
  | .arr xs => .arr (substL m xs)
  | .obj kvs => .obj (substO m kvs)
  | j => j
/-- Array elements. -/
def substL (m : String → Option Json) : List Json → List Json
  | [] => []
  | x :: xs => substJ m x :: substL m xs
/-- Member values. -/
def substO (m : String → Option Json) : List (String × Json) → List (String × Json)
  | [] => []
  | (k, v) :: rest => (k, substJ m v) :: substO m rest
end

/-- 9.3.5 "A placeholder MUST be applied within the value of the JSON name-value pair": no member
name contains a placeholder; and all placeholders are well formed. -/
def placeholderUseOk (j : Json) : Bool :=
  (objectsIn j).all (fun kvs => kvs.all (fun p => !hasPlaceholder p.1)) &&
  (objectsIn j).all (fun kvs => kvs.all (fun p => match p.2 with
    | .str s => placeholdersWellFormed s
    | _ => true))

/-- No placeholder is left (9.4 "all placeholders ... MUST be replaced"). -/
def noPlaceholders (j : Json) : Bool :=
  (objectsIn j).all (fun kvs => kvs.all (fun p => match p.2 with
    | .str s => !hasPlaceholder s
    | _ => true))

/-! ## 9.1 / 9.3.1 validity and versioning -/

/-- 9.1 "a Thing Model cannot be validated in the same way as Thing Description instances due to
some missing mandatory terms.  This means that any term that is not using the placeholder type,
still uses the types declared in TD Information Model": the table check with no mandatory terms
and placeholder strings accepted at any type. -/
def tmTypeValid (P : Params) (tm : Json) : Bool :=
  jsonInstance { P.inst with ignoreMandatory := true, anyTypeStr := hasPlaceholder } tdModel tm "Thing"

/-- 9.3.1 "Due to the definition of Thing Model the term instance MUST be omitted within the
version container." -/
def tmVersionOk (tm : Json) : Bool :=
  match tm.get? "version" with
  | some v => !v.has "instance"
  | none => true

/-! ## 9.3.2 Extension and Import -/

/-- Fetching a document by URI (outside the document; a parameter). -/
abbrev Resolver := String → Option Json

/-- 9.3.2 the targets of the links with `"rel": "tm:extends"`. -/
def extendsTargets (tm : Json) : List String :=
  (tm.arrAt "links").filterMap (fun l => if l.strAt? "rel" == some "tm:extends" then l.strAt? "href" else none)

/-- 9.3.2 "The tm:ref value MUST follow the pattern that starts with the file location as URI
[RFC3986], followed by # character, and followed by JSON Pointer [RFC6901] definition.  Note that
the URI can also be empty, indicating a same-document reference": split at the first `#`. -/
def splitRef (r : String) : Option (String × List String) :=
  let cs := r.toList
  if cs.contains '#' then
    let u := cs.takeWhile (· != '#')
    let p := (cs.dropWhile (· != '#')).drop 1
    (parsePointer (String.ofList p)).map (fun toks => (String.ofList u, toks))
  else none

/-- The pattern of a `tm:ref` value (URI syntax a parameter). -/
def tmRefOk (P : Params) (r : String) : Bool :=
  match splitRef r with
  | some (u, _) => u.isEmpty || P.isUri u
  | none => false

/-- Every `tm:ref` of a TM follows the pattern. -/
def tmRefsOk (P : Params) (tm : Json) : Bool :=
  (valuesNamed "tm:ref" tm).all (fun v => match v with
    | .str r => tmRefOk P r
    | _ => false)

mutual
/-- 9.3.2 import: "Every time tm:ref is used, the referenced pre-definition and its dependencies
... MUST be assumed at the new defined definition ... The process to overwrite MUST follow the
JSON Merge Patch algorithm as defined in [RFC7396] where the content of the referenced definition
is patched with the new provided JSON name-value pairs."  `root` is the document a same-document
reference points into (only the referenced sub-definition is resolved); a reference into another
document resolves that document first.  Fuel is consumed at every step. -/
def resolveRefs (R : Resolver) (root : Json) : Nat → Json → Option Json
  | 0, _ => none
  | n + 1, .obj kvs =>
    match kvs.find? (·.1 == "tm:ref") with
    | some (_, .str r) => do
      let (u, toks) ← splitRef r
      let target ← if u.isEmpty then (root.atPath toks).bind (resolveRefs R root n)
        else do
          let docR ← resolveDoc R n (← R u)
          docR.atPath toks
      let rest ← resolveRefsO R root n (kvs.filter (·.1 != "tm:ref"))
      some (mergePatch target (.obj rest))
    | _ => (resolveRefsO R root n kvs).map Json.obj
  | n + 1, .arr xs => (resolveRefsL R root n xs).map Json.arr
  | _ + 1, j => some j
/-- Members. -/
def resolveRefsO (R : Resolver) (root : Json) : Nat → List (String × Json) → Option (List (String × Json))
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, (k, v) :: rest => do
    let v' ← resolveRefs R root n v
    let rest' ← resolveRefsO R root n rest
    some ((k, v') :: rest')
/-- Elements. -/
def resolveRefsL (R : Resolver) (root : Json) : Nat → List Json → Option (List Json)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, x :: rest => do
    let x' ← resolveRefs R root n x
    let rest' ← resolveRefsL R root n rest
    some (x' :: rest')
/-- 9.3.2 extension: "The Thing Model will inherit all definitions from the extended Thing Model
... A Thing Model can also overwrite existing definitions" -- the extended models (resolved
first, transitively: "the "A" TM extends all definitions of both "B" and "C"") patched by the
extending model with JSON Merge Patch (the document names no algorithm for tm:extends; the
tm:ref algorithm is used), then the imports resolved. -/
def resolveDoc (R : Resolver) : Nat → Json → Option Json
  | 0, _ => none
  | n + 1, tm => do
    let bases ← resolveTargets R n (extendsTargets tm)
    let merged := if bases.isEmpty then tm else mergePatch (bases.foldl mergePatch (.obj [])) tm
    resolveRefs R merged n merged
/-- The extended models, each resolved. -/
def resolveTargets (R : Resolver) : Nat → List String → Option (List Json)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, h :: hs => do
    let d ← R h
    let dr ← resolveDoc R n d
    let rest ← resolveTargets R n hs
    some (dr :: rest)
end

/-- 9.3.2 "Recursive extensions leading to an infinite loop MUST NOT be defined": no URI is met
twice on a chain of `tm:extends` links (fuel bounds the chain length). -/
def extendsCycleFree (R : Resolver) : Nat → List String → Json → Bool
  | 0, _, _ => false
  | n + 1, seen, tm =>
    (extendsTargets tm).all (fun h => !seen.contains h &&
      (match R h with
       | some d => extendsCycleFree R n (h :: seen) d
       | none => true))

/-- 9.3.2 "Definitions SHOULD NOT be overwritten in such a way that possible instance values are
no longer valid compared to the origin extended definitions" -- every value valid for the new
definition is valid for the original. -/
def NoWidening (SP : SchemaParams) (orig new : Json) : Prop :=
  ∀ v : Json, valid SP new v = true → valid SP orig v = true

/-- 9.3.2 "A Thing Model SHOULD NOT overwrite the JSON names defined within the properties,
actions, and/or events Map of the extended Thing Model" (read as: the extending model's
affordance names are disjoint from the extended model's). -/
def affordanceNamesKept (base child : Json) : Bool :=
  ["properties", "actions", "events"].all (fun k =>
    (child.mapAt k).all (fun p => !((base.mapAt k).any (·.1 == p.1))))

/-! ## 9.3.4 tm:optional -/

/-- 9.3.4 "tm:optional MUST be a JSON array at the top level.  The value of tm:optional MUST
provide JSON Pointer [RFC6901] references ...  The JSON Pointers of tm:optional MUST resolve to an
entire interaction affordance Map definition." -/
def tmOptionalOk (tm : Json) : Bool :=
  match tm.get? "tm:optional" with
  | none => true
  | some (.arr xs) => xs.all (fun x => match x with
    | .str p => match parsePointer p with
      | some [k, _] => ["properties", "actions", "events"].contains k && (tm.atPointer p).isSome
      | _ => false
    | _ => false)
  | some _ => false

/-- The pointers listed in `tm:optional`. -/
def tmOptionalPointers (tm : Json) : List String := tm.strsAt "tm:optional"

/-! ## 9.3.3 Composition -/

/-- 9.3.3 "the links entries MUST use the "rel": "tm:submodel" that targets to the (sub-) Thing
Models.  Optionally an instanceName MAY be provided": the submodel links with their instance
names. -/
def submodels (tm : Json) : List (String × Option String) :=
  (tm.arrAt "links").filterMap (fun l =>
    if l.strAt? "rel" == some "tm:submodel" then (l.strAt? "href").map (fun h => (h, l.strAt? "instanceName")) else none)

/-- Affordance names of a document, by kind. -/
def affNames (j : Json) : List String :=
  ["properties", "actions", "events"].flatMap (fun k => (j.mapAt k).map (fun p => k ++ "/" ++ p.1))

/-- 9.3.3 "A single TD can also be generated which contains the interaction definitions of the
top level/parent Thing Model and all interaction definitions of all sub/child Thing Models.
Thereby the generation process MUST avoid possible name collisions": no affordance name occurs
twice among the parts. -/
def noNameCollision (parts : List Json) : Bool :=
  let ns := parts.flatMap affNames
  ns.eraseDups.length == ns.length

/-- The self-contained composition: the affordance Maps of all parts concatenated into the
parent (meaningful only when `noNameCollision` holds). -/
def composeSingle (parent : Json) (subs : List Json) : Json :=
  ["properties", "actions", "events"].foldl (fun acc k =>
    let all := (parent :: subs).flatMap (fun j => j.mapAt k)
    if all.isEmpty then acc else acc.set k (.obj all)) parent

/-! ## 9.4 Derivation of Thing Description Instances -/

/-- Remove the affordance a `tm:optional` pointer designates. -/
def removeAffordance (j : Json) (p : String) : Json :=
  match parsePointer p with
  | some [k, nm] => match j.get? k with
    | some m => j.set k (m.erase nm)
    | none => j
  | _ => j

/-- 9.4 steps 1-6 ("transforms it to a Partial TD"): resolve extension and imports; remove the
`tm:extends` links; remove the `tm:ThingModel` value of the top-level `@type`; take over all
required interactions and those optional ones `keepOptional` selects; replace all placeholders
using the map `m`.  The `tm:optional` member itself (TM vocabulary, 9.2) is removed. -/
def tmToPartialTd (R : Resolver) (fuel : Nat) (m : String → Option Json)
    (keepOptional : String → Bool) (tm : Json) : Option Json := do
  let r ← resolveDoc R fuel tm
  let noExt := match r.get? "links" with
    | some (.arr ls) => r.set "links" (.arr (ls.filter (fun l => l.strAt? "rel" != some "tm:extends")))
    | _ => r
  let noType := match noExt.get? "@type" with
    | some (.str "tm:ThingModel") => noExt.erase "@type"
    | some (.arr ts) => noExt.set "@type" (.arr (ts.filter (fun t => !Json.beq t (.str "tm:ThingModel"))))
    | _ => noExt
  let opt := tmOptionalPointers tm ++ tmOptionalPointers r
  let pruned := (opt.filter (fun p => !keepOptional p)).foldl removeAffordance noType
  some (substJ m (pruned.erase "tm:optional"))

/-- 9.4 "Finally, a TM-to-TD generator will take the resulting Partial TD and transform it into a
Thing Description with this last step: Missing communication and/or security metadata details
MUST be completed" -- the completion is supplied by the generator (`complete`). -/
def deriveTd (R : Resolver) (fuel : Nat) (m : String → Option Json) (keepOptional : String → Bool)
    (complete : Json → Json) (tm : Json) : Option Json :=
  (tmToPartialTd R fuel m keepOptional tm).map complete

/-- 9.4 "A Thing Model MUST be defined in such a way that there are no inconsistencies that would
result in a Thing Description not being able to meet the requirements as described in Section 5
... and 6": some placeholder map, choice of optional interactions and completion yield a TD that
passes Minimal Validation. -/
def TmConsistent (P : Params) (R : Resolver) (fuel : Nat) (tm : Json) : Prop :=
  ∃ (m : String → Option Json) (keep : String → Bool) (complete : Json → Json) (td : Json),
    deriveTd R fuel m keep complete tm = some td ∧ minimalValid P td = true

/-- 9.1 "When a Thing Descriptions is instantiated by relying on a Thing Model, it SHOULD be valid
according to that Thing Model": the TD arises from the model by the derivation of 9.4. -/
def ValidForModel (R : Resolver) (fuel : Nat) (tm td : Json) : Prop :=
  ∃ (m : String → Option Json) (keep : String → Bool) (complete : Json → Json),
    deriveTd R fuel m keep complete tm = some td

end Owl2Verify.SemWeb.Full.WotTd
