import Owl2Verify.SemWeb.Full.Sssom.Curie
/-!
  Owl2Verify.SemWeb.Full.Sssom.Model

  "The SSSOM data model" (specification section spec-model) together with the class-level
  content of the LinkML schema:

  * slot values (`Atom`), records (`Rec`: an association list from standard slots to values,
    plus extension slots), mapping sets, extension definitions, mapping registries;
  * one Boolean check per condition of the schema (ranges, multiplicity, required slots,
    numeric bounds, the `pattern`, the `rules`, the `unique_keys`) and of the prose
    (identifiers, literal mappings, `sssom:NoTermFound`, extension slots), and their
    conjunctions `MappingOk`, `SetOk`.

  Representation choices (coverage file): a record is data, not a structure with 51 fields,
  so that propagation, condensation, serialisation and hashing are written once for every
  slot; class-valued slots (`curie_map`, `mappings`, `extension_definitions`,
  `mapping_set_references`) are separate fields of `MappingSet` / `Registry`; `double` values
  are exact decimals (`Dec`).
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## Values and records -/

/-- A single slot value. -/
inductive Atom
  /-- `string` (and `ncname`). -/
  | str (s : String)
  /-- `EntityReference` / `uriorcurie`: the identifier as written (CURIE or IRI). -/
  | ref (s : String)
  /-- `NonRelativeURI` / `uri`. -/
  | uri (s : String)
  /-- `double`. -/
  | num (d : Dec)
  /-- `date`. -/
  | date (d : Date)
  /-- A permissible value of an enumeration, by its text. -/
  | enum (s : String)
  /-- `boolean` (extension values). -/
  | bool (b : Bool)
  /-- integer (extension values). -/
  | int (i : Int)
  /-- date-time (extension values), lexical form. -/
  | dateTime (s : String)
  deriving DecidableEq, Repr

/-- A record: standard slots with their list of values (one value for a single-valued slot),
and extension slots (at most one value each). -/
structure Rec where
  slots : List (Slot × List Atom) := []
  ext : List (String × Atom) := []
  deriving DecidableEq, Repr

namespace Rec

/-- Values of a slot (`[]` when absent). -/
def get (r : Rec) (s : Slot) : List Atom :=
  match r.slots.find? (fun e => e.1 == s) with
  | some e => e.2
  | none => []

/-- The slot has a value. -/
def has (r : Rec) (s : Slot) : Bool := !(r.get s).isEmpty

/-- Remove a slot. -/
def erase (r : Rec) (s : Slot) : Rec := { r with slots := r.slots.filter (fun e => e.1 != s) }

/-- Set a slot (replacing any previous value). -/
def set (r : Rec) (s : Slot) (v : List Atom) : Rec :=
  { r with slots := (r.slots.filter (fun e => e.1 != s)) ++ [(s, v)] }

/-- The first value as a string (identifiers, strings, enumeration texts). -/
def str1 (r : Rec) (s : Slot) : Option String :=
  match r.get s with
  | Atom.str x :: _ | Atom.ref x :: _ | Atom.uri x :: _ | Atom.enum x :: _ => some x
  | _ => none

end Rec

/-- An extension definition (`extension definition`), as read: each attribute may be absent;
`extra` records unexpected keys ("definitions with any unexpected content ... MUST be
ignored"). -/
structure ExtDef where
  slotName : Option String := none
  property : Option String := none
  typeHint : Option String := none
  extra : List String := []
  deriving DecidableEq, Repr

/-- A mapping set (`mapping set`). `info` holds every slot except the class-valued ones. -/
structure MappingSet where
  info : Rec := {}
  curieMap : PrefixMap := []
  extDefs : List ExtDef := []
  mappings : List Rec := []
  deriving DecidableEq, Repr

/-- `mapping set reference`. -/
abbrev SetReference := Rec

/-- `mapping registry`. -/
structure Registry where
  info : Rec := {}
  references : List SetReference := []
  deriving DecidableEq, Repr

/-! ## Range conformance -/

/-- A value fits a range. Class-valued ranges never fit an `Atom` (they are separate fields). -/
def atomFits : Range → Atom → Bool
  | .string, .str _ => true
  | .ncname, .str s => isNCName s
  | .double, .num _ => true
  | .date, .date d => d.valid
  | .boolean, .bool _ => true
  | .uri, .uri s => isNonRelativeURI s
  | .nonRelativeURI, .uri s => isNonRelativeURI s
  | .uriorcurie, .ref _ => true
  | .entityReference, .ref _ => true
  | .enum e, .enum s => e.values.contains s
  | _, _ => false

/-- Range conformance for a set declared compliant with a version: "Model changes in version
1.1": when parsing a 1.0 set, `see_also` "SHOULD accept arbitrary string values" and slots
re-typed from `xsd:anyURI` "SHOULD accept relative URI values". -/
def atomFitsV (v : Version) (s : Slot) (a : Atom) : Bool :=
  atomFits s.range a ||
  (v == .v1_0 && match s, s.range, a with
    | .see_also, _, .str _ => true
    | _, .nonRelativeURI, .uri _ => true
    | _, _, _ => false)

/-! ## Conditions on a record of a class -/

/-- Every slot used belongs to the class, and is not class-valued. -/
def slotsInClass (c : Cls) (r : Rec) : Bool :=
  r.slots.all fun (s, _) => c.slots.contains s && !(match s.range with | .cls _ => true | _ => false)

/-- Each slot appears at most once, and a single-valued slot has at most one value. -/
def multiplicityOk (r : Rec) : Bool :=
  (r.slots.map Prod.fst).Nodup && r.slots.all fun (s, vs) => s.multivalued || vs.length ≤ 1

/-- Every value fits the slot's range (for a set compliant with version `v`). -/
def rangesOk (v : Version) (r : Rec) : Bool := r.slots.all fun (s, vs) => vs.all (atomFitsV v s)

/-- `minimum_value` / `maximum_value`. -/
def boundsOk (r : Rec) : Bool :=
  r.slots.all fun (s, vs) => match s.bounds with
    | none => true
    | some (lo, hi) => vs.all fun a => match a with
      | .num d => Dec.inRange lo hi d
      | _ => true

/-- Required slots of the class (class-valued ones excepted) have a value. -/
def requiredOk (c : Cls) (r : Rec) : Bool :=
  c.slots.all fun s => !requiredIn c s || (match s.range with | .cls _ => true | _ => false) || r.has s

/-- `mapping_justification` matches the schema's `pattern` (on the value as written). -/
def justificationOk (r : Rec) : Bool :=
  (r.get .mapping_justification).all fun a => match a with
    | .ref v => justificationMatches v
    | _ => false

/-- The entity type in a type slot, if any. -/
def typeOf (r : Rec) (s : Slot) : Option EntityType := (r.str1 s).bind EntityType.parse

/-- The `rules` of the `mapping` class, in schema order:
1. `subject_type = rdfs literal` ⇒ `subject_label` required;
2. `subject_type` not `rdfs literal` ⇒ `subject_id` required;
3, 4. the same for the object;
5. `review_date` ⇒ `reviewer_id` or `reviewer_label`;
6. `reviewer_agreement` ⇒ `reviewer_id` or `reviewer_label`. -/
def mappingRulesOk (r : Rec) : Bool :=
  let litS := typeOf r .subject_type == some .rdfsLiteral
  let litO := typeOf r .object_type == some .rdfsLiteral
  (!litS || r.has .subject_label) && (litS || r.has .subject_id) &&
  (!litO || r.has .object_label) && (litO || r.has .object_id) &&
  (!r.has .review_date || r.has .reviewer_id || r.has .reviewer_label) &&
  (!r.has .reviewer_agreement || r.has .reviewer_id || r.has .reviewer_label)

/-- "Implementations MUST accept a mapping without a subject_id (resp. object_id) if and only
if the subject_type (resp. object_type) slot is set to rdfs literal": a mapping lacking the
identifier is acceptable exactly when the type is `rdfs literal` (and then the label is set). -/
def literalMappingOk (r : Rec) : Bool :=
  (r.has .subject_id || typeOf r .subject_type == some .rdfsLiteral) &&
  (r.has .object_id || typeOf r .object_type == some .rdfsLiteral) &&
  (typeOf r .subject_type != some .rdfsLiteral || r.has .subject_label) &&
  (typeOf r .object_type != some .rdfsLiteral || r.has .object_label)

/-- "This value MUST NOT be used in the predicate_type slot" (`rdfs literal`, `composed entity
expression`). -/
def predicateTypeOk (r : Rec) : Bool :=
  match typeOf r .predicate_type with
  | some t => !t.forbiddenAsPredicateType
  | none => true

/-- Identifier values of a record (entity references), with their slot. -/
def refValues (r : Rec) : List (Slot × String) :=
  r.slots.flatMap fun (s, vs) => vs.filterMap fun a => match a with
    | .ref v => some (s, v)
    | _ => none

/-- "The sssom:NoTermFound value MUST NOT be used in any other slot than subject_id or
object_id." -/
def noTermFoundPlacementOk (cm : PrefixMap) (r : Rec) : Bool :=
  (refValues r).all fun (s, v) => s == .subject_id || s == .object_id || !isNoTermFound cm v

/-- The subject (resp. object) is `sssom:NoTermFound`. -/
def subjNTF (cm : PrefixMap) (r : Rec) : Bool := ((r.str1 .subject_id).map (isNoTermFound cm)).getD false
def objNTF (cm : PrefixMap) (r : Rec) : Bool := ((r.str1 .object_id).map (isNoTermFound cm)).getD false

/-- `mapping_cardinality_enum`: "1:0 ... MUST only be used when the object_id is
sssom:NoTermFound"; "0:1 ... subject_id"; "0:0 ... both". -/
def cardinalityValueOk (cm : PrefixMap) (r : Rec) : Bool :=
  match (r.str1 .mapping_cardinality).bind Cardinality.parse with
  | some .oneNone => objNTF cm r
  | some .noneOne => subjNTF cm r
  | some .noneNone => subjNTF cm r && objNTF cm r
  | _ => true

/-- "When that special value is used as the subject_id (respectively object_id), the
subject_source (respectively object_source) slot SHOULD be defined." (recommendation) -/
def noTermFoundSourceShould (cm : PrefixMap) (r : Rec) : Bool :=
  (!subjNTF cm r || r.has .subject_source) && (!objNTF cm r || r.has .object_source)

/-- Identifier syntax of a value as written: the parameter `isCurie` says whether a value is
written in CURIE syntax (in SSSOM/TSV every identifier is; in SSSOM/RDF and OWL/RDF none is).
"Whenever the CURIE syntax is used ... all CURIEs MUST be unambiguously resolvable." -/
def curiesResolvableIn (isCurie : String → Bool) (cm : PrefixMap) (r : Rec) : Bool :=
  (refValues r).all fun (_, v) => !isCurie v || curieResolvable cm v

/-- All conditions on one mapping record (to be applied to records after propagation). -/
def MappingOk (v : Version) (isCurie : String → Bool) (cm : PrefixMap) (r : Rec) : Bool :=
  slotsInClass .mapping r && multiplicityOk r && rangesOk v r && boundsOk r &&
  requiredOk .mapping r && justificationOk r && mappingRulesOk r && literalMappingOk r &&
  predicateTypeOk r && noTermFoundPlacementOk cm r && cardinalityValueOk cm r &&
  curiesResolvableIn isCurie cm r

/-- The schema's `required` view and the prose view of the mandatory slots agree: under the
`rules`, a mapping that has neither a literal subject nor a literal object has `subject_id`,
`predicate_id`, `object_id` and `mapping_justification` ("Those slots are mandatory"). -/
theorem mandatory_slots (r : Rec) (h1 : requiredOk .mapping r = true)
    (h2 : mappingRulesOk r = true) (hs : typeOf r .subject_type ≠ some .rdfsLiteral)
    (ho : typeOf r .object_type ≠ some .rdfsLiteral) :
    r.has .subject_id = true ∧ r.has .predicate_id = true ∧ r.has .object_id = true ∧
    r.has .mapping_justification = true := by
  simp only [requiredOk, mappingSlots, Cls.slots, List.all_cons, List.all_nil, requiredIn,
    Slot.required, Slot.range, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h1
  simp only [mappingRulesOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h2 with ⟨⟨⟨⟨⟨_, h⟩, _⟩, _⟩, _⟩, _⟩
    rcases h with h | h
    · exact absurd (by simpa using h) hs
    · exact h
  · simp_all
  · rcases h2 with ⟨⟨⟨⟨_, _⟩, h⟩, _⟩, _⟩
    rcases h with h | h
    · exact absurd (by simpa using h) ho
    · exact h
  · simp_all

/-! ## Record identifiers -/

/-- `record_id`: "When it is used, every record within a set MUST have a unique, non-empty
value"; `unique_keys.record_identifier`: "either all mappings in the set have a such a record
identifier, or none of them have one". -/
def recordIdsOk (ms : List Rec) : Bool :=
  let ids := ms.filterMap (fun r => r.str1 .record_id)
  (ids.isEmpty || ids.length == ms.length) && ids.Nodup && ids.all (fun s => !s.isEmpty)

/-! ## Extension definitions and extension values -/

/-- The prefix for default properties: "http://sssom.invalid/". -/
def invalidPrefix : String := "http://sssom.invalid/"

/-- The default type: `http://www.w3.org/2001/XMLSchema#string`. -/
def xsdString : String := "http://www.w3.org/2001/XMLSchema#string"

/-- A standard slot name (of any class of the schema). -/
def isStandardSlotName (n : String) : Bool := (Slot.ofName n).isSome

/-- "A definition MUST have at least a slot_name. The name MUST be a XML non-colonized name
... The name MUST NOT match the name of an existing standard slot." -/
def extDefNameOk (d : ExtDef) : Bool :=
  match d.slotName with
  | none => false
  | some n => isNCName n && !isStandardSlotName n

/-- "If it does not [have a property], implementations MUST automatically construct a default
property by concatenating the prefix http://sssom.invalid/ with the name of the extension."
Properties are expanded with the set's prefix map when written as CURIEs. -/
def extProperty (pm : PrefixMap) (d : ExtDef) : String :=
  match d.property with
  | some p => (expandCurie (effectivePrefixes pm) p).getD p
  | none => invalidPrefix ++ d.slotName.getD ""

/-- "If it does not [have a type_hint], a default type of
http://www.w3.org/2001/XMLSchema#string is assumed." -/
def extTypeHint (pm : PrefixMap) (d : ExtDef) : String :=
  match d.typeHint with
  | some t => (expandCurie (effectivePrefixes pm) t).getD t
  | none => xsdString

/-- "The slot name and the property MUST be unique to each definition. No two definitions can
share the same name and/or the same property." -/
def extDefsUnique (pm : PrefixMap) (ds : List ExtDef) : Bool :=
  (ds.map ExtDef.slotName).Nodup && (ds.map (extProperty pm)).Nodup

/-- All extension definitions of a set are acceptable. -/
def extDefsOk (pm : PrefixMap) (ds : List ExtDef) : Bool :=
  ds.all extDefNameOk && extDefsUnique pm ds

/-- Undefined extensions: "an implementation that supports undefined extensions MUST behave as
if the slot had been defined with a property constructed by catenating the prefix
http://sssom.invalid/ to the name of the slot; a type_hint of xsd:string". -/
def implicitDef (name : String) : ExtDef := { slotName := some name }

/-- The definition governing an extension slot: the declared one, else the implicit one. -/
def defFor (ds : List ExtDef) (name : String) : ExtDef :=
  (ds.find? (fun d => d.slotName == some name)).getD (implicitDef name)

/-- "Each mapping set and each mapping can have at most one value for each extension slot";
"composite data structures ... MUST NOT be used as extension values" (holds by typing: an
`Atom` is never a list or dictionary). -/
def extValuesOk (r : Rec) : Bool := (r.ext.map Prod.fst).Nodup

/-- "Further restrictions for typed defined extensions": what an implementation MAY check
for each type hint of the table; other hints impose nothing. -/
def typeHintCheck (hint : String) (a : Atom) : Bool :=
  if hint == "http://www.w3.org/2001/XMLSchema#integer" then
    match a with | .int _ => true | _ => false
  else if hint == "http://www.w3.org/2001/XMLSchema#double" then
    match a with | .num _ => true | _ => false
  else if hint == "http://www.w3.org/2001/XMLSchema#boolean" then
    match a with | .bool _ => true | _ => false
  else if hint == "http://www.w3.org/2001/XMLSchema#date" then
    match a with | .date d => d.valid | _ => false
  else if hint == "http://www.w3.org/2001/XMLSchema#dateTime" then
    match a with | .dateTime _ => true | _ => false
  else true

/-! ## Conditions on a mapping set -/

/-- The set-level record: slots of `mapping set`, multiplicity, ranges, bounds, required slots
(`mapping_set_id`, `license`), `NoTermFound` placement (no set-level slot may hold it). -/
def setMetaOk (v : Version) (ms : MappingSet) : Bool :=
  slotsInClass .mappingSet ms.info && multiplicityOk ms.info && rangesOk v ms.info &&
  boundsOk ms.info && requiredOk .mappingSet ms.info &&
  (refValues ms.info).all (fun (_, x) => !isNoTermFound ms.curieMap x)

/-- The `curie_map` slot: unique prefix names (the key), NCName prefix names (`prefix_name` has
range `ncname`), URIs as IRI prefixes (`prefix_url` has range `uri`), built-ins unchanged. -/
def curieMapOk (cm : PrefixMap) : Bool :=
  prefixNamesUnique cm && cm.all (fun (p, i) => isNCName p && isNonRelativeURI i) &&
  builtinsConsistent cm

/-- The version a set declares: "If the set does not contain a sssom_version slot, it MUST be
assumed to be compliant with version 1.0." -/
def declaredVersion (ms : MappingSet) : Version :=
  ((ms.info.str1 .sssom_version).bind Version.parse).getD .v1_0

/-! ## Registries -/

/-- `mapping registry`: its slots, `mapping_registry_id` required, each reference a
`mapping set reference` with its required `mapping_set_id`, `registry_confidence` in [0,1]. -/
def registryOk (g : Registry) : Bool :=
  slotsInClass .mappingRegistry g.info && multiplicityOk g.info && rangesOk .v1_1 g.info &&
  requiredOk .mappingRegistry g.info &&
  g.references.all fun r => slotsInClass .mappingSetReference r && multiplicityOk r &&
    rangesOk .v1_1 r && boundsOk r && requiredOk .mappingSetReference r

/-- "When not explicitly specified, confidence estimation algorithms should consider the
registry confidence / mapping set confidence / mapping confidence / reviewer agreement to be
1.0 by default." -/
def confidenceOrDefault (r : Rec) (s : Slot) : Dec :=
  match r.get s with
  | Atom.num d :: _ => d
  | _ => ⟨1, 0⟩

end Owl2Verify.SemWeb.Full.Sssom
