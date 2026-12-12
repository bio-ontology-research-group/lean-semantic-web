import Owl2Verify.SemWeb.Full.Sssom.Model
/-!
  Owl2Verify.SemWeb.Full.Sssom.Propagation

  spec-model, sections "Propagatable slots", "Propagation", "Condensation", "When to perform
  propagation and condensation", "Mapping cardinality and cardinality scope", the cardinality
  rules of "Literal mappings" and "Representing unmapped entities", and "Versioning".

  Main results: `propagateSlot_get` (the meaning of a propagatable set-level value),
  `condense_then_propagate` (propagation undoes condensation on every record, slot by slot),
  `get_set_same` / `get_set_other` / `get_erase_*` (the record algebra), the cardinality
  example of the specification (`uberon_*`), and `version_1_0_contradictory` ("a
  sssom_version=1.0 slot ... is self-contradictory").
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## Record algebra -/

namespace Rec

theorem find_filter_ne (l : List (Slot × List Atom)) (s : Slot) :
    (l.filter (fun e => e.1 != s)).find? (fun e => e.1 == s) = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 = s
    · simp [List.filter, h, ih]
    · have h' : (x.1 != s) = true := by simp [h]
      have h'' : (x.1 == s) = false := by simp [h]
      simp only [List.filter, h', List.find?_cons, h'', ih]

theorem get_set_same (r : Rec) (s : Slot) (v : List Atom) : (r.set s v).get s = v := by
  simp only [get, set, List.find?_append, find_filter_ne]
  simp

theorem find_filter_other (l : List (Slot × List Atom)) (s t : Slot) (h : t ≠ s) :
    (l.filter (fun e => e.1 != s)).find? (fun e => e.1 == t) = l.find? (fun e => e.1 == t) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = s
    · have hst : (s == t) = false := by simp; exact fun e => h e.symm
      simp [List.filter, hx, ih, List.find?_cons, hst]
    · have h' : (x.1 != s) = true := by simp [hx]
      simp only [List.filter, h', List.find?_cons, ih]

theorem get_set_other (r : Rec) (s t : Slot) (v : List Atom) (h : t ≠ s) :
    (r.set s v).get t = r.get t := by
  have hst : ((s, v).1 == t) = false := by simp; exact fun e => h e.symm
  simp only [get, set, List.find?_append, find_filter_other _ _ _ h]
  cases hf : r.slots.find? (fun e => e.1 == t) <;> simp [hst]

theorem get_erase_same (r : Rec) (s : Slot) : (r.erase s).get s = [] := by
  simp only [get, erase]; rw [find_filter_ne]

theorem get_erase_other (r : Rec) (s t : Slot) (h : t ≠ s) : (r.erase s).get t = r.get t := by
  simp only [get, erase, find_filter_other _ _ _ h]

end Rec

/-! ## Propagatable slots -/

/-- Propagatable slots ("In the LinkML model, they are marked with a propagated annotation
whose value is set to true"), in the order of the `MappingSet` slots table. The schema, "not
this section, is always the authoritative source of truth". -/
def propagatableSlots : List Slot := mappingSetSlots.filter Slot.propagated

/-- "For any given propagatable slot, propagation is only allowed if none of the individual
mapping records already have their own value in that slot." (and the set has a value). -/
def canPropagate (ms : MappingSet) (s : Slot) : Bool :=
  s.propagated && ms.info.has s && ms.mappings.all (fun m => !m.has s)

/-- "to propagate the slot an implementation MUST (1) copy over the value of the propagatable
slot on the mapping set to the corresponding slot of every individual mapping records, and (2)
remove the propagated value from the mapping set." -/
def propagateSlot (ms : MappingSet) (s : Slot) : MappingSet :=
  if canPropagate ms s then
    { ms with info := ms.info.erase s, mappings := ms.mappings.map (fun m => m.set s (ms.info.get s)) }
  else ms

/-- Propagation of all propagatable slots. -/
def propagate (ms : MappingSet) : MappingSet := propagatableSlots.foldl propagateSlot ms

/-- "When a mapping set object has a value in one of its propagatable slots, this MUST be
interpreted as if all mappings within the set had that same value": the records as the
application sees them (after propagation; a slot that some record already has stays at set
level only, "MUST be considered as non-propagatable"). -/
def effectiveMappings (ms : MappingSet) : List Rec := (propagate ms).mappings

/-- Meaning of a propagated value: every record then has the set's value. -/
theorem propagateSlot_get (ms : MappingSet) (s : Slot) (h : canPropagate ms s = true) :
    ∀ m ∈ (propagateSlot ms s).mappings, m.get s = ms.info.get s := by
  intro m hm
  simp only [propagateSlot, h, ite_true, List.mem_map] at hm
  obtain ⟨m0, _, rfl⟩ := hm
  exact Rec.get_set_same _ _ _

/-- Propagation leaves the other slots of each record unchanged. -/
theorem propagateSlot_other (ms : MappingSet) (s t : Slot) (h : t ≠ s) (i : Nat)
    (hi : i < ms.mappings.length) :
    ∃ hi' : i < (propagateSlot ms s).mappings.length,
      ((propagateSlot ms s).mappings[i]'hi').get t = (ms.mappings[i]'hi).get t := by
  unfold propagateSlot
  split
  · exact ⟨by simpa using hi, by simp [Rec.get_set_other _ _ _ _ h]⟩
  · exact ⟨hi, rfl⟩

/-- "For any given propagatable slot, condensation is only allowed if (1) all mapping records in
the set have the same value for that slot, and (2) the mapping set itself does not already have
a value in the slot, unless that value happens to be the same as the value in all records."
(A set without records, or whose records have no value, has nothing to condense.) -/
def canCondense (ms : MappingSet) (s : Slot) : Bool :=
  s.propagated &&
  match ms.mappings with
  | [] => false
  | m :: rest => m.has s && rest.all (fun m' => m'.get s == m.get s) &&
      (!ms.info.has s || ms.info.get s == m.get s)

/-- "to condense the slot an implementation MUST (1) set the value of the slot on the mapping
set to the common value of the slot in all mapping records, and (2) remove the condensed value
from all the mapping records." -/
def condenseSlot (ms : MappingSet) (s : Slot) : MappingSet :=
  if canCondense ms s then
    match ms.mappings with
    | [] => ms
    | m :: _ => { ms with info := ms.info.set s (m.get s), mappings := ms.mappings.map (·.erase s) }
  else ms

/-- Condensation of all propagatable slots. -/
def condense (ms : MappingSet) : MappingSet := propagatableSlots.foldl condenseSlot ms

/-- Propagation undoes condensation: after condensing slot `s` and propagating it again, every
record has, in every slot, the value it had before. -/
theorem condense_then_propagate (ms : MappingSet) (s : Slot) (h : canCondense ms s = true) :
    (propagateSlot (condenseSlot ms s) s).mappings.length = ms.mappings.length ∧
    ∀ (i : Nat) (hi : i < ms.mappings.length) (t : Slot) hi',
      ((propagateSlot (condenseSlot ms s) s).mappings[i]'hi').get t = (ms.mappings[i]'hi).get t := by
  obtain ⟨info, cm, eds, ms'⟩ := ms
  cases ms' with
  | nil => simp [canCondense] at h
  | cons m rest =>
    simp only [canCondense, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hp, ⟨⟨hm, hall⟩, _⟩⟩ := h
    have hcc : canCondense ⟨info, cm, eds, m :: rest⟩ s = true := by
      simp only [canCondense]; simp_all
    have hC : condenseSlot ⟨info, cm, eds, m :: rest⟩ s =
        ⟨info.set s (m.get s), cm, eds, (m :: rest).map (·.erase s)⟩ := by
      simp [condenseSlot, hcc]
    have hcp : canPropagate ⟨info.set s (m.get s), cm, eds, (m :: rest).map (·.erase s)⟩ s = true := by
      simp only [canPropagate, hp, Rec.has, Rec.get_set_same, List.all_map, Bool.true_and]
      refine Bool.and_eq_true_iff.mpr ⟨by simpa [Rec.has] using hm, ?_⟩
      simp [Function.comp_def, Rec.get_erase_same]
    rw [hC]
    simp only [propagateSlot, hcp, ite_true, List.map_map, List.length_map, true_and]
    intro i hi t hi'
    simp only [List.getElem_map, Function.comp_apply, Rec.get_set_same]
    by_cases ht : t = s
    · subst ht
      rw [Rec.get_set_same]
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hmem : rest[j]'(by simpa using hi) ∈ rest := List.getElem_mem _
        rw [List.all_eq_true] at hall
        exact (beq_iff_eq.mp (hall _ hmem)).symm
    · rw [Rec.get_set_other _ _ _ _ ht, Rec.get_erase_other _ _ _ ht]

/-- Implementation capabilities ("When to perform propagation and condensation"). -/
structure Capabilities where
  propagation : Bool
  condensation : Bool
  /-- the parser propagates before passing objects to application code -/
  propagateOnRead : Bool
  /-- the writer condenses before writing -/
  condenseOnWrite : Bool
  /-- condensation on write can be switched off -/
  condenseDeactivatable : Bool

/-- "The two features MUST NOT be dissociated"; "condensation ... MUST be deactivatable". -/
def Capabilities.mustOk (c : Capabilities) : Bool :=
  c.propagation == c.condensation && (!c.condenseOnWrite || c.condenseDeactivatable)

/-- "Implementations SHOULD support propagation and condensation"; "propagation SHOULD be
performed by a SSSOM parser ...; condensation SHOULD be performed by a SSSOM writer". -/
def Capabilities.shouldOk (c : Capabilities) : Bool :=
  c.propagation && c.condensation && c.propagateOnRead && c.condenseOnWrite

/-! ## Mapping cardinality -/

/-- The subject used to count occurrences: "if the mapping has a literal subject ..., then the
subject_label ... slot must be used". -/
def subjKey (r : Rec) : Option String :=
  if typeOf r .subject_type == some .rdfsLiteral then r.str1 .subject_label else r.str1 .subject_id

/-- The object used to count occurrences. -/
def objKey (r : Rec) : Option String :=
  if typeOf r .object_type == some .rdfsLiteral then r.str1 .object_label else r.str1 .object_id

/-- "Mappings are considered to belong to the same scope if they have the same value for all
slots listed in the scope." Names that are not slot names are ignored (the behaviour "is
undefined"). -/
def sameScope (scope : List String) (a b : Rec) : Bool :=
  scope.all fun n => match Slot.ofName n with
    | some s => a.get s == b.get s
    | none => true

/-- The cardinality of record `r` within the records `all`, for a scope:
NoTermFound rules (1)-(3) of "Representing unmapped entities", then the `mapping_cardinality`
description ("whether the subject (respectively object) of this mapping record is present in
other records involving a different object (respectively subject), within the subset of
records defined by the cardinality_scope slot"). -/
def computeCard (cm : PrefixMap) (all : List Rec) (scope : List String) (r : Rec) : Cardinality :=
  if subjNTF cm r && objNTF cm r then .noneNone
  else if objNTF cm r then .oneNone
  else if subjNTF cm r then .noneOne
  else
    let peers := all.filter fun p => sameScope scope r p && !subjNTF cm p && !objNTF cm p
    let manyObj := peers.any fun p => subjKey p == subjKey r && objKey p != objKey r
    let manySubj := peers.any fun p => objKey p == objKey r && subjKey p != subjKey r
    match manySubj, manyObj with
    | false, false => .oneOne
    | false, true => .oneMany
    | true, false => .manyOne
    | true, true => .manyMany

/-- The scope of a record: its `cardinality_scope` values (empty: the whole set). -/
def scopeOf (r : Rec) : List String :=
  (r.get .cardinality_scope).filterMap fun a => match a with | .str s => some s | _ => none

/-- Every `mapping_cardinality` value present agrees with the value computed in the scope that
the record's `cardinality_scope` declares ("if the cardinality is computed on the entire set,
the cardinality_scope slot MUST be left empty"; "if ... on a subset, ... MUST be filled with the
list of slots that are used to define the subset"). -/
def cardinalitiesOk (ms : MappingSet) : Bool :=
  let all := effectiveMappings ms
  all.all fun r => match (r.str1 .mapping_cardinality).bind Cardinality.parse with
    | none => true
    | some c => c == computeCard ms.curieMap all (scopeOf r) r

/-! ### The specification's example (three UBERON:0000011 records) -/

private def uRec (p o src : String) : Rec :=
  { slots := [(.subject_id, [.ref "UBERON:0000011"]), (.predicate_id, [.ref p]),
              (.object_id, [.ref o]), (.object_source, [.ref src])] }

private def uberonSet : List Rec :=
  [uRec "skos:broadMatch" "VHOG:0000755" "obo:VHOG",
   uRec "skos:narrowMatch" "EHDAA:4655" "obo:EHDAA",
   uRec "skos:narrowMatch" "NCIT:C12764" "obo:NCIT"]

/-- "Within that particular set, all three records have a cardinality of 1:n". -/
theorem uberon_whole_set :
    uberonSet.map (computeCard [] uberonSet []) = [.oneMany, .oneMany, .oneMany] := by decide +kernel

/-- "if we are only interested in records that have the same predicate, then the first record
has a cardinality of 1:1 ..., while the other two still have a cardinality of 1:n". -/
theorem uberon_by_predicate :
    uberonSet.map (computeCard [] uberonSet ["predicate_id"]) = [.oneOne, .oneMany, .oneMany] := by
  decide +kernel

/-- "if we are only interested in records where the objects are from the same source, then all
three records have a cardinality of 1:1". -/
theorem uberon_by_object_source :
    uberonSet.map (computeCard [] uberonSet ["object_source"]) = [.oneOne, .oneOne, .oneOne] := by
  decide +kernel

/-- NoTermFound records get 1:0 / 0:1 / 0:0 "regardless of any other record", and "such records
MUST be ignored when computing the cardinality of other records". -/
example :
    let a : Rec := { slots := [(.subject_id, [.ref "X:1"]), (.object_id, [.ref "sssom:NoTermFound"])] }
    let b : Rec := { slots := [(.subject_id, [.ref "X:1"]), (.object_id, [.ref "Y:1"])] }
    computeCard [] [a, b] [] a = .oneNone ∧ computeCard [] [a, b] [] b = .oneOne := by decide +kernel

/-! ## Versioning -/

/-- Enumeration values added in 1.1 ("Model changes in version 1.1"). -/
def atomV11 (s : Slot) (a : Atom) : Bool :=
  match s.range, a with
  | .enum .entityType, .enum t => (EntityType.parse t).map EntityType.addedIn == some .v1_1
  | .enum .mappingCardinality, .enum t => (Cardinality.parse t).map Cardinality.addedIn == some .v1_1
  | _, _ => false

/-- The set uses a slot or a value that is not in version 1.0. -/
def usesV11 (ms : MappingSet) : Bool :=
  ms.info.slots.any (fun (s, vs) => addedInClass .mappingSet s == .v1_1 || vs.any (atomV11 s)) ||
  ms.mappings.any (fun r => r.slots.any (fun (s, vs) => addedInClass .mapping s == .v1_1 || vs.any (atomV11 s)))

/-- "the lowest version that defines all the slots effectively used". -/
def requiredVersion (ms : MappingSet) : Version := if usesV11 ms then .v1_1 else .v1_0

/-- When generating a set: "(A) If the set uses slots or enum values that were added in more
recent versions than 1.0, then the sssom_version slot MUST be set to the lowest version that
defines all the slots effectively used"; (B) otherwise it "MAY be omitted entirely". -/
def versionDeclOk (ms : MappingSet) : Bool :=
  match ms.info.str1 .sssom_version with
  | none => !usesV11 ms
  | some v => v == (requiredVersion ms).text

/-- "if the sssom_version slot is not omitted, then it MUST be set to 1.1, since that slot itself
has been added in version 1.1. It follows that a sssom_version=1.0 slot ... is
self-contradictory." -/
theorem version_1_0_contradictory (ms : MappingSet) (h : ms.info.str1 .sssom_version = some "1.0") :
    versionDeclOk ms = false := by
  have hmem : ∃ e ∈ ms.info.slots, e.1 = .sssom_version := by
    simp only [Rec.str1, Rec.get] at h
    cases hf : ms.info.slots.find? (fun e => e.1 == .sssom_version) with
    | none => simp [hf] at h
    | some e =>
      exact ⟨e, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  have hu : usesV11 ms = true := by
    simp only [usesV11, Bool.or_eq_true, List.any_eq_true]
    left
    obtain ⟨e, he, hs⟩ := hmem
    exact ⟨e, he, by simp [hs, addedInClass, Slot.addedIn]⟩
  simp [versionDeclOk, h, requiredVersion, hu, Version.text]

/-- "an implementation that is itself compliant with version X.Y SHOULD always accept a set
compliant with any version X.Y-n. It MAY reject outright a set compliant with any version
X.Y+n ..., X-n ..., or X+n". -/
def shouldAccept (impl set : Version) : Bool :=
  set.nums.1 == impl.nums.1 && set.nums.2 ≤ impl.nums.2

/-- "A set that is compliant with a minor version X.Y is also compliant with any minor version
X.Y+n". -/
def compliantAlso (declared other : Version) : Bool :=
  declared.nums.1 == other.nums.1 && declared.nums.2 ≤ other.nums.2

example : shouldAccept .v1_1 .v1_0 = true ∧ shouldAccept .v1_0 .v1_1 = false := by decide

end Owl2Verify.SemWeb.Full.Sssom
