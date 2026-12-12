import Owl2Verify.SemWeb.Full.VcDataIntegrity.Basic

/-!
# Lemmas on JSON objects (get / set / delete)

Used by the round-trip theorems of the cryptosuites: "a copy of securedDocument with the proof
value removed" gives back the document that was secured.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace Json

theorem set_obj (kvs : List (String × Json)) (k : String) (v : Json) :
    (Json.obj kvs).set k v =
      if kvs.any (fun p => p.1 == k) then .obj (kvs.map (fun p => if p.1 == k then (k, v) else p))
      else .obj (kvs ++ [(k, v)]) := rfl

theorem get_obj (kvs : List (String × Json)) (k : String) :
    (Json.obj kvs).get? k = (kvs.find? (fun p => p.1 == k)).map (·.2) := rfl

theorem del_obj (kvs : List (String × Json)) (k : String) :
    (Json.obj kvs).del k = .obj (kvs.filter (fun p => !(p.1 == k))) := rfl

theorem find_map_set (kvs : List (String × Json)) (k : String) (v : Json)
    (h : kvs.any (fun p => p.1 == k) = true) :
    ((kvs.map (fun p => if p.1 == k then (k, v) else p)).find? (fun p => p.1 == k)).map (·.2) = some v := by
  induction kvs with
  | nil => simp at h
  | cons p rest ih =>
    by_cases hp : p.1 = k
    · simp [hp]
    · have h' : rest.any (fun p => p.1 == k) = true := by simpa [hp] using h
      simpa [hp] using ih h'

theorem find_append_fresh (kvs : List (String × Json)) (k : String) (v : Json)
    (h : kvs.any (fun p => p.1 == k) = false) :
    ((kvs ++ [(k, v)]).find? (fun p => p.1 == k)).map (·.2) = some v := by
  induction kvs with
  | nil => simp
  | cons p rest ih =>
    have hp : p.1 ≠ k := by intro e; simp [e] at h
    have h' : rest.any (fun p => p.1 == k) = false := by simpa [hp] using h
    simpa [hp] using ih h'

theorem get_set_same (kvs : List (String × Json)) (k : String) (v : Json) :
    ((Json.obj kvs).set k v).get? k = some v := by
  rw [set_obj]
  cases h : kvs.any (fun p => p.1 == k)
  · simp only [Bool.false_eq_true, if_false, get_obj]; exact find_append_fresh kvs k v h
  · simp only [if_true, get_obj]; exact find_map_set kvs k v h

theorem find_map_other (kvs : List (String × Json)) (k k' : String) (v : Json) (hk : k' ≠ k) :
    (kvs.map (fun p => if p.1 == k then (k, v) else p)).find? (fun p => p.1 == k') =
      kvs.find? (fun p => p.1 == k') := by
  induction kvs with
  | nil => rfl
  | cons p rest ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases hp : p.1 = k
    · have e1 : (p.1 == k) = true := by simp [hp]
      have e2 : (k == k') = false := by simp [Ne.symm hk]
      have e3 : (p.1 == k') = false := by simp [hp, Ne.symm hk]
      simp only [e1, ite_true, e2, e3]
      exact ih
    · have e1 : (p.1 == k) = false := by simp [hp]
      simp only [e1, Bool.false_eq_true, ite_false]
      cases (p.1 == k') <;> first | rfl | exact ih

theorem find_append_other (kvs : List (String × Json)) (k k' : String) (v : Json) (hk : k' ≠ k) :
    ((kvs ++ [(k, v)]).find? (fun p => p.1 == k')).map (·.2) =
      (kvs.find? (fun p => p.1 == k')).map (·.2) := by
  induction kvs with
  | nil => simp [Ne.symm hk]
  | cons p rest ih =>
    by_cases hp : p.1 = k'
    · simp [hp]
    · simpa [hp] using ih

theorem get_set_other (kvs : List (String × Json)) (k k' : String) (v : Json) (h : k' ≠ k) :
    ((Json.obj kvs).set k v).get? k' = (Json.obj kvs).get? k' := by
  rw [set_obj]
  cases hc : kvs.any (fun p => p.1 == k)
  · simp only [Bool.false_eq_true, if_false, get_obj]; exact find_append_other kvs k k' v h
  · simp only [if_true, get_obj]; rw [find_map_other kvs k k' v h]

theorem get_del_other (kvs : List (String × Json)) (k k' : String) (h : k' ≠ k) :
    ((Json.obj kvs).del k).get? k' = (Json.obj kvs).get? k' := by
  rw [del_obj, get_obj, get_obj]
  congr 1
  induction kvs with
  | nil => rfl
  | cons p rest ih =>
    rw [List.filter_cons, List.find?_cons]
    by_cases hp : p.1 = k
    · have e1 : (!(p.1 == k)) = false := by simp [hp]
      have e3 : (p.1 == k') = false := by simp [hp, Ne.symm h]
      simp only [e1, Bool.false_eq_true, ite_false, e3]
      exact ih
    · have e1 : (!(p.1 == k)) = true := by simp [hp]
      simp only [e1, ite_true, List.find?_cons]
      cases (p.1 == k') <;> first | rfl | exact ih

/-- Deleting a key that was just added to an object without that key gives the object back. -/
theorem del_set_fresh (kvs : List (String × Json)) (k : String) (v : Json)
    (hk : kvs.all (fun p => p.1 != k) = true) :
    ((Json.obj kvs).set k v).del k = Json.obj kvs := by
  have hany : kvs.any (fun p => p.1 == k) = false := by
    rw [List.all_eq_true] at hk
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨p, hp, hpk⟩ := List.any_eq_true.mp h
    have := hk p hp
    simp_all
  simp only [set, hany, del, Bool.false_eq_true, if_false, List.filter_append]
  congr 1
  rw [List.filter_eq_self.mpr]
  · simp
  · intro p hp
    have := List.all_eq_true.mp hk p hp
    simpa using this

/-- Setting a key keeps other keys absent. -/
theorem set_keeps_absent (kvs : List (String × Json)) (k k' : String) (v : Json) (h : k' ≠ k)
    (hk : kvs.all (fun p => p.1 != k') = true) :
    ∃ l, (Json.obj kvs).set k v = .obj l ∧ l.all (fun p => p.1 != k') = true := by
  rw [set_obj]
  cases hc : kvs.any (fun p => p.1 == k)
  · refine ⟨_, rfl, ?_⟩
    simp only [List.all_append, hk, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    simpa using Ne.symm h
  · refine ⟨_, rfl, ?_⟩
    rw [List.all_eq_true] at hk ⊢
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    by_cases e : p.1 = k
    · have : (p.1 == k) = true := by simp [e]
      simp only [this, ite_true]
      simpa using Ne.symm h
    · have : (p.1 == k) = false := by simp [e]
      simp only [this, Bool.false_eq_true, ite_false]
      exact hk p hp

/-- Setting a key to the value it already has, in an object without duplicate keys, changes
nothing. -/
theorem set_self (kvs : List (String × Json)) (k : String) (v : Json)
    (hnd : (kvs.map (·.1)).Nodup) (hg : (Json.obj kvs).get? k = some v) :
    (Json.obj kvs).set k v = Json.obj kvs := by
  induction kvs with
  | nil => simp [get?] at hg
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd⟩ := hnd
    by_cases hp : p.1 = k
    · simp only [get?, List.find?_cons, hp, beq_self_eq_true, Option.map_some,
        Option.some.injEq] at hg
      simp only [set, List.any_cons, hp, beq_self_eq_true, Bool.true_or, if_true, List.map_cons,
        if_true]
      have hrest : rest.map (fun q => if q.1 == k then (k, v) else q) = rest := by
        conv => rhs; rw [← List.map_id rest]
        apply List.map_congr_left
        intro q hq
        have : q.1 ≠ k := by
          intro hqk; apply hnotin; rw [hp, ← hqk]; exact List.mem_map_of_mem hq
        have e : (q.1 == k) = false := by simp [this]
        simp only [e, Bool.false_eq_true, ite_false, id]
      rw [hrest]
      cases p
      simp_all
    · have hg' : (Json.obj rest).get? k = some v := by
        simpa [get?, List.find?_cons, hp] using hg
      have ih' := ih hnd hg'
      simp only [set] at ih' ⊢
      have hany : rest.any (fun q => q.1 == k) = true := by
        cases h : rest.any (fun q => q.1 == k) with
        | true => rfl
        | false =>
          simp only [h, Bool.false_eq_true, if_false] at ih'
          have : (Json.obj rest).get? k = none := by
            simp only [get?]
            rw [Option.map_eq_none_iff, List.find?_eq_none]
            intro x hx hxk
            have : rest.any (fun q => q.1 == k) = true := List.any_eq_true.mpr ⟨x, hx, hxk⟩
            simp_all
          simp_all
      simp only [hany, if_true] at ih'
      simp only [List.any_cons, hany, Bool.or_true, if_true, List.map_cons]
      have hpk : (p.1 == k) = false := by simpa using hp
      simp only [hpk, Bool.false_eq_true, if_false]
      injection ih' with ih'
      rw [ih']

end Json
end Owl2Verify.SemWeb.Full.VcDataIntegrity
