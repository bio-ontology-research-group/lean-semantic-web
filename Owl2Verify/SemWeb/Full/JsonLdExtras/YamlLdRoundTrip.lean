import Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLdRoundTrip

  YAML-LD 1.0 §2 Conformance ("can be transformed into a [JSON-LD11] representation, then back
  to a conforming YAML-LD document, without loss of semantic information") and §3.2 ("allow a
  JSON-LD document to be processed and serialized into YAML, and then back into JSON-LD,
  without losing any semantic information"): theorem `roundTrip` — loading the dump of any
  internal representation whose top level is a map, an array or null gives the same value
  back, with numbers in normal form (numerically equal).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd

open Owl2Verify.SemWeb.Full.JsonLdExtras

theorem attachMap {α β : Type} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.val) = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp

theorem toList_ofList (l : List Char) : (String.ofList l).toList = l := by
  simp

theorem showNat_cons (n : Nat) : ∃ c t, showNatL n = c :: t ∧ isDigitC c = true := by
  have h1 := showNat_ne_nil n
  have h2 := showNat_digits n
  cases h : showNatL n with
  | nil => exact absurd h h1
  | cons c t => exact ⟨c, t, rfl, h2 c (by rw [h]; exact List.mem_cons_self ..)⟩

theorem digit_ne {c : Char} (h : isDigitC c = true) (d : Char) (hd : isDigitC d = false) :
    c ≠ d := by
  intro e; subst e; rw [h] at hd; exact Bool.noConfusion hd

theorem parseDigits_show (n : Nat) : parseDigits (showNatL n) = some n := by
  unfold parseDigits
  have h1 := showNat_ne_nil n
  have h2 : (showNatL n).all isDigitC = true := List.all_eq_true.mpr (showNat_digits n)
  simp [h1, h2, readNat_showNat]

theorem parseInt10_show (i : Int) : parseInt10 (showIntL i) = some i := by
  unfold showIntL
  by_cases hi : i < 0
  · simp only [hi, ite_true, parseInt10, parseDigits_show]
    simp; omega
  · simp only [hi, ite_false]
    obtain ⟨c, t, h, hc⟩ := showNat_cons i.natAbs
    rw [h]
    have hm : c ≠ '-' := digit_ne hc '-' rfl
    have hp : c ≠ '+' := digit_ne hc '+' rfl
    simp only [parseInt10, hm, hp, ite_false]
    rw [← h, parseDigits_show]
    simp; omega

theorem showInt_noE (i : Int) : ∀ c ∈ showIntL i, c ≠ 'E' ∧ c ≠ 'e' ∧ c ≠ '.' := by
  intro c hc
  unfold showIntL at hc
  have hd : ∀ x ∈ showNatL i.natAbs, x ≠ 'E' ∧ x ≠ 'e' ∧ x ≠ '.' := by
    intro x hx
    have := showNat_digits i.natAbs x hx
    exact ⟨digit_ne this 'E' rfl, digit_ne this 'e' rfl, digit_ne this '.' rfl⟩
  split at hc
  · rcases List.mem_cons.mp hc with h | h
    · subst h; decide
    · exact hd c h
  · exact hd c hc

theorem splitFirst_notin (c : Char) (a : List Char) (h : ∀ x ∈ a, x ≠ c) :
    splitFirst c a = (a, none) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ c := h x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [splitFirst, hx, ih']

theorem splitFirst_app (c : Char) (a b : List Char) (h : ∀ x ∈ a, x ≠ c) :
    splitFirst c (a ++ c :: b) = (a, some b) := by
  induction a with
  | nil => simp [splitFirst]
  | cons x xs ih =>
    have hx : x ≠ c := h x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [splitFirst, hx, ih']

theorem map_noE (l : List Char) (h : ∀ x ∈ l, x ≠ 'E') :
    l.map (fun c => if c = 'E' then 'e' else c) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ 'E' := h x (List.mem_cons_self ..)
    simp [hx, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem parseMant_digits (n : Nat) : parseMant (showNatL n) = some (showNatL n, 0) := by
  unfold parseMant
  have hd : ∀ x ∈ showNatL n, x ≠ '.' := fun x hx =>
    digit_ne (showNat_digits n x hx) '.' rfl
  rw [splitFirst_notin '.' _ hd]
  have h1 := showNat_ne_nil n
  have h2 : (showNatL n).all isDigitC = true := List.all_eq_true.mpr (showNat_digits n)
  simp [h1, h2]

/-- The float text `m e k` is not an infinity or NaN pattern. -/
theorem notInfNan (n : Num) :
    isInfPat (showNumL n) = false ∧ isNanPat (showNumL n) = false := by
  unfold showNumL
  split
  · unfold showIntL
    split
    · obtain ⟨c, t, h, hc⟩ := showNat_cons n.m.natAbs
      rw [h]
      have h1 : c ≠ '.' := digit_ne hc '.' rfl
      simp [isInfPat, isNanPat, splitSign, h1]
    · obtain ⟨c, t, h, hc⟩ := showNat_cons n.m.natAbs
      rw [h]
      have h1 : c ≠ '.' := digit_ne hc '.' rfl
      have h2 : c ≠ '-' := digit_ne hc '-' rfl
      have h3 : c ≠ '+' := digit_ne hc '+' rfl
      simp [isInfPat, isNanPat, splitSign, h1, h2, h3]
  · unfold showIntL
    split
    · obtain ⟨c, t, h, hc⟩ := showNat_cons n.m.natAbs
      rw [h]
      have h1 : c ≠ '.' := digit_ne hc '.' rfl
      simp [isInfPat, isNanPat, splitSign, h1]
    · obtain ⟨c, t, h, hc⟩ := showNat_cons n.m.natAbs
      rw [h]
      have h1 : c ≠ '.' := digit_ne hc '.' rfl
      have h2 : c ≠ '-' := digit_ne hc '-' rfl
      have h3 : c ≠ '+' := digit_ne hc '+' rfl
      simp [isInfPat, isNanPat, splitSign, h1, h2, h3]

/-- Reading the dumped float text gives the normal form of the number. -/
theorem parseFloat_show (n : Num) (he : n.e ≠ 0) :
    parseFloat (showNumL n) = some (Num.mk' n.m n.e) := by
  unfold showNumL
  simp only [he, ite_false]
  have hE : ∀ x ∈ showIntL n.m ++ ['e'] ++ showIntL n.e, x ≠ 'E' := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | hx
    · exact (showInt_noE _ x hx).1
    · subst hx; decide
    · exact (showInt_noE _ x hx).1
  unfold parseFloat
  have hne : ∀ x ∈ showNatL n.m.natAbs, x ≠ 'e' := fun x hx =>
    digit_ne (showNat_digits _ x hx) 'e' rfl
  by_cases hm : n.m < 0
  · have hsm : showIntL n.m = '-' :: showNatL n.m.natAbs := by simp [showIntL, hm]
    rw [hsm] at hE ⊢
    have hs : splitSign ('-' :: showNatL n.m.natAbs ++ ['e'] ++ showIntL n.e)
        = (true, showNatL n.m.natAbs ++ ['e'] ++ showIntL n.e) := by
      simp [splitSign]
    rw [hs]
    have hE' : ∀ x ∈ showNatL n.m.natAbs ++ ['e'] ++ showIntL n.e, x ≠ 'E' := by
      intro x hx; apply hE
      simp only [List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    simp only
    rw [map_noE _ hE', List.append_assoc, List.singleton_append,
      splitFirst_app 'e' _ _ hne]
    simp only [parseMant_digits, parseInt10_show, readNat_showNat]
    simp only [ite_true, Int.sub_zero, Int.natCast_zero]
    congr 2
    omega
  · have hsm : showIntL n.m = showNatL n.m.natAbs := by simp [showIntL, hm]
    rw [hsm] at hE ⊢
    obtain ⟨c, t, h, hc⟩ := showNat_cons n.m.natAbs
    have h2 : c ≠ '-' := digit_ne hc '-' rfl
    have h3 : c ≠ '+' := digit_ne hc '+' rfl
    have hs : splitSign (showNatL n.m.natAbs ++ ['e'] ++ showIntL n.e)
        = (false, showNatL n.m.natAbs ++ ['e'] ++ showIntL n.e) := by
      rw [h]; simp [splitSign, h2, h3]
    rw [hs]
    simp only
    rw [map_noE _ hE, List.append_assoc, List.singleton_append,
      splitFirst_app 'e' _ _ hne]
    simp only [parseMant_digits, parseInt10_show, readNat_showNat]
    simp only [Bool.false_eq_true, ite_false, Int.sub_zero, Int.natCast_zero]
    congr 2
    omega

/-- Loading a dumped number gives its normal form. -/
theorem basicScalar_num (n : Num) :
    basicBuilder.scalar (resolveScalarTag (if n.e = 0 then some tagInt else some tagFloat) true
      (String.ofList (if n.e = 0 then showIntL n.m else showNumL n)))
      (String.ofList (if n.e = 0 then showIntL n.m else showNumL n))
    = .ok (.num (Num.mk' n.m n.e)) := by
  by_cases he : n.e = 0
  · simp only [he, ite_true, resolveScalarTag, basicBuilder, basicScalar, coreScalar,
      toList_ofList]
    simp [tagNull, tagBool, tagInt, parseCoreInt, parseInt10_show, Num.ofInt]
  · simp only [he, ite_false, resolveScalarTag, basicBuilder, basicScalar, coreScalar,
      toList_ofList]
    have ⟨h1, h2⟩ := notInfNan n
    simp [tagNull, tagBool, tagInt, tagFloat, h1, h2, parseFloat_show n he]

mutual
/-- Loading a dumped node returns the normalised value and leaves the environments alone
(the dump produces no anchors). -/
theorem load_dump (j : Json) (s : Env Json × List (String × SNode)) :
    loadNode basicBuilder (dumpNode j) s = .ok (normNums j, s) := by
  match j with
  | .null => simp [dumpNode, loadNode, resolveScalarTag, basicBuilder, basicScalar,
      coreScalar, openAnchor, closeAnchor, normNums, resolvePlain, isNullPat, tagNull]
  | .bool true => simp [dumpNode, loadNode, resolveScalarTag, basicBuilder, basicScalar,
      coreScalar, openAnchor, closeAnchor, normNums, resolvePlain, isNullPat, boolPat,
      tagNull, tagBool]
  | .bool false => simp [dumpNode, loadNode, resolveScalarTag, basicBuilder, basicScalar,
      coreScalar, openAnchor, closeAnchor, normNums, resolvePlain, isNullPat, boolPat,
      tagNull, tagBool]
  | .num n =>
    have h := basicScalar_num n
    by_cases he : n.e = 0
    · simp only [he, ite_true] at h
      simp only [dumpNode, he, ite_true, loadNode, h, openAnchor, closeAnchor]
      simp [normNums, he]
    · simp only [he, ite_false] at h
      simp only [dumpNode, he, ite_false, loadNode, h, openAnchor, closeAnchor]
      simp [normNums]
  | .str x => simp [dumpNode, loadNode, resolveScalarTag, basicBuilder, basicScalar,
      coreScalar, openAnchor, closeAnchor, normNums, tagNull, tagBool, tagInt, tagFloat, tagStr]
  | .arr xs =>
    simp only [dumpNode, loadNode, openAnchor, closeAnchor, load_dumpList xs s]
    simp [basicBuilder, normNums, normList_eq]
  | .obj kvs =>
    simp only [dumpNode, loadNode, openAnchor, closeAnchor, load_dumpEntries kvs s]
    simp [basicBuilder, normNums, normEntries_eq]
/-- List case. -/
theorem load_dumpList (xs : List Json) (s : Env Json × List (String × SNode)) :
    loadList basicBuilder (dumpList xs) s = .ok (xs.map normNums, s) := by
  match xs with
  | [] => simp [dumpList, loadList]
  | x :: xs =>
    simp only [dumpList, loadList, load_dump x s, load_dumpList xs s]
    simp
/-- Entry case. -/
theorem load_dumpEntries (kvs : List (String × Json)) (s : Env Json × List (String × SNode)) :
    loadEntries basicBuilder (dumpEntries kvs) s = .ok (kvs.map (fun p => (p.1, normNums p.2)), s) := by
  match kvs with
  | [] => simp [dumpEntries, loadEntries]
  | (k, v) :: kvs =>
    have hk : keyNodeTag s.2 (SNode.scalar none none false k) = some tagStr := rfl
    have hl : loadNode basicBuilder (SNode.scalar none none false k) s = .ok (.str k, s) := by
      simp [loadNode, resolveScalarTag, basicBuilder, basicScalar, coreScalar, openAnchor,
        closeAnchor, tagNull, tagBool, tagInt, tagFloat, tagStr]
    simp only [dumpEntries, loadEntries, hk, ne_eq, not_true_eq_false, ite_false, hl,
      load_dump v s, load_dumpEntries kvs s]
    simp [basicBuilder]
/-- `normNums` on arrays. -/
theorem normList_eq (xs : List Json) :
    (xs.attach.map (fun ⟨x, _⟩ => normNums x)) = xs.map normNums := by
  simp
/-- `normNums` on maps. -/
theorem normEntries_eq (kvs : List (String × Json)) :
    (kvs.attach.map (fun ⟨p, _⟩ => (p.1, normNums p.2))) = kvs.map (fun p => (p.1, normNums p.2)) := by
  exact attachMap kvs (fun p => (p.1, normNums p.2))
end

/-- §2 / §3.2 round trip: for an internal representation whose top level is a map, an array or
null (§4.4), loading its dump gives the same value (numbers numerically equal, in normal
form). -/
theorem roundTrip (j : Json) (htop : match j with | .obj _ | .arr _ | .null => True | _ => False) :
    loadDoc basicBuilder (dumpNode j) = .ok (normNums j) := by
  unfold loadDoc
  have hl := load_dump j ([], [])
  have ht : topLevelTree (dumpNode j) = true := by
    match j, htop with
    | .obj _, _ => rfl
    | .arr _, _ => rfl
    | .null, _ => rfl
  simp [ht, hl]

/-- §4.4.1 for a dumped single-document stream. -/
theorem roundTripStream (j : Json)
    (htop : match j with | .obj _ | .arr _ | .null => True | _ => False) :
    streamProcess basicBuilder .null (dumpStream [j]) = .ok (normNums j) := by
  simp [dumpStream, streamProcess, roundTrip j htop]

end Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd
