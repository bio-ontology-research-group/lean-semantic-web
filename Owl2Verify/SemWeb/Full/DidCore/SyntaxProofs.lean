import Owl2Verify.SemWeb.Full.DidCore.Syntax
/-!
# DID Core v1.0, Section 3: the recognisers agree with the ABNF

`isDidL_iff` : `isDidL s = true ↔ DidRule s` (3.1) and `isDidUrlL_iff` :
`isDidUrlL s = true ↔ DidUrlRule s` (3.2), together with the agreement of each component
recogniser with its ABNF rule (`methodName_iff`, `msid_iff`, `path_iff`, `query_iff`,
`fragment_iff`).
-/

namespace Owl2Verify.SemWeb.Full.DidCore

/-! ## Generic facts on `Star`, `Unit1`, `pctOk` -/

theorem star_append {P : List Char → Prop} {a b : List Char} (ha : Star P a) (hb : Star P b) :
    Star P (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | cons hx _ ih => rw [List.append_assoc]; exact Star.cons hx ih

theorem star_mono {P Q : List Char → Prop} (h : ∀ s, P s → Q s) {s : List Char}
    (hs : Star P s) : Star Q s := by
  induction hs with
  | nil => exact Star.nil
  | cons hx _ ih => exact Star.cons (h _ hx) ih

theorem star_congr {P Q : List Char → Prop} (h : ∀ s, P s ↔ Q s) (s : List Char) :
    Star P s ↔ Star Q s :=
  ⟨star_mono (fun s => (h s).1), star_mono (fun s => (h s).2)⟩

theorem star_one {P : List Char → Prop} {a : List Char} (h : P a) : Star P a :=
  (List.append_nil a) ▸ Star.cons h Star.nil

theorem star_single_iff (q : Char → Bool) (s : List Char) :
    Star (Single q) s ↔ s.all q = true := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons ha _ ih =>
      obtain ⟨c, rfl, hc⟩ := ha
      simp [hc, ih]
  · induction s with
    | nil => intro _; exact Star.nil
    | cons c r ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact Star.cons (a := [c]) ⟨c, rfl, h.1⟩ (ih h.2)

theorem unit1_mono {p q : Char → Bool} (h : ∀ c, p c = true → q c = true) {s : List Char}
    (hs : Unit1 p s) : Unit1 q s := by
  cases hs with
  | plain hc => exact Unit1.plain (h _ hc)
  | pct he => exact Unit1.pct he

theorem pctOk_pct (p : Char → Bool) (a b : Char) (r : List Char) :
    pctOk p ('%' :: a :: b :: r) = (isHEXDIG a && isHEXDIG b && pctOk p r) := by
  simp [pctOk]

theorem pctOk_ne (p : Char → Bool) {c : Char} (r : List Char) (hc : c ≠ '%') :
    pctOk p (c :: r) = (p c && pctOk p r) := by
  conv => lhs; unfold pctOk
  simp [hc]

theorem pctOk_of_star {p : Char → Bool} (hp : p '%' = false) {s : List Char}
    (h : Star (Unit1 p) s) : pctOk p s = true := by
  induction h with
  | nil => rfl
  | @cons a b hu _ ih =>
    cases hu with
    | @plain c hc =>
      have hne : c ≠ '%' := by
        intro e; subst e; rw [hp] at hc; exact Bool.false_ne_true hc
      show pctOk p (c :: b) = true
      rw [pctOk_ne p _ hne, hc, ih]; rfl
    | pct he =>
      cases he with
      | @mk x y h1 h2 =>
        show pctOk p ('%' :: x :: y :: b) = true
        rw [pctOk_pct, h1, h2, ih]; rfl

theorem star_of_pctOk {p : Char → Bool} : ∀ (s : List Char), pctOk p s = true → Star (Unit1 p) s
  | [], _ => Star.nil
  | c :: r, h => by
    by_cases hc : c = '%'
    · subst hc
      match r, h with
      | a :: b :: r', h =>
        rw [pctOk_pct] at h
        simp only [Bool.and_eq_true] at h
        exact Star.cons (a := ['%', a, b]) (Unit1.pct (PctEncoded.mk h.1.1 h.1.2))
          (star_of_pctOk r' h.2)
      | [], h => simp [pctOk] at h
      | [_], h => simp [pctOk] at h
    · rw [pctOk_ne p _ hc] at h
      simp only [Bool.and_eq_true] at h
      exact Star.cons (a := [c]) (Unit1.plain h.1) (star_of_pctOk r h.2)

theorem pctOk_iff {p : Char → Bool} (hp : p '%' = false) (s : List Char) :
    pctOk p s = true ↔ Star (Unit1 p) s :=
  ⟨star_of_pctOk s, pctOk_of_star hp⟩

/-- Every character of a `Star (Unit1 p)` word is in `p`, `%`, or a `HEXDIG`. -/
theorem star_unit1_chars {p : Char → Bool} {s : List Char} (h : Star (Unit1 p) s) :
    ∀ c ∈ s, p c = true ∨ c = '%' ∨ isHEXDIG c = true := by
  induction h with
  | nil => intro c hc; cases hc
  | cons hu _ ih =>
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · cases hu with
      | @plain d hp => simp at hc; subst hc; exact Or.inl hp
      | pct he =>
        cases he with
        | mk h1 h2 =>
          simp at hc
          rcases hc with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inr h2)
    · exact ih c hc

/-! ## `lastC` -/

theorem lastC_append (a b : List Char) (hb : b ≠ []) : lastC (a ++ b) = lastC b := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    show lastC (x :: (a ++ b)) = lastC b
    cases h : a ++ b with
    | nil => simp_all
    | cons y t => show lastC (y :: t) = lastC b; rw [← h]; exact ih

theorem lastC_unit_idchar {u : List Char} (h : IdChar u) : u ≠ [] ∧ lastC u ≠ some ':' := by
  cases h with
  | @plain c hc =>
    refine ⟨by simp, ?_⟩
    simp only [lastC]
    intro e; injection e with e; subst e; exact absurd hc (by decide)
  | pct he =>
    cases he with
    | @mk a b h1 h2 =>
      refine ⟨by simp, ?_⟩
      simp only [lastC]
      intro e; injection e with e; subst e; exact absurd h2 (by decide)

theorem lastC_star_idchar {b : List Char} (h : Star IdChar b) : lastC b ≠ some ':' := by
  induction h with
  | nil => simp [lastC]
  | @cons u b' hu _ ih =>
    by_cases hb : b' = []
    · subst hb; simpa using (lastC_unit_idchar hu).2
    · rw [lastC_append _ _ hb]; exact ih

theorem lastC_star_group {a : List Char} (h : Star MsidGroup a) : a = [] ∨ lastC a = some ':' := by
  induction h with
  | nil => exact Or.inl rfl
  | @cons g a' hg _ ih =>
    obtain ⟨x, _, rfl⟩ := hg
    right
    rcases ih with rfl | ih
    · simp only [List.append_nil]; rw [lastC_append _ _ (by simp)]; rfl
    · have : a' ≠ [] := by intro e; subst e; simp [lastC] at ih
      rw [lastC_append _ _ this]; exact ih

/-! ## `method-name` -/

theorem methodName_iff (m : List Char) : MethodName m ↔ methodNameOk m = true := by
  unfold MethodName Plus methodNameOk MethodChar
  constructor
  · rintro ⟨a, b, ⟨c, rfl, hc⟩, hb, rfl⟩
    have := (star_single_iff _ b).1 hb
    simp [hc, this]
  · intro h
    cases m with
    | nil => simp at h
    | cons c r =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact ⟨[c], r, ⟨c, rfl, h.2.1⟩, (star_single_iff _ r).2 h.2.2, rfl⟩

/-! ## `method-specific-id` -/

theorem msidPlain_pct : msidPlain '%' = false := by decide

theorem idchar_to_u {u : List Char} (h : IdChar u) : Unit1 msidPlain u :=
  unit1_mono (fun c hc => by simp [msidPlain, hc]) h

theorem msid_decomp {s : List Char} (h : Star (Unit1 msidPlain) s) :
    ∃ a b, Star MsidGroup a ∧ Star IdChar b ∧ s = a ++ b := by
  induction h with
  | nil => exact ⟨[], [], Star.nil, Star.nil, rfl⟩
  | @cons u s' hu _ ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := ih
    have hcls : IdChar u ∨ u = [':'] := by
      cases hu with
      | @plain c hc =>
        simp only [msidPlain, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with hc | rfl
        · exact Or.inl (Unit1.plain hc)
        · exact Or.inr rfl
      | pct he => exact Or.inl (Unit1.pct he)
    rcases hcls with hid | rfl
    · cases ha with
      | nil => exact ⟨[], u ++ b, Star.nil, Star.cons hid hb, by simp⟩
      | @cons g a' hg ha' =>
        obtain ⟨x, hx, rfl⟩ := hg
        exact ⟨(u ++ x ++ [':']) ++ a', b,
          Star.cons ⟨u ++ x, Star.cons hid hx, rfl⟩ ha', hb, by simp⟩
    · exact ⟨[':'] ++ a, b, Star.cons ⟨[], Star.nil, rfl⟩ ha, hb, by simp⟩

theorem msid_iff (i : List Char) : MethodSpecificId i ↔ msidOk i = true := by
  unfold MethodSpecificId msidOk
  constructor
  · rintro ⟨a, b, ha, ⟨u, b', hu, hb', rfl⟩, rfl⟩
    have hU : Star (Unit1 msidPlain) (a ++ (u ++ b')) := by
      refine star_append ?_ (star_append (star_one (idchar_to_u hu)) (star_mono (fun _ => idchar_to_u) hb'))
      clear hu hb'
      induction ha with
      | nil => exact Star.nil
      | cons hg _ ih =>
        obtain ⟨x, hx, rfl⟩ := hg
        exact star_append (star_append (star_mono (fun _ => idchar_to_u) hx)
          (star_one (Unit1.plain (by decide)))) ih
    have hne : u ≠ [] := (lastC_unit_idchar hu).1
    have hlast : lastC (a ++ (u ++ b')) ≠ some ':' := by
      rw [lastC_append _ _ (by simp [hne])]
      exact lastC_star_idchar (Star.cons hu hb')
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq]
    refine ⟨⟨by simp [hne], (pctOk_iff msidPlain_pct _).2 hU⟩, hlast⟩
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hne, hok⟩, hlast⟩ := h
    obtain ⟨a, b, ha, hb, rfl⟩ := msid_decomp ((pctOk_iff msidPlain_pct _).1 hok)
    cases hb with
    | nil =>
      exfalso
      rcases lastC_star_group ha with rfl | hl
      · simp at hne
      · simp at hlast; exact hlast hl
    | cons hu hb' => exact ⟨a, _, ha, ⟨_, _, hu, hb', rfl⟩, rfl⟩

/-! ## `path-abempty`, `query`, `fragment` -/

theorem pathPlain_pct : pathPlain '%' = false := by decide
theorem qfPlain_pct : qfPlain '%' = false := by decide

theorem pchar_to_path {u : List Char} (h : PChar u) : Unit1 pathPlain u :=
  unit1_mono (fun c hc => by simp [pathPlain, hc]) h

theorem path_decomp {r : List Char} (h : Star (Unit1 pathPlain) r) :
    ∃ g rest, Segment g ∧ PathAbempty rest ∧ r = g ++ rest := by
  induction h with
  | nil => exact ⟨[], [], Star.nil, Star.nil, rfl⟩
  | @cons u r' hu _ ih =>
    obtain ⟨g, rest, hg, hrest, rfl⟩ := ih
    have hcls : PChar u ∨ u = ['/'] := by
      cases hu with
      | @plain c hc =>
        simp only [pathPlain, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with hc | rfl
        · exact Or.inl (Unit1.plain hc)
        · exact Or.inr rfl
      | pct he => exact Or.inl (Unit1.pct he)
    rcases hcls with hp | rfl
    · exact ⟨u ++ g, rest, Star.cons hp hg, hrest, by simp⟩
    · exact ⟨[], ('/' :: g) ++ rest, Star.nil, Star.cons ⟨g, hg, rfl⟩ hrest, by simp⟩

theorem path_star {p : List Char} (h : PathAbempty p) :
    Star (Unit1 pathPlain) p ∧ (p = [] ∨ ∃ r, p = '/' :: r) := by
  induction h with
  | nil => exact ⟨Star.nil, Or.inl rfl⟩
  | cons hs _ ih =>
    obtain ⟨g, hg, rfl⟩ := hs
    refine ⟨?_, Or.inr ⟨_, rfl⟩⟩
    exact star_append (Star.cons (a := ['/']) (Unit1.plain (by decide))
      (star_mono (fun _ => pchar_to_path) hg)) ih.1

theorem path_iff (p : List Char) : PathAbempty p ↔ pathOk p = true := by
  constructor
  · intro h
    obtain ⟨hs, hh⟩ := path_star h
    unfold pathOk
    rw [(pctOk_iff pathPlain_pct p).2 hs]
    rcases hh with rfl | ⟨r, rfl⟩ <;> rfl
  · intro h
    unfold pathOk at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hh, hok⟩ := h
    match p, hh, hok with
    | [], _, _ => exact Star.nil
    | c :: r, hh, hok =>
      simp only [beq_iff_eq] at hh
      subst hh
      have hr : pctOk pathPlain r = true := by
        rw [pctOk_ne pathPlain r (by decide)] at hok
        simpa [show pathPlain '/' = true by decide] using hok
      obtain ⟨g, rest, hg, hrest, rfl⟩ := path_decomp ((pctOk_iff pathPlain_pct r).1 hr)
      exact Star.cons (a := '/' :: g) ⟨g, hg, rfl⟩ hrest

theorem qfchar_iff (s : List Char) : QFChar s ↔ Unit1 qfPlain s := by
  unfold QFChar
  constructor
  · rintro (h | rfl | rfl)
    · exact unit1_mono (fun c hc => by simp [qfPlain, hc]) h
    · exact Unit1.plain (by decide)
    · exact Unit1.plain (by decide)
  · intro h
    cases h with
    | @plain c hc =>
      simp only [qfPlain, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with (hc | rfl) | rfl
      · exact Or.inl (Unit1.plain hc)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | pct he => exact Or.inl (Unit1.pct he)

theorem query_iff (q : List Char) : Query q ↔ qfOk q = true := by
  unfold Query qfOk
  rw [star_congr qfchar_iff, pctOk_iff qfPlain_pct]

theorem fragment_iff (f : List Char) : Fragment f ↔ qfOk f = true := query_iff f

/-! ## `takeWhile` / `dropWhile` and `stripPrefix` -/

theorem tw_dw (p : Char → Bool) (s : List Char) : s.takeWhile p ++ s.dropWhile p = s :=
  List.takeWhile_append_dropWhile

theorem dw_head (p : Char → Bool) : ∀ (s : List Char),
    s.dropWhile p = [] ∨ ∃ c r, s.dropWhile p = c :: r ∧ p c = false
  | [] => Or.inl rfl
  | c :: r => by
    by_cases h : p c = true
    · simp only [List.dropWhile_cons, h, if_true]; exact dw_head p r
    · simp only [List.dropWhile_cons, h]; exact Or.inr ⟨c, r, rfl, by simpa using h⟩

theorem tw_all (p : Char → Bool) : ∀ (s : List Char), ∀ c ∈ s.takeWhile p, p c = true
  | [], c, hc => by cases hc
  | d :: r, c, hc => by
    by_cases h : p d = true
    · simp only [List.takeWhile_cons, h, if_true, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact h
      · exact tw_all p r c hc
    · simp [List.takeWhile_cons, h] at hc

theorem tw_dw_append (p : Char → Bool) : ∀ (x y : List Char), (∀ c ∈ x, p c = true) →
    (∀ c r, y = c :: r → p c = false) →
    (x ++ y).takeWhile p = x ∧ (x ++ y).dropWhile p = y
  | [], [], _, _ => by simp
  | [], c :: r, _, hy => by
    have := hy c r rfl
    simp [List.takeWhile_cons, List.dropWhile_cons, this]
  | d :: x, y, hx, hy => by
    have hd : p d = true := hx d (by simp)
    have ih := tw_dw_append p x y (fun c hc => hx c (by simp [hc])) hy
    simp [List.takeWhile_cons, List.dropWhile_cons, hd, ih.1, ih.2]

theorem stripPrefix_append : ∀ (pre s : List Char), stripPrefix pre (pre ++ s) = some s
  | [], _ => rfl
  | c :: p, s => by simp [stripPrefix, stripPrefix_append p s]

theorem stripPrefix_some : ∀ (pre s r : List Char), stripPrefix pre s = some r → s = pre ++ r
  | [], s, r, h => by simp [stripPrefix] at h; simp [h]
  | _ :: _, [], r, h => by simp [stripPrefix] at h
  | c :: p, d :: s, r, h => by
    simp only [stripPrefix] at h
    split at h
    · rename_i e; subst e; simp [stripPrefix_some p s r h]
    · cases h

/-! ## The split is sound -/

theorem notQF_false {c : Char} (h : notQF c = false) : c = '?' ∨ c = '#' := by
  by_cases h1 : c = '?'
  · exact Or.inl h1
  · by_cases h2 : c = '#'
    · exact Or.inr h2
    · simp [notQF, h1, h2] at h

theorem notHash_false {c : Char} (h : notHash c = false) : c = '#' := by
  by_cases h1 : c = '#'
  · exact h1
  · simp [notHash, h1] at h

theorem notColon_false {c : Char} (h : notColon c = false) : c = ':' := by
  by_cases h1 : c = ':'
  · exact h1
  · simp [notColon, h1] at h

theorem splitTail_sound (r3 : List Char) :
    r3 = (splitTail r3).1 ++ optQ (splitTail r3).2.1 ++ optF (splitTail r3).2.2 := by
  have e := tw_dw notQF r3
  unfold splitTail
  generalize List.takeWhile notQF r3 = w at e ⊢
  rcases dw_head notQF r3 with h | ⟨c, r5, h, hc⟩
  · rw [h] at e ⊢
    simp only [optQ, optF, List.append_nil]
    simpa using e.symm
  · rw [h] at e ⊢
    rcases notQF_false hc with rfl | rfl
    · simp only [↓reduceIte]
      have e2 := tw_dw notHash r5
      generalize List.takeWhile notHash r5 = w2 at e2 ⊢
      rcases dw_head notHash r5 with h2 | ⟨c2, f, h2, hc2⟩
      · rw [h2] at e2 ⊢
        simp only [optQ, optF, List.append_nil] at e2 ⊢
        subst e2; exact e.symm
      · rw [h2] at e2 ⊢
        have := notHash_false hc2; subst this
        simp only [optQ, optF]
        subst e2; rw [← e]; simp
    · simp only [show ('#' = '?') = False by decide, ↓reduceIte, optQ, optF, List.nil_append]
      simpa using e.symm

theorem split_sound {s : List Char} {u : DidUrlParts} (h : splitDidUrl s = some u) :
    s = u.render := by
  unfold splitDidUrl at h
  cases hr : stripPrefix didPrefix s with
  | none => simp only [hr] at h; cases h
  | some r =>
    simp only [hr] at h
    have hs := stripPrefix_some _ _ _ hr
    have e := tw_dw notColon r
    rcases dw_head notColon r with h2 | ⟨c, r2, h2, hc⟩
    · simp only [h2] at h; cases h
    · simp only [h2, Option.some.injEq] at h
      rw [h2] at e
      subst h
      have := notColon_false hc; subst this
      have e3 := tw_dw msidChar r2
      have et := splitTail_sound (r2.dropWhile msidChar)
      simp only [DidUrlParts.render]
      generalize List.takeWhile notColon r = m1 at e ⊢
      generalize List.takeWhile msidChar r2 = i at e3 ⊢
      generalize List.dropWhile msidChar r2 = d at e3 et ⊢
      generalize splitTail d = t at et ⊢
      subst hs; subst e; subst e3; subst et
      simp

/-! ## Character facts used for completeness -/

theorem msid_chars {i : List Char} (h : MethodSpecificId i) : ∀ c ∈ i, msidChar c = true := by
  have hu := (pctOk_iff msidPlain_pct i).1 ((msid_iff i).1 h |> fun h => by
    simp only [msidOk, Bool.and_eq_true] at h; exact h.1.2)
  intro c hc
  rcases star_unit1_chars hu c hc with h1 | rfl | h1
  · simp [msidChar, h1]
  · decide
  · simp [msidChar, h1]

theorem path_chars {p : List Char} (h : PathAbempty p) : ∀ c ∈ p, notQF c = true := by
  intro c hc
  rcases star_unit1_chars (path_star h).1 c hc with h1 | rfl | h1
  · simp only [notQF, Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor <;> (intro e; subst e; exact absurd h1 (by decide))
  · decide
  · simp only [notQF, Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor <;> (intro e; subst e; exact absurd h1 (by decide))

theorem query_chars {q : List Char} (h : Query q) : ∀ c ∈ q, notHash c = true := by
  have hu := (star_congr qfchar_iff q).1 h
  intro c hc
  rcases star_unit1_chars hu c hc with h1 | rfl | h1
  · simp only [notHash, bne_iff_ne, ne_eq]; intro e; subst e; exact absurd h1 (by decide)
  · decide
  · simp only [notHash, bne_iff_ne, ne_eq]; intro e; subst e; exact absurd h1 (by decide)

theorem methodName_chars {m : List Char} (h : MethodName m) : ∀ c ∈ m, notColon c = true := by
  have := (methodName_iff m).1 h
  simp only [methodNameOk, Bool.and_eq_true, List.all_eq_true] at this
  intro c hc
  have h1 := this.2 c hc
  simp only [notColon, bne_iff_ne, ne_eq]; intro e; subst e; exact absurd h1 (by decide)

/-! ## The split is complete -/

theorem splitTail_complete (p : List Char) (q f : Option (List Char))
    (hp : ∀ c ∈ p, notQF c = true)
    (hq : ∀ x, q = some x → ∀ c ∈ x, notHash c = true) :
    splitTail (p ++ optQ q ++ optF f) = (p, q, f) := by
  have hy : ∀ c r, optQ q ++ optF f = c :: r → notQF c = false := by
    intro c r h
    cases q with
    | some x => simp [optQ] at h; rw [← h.1]; decide
    | none =>
      cases f with
      | none => simp [optQ, optF] at h
      | some y => simp [optQ, optF] at h; rw [← h.1]; decide
  have ⟨t1, t2⟩ := tw_dw_append notQF p (optQ q ++ optF f) hp hy
  unfold splitTail
  rw [List.append_assoc, t2, t1]
  cases q with
  | some x =>
    have hy2 : ∀ c r, optF f = c :: r → notHash c = false := by
      intro c r h; cases f with
      | none => simp [optF] at h
      | some y => simp [optF] at h; rw [← h.1]; decide
    have ⟨u1, u2⟩ := tw_dw_append notHash x (optF f) (hq x rfl) hy2
    simp only [optQ, List.cons_append, ↓reduceIte, u1, u2]
    cases f <;> rfl
  | none =>
    cases f with
    | none => rfl
    | some y => simp [optQ, optF]

theorem split_complete (m i p : List Char) (q f : Option (List Char))
    (hm : MethodName m) (hi : MethodSpecificId i) (hp : PathAbempty p)
    (hq : ∀ x, q = some x → Query x) :
    splitDidUrl (didPrefix ++ m ++ [':'] ++ i ++ p ++ optQ q ++ optF f) =
      some { method := m, msid := i, path := p, query := q, fragment := f } := by
  unfold splitDidUrl
  have e1 : didPrefix ++ m ++ [':'] ++ i ++ p ++ optQ q ++ optF f =
      didPrefix ++ (m ++ (':' :: (i ++ (p ++ optQ q ++ optF f)))) := by simp
  rw [e1, stripPrefix_append]
  have ⟨a1, a2⟩ := tw_dw_append notColon m (':' :: (i ++ (p ++ optQ q ++ optF f)))
    (methodName_chars hm) (by intro c r h; injection h with h; subst h; decide)
  simp only [a2]
  have hrest : ∀ c r, p ++ optQ q ++ optF f = c :: r → msidChar c = false := by
    intro c r h
    rcases (path_star hp).2 with rfl | ⟨r', rfl⟩
    · cases q with
      | some x => simp [optQ] at h; rw [← h.1]; decide
      | none =>
        cases f with
        | none => simp [optQ, optF] at h
        | some y => simp [optQ, optF] at h; rw [← h.1]; decide
    · simp at h; rw [← h.1]; decide
  have ⟨b1, b2⟩ := tw_dw_append msidChar i (p ++ optQ q ++ optF f) (msid_chars hi) hrest
  rw [a1, b1, b2, splitTail_complete p q f (path_chars hp)
    (fun x hx => query_chars (hq x hx))]

/-! ## Main theorems -/

theorem parts_rule {u : DidUrlParts} (h : u.ok = true) :
    MethodName u.method ∧ MethodSpecificId u.msid ∧ PathAbempty u.path ∧
      (∀ x, u.query = some x → Query x) ∧ (∀ x, u.fragment = some x → Fragment x) := by
  unfold DidUrlParts.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨(methodName_iff _).2 h1, (msid_iff _).2 h2, (path_iff _).2 h3, ?_, ?_⟩
  · intro x hx; rw [hx] at h4; exact (query_iff x).2 h4
  · intro x hx; rw [hx] at h5; exact (fragment_iff x).2 h5

/-- 3.2: the executable recogniser accepts exactly the words of the `did-url` ABNF rule. -/
theorem isDidUrlL_iff (s : List Char) : isDidUrlL s = true ↔ DidUrlRule s := by
  constructor
  · intro h
    unfold isDidUrlL at h
    split at h
    · cases h
    · rename_i u hu
      obtain ⟨hm, hi, hp, hq, hf⟩ := parts_rule h
      refine ⟨didPrefix ++ u.method ++ [':'] ++ u.msid, u.path, optQ u.query, optF u.fragment,
        ⟨_, _, hm, hi, rfl⟩, hp, ?_, ?_, ?_⟩
      · cases hx : u.query with
        | none => exact Or.inl rfl
        | some x => exact Or.inr ⟨x, hq x hx, rfl⟩
      · cases hx : u.fragment with
        | none => exact Or.inl rfl
        | some x => exact Or.inr ⟨x, hf x hx, rfl⟩
      · rw [split_sound hu]; rfl
  · rintro ⟨d, p, qq, ff, ⟨m, i, hm, hi, rfl⟩, hp, hq, hf, rfl⟩
    obtain ⟨q, rfl, hq'⟩ : ∃ q, qq = optQ q ∧ ∀ x, q = some x → Query x := by
      rcases hq with rfl | ⟨t, ht, rfl⟩
      · exact ⟨none, rfl, by simp⟩
      · exact ⟨some t, rfl, by simp [ht]⟩
    obtain ⟨f, rfl, hf'⟩ : ∃ f, ff = optF f ∧ ∀ x, f = some x → Fragment x := by
      rcases hf with rfl | ⟨t, ht, rfl⟩
      · exact ⟨none, rfl, by simp⟩
      · exact ⟨some t, rfl, by simp [ht]⟩
    unfold isDidUrlL
    rw [split_complete m i p q f hm hi hp hq']
    unfold DidUrlParts.ok
    simp only [(methodName_iff m).1 hm, (msid_iff i).1 hi, (path_iff p).1 hp, Bool.true_and]
    cases q with
    | none =>
      cases f with
      | none => rfl
      | some y => exact (fragment_iff y).1 (hf' y rfl)
    | some x =>
      cases f with
      | none => simpa using (query_iff x).1 (hq' x rfl)
      | some y => simp [(query_iff x).1 (hq' x rfl), (fragment_iff y).1 (hf' y rfl)]

/-- 3.1: the executable recogniser accepts exactly the words of the `did` ABNF rule. -/
theorem isDidL_iff (s : List Char) : isDidL s = true ↔ DidRule s := by
  constructor
  · intro h
    unfold isDidL at h
    split at h
    · cases h
    · rename_i u hu
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hok, hp⟩, hq⟩, hf⟩ := h
      obtain ⟨hm, hi, _, _, _⟩ := parts_rule hok
      refine ⟨u.method, u.msid, hm, hi, ?_⟩
      rw [split_sound hu]
      simp only [DidUrlParts.render]
      have : u.path = [] := by simpa using hp
      rw [this]
      cases hx : u.query with
      | some _ => rw [hx] at hq; cases hq
      | none =>
        cases hy : u.fragment with
        | some _ => rw [hy] at hf; cases hf
        | none => simp [optQ, optF]
  · rintro ⟨m, i, hm, hi, rfl⟩
    have := split_complete m i [] none none hm hi Star.nil (by simp)
    simp only [optQ, optF, List.append_nil] at this
    unfold isDidL
    rw [this]
    unfold DidUrlParts.ok
    simp [(methodName_iff m).1 hm, (msid_iff i).1 hi, pathOk, pctOk]

theorem isDid_iff (s : String) : isDid s = true ↔ DidRule s.toList := isDidL_iff _

theorem isDidUrl_iff (s : String) : isDidUrl s = true ↔ DidUrlRule s.toList := isDidUrlL_iff _

/-- Every DID is a DID URL (3.2 "builds on the did scheme"). -/
theorem didRule_didUrl {s : List Char} (h : DidRule s) : DidUrlRule s :=
  ⟨s, [], [], [], h, Star.nil, Or.inl rfl, Or.inl rfl, by simp⟩

end Owl2Verify.SemWeb.Full.DidCore
