import Owl2Verify.SemWeb.Full.Did11.Syntax
/-!
# DID v1.1, Section 3: the recognisers equal the ABNF

`isDidL_iff` : `isDidL l = true ↔ Did l` (3.1) and `isDidUrlL_iff` : `isDidUrlL l = true ↔
DidUrl l` (3.2).  Also 5.1.3 ("the syntax does not include the ? character nor the #
character"): `did_no_query_fragment`.
-/

namespace Owl2Verify.SemWeb.Full.Did11

/-! ## Generic facts on `Star` and `Tok` -/

theorem Star.append {P : List Char → Prop} {a b : List Char} (ha : Star P a) (hb : Star P b) :
    Star P (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | cons hp _ ih => rw [List.append_assoc]; exact Star.cons hp ih

theorem Star.mono {P Q : List Char → Prop} (h : ∀ s, P s → Q s) {l : List Char}
    (hl : Star P l) : Star Q l := by
  induction hl with
  | nil => exact .nil
  | cons hp _ ih => exact .cons (h _ hp) ih

theorem Tok.mono {p q : Char → Bool} (h : ∀ c, p c = true → q c = true) {s : List Char} :
    Tok p s → Tok q s
  | .ch hc => .ch (h _ hc)
  | .pct h1 h2 => .pct h1 h2

theorem starTok_cons_ne {p : Char → Bool} {c : Char} {r : List Char} (hne : c ≠ '%') :
    starTok p (c :: r) = (p c && starTok p r) := by
  rw [starTok.eq_def]
  simp [hne]

theorem starTok_pct {p : Char → Bool} {h1 h2 : Char} {r : List Char} :
    starTok p ('%' :: h1 :: h2 :: r) = (isHEXDIG h1 && isHEXDIG h2 && starTok p r) := by
  rw [starTok.eq_def]
  simp

theorem starTok_pct0 {p : Char → Bool} : starTok p ['%'] = false := by
  rw [starTok.eq_def]; simp

theorem starTok_pct1 {p : Char → Bool} {h : Char} : starTok p ['%', h] = false := by
  rw [starTok.eq_def]; simp

theorem starTok_sound {p : Char → Bool} :
    ∀ n (l : List Char), l.length ≤ n → starTok p l = true → Star (Tok p) l := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    cases l with
    | nil => exact .nil
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl h
    match l with
    | [] => exact .nil
    | c :: r =>
      by_cases hc : c = '%'
      · subst hc
        match r with
        | h1 :: h2 :: r' =>
          simp only [starTok_pct, Bool.and_eq_true] at h
          obtain ⟨⟨a1, a2⟩, a3⟩ := h
          have := ih r' (by simp at hl; omega) a3
          exact (Star.cons (Tok.pct a1 a2) this : Star (Tok p) (['%', h1, h2] ++ r'))
        | [] => simp [starTok_pct0] at h
        | [_] => simp [starTok_pct1] at h
      · simp only [starTok_cons_ne hc, Bool.and_eq_true] at h
        obtain ⟨a1, a2⟩ := h
        exact (Star.cons (Tok.ch a1) (ih r (by simp at hl; omega) a2) : Star (Tok p) ([c] ++ r))

theorem starTok_complete {p : Char → Bool} (hp : p '%' = false) {l : List Char}
    (h : Star (Tok p) l) : starTok p l = true := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    cases ht with
    | @ch c hc =>
      have hne : c ≠ '%' := by intro e; subst e; rw [hp] at hc; cases hc
      simp [starTok_cons_ne hne, hc, ih]
    | pct h1 h2 => simp [starTok_pct, h1, h2, ih]

theorem starTok_iff {p : Char → Bool} (hp : p '%' = false) {l : List Char} :
    starTok p l = true ↔ Star (Tok p) l :=
  ⟨starTok_sound l.length l (Nat.le_refl _), starTok_complete hp⟩

theorem star_tok_chars {p : Char → Bool} {l : List Char} (h : Star (Tok p) l) :
    ∀ c ∈ l, p c = true ∨ c = '%' ∨ isHEXDIG c = true := by
  induction h with
  | nil => intro c hc; cases hc
  | cons ht _ ih =>
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · cases ht with
      | ch hp => simp at hc; subst hc; exact Or.inl hp
      | pct h1 h2 =>
        simp at hc
        rcases hc with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inr h2)
    · exact ih c hc

theorem star_singles {P : Char → Bool} :
    ∀ r : List Char, (∀ x ∈ r, P x = true) → Star (fun s => ∃ c, s = [c] ∧ P c = true) r
  | [], _ => .nil
  | c :: r, h =>
    (Star.cons ⟨c, rfl, h c (by simp)⟩ (star_singles r (fun x hx => h x (by simp [hx]))) :
      Star _ ([c] ++ r))

theorem star_singles_all {P : Char → Bool} {r : List Char}
    (h : Star (fun s => ∃ c, s = [c] ∧ P c = true) r) : ∀ x ∈ r, P x = true := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hs _ ih =>
    obtain ⟨c, rfl, hc⟩ := hs
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · simp at hx; subst hx; exact hc
    · exact ih x hx

/-! ## `splitFirst` -/

theorem splitFirst_append {q : Char → Bool} :
    ∀ (a b : List Char), (∀ c ∈ a, q c = false) →
      (b = [] ∨ ∃ c r, b = c :: r ∧ q c = true) → splitFirst q (a ++ b) = (a, b)
  | [], b, _, hb => by
    rcases hb with rfl | ⟨c, r, rfl, hc⟩
    · rfl
    · simp [splitFirst, hc]
  | c :: a, b, ha, hb => by
    have hc : q c = false := ha c (by simp)
    have ih := splitFirst_append a b (fun x hx => ha x (by simp [hx])) hb
    simp [splitFirst, hc, ih]

theorem splitFirst_spec {q : Char → Bool} :
    ∀ (l a b : List Char), splitFirst q l = (a, b) →
      l = a ++ b ∧ (∀ c ∈ a, q c = false) ∧ (b = [] ∨ ∃ c r, b = c :: r ∧ q c = true)
  | [], a, b, h => by
    simp [splitFirst] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | c :: l, a, b, h => by
    by_cases hc : q c = true
    · simp [splitFirst, hc] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simp, Or.inr ⟨c, l, rfl, hc⟩⟩
    · rcases hs : splitFirst q l with ⟨a', b'⟩
      simp [splitFirst, hc, hs] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨e, ha, hb⟩ := splitFirst_spec l a' b' hs
      refine ⟨by simp [e], ?_, hb⟩
      intro x hx
      simp at hx
      rcases hx with rfl | hx
      · simpa using hc
      · exact ha x hx

/-! ## 3.1 method-specific-id -/

theorem idchar_msid {s : List Char} (h : Idchar s) : Tok msidPlain s :=
  Tok.mono (fun c hc => by simp [msidPlain, hc]) h

theorem msidSeg_star {a : List Char} (h : Star MsidSeg a) : Star (Tok msidPlain) a := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih =>
    obtain ⟨x, hx, rfl⟩ := hs
    rw [List.append_assoc]
    exact Star.append (Star.mono (fun _ => idchar_msid) hx)
      (Star.cons (Tok.ch (by decide)) ih)

theorem tok_last {p : Char → Bool} (hp : p ':' = false) {s : List Char} (h : Tok p s) :
    ∃ c, s.getLast? = some c ∧ c ≠ ':' := by
  cases h with
  | @ch c hc => exact ⟨c, rfl, by intro e; subst e; rw [hp] at hc; cases hc⟩
  | @pct h1 h2 _ h2h => exact ⟨h2, rfl, by intro e; subst e; revert h2h; decide⟩

theorem star_last {p : Char → Bool} (hp : p ':' = false) {l : List Char} (h : Star (Tok p) l) :
    l.getLast? = none ∨ ∃ c, l.getLast? = some c ∧ c ≠ ':' := by
  induction h with
  | nil => left; rfl
  | cons ht _ ih =>
    rw [List.getLast?_append]
    rcases ih with h | ⟨c, hc, hne⟩
    · rw [h]; right; simpa using tok_last hp ht
    · rw [hc]; right; exact ⟨c, rfl, hne⟩

theorem msid_sound {l : List Char} (h : Msid l) : msidB l = true := by
  obtain ⟨a, b, rfl, ha, ⟨t, r, ht, hr, rfl⟩⟩ := h
  have hb : Star (Tok idPlain) (t ++ r) := Star.cons ht hr
  have hs : Star (Tok msidPlain) (a ++ (t ++ r)) :=
    Star.append (msidSeg_star ha) (Star.mono (fun _ => idchar_msid) hb)
  have hne : (t ++ r).getLast? ≠ none := by
    cases ht <;> simp
  rcases star_last (p := idPlain) (by decide) hb with h0 | ⟨c, hc, hcn⟩
  · exact absurd h0 hne
  · have e1 : starTok msidPlain (a ++ (t ++ r)) = true := starTok_complete (by decide) hs
    simp only [msidB, e1, Bool.true_and, lastNotColon, List.getLast?_append, hc, Option.some_or]
    simpa using hcn

theorem msid_decomp {l : List Char} (h : Star (Tok msidPlain) l) :
    ∃ a b, l = a ++ b ∧ Star MsidSeg a ∧ Star Idchar b := by
  induction h with
  | nil => exact ⟨[], [], rfl, .nil, .nil⟩
  | @cons t rest ht _ ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := ih
    have hcl : t = [':'] ∨ Idchar t := by
      cases ht with
      | @ch c hc =>
        by_cases e : c = ':'
        · left; rw [e]
        · right; exact .ch (by simp [msidPlain, e] at hc; exact hc)
      | pct h1 h2 => right; exact .pct h1 h2
    rcases hcl with rfl | hi
    · exact ⟨[':'] ++ a, b, by simp, Star.cons ⟨[], .nil, rfl⟩ ha, hb⟩
    · cases ha with
      | nil => exact ⟨[], t ++ b, by simp, .nil, Star.cons hi hb⟩
      | @cons s a' hs ha' =>
        obtain ⟨x, hx, rfl⟩ := hs
        exact ⟨(t ++ x ++ [':']) ++ a', b, by simp, Star.cons ⟨t ++ x, Star.cons hi hx, rfl⟩ ha', hb⟩

theorem msidSeg_last {a : List Char} (h : Star MsidSeg a) :
    a.getLast? = none ∨ a.getLast? = some ':' := by
  induction h with
  | nil => left; rfl
  | cons hs _ ih =>
    obtain ⟨x, _, rfl⟩ := hs
    rw [List.getLast?_append]
    rcases ih with h | h <;> simp [h]

theorem msid_complete {l : List Char} (h : msidB l = true) : Msid l := by
  simp only [msidB, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, b, rfl, ha, hb⟩ := msid_decomp ((starTok_iff (by decide)).1 h1)
  refine ⟨a, b, rfl, ha, ?_⟩
  cases hb with
  | nil =>
    exfalso
    simp only [List.append_nil] at h2
    rcases msidSeg_last ha with e | e <;> simp [lastNotColon, e] at h2
  | @cons t r ht hr => exact ⟨t, r, ht, hr, rfl⟩

theorem msidB_iff {l : List Char} : msidB l = true ↔ Msid l := ⟨msid_complete, msid_sound⟩

/-! ## 3.1 did -/

theorem methodName_chars {m : List Char} (h : MethodName m) :
    m ≠ [] ∧ ∀ c ∈ m, isMethodChar c = true := by
  obtain ⟨a, b, ⟨c, rfl, hc⟩, hb, rfl⟩ := h
  refine ⟨by simp, ?_⟩
  intro x hx
  simp at hx
  rcases hx with rfl | hx
  · exact hc
  · exact star_singles_all hb x hx

theorem methodName_of {m : List Char} (hne : m ≠ []) (hall : ∀ c ∈ m, isMethodChar c = true) :
    MethodName m := by
  match m, hne with
  | c :: r, _ =>
    exact ⟨[c], r, ⟨c, rfl, hall c (by simp)⟩,
      star_singles r (fun x hx => hall x (by simp [hx])), rfl⟩

theorem methodNameB_iff {m : List Char} : methodNameB m = true ↔ MethodName m := by
  constructor
  · intro h
    simp [methodNameB] at h
    exact methodName_of h.1 h.2
  · intro h
    obtain ⟨hne, hall⟩ := methodName_chars h
    simp [methodNameB]
    exact ⟨hne, hall⟩

theorem not_colon_of_method {c : Char} (h : isMethodChar c = true) : (c == ':') = false := by
  cases e : (c == ':')
  · rfl
  · simp at e; subst e; revert h; decide

theorem did_sound {l : List Char} (h : Did l) : isDidL l = true := by
  obtain ⟨m, i, rfl, hm, hi⟩ := h
  obtain ⟨hne, hall⟩ := methodName_chars hm
  have hsplit : splitFirst (· == ':') (m ++ ':' :: i) = (m, ':' :: i) :=
    splitFirst_append m _ (fun c hc => not_colon_of_method (hall c hc))
      (Or.inr ⟨':', i, rfl, by decide⟩)
  have hmb : methodNameB m = true := methodNameB_iff.2 hm
  show isDidL ('d' :: 'i' :: 'd' :: ':' :: (m ++ ':' :: i)) = true
  simp only [isDidL, hsplit, hmb, msid_sound hi, Bool.true_and]

theorem did_complete {l : List Char} (h : isDidL l = true) : Did l := by
  unfold isDidL at h
  split at h
  next rest =>
    rcases hs : splitFirst (· == ':') rest with ⟨m, r⟩
    obtain ⟨e, -, -⟩ := splitFirst_spec rest m r hs
    rw [hs] at h
    split at h
    next m' i heq =>
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Bool.and_eq_true] at h
      subst e
      exact ⟨m, i, rfl, methodNameB_iff.1 h.1, msid_complete h.2⟩
    next => simp at h
  next => simp at h

/-- 3.1: the recogniser equals the `did` ABNF rule. -/
theorem isDidL_iff {l : List Char} : isDidL l = true ↔ Did l := ⟨did_complete, did_sound⟩

/-! ## Character facts used for the DID URL split -/

theorem notIn3 {P Q : Char → Bool} (hq : ∀ c, Q c = true → c = '/' ∨ c = '?' ∨ c = '#')
    (h1 : P '/' = false) (h2 : P '?' = false) (h3 : P '#' = false) {c : Char}
    (hc : P c = true) : Q c = false := by
  cases e : Q c
  · rfl
  · rcases hq c e with rfl | rfl | rfl <;> simp_all

theorem notIn2 {P Q : Char → Bool} (hq : ∀ c, Q c = true → c = '?' ∨ c = '#')
    (h2 : P '?' = false) (h3 : P '#' = false) {c : Char}
    (hc : P c = true) : Q c = false := by
  cases e : Q c
  · rfl
  · rcases hq c e with rfl | rfl <;> simp_all

theorem notIn1 {P Q : Char → Bool} (hq : ∀ c, Q c = true → c = '#')
    (h3 : P '#' = false) {c : Char} (hc : P c = true) : Q c = false := by
  cases e : Q c
  · rfl
  · rw [hq c e] at hc; simp_all

theorem pathStart_cases (c : Char) (h : isPathStart c = true) : c = '/' ∨ c = '?' ∨ c = '#' := by
  simp [isPathStart] at h; rcases h with (h | h) | h <;> simp [h]

theorem queryStart_cases (c : Char) (h : isQueryStart c = true) : c = '?' ∨ c = '#' := by
  simp [isQueryStart] at h; exact h

theorem hash_cases (c : Char) (h : (c == '#') = true) : c = '#' := by
  simpa using h

theorem queryStart_pathStart {c : Char} (h : isQueryStart c = true) : isPathStart c = true := by
  simp [isQueryStart, isPathStart] at h ⊢; rcases h with h | h <;> simp [h]

/-- The characters of a DID are not `/`, `?` or `#`. -/
theorem did_chars {d : List Char} (h : Did d) : ∀ c ∈ d, isPathStart c = false := by
  obtain ⟨m, i, rfl, hm, hi⟩ := h
  have hmc := (methodName_chars hm).2
  have hic := star_tok_chars ((starTok_iff (p := msidPlain) (by decide)).1
    (by have := msid_sound hi; simp [msidB] at this; exact this.1))
  intro c hc
  have hc' : c ∈ ['d', 'i', 'd', ':'] ∨ c ∈ m ∨ c = ':' ∨ c ∈ i := by simpa [or_assoc] using hc
  rcases hc' with hc | hc | hc | hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · exact notIn3 (P := isMethodChar) pathStart_cases (by decide) (by decide) (by decide) (hmc c hc)
  · subst hc; decide
  · exact notIn3 (P := fun c => msidPlain c || c == '%' || isHEXDIG c) pathStart_cases
      (by decide) (by decide) (by decide) (by
        rcases hic c hc with h | h | h <;> simp [h])

/-- 5.1.3: "the syntax does not include the ? character nor the # character". -/
theorem did_no_query_fragment {l : List Char} (h : isDidL l = true) : '?' ∉ l ∧ '#' ∉ l := by
  have hc := did_chars (isDidL_iff.1 h)
  exact ⟨fun hm => by have := hc _ hm; revert this; decide,
         fun hm => by have := hc _ hm; revert this; decide⟩

/-! ## 3.2 path-abempty, query, fragment -/

theorem qf_tok {s : List Char} (h : QF s) : Tok qfPlain s := by
  rcases h with h | rfl | rfl
  · exact Tok.mono (fun c hc => by simp [qfPlain, hc]) h
  · exact .ch (by decide)
  · exact .ch (by decide)

theorem tok_qf {s : List Char} (h : Tok qfPlain s) : QF s := by
  cases h with
  | @ch c hc =>
    simp only [qfPlain, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with (hc | rfl) | rfl
    · exact Or.inl (.ch hc)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  | pct h1 h2 => exact Or.inl (.pct h1 h2)

theorem query_iff {l : List Char} : qfB l = true ↔ Query l := by
  rw [qfB, starTok_iff (by decide)]
  exact ⟨Star.mono (fun _ => tok_qf), Star.mono (fun _ => qf_tok)⟩

theorem query_no_hash {l : List Char} (h : Query l) : ∀ c ∈ l, (c == '#') = false := by
  have := star_tok_chars (Star.mono (fun _ => qf_tok) h)
  intro c hc
  exact notIn1 (P := fun c => qfPlain c || c == '%' || isHEXDIG c) hash_cases
    (by decide) (by rcases this c hc with h | h | h <;> simp [h])

theorem pathAbempty_star {l : List Char} (h : PathAbempty l) : Star (Tok pathPlain) l := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih =>
    obtain ⟨x, hx, rfl⟩ := hs
    have hx' : Star (Tok pathPlain) x :=
      Star.mono (fun _ => Tok.mono (fun c hc => by simp [pathPlain, hc])) hx
    have := Star.cons (Tok.ch (p := pathPlain) (c := '/') (by decide)) (Star.append hx' ih)
    simpa using this

theorem pathAbempty_head {l : List Char} (h : PathAbempty l) : l = [] ∨ ∃ r, l = '/' :: r := by
  cases h with
  | nil => exact Or.inl rfl
  | cons hs _ =>
    obtain ⟨x, _, rfl⟩ := hs
    exact Or.inr ⟨_, rfl⟩

theorem path_decomp {l : List Char} (h : Star (Tok pathPlain) l) :
    ∃ a b, l = a ++ b ∧ Segment a ∧ PathAbempty b := by
  induction h with
  | nil => exact ⟨[], [], rfl, .nil, .nil⟩
  | @cons t rest ht _ ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := ih
    have hcl : t = ['/'] ∨ Pchar t := by
      cases ht with
      | @ch c hc =>
        by_cases e : c = '/'
        · left; rw [e]
        · right; exact .ch (by simp [pathPlain, e] at hc; exact hc)
      | pct h1 h2 => right; exact .pct h1 h2
    rcases hcl with rfl | hp
    · exact ⟨[], ('/' :: a) ++ b, by simp, .nil, Star.cons ⟨a, ha, rfl⟩ hb⟩
    · exact ⟨t ++ a, b, by simp, Star.cons hp ha, hb⟩

theorem pathAbemptyB_iff {l : List Char} : pathAbemptyB l = true ↔ PathAbempty l := by
  constructor
  · intro h
    match l, h with
    | [], _ => exact .nil
    | c :: r, h =>
      simp only [pathAbemptyB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨a, b, e, ha, hb⟩ := path_decomp ((starTok_iff (by decide)).1 h2)
      cases a with
      | nil => simp only [List.nil_append] at e; rw [e]; exact hb
      | cons c' a' =>
        exfalso
        simp at e
        obtain ⟨rfl, -⟩ := e
        rcases star_tok_chars ha '/' (by simp) with h | h | h <;> revert h <;> decide
  · intro h
    have hs := pathAbempty_star h
    rcases pathAbempty_head h with rfl | ⟨r, rfl⟩
    · rfl
    · simp [pathAbemptyB, starTok_complete (by decide) hs]

theorem path_no_query {l : List Char} (h : PathAbempty l) : ∀ c ∈ l, isQueryStart c = false := by
  have := star_tok_chars (pathAbempty_star h)
  intro c hc
  exact notIn2 (P := fun c => pathPlain c || c == '%' || isHEXDIG c) queryStart_cases
    (by decide) (by decide) (by rcases this c hc with h | h | h <;> simp [h])

/-! ## 3.2 did-url -/

theorem qfPart_sound {q f : List Char} (hq : q = [] ∨ ∃ q', q = '?' :: q' ∧ Query q')
    (hf : f = [] ∨ ∃ f', f = '#' :: f' ∧ Fragment f') : qfPartB (q ++ f) = true := by
  rcases hq with rfl | ⟨q', rfl, hq'⟩
  · rcases hf with rfl | ⟨f', rfl, hf'⟩
    · rfl
    · simp [qfPartB, query_iff.2 hf']
  · have hs : splitFirst (· == '#') (q' ++ f) = (q', f) := by
      apply splitFirst_append _ _ (query_no_hash hq')
      rcases hf with rfl | ⟨f', rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨'#', f', rfl, by decide⟩
    have hfr : fragPartB f = true := by
      rcases hf with rfl | ⟨f', rfl, hf'⟩
      · rfl
      · simp [fragPartB, query_iff.2 hf']
    simp [qfPartB, hs, query_iff.2 hq', hfr]

theorem didUrl_sound {l : List Char} (h : DidUrl l) : isDidUrlL l = true := by
  obtain ⟨d, p, q, f, rfl, hd, hp, hq, hf⟩ := h
  have hqfH : q ++ f = [] ∨ ∃ c r, q ++ f = c :: r ∧ isQueryStart c = true := by
    rcases hq with rfl | ⟨q', rfl, _⟩
    · rcases hf with rfl | ⟨f', rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨'#', f', rfl, by decide⟩
    · exact Or.inr ⟨'?', q' ++ f, rfl, by decide⟩
  have h1 : splitFirst isPathStart (d ++ p ++ q ++ f) = (d, p ++ q ++ f) := by
    rw [show d ++ p ++ q ++ f = d ++ (p ++ q ++ f) by simp]
    apply splitFirst_append _ _ (did_chars hd)
    rcases pathAbempty_head hp with rfl | ⟨r, rfl⟩
    · rcases hqfH with h | ⟨c, r, h, hc⟩
      · left; simpa using h
      · right; exact ⟨c, r, by simpa using h, queryStart_pathStart hc⟩
    · right; exact ⟨'/', r ++ q ++ f, by simp, by decide⟩
  have h2 : splitFirst isQueryStart (p ++ q ++ f) = (p, q ++ f) := by
    rw [List.append_assoc]; exact splitFirst_append _ _ (path_no_query hp) hqfH
  unfold isDidUrlL
  simp only [h1, h2, did_sound hd, pathAbemptyB_iff.2 hp, qfPart_sound hq hf, Bool.true_and]

theorem didUrl_complete {l : List Char} (h : isDidUrlL l = true) : DidUrl l := by
  rcases h1 : splitFirst isPathStart l with ⟨d, r1⟩
  rcases h2 : splitFirst isQueryStart r1 with ⟨p, r2⟩
  obtain ⟨e1, -, -⟩ := splitFirst_spec _ _ _ h1
  obtain ⟨e2, -, -⟩ := splitFirst_spec _ _ _ h2
  unfold isDidUrlL at h
  simp only [h1, h2, Bool.and_eq_true] at h
  obtain ⟨⟨hd, hp⟩, hq⟩ := h
  have hd' := isDidL_iff.1 hd
  have hp' := pathAbemptyB_iff.1 hp
  subst e1; subst e2
  match r2, hq with
  | [], _ => exact ⟨d, p, [], [], by simp, hd', hp', Or.inl rfl, Or.inl rfl⟩
  | c :: r, hq =>
    by_cases hc : c = '?'
    · subst hc
      rcases h3 : splitFirst (· == '#') r with ⟨q', r3⟩
      obtain ⟨e3, -, -⟩ := splitFirst_spec _ _ _ h3
      simp [qfPartB, h3] at hq
      obtain ⟨hq1, hq2⟩ := hq
      subst e3
      match r3, hq2 with
      | [], _ => exact ⟨d, p, '?' :: q', [], by simp, hd', hp',
          Or.inr ⟨q', rfl, query_iff.1 hq1⟩, Or.inl rfl⟩
      | c' :: f', hq2 =>
        simp [fragPartB] at hq2
        obtain ⟨rfl, hf⟩ := hq2
        exact ⟨d, p, '?' :: q', '#' :: f', by simp, hd', hp',
          Or.inr ⟨q', rfl, query_iff.1 hq1⟩, Or.inr ⟨f', rfl, query_iff.1 hf⟩⟩
    · simp [qfPartB, hc] at hq
      obtain ⟨rfl, hf⟩ := hq
      exact ⟨d, p, [], '#' :: r, by simp, hd', hp', Or.inl rfl,
        Or.inr ⟨r, rfl, query_iff.1 hf⟩⟩

/-- 3.2: the recogniser equals the `did-url` ABNF rule. -/
theorem isDidUrlL_iff {l : List Char} : isDidUrlL l = true ↔ DidUrl l :=
  ⟨didUrl_complete, didUrl_sound⟩

/-- Every DID is a DID URL (empty path, no query, no fragment). -/
theorem did_is_didUrl {l : List Char} (h : isDidL l = true) : isDidUrlL l = true :=
  isDidUrlL_iff.2 ⟨l, [], [], [], by simp, isDidL_iff.1 h, .nil, Or.inl rfl, Or.inl rfl⟩

end Owl2Verify.SemWeb.Full.Did11
