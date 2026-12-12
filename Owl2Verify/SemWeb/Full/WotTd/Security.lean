import Owl2Verify.SemWeb.Full.WotTd.Constraints
/-!
  Owl2Verify.SemWeb.Full.WotTd.Security

  WoT Thing Description 1.1, the meaning of security configurations (5.3.3.1, 5.3.3.2,
  5.3.3.4, 6.3.4, 6.3.4.2): when a security scheme is satisfied, combos (allOf / oneOf), the
  "AND" of a `security` array and the "OR" of alternative forms; the general laws the document
  states ("the same semantics apply as in an allOf combination", "The oneOf combination is
  equivalent to using different security schemes on forms that are otherwise identical").
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- 5.3.3.1 "We say a security scheme is satisfied when all its requirements are met."  Whether a
Consumer meets the requirements of a non-combo scheme is outside the TD (`atomic`, by definition
name); a `nosec` scheme is always satisfied (5.3.3.2 "there is no authentication or other
mechanism required"); a combo is satisfied when all of its `allOf` and one of its `oneOf`
definitions are (5.3.3.4, Table 17).  An undefined name is never satisfied; fuel bounds the
nesting of combos ("including other ComboSecurityScheme definitions"). -/
def satisfied (defs : List (String × Json)) (atomic : String → Bool) : Nat → String → Bool
  | 0, _ => false
  | n + 1, nm =>
    match defs.find? (·.1 == nm) with
    | none => false
    | some d =>
      match d.2.strAt? "scheme" with
      | some "combo" =>
        (d.2.strsAt "allOf").all (satisfied defs atomic n) &&
        (match d.2.get? "oneOf" with
         | some _ => (d.2.strsAt "oneOf").any (satisfied defs atomic n)
         | none => true)
      | some "nosec" => true
      | _ => atomic nm

/-- Fuel for `satisfied`: one more than the number of definitions. -/
def secFuel (td : Json) : Nat := (secDefs td).length + 1

/-- Thing / form `security`: "Set of security definition names ... These must all be satisfied
for access to resources." -/
def securitySatisfied (td : Json) (atomic : String → Bool) (names : List String) : Bool :=
  names.all (satisfied (secDefs td) atomic (secFuel td))

/-- 6.3.4: access through a form uses its effective security (form-level `security` replaces the
Thing level). -/
def formAccessible (td : Json) (atomic : String → Bool) (f : Json) : Bool :=
  securitySatisfied td atomic (effectiveSecurity td f)

/-- 6.3.4.2 "the use of different security configurations within multiple forms provides a way to
combine security mechanisms in an "OR" fashion": an affordance is accessible when one of its
forms is. -/
def affordanceAccessible (td : Json) (atomic : String → Bool) (aff : Json) : Bool :=
  (aff.arrAt "forms").any (formAccessible td atomic)

/-- 5.3.3.4 "when multiple named security scheme definitions are listed in a security field the
same semantics apply as in an allOf combination": unfolding law for a combo with `allOf` only. -/
theorem satisfied_allOf (defs : List (String × Json)) (atomic : String → Bool) (n : Nat)
    (nm : String) (d : Json) (hfind : defs.find? (·.1 == nm) = some (nm, d))
    (hs : d.strAt? "scheme" = some "combo") (hno : d.get? "oneOf" = none) :
    satisfied defs atomic (n + 1) nm = (d.strsAt "allOf").all (satisfied defs atomic n) := by
  simp [satisfied, hfind, hs, hno]

/-- 5.3.3.4 "The oneOf combination is equivalent to using different security schemes on forms that
are otherwise identical": unfolding law for a combo with `oneOf` only. -/
theorem satisfied_oneOf (defs : List (String × Json)) (atomic : String → Bool) (n : Nat)
    (nm : String) (d : Json) (hfind : defs.find? (·.1 == nm) = some (nm, d))
    (hs : d.strAt? "scheme" = some "combo") (hall : d.strsAt "allOf" = [])
    (hone : (d.get? "oneOf").isSome = true) :
    satisfied defs atomic (n + 1) nm = (d.strsAt "oneOf").any (satisfied defs atomic n) := by
  cases h : d.get? "oneOf" with
  | none => simp [h] at hone
  | some v => simp [satisfied, hfind, hs, hall, h]

/-- Satisfaction is monotone in what the Consumer can do: more atomic capabilities never lose
access (there is no negation in the security language). -/
theorem satisfied_mono (defs : List (String × Json)) (a b : String → Bool)
    (hab : ∀ x, a x = true → b x = true) :
    ∀ n nm, satisfied defs a n nm = true → satisfied defs b n nm = true := by
  intro n
  induction n with
  | zero => intro nm h; simp [satisfied] at h
  | succ n ih =>
    intro nm h
    unfold satisfied at h ⊢
    cases hf : defs.find? (·.1 == nm) with
    | none => simp [hf] at h
    | some d =>
      simp only [hf] at h ⊢
      cases hs : d.2.strAt? "scheme" with
      | none => simp only [hs] at h ⊢; exact hab _ h
      | some s =>
        simp only [hs] at h ⊢
        split at h
        · simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
          refine ⟨fun x hx => ih x (h.1 x hx), ?_⟩
          cases ho : d.2.get? "oneOf" with
          | none => simp
          | some v =>
            have h2 := h.2
            simp only [ho, List.any_eq_true] at h2 ⊢
            obtain ⟨x, hx, hx2⟩ := h2
            exact ⟨x, hx, ih x hx2⟩
        · rfl
        · exact hab _ h

end Owl2Verify.SemWeb.Full.WotTd
