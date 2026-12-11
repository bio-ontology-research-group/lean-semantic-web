import Owl2Verify.SemWeb.Full.Rdfc10.Core

/-!
  Owl2Verify.SemWeb.Full.Rdfc10.Utf8

  §3.2 "Unicode code point order ... Note that for UTF-8 encoded strings, comparing the byte
  sequences gives the same result as code point order."

  The UTF-8 encoding scheme (Unicode §3.9, Table 3-6, RFC 3629 §3) is transcribed for code
  points up to U+10FFFF, and the note is proved for all strings of such code points: the
  lexicographic order of the byte sequences (the same function `cpLt`, applied to bytes) equals
  the code point order of the strings.
-/

namespace Owl2Verify.SemWeb.Full.Rdfc10

/-- UTF-8 encoding of one code point (RFC 3629 §3):
    U+0000-007F: 0xxxxxxx; U+0080-07FF: 110xxxxx 10xxxxxx;
    U+0800-FFFF: 1110xxxx 10xxxxxx 10xxxxxx; U+10000-10FFFF: 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx. -/
def utf8 (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]

/-- UTF-8 encoding of a string. -/
def utf8Encode (s : Str) : List Nat := s.flatMap utf8

example : utf8Encode (str "aé€😀") =
    [0x61, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80] := by decide

/-- One code point against another, followed by arbitrary bytes: the first difference of the
    encodings decides, in the direction of the code points. -/
theorem cpLt_utf8_append (x y : Nat) (hx : x ≤ 0x10FFFF) (hy : y ≤ 0x10FFFF) (X Y : List Nat) :
    cpLt (utf8 x ++ X) (utf8 y ++ Y) =
      (if x < y then true else if y < x then false else cpLt X Y) := by
  unfold utf8
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    simp only [List.cons_append, List.nil_append, cpLt] <;> (repeat' split) <;>
    first | rfl | omega

theorem utf8_ne_nil (x : Nat) : utf8 x ≠ [] := by
  unfold utf8; split <;> (try split) <;> (try split) <;> simp

/-- §3.2 Note, proved: for strings of code points up to U+10FFFF, comparing the UTF-8 byte
    sequences gives the same result as code point order. -/
theorem utf8_order_eq_codepoint_order :
    ∀ s t : Str, s.all (· ≤ 0x10FFFF) = true → t.all (· ≤ 0x10FFFF) = true →
      cpLt (utf8Encode s) (utf8Encode t) = cpLt s t
  | [], [], _, _ => rfl
  | [], b :: bs, _, _ => by
    simp only [utf8Encode, List.flatMap_cons, List.flatMap_nil]
    cases h : utf8 b with
    | nil => exact absurd h (utf8_ne_nil b)
    | cons _ _ => simp [cpLt]
  | a :: as, [], _, _ => by
    simp only [utf8Encode, List.flatMap_cons, List.flatMap_nil]
    cases h : utf8 a with
    | nil => exact absurd h (utf8_ne_nil a)
    | cons _ _ => simp [cpLt]
  | a :: as, b :: bs, hs, ht => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs ht
    simp only [utf8Encode, List.flatMap_cons]
    rw [cpLt_utf8_append a b hs.1 ht.1]
    have ih := utf8_order_eq_codepoint_order as bs hs.2 ht.2
    simp only [utf8Encode] at ih
    rw [ih]
    simp only [cpLt]

/-- The pair from the original check (U+FF61 vs U+1F600, whose UTF-16 order is the reverse). -/
example : cpLt (utf8Encode [0xFF61]) (utf8Encode [0x1F600]) = true := by decide

end Owl2Verify.SemWeb.Full.Rdfc10
