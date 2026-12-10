import Owl2Verify.SemWeb.Full.RifDtb.Validation

/-!
  Owl2Verify.SemWeb.Full.RifDtb.CheckStrings
  Executable checks of booleans and strings (Sec. 4.6, 4.7): the examples of the document and of the XPath functions the
  built-ins are adapted from, and structural theorems.
-/
set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.RifDtb
namespace Validation

/-! ## 4.6 Booleans -/

example : okF "not" [.val (.bool true)] (.val (.bool false)) = true := by decide +kernel
example : unspecF "not" [oi 1] = true := by decide +kernel
example : okP "boolean-equal" [.val (.bool true), .val (.bool true)] true = true := by decide +kernel
example : okP "boolean-less-than" [.val (.bool false), .val (.bool true)] true = true := by decide +kernel
example : okP "boolean-less-than" [.val (.bool true), .val (.bool true)] false = true := by decide +kernel
example : okP "boolean-greater-than" [.val (.bool true), .val (.bool false)] true = true := by decide +kernel

/-! ## 4.7 Strings (F&O Section 7 examples) -/

example : okF "compare" [os "abc", os "abd"] (oi (-1)) = true := by decide +kernel
example : okF "compare" [os "abc", os "abc"] (oi 0) = true := by decide +kernel
example : okF "compare" [os "b", os "a"] (oi 1) = true := by decide +kernel
/-- a collation argument is outside the domain: its domain is empty -/
example : unspecF "compare" [os "abc", os "abc", os "http://c"] = true := by decide +kernel
example : okF "concat" [os "un", os "grateful"] (os "ungrateful") = true := by decide +kernel
example : okF "concat" [oi 1, os "x", .val (.bool true)] (os "1xtrue") = true := by decide +kernel
example : okF "string-join" [os "a", os "b", os "c", os "-"] (os "a-b-c") = true := by decide +kernel
example : okF "string-join" [os "a", os "-"] (os "a") = true := by decide +kernel
example : okF "substring" [os "motor car", oi 6] (os " car") = true := by decide +kernel
example : okF "substring" [os "metadata", oi 4, oi 3] (os "ada") = true := by decide +kernel
example : okF "substring" [os "12345", lx .decimal "1.5", lx .decimal "2.6"] (os "234") = true := by decide +kernel
example : okF "substring" [os "12345", oi 0, oi 3] (os "12") = true := by decide +kernel
example : okF "substring" [os "12345", oi 5, oi (-3)] (os "") = true := by decide +kernel
example : okF "substring" [os "12345", oi (-3), oi 5] (os "1") = true := by decide +kernel
example : okF "substring" [os "12345", lx .double "NaN", oi 3] (os "") = true := by decide +kernel
example : okF "substring" [os "12345", oi 1, lx .double "NaN"] (os "") = true := by decide +kernel
example : okF "substring" [os "12345", oi (-42), lx .double "INF"] (os "12345") = true := by decide +kernel
example : okF "substring" [os "12345", lx .double "-INF", lx .double "INF"] (os "") = true := by decide +kernel
example : okF "string-length" [os "abcd"] (oi 4) = true := by decide +kernel
example : okF "string-length" [os ""] (oi 0) = true := by decide +kernel
example : okF "upper-case" [os "abCd0"] (os "ABCD0") = true := by decide +kernel
example : okF "lower-case" [os "ABc!D"] (os "abc!d") = true := by decide +kernel
example : okF "encode-for-uri" [os "100% organic"] (os "100%25%20organic") = true := by decide +kernel
example : okF "encode-for-uri" [os "http://www.example.com/00/Weather/CA/Los%20Angeles#ocean"]
    (os "http%3A%2F%2Fwww.example.com%2F00%2FWeather%2FCA%2FLos%2520Angeles%23ocean") = true := by decide +kernel
example : okF "iri-to-uri" [os "http://www.example.com/~bébé"] (os "http://www.example.com/~b%C3%A9b%C3%A9") = true := by decide +kernel
example : okF "escape-html-uri" [os "http://www.example.com/00/Weather/CA/Los Angeles#ocean"]
    (os "http://www.example.com/00/Weather/CA/Los Angeles#ocean") = true := by decide +kernel
example : okF "escape-html-uri" [os "é"] (os "%C3%A9") = true := by decide +kernel
example : okF "substring-before" [os "tattoo", os "attoo"] (os "t") = true := by decide +kernel
example : okF "substring-before" [os "tattoo", os "tatto"] (os "") = true := by decide +kernel
example : okF "substring-before" [os "abc", os ""] (os "") = true := by decide +kernel
example : okF "substring-after" [os "tattoo", os "tat"] (os "too") = true := by decide +kernel
example : okF "substring-after" [os "tattoo", os ""] (os "tattoo") = true := by decide +kernel
example : okF "substring-after" [os "tattoo", os "xyz"] (os "") = true := by decide +kernel
example : okP "contains" [os "tattoo", os "t"] true = true := by decide +kernel
example : okP "contains" [os "tattoo", os "z"] false = true := by decide +kernel
example : okP "contains" [os "abc", os ""] true = true := by decide +kernel
example : okP "starts-with" [os "tattoo", os "tat"] true = true := by decide +kernel
example : okP "starts-with" [os "tattoo", os "att"] false = true := by decide +kernel
example : okP "ends-with" [os "tattoo", os "too"] true = true := by decide +kernel
example : okP "ends-with" [os "tattoo", os "tat"] false = true := by decide +kernel
example : unspecP "contains" [os "a", oi 1] = true := by decide +kernel
/-- regular expressions go through the engine parameter; test engine = literal patterns -/
example : okP "matches" [os "abracadabra", os "cad"] true = true := by decide +kernel
example : okF "replace" [os "abracadabra", os "cad", os "X"] (os "abraXabra") = true := by decide +kernel
example : unspecF "replace" [os "abc", os "b", os "x", os "z"] = true := by decide +kernel  -- invalid flag

/-- `fn:compare` is antisymmetric on code points. -/
theorem cpCmp_swap : ∀ a b : CS, cpCmp a b = (cpCmp b a).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [cpCmp]
    by_cases h1 : x.toNat < y.toNat
    · have h : ¬ y.toNat < x.toNat := by omega
      have h' : ¬ y.toNat > x.toNat ↔ False := by simp; omega
      simp [h1, h]
    · by_cases h2 : x.toNat > y.toNat
      · have h : y.toNat < x.toNat := h2
        simp [h1, h2, h]
      · have e : x.toNat = y.toNat := by omega
        have h3 : ¬ y.toNat < x.toNat := by omega
        have h4 : ¬ y.toNat > x.toNat := by omega
        simp [h1, h2, h3, h4]
        exact cpCmp_swap xs ys


end Validation
end Owl2Verify.SemWeb.Full.RifDtb
