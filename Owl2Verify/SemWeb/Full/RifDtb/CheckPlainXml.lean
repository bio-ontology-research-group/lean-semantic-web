import Owl2Verify.SemWeb.Full.RifDtb.Validation

/-!
  Owl2Verify.SemWeb.Full.RifDtb.CheckPlainXml
  Executable checks of XMLLiteral and PlainLiteral (Sec. 4.9, 4.10): the examples of the document and of the XPath functions the
  built-ins are adapted from, and structural theorems.
-/
set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.RifDtb
namespace Validation

/-! ## 4.9 - 4.10 -/

example : okP "XMLLiteral-equal" [lx .xmlLiteral "<a/>", lx .xmlLiteral "<a/>"] true = true := by decide +kernel
example : okP "XMLLiteral-equal" [lx .xmlLiteral "<a/>", lx .xmlLiteral "<b/>"] false = true := by decide +kernel
example : okP "XMLLiteral-not-equal" [lx .xmlLiteral "<a/>", lx .xmlLiteral "<b/>"] true = true := by decide +kernel
example : unspecP "XMLLiteral-equal" [os "<a/>", lx .xmlLiteral "<a/>"] = true := by decide +kernel
example : okF "PlainLiteral-from-string-lang" [os "abc", os "en"] (lx .plainLiteral "abc@en") = true := by decide +kernel
example : unspecF "PlainLiteral-from-string-lang" [os "abc", os "not a tag"] = true := by decide +kernel
example : okF "string-from-PlainLiteral" [lx .plainLiteral "abc@en"] (os "abc") = true := by decide +kernel
example : okF "string-from-PlainLiteral" [os "abc"] (os "abc") = true := by decide +kernel
example : okF "lang-from-PlainLiteral" [lx .plainLiteral "abc@en"] (os "en") = true := by decide +kernel
example : okF "lang-from-PlainLiteral" [os "abc"] (os "") = true := by decide +kernel
example : okF "PlainLiteral-compare" [lx .plainLiteral "abc@en", lx .plainLiteral "abd@en"] (oi (-1)) = true := by decide +kernel
example : okF "PlainLiteral-compare" [os "b", os "a"] (oi 1) = true := by decide +kernel
/-- different language tags: unspecified -/
example : unspecF "PlainLiteral-compare" [lx .plainLiteral "abc@en", lx .plainLiteral "abd@de"] = true := by decide +kernel
example : okF "PlainLiteral-length" [lx .plainLiteral "abc@en"] (oi 3) = true := by decide +kernel
example : okP "matches-language-range" [lx .plainLiteral "abc@en-US", os "en"] true = true := by decide +kernel
example : okP "matches-language-range" [lx .plainLiteral "abc@en", os "en-US"] false = true := by decide +kernel
example : okP "matches-language-range" [lx .plainLiteral "abc@de", os "en"] false = true := by decide +kernel
example : okP "matches-language-range" [os "abc", os "en"] false = true := by decide +kernel


end Validation
end Owl2Verify.SemWeb.Full.RifDtb
