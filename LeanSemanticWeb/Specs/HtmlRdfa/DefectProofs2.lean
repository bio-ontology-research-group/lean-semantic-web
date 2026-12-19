import LeanSemanticWeb.Specs.HtmlRdfa.ChecksHtml

/-!
# HTML+RDFa examples 4 and 6: defect statements (batch d14)

XMAP-18 (the audit filed it under DirectMapping, but it is about the XML literals of the
HTML+RDFa examples 4 and 6, transcribed in `HtmlRdfa/ChecksHtml.lean`).
-/

namespace LeanSemanticWeb.Specs.HtmlRdfa.DefectProofs2

open LeanSemanticWeb.Specs.HtmlRdfa LeanSemanticWeb.Specs.HtmlRdfa.ChecksHtml

/-- `n` occurs in `h`. Own helper. -/
def hasInfix (n h : Str) : Bool := (List.range (h.length + 1)).any fun i => n.isPrefixOf (h.drop i)

/-- The lexical form of the first literal of a graph. Own helper. -/
def firstLex (g : Graph) : Str :=
  match g with
  | ⟨_, _, .lit (.typed l _)⟩ :: _ => l
  | _ => []

/-- XMAP-18, HTML+RDFa Examples 4 and 6 (3.4): the printed XML literals are not in Canonical XML
    form.  Example 4 lists the attributes of a `rect` in source order (`width` before `height`,
    where canonical order puts `height` first) and writes empty elements with `/>`, which
    Canonical XML never does (Example 6 prints its empty element as `<fb:user …></fb:user>`).
    The printed Example 4 is the very graph the module's serialiser output equals
    (`chk_ex3_holds`).  Own helper `firstLex`. -/
theorem xmap_18_example4_not_canonical :
    chk_ex3 = true ∧
    hasInfix (hs% " width=\"300\" height=\"100\" ") (firstLex ex4) = true ∧
    hasInfix (hs% "\"/>") (firstLex ex4) = true ∧
    hasInfix (hs% "\"/>") ex6Printed = false ∧
    hasInfix (hs% "></fb:user>") ex6Printed = true := by
  decide +kernel

/-- XMAP-18, Example 6 (3.4): the printed literal drops the text "The User" that the markup of
    Example 5 contains; the transcribed processor keeps it.  (The core of this statement is the
    existing `chk_ex5_holds`; here only the text content is made explicit.) -/
theorem xmap_18_example6_drops_text :
    hasInfix (hs% "The User") ex6Printed = false ∧
    hasInfix (hs% "The User") (firstLex ex6) = true ∧
    (run ex5).contains ⟨ir docIRI, hs% "http://example.org/vocab#markup",
        .lit (.typed ex6Printed rdfXMLLiteral)⟩ = false := by
  decide +kernel

end LeanSemanticWeb.Specs.HtmlRdfa.DefectProofs2
