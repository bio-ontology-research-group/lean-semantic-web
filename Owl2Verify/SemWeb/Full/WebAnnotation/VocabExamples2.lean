import Owl2Verify.SemWeb.Full.WebAnnotation.VocabExamples
/-!
# The remaining class examples of the vocabulary (completion pass, December 2026)

`VocabExamples` encodes Examples 1, 2, 3, 5, 7, 10, 11, 15, 16 of Vocabulary 2.1 (and 19, 26, 66, 67).
This file adds the other class examples of 2.1, Examples 4, 6, 8, 9, 12, 13, 14, 17, and Example 45
(`oa:textDirection`, 2.2.28), written as graphs exactly as printed (a bare Turtle integer is an
`xsd:integer`, a quoted string an `xsd:string`, `[ ... ]` a blank node).

Expected results, from the printed text:
* Example 13 writes `oa:start 412 ; oa:end 795` (bare integers), so the datatype clauses of Model 4.2.5
  and the ranges `xsd:nonNegativeInteger` are violated (as for Example 5, Observation 17).
* Examples 6 and 45 write `oa:textDirection oa:ltr`; the individuals are `oa:ltrDirection`,
  `oa:rtlDirection`, `oa:autoDirection` (Observation 13), so the clause of Model 3.2.1 ("MUST be one of the
  directions") is violated. The vocabulary's range line (`oa:Direction`) does not catch it: RDFS only
  entails that `oa:ltr` is a `oa:Direction`.
* The others violate no MUST-level clause of the model and satisfy every "Required Predicates" line.
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

def vex4 : Graph := [tT "http://example.org/anno4" (oa "Annotation"),
  tI "http://example.org/anno4" (oa "hasBody") "http://example.org/comment1",
  tI "http://example.org/anno4" (oa "styledBy") "http://example.org/style1",
  tB "http://example.org/anno4" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/document1",
  bS "t" (oa "styleClass") "red",
  tT "http://example.org/style1" (oa "CssStyle")]

def vex6 : Graph := [tT "http://example.org/anno6" (oa "Annotation"),
  tB "http://example.org/anno6" (oa "hasBody") "b",
  bS "b" rdfValue "This is a comment", bS "b" (dce "language") "en", bS "b" (dce "format") "text/plain",
  bI "b" (oa "textDirection") (oa "ltr"),
  tI "http://example.org/anno6" (oa "hasTarget") "http://example.org/page1"]

def vex8 : Graph := [tT "http://example.org/anno8" (oa "Annotation"),
  tI "http://example.org/anno8" (oa "hasBody") "http://example.org/description1",
  tB "http://example.org/anno8" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/target1",
  bB "t" (oa "hasState") "s", bT "s" (oa "HttpRequestState"), bS "s" rdfValue "Accept: application/pdf"]

def vex9 : Graph := [tT "http://example.org/anno9" (oa "Annotation"),
  tI "http://example.org/anno9" (oa "hasBody") "http://example.org/description1",
  tI "http://example.org/anno9" (oa "hasTarget") "http://example.com/resource1",
  tI "http://example.org/anno9" (oa "motivatedBy") (oa "describing")]

def vex12 : Graph := [tT "http://example.org/anno12" (oa "Annotation"),
  tI "http://example.org/anno12" (oa "hasBody") "http://example.org/road1",
  tB "http://example.org/anno12" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/map1",
  bB "t" (oa "hasSelector") "s", bT "s" (oa "SvgSelector"), bS "s" rdfValue "<svg:svg> ... </svg:svg>"]

def vex13 : Graph := [tT "http://example.org/anno13" (oa "Annotation"),
  tI "http://example.org/anno13" (oa "hasBody") "http://example.org/review1",
  tB "http://example.org/anno13" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/ebook1",
  bB "t" (oa "hasSelector") "s", bT "s" (oa "TextPositionSelector"),
  bN "s" (oa "start") 412, bN "s" (oa "end") 795]

def vex14 : Graph := [tT "http://example.org/anno14" (oa "Annotation"),
  tI "http://example.org/anno14" (oa "hasBody") "http://example.org/comment1",
  tB "http://example.org/anno14" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/page1",
  bB "t" (oa "hasSelector") "s", bT "s" (oa "TextQuoteSelector"),
  bS "s" (oa "exact") "anotation", bS "s" (oa "prefix") "this is an ", bS "s" (oa "suffix") " that has some"]

def vex17 : Graph := [tT "http://example.org/anno17" (oa "Annotation"),
  tI "http://example.org/anno17" (oa "hasBody") "http://example.org/note1",
  tB "http://example.org/anno17" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/page1",
  bB "t" (oa "hasSelector") "s", bT "s" (oa "XPathSelector"),
  bS "s" rdfValue "/html/body/p[2]/table/tr[2]/td[3]/span"]

def vex45 : Graph := [tT "http://example.org/anno44" (oa "Annotation"),
  tB "http://example.org/anno44" (oa "hasBody") "b",
  bS "b" rdfValue "This is a comment", bS "b" (dce "language") "en", bS "b" (dce "format") "text/plain",
  bI "b" (oa "textDirection") (oa "ltr"),
  tI "http://example.org/anno44" (oa "hasTarget") "http://example.org/page1"]

/-- The added graphs, in order. -/
def vocabExamples2 : List Graph := [vex4, vex6, vex8, vex9, vex12, vex13, vex14, vex17, vex45]

/-- Two lists of clause codes name the same set. -/
def sameCodes (a b : List String) : Bool := a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

/-- Model clauses (MUST level) on the added examples: Example 13 breaks the datatype clauses of
`oa:start`/`oa:end`; Examples 6 and 45 break the text-direction clause; the rest break none. -/
theorem vex2_model_must :
    ((vocabExamples2.map (fun g => (mustOf (checkGraph Params.toy g)).map (·.what))).zip
      [[], ["textDirection:value"], [], [], [], ["start:lexical-or-datatype", "end:lexical-or-datatype"], [], [],
       ["textDirection:value"]]).all (fun p => sameCodes p.1 p.2) = true := by decide +kernel

/-- The vocabulary's range lines: only Example 13 (two bare integers) is flagged. -/
theorem vex2_ranges :
    vocabExamples2.map (fun g => ((rangeIssues g).map (·.what)).length) = [0, 0, 0, 0, 0, 2, 0, 0, 0] := by
  decide +kernel

/-- The "Required Predicates" lines hold on all the added examples. -/
theorem vex2_profile_required :
    vocabExamples2.map (fun g => (mustOf (graphProfileIssues g)).length) = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- Examples 6 and 45: RDFS reasoning over the vocabulary's range of `oa:textDirection` makes the undefined
`oa:ltr` a `oa:Direction` instead of rejecting it; `oa:ltr` is not a term of the ontology (Observation 13). -/
theorem vex6_ltr_entailed :
    (entailedTypes vex6 (.iri (oa "ltr"))).contains (oa "Direction") = true ∧
    (entailedTypes vex45 (.iri (oa "ltr"))).contains (oa "Direction") = true ∧
    ontoTerms.contains "oa:ltr" = false := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
