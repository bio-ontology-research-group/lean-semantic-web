import LeanSemanticWeb.Specs.WebAnnotation.VocabExamples
import LeanSemanticWeb.Specs.WebAnnotation.Tests
import LeanSemanticWeb.Specs.WebAnnotation.Compare

/-!
  LeanSemanticWeb.Specs.WebAnnotation.DefectProofs

  Lean statements of audit defects NAP-6, NAP-14, NAP-15, NAP-17 and NAP-19 of the Web Annotation
  Data Model and Vocabulary. NAP-33 and NAP-36 (ODRL) are in `Specs/Odrl/DefectProofs.lean`, NAP-53
  (Verifiable Credentials) is not formalisable.
-/

namespace LeanSemanticWeb.Specs.WebAnnotation.DefectProofs
open LeanSemanticWeb.Specs.WebAnnotation Json

/-! ## NAP-6, Model 3.3.6 -/

/-- Reading 1 of "MAY be at exactly 0 or more": exactly zero rights statements. Helper of this file. -/
def rightsExactlyZero (n : Nat) : Prop := n = 0
/-- Reading 2 of "MAY be at exactly 0 or more": any number of rights statements. Helper of this file. -/
def rightsZeroOrMore (n : Nat) : Prop := 0 ≤ n

/-- NAP-6, Model 3.3.6: the sentence "There MAY be at exactly 0 or more rights statements" has two
readings; the transcribed cardinality table has no row for `dcterms:rights` (so reading 2), and Model
Example 16, which carries one rights statement on the annotation (and one on its body), is accepted by
the transcribed check; under reading 1 the model's own example would violate the sentence. The
readings are helpers of this file. -/
theorem nap_6_rights_cardinality :
    rows.all (fun r => r.pred != pRights) = true ∧
    validJson PT ex16 = true ∧
    (ex16.vals "rights").length = 1 ∧
    ¬ rightsExactlyZero (ex16.vals "rights").length ∧
    rightsZeroOrMore (ex16.vals "rights").length := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, Nat.zero_le _⟩
  intro h
  have : (ex16.vals "rights").length = 1 := by decide +kernel
  simp only [rightsExactlyZero] at h
  omega

/-! ## NAP-14, Vocabulary 2.2.22, 2.2.23, D.3 -/

/-- NAP-14, Vocabulary 2.2.22, 2.2.23, D.3: the "IRI" lines of `oa:sourceDateEnd` and `oa:sourceDateStart`
are the line of `oa:sourceDate`, and that of `oa:List` is the line of `oa:Independents`; none is the
expansion of the entry's own name. -/
theorem nap_14_iri_lines :
    let iriOf := fun n => (vocabEntries.find? (·.name == n)).map (·.iri)
    iriOf "oa:sourceDateEnd" = iriOf "oa:sourceDate" ∧
    iriOf "oa:sourceDateStart" = iriOf "oa:sourceDate" ∧
    iriOf "oa:List" = iriOf "oa:Independents" ∧
    iriOf "oa:sourceDateEnd" ≠ some (expandIri "oa:sourceDateEnd") ∧
    iriOf "oa:sourceDateStart" ≠ some (expandIri "oa:sourceDateStart") ∧
    iriOf "oa:List" ≠ some (expandIri "oa:List") ∧
    iriMismatches = ["oa:sourceDateEnd", "oa:sourceDateStart", "oa:List"] := by
  decide +kernel

/-! ## NAP-15, Vocabulary 2.1.12, 2.1.6 -/

/-- NAP-15, Vocabulary 2.1.12 and 2.1.6: the "Super Class Of" line of `oa:Selector` omits the three
subclasses that their own entries declare, and the "Range Of" lines of `oa:Selector` and `oa:Direction`
omit the properties whose range they are. -/
theorem nap_15_super_class_and_range_of_lines :
    (superClassOfOmissions.find? (·.1 == "oa:Selector")).map (·.2) =
      some ["oa:CssSelector", "oa:RangeSelector", "oa:XPathSelector"] ∧
    (rangeOfOmissions.find? (·.1 == "oa:Selector")).map (·.2) =
      some ["oa:hasEndSelector", "oa:hasStartSelector"] ∧
    (rangeOfOmissions.find? (·.1 == "oa:Direction")).map (·.2) = some ["oa:textDirection"] := by
  decide +kernel

/-! ## NAP-17, Vocabulary Turtle examples -/

/-- Vocabulary Example 1 with the date as the typed literal `xsd:dateTime` that the Model requires
(3.3.1) and the vocabulary's range declares. Helper of this file. -/
def vex1Typed : Graph := vex1.map fun t =>
  if t.p == dcterms "created" then ⟨t.s, t.p, .lit "2015-11-18T12:00:00Z" (xsd "dateTime") none⟩ else t

/-- NAP-17: the Turtle examples print dates as plain strings and counts as bare integers. As printed,
Example 1 violates the `created` datatype clause, Example 5 the `start`/`end` clauses, Example 16
the `sourceDate` clause, Example 66 `totalItems` and Example 67 `startIndex`; with the typed literal
Example 1 has no MUST violation. -/
theorem nap_17_untyped_literals :
    (mustOf (checkGraph Params.toy vex1)).map (·.what) = ["created:lexical-or-datatype"] ∧
    (mustOf (checkGraph Params.toy vex5)).map (·.what) =
      ["start:lexical-or-datatype", "end:lexical-or-datatype"] ∧
    (mustOf (checkGraph Params.toy vex16)).map (·.what) = ["sourceDate:lexical-or-datatype"] ∧
    (mustOf (checkGraph Params.toy vex66)).map (·.what) = ["totalItems:lexical-or-datatype"] ∧
    ((mustOf (checkGraph Params.toy vex67)).map (·.what)).contains "startIndex:lexical-or-datatype" = true ∧
    mustOf (checkGraph Params.toy vex1Typed) = [] := by
  decide +kernel

/-! ## NAP-19, Model 4.2.6 -/

/-- A Data Position Selector with start -1 (lexical form of `xsd:nonNegativeInteger`, but negative).
Helper of this file. -/
def dpNeg : Graph := [tT "http://example.org/anno5" (oa "Annotation"),
  tI "http://example.org/anno5" (oa "hasBody") "http://example.org/note1",
  tB "http://example.org/anno5" (oa "hasTarget") "t",
  bI "t" (oa "hasSource") "http://example.org/diskimg1", bB "t" (oa "hasSelector") "s",
  bT "s" (oa "DataPositionSelector"),
  ⟨.bnode "s", oa "start", .lit "-1" (xsd "nonNegativeInteger") none⟩,
  ⟨.bnode "s", oa "end", .lit "4104" (xsd "nonNegativeInteger") none⟩]

/-- NAP-19, Model 4.2.6: the transcribed clauses of the Data Position Selector (4.2.6) are only
cardinalities (exactly one `start`, one `end`); no literal rule carries section 4.2.6; a negative `start` on a
Data Position Selector is rejected only by the non-negative clause of the Text Position Selector (4.2.5),
which the check applies to `oa:start` whatever the selector class. -/
theorem nap_19_data_position_no_clause :
    (rows.filter (fun r => r.roles.contains .dpSel && r.pred == pStart)).map
        (fun r => (r.min, r.max, r.sec)) = [(1, some 1, "4.2.6")] ∧
    litRules.all (fun r => r.2.2.2 != "4.2.6") = true ∧
    (mustOf (checkGraph Params.toy dpNeg)).map (fun i => (i.sec, i.what)) =
      [("4.2.5", "start:lexical-or-datatype")] := by
  decide +kernel

end LeanSemanticWeb.Specs.WebAnnotation.DefectProofs
