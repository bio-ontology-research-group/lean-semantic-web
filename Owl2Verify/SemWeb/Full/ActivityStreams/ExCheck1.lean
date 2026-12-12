import Owl2Verify.SemWeb.Full.ActivityStreams.ExData1
import Owl2Verify.SemWeb.Full.ActivityStreams.Processing
/-!
# Checks of the Core examples

Expected values: the Core document presents Examples 1 to 24, 26, 28 and 30 to 32 as Activity
Streams 2.0 documents ("Each example is shown using the normative JSON serialization defined by
this specification"), so they violate no MUST-level clause and no "Domain" row. Examples 25 and 27
are GeoJSON ("GeoJSON Point Coordinates", "GeoJSON Polygon Coordinates") and Example 29 is a
JSON-LD illustration of compact IRIs; none of them uses the vocabulary, so they fail Core 9.1
("Conforming documents must include properties and types from the Activity Vocabulary").
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- MUST-level clauses and Domain mismatches of a document, from one run of `checkDoc`. -/
def verdict (d : Json) : List Code × List Code :=
  let cs := checkDoc Config.std d
  (ofSev .must cs, ofSev .domain cs)

theorem coreEx1_verdict : verdict coreEx1 = ([], []) := by decide +kernel
theorem coreEx2_verdict : verdict coreEx2 = ([], []) := by decide +kernel
theorem coreEx3_verdict : verdict coreEx3 = ([], []) := by decide +kernel
theorem coreEx4_verdict : verdict coreEx4 = ([], []) := by decide +kernel
theorem coreEx5_verdict : verdict coreEx5 = ([], []) := by decide +kernel
theorem coreEx6_verdict : verdict coreEx6 = ([], []) := by decide +kernel
theorem coreEx7_verdict : verdict coreEx7 = ([], []) := by decide +kernel
theorem coreEx8_verdict : verdict coreEx8 = ([], []) := by decide +kernel

theorem coreEx9_verdict : verdict coreEx9 = ([], []) := by decide +kernel
theorem coreEx10_verdict : verdict coreEx10 = ([], []) := by decide +kernel
theorem coreEx11_verdict : verdict coreEx11 = ([], []) := by decide +kernel
theorem coreEx12_verdict : verdict coreEx12 = ([], []) := by decide +kernel
theorem coreEx13_verdict : verdict coreEx13 = ([], []) := by decide +kernel
theorem coreEx14_verdict : verdict coreEx14 = ([], []) := by decide +kernel
theorem coreEx15_verdict : verdict coreEx15 = ([], []) := by decide +kernel
theorem coreEx16_verdict : verdict coreEx16 = ([], []) := by decide +kernel

theorem coreEx17_verdict : verdict coreEx17 = ([], []) := by decide +kernel
theorem coreEx18_verdict : verdict coreEx18 = ([], []) := by decide +kernel
theorem coreEx19_verdict : verdict coreEx19 = ([], []) := by decide +kernel
theorem coreEx20_verdict : verdict coreEx20 = ([], []) := by decide +kernel
theorem coreEx21_verdict : verdict coreEx21 = ([], []) := by decide +kernel
theorem coreEx22_verdict : verdict coreEx22 = ([], []) := by decide +kernel
theorem coreEx23_verdict : verdict coreEx23 = ([], []) := by decide +kernel
theorem coreEx24_verdict : verdict coreEx24 = ([], []) := by decide +kernel

theorem coreEx26_verdict : verdict coreEx26 = ([], []) := by decide +kernel
theorem coreEx28_verdict : verdict coreEx28 = ([], []) := by decide +kernel
theorem coreEx30_verdict : verdict coreEx30 = ([], []) := by decide +kernel
theorem coreEx31_verdict : verdict coreEx31 = ([], []) := by decide +kernel
theorem coreEx32_verdict : verdict coreEx32 = ([], []) := by decide +kernel
theorem coreEx2e_verdict : verdict coreEx2e = ([], []) := by decide +kernel

/-- Examples 25, 27 (GeoJSON) and 29 (published and errata form) use no vocabulary term. -/
theorem coreEx25_verdict : verdict coreEx25 = ([.noVocabTerm], []) := by decide +kernel
theorem coreEx27_verdict : verdict coreEx27 = ([.noVocabTerm], []) := by decide +kernel
theorem coreEx29_verdict : verdict coreEx29 = ([.noVocabTerm], []) := by decide +kernel
theorem coreEx29e_verdict : verdict coreEx29e = ([.noVocabTerm], []) := by decide +kernel

/-- Core 4.1, 4.3, 4.4: Examples 8, 15 and 17 give the core type next to the overlapping extension
type; without it the MUST is violated. -/
theorem overlap_needs_core_type :
    mustOf (.obj [("@context", .arr [.str nsHttps, .obj [("gr", .str "http://purl.org/goodrelations/v1#")]]),
      ("type", .str "gr:Location"), ("name", .str "Sally's Restaurant")]) = [.extTypeWithoutCore] ∧
    mustOf (.obj [("@context", .str nsHttps), ("type", .str "http://schema.org/LikeAction"),
      ("actor", .str "http://example.org/profiles/joe")]) = [.extTypeWithoutCore] := by decide +kernel

/-- Core 4: in Example 6 the `image` of the actor is a Link, the actor itself an Object. -/
theorem ex6_kinds :
    let c := activeContext noRemote coreEx5
    (match coreEx5.get? "actor" with
     | some a => kindOf Config.std c a == .object &&
        (match a.get? "image" with | some i => kindOf Config.std c i == .link | none => false)
     | none => false) = true := by decide +kernel

/-- Core 4.7 and 4.7.1: the values of `name` in Examples 21 (no language), 22 (three languages) and
24 (default language `en`). -/
theorem nl_values :
    nlValues (activeContext noRemote coreEx21) coreEx21 .name = [(none, "This is the title")] ∧
    nlValues (activeContext noRemote coreEx22) coreEx22 .name =
      [(some "en", "This is the title"), (some "fr", "C'est le titre"), (some "es", "Este es el título")] ∧
    nlValues (activeContext noRemote coreEx24) coreEx24 .name = [(some "en", "This is the title")] ∧
    (nlValues (activeContext noRemote coreEx23) coreEx23 .name).all (fun p => undetermined p.1) = true := by
  decide +kernel

/-- Core 4.1.1: Example 9 is represented by its `name`, Example 10 (no name) by its `summary`;
Example 22 in French by its French name. -/
theorem text_representation :
    textRepresentation (activeContext noRemote coreEx9) "en" coreEx9 = some "Our Weather Is Fine" ∧
    textRepresentation (activeContext noRemote coreEx10) "en" coreEx10 = some "A note by Sally" ∧
    textRepresentation (activeContext noRemote coreEx22) "fr" coreEx22 = some "C'est le titre" := by
  decide +kernel

/-- Core 4.6.1, Example 20: following `first` and `next` through a store of pages; the second page
(not shown in the text) is supplied here and has no `next`. -/
theorem paging_example20 :
    let c := activeContext noRemote coreEx20
    let page1 := (coreEx20.get? "first").getD .null
    let page2 : Json := .obj [("type", .str "CollectionPage"), ("id", .str "http://example.org/foo?page=2"),
      ("partOf", .str "http://example.org/foo"), ("prev", .str "http://example.org/foo?page=1"),
      ("items", .arr [.str "http://example.org/item2"])]
    let st : PageStore := [("http://example.org/foo?page=1", page1), ("http://example.org/foo?page=2", page2)]
    ((collectForward c st 10 coreEx20).map Json.idOf) = [none, some "http://example.org/item2"] := by
  decide +kernel

/-- Core 4.6: an OrderedCollection serialized with `items`, and a Collection with `orderedItems`,
are SHOULD-level deviations; Examples 18 and 19 use the expected forms. -/
theorem items_forms :
    (shouldOf coreEx18).contains .itemsForm = false ∧ (shouldOf coreEx19).contains .itemsForm = false ∧
    (shouldOf (.obj [("@context", .str nsHttps), ("type", .str "OrderedCollection"),
      ("items", .arr [.str "http://example.org/a"])])).contains .itemsForm = true := by decide +kernel

/-- Core 2.2: relative references are a SHOULD-level deviation; Core 2: an empty array is a MUST
violation; Core 2.3: a lower-case `t` breaks the date-time MUST. -/
theorem serialization_clauses :
    shouldOf (.obj [("@context", .str nsHttps), ("type", .str "Image"), ("url", .str "images/sally.jpg")]) =
      [.relativeIri] ∧
    mustOf (.obj [("@context", .str nsHttps), ("type", .str "Note"), ("tag", .arr [])]) = [.emptyArray] ∧
    mustOf (.obj [("@context", .str nsHttps), ("type", .str "Note"), ("published", .str "2014-08-21t12:34:56Z")]) =
      [.badDateTime] := by decide +kernel

end Owl2Verify.SemWeb.Full.ActivityStreams
