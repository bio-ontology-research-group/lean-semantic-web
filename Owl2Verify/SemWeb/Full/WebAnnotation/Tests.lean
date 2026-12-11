import Owl2Verify.SemWeb.Full.WebAnnotation.ExampleData
import Owl2Verify.SemWeb.Full.WebAnnotation.VocabExamples
/-!
# Tests of the checks themselves: one violating document per clause

A validity check that accepts everything would pass the examples of the model. These documents each break exactly one
clause; the theorems say the check reports that clause (JSON check), and where the clause is visible in RDF,
that the graph check reports it too.
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation
open Json

def PT' : Params := Params.toy

def hasIssue (is : List Issue) (sev : Sev) (sec who what : String) : Bool := is.contains ⟨sev, sec, who, what⟩

def cx : String × Json := ("@context", .str "http://www.w3.org/ns/anno.jsonld")
def aid : String × Json := ("id", .str "http://example.org/a")
def aty : String × Json := ("type", .str "Annotation")
def tgt : String × Json := ("target", .str "http://example.org/t")
def bdy : String × Json := ("body", .str "http://example.org/b")
def anno (more : List (String × Json)) : Json := .obj ([cx, aid, aty, bdy, tgt] ++ more)
def annoBody (b : Json) : Json := .obj [cx, aid, aty, ("body", b), tgt]
def annoTarget (t : Json) : Json := .obj [cx, aid, aty, bdy, ("target", t)]
def jstr (s : String) : Json := .str s

/-! ### Model 3.1 -/
def neg_noTarget : Json := .obj [cx, aid, aty, bdy]
theorem neg_noTarget_t : hasIssue (checkJson PT' neg_noTarget) .must "3.1" "Annotation" "hasTarget:min" = true
    ∧ hasIssue (checkGraph PT' (toGraph neg_noTarget)) .must "3.1" "Annotation" "hasTarget:min" = true := by decide +kernel
def neg_noId : Json := .obj [cx, aty, bdy, tgt]
theorem neg_noId_t : hasIssue (checkJson PT' neg_noId) .must "3.1" "Annotation" "@id:min" = true := by decide +kernel
def neg_twoIds : Json := .obj [cx, ("id", .arr [jstr "http://example.org/a", jstr "http://example.org/b"]), aty, bdy, tgt]
theorem neg_twoIds_t : hasIssue (checkJson PT' neg_twoIds) .must "3.1" "Annotation" "@id:max" = true := by decide +kernel
def neg_noType : Json := .obj [cx, aid, bdy, tgt]
theorem neg_noType_t : hasIssue (checkJson PT' neg_noType) .must "3.1" "Annotation" "type:Annotation" = true := by decide +kernel
def neg_noContext : Json := .obj [aid, aty, bdy, tgt]
theorem neg_noContext_t : hasIssue (checkJson PT' neg_noContext) .must "3.1" "Annotation" "@context:missing" = true := by decide +kernel
def neg_wrongContext : Json := .obj [("@context", .str "http://example.org/other.jsonld"), aid, aty, bdy, tgt]
theorem neg_wrongContext_t : hasIssue (checkJson PT' neg_wrongContext) .must "3.1" "Annotation" "@context:anno.jsonld-missing" = true := by decide +kernel
def neg_singleCtxArray : Json := .obj [("@context", .arr [jstr "http://www.w3.org/ns/anno.jsonld"]), aid, aty, bdy, tgt]
theorem neg_singleCtxArray_t : hasIssue (checkJson PT' neg_singleCtxArray) .must "3.1" "Annotation" "@context:single-value-must-be-string" = true := by decide +kernel
def ok_ctxArray : Json := .obj [("@context", .arr [jstr "http://www.w3.org/ns/anno.jsonld", jstr "http://example.org/ext.jsonld"]), aid, aty, bdy, tgt]
theorem ok_ctxArray_t : validJson PT' ok_ctxArray = true := by decide +kernel
def neg_noBody : Json := .obj [cx, aid, aty, tgt]
theorem neg_noBody_t : hasIssue (checkJson PT' neg_noBody) .should "3.1" "Annotation" "hasBody:min" = true
    ∧ validJson PT' neg_noBody = true := by decide +kernel

/-! ### Model 3.2.1 to 3.2.7 -/
def neg_extNoId : Json := annoBody (.obj [("type", jstr "Video"), ("format", jstr "video/mp4")])
theorem neg_extNoId_t : hasIssue (checkJson PT' neg_extNoId) .must "3.2.1" "ExternalWebResource" "@id:min" = true
    ∧ hasIssue (checkGraph PT' (toGraph neg_extNoId)) .must "3.2.1" "ExternalWebResource" "@id:min" = true := by decide +kernel
def neg_twoProcLang : Json := annoBody (.obj [("id", jstr "http://example.org/b"), ("processingLanguage", .arr [jstr "en", jstr "fr"])])
theorem neg_twoProcLang_t : hasIssue (checkJson PT' neg_twoProcLang) .must "3.2.1" "ExternalWebResource" "processingLanguage:max" = true := by decide +kernel
def neg_badDirection : Json := annoBody (.obj [("id", jstr "http://example.org/b"), ("textDirection", jstr "up")])
theorem neg_badDirection_t : hasIssue (checkJson PT' neg_badDirection) .must "3.2.1" "Relationship" "textDirection:value" = true := by decide +kernel
def neg_badMedia : Json := annoBody (.obj [("id", jstr "http://example.org/b"), ("format", jstr "notamediatype")])
theorem neg_badMedia_t : hasIssue (checkJson PT' neg_badMedia) .should "3.2.1" "literal" "format:lexical-or-datatype" = true := by decide +kernel
def neg_tbNoValue : Json := annoBody (.obj [("type", jstr "TextualBody"), ("format", jstr "text/plain"), ("language", jstr "en")])
theorem neg_tbNoValue_t : hasIssue (checkJson PT' neg_tbNoValue) .must "3.2.4" "TextualBody" "value:min" = true
    ∧ hasIssue (checkGraph PT' (toGraph neg_tbNoValue)) .must "3.2.4" "TextualBody" "value:min" = true := by decide +kernel
def neg_tbTwoValues : Json := annoBody (.obj [("type", jstr "TextualBody"), ("value", .arr [jstr "a", jstr "b"])])
theorem neg_tbTwoValues_t : hasIssue (checkJson PT' neg_tbTwoValues) .must "3.2.4" "TextualBody" "value:max" = true := by decide +kernel
def neg_tbUntyped : Json := annoBody (.obj [("value", jstr "text")])
theorem neg_tbUntyped_t : hasIssue (checkJson PT' neg_tbUntyped) .should "3.2.4" "TextualBody" "type:TextualBody" = true
    ∧ validJson PT' neg_tbUntyped = true := by decide +kernel
def neg_bodyValueAndBody : Json := anno [("bodyValue", jstr "x")]
theorem neg_bodyValueAndBody_t : hasIssue (checkJson PT' neg_bodyValueAndBody) .must "3.2.5" "Annotation" "bodyValue-excludes-body" = true
    ∧ hasIssue (checkGraph PT' (toGraph neg_bodyValueAndBody)) .must "3.2.5" "Annotation" "bodyValue-excludes-body" = true := by decide +kernel
def neg_bodyValueNum : Json := .obj [cx, aid, aty, ("bodyValue", .num 5), tgt]
theorem neg_bodyValueNum_t : hasIssue (checkJson PT' neg_bodyValueNum) .must "3.2.5" "literal" "bodyValue:lexical-or-datatype" = true := by decide +kernel
def neg_twoBodyValues : Json := .obj [cx, aid, aty, ("bodyValue", .arr [jstr "x", jstr "y"]), tgt]
theorem neg_twoBodyValues_t : hasIssue (checkJson PT' neg_twoBodyValues) .must "3.2.5" "Annotation" "bodyValue:max" = true := by decide +kernel
def neg_choiceTwoTypes : Json := annoBody (.obj [("type", .arr [jstr "Choice", jstr "Text"]), ("items", .arr [jstr "http://example.org/n1"])])
theorem neg_choiceTwoTypes_t : hasIssue (checkJson PT' neg_choiceTwoTypes) .must "3.2.7" "Choice" "type:exactly-one" = true := by decide +kernel

/-! ### Model 3.3 -/
def neg_twoCreated : Json := anno [("created", .arr [jstr "2015-01-28T12:00:00Z", jstr "2015-01-29T12:00:00Z"])]
theorem neg_twoCreated_t : hasIssue (checkJson PT' neg_twoCreated) .must "3.3.1" "Annotation" "created:max" = true := by decide +kernel
def neg_createdNoZ : Json := anno [("created", jstr "2015-01-28T12:00:00+01:00")]
theorem neg_createdNoZ_t : hasIssue (checkJson PT' neg_createdNoZ) .must "3.3.1" "literal" "created:lexical-or-datatype" = true
    ∧ hasIssue (checkGraph PT' (toGraph neg_createdNoZ)) .must "3.3.1" "literal" "created:lexical-or-datatype" = true := by decide +kernel
def neg_twoGenerated : Json := anno [("generated", .arr [jstr "2015-01-28T12:00:00Z", jstr "2015-01-29T12:00:00Z"])]
theorem neg_twoGenerated_t : hasIssue (checkJson PT' neg_twoGenerated) .must "3.3.1" "Annotation" "issued:max" = true := by decide +kernel
def neg_twoModifiedBody : Json := annoBody (.obj [("id", jstr "http://example.org/b"), ("modified", .arr [jstr "2015-01-28T12:00:00Z", jstr "2015-01-29T12:00:00Z"])])
theorem neg_twoModifiedBody_t : hasIssue (checkJson PT' neg_twoModifiedBody) .must "3.3.1" "Body" "modified:max" = true := by decide +kernel
def neg_agentTwoIds : Json := anno [("creator", .obj [("id", .arr [jstr "http://example.org/u1", jstr "http://example.org/u2"]), ("type", jstr "Person")])]
theorem neg_agentTwoIds_t : hasIssue (checkJson PT' neg_agentTwoIds) .must "3.3.2" "Agent" "@id:max" = true := by decide +kernel
def neg_agentNoType : Json := anno [("creator", .obj [("id", jstr "http://example.org/u1"), ("name", jstr "A")])]
theorem neg_agentNoType_t : hasIssue (checkJson PT' neg_agentNoType) .should "3.3.2" "Agent" "type:Person|Organization|Software" = true := by decide +kernel
def neg_audienceKey : Json := anno [("audience", .obj [("type", jstr "schema:Audience"), ("educationalRole", jstr "teacher")])]
theorem neg_audienceKey_t : hasIssue (checkJson PT' neg_audienceKey) .must "3.3.3" "Audience" "key-not-schema-prefixed" = true := by decide +kernel
def neg_twoMotivations : Json := anno [("motivation", .arr [jstr "commenting", jstr "tagging"])]
theorem neg_twoMotivations_t : validJson PT' neg_twoMotivations = true
    ∧ (checkGraph PT' (toGraph neg_twoMotivations)).all (fun i => i.what != "motivatedBy:max") = true := by decide +kernel
def neg_rightsLiteralKey : Json := anno [("rights", .num 3)]
theorem neg_rights_t : validJson PT' (anno [("rights", jstr "http://creativecommons.org/licenses/by/4.0/")]) = true := by decide +kernel
def neg_twoCanonical : Json := anno [("canonical", .arr [jstr "urn:uuid:1", jstr "urn:uuid:2"])]
theorem neg_twoCanonical_t : hasIssue (checkJson PT' neg_twoCanonical) .must "3.3.7" "Annotation" "canonical:max" = true := by decide +kernel
def neg_emailLiteral : Json := anno [("creator", .obj [("id", jstr "http://example.org/u1"), ("type", jstr "Person"), ("name", jstr "A"), ("nickname", jstr "a"), ("email", jstr "mailto:a@example.org")])]
theorem neg_emailLiteral_t : hasIssue (checkJson PT' neg_emailLiteral) .must "1.4" "Relationship" "mbox:literal-value" = true := by decide +kernel

/-! ### Model 4 -/
def neg_specificNoSource : Json := annoTarget (.obj [("type", jstr "SpecificResource"), ("styleClass", jstr "red")])
theorem neg_specificNoSource_t : hasIssue (checkJson PT' neg_specificNoSource) .must "4" "SpecificResource" "hasSource:min" = true := by decide +kernel
def neg_specificTwoSources : Json := annoTarget (.obj [("source", .arr [jstr "http://example.org/s1", jstr "http://example.org/s2"])])
theorem neg_specificTwoSources_t : hasIssue (checkJson PT' neg_specificTwoSources) .must "4" "SpecificResource" "hasSource:max" = true := by decide +kernel
def sel (s : Json) : Json := annoTarget (.obj [("source", jstr "http://example.org/s"), ("selector", s)])
def neg_fragNoValue : Json := sel (.obj [("type", jstr "FragmentSelector")])
theorem neg_fragNoValue_t : hasIssue (checkJson PT' neg_fragNoValue) .must "4.2.1" "FragmentSelector" "value:min" = true := by decide +kernel
def neg_fragTwoConforms : Json := sel (.obj [("type", jstr "FragmentSelector"), ("value", jstr "t=1"), ("conformsTo", .arr [jstr "http://a.example/x", jstr "http://b.example/y"])])
theorem neg_fragTwoConforms_t : hasIssue (checkJson PT' neg_fragTwoConforms) .must "4.2.1" "FragmentSelector" "conformsTo:max" = true := by decide +kernel
def neg_cssNoValue : Json := sel (.obj [("type", jstr "CssSelector")])
theorem neg_cssNoValue_t : hasIssue (checkJson PT' neg_cssNoValue) .must "4.2.2" "CssSelector" "value:min" = true := by decide +kernel
def neg_xpathNoValue : Json := sel (.obj [("type", jstr "XPathSelector")])
theorem neg_xpathNoValue_t : hasIssue (checkJson PT' neg_xpathNoValue) .must "4.2.3" "XPathSelector" "value:min" = true := by decide +kernel
def neg_tqNoExact : Json := sel (.obj [("type", jstr "TextQuoteSelector"), ("prefix", jstr "a")])
theorem neg_tqNoExact_t : hasIssue (checkJson PT' neg_tqNoExact) .must "4.2.4" "TextQuoteSelector" "exact:min" = true := by decide +kernel
def neg_tqTwoPrefix : Json := sel (.obj [("type", jstr "TextQuoteSelector"), ("exact", jstr "a"), ("prefix", .arr [jstr "x", jstr "y"])])
theorem neg_tqTwoPrefix_t : hasIssue (checkJson PT' neg_tqTwoPrefix) .must "4.2.4" "TextQuoteSelector" "prefix:max" = true := by decide +kernel
def neg_tqNoPrefix : Json := sel (.obj [("type", jstr "TextQuoteSelector"), ("exact", jstr "a")])
theorem neg_tqNoPrefix_t : hasIssue (checkJson PT' neg_tqNoPrefix) .should "4.2.4" "TextQuoteSelector" "prefix:min" = true
    ∧ validJson PT' neg_tqNoPrefix = true := by decide +kernel
def neg_tpNegative : Json := sel (.obj [("type", jstr "TextPositionSelector"), ("start", .num (-1)), ("end", .num 5)])
theorem neg_tpNegative_t : hasIssue (checkJson PT' neg_tpNegative) .must "4.2.5" "literal" "start:lexical-or-datatype" = true := by decide +kernel
def neg_tpNoEnd : Json := sel (.obj [("type", jstr "TextPositionSelector"), ("start", .num 1)])
theorem neg_tpNoEnd_t : hasIssue (checkJson PT' neg_tpNoEnd) .must "4.2.5" "TextPositionSelector" "end:min" = true := by decide +kernel
def neg_dpNoStart : Json := sel (.obj [("type", jstr "DataPositionSelector"), ("end", .num 1)])
theorem neg_dpNoStart_t : hasIssue (checkJson PT' neg_dpNoStart) .must "4.2.6" "DataPositionSelector" "start:min" = true := by decide +kernel
def neg_svgBad : Json := sel (.obj [("type", jstr "SvgSelector"), ("value", jstr "not svg")])
theorem neg_svgBad_t : hasIssue (checkJson PT' neg_svgBad) .must "4.2.7" "SvgSelector" "value:not-well-formed-SVG" = true := by decide +kernel
def neg_svgTwoValues : Json := sel (.obj [("type", jstr "SvgSelector"), ("value", .arr [jstr "<a/>", jstr "<b/>"])])
theorem neg_svgTwoValues_t : hasIssue (checkJson PT' neg_svgTwoValues) .must "4.2.7" "SvgSelector" "value:max" = true := by decide +kernel
def neg_rangeNoEnd : Json := sel (.obj [("type", jstr "RangeSelector"), ("startSelector", .obj [("type", jstr "XPathSelector"), ("value", jstr "//a")])])
theorem neg_rangeNoEnd_t : hasIssue (checkJson PT' neg_rangeNoEnd) .must "4.2.8" "RangeSelector" "hasEndSelector:min" = true := by decide +kernel
def neg_rangeMixed : Json := sel (.obj [("type", jstr "RangeSelector"), ("startSelector", .obj [("type", jstr "XPathSelector"), ("value", jstr "//a")]), ("endSelector", .obj [("type", jstr "CssSelector"), ("value", jstr "p")])])
theorem neg_rangeMixed_t : hasIssue (checkJson PT' neg_rangeMixed) .should "4.2.8" "RangeSelector" "start-end-same-class" = true
    ∧ validJson PT' neg_rangeMixed = true := by decide +kernel
def st (s : Json) : Json := annoTarget (.obj [("source", jstr "http://example.org/s"), ("state", s)])
def neg_timeBoth : Json := st (.obj [("type", jstr "TimeState"), ("sourceDate", jstr "2015-07-20T13:30:00Z"), ("sourceDateStart", jstr "2015-07-20T13:30:00Z"), ("sourceDateEnd", jstr "2015-07-21T13:30:00Z")])
theorem neg_timeBoth_t : hasIssue (checkJson PT' neg_timeBoth) .must "4.3.1" "TimeState" "sourceDate-excludes-interval" = true := by decide +kernel
def neg_timeStartOnly : Json := st (.obj [("type", jstr "TimeState"), ("sourceDateStart", jstr "2015-07-20T13:30:00Z")])
theorem neg_timeStartOnly_t : hasIssue (checkJson PT' neg_timeStartOnly) .must "4.3.1" "TimeState" "sourceDateStart-iff-sourceDateEnd" = true := by decide +kernel
def neg_timeBadDate : Json := st (.obj [("type", jstr "TimeState"), ("sourceDate", jstr "2015-13-20T13:30:00Z")])
theorem neg_timeBadDate_t : hasIssue (checkJson PT' neg_timeBadDate) .must "4.3.1" "literal" "sourceDate:lexical-or-datatype" = true := by decide +kernel
def neg_timeTwoDates : Json := st (.obj [("type", jstr "TimeState"), ("sourceDate", .arr [jstr "2015-07-20T13:30:00Z", jstr "2015-07-21T13:30:00Z"])])
theorem neg_timeTwoDates_t : validJson PT' neg_timeTwoDates = true := by decide +kernel
def neg_httpNoValue : Json := st (.obj [("type", jstr "HttpRequestState")])
theorem neg_httpNoValue_t : hasIssue (checkJson PT' neg_httpNoValue) .must "4.3.2" "HttpRequestState" "value:min" = true := by decide +kernel
def neg_styleWrongType : Json := anno [("stylesheet", .obj [("type", jstr "Text"), ("value", jstr ".a{}")])]
theorem neg_styleWrongType_t : hasIssue (checkJson PT' neg_styleWrongType) .must "4.4" "Style" "type:CssStylesheet" = true := by decide +kernel
def neg_twoStylesheets : Json := anno [("stylesheet", .arr [jstr "http://example.org/s1", jstr "http://example.org/s2"])]
theorem neg_twoStylesheets_t : hasIssue (checkJson PT' neg_twoStylesheets) .must "4.4" "Annotation" "styledBy:max" = true := by decide +kernel

/-! ### Model 5 -/
def collBase : List (String × Json) := [cx, ("id", jstr "http://example.org/c"), ("type", jstr "AnnotationCollection"), ("label", jstr "L")]
def neg_collNoFirst : Json := .obj (collBase ++ [("total", .num 3)])
theorem neg_collNoFirst_t : hasIssue (checkJson PT' neg_collNoFirst) .must "5.1" "AnnotationCollection" "first:exactly-one-when-total>0" = true
    ∧ hasIssue (checkJson PT' neg_collNoFirst) .should "5.1" "AnnotationCollection" "last:missing-when-total>0" = true := by decide +kernel
def ok_collEmpty : Json := .obj (collBase ++ [("total", .num 0)])
theorem ok_collEmpty_t : checkJson PT' ok_collEmpty = [] := by decide +kernel
def neg_collNegTotal : Json := .obj (collBase ++ [("total", .num (-1))])
theorem neg_collNegTotal_t : hasIssue (checkJson PT' neg_collNegTotal) .must "5.1" "literal" "totalItems:lexical-or-datatype" = true := by decide +kernel
def pageBase : List (String × Json) := [cx, ("id", jstr "http://example.org/p1"), ("type", jstr "AnnotationPage")]
def pageItem : Json := .obj [("id", jstr "http://example.org/a1"), ("type", jstr "Annotation"), ("body", jstr "http://example.org/b"), ("target", jstr "http://example.org/t")]
def neg_pageNoItems : Json := .obj (pageBase ++ [("partOf", jstr "http://example.org/c"), ("startIndex", .num 0)])
theorem neg_pageNoItems_t : hasIssue (checkJson PT' neg_pageNoItems) .must "5.2" "AnnotationPage" "items:not-a-nonempty-array" = true
    ∧ hasIssue (checkJson PT' neg_pageNoItems) .must "5.2" "AnnotationPage" "items:min" = true := by decide +kernel
def neg_pageItemsNotArray : Json := .obj (pageBase ++ [("partOf", jstr "http://example.org/c"), ("startIndex", .num 0), ("items", pageItem)])
theorem neg_pageItemsNotArray_t : hasIssue (checkJson PT' neg_pageItemsNotArray) .must "5.2" "AnnotationPage" "items:not-a-nonempty-array" = true := by decide +kernel
def neg_pageNoNext : Json := .obj (pageBase ++ [("partOf", .obj [("id", jstr "http://example.org/c"), ("total", .num 10)]), ("startIndex", .num 0), ("items", .arr [pageItem])])
theorem neg_pageNoNext_t : hasIssue (checkJson PT' neg_pageNoNext) .must "5.2" "AnnotationPage" "next:missing-when-not-last" = true := by decide +kernel
def neg_pageNoPrev : Json := .obj (pageBase ++ [("partOf", .obj [("id", jstr "http://example.org/c"), ("total", .num 10)]), ("startIndex", .num 4), ("next", jstr "http://example.org/p3"), ("items", .arr [pageItem])])
theorem neg_pageNoPrev_t : hasIssue (checkJson PT' neg_pageNoPrev) .should "5.2" "AnnotationPage" "prev:missing-when-not-first" = true := by decide +kernel
def neg_pageNoCtx : Json := .obj [("id", jstr "http://example.org/p1"), ("type", jstr "AnnotationPage"), ("partOf", jstr "http://example.org/c"), ("startIndex", .num 0), ("items", .arr [pageItem])]
theorem neg_pageNoCtx_t : hasIssue (checkJson PT' neg_pageNoCtx) .must "5.2" "AnnotationPage" "@context:missing" = true := by decide +kernel
def neg_embeddedPageCtx : Json := .obj (collBase ++ [("total", .num 1), ("last", jstr "http://example.org/p1"),
  ("first", .obj [cx, ("id", jstr "http://example.org/p1"), ("type", jstr "AnnotationPage"), ("startIndex", .num 0), ("items", .arr [pageItem])])])
theorem neg_embeddedPageCtx_t : hasIssue (checkJson PT' neg_embeddedPageCtx) .should "5.2" "AnnotationPage" "@context:embedded-page" = true := by decide +kernel

/-! ### Unproblematic variants must pass -/
theorem ok_basic : checkJson PT' (anno []) = [⟨.should, "3.3.1", "Annotation", "creator:min"⟩, ⟨.should, "3.3.1", "Annotation", "created:min"⟩,
    ⟨.should, "3.3.5", "Annotation", "motivatedBy:min"⟩, ⟨.should, "3.3.1", "Body", "creator:min"⟩, ⟨.should, "3.3.1", "Body", "created:min"⟩] := by decide +kernel


/-! ### Tables and small algorithms of the model -/

/-- Appendix A has 11 media-type rows and Appendix A.1 has 5, all with the 7 selector columns. -/
theorem tables_shape : tableA.length = 11 ∧ tableA1.length = 5 ∧
    (tableA.all (fun r => r.2.length == 7)) = true ∧ (tableA1.all (fun r => r.2.length == 7)) = true := by decide +kernel

/-- Appendix A: XPath selectors are relevant to HTML and XML and not to plain text. -/
theorem tableA_examples :
    tableEntry tableA "HTML (text/html)" .xpath = some .yes ∧
    tableEntry tableA "Plain Text (text/plain)" .xpath = some .no ∧
    tableEntry tableA "Binary Data Files" .dataPosition = some .yes ∧
    tableEntry tableA "Video (video/*)" .dataPosition = some .maybe ∧
    tableEntry tableA "SVG (image/svg+xml)" .svg = some .yes := by decide +kernel

/-- 1.3.1: obligations of the three symbols. -/
theorem table_obligations :
    Rel.yes.obligation = .mustImplement ∧ Rel.no.obligation = .shouldIgnore ∧ Rel.maybe.obligation = .mayImplement := by decide +kernel

/-- 1.3.1: an implementation that handles `text/plain` conforms only if it implements fragment, text quote
and text position selectors for it. -/
theorem conformance_plain_text :
    conformsToTable [("Plain Text (text/plain)", .fragment), ("Plain Text (text/plain)", .textQuote),
      ("Plain Text (text/plain)", .textPosition)] ["Plain Text (text/plain)"] = true ∧
    conformsToTable [("Plain Text (text/plain)", .fragment)] ["Plain Text (text/plain)"] = false ∧
    conformsToTable [] [] = true := by decide +kernel

/-- 4.2.1: the fragment table has nine rows; the IRI of Example 20 is `http://example.org/video1#t=30,60`. -/
theorem fragment_table_and_iri :
    fragmentSpecs.length = 9 ∧
    fragmentIri "http://example.org/video1" "t=30,60" = "http://example.org/video1#t=30,60" := by decide +kernel

/-- 3.2.3: the IRI of Example 4 splits into a resource and a fragment. -/
theorem fragment_split :
    splitFragment "http://example.com/image1#xywh=100,100,300,300" = ("http://example.com/image1", some "xywh=100,100,300,300") ∧
    splitFragment "http://example.com/image1" = ("http://example.com/image1", none) := by decide +kernel

/-- 4.2.5: the document "abcdefghijklmnopqrstuvwxyz", start 4, end 7 selects "efg"; 4.2.4: prefix "abcd", exact
"efg", suffix "hijk" selects the same place. -/
theorem text_selectors :
    textPositionSelect "abcdefghijklmnopqrstuvwxyz".toList 4 7 = "efg".toList ∧
    textQuoteMatches "abcdefghijklmnopqrstuvwxyz".toList "efg".toList "abcd".toList "hijk".toList = [4] ∧
    textQuoteMatches "abab".toList "ab".toList [] [] = [0, 2] ∧
    textQuoteMatches "abcdefghijklmnopqrstuvwxyz".toList "efg".toList "xyz".toList [] = [] := by decide +kernel

/-- 4.2.6: byte positions; 4.2.8: a range runs from the start of the start match up to, not including, the start
of the end match. -/
theorem data_and_range :
    dataPositionSelect [10, 11, 12, 13, 14] 1 3 = [11, 12] ∧
    rangeSelect "abcdefghij".toList 2 5 = "cde".toList := by decide +kernel

/-- 4.3: states come before selectors, which come before styles. -/
theorem processing_order : Stage.state.pos < Stage.selector.pos ∧ Stage.selector.pos < Stage.style.pos ∧
    processingOrder.map Stage.pos = [0, 1, 2] := by decide +kernel

/-- 4.4: a style class not described by the stylesheet is ignored. -/
theorem style_class_ignored :
    effectiveStyleClasses ["red", "yellow"] ["red", "mystyle"] = ["red"] ∧ effectiveStyleClasses [] ["red"] = [] := by decide +kernel

/-- 3.2.7: the default choice is the first item, and a matching preference overrides it. -/
theorem choice_defaults :
    chooseDefault ["en", "fr"] = some "en" ∧ choose (· == "fr") ["en", "fr"] = some "fr" ∧
    choose (· == "de") ["en", "fr"] = some "en" ∧ chooseDefault ([] : List String) = none := by decide +kernel

/-- 3.3.7: a canonical IRI may be added to but not changed or removed. -/
theorem canonical_rule :
    canonicalPreserved ["urn:uuid:1"] ["urn:uuid:1", "urn:uuid:2"] = true ∧
    canonicalPreserved ["urn:uuid:1"] ["urn:uuid:2"] = false ∧ canonicalPreserved [] ["x"] = true := by decide +kernel

/-- 3.2.1: processing language defaults to the single `language`. -/
theorem processing_language_default :
    effectiveProcessingLanguage [] ["fr"] = some "fr" ∧ effectiveProcessingLanguage [] ["en", "ar"] = none ∧
    effectiveProcessingLanguage ["en"] ["fr"] = some "en" := by decide +kernel

/-- 3.2.4: a textual body is assumed to have the Text class. -/
theorem textual_body_text_class :
    (effectiveTypes [oa "TextualBody"]).contains "http://purl.org/dc/dcmitype/Text" = true := by decide +kernel

/-- 5.1: traversing a two-page collection from its first page finds all annotations in order. -/
def twoPages : PageStore := fun p =>
  if p == "p1" then some ⟨["a1", "a2"], some "p2"⟩
  else if p == "p2" then some ⟨["a3"], none⟩ else none
theorem traverse_two_pages : traverse twoPages 10 (some "p1") = ["a1", "a2", "a3"] ∧
    traverse twoPages 10 (some "missing") = [] := by decide +kernel

/-- Vocabulary 4: an extension context may not redefine `body`. -/
theorem extension_rule :
    extensionContextOk [⟨"height", "exif:height", .none, false⟩] = true ∧
    extensionContextOk [⟨"body", "ex:body", .none, false⟩] = false := by decide +kernel

/-- Vocabulary Appendix B: the keys of the frames are context terms. -/
theorem frames_in_context :
    frameKeysInContext annotationFrame = true ∧ frameKeysInContext collectionFrame = true ∧
    frameKeysInContext pageFrame = true := by decide +kernel

/-- Vocabulary 4: unknown keys are dropped (`skos:prefLabel` is known through the prefix, `height` is not). -/
theorem unknown_keys_dropped :
    droppedKeys (.obj [("skos:prefLabel", .str "x"), ("height", .num 768), ("id", .str "http://e/x")]) = ["height"] := by decide +kernel

/-- 3.2.5: Example 6 rewritten to the Textual Body form has the same MUST/SHOULD clauses as Example 7. -/
theorem example6_rewrites_to_example7 :
    sameIssues (checkJson PT' (bodyValueToTextualBody ex6)) (checkJson PT' ex7) = true := by decide +kernel

/-- 3.2.5: the same, on graphs, ignoring the identity of the annotation and the blank-node label. -/
theorem example6_graph_matches_example7 :
    (toGraph (bodyValueToTextualBody ex6)).map (fun t => (t.p, match t.o with | .bnode _ => Term.bnode "x" | o => o)) =
    (toGraph ex7).map (fun t => (t.p, match t.o with | .bnode _ => Term.bnode "x" | o => o)) := by decide +kernel

/-- 1.4 read literally: Example 5's body (an object without `id`) is not a valid Relationship value, although the
whole document is valid; Example 1's body (an IRI string) is. -/
theorem relationship_literal_reading :
    relationshipValueLiteral (.obj [("type", .str "TextualBody")]) = false ∧
    relationshipValueLiteral (.str "http://example.org/post1") = true ∧
    relationshipValueLiteral (.obj [("id", .str "http://example.org/x")]) = true ∧
    propertyValueLiteral (.obj []) = false ∧ propertyValueLiteral (.arr [.str "en", .str "ar"]) = true := by decide +kernel


/-! ### Examples against the vocabulary's profile, and SHOULD counts -/

/-- The model's Example 40 (an embedded last page) satisfies every MUST of the model but not the vocabulary's
REQUIRED `as:next` of `as:OrderedCollectionPage` (Observation 8). -/
theorem ex40_profile :
    mustOf (checkJson PT' ex40) = [] ∧
    hasIssue (graphProfileIssues (toGraph ex40)) .must "3.1.3" "as:OrderedCollectionPage" "required:as:next" = true := by decide +kernel

/-- The model's Example 38 (a collection with `first` and `last`) satisfies the vocabulary's profile of
`as:OrderedCollection`. -/
theorem ex38_profile : (mustOf (graphProfileIssues (toGraph ex38))).isEmpty = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
