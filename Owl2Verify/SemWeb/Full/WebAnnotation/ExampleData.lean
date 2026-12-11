import Owl2Verify.SemWeb.Full.WebAnnotation.Vocab
/-!
# The 44 numbered examples of the data model

Examples 1 to 41 are those of Sections 3 to 5 and Appendix B (41 is the complete example);
Examples 42 to 44 are in the non-normative Appendix D ("Sets of Bodies and Targets"). The JSON
values were converted mechanically from the saved text of the model. For each example:
`exN_must` (the MUST-level clauses it violates, by the JSON check), `exN_agree` (the JSON check and
the check over the RDF graph that `toGraph` builds report the same MUST-level and SHOULD-level
clauses). SHOULD-level counts are in `should_counts`.

Result (theorems in `ExamplesCheck1` to `ExamplesCheck4`): Examples 1 to 41 violate no MUST. Examples 42 to 44 violate one: they use the type names
`Composite`, `List`, `Independents`, which the context does not define (Observation); with the
class written `oa:Composite` etc. they are valid (`ex42p_must` ...).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation
open Json

/-- The parameter instance used for all example checks. -/
def PT : Params := Params.toy

/-- Model Example 1: Basic Annotation Model -/
def ex1 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno1"), ("type", .str "Annotation"), ("body", .str "http://example.org/post1"), ("target", .str "http://example.com/page1")]

/-- Model Example 2: External Web Resources -/
def ex2 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno2"), ("type", .str "Annotation"), ("body", .obj [("id", .str "http://example.org/analysis1.mp3"), ("format", .str "audio/mpeg"), ("language", .str "fr")]), ("target", .obj [("id", .str "http://example.gov/patent1.pdf"), ("format", .str "application/pdf"), ("language", .arr [.str "en", .str "ar"]), ("textDirection", .str "ltr"), ("processingLanguage", .str "en")])]

/-- Model Example 3: Typing of Body and Target -/
def ex3 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno3"), ("type", .str "Annotation"), ("body", .obj [("id", .str "http://example.org/video1"), ("type", .str "Video")]), ("target", .obj [("id", .str "http://example.org/website1"), ("type", .str "Text")])]

/-- Model Example 4: IRIs with Fragment Components -/
def ex4 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno4"), ("type", .str "Annotation"), ("body", .str "http://example.org/description1"), ("target", .obj [("id", .str "http://example.com/image1#xywh=100,100,300,300"), ("type", .str "Image"), ("format", .str "image/jpeg")])]

/-- Model Example 5: Textual Body -/
def ex5 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno5"), ("type", .str "Annotation"), ("body", .obj [("type", .str "TextualBody"), ("value", .str "<p>j'adore !</p>"), ("format", .str "text/html"), ("language", .str "fr")]), ("target", .str "http://example.org/photo1")]

/-- Model Example 6: String Body -/
def ex6 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno6"), ("type", .str "Annotation"), ("bodyValue", .str "Comment text"), ("target", .str "http://example.org/target1")]

/-- Model Example 7: Equivalent Textual Body -/
def ex7 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno7"), ("type", .str "Annotation"), ("body", .obj [("type", .str "TextualBody"), ("value", .str "Comment text"), ("format", .str "text/plain")]), ("target", .str "http://example.org/target1")]

/-- Model Example 8: Annotations without a Body -/
def ex8 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno8"), ("type", .str "Annotation"), ("target", .str "http://example.org/ebook1")]

/-- Model Example 9: Multiple Bodies or Targets -/
def ex9 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno9"), ("type", .str "Annotation"), ("body", .arr [.str "http://example.org/description1", .obj [("type", .str "TextualBody"), ("value", .str "tag1")]]), ("target", .arr [.str "http://example.org/image1", .str "http://example.org/image2"])]

/-- Model Example 10: Choice -/
def ex10 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno10"), ("type", .str "Annotation"), ("body", .obj [("type", .str "Choice"), ("items", .arr [.obj [("id", .str "http://example.org/note1"), ("language", .str "en")], .obj [("id", .str "http://example.org/note2"), ("language", .str "fr")]])]), ("target", .str "http://example.org/website1")]

/-- Model Example 11: Lifecycle Information -/
def ex11 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno11"), ("type", .str "Annotation"), ("creator", .str "http://example.org/user1"), ("created", .str "2015-01-28T12:00:00Z"), ("modified", .str "2015-01-29T09:00:00Z"), ("generator", .str "http://example.org/client1"), ("generated", .str "2015-02-04T12:00:00Z"), ("body", .obj [("id", .str "http://example.net/review1"), ("creator", .str "http://example.net/user2"), ("created", .str "2014-06-02T17:00:00Z")]), ("target", .str "http://example.com/restaurant1")]

/-- Model Example 12: Agents -/
def ex12 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno12"), ("type", .str "Annotation"), ("creator", .obj [("id", .str "http://example.org/user1"), ("type", .str "Person"), ("name", .str "My Pseudonym"), ("nickname", .str "pseudo"), ("email_sha1", .str "58bad08927902ff9307b621c54716dcc5083e339")]), ("generator", .obj [("id", .str "http://example.org/client1"), ("type", .str "Software"), ("name", .str "Code v2.1"), ("homepage", .str "http://example.org/client1/homepage1")]), ("body", .str "http://example.net/review1"), ("target", .str "http://example.com/restaurant1")]

/-- Model Example 13: Audience -/
def ex13 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno13"), ("type", .str "Annotation"), ("audience", .obj [("id", .str "http://example.edu/roles/teacher"), ("type", .str "schema:EducationalAudience"), ("schema:educationalRole", .str "teacher")]), ("body", .str "http://example.net/classnotes1"), ("target", .str "http://example.com/textbook1")]

/-- Model Example 14: Accessibility -/
def ex14 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno14"), ("type", .str "Annotation"), ("motivation", .str "commenting"), ("body", .str "http://example.net/comment1"), ("target", .obj [("id", .str "http://example.com/video1"), ("type", .str "Video"), ("accessibility", .str "captions")])]

/-- Model Example 15: Motivation and Purpose -/
def ex15 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno15"), ("type", .str "Annotation"), ("motivation", .str "bookmarking"), ("body", .arr [.obj [("type", .str "TextualBody"), ("value", .str "readme"), ("purpose", .str "tagging")], .obj [("type", .str "TextualBody"), ("value", .str "A good description of the topic that bears further investigation"), ("purpose", .str "describing")]]), ("target", .str "http://example.com/page1")]

/-- Model Example 16: Rights -/
def ex16 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno16"), ("type", .str "Annotation"), ("rights", .str "https://creativecommons.org/publicdomain/zero/1.0/"), ("body", .obj [("id", .str "http://example.net/review1"), ("rights", .str "http://creativecommons.org/licenses/by-nc/4.0/")]), ("target", .str "http://example.com/product1")]

/-- Model Example 17: Other Identities -/
def ex17 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno17"), ("type", .str "Annotation"), ("canonical", .str "urn:uuid:dbfb1861-0ecf-41ad-be94-a584e5c4f1df"), ("via", .str "http://other.example.org/anno1"), ("body", .obj [("id", .str "http://example.net/review1"), ("rights", .str "http://creativecommons.org/licenses/by/4.0/")]), ("target", .str "http://example.com/product1")]

/-- Model Example 18: Resource with Purpose -/
def ex18 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno18"), ("type", .str "Annotation"), ("body", .obj [("type", .str "SpecificResource"), ("purpose", .str "tagging"), ("source", .str "http://example.org/city1")]), ("target", .obj [("id", .str "http://example.org/photo1"), ("type", .str "Image")])]

/-- Model Example 19: Selectors -/
def ex19 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno19"), ("type", .str "Annotation"), ("body", .obj [("source", .str "http://example.org/page1"), ("selector", .str "http://example.org/paraselector1")]), ("target", .obj [("source", .str "http://example.com/dataset1"), ("selector", .str "http://example.org/dataselector1")])]

/-- Model Example 20: Fragment Selector -/
def ex20 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno20"), ("type", .str "Annotation"), ("body", .obj [("source", .str "http://example.org/video1"), ("purpose", .str "describing"), ("selector", .obj [("type", .str "FragmentSelector"), ("conformsTo", .str "http://www.w3.org/TR/media-frags/"), ("value", .str "t=30,60")])]), ("target", .str "http://example.org/image1")]

/-- Model Example 21: CSS Selector -/
def ex21 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno21"), ("type", .str "Annotation"), ("body", .str "http://example.org/note1"), ("target", .obj [("source", .str "http://example.org/page1.html"), ("selector", .obj [("type", .str "CssSelector"), ("value", .str "#elemid > .elemclass + p")])])]

/-- Model Example 22: XPath Selector -/
def ex22 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno22"), ("type", .str "Annotation"), ("body", .str "http://example.org/note1"), ("target", .obj [("source", .str "http://example.org/page1.html"), ("selector", .obj [("type", .str "XPathSelector"), ("value", .str "/html/body/p[2]/table/tr[2]/td[3]/span")])])]

/-- Model Example 23: Text Quote Selector -/
def ex23 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno23"), ("type", .str "Annotation"), ("body", .str "http://example.org/comment1"), ("target", .obj [("source", .str "http://example.org/page1"), ("selector", .obj [("type", .str "TextQuoteSelector"), ("exact", .str "anotation"), ("prefix", .str "this is an "), ("suffix", .str " that has some")])])]

/-- Model Example 24: Text Position Selector -/
def ex24 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno24"), ("type", .str "Annotation"), ("body", .str "http://example.org/review1"), ("target", .obj [("source", .str "http://example.org/ebook1"), ("selector", .obj [("type", .str "TextPositionSelector"), ("start", .num 412), ("end", .num 795)])])]

/-- Model Example 25: Data Position Selector -/
def ex25 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno25"), ("type", .str "Annotation"), ("body", .str "http://example.org/note1"), ("target", .obj [("source", .str "http://example.org/diskimg1"), ("selector", .obj [("type", .str "DataPositionSelector"), ("start", .num 4096), ("end", .num 4104)])])]

/-- Model Example 26: SVG Selector -/
def ex26 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno26"), ("type", .str "Annotation"), ("body", .str "http://example.org/road1"), ("target", .obj [("source", .str "http://example.org/map1"), ("selector", .obj [("id", .str "http://example.org/svg1"), ("type", .str "SvgSelector")])])]

/-- Model Example 27: SVG Selector, embedded -/
def ex27 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno27"), ("type", .str "Annotation"), ("body", .str "http://example.org/road1"), ("target", .obj [("source", .str "http://example.org/map1"), ("selector", .obj [("type", .str "SvgSelector"), ("value", .str "<svg:svg> ... </svg:svg>")])])]

/-- Model Example 28: Range Selector -/
def ex28 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno28"), ("type", .str "Annotation"), ("body", .str "http://example.org/comment1"), ("target", .obj [("source", .str "http://example.org/page1.html"), ("selector", .obj [("type", .str "RangeSelector"), ("startSelector", .obj [("type", .str "XPathSelector"), ("value", .str "//table[1]/tr[1]/td[2]")]), ("endSelector", .obj [("type", .str "XPathSelector"), ("value", .str "//table[1]/tr[1]/td[4]")])])])]

/-- Model Example 29: Refinement of Selection -/
def ex29 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno29"), ("type", .str "Annotation"), ("body", .str "http://example.org/comment1"), ("target", .obj [("source", .str "http://example.org/page1"), ("selector", .obj [("type", .str "FragmentSelector"), ("value", .str "para5"), ("refinedBy", .obj [("type", .str "TextQuoteSelector"), ("exact", .str "Selected Text"), ("prefix", .str "text before the "), ("suffix", .str " and text after it")])])])]

/-- Model Example 30: State -/
def ex30 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno30"), ("type", .str "Annotation"), ("body", .str "http://example.org/note1"), ("target", .obj [("source", .str "http://example.org/page1"), ("state", .obj [("id", .str "http://example.org/state1")])])]

/-- Model Example 31: Time State -/
def ex31 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno31"), ("type", .str "Annotation"), ("body", .str "http://example.org/note1"), ("target", .obj [("source", .str "http://example.org/page1"), ("state", .obj [("type", .str "TimeState"), ("cached", .str "http://archive.example.org/copy1"), ("sourceDate", .str "2015-07-20T13:30:00Z")])])]

/-- Model Example 32: HTTP Request State -/
def ex32 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno32"), ("type", .str "Annotation"), ("body", .str "http://example.org/description1"), ("target", .obj [("source", .str "http://example.org/resource1"), ("state", .obj [("type", .str "HttpRequestState"), ("value", .str "Accept: application/pdf")])])]

/-- Model Example 33: Refinement of States -/
def ex33 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno33"), ("type", .str "Annotation"), ("body", .str "http://example.org/comment1"), ("target", .obj [("source", .str "http://example.org/ebook1"), ("state", .obj [("type", .str "TimeState"), ("sourceDate", .str "2016-02-01T12:05:23Z"), ("refinedBy", .obj [("type", .str "HttpRequestState"), ("value", .str "Accept: application/pdf"), ("refinedBy", .obj [("type", .str "FragmentSelector"), ("value", .str "page=10"), ("conformsTo", .str "http://tools.ietf.org/rfc/rfc3778")])])])])]

/-- Model Example 34: CSS Style -/
def ex34 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno34"), ("type", .str "Annotation"), ("stylesheet", .str "http://example.org/style1"), ("body", .str "http://example.org/comment1"), ("target", .obj [("source", .str "http://example.org/document1"), ("styleClass", .str "red")])]

/-- Model Example 35: CSS Style, embedded -/
def ex35 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno35"), ("type", .str "Annotation"), ("stylesheet", .obj [("type", .str "CssStylesheet"), ("value", .str ".red { color: red }")]), ("body", .str "http://example.org/body1"), ("target", .obj [("source", .str "http://example.org/target1"), ("styleClass", .str "red")])]

/-- Model Example 36: Rendering Software -/
def ex36 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno36"), ("type", .str "Annotation"), ("body", .str "http://example.org/comment1"), ("target", .obj [("source", .str "http://example.edu/article.pdf"), ("selector", .str "http://example.org/selectors/html-selector1"), ("renderedVia", .obj [("id", .str "http://example.com/pdf-to-html-library"), ("type", .str "Software"), ("schema:softwareVersion", .str "2.5")])])]

/-- Model Example 37: Scope -/
def ex37 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno37"), ("type", .str "Annotation"), ("body", .str "http://example.org/note1"), ("target", .obj [("source", .str "http://example.org/image1"), ("scope", .str "http://example.org/page1")])]

/-- Model Example 38: Annotation Collection -/
def ex38 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/collection1"), ("type", .str "AnnotationCollection"), ("label", .str "Steampunk Annotations"), ("creator", .str "http://example.com/publisher"), ("total", .num 42023), ("first", .str "http://example.org/page1"), ("last", .str "http://example.org/page42")]

/-- Model Example 39: Annotation Page -/
def ex39 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/page1"), ("type", .str "AnnotationPage"), ("partOf", .obj [("id", .str "http://example.org/collection1"), ("label", .str "Steampunk Annotations"), ("total", .num 42023)]), ("next", .str "http://example.org/page2"), ("startIndex", .num 0), ("items", .arr [.obj [("id", .str "http://example.org/anno1"), ("type", .str "Annotation"), ("body", .str "http://example.net/comment1"), ("target", .str "http://example.com/book/chapter1")], .obj [("id", .str "http://example.org/anno2"), ("type", .str "Annotation"), ("body", .str "http://example.net/comment2"), ("target", .str "http://example.com/book/chapter2")]])]

/-- Model Example 40: Annotation Collection with Embedded Page -/
def ex40 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/collection1"), ("type", .str "AnnotationCollection"), ("label", .str "Two Annotations"), ("total", .num 2), ("first", .obj [("id", .str "http://example.org/page1"), ("type", .str "AnnotationPage"), ("startIndex", .num 0), ("items", .arr [.obj [("id", .str "http://example.org/anno1"), ("type", .str "Annotation"), ("body", .str "http://example.net/comment1"), ("target", .str "http://example.com/book/chapter1")], .obj [("id", .str "http://example.org/anno2"), ("type", .str "Annotation"), ("body", .str "http://example.net/comment2"), ("target", .str "http://example.com/book/chapter2")]])])]

/-- Model Example 41: Complete Example -/
def ex41 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno38"), ("type", .str "Annotation"), ("motivation", .str "commenting"), ("creator", .obj [("id", .str "http://example.org/user1"), ("type", .str "Person"), ("name", .str "A. Person"), ("nickname", .str "user1")]), ("created", .str "2015-10-13T13:00:00Z"), ("generator", .obj [("id", .str "http://example.org/client1"), ("type", .str "Software"), ("name", .str "Code v2.1"), ("homepage", .str "http://example.org/homepage1")]), ("generated", .str "2015-10-14T15:13:28Z"), ("stylesheet", .obj [("id", .str "http://example.org/stylesheet1"), ("type", .str "CssStylesheet")]), ("body", .arr [.obj [("type", .str "TextualBody"), ("purpose", .str "tagging"), ("value", .str "love")], .obj [("type", .str "Choice"), ("items", .arr [.obj [("type", .str "TextualBody"), ("purpose", .str "describing"), ("value", .str "I really love this particular bit of text in this XML. No really."), ("format", .str "text/plain"), ("language", .str "en"), ("creator", .str "http://example.org/user1")], .obj [("type", .str "SpecificResource"), ("purpose", .str "describing"), ("source", .obj [("id", .str "http://example.org/comment1"), ("type", .str "Audio"), ("format", .str "audio/mpeg"), ("language", .str "de"), ("creator", .obj [("id", .str "http://example.org/user2"), ("type", .str "Person")])])]])]]), ("target", .obj [("type", .str "SpecificResource"), ("styleClass", .str "mystyle"), ("source", .str "http://example.com/document1"), ("state", .arr [.obj [("type", .str "HttpRequestState"), ("value", .str "Accept: application/xml"), ("refinedBy", .obj [("type", .str "TimeState"), ("sourceDate", .str "2015-09-25T12:00:00Z")])]]), ("selector", .obj [("type", .str "FragmentSelector"), ("value", .str "xpointer(/doc/body/section[2]/para[1])"), ("refinedBy", .obj [("type", .str "TextPositionSelector"), ("start", .num 6), ("end", .num 27)])])])]

/-- Model Example 42: Composite -/
def ex42 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno39"), ("type", .str "Annotation"), ("motivation", .str "commenting"), ("body", .obj [("type", .str "TextualBody"), ("value", .str "These pages together provide evidence of the conspiracy")]), ("target", .obj [("type", .str "Composite"), ("items", .arr [.str "http://example.com/page1", .str "http://example.org/page6", .str "http://example.net/page4"])])]

/-- Model Example 43: List -/
def ex43 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno40"), ("type", .str "Annotation"), ("motivation", .str "tagging"), ("body", .obj [("type", .str "TextualBody"), ("value", .str "important")]), ("target", .obj [("type", .str "List"), ("items", .arr [.str "http://example.com/book/page1", .str "http://example.com/book/page2", .str "http://example.com/book/page3", .str "http://example.com/book/page4"])])]

/-- Model Example 44: Independents -/
def ex44 : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno41"), ("type", .str "Annotation"), ("motivation", .str "classifying"), ("body", .str "http://example.org/vocab/art/portrait"), ("target", .obj [("type", .str "Independents"), ("items", .arr [.str "http://example.com/image1", .str "http://example.net/image2", .str "http://example.com/image4", .str "http://example.org/image9"])])]

/-- Model Example 42 with the proposed class written as a compact IRI (the context does not define `Composite`). -/
def ex42p : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno39"), ("type", .str "Annotation"), ("motivation", .str "commenting"), ("body", .obj [("type", .str "TextualBody"), ("value", .str "These pages together provide evidence of the conspiracy")]), ("target", .obj [("type", .str "oa:Composite"), ("items", .arr [.str "http://example.com/page1", .str "http://example.org/page6", .str "http://example.net/page4"])])]

/-- Model Example 43 with the proposed class written as a compact IRI (the context does not define `List`). -/
def ex43p : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno40"), ("type", .str "Annotation"), ("motivation", .str "tagging"), ("body", .obj [("type", .str "TextualBody"), ("value", .str "important")]), ("target", .obj [("type", .str "oa:List"), ("items", .arr [.str "http://example.com/book/page1", .str "http://example.com/book/page2", .str "http://example.com/book/page3", .str "http://example.com/book/page4"])])]

/-- Model Example 44 with the proposed class written as a compact IRI (the context does not define `Independents`). -/
def ex44p : Json :=
  .obj [("@context", .str "http://www.w3.org/ns/anno.jsonld"), ("id", .str "http://example.org/anno41"), ("type", .str "Annotation"), ("motivation", .str "classifying"), ("body", .str "http://example.org/vocab/art/portrait"), ("target", .obj [("type", .str "oa:Independents"), ("items", .arr [.str "http://example.com/image1", .str "http://example.net/image2", .str "http://example.com/image4", .str "http://example.org/image9"])])]

/-- The 44 examples in order. -/
def modelExamples : List Json := [ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9, ex10, ex11, ex12, ex13, ex14, ex15, ex16, ex17, ex18, ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27, ex28, ex29, ex30, ex31, ex32, ex33, ex34, ex35, ex36, ex37, ex38, ex39, ex40, ex41, ex42, ex43, ex44]

end Owl2Verify.SemWeb.Full.WebAnnotation
