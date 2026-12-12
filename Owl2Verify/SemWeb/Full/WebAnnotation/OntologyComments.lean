import Owl2Verify.SemWeb.Full.WebAnnotation.Compare
/-!
# The ontology http://www.w3.org/ns/oa#: header and comments; the model's motivation descriptions

Added in the completion pass (December 2026). `ontoComments` holds the `rdfs:comment` of every term
of the published ontology (saved as `oa.ttl`), generated mechanically from the saved file; runs of
white space inside a comment are collapsed to one space (modelling note: the Turtle source wraps
long literals). `ontoHeader` is the ontology header (`oa: a owl:Ontology`), transcribed by hand.
`modelMotivationDescriptions` are the descriptions of the thirteen Motivation instances in the table of
Model 3.3.5, transcribed by hand.
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

namespace Gen
/-- `rdfs:comment` of every term of the ontology, in file order (term as CURIE, comment text). -/
def ontoComments : List (String × String) := [
  ("oa:Annotation", "The class for Web Annotations."),
  ("oa:Choice", "A subClass of as:OrderedCollection that conveys to a consuming application that it should select one of the resources in the as:items list to use, rather than all of them. This is typically used to provide a choice of resources to render to the user, based on further supplied properties. If the consuming application cannot determine the user's preference, then it should use the first in the list."),
  ("oa:CssSelector", "A CssSelector describes a Segment of interest in a representation that conforms to the Document Object Model through the use of the CSS selector specification."),
  ("oa:CssStyle", "A resource which describes styles for resources participating in the Annotation using CSS."),
  ("oa:DataPositionSelector", "DataPositionSelector describes a range of data by recording the start and end positions of the selection in the stream. Position 0 would be immediately before the first byte, position 1 would be immediately before the second byte, and so on. The start byte is thus included in the list, but the end byte is not."),
  ("oa:Direction", "A class to encapsulate the different text directions that a textual resource might take. It is not used directly in the Annotation Model, only its three instances."),
  ("oa:FragmentSelector", "The FragmentSelector class is used to record the segment of a representation using the IRI fragment specification defined by the representation's media type."),
  ("oa:HttpRequestState", "The HttpRequestState class is used to record the HTTP request headers that a client SHOULD use to request the correct representation from the resource."),
  ("oa:Motivation", "The Motivation class is used to record the user's intent or motivation for the creation of the Annotation, or the inclusion of the body or target, that it is associated with."),
  ("oa:RangeSelector", "A Range Selector can be used to identify the beginning and the end of the selection by using other Selectors. The selection consists of everything from the beginning of the starting selector through to the beginning of the ending selector, but not including it."),
  ("oa:ResourceSelection", "Instances of the ResourceSelection class identify part (described by an oa:Selector) of another resource (referenced with oa:hasSource), possibly from a particular representation of a resource (described by an oa:State). Please note that ResourceSelection is not used directly in the Web Annotation model, but is provided as a separate class for further application profiles to use, separate from oa:SpecificResource which has many Annotation specific features."),
  ("oa:Selector", "A resource which describes the segment of interest in a representation of a Source resource, indicated with oa:hasSelector from the Specific Resource. This class is not used directly in the Annotation model, only its subclasses."),
  ("oa:SpecificResource", "Instances of the SpecificResource class identify part of another resource (referenced with oa:hasSource), a particular representation of a resource, a resource with styling hints for renders, or any combination of these, as used within an Annotation."),
  ("oa:State", "A State describes the intended state of a resource as applied to the particular Annotation, and thus provides the information needed to retrieve the correct representation of that resource."),
  ("oa:Style", "A Style describes the intended styling of a resource as applied to the particular Annotation, and thus provides the information to ensure that rendering is consistent across implementations."),
  ("oa:SvgSelector", "An SvgSelector defines an area through the use of the Scalable Vector Graphics [SVG] standard. This allows the user to select a non-rectangular area of the content, such as a circle or polygon by describing the region using SVG. The SVG may be either embedded within the Annotation or referenced as an External Resource."),
  ("oa:TextPositionSelector", "The TextPositionSelector describes a range of text by recording the start and end positions of the selection in the stream. Position 0 would be immediately before the first character, position 1 would be immediately before the second character, and so on."),
  ("oa:TextQuoteSelector", "The TextQuoteSelector describes a range of text by copying it, and including some of the text immediately before (a prefix) and after (a suffix) it to distinguish between multiple copies of the same sequence of characters."),
  ("oa:TextualBody", ""),
  ("oa:TimeState", "A TimeState records the time at which the resource's state is appropriate for the Annotation, typically the time that the Annotation was created and/or a link to a persistent copy of the current version."),
  ("oa:XPathSelector", "An XPathSelector is used to select elements and content within a resource that supports the Document Object Model via a specified XPath value."),
  ("oa:PreferContainedDescriptions", "An IRI to signal the client prefers to receive full descriptions of the Annotations from a container, not just their IRIs."),
  ("oa:PreferContainedIRIs", "An IRI to signal that the client prefers to receive only the IRIs of the Annotations from a container, not their full descriptions."),
  ("oa:annotationService", "The object of the relationship is the end point of a service that conforms to the annotation-protocol, and it may be associated with any resource. The expectation of asserting the relationship is that the object is the preferred service for maintaining annotations about the subject resource, according to the publisher of the relationship"),
  ("oa:assessing", "The motivation for when the user intends to provide an assessment about the Target resource."),
  ("oa:bodyValue", "The object of the predicate is a plain text string to be used as the content of the body of the Annotation. The value MUST be an xsd:string and that data type MUST NOT be expressed in the serialization. Note that language MUST NOT be associated with the value either as a language tag, as that is only available for rdf:langString ."),
  ("oa:bookmarking", "The motivation for when the user intends to create a bookmark to the Target or part thereof."),
  ("oa:cachedSource", "A object of the relationship is a copy of the Source resource's representation, appropriate for the Annotation."),
  ("oa:canonical", "A object of the relationship is the canonical IRI that can always be used to deduplicate the Annotation, regardless of the current IRI used to access the representation."),
  ("oa:classifying", "The motivation for when the user intends to that classify the Target as something."),
  ("oa:commenting", "The motivation for when the user intends to comment about the Target."),
  ("oa:describing", "The motivation for when the user intends to describe the Target, as opposed to a comment about them."),
  ("oa:editing", "The motivation for when the user intends to request a change or edit to the Target resource."),
  ("oa:end", "The end property is used to convey the 0-based index of the end position of a range of content."),
  ("oa:exact", "The object of the predicate is a copy of the text which is being selected, after normalization."),
  ("oa:hasBody", "The object of the relationship is a resource that is a body of the Annotation."),
  ("oa:hasEndSelector", "The relationship between a RangeSelector and the Selector that describes the end position of the range."),
  ("oa:hasPurpose", "The purpose served by the resource in the Annotation."),
  ("oa:hasScope", "The scope or context in which the resource is used within the Annotation."),
  ("oa:hasSelector", "The object of the relationship is a Selector that describes the segment or region of interest within the source resource. Please note that the domain ( oa:ResourceSelection ) is not used directly in the Web Annotation model."),
  ("oa:hasSource", "The resource that the ResourceSelection, or its subclass SpecificResource, is refined from, or more specific than. Please note that the domain ( oa:ResourceSelection ) is not used directly in the Web Annotation model."),
  ("oa:hasStartSelector", "The relationship between a RangeSelector and the Selector that describes the start position of the range."),
  ("oa:hasState", "The relationship between the ResourceSelection, or its subclass SpecificResource, and a State resource. Please note that the domain ( oa:ResourceSelection ) is not used directly in the Web Annotation model."),
  ("oa:hasTarget", "The relationship between an Annotation and its Target."),
  ("oa:highlighting", "The motivation for when the user intends to highlight the Target resource or segment of it."),
  ("oa:identifying", "The motivation for when the user intends to assign an identity to the Target or identify what is being depicted or described in the Target."),
  ("oa:linking", "The motivation for when the user intends to link to a resource related to the Target."),
  ("oa:ltrDirection", "The direction of text that is read from left to right."),
  ("oa:moderating", "The motivation for when the user intends to assign some value or quality to the Target."),
  ("oa:motivatedBy", "The relationship between an Annotation and a Motivation that describes the reason for the Annotation's creation."),
  ("oa:prefix", "The object of the property is a snippet of content that occurs immediately before the content which is being selected by the Selector."),
  ("oa:processingLanguage", "The object of the property is the language that should be used for textual processing algorithms when dealing with the content of the resource, including hyphenation, line breaking, which font to use for rendering and so forth. The value must follow the recommendations of BCP47."),
  ("oa:questioning", "The motivation for when the user intends to ask a question about the Target."),
  ("oa:refinedBy", "The relationship between a Selector and another Selector or a State and a Selector or State that should be applied to the results of the first to refine the processing of the source resource."),
  ("oa:renderedVia", "A system that was used by the application that created the Annotation to render the resource."),
  ("oa:replying", "The motivation for when the user intends to reply to a previous statement, either an Annotation or another resource."),
  ("oa:rtlDirection", "The direction of text that is read from right to left."),
  ("oa:sourceDate", "The timestamp at which the Source resource should be interpreted as being applicable to the Annotation."),
  ("oa:sourceDateEnd", "The end timestamp of the interval over which the Source resource should be interpreted as being applicable to the Annotation."),
  ("oa:sourceDateStart", "The start timestamp of the interval over which the Source resource should be interpreted as being applicable to the Annotation."),
  ("oa:start", "The start position in a 0-based index at which a range of content is selected from the data in the source resource."),
  ("oa:styleClass", "The name of the class used in the CSS description referenced from the Annotation that should be applied to the Specific Resource."),
  ("oa:styledBy", "A reference to a Stylesheet that should be used to apply styles to the Annotation rendering."),
  ("oa:suffix", "The snippet of text that occurs immediately after the text which is being selected."),
  ("oa:tagging", "The motivation for when the user intends to associate a tag with the Target."),
  ("oa:textDirection", "The direction of the text of the subject resource. There MUST only be one text direction associated with any given resource."),
  ("oa:via", "A object of the relationship is a resource from which the source resource was retrieved by the providing system.")]
end Gen
export Gen (ontoComments)

/-- The ontology header (`oa: a owl:Ontology ; ...`), predicate and object, in file order. The three
creators are blank nodes `[a foaf:Person; foaf:name ...]`; only their names are kept. -/
def ontoHeader : List (String × String) := [
  ("rdf:type", "owl:Ontology"),
  ("dc:title", "Web Annotation Ontology"),
  ("dcterms:creator", "Benjamin Young"),
  ("dcterms:creator", "Paolo Ciccarese"),
  ("dcterms:creator", "Robert Sanderson"),
  ("dcterms:modified", "2016-11-12T21:28:11Z"),
  ("rdfs:comment", "The Web Annotation ontology defines the terms of the Web Annotation vocabulary. Any changes to this document MUST be from a Working Group in the W3C that has established expertise in the area."),
  ("rdfs:seeAlso", "http://www.w3.org/TR/annotation-vocab/"),
  ("prov:wasRevisionOf", "http://www.openannotation.org/spec/core/20130208/oa.owl"),
  ("owl:versionInfo", "2016-11-12T21:28:11Z")]

/-- Model 3.3.5: the Motivation class and the descriptions of its thirteen instances, as printed in
the table (leading and trailing white space removed). -/
def modelMotivationClassDescription : String :=
  "The Motivation for an Annotation is a reason for its creation, and might include things like Replying to another annotation, Commenting on a resource, or Linking to a related resource."

/-- Model 3.3.5: name and description of each Motivation instance, in table order. -/
def modelMotivationDescriptions : List (String × String) := [
  ("assessing", "The motivation for when the user intends to assess the target resource in some way, rather than simply make a comment about it. For example to write a review or assessment of a book, assess the quality of a dataset, or provide an assessment of a student's work."),
  ("bookmarking", "The motivation for when the user intends to create a bookmark to the Target or part thereof. For example an Annotation that bookmarks the point in a text where the reader finished reading."),
  ("classifying", "The motivation for when the user intends to classify the Target as something. For example to classify an image as a portrait."),
  ("commenting", "The motivation for when the user intends to comment about the Target. For example to provide a commentary about a particular PDF document."),
  ("describing", "The motivation for when the user intends to describe the Target, as opposed to (for example) a comment about it. For example describing the above PDF's contents, rather than commenting on their accuracy."),
  ("editing", "The motivation for when the user intends to request a change or edit to the Target resource. For example an Annotation that requests a typo to be corrected."),
  ("highlighting", "The motivation for when the user intends to highlight the Target resource or segment of it. For example to draw attention to the selected text that the annotator disagrees with."),
  ("identifying", "The motivation for when the user intends to assign an identity to the Target. For example to associate the IRI that identifies a city with a mention of the city in a web page."),
  ("linking", "The motivation for when the user intends to link to a resource related to the Target."),
  ("moderating", "The motivation for when the user intends to assign some value or quality to the Target. For example annotating an Annotation to moderate it up in a trust network or threaded discussion."),
  ("questioning", "The motivation for when the user intends to ask a question about the Target. For example to ask for assistance with a particular section of text, or question its veracity."),
  ("replying", "The motivation for when the user intends to reply to a previous statement, either an Annotation or another resource. For example providing the assistance requested in the above."),
  ("tagging", "The motivation for when the user intends to associate a tag with the Target.")]

/-! ### Checks -/

/-- The saved `oa.ttl` has 68 `rdfs:comment` triples: one for the ontology header and one for each of
the 67 terms (counted with `grep -c rdfs:comment` on the saved file). Every term of the ontology has a
comment entry, and no comment entry names a term the ontology lacks. -/
theorem onto_comments_cover_terms :
    ontoComments.length = 67 ∧ ontoTerms.all (fun t => (ontoComments.map (·.1)).contains t) = true ∧
    ontoComments.all (fun c => ontoTerms.contains c.1) = true ∧
    (ontoHeader.filter (fun p => p.1 == "rdfs:comment")).length = 1 := by decide +kernel

/-- The comment of `oa:TextualBody` is empty (Observation 18: the vocabulary entry 2.1.19 has no
description line either). Stated by lookup: evaluating all 67 comment texts in the kernel runs out of
memory on this machine, so "the only empty comment" (true by reading the saved file) is not a theorem. -/
theorem onto_textual_body_comment_empty : ontoComments.lookup "oa:TextualBody" = some "" := by decide +kernel

/-- Model 3.3.5 describes exactly the thirteen motivations of `modelMotivations`, in the same order. -/
theorem model_motivation_descriptions : modelMotivationDescriptions.map (·.1) = modelMotivations := by
  decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
