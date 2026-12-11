import Owl2Verify.SemWeb.Full.WebAnnotation.Base
/-!
# The JSON-LD context http://www.w3.org/ns/anno.jsonld, term by term

Vocabulary Appendix A ("JSON-LD Context", non-normative but RECOMMENDED) and the live context
file `anno.jsonld`. Each term definition is one row of `ctxTerms`; the prefixes are
`ctxPrefixes`. The table is generated mechanically from the saved file and compared in this
file with the key index of the model (Model Appendix C and the model tables).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-- Type coercion of a term definition: none, `"@type": "@id"`, `"@type": "@vocab"`, or a datatype. -/
inductive Coerce where
  | none
  | id
  | vocab
  | dtype (iri : String)
  deriving DecidableEq, Repr

/-- One term definition of the context: term, mapped IRI (as a compact IRI, or a keyword),
type coercion and whether `"@container": "@list"`. -/
structure CtxEntry where
  term : String
  iri : String
  coerce : Coerce
  list : Bool
  deriving DecidableEq, Repr

namespace Gen
/-- Prefix declarations of the context (Appendix A of the vocabulary, file anno.jsonld). -/
def ctxPrefixes : List (String × String) := [
  ("oa", "http://www.w3.org/ns/oa#"),
  ("dc", "http://purl.org/dc/elements/1.1/"),
  ("dcterms", "http://purl.org/dc/terms/"),
  ("dctypes", "http://purl.org/dc/dcmitype/"),
  ("foaf", "http://xmlns.com/foaf/0.1/"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
  ("skos", "http://www.w3.org/2004/02/skos/core#"),
  ("xsd", "http://www.w3.org/2001/XMLSchema#"),
  ("iana", "http://www.iana.org/assignments/relation/"),
  ("owl", "http://www.w3.org/2002/07/owl#"),
  ("as", "http://www.w3.org/ns/activitystreams#"),
  ("schema", "http://schema.org/")]

/-- Term definitions of the context, in file order. -/
def ctxTerms : List CtxEntry := [
  ⟨"id", "@id", .id, false⟩,
  ⟨"type", "@type", .id, false⟩,
  ⟨"Annotation", "oa:Annotation", .none, false⟩,
  ⟨"Dataset", "dctypes:Dataset", .none, false⟩,
  ⟨"Image", "dctypes:StillImage", .none, false⟩,
  ⟨"Video", "dctypes:MovingImage", .none, false⟩,
  ⟨"Audio", "dctypes:Sound", .none, false⟩,
  ⟨"Text", "dctypes:Text", .none, false⟩,
  ⟨"TextualBody", "oa:TextualBody", .none, false⟩,
  ⟨"ResourceSelection", "oa:ResourceSelection", .none, false⟩,
  ⟨"SpecificResource", "oa:SpecificResource", .none, false⟩,
  ⟨"FragmentSelector", "oa:FragmentSelector", .none, false⟩,
  ⟨"CssSelector", "oa:CssSelector", .none, false⟩,
  ⟨"XPathSelector", "oa:XPathSelector", .none, false⟩,
  ⟨"TextQuoteSelector", "oa:TextQuoteSelector", .none, false⟩,
  ⟨"TextPositionSelector", "oa:TextPositionSelector", .none, false⟩,
  ⟨"DataPositionSelector", "oa:DataPositionSelector", .none, false⟩,
  ⟨"SvgSelector", "oa:SvgSelector", .none, false⟩,
  ⟨"RangeSelector", "oa:RangeSelector", .none, false⟩,
  ⟨"TimeState", "oa:TimeState", .none, false⟩,
  ⟨"HttpRequestState", "oa:HttpRequestState", .none, false⟩,
  ⟨"CssStylesheet", "oa:CssStyle", .none, false⟩,
  ⟨"Choice", "oa:Choice", .none, false⟩,
  ⟨"Person", "foaf:Person", .none, false⟩,
  ⟨"Software", "as:Application", .none, false⟩,
  ⟨"Organization", "foaf:Organization", .none, false⟩,
  ⟨"AnnotationCollection", "as:OrderedCollection", .none, false⟩,
  ⟨"AnnotationPage", "as:OrderedCollectionPage", .none, false⟩,
  ⟨"Audience", "schema:Audience", .none, false⟩,
  ⟨"Motivation", "oa:Motivation", .none, false⟩,
  ⟨"bookmarking", "oa:bookmarking", .none, false⟩,
  ⟨"classifying", "oa:classifying", .none, false⟩,
  ⟨"commenting", "oa:commenting", .none, false⟩,
  ⟨"describing", "oa:describing", .none, false⟩,
  ⟨"editing", "oa:editing", .none, false⟩,
  ⟨"highlighting", "oa:highlighting", .none, false⟩,
  ⟨"identifying", "oa:identifying", .none, false⟩,
  ⟨"linking", "oa:linking", .none, false⟩,
  ⟨"moderating", "oa:moderating", .none, false⟩,
  ⟨"questioning", "oa:questioning", .none, false⟩,
  ⟨"replying", "oa:replying", .none, false⟩,
  ⟨"reviewing", "oa:reviewing", .none, false⟩,
  ⟨"assessing", "oa:assessing", .none, false⟩,
  ⟨"tagging", "oa:tagging", .none, false⟩,
  ⟨"auto", "oa:autoDirection", .none, false⟩,
  ⟨"ltr", "oa:ltrDirection", .none, false⟩,
  ⟨"rtl", "oa:rtlDirection", .none, false⟩,
  ⟨"body", "oa:hasBody", .id, false⟩,
  ⟨"target", "oa:hasTarget", .id, false⟩,
  ⟨"source", "oa:hasSource", .id, false⟩,
  ⟨"selector", "oa:hasSelector", .id, false⟩,
  ⟨"state", "oa:hasState", .id, false⟩,
  ⟨"scope", "oa:hasScope", .id, false⟩,
  ⟨"refinedBy", "oa:refinedBy", .id, false⟩,
  ⟨"startSelector", "oa:hasStartSelector", .id, false⟩,
  ⟨"endSelector", "oa:hasEndSelector", .id, false⟩,
  ⟨"renderedVia", "oa:renderedVia", .id, false⟩,
  ⟨"creator", "dcterms:creator", .id, false⟩,
  ⟨"generator", "as:generator", .id, false⟩,
  ⟨"rights", "dcterms:rights", .id, false⟩,
  ⟨"homepage", "foaf:homepage", .id, false⟩,
  ⟨"via", "oa:via", .id, false⟩,
  ⟨"canonical", "oa:canonical", .id, false⟩,
  ⟨"stylesheet", "oa:styledBy", .id, false⟩,
  ⟨"cached", "oa:cachedSource", .id, false⟩,
  ⟨"conformsTo", "dcterms:conformsTo", .id, false⟩,
  ⟨"items", "as:items", .id, true⟩,
  ⟨"partOf", "as:partOf", .id, false⟩,
  ⟨"first", "as:first", .id, false⟩,
  ⟨"last", "as:last", .id, false⟩,
  ⟨"next", "as:next", .id, false⟩,
  ⟨"prev", "as:prev", .id, false⟩,
  ⟨"audience", "schema:audience", .id, false⟩,
  ⟨"motivation", "oa:motivatedBy", .vocab, false⟩,
  ⟨"purpose", "oa:hasPurpose", .vocab, false⟩,
  ⟨"textDirection", "oa:textDirection", .vocab, false⟩,
  ⟨"accessibility", "schema:accessibilityFeature", .none, false⟩,
  ⟨"bodyValue", "oa:bodyValue", .none, false⟩,
  ⟨"format", "dc:format", .none, false⟩,
  ⟨"language", "dc:language", .none, false⟩,
  ⟨"processingLanguage", "oa:processingLanguage", .none, false⟩,
  ⟨"value", "rdf:value", .none, false⟩,
  ⟨"exact", "oa:exact", .none, false⟩,
  ⟨"prefix", "oa:prefix", .none, false⟩,
  ⟨"suffix", "oa:suffix", .none, false⟩,
  ⟨"styleClass", "oa:styleClass", .none, false⟩,
  ⟨"name", "foaf:name", .none, false⟩,
  ⟨"email", "foaf:mbox", .none, false⟩,
  ⟨"email_sha1", "foaf:mbox_sha1sum", .none, false⟩,
  ⟨"nickname", "foaf:nick", .none, false⟩,
  ⟨"label", "rdfs:label", .none, false⟩,
  ⟨"created", "dcterms:created", (.dtype "xsd:dateTime"), false⟩,
  ⟨"modified", "dcterms:modified", (.dtype "xsd:dateTime"), false⟩,
  ⟨"generated", "dcterms:issued", (.dtype "xsd:dateTime"), false⟩,
  ⟨"sourceDate", "oa:sourceDate", (.dtype "xsd:dateTime"), false⟩,
  ⟨"sourceDateStart", "oa:sourceDateStart", (.dtype "xsd:dateTime"), false⟩,
  ⟨"sourceDateEnd", "oa:sourceDateEnd", (.dtype "xsd:dateTime"), false⟩,
  ⟨"start", "oa:start", (.dtype "xsd:nonNegativeInteger"), false⟩,
  ⟨"end", "oa:end", (.dtype "xsd:nonNegativeInteger"), false⟩,
  ⟨"total", "as:totalItems", (.dtype "xsd:nonNegativeInteger"), false⟩,
  ⟨"startIndex", "as:startIndex", (.dtype "xsd:nonNegativeInteger"), false⟩]

end Gen

export Gen (ctxPrefixes ctxTerms)

/-- Look a term up in the context. -/
def ctxLookup (t : String) : Option CtxEntry := ctxTerms.find? (fun e => e.term == t)

/-- Split at the first colon. -/
def splitColon : List Char → Option (List Char × List Char)
  | [] => none
  | ':' :: r => some ([], r)
  | c :: r => (splitColon r).map (fun p => (c :: p.1, p.2))

/-- Expand a compact IRI with the context prefixes; anything else (absolute IRIs, other
schemes, relative references) is returned unchanged. -/
def expandIri (s : String) : String :=
  match splitColon s.toList with
  | some (p, l) =>
    match ctxPrefixes.find? (fun q => q.1 == String.ofList p) with
    | some q => q.2 ++ String.ofList l
    | none => s
  | none => s

/-- The IRI a term is mapped to (a keyword stays a keyword). -/
def CtxEntry.expanded (e : CtxEntry) : String := expandIri e.iri

/-- IRI of a JSON key used as a predicate: a term of the context, or a compact IRI with a known
prefix (the extension mechanism of Vocabulary 4, e.g. `schema:softwareVersion`); `none` for
keywords and unknown keys (which JSON-LD drops). -/
def keyPred (k : String) : Option String :=
  match ctxLookup k with
  | some e => if e.iri.toList.head? == some '@' then none else some e.expanded
  | none =>
    match splitColon k.toList with
    | some (p, _) => if (ctxPrefixes.find? (fun q => q.1 == String.ofList p)).isSome then some (expandIri k) else none
    | none => none

/-- IRI of a class name used as a value of `type` (or of a `@vocab`-coerced value). -/
def typeIri (s : String) : String :=
  match ctxLookup s with
  | some e => e.expanded
  | none => expandIri s

/-! ### Frequently used IRIs -/
def oa (l : String) : String := "http://www.w3.org/ns/oa#" ++ l
def asv (l : String) : String := "http://www.w3.org/ns/activitystreams#" ++ l
def dcterms (l : String) : String := "http://purl.org/dc/terms/" ++ l
def dce (l : String) : String := "http://purl.org/dc/elements/1.1/" ++ l
def foaf (l : String) : String := "http://xmlns.com/foaf/0.1/" ++ l
def rdfv (l : String) : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ l
def rdfsv (l : String) : String := "http://www.w3.org/2000/01/rdf-schema#" ++ l
def xsd (l : String) : String := "http://www.w3.org/2001/XMLSchema#" ++ l
def schemaorg (l : String) : String := "http://schema.org/" ++ l

/-- Does the coercion make the value of the term a resource reference (IRI) rather than a literal? -/
def Coerce.isRef : Coerce → Bool
  | .id => true
  | .vocab => true
  | _ => false

/-! ### The model's own key index

Kind of each JSON key as the model's tables label it ("Property": literal value; "Relationship":
IRI or object). Section numbers are those of the model. -/

inductive TermKind where
  | property | relationship | cls | instance
  deriving DecidableEq, Repr

/-- Keys of the model tables (Model 3 and 4, 5), with the kind the table gives. The `type` rows
of the Collection and Page tables say "Property" (Model 5.1, 5.2); the other tables say
"Relationship" (Observation). -/
def modelKeys : List (String × TermKind) := [
  ("@context", .property), ("id", .property), ("type", .relationship),      -- 3.1
  ("body", .relationship), ("target", .relationship),                        -- 3.1
  ("format", .property), ("language", .property),                            -- 3.2.1
  ("processingLanguage", .property), ("textDirection", .relationship),       -- 3.2.1
  ("value", .property), ("bodyValue", .property), ("items", .relationship),  -- 3.2.4, 3.2.5, 3.2.7
  ("creator", .relationship), ("created", .property),                        -- 3.3.1
  ("generator", .relationship), ("generated", .property), ("modified", .property),
  ("name", .property), ("nickname", .property), ("email", .relationship),    -- 3.3.2
  ("email_sha1", .property), ("homepage", .relationship),
  ("audience", .relationship), ("accessibility", .property),                 -- 3.3.3, 3.3.4
  ("motivation", .relationship), ("purpose", .relationship),                 -- 3.3.5
  ("rights", .relationship), ("canonical", .relationship), ("via", .relationship),  -- 3.3.6, 3.3.7
  ("source", .relationship), ("selector", .relationship),                    -- 4, 4.2
  ("conformsTo", .relationship),                                             -- 4.2.1
  ("exact", .property), ("prefix", .property), ("suffix", .property),        -- 4.2.4
  ("start", .property), ("end", .property),                                  -- 4.2.5, 4.2.6
  ("startSelector", .relationship), ("endSelector", .relationship),          -- 4.2.8
  ("refinedBy", .relationship), ("state", .relationship),                    -- 4.2.9, 4.3
  ("sourceDate", .property), ("sourceDateStart", .property),                 -- 4.3.1
  ("sourceDateEnd", .property), ("cached", .relationship),
  ("stylesheet", .relationship), ("styleClass", .property),                  -- 4.4
  ("renderedVia", .relationship), ("scope", .relationship),                  -- 4.5, 4.6
  ("label", .property), ("total", .property),                                -- 5.1
  ("first", .relationship), ("last", .relationship),
  ("partOf", .relationship), ("next", .relationship), ("prev", .relationship),  -- 5.2
  ("startIndex", .property)]

/-- Classes (type values) the model names. `Sound` is the model's word for the class that the
context calls `Audio` (Observation). -/
def modelClasses : List String := [
  "Annotation", "Dataset", "Image", "Video", "Sound", "Text", "TextualBody", "Choice",
  "Person", "Organization", "Software", "Motivation", "SpecificResource",
  "FragmentSelector", "CssSelector", "XPathSelector", "TextQuoteSelector",
  "TextPositionSelector", "DataPositionSelector", "SvgSelector", "RangeSelector",
  "TimeState", "HttpRequestState", "CssStylesheet", "AnnotationCollection", "AnnotationPage"]

/-- The thirteen Motivation instances of Model 3.3.5. -/
def modelMotivations : List String := [
  "assessing", "bookmarking", "classifying", "commenting", "describing", "editing",
  "highlighting", "identifying", "linking", "moderating", "questioning", "replying", "tagging"]

/-- The three text directions of Model 3.2.1. -/
def modelDirections : List String := ["ltr", "rtl", "auto"]

/-- Model terms that the context does not define. -/
def modelTermsMissingFromContext : List String :=
  (modelKeys.map (·.1) ++ modelClasses ++ modelMotivations ++ modelDirections).filter
    (fun t => (ctxLookup t).isNone)

/-- Context terms that no model table lists. -/
def contextTermsNotInModel : List String :=
  (ctxTerms.map (·.term)).filter (fun t =>
    !((modelKeys.map (·.1) ++ modelClasses ++ modelMotivations ++ modelDirections).contains t))

/-- Relationship keys whose context definition does not coerce to a reference (so the value
becomes a literal in RDF). -/
def relationshipsNotCoerced : List String :=
  (modelKeys.filter (fun p => p.2 == .relationship)).map (·.1) |>.filter (fun k =>
    match ctxLookup k with
    | some e => !(e.coerce.isRef)
    | none => false)

/-- Property keys whose context definition coerces to a reference. -/
def propertiesCoerced : List String :=
  (modelKeys.filter (fun p => p.2 == .property)).map (·.1) |>.filter (fun k =>
    match ctxLookup k with
    | some e => e.coerce.isRef
    | none => false)

/-- Duplicate terms in the context table. -/
def duplicateTerms : List String :=
  (ctxTerms.map (·.term)).filter (fun t => ((ctxTerms.map (·.term)).filter (· == t)).length > 1)


/-! ### Checks on the context -/

/-- The context has 114 entries: 13 prefixes and 101 term definitions. -/
theorem ctx_size : ctxPrefixes.length = 13 ∧ ctxTerms.length = 101 := by decide +kernel

/-- No term is defined twice. -/
theorem ctx_terms_unique : duplicateTerms = [] := by decide +kernel

/-- Model 3 (tables) against the context: the only model term the context lacks is `Sound`
(the context says `Audio` for the same class). -/
theorem model_terms_missing_from_context : modelTermsMissingFromContext = ["@context", "Sound"] := by decide +kernel

/-- Context terms that no model table lists: `Audio` (the model's `Sound`), `ResourceSelection`
(not used directly in the model), `Audience` (a schema.org class, Model 3.3.3) and `reviewing`
(an old name of `assessing`, kept in the context but absent from the ontology). -/
theorem context_terms_not_in_model :
    contextTermsNotInModel = ["Audio", "ResourceSelection", "Audience", "reviewing"] := by decide +kernel

/-- Model tables say "Relationship" for `email`, but the context gives it no `@id` coercion. -/
theorem relationships_not_coerced : relationshipsNotCoerced = ["email"] := by decide +kernel

/-- The only key the model calls "Property" that the context coerces to a reference is `id`
(its value is an IRI; the table labels it "Property"). -/
theorem properties_coerced : propertiesCoerced = ["id"] := by decide +kernel

/-- `Audio` and `Sound`: the context maps `Audio` to `dctypes:Sound`. -/
theorem audio_is_sound : (ctxLookup "Audio").map (·.expanded) = some "http://purl.org/dc/dcmitype/Sound" := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
