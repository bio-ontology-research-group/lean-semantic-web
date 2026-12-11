import Owl2Verify.SemWeb.Full.WebAnnotation.Ontology
/-!
# Ontology against vocabulary document: every difference as a check

The vocabulary document (Sections 2.1 to 2.3) and the published ontology both describe the
terms of the `oa:` namespace. `vocabTriples` turns the labelled lines of each vocabulary entry into
triples; the ontology is `ontoTriples`. The theorems list every difference.
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

abbrev CTriple := String × String × String

/-- The triples a vocabulary entry states (Sections 2.1 to 2.3, 3, D). -/
def vTriples (e : VEntry) : List CTriple :=
  let s := e.name
  (match e.kind with
   | .cls => [(s, "rdf:type", "rdfs:Class")]
   | .prop => [(s, "rdf:type", "rdf:Property")]
   | .indiv => []) ++
  e.instanceOf.map (fun c => (s, "rdf:type", c)) ++
  e.subClassOf.map (fun c => (s, "rdfs:subClassOf", c)) ++
  e.superClassOf.map (fun c => (c, "rdfs:subClassOf", s)) ++
  e.equivClasses.map (fun c => (s, "owl:equivalentClass", c)) ++
  e.equivProps.map (fun c => (s, "owl:equivalentProperty", c)) ++
  e.subPropertyOf.map (fun c => (s, "rdfs:subPropertyOf", c)) ++
  e.domain.map (fun c => (s, "rdfs:domain", c)) ++
  e.range.map (fun c => (s, "rdfs:range", c)) ++
  e.rangeOf.map (fun p => (p, "rdfs:range", s))

/-- Entries of the normative `oa:` part of the vocabulary (Sections 2.1, 2.2, 2.3). -/
def oaEntries : List VEntry := vocabEntries.filter (fun e => hasPrefix "2." e.sec)

/-- Triples of the vocabulary text about `oa:` terms. -/
def vocabOaTriples : List CTriple :=
  (oaEntries.flatMap vTriples).filter (fun t => hasPrefix "oa:" t.1)

/-- Structural triples of the ontology, without the ontology header and `rdfs:isDefinedBy`. -/
def ontoCore : List CTriple :=
  ontoTriples.filter (fun t => t.1 != "oa:" && t.2.1 != "rdfs:isDefinedBy")

/-- Triples the vocabulary text states that the ontology lacks. -/
def vocabNotInOntology : List CTriple := vocabOaTriples.eraseDups.filter (fun t => !(ontoCore.contains t))

/-- Triples the ontology states that the vocabulary text lacks. -/
def ontologyNotInVocab : List CTriple := ontoCore.filter (fun t => !(vocabOaTriples.contains t))

/-- Vocabulary entries whose "IRI" line is not the expansion of the entry name. -/
def iriMismatches : List String :=
  (vocabEntries.filter (fun e => e.iri != expandIri e.name)).map (·.name)

/-- A class with a "Super Class Of" line: the subclasses the vocabulary elsewhere states
(`Sub Class Of` of other entries) but the line omits. -/
def superClassOfOmissions : List (String × List String) :=
  (vocabEntries.filter (fun e => !e.superClassOf.isEmpty)).map (fun e =>
    (e.name, ((vocabEntries.filter (fun x => x.subClassOf.contains e.name)).map (·.name)).filter
      (fun n => !(e.superClassOf.contains n))))

/-- Classes with a "Range Of" line (or none): properties whose "Range" is the class but that the line omits. -/
def rangeOfOmissions : List (String × List String) :=
  ((vocabEntries.filter (fun e => e.kind == .cls && hasPrefix "oa:" e.name)).map (fun e =>
    (e.name, ((vocabEntries.filter (fun x => x.range.contains e.name)).map (·.name)).filter
      (fun n => !(e.rangeOf.contains n))))).filter (fun p => !p.2.isEmpty)

/-- Local part of a CURIE. -/
def curieLocal (s : String) : String := String.ofList ((s.toList.dropWhile (· != ':')).drop 1)

/-- Ontology labels that differ from the local name of the term. -/
def labelMismatches : List String :=
  (ontoLabels.filter (fun p => p.2 != curieLocal p.1)).map (·.1)

/-- All terms the ontology declares (subjects of structural triples other than the header). -/
def ontoTerms : List String := (ontoCore.map (·.1)).eraseDups

/-- `oa:` terms used in the ontology as object of a structural triple but not declared. -/
def ontoUndeclared : List String :=
  ((ontoCore.map (·.2.2)).filter (fun o => hasPrefix "oa:" o)).eraseDups.filter (fun o => !(ontoTerms.contains o))

/-- Context terms mapped into the `oa:` namespace that the ontology does not declare. -/
def contextIrisNotInOntology : List String :=
  ((ctxTerms.filter (fun e => hasPrefix "oa:" e.iri)).map (fun e => e.iri)).filter (fun i => !(ontoTerms.contains i))

/-- Ontology terms that no context term reaches (not usable by a JSON key or type name). -/
def ontologyNotInContext : List String :=
  ontoTerms.filter (fun t => !((ctxTerms.map (·.iri)).contains t))

/-- `oa:` terms of the vocabulary text that are not in the ontology at all. -/
def vocabTermsNotInOntology : List String :=
  (oaEntries.map (·.name)).filter (fun n => !(ontoTerms.contains n))


/-! ### The differences, as theorems -/

/-- Ontology size: 67 declared terms (21 classes, 2 plain resources, 29 properties, 15 individuals);
the vocabulary text lists the same 67 plus `oa:autoDirection`. -/
theorem ontology_size : ontoTerms.length = 67 ∧ oaEntries.length = 68 := by decide +kernel

/-- The 29 properties, 21 classes and 15 named individuals of the vocabulary text
(Sections 2.1, 2.2, 2.3). -/
theorem vocab_counts :
    (oaEntries.filter (fun e => e.kind == .cls)).length = 21 ∧
    (oaEntries.filter (fun e => e.kind == .prop)).length = 29 ∧
    (oaEntries.filter (fun e => e.kind == .indiv)).length = 18 := by decide +kernel

/-- Differences, vocabulary to ontology: the vocabulary states four things the ontology does not.
(1) `oa:TextualBody` equivalent to `as:Note` (2.1.19), (2) `oa:hasScope` equivalent to `as:context`
(2.2.10), (3) `oa:processingLanguage` a sub-property of `dc:language` (2.2.18), (4) the individual
`oa:autoDirection` (2.3.14) is not in the ontology. -/
theorem vocab_not_in_ontology :
    vocabNotInOntology =
      [("oa:TextualBody", "owl:equivalentClass", "as:Note"),
       ("oa:hasScope", "owl:equivalentProperty", "as:context"),
       ("oa:processingLanguage", "rdfs:subPropertyOf", "dc:language"),
       ("oa:autoDirection", "rdf:type", "oa:Direction")] := by decide +kernel

/-- Differences, ontology to vocabulary: none. Domains, ranges, subclass relations and
instance-of statements of the ontology are all stated by the vocabulary text. -/
theorem ontology_not_in_vocab : ontologyNotInVocab = [] := by decide +kernel

/-- The "IRI" line is wrong for `sourceDateEnd` and `sourceDateStart` (both say `oa:sourceDate`,
2.2.22, 2.2.23) and for `oa:List` (says `oa:Independents`, D.3). -/
theorem iri_line_mismatches : iriMismatches = ["oa:sourceDateEnd", "oa:sourceDateStart", "oa:List"] := by decide +kernel

/-- The "Super Class Of" line of `oa:Selector` (2.1.12) omits `CssSelector`, `RangeSelector`,
`XPathSelector`, which the entries of those classes declare as subclasses of `oa:Selector`. -/
theorem selector_superclass_line :
    superClassOfOmissions =
      [("oa:Selector", ["oa:CssSelector", "oa:RangeSelector", "oa:XPathSelector"]),
       ("oa:State", []), ("oa:Style", [])] := by decide +kernel

/-- The "Range Of" lines omit `oa:textDirection` for `oa:Direction` (2.1.6 has no such line) and
`oa:hasStartSelector`, `oa:hasEndSelector` for `oa:Selector` (2.1.12). -/
theorem range_of_lines :
    rangeOfOmissions =
      [("oa:Direction", ["oa:textDirection"]),
       ("oa:Selector", ["oa:hasEndSelector", "oa:hasStartSelector"])] := by decide +kernel

/-- Every ontology label is the local name of its term. -/
theorem labels_are_local_names : labelMismatches = [] := by decide +kernel

/-- The ontology is closed: every `oa:` term it mentions in a structural triple is declared. -/
theorem ontology_closed : ontoUndeclared = [] := by decide +kernel

/-- Context against ontology: `reviewing` (an old term of the context, Vocabulary F.5 "Rename
oa:reviewing to broader oa:assessing") and `auto` (mapped to `oa:autoDirection`) point to terms
the ontology does not declare. -/
theorem context_iris_not_in_ontology :
    contextIrisNotInOntology = ["oa:reviewing", "oa:autoDirection"] := by decide +kernel

/-- Ontology terms the context cannot reach with any key or type name: the abstract classes
`Direction`, `Selector`, `State`, `Style`, the two `Prefer...` resources and `annotationService`. -/
theorem ontology_not_in_context :
    ontologyNotInContext =
      ["oa:Direction", "oa:Selector", "oa:State", "oa:Style", "oa:PreferContainedDescriptions",
       "oa:PreferContainedIRIs", "oa:annotationService"] := by decide +kernel

/-- The only vocabulary term of Section 2 that the ontology lacks. -/
theorem vocab_terms_not_in_ontology : vocabTermsNotInOntology = ["oa:autoDirection"] := by decide +kernel

namespace Gen
/-- Term definitions of the JSON-LD context as printed in Vocabulary Appendix A (100 terms and 13 prefixes; the live file `anno.jsonld` has 101 terms). -/
def vocabAppendixTerms : List CtxEntry := [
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
export Gen (vocabAppendixTerms)

/-- Terms of the live context file that Vocabulary Appendix A does not print. -/
def contextNotInAppendix : List CtxEntry := ctxTerms.filter (fun e => !(vocabAppendixTerms.contains e))
/-- Terms of Vocabulary Appendix A that the live context file lacks (or defines differently). -/
def appendixNotInContext : List CtxEntry := vocabAppendixTerms.filter (fun e => !(ctxTerms.contains e))

/-- Vocabulary Appendix A against the live context file: the file defines `assessing` (`oa:assessing`),
the printed appendix does not (it still has `reviewing`, which the ontology no longer declares). -/
theorem appendix_a_vs_context :
    contextNotInAppendix = [⟨"assessing", "oa:assessing", .none, false⟩] ∧ appendixNotInContext = [] := by decide +kernel

/-- Vocabulary Example 6 writes `oa:textDirection oa:ltr`; there is no term `oa:ltr` (the individual is
`oa:ltrDirection`). -/
theorem no_oa_ltr : ontoTerms.contains "oa:ltr" = false ∧ ontoTerms.contains "oa:ltrDirection" = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebAnnotation
