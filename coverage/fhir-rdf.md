# FHIR RDF Representation (HL7 FHIR R5): Lean translation coverage

## Documents

- HL7 FHIR R5 (v5.0.0, "R5 - STU", generated 26 March 2023), page "Resource Description Framework (RDF) Representation", section 2.1.6.6, Maturity Level 3, Standards Status Trial Use. https://hl7.org/fhir/R5/rdf.html, saved as `$DATA/semweb-audit-scratch/full/fhir-rdf/src/rdf-r5.html` (text copy `rdf-r5.txt`). The second URL https://hl7.org/fhir/rdf.html serves the same page (saved `rdf-current.html` / `.txt`); the only difference is the status banner sentence. No errata page exists for FHIR pages (changes go through the HL7 Jira tracker); none was saved.
- Dependency: HL7 FHIR R5 "Datatypes", section 2.1.28.0 (Normative / partially normative), https://hl7.org/fhir/R5/datatypes.html, saved `datatypes-r5.html` / `datatypes-r5.txt`. Translated only as far as the RDF mapping needs it: the primitive types (2.1.28.0.1, with the notes and 2.1.28.0.1.1) and the list of datatypes that may carry modifier extensions. The general-purpose complex types (2.1.28.0.2 onwards) are a parameter.
- Dependency: the R5 ShEx schema `fhir.shex` that 2.1.6.6.3 names as "the complete FHIR RDF schema", https://hl7.org/fhir/R5/fhir.shex, saved `fhir-r5.shex`. Only its primitive-type datatypes and the `<xhtml>` shape are transcribed; ShEx itself is not modelled.
- Lean files: `LeanSemanticWeb/Specs/FhirRdf.lean` (umbrella) and `LeanSemanticWeb/Specs/FhirRdf/{Basics,Model,Serialize,Examples,Gaps}.lean`, namespace `LeanSemanticWeb.Specs.FhirRdf`. No other `LeanSemanticWeb` module is imported. `isUcschar`, `isIunreserved`, `hexUpper`, `pctOctet` and `iriSafe` are copied (lightly adapted) from `LeanSemanticWeb/Specs/R2rml/Core.lean`, because Appendix 1 uses R2RML 7.3. There is no earlier fragment module or audit report for FHIR, so every observation is new.

## Summary

- Inventory: 122 items (89 from the RDF page, 33 from the Datatypes page and `fhir.shex`). Status: 87 full, 2 simplified, 16 parameter, 1 omitted, 16 informative. The simplified rows are the ShEx validation of 2.1.6.6.3 and the lossless round trip of 2.1.6.6.5; the omitted row is the intent of an IRI stem (2.1.6.6.8).
- Lean: 2571 lines in 6 files; 82 theorems, no `example`s. 39 theorems (file `Examples`) are `decide` checks against the page's examples, 18 (file `Gaps`) are checks and general proofs for the Turtle writer, inline places, lexical forms and stem rules; 25 are general proofs (serializer invariants, focal resource, Appendix 1 relational reading, ShEx table inheritance, policy ranges).
- How it is organised. FHIR content is an element tree (`Elem`: kind, optional primitive value, named single or repeating children, a flag for choice elements). `serialize` maps it to an RDF graph following 2.1.6.6.3.1 to 2.1.6.6.3.12; the parameters are collected in `Env` (choice of `fhir:v` datatype, reference resolution, the HL7 IRI-stem registry, RFC 3987 syntax, whether the optional `fhir:link` and concept types are emitted). `decode` reads a graph back from its focal resource, given the FHIR definitions as a parameter (`Schema`); round trips are checked on every example. Main general theorems: `serialize_literal_only_v`, `serialize_subjects`, `serialize_treeRoot_only_root`, `serialize_has_treeRoot`, `focal_serialize`. `#print axioms` on the main theorems: only `propext`, `Classical.choice`, `Quot.sound`.
- The three most important limits, in plain words: (1) Turtle text is neither written nor parsed: the model works on RDF graphs, and the examples' Turtle was transcribed into triples by hand. (2) The FHIR definitions (which children each type has, their types, cardinalities, which are mandatory) are a parameter; only an excerpt sufficient for the examples is given, so the round-trip claim of 2.1.6.6.5 is checked on 9 examples, not proved in general. (3) Which XSD datatype a primitive value gets is under-determined by the page; it is a parameter with two instances (the list in 2.1.6.6.3.6 read literally, and the datatypes of `fhir.shex`), and the page's own examples need different instances (Observations 5, 15).

## Coverage table

### RDF page (2.1.6.6)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2.1.6.6 | "FHIR resources can be represented as an RDF graph serialized in the Turtle format" | `serialize`, `Graph`, `Gaps.turtleDoc`, `Gaps.tripleTurtle`, `Gaps.termTurtle`, `Gaps.escL`, `Gaps.unescL_escL`, `Gaps.turtle_typed`, `Gaps.medReq_turtle_lines` | full | The graph is written as Turtle text (one statement per line, `<iri>`, `_:b<n>`, string literals with `^^<datatype>`, the Turtle escapes for quote, backslash, line feed and carriage return); unescaping the escaped literal gives the literal back (`unescL_escL`). The page says "can be represented", so a writer is the content; no Turtle parser is needed. |
| 2.1.6.6 | Purpose, comparison with JSON/XML, table of contents | - | informative | No formal content. |
| 2.1.6.6.1 | Per-resource Turtle templates (cardinalities, types in comments) | `Schema` | parameter | Per-resource definitions not transcribed; `Examples.exField` is an excerpt. |
| 2.1.6.6.1 | "replace the contents of the property values with valid content as described by the type rules" | `Schema`, `lexValid` | parameter | Type rules come from the definitions. |
| 2.1.6.6.1 | "Nodes are never empty ... SHALL have properties as defined for its type, or 1 or more extensions" | `Elem.wf`, `empty_nodes_rejected` | full | Read as: a value or at least one child. |
| 2.1.6.6.1 | "R! denotes that a relationship is mandatory ... (or in an array, at least one item)" | `mandatoryPresent` | full | Which elements are mandatory comes from `Schema`. |
| 2.1.6.6.1 | `fhir:nodeRole fhir:treeRoot # if this is the parser root` in the template | `rootTriples` | full | |
| 2.1.6.6.1 | Nicely formatted Turtle "not required or expected" | (graph model) | full | Layout is not represented. |
| 2.1.6.6.2 | Observation `Obs123` example | `Examples.obs123`, `obs123_serialize`, `obs123_wf`, `obs123_roundtrip` | full | Exact graph equality (as sets). |
| 2.1.6.6.2 | Ontology header `owl:Ontology`, `owl:imports fhir:fhir.ttl`, `owl:versionIRI` | `ontologyHeader`, `obs123_header` | informative | Example of "Metadata to help OWL interpretation"; no sentence states when it is required, so the row states no requirement. The header is kept as a checked example. Observation 2. |
| 2.1.6.6.2 | Explanation of Turtle syntax (`<...>`, prefixed names, `;`, `[ ]`, `^^`) | - | informative | Tutorial on Turtle; states no requirement on FHIR RDF. |
| 2.1.6.6.3 | "FHIR RDF mandates support specifically for Turtle" | `SupportsTurtle` | full | |
| 2.1.6.6.3 | "the use of Turtle for FHIR RDF uses the specialized media type application/fhir+turtle" | `fhirTurtleMediaType`, `turtleMediaType` | full | |
| 2.1.6.6.3 | "FHIR uses Shape Expressions (ShEx) to define and validate FHIR RDF. See fhir.shex" | `shexDatatypes`, `ClosedShape`, `xhtmlShape` | simplified | Only the primitive datatypes and closed-shape predicate sets; ShEx validation not modelled. Observations 8, 17, 18. |
| 2.1.6.6.3 | Each Resource page links its subset of fhir.shex | - | informative | Publication detail, no requirement. |
| 2.1.6.6.3 | "The media type for ShEx is text/shex" | `shexMediaType` | full | |
| 2.1.6.6.3.1 | "Each resource is represented as a set of RDF triples" | `serialize` | full | |
| 2.1.6.6.3.1 | Persistent identity = URL; otherwise identity of the root document `<>` | `Identity`, `Identity.term`, `obs123_document_identity` | full | The document IRI is an argument (base IRI resolution of `<>` is Turtle's). |
| 2.1.6.6.3.1 | Focal resource is the one with `fhir:nodeRole fhir:treeRoot` | `rootTriples`, `treeRoots`, `focal`, `serialize_has_treeRoot`, `serialize_treeRoot_only_root`, `focal_serialize` | full | |
| 2.1.6.6.3.1 | More than one treeRoot: "cannot be determined how to parse them" | `focal` (= `none`), `two_roots_no_focal` | full | |
| 2.1.6.6.3.1 | Order of relationships irrelevant | `sameGraph`, `decode` | full | Decoder relies only on the order of a node's own triples to rebuild child order, which RDF does not keep; see Stated claims. |
| 2.1.6.6.3.2 | No predicates that differ only in case | `noCaseClash`, `case_examples` | parameter | The predicate is stated over a vocabulary argument; the vocabulary is the ontology `fhir.ttl`, a separate document that is not transcribed. |
| 2.1.6.6.3.3 | Content always as anonymous (blank) nodes; only Resource nodes can be IRIs | `serVal`, `serialize_subjects` | full | |
| 2.1.6.6.3.3 | Example `fhir:status [ fhir:v "final" ]` | `obs123_status` | full | |
| 2.1.6.6.3.4 | Unified, polymorphic property names (`fhir:status` everywhere) | `predName` | full | Predicate = element name. |
| 2.1.6.6.3.4 | Choice elements `value[x]` written `fhir:value`, object asserts its type | `choiceTypeTriples`, `obs123_serialize` | full | Observations 1, 4, 11 (examples in the older style). |
| 2.1.6.6.3.5 | Repeating elements as RDF lists (collections), keeping order | `serElems`, `readList` | full | |
| 2.1.6.6.3.5 | A script converts RDF lists for OWL users | - | informative | "a script can convert": permission about an external script, no requirement. |
| 2.1.6.6.3.6 | Primitive elements as anonymous nodes (so extensions can attach) | `serVal`, `valueTriples`, `patient_serialize` | full | |
| 2.1.6.6.3.6 | Value as an RDF literal with `fhir:v`; `fhir:v` "the only FHIR property that directly holds an RDF literal" | `valueTriples`, `serialize_literal_only_v` | full | |
| 2.1.6.6.3.6 | `fhir:v` "always holds an RDF Literal" | `valueTriples` | full | By construction. |
| 2.1.6.6.3.6 | Datatype "if applicable, one of the following schema types: boolean ... time" | `TypingPolicy`, `listPolicy`, `shexPolicy`, `rdfListedTypes`, `listPolicy_listed` | parameter | The mapping is not tabulated; two instances. Observations 5, 6, 15. |
| 2.1.6.6.3.6 | Decimal: 'e' or 'E' gives double, otherwise decimal | `decimalXsd`, `decimal_examples` | full | |
| 2.1.6.6.3.6 | Date / dateTime: XSD type determined by inspecting the value | `dateXsd`, `dateForm`, `date_examples` | full | |
| 2.1.6.6.3.6 | "The fhir:v property can never be empty" | `Elem.wf` | full | |
| 2.1.6.6.3.6 | "XHTML is represented as an escaped xsd:string" | `valueTriples` (xhtml case), `Gaps.termTurtle`, `Gaps.unescL_escL`, `Gaps.turtle_xhtml_escaped` | full | The XHTML text is the lexical form of a plain (xsd:string) literal; in the Turtle writer the text is escaped (quote, backslash, line breaks) and unescaping gives the XHTML back. Observation 8 is about the conflict with `fhir.shex`. |
| 2.1.6.6.3.7 | Reference represented with the same rules | `obsRef`, `obsRef_nolink` | full | Observation 4 (`fhir:subjectReference`). |
| 2.1.6.6.3.7 | Optional `fhir:link` to the target | `linkTriples`, `obsRef_serialize` | full | |
| 2.1.6.6.3.7 | Link value "determined by resolving the rules for resolving references" | `Env.resolveRef` | parameter | References page not transcribed. |
| 2.1.6.6.3.7 | Link added during generation or by a post-processor | `Env.addLinks`, `obsRef_roundtrip` | informative | "can be added ... or can be injected": a permission with two ways; the model has the generation way (`Env.addLinks`), the graph is the same either way (`obsRef_roundtrip`). Observation 16. |
| 2.1.6.6.3.8 | Inline resources occur in Bundle.entry.resource, DomainResource.contained, Parameters.parameter.resource | `Gaps.inlinePlaceOk`, `Gaps.Elem.allAt`, `Elem.inlineOnlyInPlaces`, `Gaps.medReq_inline`, `Gaps.inline_bad_place`, `Gaps.inline_bundle` | full | Predicate on a content tree: a resource below the root occurs only at `Bundle.entry.resource`, `Parameters.parameter.resource` or `<DomainResource>.contained` (which types are DomainResources is `isDomainResource`, an argument). |
| 2.1.6.6.3.8 | Inline resources as anonymous nodes | `serVal`, `resourceTypeTriples`, `medReq_serialize` | full | |
| 2.1.6.6.3.8 | contained 0..* so an RDF list | `medReq_serialize`, `medReq_roundtrip` | full | |
| 2.1.6.6.3.9 | Coding serialised by its properties | `weight_noConcepts` | full | |
| 2.1.6.6.3.9 | Optional concept IRI as `rdf:type` | `conceptTriples`, `weight_serialize` | full | `loinc:` and `sct:` read per 2.1.6.6.3.10 and Appendix 1 (undeclared in the example). |
| 2.1.6.6.3.10 | Concept IRI identifies a (system, code) pair; two parts, stem and code | `conceptIriWithStem` | full | Observation 9 (uniqueness). |
| 2.1.6.6.3.10 | Concept IRI = stem concatenated with percent-encoded code | `conceptIriWithStem`, `iriSafe` | full | |
| 2.1.6.6.3.10 | Why Coding.system is not the stem (prose) | - | informative | Explanation only. |
| 2.1.6.6.3.10 | HL7 maintains a mapping from Coding.systems to stems | `Env.stems` | parameter | The registry content is external. |
| 2.1.6.6.3.10 | "If an IRI stem ... is published at https://terminology.hl7.org/ it SHOULD be used" | `Gaps.publishedStemUsed`, `Gaps.conceptIri_published`, `Gaps.publishedStemUsed_examples`, `Env.stems` | full | SHOULD as a predicate: when the registry (`Env.stems`, the HL7 mapping) has a stem for the system, the stem used is one of them; the Appendix 1 algorithm satisfies it. |
| 2.1.6.6.3.10 | NPM package for lookup | - | informative | Tooling statement, no requirement. |
| 2.1.6.6.3.11 | Non-modifier extensions as an RDF list | `bodyPosition`, `bodyPosition_typed` | full | Page example is not valid Turtle (Observation 11); evident content used. |
| 2.1.6.6.3.11 | Primitive element with a list of extensions (`birthDate`) | `patient`, `patient_serialize`, `patient_roundtrip` | full | |
| 2.1.6.6.3.12 | modifierExtension allowed on DomainResources, BackboneElements, BackboneTypes | `Kind.mayHaveModifierExtension`, `Gaps.Kind.mayHaveModExtWith`, `Gaps.modExtPlaceOk`, `Elem.modExtAllowed`, `Gaps.mayHaveModExt_default`, `Gaps.modTiming_allowed`, `isBackboneType`, `isDomainResource` | parameter | Predicate on a content tree with the DomainResources and the BackboneTypes as arguments (the FHIR resource and datatype definitions); `mayHaveModExt_default` ties it to the built-in tables. |
| 2.1.6.6.3.12 | "The type of any DomainResource with any modifierExtension is prefixed with '_'" | `resourceClassName`, `mr321_class` | full | |
| 2.1.6.6.3.12 | "The structure of the element is otherwise unchanged" | `serElem` | full | Only the class name changes. |
| 2.1.6.6.3.12 | `fhir:modifierExtensionClass` relates each class to its modified class | `modifierOntology`, `modifier_ontology` | parameter | Stated over a given list of classes; the class list is the ontology `fhir.ttl`, a separate document. |
| 2.1.6.6.3.12 | Predicate referencing a modified BackboneElement or BackboneType prefixed '_' | `predName`, `Val.referencesModified`, `modTiming`, `modQuantity` | full | Repeating case: Observation 13. Quantity example: Observation 12. |
| 2.1.6.6.3.12 | `fhir:modifierExtensionProperty` relates each property to its modified property | `modifierOntology`, `modifier_ontology` | parameter | Stated over a given list of properties; the property list is `fhir.ttl`. |
| 2.1.6.6.3.12 | "See Modifier Extensions for additional requirements" | - | informative | Pointer to another page, no requirement stated here. |
| 2.1.6.6.4 | Turtle representation of FHIR definitions (fhir.ttl, RIM) and its purposes | `fhirModifierExtensionClass`, `modifierOntology` | informative | Description of the ontology files and their purposes; no requirement. The two modifier properties it contains are in the rows of 2.1.6.6.3.12. |
| 2.1.6.6.5 | Same information model; "losslessly round-trippable between XML, JSON and RDF" | `decode`, `obs123_roundtrip`, `obsRef_roundtrip`, `medReq_roundtrip`, `weight_roundtrip`, `patient_roundtrip`, `bodyPosition_typed`, `mr321_class`, `modTiming`, `xhtml_shape_conflict` | simplified | RDF to content and back on 9 examples; XML/JSON not modelled; not proved in general. |
| 2.1.6.6.5 | Additional terms `fhir:nodeRole`, `fhir:treeRoot`, `fhir:v` | `fhirNodeRole`, `fhirTreeRoot`, `fhirV` | full | |
| 2.1.6.6.5 | Records versus facts; non-monotonicity; "should not be directly interpreted as stating facts" | - | informative | Informative guidance, no formal content. |
| 2.1.6.6.6 | Usage guidance (converters, ontology downloads, bridge ontologies, ShEx validation) | - | informative | Informative. |
| 2.1.6.6.6.1, 2.1.6.6.6.2 | Using FHIR RDF with OWL (list conversion); tutorials | - | informative | Informative. |
| 2.1.6.6.7 | Given s (Coding.system) and c (Coding.code) | `conceptIri`, `ConceptIriResult` | full | |
| 2.1.6.6.7 | Step: no stem defined, conceptIRI undefined | `conceptIri`, `appendix1_branches` | full | |
| 2.1.6.6.7 | Step: "Let iStem be an IRI Stem that is defined for s" | `conceptIri` (first stem), `ConceptIriOf`, `conceptIri_of` | full | Observation 9. |
| 2.1.6.6.7 | Special case `urn:ietf:rfc:3987`: conceptIRI is c, c MUST be an absolute-IRI | `conceptIriWithStem`, `rfc3987Stem`, `Env.isAbsoluteIri`, `appendix1_branches` | full | RFC 3987 syntax is the parameter `isAbsoluteIri`; violation reported as `invalidCode`. |
| 2.1.6.6.7 | cSafe = IRI-safe version (R2RML 7.3: UTF-8 then percent-encode non-iunreserved) | `iriSafe`, `pctOctet`, `iriSafe_unreserved` | full | Copied from the R2RML translation. |
| 2.1.6.6.7 | `iunreserved` and `ucschar` productions | `isIunreserved`, `isUcschar` | full | |
| 2.1.6.6.7 | conceptIRI = iStem ++ cSafe | `conceptIriWithStem` | full | |
| 2.1.6.6.7 | Table of real and hypothetical examples (6 rows) | `appendix1_table` | full | All six, including U+263A and U+1F44B U+1F3FE. |
| 2.1.6.6.7 | Footnote: unclear stem for SNOMED CT post-coordinated expressions | - | informative | States an open question, no requirement. |
| 2.1.6.6.8 | Stems registered via CodeSystem and NamingSystem entries, system `urn:ietf:rfc:3987`, type `iri-stem` | `CodeSystemStemIdentifier`, `NamingSystemStemUniqueId` | full | |
| 2.1.6.6.8 | Most authoritative stem; SHOULD be official; community stem MAY under three conditions | `StemSource`, `StemSource.permitted`, `loinc_registration` | full | |
| 2.1.6.6.8 | Community stem "should be ... most commonly used ... as recorded by" Bioregistry, prefix.cc, OBO, Wikidata | `Gaps.repoCount`, `Gaps.mostCommonStem`, `Gaps.stemChoiceOk`, `Gaps.mostCommon_examples`, `StemSource.permitted` | parameter | Predicate over an argument that lists, for each repository (Bioregistry, prefix.cc, OBO Foundry, Wikidata), the stems it records for a system: the stem is the one recorded by the most repositories, and a community stem is allowed only under the three conditions of `StemSource.permitted`. |
| 2.1.6.6.8 | Stem MUST be an IRI per RFC 3987 | `Env.isIri`, `checkStem` | parameter | |
| 2.1.6.6.8 | "MUST start with a "scheme:" string ... followed by an authority, ... path parts, optional query and fragment" | `hasScheme`, `hasSchemeAndAuthority`, `appendix2_no_authority` | full | Literal reading; Observation 10. |
| 2.1.6.6.8 | Examples of valid IRI stems (6) | `appendix2_valid_stems` | full | |
| 2.1.6.6.8 | Stem MUST be intended for concatenation with a code | - | omitted | Intent; no checkable content beyond the next two rows. |
| 2.1.6.6.8 | Stem SHOULD end with a delimiter (gen-delims, sub-delims, `-._~`) | `endsWithDelimiter`, `isGenDelim`, `isSubDelim` | full | |
| 2.1.6.6.8 | `http://example.org` + `39` gives `http://example.org39` | `appendix2_no_delimiter` | full | |
| 2.1.6.6.8 | Security note: `http://hospital.org` + `.attacker.com` | `appendix2_attack` | full | |
| 2.1.6.6.8 | Stem SHOULD be added to both NamingSystem and CodeSystem | `stemRegistrationConsistent` | full | |
| 2.1.6.6.8 | Additions are minor changes under UTG versioning; UTG and Jira process | - | informative | "will generally be considered a minor change" and the description of the change process (a process that the text itself says may have changed); no requirement on the content. |
| 2.1.6.6.8 | CodeSystem identifier fields (system, type IRISTEM in v2-0203, value, period, assigner.display) | `CodeSystemStemIdentifier.wf` | full | |
| 2.1.6.6.8 | NamingSystem uniqueId fields (type iri-stem, value, period, comment, preferred false, authoritative) | `NamingSystemStemUniqueId.wf`, `stemRegistrationConsistent` | full | |

### Datatypes page (2.1.28.0) and `fhir.shex`, as needed by the RDF mapping

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2.1.28.0 | Only Timing, Dosage, ElementDefinition may include modifier extensions | `isBackboneType` | full | |
| 2.1.28.0.1 | The twenty primitive types | `PrimType`, `PrimType.all`, `PrimType.name` | full | xhtml as `Kind.xhtml`. |
| 2.1.28.0.1 | Column "XML Representation" | `xmlRepresentation` | full | |
| 2.1.28.0.1 | base64Binary (regex; readers ignore whitespace) | `isBase64Lex` | full | The "readers should ignore whitespace" advice is not modelled. |
| 2.1.28.0.1 | boolean (true or false; 0 and 1 not valid) | `isBooleanLex` | full | |
| 2.1.28.0.1 | canonical (URI, optional version after a vertical bar, `#fragment`, never relative) | `Gaps.canonicalOk`, `Gaps.lexValidWith`, `Gaps.LexParams`, `Gaps.canonical_examples`, `isUriLex` | parameter | Optional `|version`, optional `#fragment`, absolute URI or fragment-only; "absolute URI" is the RFC 3986 argument `LexParams.isAbsUri`. |
| 2.1.28.0.1 | code | `isCodeLex` | full | |
| 2.1.28.0.1 | date (forms, no timezone, valid dates) | `dateForm`, `isDateLex`, `validDate` | full | |
| 2.1.28.0.1 | dateTime (forms, timezone required with hours, no 24:00, leap seconds) | `dateForm`, `isDateTimeLex` | full | Prose followed where the regex is looser. |
| 2.1.28.0.1 | decimal (regex, 18 digits) | `isDecimalLex` | full | Regex intent without the stray `}` (Observation 3). |
| 2.1.28.0.1 | id | `isIdLex` | full | |
| 2.1.28.0.1 | instant | `isInstantLex` | full | |
| 2.1.28.0.1 | integer (range, no leading zeros) | `intLexVal`, `isIntegerLex` | full | |
| 2.1.28.0.1 | integer64 | `isInteger64Lex` | full | |
| 2.1.28.0.1 | markdown (string with GFM syntax) | `Gaps.lexValidWith`, `Gaps.LexParams.isGfm`, `isStringLex` | parameter | A string (length limit and non-empty as for string) that is GitHub Flavored Markdown per the argument `isGfm` (GFM, CommonMark extension). |
| 2.1.28.0.1 | oid | `isOidLex` | full | |
| 2.1.28.0.1 | string (non-empty, at most 1,048,576 characters) | `isStringLex` | full | |
| 2.1.28.0.1 | string: SHOULD not contain code points below 32 except tab, CR, LF | `Gaps.stringShouldClean`, `Elem.stringsClean`, `Gaps.stringsCleanPlace`, `Gaps.stringShouldClean_examples` | full | SHOULD as a predicate on a string, and on all string and markdown values of a resource (the page: "Markdown is a string, and subject to the same rules"). |
| 2.1.28.0.1 | positiveInt | `isPositiveIntLex` | full | |
| 2.1.28.0.1 | time | `timeCore`, `isTimeLex` | full | |
| 2.1.28.0.1 | unsignedInt | `isUnsignedIntLex` | full | |
| 2.1.28.0.1 | uri ("URIs must be valid") | `Gaps.lexValidWith`, `Gaps.LexParams.isUriRef`, `isUriLex` | parameter | The regex `\S*` and, as argument, validity as an RFC 3986 URI reference. |
| 2.1.28.0.1 | url | `Gaps.lexValidWith`, `Gaps.LexParams.isUriRef`, `isUriLex` | parameter | As uri. |
| 2.1.28.0.1 | uuid (lower case) | `isUuidLex` | full | |
| 2.1.28.0.1 notes | Decimal precision significant ("0.010 is regarded as different to 0.01") | `Elem` (values kept as lexical strings) | full | Precision is preserved by construction. |
| 2.1.28.0.1 notes | Leap seconds allowed | `secOk` | full | |
| 2.1.28.0.1 notes | Parsers MAY retain, escape or strip unsupported Unicode | - | informative | Permission with no requirement. |
| 2.1.28.0.1 notes | url and canonical are specialisations of uri (also `fhir.shex` EXTENDS) | `PrimType.parent`, `shexDatatypes_parent` | full | |
| 2.1.28.0.1.1 | Missing value and no extensions: element not represented | `Elem.wf` | full | |
| 2.1.28.0.1.1 | RDF form `fhir:value "2"^^xsd:integer`; type explicit for date and DateTime, optional otherwise | `Gaps.legacyValueOk`, `Gaps.legacyValueTriple`, `Gaps.legacyValueTriple_ok`, `Gaps.legacy_examples`, `valueTriples` | full | Translated as written: predicate `fhir:value`, literal with its type explicit for date and dateTime and optional for other types (typing policy as argument). This is the pre-R5 form and contradicts the RDF page (`fhir:v`), which the main serializer follows; Observation 7. |
| 2.1.28.0.1.1 | "Primitive types other than string SHALL NOT have leading or trailing whitespace" | `noOuterWs`, `outer_ws` | full | |
| fhir.shex | Datatypes of `fhir:v` per primitive shape | `shexDatatypes`, `shexPolicy` | full | |
| 2.1.28.0.2 ff. | General-purpose and special complex types (Coding, Quantity, Reference, Extension, Narrative, ...) | `Schema`, `Examples.exField` | parameter | Only the elements the examples use. |

## Validation

- 2.1.6.6.2 Observation example: `obs123_serialize` (graph equality with the transcribed Turtle, 34 triples), `obs123_wf`, `obs123_roundtrip`, `obs123_header`, `obs123_status`; `obs123_listPolicy_differs` shows the example needs the ShEx datatypes.
- 2.1.6.6.3.1: `obs123_document_identity` (identity `<>`), `two_roots_no_focal`; general `focal_serialize`.
- 2.1.6.6.3.6 and Datatypes: `decimal_examples`, `date_examples`, `lexical_examples` (19 values from the Datatypes page, including all its date, dateTime, instant, oid and uuid examples), `lexical_rejections` (13 values the prose excludes), `empty_nodes_rejected`, `outer_ws`.
- 2.1.6.6.3.7: `obsRef_serialize` (with `fhir:link`), `obsRef_nolink`, `obsRef_roundtrip`.
- 2.1.6.6.3.8: `medReq_serialize`, `medReq_roundtrip`.
- 2.1.6.6.3.9: `weight_serialize` (with concept types), `weight_noConcepts`, `weight_roundtrip`.
- 2.1.6.6.3.11: `patient_serialize`, `patient_roundtrip`, `bodyPosition_typed`.
- 2.1.6.6.3.12: `mr321_class`, `modifier_ontology`, `modQuantity`, `modTiming`.
- Appendix 1: `appendix1_table` (all 6 rows), `appendix1_branches` (undefined, special stem valid and invalid, percent-encoding); general `conceptIri_of`, `iriSafe_unreserved`.
- Appendix 2: `appendix2_valid_stems`, `appendix2_no_authority`, `appendix2_no_delimiter`, `appendix2_attack`, `loinc_registration`.
- 2.1.6.6.3.2: `case_examples`.
- Schema cross-checks: `integer_typing_conflict`, `xhtml_shape_conflict`, `shexDatatypes_parent`, `listPolicy_listed`.
- No official FHIR RDF test suite exists; the published R5 Turtle examples of each resource were not sampled.

## Stated claims not proved

- 2.1.6.6.5 "Resources are losslessly round-trippable between XML, JSON and RDF formats": checked RDF to content on 9 examples (`*_roundtrip`); not proved in general, and XML/JSON are not modelled. A general proof would also need a hypothesis on the schema (every child name known, choice children typed) and must address that `decode` takes the child order from the order of triples in the graph list, which an RDF graph (a set) does not keep: the order of single-valued children of one node is not recoverable from RDF, only the order inside lists.
- 2.1.6.6.3.2 "there are no predicates that differ only in case": a property of the full FHIR vocabulary, which is not transcribed.
- 2.1.6.6.3.6 "fhir:v ... is the only OWL datatype property in FHIR RDF": proved only for the serializer's output (`serialize_literal_only_v`); the ontology `fhir.ttl` is not transcribed.
- 2.1.6.6.8 "Since FHIR codes are percent-encoded before being concatenated with the IRI stem, it is unlikely that it will alter the meaning of the IRI stem": informal, not stated.

## Observations

1. 2.1.6.6.1, template: "`fhir:effectiveDateTime [ fhir:v "<dateTime>" ]; fhir:effectivePeriod [ Period ];`" and "`fhir:subject [ fhir:reference [ Patient|Group|Device|Location ... ] ]`". The template writes choice elements in the R4 style (type in the predicate) although 2.1.6.6.3.4 says "In RDF, this is written fhir:value and the object asserts its type explicitly", and puts the target type under `fhir:reference` where `fhir.shex` constrains `fhir:link`. Choice: 2.1.6.6.3.4 is followed. Rating: narrow (example/template).
2. 2.1.6.6.2: "`<http://example.org/fhir/Observation/Obs123.ttl> an owl:Ontology;`". `an` is not Turtle syntax (only `a` is). Choice: read as `a` (`obs123_header`). Rating: narrow (example).
3. Datatypes 2.1.28.0.1, decimal: "Regex: -?(0|[1-9][0-9]{0,17})(\.[0-9]{1,17})?([eE][+-]?[0-9]{1,9}})?". The doubled `}` makes a literal `}` part of every exponent form, so "1e5" does not match and "1e5}" does. The page calls the regexes informative. Choice: the evident intent without the brace (`expOk`). Rating: narrow (informative regex).
4. 2.1.6.6.3.7: "`fhir:subjectReference [ fhir:reference [ fhir:v "Patient/example" ]; ...]`". R5 names the predicate after the element (`fhir:subject`; 2.1.6.6.3.4), and Observation.subject is not a choice element. Choice: `fhir:subject` (`obsRefExpected`). Rating: narrow (example).
5. 2.1.6.6.3.6: "The value has two parts: a literal string that contains the value, and, if applicable, one of the following schema types: boolean integer decimal base64Binary dateTime date gYear gYearMonth time". The list leaves the datatype of uri, url, canonical, oid, uuid, integer64, positiveInt, unsignedInt, code, id, string open, and conflicts with the other sources: the page's own example uses `"http://loinc.org"^^xsd:anyURI`; `fhir.shex` requires `xsd:int` for integer (the list says integer), `xsd:anyURI` for uri types, and `xsd:int` for positiveInt and unsignedInt, whereas the Datatypes table gives `xs:positiveInteger` and `xs:nonNegativeInteger`. A serializer that follows the list literally produces graphs that fail `fhir.shex` (`integer_typing_conflict`, `obs123_listPolicy_differs`). Choice: the datatype choice is a parameter (`TypingPolicy`) with both readings. Rating: possible defect in normative text.
6. 2.1.6.6.3.6: the same list omits `double`, while the next paragraph says "any value with an 'e' or 'E' in it is a double". Choice: `listPolicy` gives `xsd:double` for such values (`listPolicy_listed` states the range as the listed types plus double). Rating: narrow (ambiguity).
7. Datatypes 2.1.28.0.1.1, "RDF": "The value is represented in RDF as a relationship with the URI "http://hl7.org/fhir/value" ... `fhir:Type.count [ fhir:value "2"^^xsd:integer ]` ... For the types date and DateTime, the type must be specified explicitly. For all other types, it is optional." This is the pre-R5 form (`fhir:value`, `fhir:Type.count`, `Element.id`) and contradicts the RDF page: `fhir:v` holds the value, `fhir:value` is the predicate of the element named value, and decimals must also be typed by inspection. Choice: the RDF page is followed. Rating: possible defect in normative text (the Datatypes page is marked Normative).
8. 2.1.6.6.3.6: "XHTML is represented as an escaped xsd:string." `fhir.shex` declares "`<xhtml> CLOSED { }`", so a `Narrative.div` node with a `fhir:v` triple (the only way the page provides to carry the XHTML) fails the schema (`xhtml_shape_conflict`). Choice: the page is followed. Rating: narrow (schema).
9. 2.1.6.6.7: "Let iStem be an IRI Stem that is defined for s in the HL7 Terminology website." Nothing says at most one stem is registered per system, while 2.1.6.6.3.10 says "A concept IRI uniquely identifies a concept". With two stems the algorithm gives two concept IRIs. Choice: deterministic reading takes the first stem (`conceptIri`); `ConceptIriOf` allows any (`conceptIri_of`). Rating: narrow (ambiguity).
10. 2.1.6.6.8: "This means that the IRI stem MUST start with a "scheme:" string, such as "http:", "https:", "urn:" or any other valid scheme, followed by an authority, followed by any number of path parts". RFC 3987 does not require an authority, and two of the page's own "Examples of valid IRI stems", `doi:10.1111/` and `urn:loinc.org:`, have none (`appendix2_no_authority`). Choice: both readings are available (`isIri` parameter for RFC 3987; `hasSchemeAndAuthority` for the literal text). Rating: possible defect in normative text.
11. 2.1.6.6.3.11, first example: "`<http://example.org/fhir/MedicationRequest/MR321> a fhir:Observation; ... fhir:value [ fhir:coding ( a sct:33586001; fhir:system [...] ... ) ] ]`". The collection contains `a sct:33586001; ...` without brackets, which is not Turtle; a MedicationRequest IRI is typed `fhir:Observation`; and the choice value lacks `a fhir:CodeableConcept`. Choice: the evident content (`bodyPosition`), where the value node is typed. Rating: narrow (example).
12. 2.1.6.6.3.12: "Any RDF predicate that references a modified BackboneElement or BackboneType is prefixed with a '_'", illustrated with "`fhir:_value [ a fhir:Quantity; ... fhir:modifierExtension (...) ]`". Quantity is neither a BackboneElement nor a BackboneType, and the Datatypes page says "only the following datatypes may include Modifier Extensions: Timing, Dosage, ElementDefinition" (and `fhir.shex` gives Quantity no `fhir:modifierExtension`). Choice: the rule as written (`modQuantity`: the content is not well formed and the predicate stays `fhir:value`); `modTiming` shows the prefix on a BackboneType. Rating: narrow (example).
13. 2.1.6.6.3.12, same rule, for a repeating BackboneElement (e.g. a list in which only some items carry modifier extensions): the predicate points to an RDF list, not to a modified element, and the rule does not say whether it is prefixed. Choice: prefixed when any item is modified (`Val.referencesModified`). Rating: narrow (ambiguity).
14. LOINC IRI stem: 2.1.6.6.2 uses "`<http://loinc.org/rdf#29463-7>`", 2.1.6.6.3.10 says "the concept IRI http://loinc.org/rdf/29463-7 by concatenating the IRI stem http://loinc.org/rdf/", and the Appendix 1 table gives "https://loinc.org/rdf/". Three different stems for the same system. Choice: each example is checked with the stem it uses (`exStems`, `conceptStems`, `appendixStems`). Rating: narrow (example).
15. Typing of uri values in the examples: 2.1.6.6.2 writes "`fhir:v "http://loinc.org"^^xsd:anyURI`", 2.1.6.6.3.9 and 2.1.6.6.3.11 write "`fhir:system [ fhir:v "http://snomed.info/sct" ]`" without a datatype. The two examples need different typing policies (`obs123_serialize` with `shexPolicy`, `weight_serialize` with `listPolicy`). Choice: as in Observation 5. Rating: narrow (example).
16. 2.1.6.6.3.7: "This can be represented using the (optional) fhir:link property". `fhir:link` is also the predicate for the FHIR elements named `link` (Bundle.link, Bundle.entry.link, Patient.link; `fhir.shex`: "`<Bundle.entry> ... fhir:link @<OneOrMore_Bundle.link>?`"), because property names are unified (2.1.6.6.3.4). The two uses are distinguished only by the node being a Reference. Choice: the reader treats `fhir:link` as derived only on Reference nodes (`isChildTriple`). Rating: narrow (ambiguity).
17. `fhir.shex` (R5) begins with "`IMPORT <Base.shex>`"; https://hl7.org/fhir/R5/Base.shex does not exist (the server answers "300 Multiple Choices"), and the label `<Resource>` is defined twice (`<Resource> CLOSED { }` and `<Resource> @<Appointment> OR ...`). Choice: none needed (only primitive shapes and `<xhtml>` are used). Rating: narrow (schema).
18. 2.1.6.6.3.12: modified classes and predicates (`fhir:_MedicationRequest`, `fhir:_value`) do not occur in `fhir.shex` (no `fhir:_` anywhere), whose resource shapes are `CLOSED` with `a [fhir:MedicationRequest]?`, so resources with modifier extensions written as the page prescribes do not match their resource shape. Choice: the page is followed. Rating: narrow (schema).
