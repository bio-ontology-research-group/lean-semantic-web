# OWL 2 Manchester Syntax, OWL 2 XML Serialization, OWL 2 Conformance: audit of translation observations

## Summary

50 observations from three NEW coverage files, plus one finding of the auditor:
`audit/semweb/coverage/owl-manchester.md` O1-O21 (ids NOWLS-1 to NOWLS-21), `owl-xml.md` O1-O14
(NOWLS-22 to NOWLS-35), `owl-conformance.md` O1-O15 (NOWLS-36 to NOWLS-50), and NOWLS-51 (auditor:
Conformance Section 4 prints its inconsistent ontology in a pre-Recommendation syntax). The coverage
files have no "Completion pass" section; the table rows that mention possible defects all point to one
of the numbered observations.

Status of the Manchester document: it is a W3C Working Group *Note*, so nothing in it is normative in
the W3C sense. Its grammar (Section 2) and mapping table (Section 4.2) are nevertheless the only
definition of the language, and this audit treats them as the defining ("normative") text; Section 3
(Quick Reference) and the prose of 4.1 and 4.3 are treated as informative. The live documents
(fetched 11 Dec 2026) are byte-identical to the saved copies for all three specifications, the schema
file, and the Structural Specification.

- Verdicts: CONFIRMED-NORMATIVE 5 (NOWLS-4, -23, -27, -28, -29); KNOWN 4 (NOWLS-3, -8, -22, -36);
  ALREADY AUDITED 1 (NOWLS-35); REFUTED 9 (NOWLS-18, -19, -20, -34, -41, -46, -47, -49, -50);
  CONFIRMED-NARROW 32 (the rest, including NOWLS-51).
- Impact classes: WRONG-OR-DIVERGENT-REAL 3 (NOWLS-4, -22, -27); DIVERGENT-CONSTRUCTED 9 (NOWLS-1,
  -6, -15, -24, -28, -29, -31, -32, -51); UNIFORM-REPAIR 9 (NOWLS-2, -3, -5, -7, -8, -9, -12, -17,
  -21); FOLLOWS-TEXT 1 (NOWLS-23); NO-EFFECT 8 (NOWLS-10, -11, -16, -25, -42, -43, -44, -45);
  NOT-TESTED 4 (NOWLS-26, -37, -38, -40); n/a 17 (refuted, already audited, editorial, KNOWN NOWLS-36).
- The results that matter most:
  1. **Manchester comparison facets (NOWLS-4).** The mapping table sends `<` to `xsd:minExclusive`,
     `<=` to `xsd:minInclusive` and so on, so the Note's own `Datatype: NegInt EquivalentTo:
     integer[< 0]` denotes the *positive* integers. The OWL 2 Primer (a Recommendation) follows the
     table in two examples. Every implementation tested does the opposite: OWL API 3.5.7, 4.0.2,
     4.5.29, 5.1.20, 5.5.1, ROBOT 1.9.11 and the independent Python parser owlapy 1.7.0 all read
     `integer[< 0]` as `xsd:maxExclusive 0`. Users reported the divergence twice (public-owl-comments
     2013 and 2015); it was recorded only as a Primer typo (erratum 2), never fixed in the Primer, and
     the Note's table was never mentioned.
  2. **OWL/XML schema (NOWLS-22, NOWLS-27).** The schema file that the Recommendation links and that
     its own example names in `xsi:schemaLocation` (https://www.w3.org/2009/09/owl2-xml.xsd) still has
     the 2010-reported bug in `AnnotationPropertyDomain`/`Range` (both an `IRI` and an
     `AbbreviatedIRI` child required); two published Protégé-written OWL/XML files are invalid against
     it and valid against the printed schema; owlready2 reads the form the file demands as a wrong
     triple. Separately, the schema types `nodeID` as `NCName` while the Structural Specification's
     node IDs are `_:`-prefixed, and the document never says whether `_:` is dropped: OWL API (all five
     versions) and horned-owl write `nodeID="_:genid..."`, so every OWL/XML file with anonymous
     individuals they write fails schema validation, including a published one (CE4I.owx).
  3. **Grammar versus table in the Manchester Note (NOWLS-1, -6, -9, -15).** The Note's grammar and its
     mapping table disagree in several places, and OWL API sometimes follows the table: it rejects the
     Quick Reference's `not hates Self` (no table row for `not` before a restriction) while owlapy
     accepts it; it rejects the grammar's mandatory `Annotations:` on a datatype `EquivalentTo:` and its
     writer silently drops annotations of `DatatypeDefinition` axioms; it requires commas in `HasKey:`
     where the grammar has none. ROBOT, given such input, silently falls back to the OBO parser and
     produces annotation garbage instead of an error.
- Refuted, notably: the claimed ambiguity of nested annotated lists (NOWLS-19: an exhaustive parse
  count finds no ambiguous token string up to length 11, and the translator's own example has no parse
  at all); the claim that "RL checkers take Full documents" is a slip for RL documents (NOWLS-37 keeps
  only a narrow residue, see there; Profiles says the RL/RDF rules are meant for arbitrary graphs).
- Correction to the earlier audit: `audit/semweb/owl-structural.md` ("Candidates rejected") calls the
  RL-checker wording "known editorial erratum no. 9". Erratum 9 links Parsia's message of 30 July 2014,
  which is only about the "three parameters" sentence (NOWLS-36); the RL wording is in no erratum.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NOWLS-1 (M O1) | Manchester 2.5, 2.2 | Grammar makes `annotations` mandatory in 13 places where the Quick Reference, the Primer and the table's empty `annotations` row omit it | CONFIRMED-NARROW (grammar slip, intent clear) | Partly reported: Westphal, public-owl-comments 8 Jun 2017 (data-property `Characteristics:` only), unanswered | DIVERGENT-CONSTRUCTED: OWL API accepts the omitted forms but rejects an annotated datatype `EquivalentTo:` and drops those annotations when writing |
| NOWLS-2 (M O2) | Manchester 2.5 | `HasKey:` printed outside the braces of `classFrame` | CONFIRMED-NARROW (bracket slip) | Not found | UNIFORM-REPAIR: OWL API reads `HasKey:` inside the class frame |
| NOWLS-3 (M O3) | Manchester 2.5 | `Domain:`, `Range:`, `SubPropertyOf:` printed outside the braces of `annotationPropertyFrame` | KNOWN (Westphal 2017, no reply, not fixed) | public-owl-comments 2017Jun/0000 | UNIFORM-REPAIR: OWL API reads them inside the frame |
| NOWLS-4 (M O4) | Manchester 4.2 table | `<`, `<=`, `>`, `>=` mapped to min/max facets the wrong way round; Quick Reference `NegInt` becomes the positive integers | CONFIRMED-NORMATIVE | Primer symptom reported 2013 (erratum 2, Primer only) and 2015; Note's table never reported; unfixed | WRONG-OR-DIVERGENT-REAL: OWL API (5 versions), ROBOT, owlapy all use the comparison reading; user reports |
| NOWLS-5 (M O5) | Manchester 4.2 | Declaration table has no row for `Datatype:` frames | CONFIRMED-NARROW (omission, intent clear) | Not found | UNIFORM-REPAIR: OWL API emits `Declaration(Datatype(..))` |
| NOWLS-6 (M O6) | Manchester 2.4 vs 4.2 | Grammar allows `not` before a restriction; table has only `not atomic` | CONFIRMED-NARROW (table omission) | Not found | DIVERGENT-CONSTRUCTED: OWL API (5 versions) rejects the Quick Reference's `not hates Self`, owlapy accepts; ROBOT silently mis-parses |
| NOWLS-7 (M O7) | Manchester 4.2 | `SubPropertyChain:` row has no `T(annotations)` | CONFIRMED-NARROW (row slip) | Not found | UNIFORM-REPAIR: OWL API keeps the annotation |
| NOWLS-8 (M O8) | Manchester 2.5 `misc` | `objectProperty2List`, `dataProperty2List` use undefined nonterminals | KNOWN (Westphal 2017) | public-owl-comments 2017Jun/0000 | UNIFORM-REPAIR: OWL API accepts `inverse p` there |
| NOWLS-9 (M O9) | Manchester 2.5 `classFrame` | `HasKey:` key list is juxtaposed, every other list uses commas | CONFIRMED-NARROW | Not found | UNIFORM-REPAIR: OWL API requires commas and rejects the grammar's form; ROBOT silently mis-parses |
| NOWLS-10 (M O10) | Manchester 3 | Quick Reference `Range: integer` for an annotation property is not an `IRI` | CONFIRMED-NARROW (example error) | Not found | NO-EFFECT (OWL API rejects it, but also rejects `xsd:integer` there: its own bug, issue 1095) |
| NOWLS-11 (M O11) | Manchester 2.1, 2.2 | `2008` is both a `simpleIRI` (SPARQL 1.0 `PN_LOCAL`) and an integer literal in `annotationTarget` | CONFIRMED-NARROW (ambiguity, intended reading clear) | Not found | NO-EFFECT: OWL API reads a literal |
| NOWLS-12 (M O12) | Manchester 4.3 (prose) | Reverse mapping puts entity annotations into `Individual:` frames, which re-parse as `NamedIndividual` declarations | CONFIRMED-NARROW (informative prose) | Not found | UNIFORM-REPAIR: OWL API writes them in the entity's own frame |
| NOWLS-13 (M O13) | Manchester 4.1, 4.2 | Table uses non-FSS names (`InverseObjectProperty`, `ObjectFunctionalProperty`, ...); 4.1 cites a nonexistent `dataComplementOf` keyword | CONFIRMED-NARROW (editorial) | Not found | n/a |
| NOWLS-14 (M O14) | Manchester 4.2 | `annotations` row has an unbalanced parenthesis | CONFIRMED-NARROW (typo; not erratum 5, which is about Table 1) | Not found | n/a |
| NOWLS-15 (M O15) | Manchester 2.3 vs 4.2 | Grammar `inverse objectPropertyIRI`, table `inverse objectPropertyExpression` | CONFIRMED-NARROW | Not found | DIVERGENT-CONSTRUCTED: `inverse (inverse p)` accepted by OWL API 3.5.7/4.0.2, rejected by 4.5.29 and 5.x |
| NOWLS-16 (M O16) | Manchester 2.1 | `entity` production defined, never used; its words still count as keywords | CONFIRMED-NARROW (editorial) | Not found | NO-EFFECT: OWL API accepts `Class: Class` |
| NOWLS-17 (M O17) | Manchester 2.1 | Single-character terminals (`o`, `e`, digits) excluded from `simpleIRI` | CONFIRMED-NARROW (only for `o`; digits/`e`/`f` are not "keywords" on a careful reading) | Not found | UNIFORM-REPAIR: OWL API and owlapy accept `o`, `e`, `E` as names |
| NOWLS-18 (M O18) | Manchester 3 | Quick Reference uses `...` placeholders | REFUTED: the Note says so ("indicated by ',...'", "made-up partial ontology") | n/a | n/a |
| NOWLS-19 (M O19) | Manchester 2 meta-productions | Nested annotated lists ambiguous | REFUTED: no ambiguous string up to 11 tokens; translator's example has no parse | n/a | n/a |
| NOWLS-20 (M O20) | Manchester 2.2 | Re-declaring a fixed prefix with the same IRI | REFUTED: same IRI does not "change" it; the Primer does it | n/a | n/a |
| NOWLS-21 (M O21) | Manchester 4.3 | Trivial frames only for classes, properties, individuals, not datatypes | CONFIRMED-NARROW (prose omission) | Not found | UNIFORM-REPAIR: OWL API writes `Datatype:` frames |
| NOWLS-22 (X O1) | OWL/XML 3.4 vs schema file | Downloadable schema requires both `IRI` and `AbbreviatedIRI` in `AnnotationPropertyDomain`/`Range` | KNOWN (Lange 2 Mar 2010; Motik/Wessel 29 Mar 2010); fixed in the printed schema 2012, file never updated | public-owl-comments 2010Mar/0000, /0002, /0003 | WRONG-OR-DIVERGENT-REAL: published files invalid against the file; owlready2 mis-reads the file's form |
| NOWLS-23 (X O2) | OWL/XML 3.4 entity `PN_PREFIX` | Two literal spaces in the pattern: `a‿` rejected, `a‿  ` accepted as prefix name | CONFIRMED-NORMATIVE (typo in normative schema, observable) | Not found | FOLLOWS-TEXT: Xerces (JDK 21), libxml2 2.14.6, xmlschema 4.3.2 (XSD 1.0 and 1.1) all follow the pattern |
| NOWLS-24 (X O3) | OWL/XML 3.1 vs Syntax 3.7 | OWL/XML must declare standard prefixes, FSS must not | CONFIRMED-NARROW (each document clear; cross-serialization mismatch) | Not found | DIVERGENT-CONSTRUCTED: undeclared `xsd:` expanded by OWL API, kept as IRI `xsd:integer` by horned-owl, error in owlready2 |
| NOWLS-25 (X O4) | OWL/XML 3.1 | "On any element" exactly one of `IRI`/`abbreviatedIRI` | CONFIRMED-NARROW (wording) | Not found | NO-EFFECT (tools differ only on non-conforming input) |
| NOWLS-26 (X O5) | OWL/XML 3.1 | Prefix rule mentions attributes only, not the `AbbreviatedIRI` element | CONFIRMED-NARROW (wording) | Not found | NOT-TESTED (no reading under which an undeclared prefix could be expanded) |
| NOWLS-27 (X O6) | OWL/XML 3.4 vs Syntax 2.3 | `nodeID` is `NCName`; structural node IDs are `_:`-prefixed; mapping unstated | CONFIRMED-NORMATIVE | Analogue for RDF/XML fixed in OWL API (issue 689, 2017) and reported for horned-owl (issue 251); OWL/XML case not found | WRONG-OR-DIVERGENT-REAL: OWL API (5 versions) and horned-owl write `nodeID="_:..."`, schema-invalid; published CE4I.owx invalid |
| NOWLS-28 (X O7) | OWL/XML 3.4 `Literal` | No mapping for `Literal` with both `xml:lang` and `datatypeIRI`, nor for inherited `xml:lang` | CONFIRMED-NORMATIVE (gap) | Not found | DIVERGENT-CONSTRUCTED: OWL API 3.5.7-4.5.29 typed, 5.1.20/5.5.1 and owlready2 language-tagged, horned-owl error |
| NOWLS-29 (X O8) | OWL/XML 3.1 | Order of base resolution and prefix expansion unstated | CONFIRMED-NORMATIVE | Not found | DIVERGENT-CONSTRUCTED: OWL API resolves at the use site, horned-owl and owlready2 do not resolve at all |
| NOWLS-30 (X O9) | OWL/XML 1 | "Attributes belong to no namespace" vs `xml:` attributes | CONFIRMED-NARROW (editorial) | Not found | n/a |
| NOWLS-31 (X O10) | OWL/XML 4 | Any global element can be the root of a schema-valid document | CONFIRMED-NARROW (definition loose, intent clear) | Not found | DIVERGENT-CONSTRUCTED: `<Declaration>` root loaded by owlready2, crash in OWL API, error in horned-owl |
| NOWLS-32 (X O11) | OWL/XML schema | `IRI` element content collapses whitespace, `AbbreviatedIRI` does not | CONFIRMED-NARROW (unstated consequence of the schema) | Not found | DIVERGENT-CONSTRUCTED: OWL API trims `<IRI>  x  </IRI>`, horned-owl and owlready2 keep the spaces in the IRI |
| NOWLS-33 (X O12) | OWL/XML 9.1 | Cites the XSD 1.1 Candidate Recommendation of 2009 | CONFIRMED-NARROW (editorial) | Not found | n/a |
| NOWLS-34 (X O13) | OWL/XML schema | `DataPropertyExpression` group is a sequence, others a choice | REFUTED: equivalent (one member) | n/a | n/a |
| NOWLS-35 (X O14) | OWL/XML schema, Syntax 11.1 | n-ary `EquivalentObjectProperties` reaches OWL/XML | ALREADY AUDITED (OWLSTRUCT-1) | audit/semweb/owl-structural.md | n/a |
| NOWLS-36 (C O1) | Conformance 2.2 | "three largely independent parameters", two listed | KNOWN (erratum 9, Parsia 30 Jul 2014), not fixed | OWL errata page | n/a |
| NOWLS-37 (C O2) | Conformance 2.2.1 | RL entailment checker "takes OWL 2 Full ontology documents" | CONFIRMED-NARROW (Full input is deliberate for the RDF-Based branch; only the Direct branch is odd) | Not in errata (erratum 9 is NOWLS-36 only) | NOT-TESTED |
| NOWLS-38 (C O3) | Conformance 2.2.1 Note | "Safe to return False" needs RDF-Based entailment to imply Direct entailment, which no document states | CONFIRMED-NARROW (informal Note, gap in justification) | Consequence of PR1 failing: PROF-1 | NOT-TESTED |
| NOWLS-39 (C O4) | Conformance 2.2.1, 2.2.2 | PR1 constraints stated on Ont(d) where Ont(d) is a graph | CONFIRMED-NARROW (category slip) | Not found | n/a |
| NOWLS-40 (C O5) | Conformance 2.1.1 | XML profile clause omits schema check and DL conditions; no "Full" for non-RDF | CONFIRMED-NARROW (wording; Profiles imports the Section 11 restrictions) | Not found | NOT-TESTED |
| NOWLS-41 (C O6) | Conformance 2.2.1 | Full checker under Direct Semantics on non-DL input unspecified | REFUTED: such input is invalid and Error is the stated response | n/a | n/a |
| NOWLS-42 (C O7) | Conformance 3.2.5 vs 3.2.14 | `SubClassOf(:TestCase hasValue FULL)` vs `SubClassOf(hasValue DL, hasValue FULL)` | CONFIRMED-NARROW | Not found | NO-EFFECT (all approved tests have FULL) |
| NOWLS-43 (C O8) | Conformance 3.2.7 | `:owlXMLInputOntology` vs `:owlXmlInputOntology` | CONFIRMED-NARROW (typo) | Not found | NO-EFFECT (export uses the 3.2.14 spelling) |
| NOWLS-44 (C O9) | Conformance 3.2.4 | Alternative-semantics axiom uses `ObjectComplementOf(ObjectHasValue)`, vacuous under open world | CONFIRMED-NARROW | Not found | NO-EFFECT |
| NOWLS-45 (C O10) | Conformance 3.3/3.4 vs 3.2.4 | Approved tests whose alternative-semantics partner is only Proposed | CONFIRMED-NARROW (4 approved tests, not 2) | Not found | NO-EFFECT |
| NOWLS-46 (C O11) | Conformance 3.4 | EXTRACREDIT vs "all approved and only approved" | REFUTED: "Extra credit tests are approved test cases" | n/a | n/a |
| NOWLS-47 (C O12) | Conformance 3.2.5, 3.2.6 | Meaning of a negative species/profile assertion with several inputs | REFUTED: negation of "all input ontologies are ..." | n/a | n/a |
| NOWLS-48 (C O13) | Conformance 4 | "see Section 2.3": no such section since 2012 | CONFIRMED-NARROW (dangling reference) | Not found | n/a |
| NOWLS-49 (C O14) | Conformance 3.1.2.3 | Oin trick cannot discriminate a checker that answers Unknown | REFUTED (translator: "not a defect") | n/a | n/a |
| NOWLS-50 (C O15) | Conformance 3.1.1.2 | Export has no `SyntaxTranslationTest` | REFUTED: a defined test type need not have tests | n/a | n/a |
| NOWLS-51 (auditor) | Conformance 4 | Inconsistent ontology printed with `Namespace( owl = <...> )`, not functional-style syntax (and declares a Table 2 prefix) | CONFIRMED-NARROW (appendix data) | Not in errata; same text in the 2009 edition | DIVERGENT-CONSTRUCTED: OWL API 3.5.7, 4.5.29, 5.5.1 and horned-owl reject it |

## Details

Raw files are under `semweb_ext/newdefects/owl-syntax/` (see its README.txt). "OWL API" below means
the five versions 3.5.7, 4.0.2, 4.5.29, 5.1.20, 5.5.1 run by `java/runm.sh` (Manchester) or
`java/run.sh` (other formats); results are the same in all five unless stated.

### NOWLS-1: mandatory `annotations` where the Quick Reference omits it
- Source observation: owl-manchester.md, Observation 1
- Spec text: "annotations ::= 'Annotations:' annotationAnnotatedList" (2.2); "datatypeFrame ::= ... [ 'EquivalentTo:' annotations dataRange ]", "'Characteristics:' annotations 'Functional'", "misc ::= 'EquivalentClasses:' annotations description2List | ..." (2.5); the 4.2 table has a row "annotations" with an empty form (https://www.w3.org/TR/owl2-manchester-syntax/).
- Review: verified: `annotations` has no empty alternative, while the Quick Reference writes `EquivalentTo: integer[< 0]` and `Characteristics: Functional` without it and the table translates an empty `annotations`. The Quick Reference prose ("Annotations are allowed ... except where annotations are explicitly noted (e.g., in DisjointUnionOf:, in DisjointClasses:)") reads "allowed", not required. Intended reading (optional) is clear: CONFIRMED-NARROW.
- Lean: `quickRef_parses`, `primer_personAge`, `datatype_equivalentTo_needs_annotations` show the literal grammar rejects the Quick Reference and the Primer example; faithful.
- Prior knowledge: Westphal (public-owl-comments, 8 Jun 2017, https://lists.w3.org/Archives/Public/public-owl-comments/2017Jun/0000.html) asked about the mandatory annotations on data-property `Characteristics:` only; no reply in the archive; not in the errata page (https://www.w3.org/2001/sw/wiki/OWL_Errata).
- Minimal input: `manchester/o1-noann.omn`, `o1a-char-ann.omn`, `o1b-dtequiv-ann.omn`, `o1c-misc-ann.omn`, `o1d-haskey-dju-ann.omn`; writer test `manchester/render/`.
- Implementations:

  | Tool | Without `Annotations:` | With `Annotations:` (the grammar's form) |
  |---|---|---|
  | OWL API (5 versions) | accepted (data `Characteristics`, datatype `EquivalentTo`, `EquivalentClasses`, `DisjointClasses`) | accepted for `Characteristics`, `EquivalentClasses`, `HasKey`, `DisjointUnionOf`; **rejected for datatype `EquivalentTo:`** (all versions) |
  | OWL API writer (5 versions) | `DatatypeDefinition(Annotation(rdfs:comment "dt note") :NegInt ...)` written as `EquivalentTo: xsd:integer[< 0]`: the annotation is lost (`render/r-out.omn.*`, 0 occurrences of "dt note") | |

- Field evidence: Westphal 2017 (above). No OWL API issue on the lost DatatypeDefinition annotation was found (searched owlcs/owlapi issues for "manchester datatype annotation").
- Impact class: DIVERGENT-CONSTRUCTED. OWL API implements the optional reading except for datatype definitions, where an annotated `DatatypeDefinition` can neither be read nor written in Manchester syntax; users who save such ontologies as `.omn` in Protégé lose the annotation silently.

### NOWLS-2: `HasKey:` outside the braces of `classFrame`
- Source observation: owl-manchester.md, Observation 2
- Spec text: "classFrame ::= 'Class:' classIRI { ... | 'DisjointUnionOf:' annotations description2List } | 'HasKey:' annotations ( objectPropertyExpression | dataPropertyExpression ) { ... }" (2.5).
- Review: verified as printed; the 4.2 row is "Class: IRI HasKey: annotations properties" and the Quick Reference puts `HasKey:` inside `Class: Person`. A bracket slip with clear intent: CONFIRMED-NARROW. Note that the literal grammar accepts the same token string (as two frames), so only the translation differs.
- Lean: `hasKey_literal_vs_intended`; faithful to the literal reading (headless frame untranslatable).
- Prior knowledge: not in errata or the comments archive.
- Minimal input: `manchester/o2-haskey.omn`.
- Implementations: OWL API: `HasKey(:Person () (:hasSSN))` in all versions.
- Field evidence: none found.
- Impact class: UNIFORM-REPAIR (one code base, five versions).

### NOWLS-3: annotation-property pieces outside the braces
- Source observation: owl-manchester.md, Observation 3
- Spec text: "annotationPropertyFrame ::= 'AnnotationProperty:' annotationPropertyIRI { 'Annotations:' annotationAnnotatedList } | 'Domain:' IRIAnnotatedList | ..." (2.5).
- Review: verified; KNOWN.
- Lean: `annProp_literal_vs_intended`; faithful.
- Prior knowledge: Westphal 2017 (link above) reported exactly this with the corrected production; no answer; Note unchanged.
- Minimal input: `manchester/o3-annprop-frame.omn`, `o2o3-frames.omn`.
- Implementations: OWL API reads `Domain:`/`Range:`/`SubPropertyOf:` inside the frame, but rejects abbreviated or simple IRIs in annotation-property `Domain:`/`Range:` (`Encountered xsd:integer ... Expected <$IRI$>`), an OWL API bug already reported as https://github.com/owlcs/owlapi/issues/1095 (open).
- Field evidence: issue 1095 (users converting BDO in Protégé).
- Impact class: UNIFORM-REPAIR for the defect itself.

### NOWLS-4: comparison facets mapped the wrong way round
- Source observation: owl-manchester.md, Observation 4
- Spec text: "facet <= xsd:minInclusive; facet < xsd:minExclusive; facet >= xsd:maxInclusive; facet > xsd:maxExclusive" (4.2 table); "the facets and restrictionValues must be valid for the Datatype ... after making the obvious change for the comparison facets" (2.3); Quick Reference "Datatype: NegInt EquivalentTo: integer[< 0]" (3).
- Review: verified in the saved and live Note. With the table, `integer[< 0]` is `DatatypeRestriction(xsd:integer xsd:minExclusive "0")`, the positive integers, which contradicts the name NegInt and the plain meaning of `<`. The Primer (Recommendation, https://www.w3.org/TR/owl2-primer/, Section 7 and Appendix) follows the table twice: `personAge` = `integer[<= 0 , >= 150]` with functional-style `minInclusive 0, maxInclusive 150`, and `Teenager` = `integer[< 12 , >= 19]` with `minExclusive 12, maxInclusive 19`; both are still in the live Primer. So two W3C documents agree on one reading, and the Note's own example and every implementation use the other. Two conformant readings give opposite data ranges on a concrete input: CONFIRMED-NORMATIVE (with the Note-status caveat of the Summary).
- Lean: `negInt_table_reading` (1 is in `NegInt`, -1 is not, under the table) and `primer_personAge` (table reading reproduces the Primer's functional-style axiom; comparison reading gives the converter output of erratum 2); faithful to the text.
- Prior knowledge: erratum 2 of the OWL errata page, "Typo in '7 Advanced Use of Datatypes' ... (Manchester Syntax)", from Grainger, https://lists.w3.org/Archives/Public/public-owl-comments/2013Mar/0001.html: the Manchester OWL converter maps `<=` to `maxInclusive`, against the Primer. White, https://lists.w3.org/Archives/Public/public-owl-comments/2015Jul/0000.html, reports the same for the Teenager example; not on the errata page. Both treat the Primer as wrong; nobody mentions the Note's table. Neither document was changed.
- Minimal input: `manchester/o4-facets.omn` (NegInt, personAge, teenAge with `xsd:integer`; OWL API rejects the short form `integer` in every position, see NOWLS-10); `manchester/owlapy_facets.py`.
- Implementations:

  | Tool | `xsd:integer[< 0]` | `[<= 0 , >= 150]` |
  |---|---|---|
  | OWL API 3.5.7, 4.0.2, 4.5.29, 5.1.20, 5.5.1 | `maxExclusive 0` | `maxInclusive 0, minInclusive 150` |
  | ROBOT 1.9.11 (`robot convert`) | `xsd:maxExclusive 0` | `xsd:maxInclusive 0, xsd:minInclusive 150` |
  | owlapy 1.7.0 (independent Python parser) | `MAX_EXCLUSIVE 0` | rejects the comma (owlapy uses `⊓` between facets) |
  | OWL API writer | `maxExclusive 0` written as `xsd:integer[< 0]` | |
  | Note table, Primer | `minExclusive 0` | `minInclusive 0, maxInclusive 150` |

- Field evidence: the two user reports above (2013, 2015) are this divergence met in practice (converter vs Primer).
- Impact class: WRONG-OR-DIVERGENT-REAL. Anyone who implements the Note's table, or copies a Primer example into Protégé, gets the complementary data range; the Primer's `personAge` is empty under the tools' reading.

### NOWLS-5: no declaration for `Datatype:` frames
- Source observation: owl-manchester.md, Observation 5
- Spec text: "First, for each frame in the ontology, produce the appropriate declaration as follows:" followed by six rows without `Datatype:` (4.2).
- Review: verified. With 2.6 ("typing constraints ... using the appropriate frame instead of declarations") a document that defines and uses its own datatype would fail OWL 2 DL typing after translation. Omission with clear intent: CONFIRMED-NARROW.
- Lean: `datatype_declaration_missing`; faithful.
- Prior knowledge: none found.
- Minimal input: `manchester/o5-datatype-decl.omn`.
- Implementations: OWL API emits `Declaration(Datatype(:D))` in all versions.
- Impact class: UNIFORM-REPAIR.

### NOWLS-6: no table row for `not` before a restriction
- Source observation: owl-manchester.md, Observation 6
- Spec text: "primary ::= [ 'not' ] ( restriction | atomic )" (2.4); rows "primary atomic T(atomic)", "primary not atomic ObjectComplementOf(T(atomic))"; "Any piece of syntax with no transformation listed here is just copied through" (4.2); Quick Reference "SubClassOf: not hates Self".
- Review: verified. The grammar and the Quick Reference clearly intend `ObjectComplementOf(...)`; the literal "copied through" reading is not one a careful reader would take, so CONFIRMED-NARROW. But the omission matches what OWL API implements.
- Lean: `not_restriction_literal`; faithful.
- Prior knowledge: none found.
- Minimal input: `manchester/o6-not-restriction.omn` (`not hates Self`), `o6-not-some.omn`, `o6-not-paren.omn`; `owlapy_more.py`; `robot/`.
- Implementations:

  | Tool | `not hates Self` / `not hates some Person` | `not (hates Self)` |
  |---|---|---|
  | OWL API (5 versions) | parse error "Encountered hates ... Expected Class name ( {" | `ObjectComplementOf(ObjectHasSelf(:hates))` |
  | owlapy 1.7.0 | `OWLObjectComplementOf(...)` | same |
  | ROBOT 1.9.11 | no error: OBO-parser fallback, output is an ontology annotation `oboInOwl:SubClassOf "not hates Self"` | n/a |

- Field evidence: none found beyond the Note's own Quick Reference, which OWL API cannot read.
- Impact class: DIVERGENT-CONSTRUCTED. Text written to the grammar (and the Note's example) fails in Protégé/OWL API and is silently turned into junk by ROBOT.

### NOWLS-7: `SubPropertyChain:` annotations dropped by the table
- Source observation: owl-manchester.md, Observation 7
- Spec text: "ObjectProperty: IRI SubPropertyChain: objectPropertyExpression o ... ↦ SubObjectPropertyOf(ObjectPropertyChain(T(objectPropertyExpression) ...) IRI)" (4.2), while the grammar has `'SubPropertyChain:' annotations ...`.
- Review: verified; row slip, every other row carries `T(annotations)`. CONFIRMED-NARROW.
- Lean: `chain_annotations_dropped`; faithful.
- Minimal input: `manchester/o7-chain-ann.omn`.
- Implementations: OWL API: `SubObjectPropertyOf(Annotation(rdfs:comment "chain note") ObjectPropertyChain(:q :r) :p)`.
- Impact class: UNIFORM-REPAIR.

### NOWLS-8: undefined `objectProperty` / `dataProperty`
- Source observation: owl-manchester.md, Observation 8
- Spec text: "'EquivalentProperties:' annotations objectProperty2List" (2.5 `misc`).
- Review: verified; KNOWN (Westphal 2017, second question, same link as NOWLS-3). For object properties the readings differ (`objectPropertyIRI` vs `objectPropertyExpression`).
- Minimal input: `manchester/o8-equivprops.omn`.
- Implementations: OWL API: `EquivalentObjectProperties(:q ObjectInverseOf(:p))` (expression reading).
- Impact class: UNIFORM-REPAIR.

### NOWLS-9: `HasKey:` list without separators
- Source observation: owl-manchester.md, Observation 9
- Spec text: "'HasKey:' annotations ( objectPropertyExpression | dataPropertyExpression ) { objectPropertyExpression | dataPropertyExpression }" (2.5).
- Review: verified: the only list in the grammar without commas, and the Note's examples have one key, so the text alone does not show which is meant. The translator's own "intended" reading keeps the juxtaposition (`hasKey_no_commas`: `HasKey: p q` accepted, `p, q` rejected), which is the opposite of practice. CONFIRMED-NARROW: the grammar is unambiguous, but it disagrees with every other list and with the implementation written by the Note's editor.
- Lean: `hasKey_no_commas`; faithful to the printed text.
- Minimal input: `manchester/o9-haskey-nocomma.omn`, `o9-haskey-comma.omn`.
- Implementations: OWL API rejects `HasKey: k1 k2` ("Encountered k2 ...") and accepts `HasKey: k1, k2`; the OWL API writer writes commas; ROBOT 1.9.11 turns `HasKey: k1 k2` into the annotation `oboInOwl:HasKey "k1 k2"` without an error.
- Impact class: UNIFORM-REPAIR (OWL API is the only full Manchester frame parser found; owlapy parses class expressions only).

### NOWLS-10: Quick Reference `Range: integer` for an annotation property
- Source observation: owl-manchester.md, Observation 10
- Review: verified (`IRIAnnotatedList` cannot contain the keyword `integer`). Example error: CONFIRMED-NARROW.
- Implementations: OWL API rejects it (`o10-annprop-range-integer.out`), but it also rejects `xsd:integer` there (issue 1095) and `integer` as a datatype anywhere (`short-datatype.out`: `DataProperty: dp Range: integer` fails in all five versions, although `integer` is a `Datatype` keyword of 2.1). So no behaviour is caused by the example. NO-EFFECT. (The rejection of the four short datatype names is an OWL API deviation from the Note, recorded here for completeness.)

### NOWLS-11: numbers that are also simple IRIs
- Source observation: owl-manchester.md, Observation 11
- Spec text: "simpleIRI := a finite sequence of characters matching the PN_LOCAL production of [SPARQL] ..." (2.1); "annotationTarget ::= nodeID | IRI | literal" (2.2). The Note cites SPARQL 2008, whose `PN_LOCAL` may start with a digit.
- Review: verified; `creationYear 2008` has two parses (IRI `:2008` or integer). The Quick Reference clearly means a year: CONFIRMED-NARROW.
- Minimal input: `manchester/o11-number-iri.omn`.
- Implementations: OWL API: `"2008"^^xsd:integer` in ontology and class annotations.
- Impact class: NO-EFFECT (only one implementation of annotation targets; it takes the intended reading).

### NOWLS-12: entity annotations moved into individual frames
- Source observation: owl-manchester.md, Observation 12
- Spec text: "The non-determinism in the mapping of entity annotations is resolved by uniformly making them annotations in individual frames." (4.3)
- Review: verified; re-parsing such a frame adds `Declaration(NamedIndividual(...))` (4.2 declaration table), so a round trip puns every annotated class as an individual. 4.3 is prose describing the reverse mapping, not the grammar: CONFIRMED-NARROW.
- Lean: `quickRef_round_trip`, `manchester_round_trip_text`; faithful.
- Minimal input: `manchester/render/r-input.ofn`.
- Implementations: OWL API writes the class annotation inside `Class: <...#A>` (`render/r-out.omn.*`), all versions.
- Impact class: UNIFORM-REPAIR.

### NOWLS-15: `inverse` with an IRI in the grammar, an expression in the table
- Source observation: owl-manchester.md, Observation 15
- Review: verified; the grammar matches OWL 2 (`ObjectInverseOf(ObjectProperty)`), the table row allows nesting. Clear intent: CONFIRMED-NARROW.
- Minimal input: `manchester/o15-inverse-inverse.omn` (`SubPropertyOf: inverse (inverse p)`).
- Implementations: OWL API 3.5.7 and 4.0.2 accept it and build `InverseOf(InverseOf(:p))` (not an OWL 2 structure); 4.5.29 fails with "ObjectInverseOf can only be applied to Object Properties"; 5.1.20 and 5.5.1 reject it in the parser.
- Impact class: DIVERGENT-CONSTRUCTED (between versions of one tool).

### NOWLS-16: `entity` defined but unused
- Source observation: owl-manchester.md, Observation 16
- Review: verified; CONFIRMED-NARROW (editorial). OWL API accepts `Class: Class` and `Class: NamedIndividual` (`o16-entity-keywords.out`), so the keyword status has no effect there. NO-EFFECT.

### NOWLS-17: single-character keyword terminals
- Source observation: owl-manchester.md, Observation 17
- Review: "keyword terminals" is not defined. `o` is a real keyword (`SubPropertyChain: p o q`), so excluding it from names is a plausible literal reading; treating the characters of the lexical productions (`'0'`..`'9'`, `'e'`, `'E'`, `'f'`) as keywords is not a reading a careful reader would take. CONFIRMED-NARROW for `o` only.
- Lean: `keyword_E_not_a_name` expresses the unreasonable part (`Class: E` rejected).
- Minimal input: `manchester/o17-single-char.omn`, `owlapy_more.py`.
- Implementations: OWL API accepts `Class: o`, `Class: e`, `Class: E`; owlapy accepts `o`, `e`, `hasChild some o`.
- Impact class: UNIFORM-REPAIR.

### NOWLS-18: Quick Reference placeholders
- Source observation: owl-manchester.md, Observation 18
- Review: REFUTED. The Note says the Quick Reference is "a made-up partial ontology" and that lists are "sometimes indicated by ',...'"; it does not claim to be a parseable document.

### NOWLS-19: nested annotated lists claimed ambiguous
- Source observation: owl-manchester.md, Observation 19
- Spec text: "<NT>AnnotatedList ::= [annotations] <NT> { ',' [annotations] <NT> }" (2); "annotations ::= 'Annotations:' annotationAnnotatedList" (2.2).
- Review: REFUTED. An annotation list is followed by its element *without* a comma, and an element is followed by a comma or the end, so the end of every inner list is fixed by the first juxtaposition at its level. An exhaustive count over the abstract tokens (`Annotations:`, `,`, IRI, literal; annotations and facts both "IRI target") finds 274 parseable strings up to length 11 and no string with two parses (`manchester/o19_ambiguity.py`, `.out`). The translator's example `Facts: Annotations: a "x", p v, q w` has *no* parse (`o19_translator_example.out`: 0 parses); the annotated first fact must be written `Annotations: a "x" p v, q w` (1 parse). The Lean parser's "greedy" choice is therefore a choice among non-existent alternatives.
- Implementations (consistent with the refutation): OWL API rejects both of the translator-style inputs (`o19-nested-ann-objprop.out`, `o19-nested-ann-annprop.out`) and reads its own output `Annotations: a "x" p v, q w` back correctly (`render/r-reparse.out`).
- Limit: element nonterminals were modelled as two tokens; descriptions of other lengths were not enumerated.

### NOWLS-20: re-declaring a fixed prefix
- Source observation: owl-manchester.md, Observation 20
- Review: REFUTED. Re-declaring `owl:` with its own IRI does not change it; the Primer's Manchester example does this. Side observation: OWL API accepts `Prefix: xsd: <http://example.org/notxsd#>` and expands `xsd:integer` to `http://example.org/notxsd#integer` (`o20-prefix-changed.out`), contrary to "cannot be changed": an implementation deviation, not a spec defect.

### NOWLS-21: trivial frames for datatypes
- Source observation: owl-manchester.md, Observation 21
- Review: verified prose omission; mirror of NOWLS-5. CONFIRMED-NARROW. OWL API writes `Datatype:` frames (`render/r-out.omn.5.5.1`). UNIFORM-REPAIR.

### NOWLS-22: downloadable schema differs from the printed schema
- Source observation: owl-xml.md, Observation 1
- Spec text: "This schema may also be downloaded directly" (3.4, link https://www.w3.org/2009/09/owl2-xml.xsd); the example of Section 2 has `xsi:schemaLocation="http://www.w3.org/2002/07/owl# http://www.w3.org/2009/09/owl2-xml.xsd"`.
- Review: the live file (fetched 11 Dec 2026, identical to the saved one) has `<xsd:element ref="owl:IRI"/> <xsd:element ref="owl:AbbreviatedIRI"/>` in sequence in both types; the printed schema has a choice. All other lines are equal (line diff, 16 lines). KNOWN.
- Lean: `annotationPropertyDomain_file_iri_rejected`, `schema_variants_differ_in_two`; faithful.
- Prior knowledge: Lange, 2 Mar 2010, https://lists.w3.org/Archives/Public/public-owl-comments/2010Mar/0000.html ("That's at least what Protégé outputs"); Motik for Wessel (RACER), 29 Mar 2010, https://lists.w3.org/Archives/Public/public-owl-comments/2010Mar/0002.html, +1 by Ruttenberg (/0003); the 2012 Second Edition fixed the printed schema; the file at the 2009/09 URL was never replaced. Not on the errata page.
- Minimal input: `xml/x1-apdomain-one.owx` (one `IRI`), `x1-apdomain-both.owx` (the file's form); schemas in `xml/schema/`.
- Implementations:

  | Tool | one `IRI` (printed schema) | `IRI` + `AbbreviatedIRI` (file schema) |
  |---|---|---|
  | Xerces (JDK 21.0.11), libxml2 2.14.6, xmlschema 4.3.2 (1.0, 1.1) with the file | INVALID | VALID |
  | same validators with the printed schema | VALID | INVALID |
  | OWL API (5 versions) | correct axiom | keeps the last child: domain `:Animal`, `:Person` silently dropped |
  | py-horned-owl 3.0.0 | correct axiom | error "Unexpected end tag" |
  | owlready2 0.51 | correct triples | wrong triple `:Person rdfs:domain :Animal` |

- Field evidence: two published OWL/XML files written by Protégé, https://raw.githubusercontent.com/melaniebouland/ontologie_Ariane/962b0911500ca200ac49c43e3c3e599b0e81e343/public/V6/code/CAO_CRM.owx and https://raw.githubusercontent.com/1moledu/TCC/d15a43ff4f1165d4856723af2d7980f7767c33bb/ontologias/grupos-pet.owx, are INVALID against the file and VALID against the printed schema (`xml/real/validate-real.out`).
- Impact class: WRONG-OR-DIVERGENT-REAL. Anyone validating OWL/XML with the schema the Recommendation links (or names in `xsi:schemaLocation`) rejects correct files with annotation-property domains or ranges.

### NOWLS-23: two literal spaces in `PN_PREFIX`
- Source observation: owl-xml.md, Observation 2
- Spec text: `<!ENTITY PN_PREFIX "(&PN_CHARS_BASE;)((&PN_CHARS;|\.)*(&PN_CHARS;  ))?">` with `PN_CHARS` an unparenthesised alternation ending in `[&#x203F;-&#x2040;]` (3.4; same in the file).
- Review: verified in both schema copies. XSD regular expressions have no free-spacing mode, so the spaces attach to the last alternative: a prefix name may end in U+203F/U+2040 only if followed by two spaces. The schema is normative and the effect is observable on concrete input, so CONFIRMED-NORMATIVE; the practical reach is tiny (prefix names ending in "‿" or "⁀"). The schema comment claims the entities implement SPARQL's productions; for this case they do not.
- Lean: `pnPrefix_203F_quirk`, `pnPrefix_203F_plain`, `quirk_not_ncname`; faithful.
- Minimal input: `xml/x2-prefix-undertie.owx` (`a‿`), `x2-prefix-undertie-2spaces.owx` (`a‿` + two spaces), `x2-prefix-plain.owx`.
- Implementations: all four validators: `a‿` INVALID (pattern facet), `a‿  ` VALID, `ab` VALID, with either schema (`validate-jdk.out`, `validate-py.out`, `validate-libxml2-x2-detail.out`). OWL API, horned-owl and owlready2 do not validate prefix names.
- Field evidence: none.
- Impact class: FOLLOWS-TEXT.

### NOWLS-24: standard prefixes must be declared in OWL/XML, must not be in FSS
- Source observation: owl-xml.md, Observation 3
- Spec text: "Such ontology documents MUST declare all prefixes used in the values of abbreviatedIRI attributes using a Prefix element in that document." (OWL/XML 3.1); "it MUST NOT declare a prefix name listed in Table 2" (Syntax 3.7, https://www.w3.org/TR/owl2-syntax/).
- Review: both sentences verified in the live documents. Each rule is clear for its own serialization; they are not contradictory, but the same prefix table needs opposite handling, and the "notational variant" claim holds only after expansion. CONFIRMED-NARROW.
- Lean: `abbrev_standard_prefix_undeclared`; faithful.
- Minimal input: `xml/x3-xsd-undeclared.owx` (`abbreviatedIRI="xsd:integer"`, `owl:Thing`, no `Prefix`).
- Implementations: OWL API (5 versions) expands to `xsd:integer`/`owl:Thing` (built-in prefixes); py-horned-owl 3.0.0 produces the IRIs `<xsd:integer>` and `<owl:Thing>` unexpanded; owlready2 0.51 fails (KeyError 'xsd'). The four schema validators accept the document (the rule is not in the schema).
- Field evidence: none found.
- Impact class: DIVERGENT-CONSTRUCTED. A non-conforming but plausible document (an FSS habit carried over) gets three different meanings.

### NOWLS-25: "On any element"
- Source observation: owl-xml.md, Observation 4
- Review: literal reading false for `Ontology`, `Literal`, ...; intent (elements that declare the attributes) obvious. CONFIRMED-NARROW. Tools on violating input (`x4-iri-neither.owx`, `x4-iri-both.owx`): neither attribute is an error in OWL API, horned-owl and owlready2; both attributes: OWL API takes `abbreviatedIRI`, horned-owl and owlready2 take `IRI`. That divergence is on input the text forbids, not an effect of the wording: NO-EFFECT.

### NOWLS-26: prefix rule mentions attributes only
- Source observation: owl-xml.md, Observation 5
- Review: verified; no reading lets an undeclared prefix in an `AbbreviatedIRI` element be expanded, so the intent is clear. CONFIRMED-NARROW. The remark that `datatypeIRI`, `facet`, `Import` etc. have no abbreviated form is a design choice, not a defect. NOT-TESTED.

### NOWLS-27: `nodeID` is an `NCName`; structural node IDs are `_:` labels
- Source observation: owl-xml.md, Observation 6
- Spec text: `<xsd:attribute name="nodeID" type="xsd:NCName" use="required"/>` (3.4); "nodeID := a finite sequence of characters matching the BLANK_NODE_LABEL production of [SPARQL]" (Syntax 2.3).
- Review: verified. `BLANK_NODE_LABEL` includes the `_:`; an `NCName` cannot contain a colon nor start with a digit. The XML document never says how a structural node ID maps to the attribute (drop `_:`? rename?). Reading A (keep the label) makes every anonymous individual schema-invalid; reading B (drop `_:`) still fails for labels starting with a digit (`_:1x`, legal in FSS). Normative gap with observable consequence: CONFIRMED-NORMATIVE.
- Lean: `schema_nodeID_ncname`; faithful to the schema half.
- Prior knowledge: the RDF/XML analogue was fixed in OWL API (https://github.com/owlcs/owlapi/issues/689, 2017) and reported for horned-owl (https://github.com/phillord/horned-owl/issues/251); no report for OWL/XML found (searched owlcs/owlapi, phillord/horned-owl, pwin/owlready2, protegeproject/protege issues).
- Minimal input: `xml/write/w-input.ofn` (`_:1x`, `_:b2`), written to OWL/XML; `xml/x6-nodeid-*.owx` for reading.
- Implementations:

  | Tool | `nodeID` written | schema-valid? |
  |---|---|---|
  | OWL API 3.5.7, 4.5.29, 5.1.20, 5.5.1 | `_:genid1` / `_:genid2147483648` | INVALID (both schemas, Xerces) |
  | OWL API 4.0.2 | `_:1x` | INVALID |
  | py-horned-owl 3.0.0 | `_:1x` | INVALID |

  Reading: OWL API 5.5.1 and horned-owl keep `_:1x`/`_:b1` as given; OWL API 3.5.7/4.5.29 rename; owlready2 maps all to fresh blank nodes.
- Field evidence: published Protégé output https://raw.githubusercontent.com/rwth-iat/CE4I/de3ea895e711ffefaa1c793246dec2fc2330e6eb/CE4I.owx (17 `nodeID="_:genid..."` attributes) is INVALID against the printed (normative) schema (`xml/real/validate-CE4I.out`).
- Impact class: WRONG-OR-DIVERGENT-REAL. Every OWL/XML file with anonymous individuals written by OWL API/Protégé or horned-owl fails validation against the normative schema.

### NOWLS-28: `Literal` with both `xml:lang` and `datatypeIRI`, and inherited `xml:lang`
- Source observation: owl-xml.md, Observation 7
- Spec text: schema `Literal` = `xsd:string` content, optional `datatypeIRI`, `xml:specialAttrs` (3.4). The document has no sentence mapping a `Literal` element to an OWL 2 literal.
- Review: verified. Neither attribute: the FSS analogue (`"abc"` = `xsd:string`) gives a clear reading. Both attributes, and `xml:lang` on an ancestor (XML 1.0 2.12 says `xml:lang` applies to the content of descendants unless overridden), have no defined result. Normative gap, readings differ: CONFIRMED-NORMATIVE.
- Lean: `literal_*` theorems; the chosen error for "both" is one of several readings.
- Minimal input: `xml/x7-literals.owx` and the split files `x7-literal-s1..s5.owx`.
- Implementations:

  | Tool | `xml:lang="en"` + `datatypeIRI=xsd:string` | `xml:lang="de"` on the parent |
  |---|---|---|
  | OWL API 3.5.7, 4.0.2, 4.5.29 | `"both"^^xsd:string` | ignored |
  | OWL API 5.1.20, 5.5.1 | `"both"@en` | ignored |
  | owlready2 0.51 | `"both"@en` | ignored |
  | py-horned-owl 3.0.0 | error "Broken literal" | ignored |

  `datatypeIRI=rdf:PlainLiteral` with `"pl@fr"`: OWL API → `"pl@fr"^^xsd:string`; horned-owl and owlready2 keep `^^rdf:PlainLiteral`.
- Field evidence: none found.
- Impact class: DIVERGENT-CONSTRUCTED.

### NOWLS-29: order of base resolution and prefix expansion
- Source observation: owl-xml.md, Observation 8
- Spec text: "all values that are declared in the schema ... as being of type xsd:anyURI MUST be resolved against the respective base IRI"; "every abbreviatedIRI attribute MUST be replaced with a corresponding IRI attribute" (3.1).
- Review: two defensible orders. (a) Resolve every `anyURI` as written (so `Prefix/@IRI` against the base in scope at the `Prefix`), then expand; (b) replace `abbreviatedIRI` by an `IRI` attribute (itself `anyURI`) and resolve that at the use site. With a relative prefix IRI and a different `xml:base` at the use, the results differ. CONFIRMED-NORMATIVE (exotic input; both readings follow the words).
- Lean: `prefix_iri_resolved` encodes reading (a); faithful as one choice.
- Minimal input: `xml/x8-base-prefix.owx` (`xml:base="http://a.example/base/"`, `Prefix p = "rel#"`, `<Declaration xml:base="http://b.example/other/"><Class abbreviatedIRI="p:C"/>`).
- Implementations: OWL API (5 versions) `http://b.example/other/rel#C` (reading b) and `http://a.example/base/rel#D`; py-horned-owl 3.0.0 `rel#C`, `rel#D` (no resolution at all, against the MUST); owlready2 0.51 `rel#C`, `rel#D` (same). No tool gives reading (a).
- Impact class: DIVERGENT-CONSTRUCTED.

### NOWLS-31: any global element can be the document root
- Source observation: owl-xml.md, Observation 10
- Spec text: "a sequence of Unicode characters ... that can be parsed into an XML document that conforms to the XML schema ... and adheres to the constraints described in Section 3" (4).
- Review: verified: the schema declares 74 global elements, so `<Declaration>` as root is schema-valid (all four validators: VALID), and Section 4 then calls it an ontology document, though Section 5's mapping needs an `Ontology`. Intent clear: CONFIRMED-NARROW.
- Minimal input: `xml/x10-root-class.owx`.
- Implementations: OWL API 3.5.7 and 5.5.1 NullPointerException, 4.5.29 IllegalStateException; py-horned-owl error "Unexpected EoF"; owlready2 loads it into an ontology named after the file, with `:A a owl:Class`.
- Impact class: DIVERGENT-CONSTRUCTED.

### NOWLS-32: whitespace in `IRI` and `AbbreviatedIRI` content
- Source observation: owl-xml.md, Observation 11
- Review: follows from the schema (`anyURI` collapses, the pattern type over `xsd:string` preserves), confirmed by all validators (`<AbbreviatedIRI> x:s2 </AbbreviatedIRI>` INVALID, `<IRI>  http://... </IRI>` VALID). The text never says that the IRI is the schema value after whitespace processing, though "values ... of type xsd:anyURI" implies it. CONFIRMED-NARROW.
- Minimal input: `xml/x11-iri-ws.owx`, `x11-abbrev-ws.owx`.
- Implementations: `<IRI>  http://example.org/x#s1  </IRI>`: OWL API trims (`:s1`); py-horned-owl keeps the spaces (`<%20%20http://example.org/x#s1%20%20>`); owlready2 keeps them (warning "does not look like a valid URI"). The schema-invalid `AbbreviatedIRI` case: OWL API trims, horned-owl gives `<%20x:s2%20>`, owlready2 fails (KeyError ' x').
- Impact class: DIVERGENT-CONSTRUCTED.

### NOWLS-34: sequence vs choice for `DataPropertyExpression`
- Source observation: owl-xml.md, Observation 13
- Review: REFUTED; with one member the content models are equal (the translator says so).

### NOWLS-35: n-ary `EquivalentObjectProperties` in OWL/XML
- Source observation: owl-xml.md, Observation 14
- Review: ALREADY AUDITED (OWLSTRUCT-1, `audit/semweb/owl-structural.md`). Side observation on `xml/x14-ternary.owx`: OWL API and py-horned-owl keep the ternary axiom; owlready2 0.51 produces only `:t owl:equivalentProperty :s`, losing `:r` (an owlready2 bug, not part of OWLSTRUCT-1).

### NOWLS-36: "three largely independent parameters"
- Source observation: owl-conformance.md, Observation 1
- Review: KNOWN: erratum 9 on https://www.w3.org/2001/sw/wiki/OWL_Errata ("Error in conformance doc", Parsia, https://lists.w3.org/Archives/Public/public-owl-comments/2014Jul/0000.html); still in the live document. n/a.

### NOWLS-37: RL entailment checker takes Full documents
- Source observation: owl-conformance.md, Observation 2
- Spec text: "An OWL 2 RL entailment checker is an OWL 2 entailment checker that takes OWL 2 Full ontology documents as input. ... If applying the Direct Semantics, it SHOULD NOT return Unknown. If applying the RDF-Based Semantics, it SHOULD NOT return Unknown if ... FO(Ont(d1)) ∪ R entails FO(Ont(d2))" (2.2.1).
- Review: the translator's "intended" reading (RL documents, like EL/QL) is wrong for the RDF-Based branch: Profiles 4.2 says an RL/RDF rule implementation "can also be used with arbitrary RDF graphs ... will, however, still produce only correct entailments (see OWL 2 Conformance)", and the 2.2.1 Note conditions its safety claim on "d1 and d2 are OWL 2 RL ontology documents", which presupposes wider input. The same wording is in the 2009 edition. What remains is the Direct branch: a Direct-Semantics RL checker that SHOULD NOT return Unknown on every input whose Ont(d) satisfies the Section 3 restrictions is, at SHOULD level, a complete DL checker (`literal_rl_implies_dl`, faithful). CONFIRMED-NARROW. Not in errata: erratum 9 covers only NOWLS-36, contrary to the earlier audit's attribution.
- Impact class: NOT-TESTED (conformance classes are claims in documentation, not observable behaviour).

### NOWLS-38: missing bridge in the "safe to return False" Note
- Source observation: owl-conformance.md, Observation 3
- Review: verified. PR1 (Profiles 4.3) equates Direct entailment with RL/RDF derivability. "Safe to return False" for an RDF-Based checker needs: no derivation ⇒ no RDF-Based entailment, i.e. RDF-Based entailment ⇒ Direct entailment for these pairs. The RDF-Based Semantics correspondence theorem gives the other direction only, and no document states this one. The Note is a remark ("Note that it follows"), so CONFIRMED-NARROW. Whether the bridge actually fails on some PR1 pair was not established; the failure of PR1 itself is PROF-1.
- Impact class: NOT-TESTED.

### NOWLS-39, NOWLS-40: PR1 constraints on graphs; XML profile clause
- Source observations: owl-conformance.md, Observations 4 and 5
- Review: O4: in the RDF-Based setting `Ont(d)` is a graph, PR1 speaks of ontologies; the intended object (the structure parsed from the RL document) is clear: CONFIRMED-NARROW, n/a. O5: "it is an OWL 2 EL (respectively QL, RL) ontology document iff the resulting instance ..." continues the DL clause of the same sentence ("the resulting instance" refers back to its parse), and Profiles requires the Section 11 global restrictions of every profile ontology; the typing constraints of Syntax 5.8 are not repeated, a small wording gap. CONFIRMED-NARROW, NOT-TESTED.

### NOWLS-41: Full checker under the Direct Semantics
- Source observation: owl-conformance.md, Observation 6
- Review: REFUTED. 2.2.1 restricts Direct-Semantics inputs to structures that satisfy Section 3, says "Error indicates that the checker encountered an error condition such as receiving an invalid input", and "Unknown and Error are not desired responses for valid inputs": a non-DL document under the Direct Semantics is invalid input and Error is the specified response.

### NOWLS-42 to NOWLS-45: test-ontology inconsistencies
- Source observations: owl-conformance.md, Observations 7, 8, 9, 10
- Review: O7: 3.2.5 prints `SubClassOf( :TestCase ObjectHasValue( :species :FULL ) )`, 3.2.14 prints `SubClassOf( ObjectHasValue( :species :DL ) ObjectHasValue( :species :FULL ) )`: verified, CONFIRMED-NARROW, NO-EFFECT (all approved tests assert FULL). O8: typo, CONFIRMED-NARROW; the export uses `rdfXmlPremiseOntology` etc. (3.2.14 spelling; `conformance/alt_semantics.out` and a count of `test:` properties in `all.rdf`), NO-EFFECT. O9: the alternative-semantics axioms use `ObjectComplementOf(ObjectHasValue(...))`, which under open-world semantics constrains nothing unless negative assertions exist: CONFIRMED-NARROW, NO-EFFECT. O10: verified and larger than reported: in the export (`all.rdf`, 489 tests: 355 Approved, 19 Extracredit, 86 Proposed, 29 without status), four Approved tests have a Proposed partner: WebOnt-Thing-004 (partner Thing-005), WebOnt-I4.6-005-Direct, WebOnt-equivalentClass-008-Direct, WebOnt-miscellaneous-302-Direct (`conformance/alt_semantics.py`, `.out`). An approved-only repository therefore violates the 3.2.4 axiom. CONFIRMED-NARROW, NO-EFFECT (harnesses still run the approved test).

### NOWLS-46, NOWLS-47, NOWLS-49, NOWLS-50: refuted test-process observations
- Source observations: owl-conformance.md, Observations 11, 12, 14, 15
- Review: O11: "Extra credit tests are approved test cases of status EXTRACREDIT" (3.4) makes them part of "approved". O12: the 3.2.5/3.2.6 bullets define the positive value as "all input ontologies are ..."; the negative assertion is its negation, no ambiguity. O14: the translator itself says "not a defect". O15: a defined test type without instances in the export is not a defect.

### NOWLS-51 (auditor): the inconsistent ontology of Conformance Section 4 is not functional-style syntax
- Source observation: none in owl-conformance.md (found by the auditor; the coverage row for Section 4 says "the data is exact").
- Spec text: "This appendix provides an ontology document din in the functional-style syntax ... `Namespace( owl = <http://www.w3.org/2002/07/owl#> )` `Ontology(<http://example.com/inconsistentOntology> SubClassOf( owl:Thing owl:Nothing ) )`" (4, https://www.w3.org/TR/owl2-conformance/).
- Review: `Namespace( ... = ... )` is the pre-Recommendation draft syntax; the 2009 and 2012 Syntax Recommendations use `Prefix( owl:=<...> )`, and Syntax 3.7 forbids declaring `owl:` at all. The 2009 Conformance Recommendation has the same text. Without the first line the document is fine. CONFIRMED-NARROW (appendix data).
- Minimal input: `conformance/din-as-printed.ofn`.
- Implementations: OWL API 3.5.7, 4.5.29, 5.5.1 reject it ("Encountered ... Namespace ... Expected Ontology / Prefix"); py-horned-owl 3.0.0 rejects it ("expected `Prefix` or `Ontology`") (`conformance/din.out`).
- Impact class: DIVERGENT-CONSTRUCTED (all tools disagree with the text's claim that this is a functional-style document).

### One-line items
- NOWLS-13 (owl-manchester.md, Observation 13): table names `InverseObjectProperty`, `ObjectFunctionalProperty` etc. are not FSS constructors; 4.1 cites a `dataComplementOf` keyword the syntax lacks. CONFIRMED-NARROW, editorial, not in errata.
- NOWLS-14 (owl-manchester.md, Observation 14): `Annotation(T(annotation) ...` unbalanced. CONFIRMED-NARROW, typo; erratum 5 (Holo 2014) is a different parenthesis, in Table 1.
- NOWLS-30 (owl-xml.md, Observation 9): "the attributes belong to no namespace" ignores `xml:base`, `xml:lang` etc. CONFIRMED-NARROW, editorial.
- NOWLS-33 (owl-xml.md, Observation 12): 9.1 cites the XSD 1.1 Candidate Recommendation of 2009 although 7.1 says XSD 1.1 is a Recommendation. CONFIRMED-NARROW, editorial.
- NOWLS-43 (owl-conformance.md, Observation 8): `:owlXMLInputOntology` vs `:owlXmlInputOntology`. CONFIRMED-NARROW, typo.
- NOWLS-48 (owl-conformance.md, Observation 13): "(see Section 2.3)": the 2009 edition had a Section 2.3 (on XSD dependencies, change log), removed in 2012; Ont is defined in 2.2. CONFIRMED-NARROW, dangling reference.

## Tools and versions

| Tool | Version | Used for | How run |
|---|---|---|---|
| OWL API | 3.5.7, 4.0.2, 4.5.29, 5.1.20, 5.5.1 | Manchester, OWL/XML, FSS parsing and writing | `semweb_ext/newdefects/owl-syntax/java/run.sh`, `runm.sh` (Load.java; jars and dependencies from the owl-profiles audit, `$DATA/semweb-audit-scratch/newdefects/owl-profiles/deps/`), OpenJDK 21.0.11, `-Xmx1g` |
| ROBOT | 1.9.11 | Manchester conversion | `java -jar robot.jar convert --input f.omn --format ofn` (jar from `$DATA/semweb-audit-scratch/owl-structural/wild/jars/`), output `manchester/robot/robot.out` |
| owlapy | 1.7.0 (with jpype1 1.8.1, rdflib 7.6.0) | Manchester class-expression parser | `manchester/owlapy_facets.py`, `owlapy_more.py`, venv `$DATA/semweb-audit-scratch/newdefects/owl-syntax/venv` |
| py-horned-owl | 3.0.0 | OWL/XML and FSS reading, OWL/XML writing | `xml/py_tools.py horned`, venv of the owl-core audit |
| owlready2 | 0.51 | OWL/XML reading | `xml/py_tools.py owlready`, venv of the owl-rdf audit |
| JDK XML Schema validator (Xerces-J derived) | OpenJDK 21.0.11 (`com.sun.org.apache.xerces.internal.jaxp.validation.XMLSchemaFactory`) | schema validation | `java/Validate.java` |
| libxml2 (lxml) | libxml2 2.14.6, lxml 6.2.1 | schema validation | `xml/validate.py` |
| xmlschema | 4.3.2 (XSD 1.0 and 1.1 validators) | schema validation | `xml/validate.py` |
| Python | 3.12 | parse counting (`o19_ambiguity.py`), test-export check (`alt_semantics.py`, rdflib 7.6.0) | |

Protégé was not run (GUI); it reads and writes Manchester syntax and OWL/XML through OWL API 4.5.x,
covered by the OWL API 4.5.29 runs. xmllint is not installed on the machine; libxml2 was used through
lxml instead.

## Not done

- No Manchester frame parser independent of OWL API was found (py-horned-owl and owlready2 have none;
  owlapy parses class expressions only), so NOWLS-1, -2, -3, -5, -7, -8, -9, -11, -12, -21 rest on one
  code base (five versions). ROBOT and Protégé reuse OWL API.
- No search of published `.omn` files for comparison facets or `not` before restrictions (NOWLS-4,
  NOWLS-6); the impact of NOWLS-4 rests on the two user reports and the tool runs.
- NOWLS-38: no attempt to construct a PR1 pair with an RDF-Based entailment that is not a Direct
  entailment; NOWLS-37, -40: no tool exposes its conformance class.
- NOWLS-19: the ambiguity count models annotations and facts as two-token elements; descriptions of
  other lengths were not enumerated.
- NOWLS-24, -28, -29, -31, -32: no published OWL/XML file with these constructs was looked for beyond
  the three files cited.
- Lean files were read, not compiled.
