# OWL 2 Profiles (Second Edition): audit of translation observations

## Summary

17 observations (O1-O17 of `audit/semweb/coverage/owl-profiles.md`), ids NPROF-1 to NPROF-17 in the same order.

- Verdicts: CONFIRMED-NORMATIVE 1 (O4, also KNOWN); CONFIRMED-NARROW 9 (O1, O2, O3, O5, O6, O9, O10, O12, O16); ALREADY AUDITED 4 (O8, O13, O14, O17); REFUTED 3 (O7, O11, O15); no observation is KNOWN-only.
- Impact classes: WRONG-OR-DIVERGENT-REAL 1 (O4), DIVERGENT-CONSTRUCTED 2 (O9, O10), UNIFORM-REPAIR 1 (O16), FOLLOWS-TEXT 2 (O3, O15 residue), NO-EFFECT 2 (O2, O11), NOT-TESTED 3 (O1, O5, O7) (O6, O12 and the four already-audited ones need no class).
- Results that matter:
  1. O4 is real and old. Section 3.1 says OWL 2 QL supports IrreflexiveObjectProperty, the QL grammars (3.2.5 and 6.2) have no production for it; the same mismatch is in the 2009 first edition. It was reported to the working group list in August 2015 (Spero) and to OWL API (issue 435) and never fixed in the text. Real checkers diverge: OWL API 3.5.7 and 4.0.2 reject an ontology with only an irreflexive property as not QL; 4.5.29, 5.1.20, 5.5.1 and ROBOT 1.9.11 accept it. Ontop's QL translator treats it as a QL axiom.
  2. The translator's O15 claim that Section 13.1 of the Structural Specification "only has the lexical definitions" is false: 13.1 defines Ontology, Declaration, Entity, axiomAnnotations and AnnotationAxiom. O15 is refuted (a small residue about anonymous individuals in annotations remains and every OWL API version follows the grammar).
  3. O1, O2, O6, O12 are plain typos; none is in the errata. No checker reads the appendix grammar, so they have no effect on OWL API.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NPROF-1 (O1) | Profiles 6.3 | `superComplementOf` used but never defined (the production is `superObjectComplementOf`) | CONFIRMED-NARROW (typo) | Present in the 2009 first edition too; not in errata; no report found | NOT-TESTED (no tool reads the grammar) |
| NPROF-2 (O2) | Profiles 4.2.5, 6.3 | RL `ObjectPropertyAxiom` lacks "\|" before TransitiveObjectProperty; `superDataMaxCardinality` ends with a dangling "\|" | CONFIRMED-NARROW (typo) | Not in errata | NO-EFFECT (all five OWL API versions accept TransitiveObjectProperty in RL) |
| NPROF-3 (O3) | Profiles 2.2.1, 3.2.1, 4.2.1, 6.1-6.3 | Datatype lists ("MUST NOT") are prose; the grammar has `Datatype := IRI`, so annotation literals are unconstrained | CONFIRMED-NARROW (prose-only restriction, intended reading for logical axioms clear) | Not in errata | FOLLOWS-TEXT: five OWL API versions accept xsd:double in an annotation in EL and QL, reject it in a data property assertion |
| NPROF-4 (O4) | Profiles 3.1 vs 3.2.5, 6.2 | IrreflexiveObjectProperty listed as supported in QL, absent from the QL grammar | CONFIRMED-NORMATIVE | KNOWN: OWL API issue 435 (2015), public-owl-comments 2015Aug (Spero); not fixed in the text | WRONG-OR-DIVERGENT-REAL |
| NPROF-5 (O5) | Profiles 3.2.3 vs 6.2 | QL `DataSomeValuesFrom` has one data property in 6.2, "same as structural" (n-ary) in 3.2.3 | CONFIRMED-NARROW (readings coincide for unary data ranges) | Not in errata | NOT-TESTED (no difference possible) |
| NPROF-6 (O6) | Profiles 2.2.5 | "class object property expressions" garbled | CONFIRMED-NARROW (typo), not in errata | none | none |
| NPROF-7 (O7) | Profiles 4.3 Table 3 | LIST defined for n >= 1 only, empty key lists never fire prp-key | REFUTED: the rule has nothing to do for an empty key; the note itself claims no defect | n/a | NOT-TESTED |
| NPROF-8 (O8) | Profiles 2.2.6 | Equivalence bypasses the range restriction | ALREADY AUDITED (PROF-3) | see earlier audit | none |
| NPROF-9 (O9) | Profiles 4.3 Table 5 prp-ap | "built-in annotation property of OWL 2 RL" is never defined | CONFIRMED-NARROW (reference to an undefined set; the nine of Structural Spec. 5.5 are the only candidates) | Not in errata | DIVERGENT-CONSTRUCTED (owlrl derives the nine, reasonable derives none) |
| NPROF-10 (O10) | Profiles 4.3 Table 8 dt-not-type | Ill-typed literal has no data value, so the side condition is undefined | CONFIRMED-NARROW (ill-typed literals are excluded from OWL 2 DL by Structural Spec. 5.7; only arbitrary graphs are affected) | Not in errata | DIVERGENT-CONSTRUCTED (owlrl reports an error, reasonable is silent) |
| NPROF-11 (O11) | Profiles 4.3 Table 3, prp-spo2 | Cyclic rdf:rest lists match LIST for every n | REFUTED: the rules are well defined; no text is wrong, the note itself says so | n/a | NO-EFFECT on the spec; owlrl (via rdflib) raises ValueError on a cyclic list |
| NPROF-12 (O12) | Profiles 4.3 proof sketch | "Tables 3-8" should be "Tables 4-9" | CONFIRMED-NARROW (typo) | Not in errata | none |
| NPROF-13 (O13) | Profiles 4.3 PR1 | Header triple of RDF(O2) not derivable | ALREADY AUDITED (rejected candidate in the earlier audit, "PR1 and the ontology header triple") | | none |
| NPROF-14 (O14) | Profiles 4.3 PR1 | No rule for owl:onDataRange | ALREADY AUDITED (PROF-1) | | none |
| NPROF-15 (O15) | Profiles Appendix 6 | Declaration, Entity, annotations, Ontology "never defined" | REFUTED: Structural Spec. 13.1 defines them (quoted below); residue about anonymous individuals in annotations is an ambiguity with a clear reading | | FOLLOWS-TEXT (all OWL API versions accept anonymous individuals as annotation subject and value in EL and QL) |
| NPROF-16 (O16) | Profiles 4.2.1 | topObjectProperty etc. excluded only in prose | CONFIRMED-NARROW (prose restriction not expressible in the grammar; intended reading clear) | Not in errata | UNIFORM-REPAIR: no OWL API version (5 tested) and no RL engine enforces it; the exclusion is justified (see below) |
| NPROF-17 (O17) | Profiles 4.3 PR1 / prp-key | Blank nodes identified with named individuals | ALREADY AUDITED (PROF-2) | | none |

## Details

### NPROF-4 (O4): IrreflexiveObjectProperty in QL: prose says yes, grammar says no

- Source observation: `audit/semweb/coverage/owl-profiles.md`, observation O4.
- Spec text:
  - Section 3.1 (normative): "irreflexive properties (IrreflexiveObjectProperty)" in the list headed by the supported axioms of OWL 2 QL (saved text line 437), between "reflexive properties (ReflexiveObjectProperty)" and "asymmetric properties (AsymmetricObjectProperty)".
  - Section 3.2.5: "ObjectPropertyAxiom := SubObjectPropertyOf | EquivalentObjectProperties | DisjointObjectProperties | InverseObjectProperties | ObjectPropertyDomain | ObjectPropertyRange | ReflexiveObjectProperty | SymmetricObjectProperty | AsymmetricObjectProperty". The Appendix 6.2 production is the same.
  - Section 3.1 also lists the unsupported constructs; IrreflexiveObjectProperty is not among them (those are functional and transitive properties, per 3.2.5 "OWL 2 QL disallows the use of functional and transitive object properties", and others). (https://www.w3.org/TR/owl2-profiles/)
- Review: Only Sections 7 and 9.2 of the document are informative; 3.1 and 3.2 are normative profile definitions. The two statements cannot both hold: an ontology consisting of one IrreflexiveObjectProperty axiom is in QL by 3.1 and outside QL by the grammar. The first edition (https://www.w3.org/TR/2009/REC-owl2-profiles-20091027/) and the 2012 proposed edition (https://www.w3.org/TR/2012/PER-owl2-profiles-20121018/) have the same two passages, so the second edition's "typographical corrections" did not touch it. The errata page (saved copy, no Profiles entry) is silent. The likely intent is that the grammar is the incomplete part (the prose names the axiom twice in the QL feature lists, the grammar nowhere), and the OWL API maintainer read it that way; I did not check the DL-Lite literature for rewritability with irreflexive properties, so the document alone does not settle which side is meant. Verdict: CONFIRMED-NORMATIVE (two conformant readings give different results on a concrete input; checkers disagree).
- Lean: `ql_irreflexive_divergence` and `qlAxiomG true` express the two readings as a flag on the grammar membership test. Faithful, though it only shows the two readings differ; the flag is the modelling choice.
- Prior knowledge: KNOWN. OWL API issue 435 "OWL 2 profile validation might have mistakes" (https://github.com/owlcs/owlapi/issues/435): the reporter asks about it on 23 Aug 2015, the maintainer (Ignazio Palmisano) writes the specification allows reflexive and irreflexive, that the missing listing "might be a typo", and reports "QL irreflexive fixed" on 24 Aug 2015; the issue was closed on 31 Dec 2016 with the label "Specs issue". Simon Spero's message to public-owl-comments (https://lists.w3.org/Archives/Public/public-owl-dev/2015JulSep/0032.html) points to the same mismatch in the QL grammar and Appendix 6.2 and asks whether it is accidental; Palmisano's reply (https://lists.w3.org/Archives/Public/public-owl-dev/2015JulSep/0033.html) says he decided in favour of not flagging irreflexive properties. I found no reply from the working group, no erratum and no change in the Recommendation.
- Minimal input: `semweb_ext/newdefects/owl-profiles/inputs/ql-irreflexive.ofn` (one declaration and `IrreflexiveObjectProperty(:p)`), controls `ql-reflexive.ofn`, `ql-asymmetric.ofn`, `ql-functional-control.ofn` (must be rejected), `ql-irreflexive-inverse.ofn`.
- Implementations (raw: `out/o4-owlapi-ql.txt`, `out/o4-robot-ql.txt`):

| Tool | Version | irreflexive in QL |
|---|---|---|
| OWL API OWL2QLProfile | 3.5.7 | rejected ("IrrefexiveObjectProperty axioms are not allowed in profile") |
| OWL API | 4.0.2 | rejected ("Axiom type not allowed in profile") |
| OWL API | 4.5.29 | accepted |
| OWL API | 5.1.20 | accepted |
| OWL API | 5.5.1 | accepted |
| ROBOT validate-profile | 1.9.11 | accepted ("in profile") |
| Ontop (QL translator, read from the bytecode of `OWLAPITranslatorOWL2QL`, not run) | 5.5.0 | has a case for OWLIrreflexiveObjectPropertyAxiom (calls `addIrreflexiveObjectPropertyAxiom`), no "does not belong to OWL 2 QL" branch |

  In all versions the control (reflexive, asymmetric accepted; functional rejected) behaves the same, so the difference is only the irreflexive case. The change between 4.0.2 and 4.5.29 matches the 2015 fix released in 4.1.0 (per the issue); I did not test the versions in between.
- Field evidence: the issue and the list thread above (a user and a maintainer both hit the mismatch). Ontologies in the wild: I scanned the 46 of the 51 local BioPortal ontologies (corpus of an earlier project) that contain an IrreflexiveObjectProperty axiom and are under 2.5 MB, with OWL API 4.5.29 (`out/wild-ql-owlapi-4.5.29.raw`). None of them is in QL even when irreflexive axioms are accepted (every one has other violations, 11 to 2083 each), so no published ontology in this corpus changes QL status because of this mismatch. Only AHSO and TEDDY get violations that mention irreflexive axioms in 4.5.29, and those are a different rule ("Use of non-simple property in irreflexive property axiom", the global restriction). I did not find a published ontology that declares itself QL and uses irreflexive properties; the search was only the local corpus.
- Impact class: WRONG-OR-DIVERGENT-REAL (user-visible version difference and user reports in the OWL API tracker; no real ontology found where it changes the outcome). Whoever validates an OWL 2 QL ontology with irreflexive properties (for example before loading it into a QL system such as Ontop) gets "not QL" from OWL API up to 4.0.2 and "QL" from newer OWL API and ROBOT.

### NPROF-15 (O15): "Appendix 6 never defines Declaration, annotations, Ontology"

- Source observation: coverage file, O15.
- Spec text: Profiles 6.1: "The grammar of OWL 2 EL consists of the general definitions from Section 13.1 of the OWL 2 Specification [OWL 2 Specification], as well as the following productions." Structural Specification 13.1 "General Definitions" (https://www.w3.org/TR/owl2-syntax/#General_Definitions) contains, in the saved text (lines 5222-5310): `Ontology := 'Ontology' '(' [ ontologyIRI [ versionIRI ] ] directlyImportsDocuments ontologyAnnotations axioms ')'`, `Declaration := 'Declaration' '(' axiomAnnotations Entity ')'`, `Entity := ...`, `AnnotationSubject := IRI | AnonymousIndividual`, `AnnotationValue := AnonymousIndividual | IRI | Literal`, `axiomAnnotations := { Annotation }`, `Annotation`, `AnnotationAxiom := ...`.
- Review: The claim that 13.1 "only has the lexical definitions" is wrong: Section 13.1 is titled "General Definitions" and holds exactly the productions the appendix uses without redefining. Appendix 6 therefore is complete. Refuted. Residue: the profile text (2.2.1, 3.2.1) says EL and QL "do not support anonymous individuals", while `AnnotationSubject` and `AnnotationValue` (imported unchanged) allow them. The sentence is in the section that redefines `Individual := NamedIndividual`, so the clear reading is "as individuals in logical axioms"; at most CONFIRMED-NARROW ambiguity.
- Lean: `isNamed` is used in logical axioms; annotation subjects and values keep `AnonymousIndividual`. Faithful to the reading above.
- Prior knowledge: none found.
- Minimal input: `elql-annot-anon-value.ofn`, `elql-annot-anon-subject.ofn`, control `elql-classassert-anon.ofn`.
- Implementations (`out/o15-o3-owlapi-elql.txt`): all five OWL API versions accept the annotation cases in EL and QL and reject the class assertion with an anonymous individual ("Use of anonymous individual").
- Impact class: FOLLOWS-TEXT (for the residue).

### NPROF-3 (O3): datatype restrictions only in prose

- Source: O3. Spec text: 2.2.1 "The following datatypes ... MUST NOT be used"; the appendix productions `Datatype := IRI` and `typedLiteral` are unrestricted.
- Review: the sentence is normative and clear for data ranges, datatype definitions and literals in logical axioms. Whether it covers literals in annotations is not said. CONFIRMED-NARROW.
- Implementations (same files as above, `elql-annot-forbidden-datatype.ofn`, control `elql-dataassert-forbidden-datatype.ofn`): five OWL API versions accept `AnnotationAssertion(rdfs:comment :a "1.5"^^xsd:double)` as EL and as QL and reject the same literal in a DataPropertyAssertion ("Use of data range not in profile: xsd:double"). So practice reads the restriction as not applying to annotations. Impact: FOLLOWS-TEXT / uniform.

### NPROF-9 (O9): prp-ap and "built-in annotation property of OWL 2 RL"

- Spec text: Table 5, prp-ap: "T(ap, rdf:type, owl:AnnotationProperty) for each built-in annotation property of OWL 2 RL". The Profiles document has no list. Structural Specification 5.5 lists nine built-in annotation properties (rdfs:label, rdfs:comment, rdfs:seeAlso, rdfs:isDefinedBy, owl:deprecated, owl:versionInfo, owl:priorVersion, owl:backwardCompatibleWith, owl:incompatibleWith); these are the only candidates in the OWL 2 documents.
- Review: underspecified reference with one natural reading. CONFIRMED-NARROW. Lean: `builtinAnnotationProperties` takes the nine; faithful to that reading.
- Implementations (`py/rl.py o9`, `out/rl-python.txt`): owlrl 7.6.2 types exactly those nine as owl:AnnotationProperty; reasonable 0.4.4 derives no AnnotationProperty typing at all (it does not implement prp-ap). The second difference is a missing rule, not a consequence of the unclear wording; the wording is only "followed" by owlrl.
- Impact class: DIVERGENT-CONSTRUCTED, weak (the difference is not caused by the text).

### NPROF-10 (O10): dt-not-type and ill-typed literals

- Spec text: "T(lt, rdf:type, dt) | false | for each literal lt and each datatype dt supported in OWL 2 RL such that the data value of lt is not contained in the value space of dt" (Table 8).
- Review: for a literal whose lexical form is not in the lexical space there is no data value, so the side condition is not defined. Structural Specification 5.7 says "The lexical form of each literal occurring in an OWL 2 DL ontology MUST belong to the lexical space of the literal's datatype", so inside RL ontologies the case cannot arise; it matters only for arbitrary RDF graphs, to which the Profiles document says the rules can be applied. CONFIRMED-NARROW. Lean: the rule fires for ill-typed literals (a modelling choice that `engine_datatypes` exercises with a toy map).
- Minimal input: `inputs/o10-illtyped.ttl` (`"abc"^^xsd:integer`, `"notadate"^^xsd:dateTime`), control `o10-welltyped.ttl`.
- Implementations (`out/o10-owlrl.txt`, `out/rl-python.txt`): owlrl 7.6.2 adds an error message triple for each ill-typed literal ("Lexical value of the literal 'abc' does not match its datatype") and also types the literal with its datatype and with the supertypes (e.g. xsd:decimal for the integer), which dt-type2 would not do under the literal reading; reasonable 0.4.4 reports nothing and derives nothing for the literals.
- Impact class: DIVERGENT-CONSTRUCTED. Affects RL engines run on arbitrary graphs with malformed literals. No user report found.

### NPROF-16 (O16): topObjectProperty etc. excluded only in prose

- Spec text: 4.2.1 "OWL 2 RL does not support the predefined object and data properties owl:topObjectProperty, owl:bottomObjectProperty, owl:topDataProperty, owl:bottomDataProperty" (saved text line 654). The RL grammar `ObjectProperty := IRI` cannot express it.
- Review: normative prose, clear intent; the grammar alone would accept them. CONFIRMED-NARROW.
- Implementations: `rl16-*.ofn` (top as superproperty, bottom as subproperty, top data property, inverse of top, plain control): all five OWL API versions report all five files as in RL (`out/o16-owlapi-rl.txt`), so none of them enforces the prose. The exclusion is justified: for `SubObjectPropertyOf(owl:topObjectProperty :q)` with two named individuals, the Direct Semantics entails `:q(:a, :b)`, and neither owlrl 7.6.2 nor reasonable 0.4.4 derives it (`inputs/o16-top.ttl`, `out/o16-rl-engines.txt`). So a checker that accepts such ontologies as RL promises completeness that RL engines do not give.
- Impact class: UNIFORM-REPAIR in the sense that all tested checkers deviate in the same way from the text; the deviation is not a repair. Affects users who rely on the RL profile check to guarantee completeness of a rule engine.

### Typos and editorial slips (one line each)

- NPROF-1 (O1): `superComplementOf` in 6.3 (line 2034), should be `superObjectComplementOf`; same typo in the 2009 first edition; CONFIRMED-NARROW; not in errata.
- NPROF-2 (O2): missing "|" before TransitiveObjectProperty in 4.2.5 and 6.3 and trailing "|" after `superDataMaxCardinality` in 6.3; CONFIRMED-NARROW; OWL API accepts TransitiveObjectProperty in RL in all five versions (`inputs/rl-transitive.ofn`, `out/o2-owlapi-rl.txt`). Side result: OWL API 3.5.7 and 4.0.2 also accept ReflexiveObjectProperty as RL (the spec excludes it), fixed in 4.5.29 (Spero 2015, link above).
- NPROF-5 (O5): QL 3.2.3 "same as structural" (n-ary) vs 6.2 unary DataSomeValuesFrom; the n-ary form in the structural grammar is only legal with n >= 1 properties and a data range of arity n; with unary ranges both coincide; CONFIRMED-NARROW.
- NPROF-6 (O6): 2.2.5 "class object property expressions" garbled; CONFIRMED-NARROW (typo).
- NPROF-12 (O12): proof sketch says "Tables 3-8", rules are in Tables 4-9; CONFIRMED-NARROW (typo).
- NPROF-7 (O7), NPROF-11 (O11): the observations themselves state no defect. For O11, owlrl 7.6.2 stops with "ValueError: List contains a recursive rdf:rest reference" on a cyclic chain list (raised inside rdflib; `out/rl-python.txt`), reasonable derives no chain at all even for the normal list (`o11-normal-chain.ttl`: no q-edges). Neither is a specification issue.
- NPROF-8, 13, 14, 17: ALREADY AUDITED (PROF-3, rejected candidate on the header triple, PROF-1, PROF-2). Not re-run.

## Tools and versions

- OWL API owlapi-distribution 3.5.7, 4.0.2, 4.5.29, 5.1.20, 5.5.1 (Maven Central, dependencies through Maven 3.9.9 `dependency:copy-dependencies`, slf4j-nop 1.7.36), JDK 21.0.11, `-Xmx2g`.
- ROBOT 1.9.11 (`validate-profile --profile QL`).
- owlrl 7.6.2, rdflib 7.6.0, reasonable 0.4.4 (Python 3.12 venv of the earlier audit, `python -I`).
- Ontop 5.5.0 (CLI zip, inspected with `javap`, not run).
- Commands and inputs: `semweb_ext/newdefects/owl-profiles/README.txt`.

## Not done

- Ontop was not run on an ontology (it needs a mapping and a database); the QL translator was read from bytecode only. No tool was found that checks the QL profile besides OWL API and ROBOT.
- The OWL API versions between 4.0.2 and 4.5.29 were not tested, so the exact release of the change is taken from the issue.
- No Jena rule reasoner was run (its OWL rule sets are not the RL rules; no prp-ap/dt-not-type behaviour to compare). Konclude, owlready2, HermiT do not check profiles.
- Ontologies that declare themselves OWL 2 QL and use irreflexive properties: only the local BioPortal corpus was scanned (46 of 51 files with such axioms; 5 files over 2.5 MB skipped, OWL API 4.5.29 only, not repeated with 4.0.2); none identified.
- The Lean theorems were read, not recompiled.
