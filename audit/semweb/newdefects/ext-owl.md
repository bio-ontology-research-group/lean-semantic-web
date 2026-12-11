# OWL 2 (Structural Specification, Datatypes, Direct Semantics, Mapping to RDF, RDF-Based Semantics, Profiles): audit of the observations added by the December 2026 extension

## Summary

Scope: the observations added or materially rewritten between commits `4147eed` and `ebb49b9` in
the six OLD coverage files `owl-structural.md`, `owl-datatypes.md`, `owl-direct-semantics.md`,
`owl-mapping-rdf.md`, `owl-rdf-based.md`, `owl-profiles.md`, plus the one earlier finding whose
claim was strengthened (NORDF-17). 16 items from the coverage files (XOWL-1 to XOWL-16) and one
auditor's finding met while checking them (XOWL-17). `owl-direct-semantics.md` added no new
observation; its only new claim (Lean statements for Observation 9) is XOWL-9.

- Verdicts (17): CONFIRMED-NORMATIVE 0; CONFIRMED-NARROW 11 (XOWL-2, 4, 5, 8, 10, 11, 12, 14, 15,
  16, 17); KNOWN 0; ALREADY AUDITED 3 (XOWL-1, 9, 13); REFUTED 3 (XOWL-3, 6, 7).
- Impact classes: WRONG-OR-DIVERGENT-REAL 2 (XOWL-15, 16); DIVERGENT-CONSTRUCTED 4 (XOWL-2, 11, 12,
  13); UNIFORM-REPAIR 1 (XOWL-17); NO-EFFECT 1 (XOWL-8); NOT-TESTED 1 (XOWL-4); n/a 8 (editorial,
  refuted or already audited).
- Results that matter:
  1. Two approved W3C OWL 2 test cases carry profile tags that the Profiles text contradicts
     (XOWL-15, XOWL-16). New-Feature-ReflexiveProperty-001 is tagged RL although Profiles 4.1 and
     the RL grammar exclude ReflexiveObjectProperty; "Plus and Minus Zero are Distinct" is tagged EL
     although Profiles 2.2.1 says xsd:float "MUST NOT be used in OWL 2 EL". Tools that trust the tags
     fail the tests: owlrl 7.6.2 does not derive the conclusion of the RL-tagged positive entailment
     test, ELK 0.6.0 calls the EL-tagged inconsistency test consistent, and two RL engines on GitHub
     (sparq, purrdf) document special handling for the reflexive test. OWL API's RL checker changed
     its answer on this very test between 4.0.2 and 4.5.29.
  2. The NN_INT question (XOWL-11) is wider than the translator says: besides the disputed
     xsd:double case, OWL API 4.5.29/5.5.1 and py-horned-owl 3.0.0 reject cardinalities whose value
     is plainly a nonnegative integer under either reading ("1.0"^^xsd:decimal, "2/2"^^owl:rational),
     while owlready2 0.51 accepts even "1.5"^^xsd:decimal. This corrects the earlier NORDF-24 result
     that "every tool matches by value".
  3. The `<#comment>` example of Syntax 2.2 (XOWL-2) is not an absolute IRI; on exactly that input
     five parsers give four behaviours, and OWL API 4.5.29 silently rewrites it to an absolute IRI
     built from the default prefix. Related (XOWL-17): the `langtag` production that Syntax 2.3 names
     excludes BCP 47 private-use and grandfathered tags (`x-whatever`, `i-enochian`); every tool
     tested accepts them, and the translator's own Lean proves the exclusion without flagging it.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| XOWL-1 (Struct. Obs. 15, extended) | Syntax, UML Figure 21 | Figure 21 also labels the literal attribute "lexicalValue" | ALREADY AUDITED (NOWL-15; the extension only adds a second figure, confirmed) | not in errata | n/a (editorial) |
| XOWL-2 (Struct. Obs. 17) | Syntax 2.2 vs 2.4, 13 | `<#comment>` "should be recognized as a full IRI", but `#comment` is relative, not an RFC 3987 IRI | CONFIRMED-NARROW (example contradicts the grammar; its point, # inside <...> is not a comment, stands) | not in errata; no report found | DIVERGENT-CONSTRUCTED: OWL API 4.5.29 rewrites to `http://example.org/#comment`, OWL API 5.1.9/5.5.1 keep it and flag non-DL, horned-owl rejects, funowl and Konclude keep it |
| XOWL-3 (Struct. Obs. 18) | Syntax 2.3 | `langtag` production accepts `ar-a-aaa-b-bbb-a-ccc` (repeated singleton), not well-formed per RFC 4646 2.2.9 | REFUTED (the text deliberately names the production; no other statement conflicts) | not in errata | n/a (OWL API 4.5.29/5.1.9/5.5.1 and horned-owl accept the tag, as the text says) |
| XOWL-4 (Struct. Obs. 19) | Syntax 3.1, 3.2, 3.3 | A version IRI equal to the ontology IRI makes the SHOULD conventions of 3.3 conflict when a new version is published | CONFIRMED-NARROW (SHOULD-level publishing conventions; 3.3 itself says each version gets "a different version IRI") | not in errata | NOT-TESTED (publishing behaviour, no tool decides it) |
| XOWL-5 (Struct. Obs. 20) | Syntax, Figures 9, 11 | Cardinality typed `UnlimitedNatural` in UML (admits `*`), `nonNegativeInteger` in the grammar | CONFIRMED-NARROW (editorial; UML has no plain natural-number type) | not in errata | n/a |
| XOWL-6 (Datatypes Obs. 15) | XSD 1.1 4.3.6 via Syntax 4.3 | whiteSpace "constrains the value space" vs "no Validation Rules" | REFUTED (XSD's own text, "Constraining a value space according to the white space normalization rules", and the token/normalizedString definitions settle it) | n/a | n/a (OWL API and horned-owl refuse to load the facet; Konclude ignores it) |
| XOWL-7 (Datatypes Obs. 16) | rdf:PlainLiteral 3, Table 1 | Facet named "xs:assertion", XSD component is "assertions" | REFUTED (xs:assertion is XSD's element name, the form used for all facet IRIs; the change log records the deliberate correction) | rdf:PlainLiteral change log | n/a |
| XOWL-8 (Datatypes Obs. 17) | Syntax 4.1-4.7, Direct Semantics 2.2.2 | XSD set-valued facets (enumeration, pattern, assertions) vs OWL's one value per facet pair; the mapping is not stated | CONFIRMED-NARROW (gap for the non-normative facets, clear intended reading "one-element set"; for pattern the Direct Semantics intersection is explicit) | not in errata | NO-EFFECT: OWL API and horned-owl cannot load enumeration; HermiT and Openllet intersect two patterns as OWL says |
| XOWL-9 (DS Obs. 9, new Lean) | Direct Semantics 2.5 | Anonymous individual in a Boolean conjunctive query is not an answer; three new theorems | ALREADY AUDITED (NOWL-39); the new theorems state it faithfully | see NOWL-39 | n/a |
| XOWL-10 (Mapping Obs. 16) | Mapping 3.2.5, note before Table 18 | Note says `x rdf:type owl:Class` triples are removed "as specified in Section 3.1.2"; 3.1.2 says they are not removed (Table 16 removes them) | CONFIRMED-NARROW (wrong cross-reference in an informative note; conclusion holds) | not in errata | n/a |
| XOWL-11 (Mapping Obs. 17) | Mapping 3 (NN_INT), Syntax 4.2 | Is `"1"^^xsd:double` a literal "whose value is a nonnegative integer"? | CONFIRMED-NARROW (ambiguity confined to float/double) | not in errata; NORDF-24 related | DIVERGENT-CONSTRUCTED: OWL API 4/5 and horned-owl accept only integer lexical forms (reject decimal "1.0" and rational "2/2" too); owlready2 accepts all, even "1.5" |
| XOWL-12 (Mapping Obs. 18) | Mapping 3, list condition | The "two maximal subsets" condition does not reject a list entered from its middle | CONFIRMED-NARROW (condition misses a case its stated purpose covers; "G MUST be empty" still makes the parse fail) | NORDF-13 related | DIVERGENT-CONSTRUCTED: OWL API 4.5.29 empty union, OWL API 5.5.1 exception, horned-owl drops the axiom, owlready2 parses the tail; none reports the failure the text requires |
| XOWL-13 (Mapping Obs. 6 / NORDF-17, strengthened) | Mapping 3, Tables 11, 16 | Under the order-free reading both parses of `InverseObjectProperties(ObjectInverseOf(P) Q)` are allowed and are not structurally equivalent | ALREADY AUDITED (NORDF-17, CONFIRMED-NARROW); the new claim is correct and faithfully proved, but does not raise the verdict | see NORDF-17 | DIVERGENT-CONSTRUCTED (as NORDF-17; not re-run) |
| XOWL-14 (RDF-Based Obs. 12) | RDF-Based 7.3, Balanced condition 4.4 | "rdfs:subClassOf" should be "rdfs:subPropertyOf" (Table 16 annotation property axioms) | CONFIRMED-NARROW (typo in an informative appendix) | not in errata | n/a |
| XOWL-15 (Profiles O18) | W3C test New-Feature-ReflexiveProperty-001 vs Profiles 4.1, 4.2.5 | Approved test tagged `test:profile RL`, premise is `ReflexiveObjectProperty` | CONFIRMED-NARROW (test metadata contradicts normative text; the text is clear) | OWL API issue 435 (2015) on reflexive in RL; sparq and purrdf conformance notes | WRONG-OR-DIVERGENT-REAL: OWL API 3.5.7/4.0.2 say RL, 4.5.29/5.1.20/5.5.1 say not RL; owlrl 7.6.2 fails the RL-tagged entailment |
| XOWL-16 (Profiles O19) | W3C test "Plus and Minus Zero are Distinct" vs Profiles 2.2.1 | Approved test tagged `test:profile EL`, premise uses xsd:float | CONFIRMED-NARROW (test metadata contradicts normative text) | none found; a GitHub repository copies the test into its EL set | WRONG-OR-DIVERGENT-REAL: all five OWL API versions say not EL; ELK 0.6.0 calls the EL-tagged inconsistency test consistent |
| XOWL-17 (auditor, from Struct. Obs. 18 and its Lean) | Syntax 2.3, RFC 4646 2.1 | `langtag` excludes private-use (`x-whatever`) and grandfathered (`i-enochian`) tags, which BCP 47's `Language-Tag` includes | CONFIRMED-NARROW (literal reading clear but probably unintended) | not in errata; no report found | UNIFORM-REPAIR: OWL API 4.5.29/5.1.9 and horned-owl accept `x-private` and `i-klingon` |

## Details

### XOWL-1: "lexicalValue" also in Figure 21

- Source observation: `owl-structural.md`, Observation 15 (completion-pass extension).
- Spec text: Figure 21 (`fig/A_abox3.png`, Syntax 9.6) shows class Literal with attribute
  "lexicalValue : String"; Section 5.7 says "lexical form". I viewed the saved figure: confirmed.
- Verdict: ALREADY AUDITED (NOWL-15). The extension adds a second figure with the same label;
  editorial, no Part B.

### XOWL-2: `<#comment>` is called a full IRI

- Source observation: `owl-structural.md`, Observation 17.
- Spec text: "In similar vein, character sequence <#comment> should be recognized as a full IRI
  with value #comment (i.e., the occurrence of character # in this example must not be understood
  as a start of a comment)." (Syntax 2.2); "Each IRI MUST be absolute (i.e., not relative)" (2.4);
  "fullIRI := an IRI as defined in [RFC3987], enclosed in a pair of < (U+3C) and > (U+3E)
  characters" (2.4, 13.1). https://www.w3.org/TR/owl2-syntax/ ; the live page has the same text
  (checked 11 Dec 2026).
- Review: RFC 3987 `IRI` requires a scheme; `#comment` matches only `irelative-ref`. So the
  example names as a full IRI something the grammar does not accept. The example's purpose
  (the tokeniser treats `#` inside `<...>` as part of the IRI) is unaffected, and examples are
  illustrative, so CONFIRMED-NARROW rather than normative.
- Lean: `std_tok_iri_hash` (exact tokeniser rejects), `tok_iri_hash` (first version accepts); a
  faithful pair of the two readings.
- Prior knowledge: OWL errata pages (first and second edition) list nothing; no issue found.
- Minimal input: `inputs/s17-relative-iri.ofn` (the example inside a declaration and a SubClassOf),
  `s17-control-absolute.ofn`, `s17-relative-iri-noprefix.ofn` (no default prefix).
- Implementations:

  | Tool | Version | Result on `<#comment>` |
  |---|---|---|
  | OWL API (in ROBOT 1.9.11) | 4.5.29 | parsed as `<http://example.org/#comment>`: resolved against the default prefix `:`; without a default prefix it stays `<#comment>` and OWL2DLProfile reports "IRI is relative" |
  | OWL API | 5.1.9, 5.5.1 | kept as `<#comment>`; OWL2DLProfile: not DL, "UseOfNonAbsoluteIRI" |
  | py-horned-owl | 3.0.0 | rejected: "not a valid absolute IRI (line 3, column 21)" |
  | funowl | 0.2.3 | accepted as `#comment` |
  | Konclude | 0.7.0-1138 | accepted, classified with IRI `#comment` |

  Outputs: `out/s17-s18-owlapi.txt`, `out/s17-s18-owlapi-5.5.1.txt`, `out/s17-s18-python.txt`,
  `out/s17-s18-konclude.txt`, `out/s17-owlapi-noprefix.txt`.
- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. Someone who copies the example into a functional-syntax file gets
  a different class IRI from OWL API 4 than from OWL API 5, and an error from horned-owl.

### XOWL-3: repeated extension singletons in language tags

- Source observation: `owl-structural.md`, Observation 18.
- Spec text: "languageTag := @ (U+40) followed a nonempty sequence of characters matching the
  langtag production from [BCP 47]" (Syntax 2.3); RFC 4646 2.2.9: well-formed processors MUST
  "Check that singleton subtags that identify extensions do not repeat".
- Review: Syntax names a production, not BCP 47 well-formedness. That is a deliberate, clear
  definition of an OWL terminal; no OWL text asks for more. RFC 4646's conformance classes apply
  to processors claiming BCP 47 well-formedness, which OWL does not claim. REFUTED.
- Lean: `rfc4646_invalid` shows the production accepts the tag; faithful.
- Minimal input: `inputs/s18-langtag-repeated-singleton.ofn`, control `s18-control-langtag.ofn`.
- Implementations: OWL API 4.5.29, 5.1.9, 5.5.1 and py-horned-owl 3.0.0 accept
  `"x"@ar-a-aaa-b-bbb-a-ccc`; funowl 0.2.3 rejects both it and the control (it rejects any tag with
  an extension subtag, so says nothing here). Outputs as for XOWL-2.
- Impact: n/a (refuted; tools follow the text).

### XOWL-4: version IRI equal to the ontology IRI

- Source observation: `owl-structural.md`, Observation 19.
- Spec text: "The version IRI MAY be, but need not be, equal to the ontology IRI." (3.1); "the
  ontology documents of the previous versions SHOULD be accessible solely via their respective
  version IRIs. When a new version O in the ontology series is created, the ontology document of O
  SHOULD replace the one accessible via the ontology IRI" (3.3); "each version in the series is
  assigned a different version IRI" (3.3). Live text identical.
- Review: if an earlier version used VI = OI, then after a new version is published the old one
  should be reachable "solely" via OI, which now serves the new one. The conflict is real but
  between SHOULD-level publishing conventions that the document says it cannot enforce ("This
  specification provides no mechanism for enforcing these constraints across the entire Web").
  The sensible reading (a version can use VI = OI only while it is current) is clear.
  CONFIRMED-NARROW.
- Lean: `versioning_conflict`; it shows the two accessibility requirements cannot both hold for
  that series. Faithful to the SHOULDs, which it treats as hard requirements.
- Impact: NOT-TESTED. Publishing conventions; OWL API's IRI mappers resolve whatever is put at an
  IRI and no tool decides this.

### XOWL-5: `cardinality : UnlimitedNatural`

- Source observation: `owl-structural.md`, Observation 20. Figure 9 (`C_objectcardinality.png`)
  viewed: "cardinality : UnlimitedNatural" on all three classes. The grammar uses
  `nonNegativeInteger`. UML 2's primitive types are Boolean, Integer, Real, String and
  UnlimitedNatural, so UnlimitedNatural is the closest one; the value `*` is still admitted by the
  figure and excluded by the text. CONFIRMED-NARROW, editorial; no Part B.

### XOWL-6: whiteSpace "constrains the value space" vs "no Validation Rules"

- Source observation: `owl-datatypes.md`, Observation 15.
- Spec text (XSD 1.1 Part 2, 4.3.6, https://www.w3.org/TR/xmlschema11-2/): "whiteSpace constrains
  the ·value space· of types ·derived· from string such that the various behaviors specified in
  Attribute Value Normalization in [XML] are realized."; "·whiteSpace· provides for: Constraining a
  ·value space· according to the white space normalization rules."; the example is the definition
  of `token` as `normalizedString` restricted by `whiteSpace collapse`.
- Review: "There are no Validation Rules associated with whiteSpace" means there is no check on a
  value; the facet acts through pre-lexical normalisation, which is how it constrains the value
  space (normalizedString's value space is "the set of strings that do not contain the carriage
  return, line feed nor tab characters", 3.4.1). The text gives one answer, the translator's choice.
  The question belongs to XSD, and in OWL whiteSpace is a non-normative facet. REFUTED.
- Minimal input: `inputs/d15-whitespace-collapse.ofn` (value " a" against
  `DatatypeRestriction(xsd:string xsd:whiteSpace "collapse")`), control `d15-control-whitespace-ok.ofn`.
- Implementations: OWL API 4.5.29 and 5.1.9 fail to load ("facet cannot be null": `OWLFacet` has
  no whiteSpace); py-horned-owl 3.0.0 "invalid facet"; Konclude 0.7.0 answers consistent for both
  inputs (facet ignored). `out/d15-d17-*.txt`.
- Impact: n/a.

### XOWL-7: "xs:assertion" vs "assertions"

- Source observation: `owl-datatypes.md`, Observation 16.
- Spec text: rdf:PlainLiteral Table 1 row "xs:assertion"; its change log: "xs:assertions and xs:lang
  were corrected to xs:assertion and xs:language" (https://www.w3.org/TR/rdf-plain-literal/). XSD
  1.1 4.3.13.2: the facet is written with `<assertion>` element items; the schema for schemas
  declares `<xs:element name="assertion" ...>`.
- Review: OWL and rdf:PlainLiteral name every facet by its XSD element name (xsd:minInclusive,
  xsd:pattern, ...). The element is `assertion`, so "xs:assertion" is consistent, and the change log
  shows it was chosen on purpose. REFUTED.

### XOWL-8: set-valued XSD facets vs single-valued OWL facet pairs

- Source observation: `owl-datatypes.md`, Observation 17.
- Spec text: Syntax 4.1: "the definitions of the value space, the lexical space, and the facet
  space are provided by XML Schema"; Direct Semantics Table 4: "(DatatypeRestriction(DT F1 lt1 ...
  Fn ltn))^DT = (DT)^DT ∩ (F1, lt1^LT)^FS ∩ ... ∩ (Fn, ltn^LT)^FS".
- Review: XSD has no "facet space" of pairs; for enumeration, pattern and assertions the facet
  value in XSD is a set, and several patterns in one derivation step are or-ed. OWL never says how
  a single pair maps. For enumeration and assertions (non-normative facets, NOWL-19) the reading
  "one value = one-element set" is the only one that fits OWL's pair model. For pattern
  (normative for the string types), OWL's own semantics intersects the pairs explicitly, so XSD's
  or-ing never applies. A gap with a clear reading: CONFIRMED-NARROW.
- Lean: `xsdExtraMap` (one constraining value = one-element set); faithful to that choice.
- Minimal input: `inputs/d17a-two-enumerations.ofn` (value 3, enumeration 3 and 4; OWL: empty,
  so inconsistent; XSD-set reading: consistent), `d17a-control-one-enumeration.ofn`,
  `d17b-two-patterns.ofn` (value "a", patterns "a" and "b"; OWL: inconsistent),
  `d17b-control-one-pattern.ofn`, `d17b-control-pattern-mismatch.ofn` (pattern "b" only; checks
  whether a reasoner supports patterns at all).
- Implementations:

  | Tool | Version | two enumerations | two patterns | pattern mismatch control |
  |---|---|---|---|---|
  | OWL API (+ any reasoner) | 4.5.29, 5.1.9 | load error, "facet cannot be null" | loads | loads |
  | py-horned-owl | 3.0.0 | "invalid facet" | loads | — |
  | HermiT | 1.4.5.456 (prints 1.4.1.432), 1.4.6 (prints 1.4.1.513) | — | inconsistent | inconsistent |
  | Openllet | 2.6.5 | — | inconsistent | inconsistent |
  | JFact | 4.0.4 (prints 1.2.1) | — | consistent | consistent (ignores pattern) |
  | Konclude | 0.7.0-1138 | consistent (ignores facet) | consistent | consistent (ignores pattern) |

  `out/d15-d17-owlapi5-hermit-openllet.txt`, `out/d15-d17-owlapi4-hermit-jfact-elk.txt`,
  `out/d15-d17-konclude.txt`, `out/d15-d17-konclude-full.txt`, `out/d15-d17-python.txt`.
- Impact: NO-EFFECT. The facets where the gap matters cannot be loaded by OWL API or horned-owl;
  the reasoners that support patterns intersect them, as OWL says. The JFact and Konclude
  answers come from missing pattern support (the control shows it), not from the gap.

### XOWL-9: anonymous individuals in conjunctive queries (new Lean)

- Source observation: `owl-direct-semantics.md`, Observation 9 (completion pass added
  `bcq_anonymous_literal_not_answer`, `bcq_variable_answer`, `Oanon_entails_anon`).
- Review: the theorems state exactly NOWL-39's counterexample: with O = {ClassAssertion(:A _:b)},
  the query A(_:b) fails in a model where ⋅I puts _:b outside A (only ⋅J is constrained), ∃x A(x)
  is an answer, and O entails ClassAssertion(:A _:y) for any y, because entailment uses the
  existential ⋅J of Section 2.4. I read the three statements in `OwlDirectSemantics/Checks.lean`:
  faithful. ALREADY AUDITED (NOWL-39).

### XOWL-10: the note before Table 18 cites the wrong section

- Source observation: `owl-mapping-rdf.md`, Observation 16.
- Spec text: "(Note that the patterns from the table do not contain triples of the form *:x
  rdf:type owl:Class because such triples are removed while parsing the entity declarations, as
  specified in Section 3.1.2.)" (3.2.5); 3.1.2: "the set of declarations Decl(G) is extracted from
  G according to Table 7. The matched triples are not removed from G"; Table 16's first row
  `*:x rdf:type owl:Class` → `Declaration( Class( *:x ) )`, under "each time a triple pattern is
  matched, the matched triples are removed from G" (3.2.5). Live text identical.
- Review: the removal happens in 3.2.5 (Table 16), which runs before Table 18, so the note's
  conclusion holds; only the cross-reference is wrong. CONFIRMED-NARROW, editorial; not in errata.

### XOWL-11: which literals have "a nonnegative integer" as value (NN_INT)

- Source observation: `owl-mapping-rdf.md`, Observation 17.
- Spec text: "The notation NN_INT(n) can be matched to any literal whose value n is a nonnegative
  integer." (Mapping 3); "Although floating-point values are numbers, they are not contained in the
  value space of owl:real. Thus, the value spaces of xsd:double and xsd:float can be understood as
  containing 'fresh copies' of the appropriate subsets of the value space of owl:real." (Syntax 4.2).
- Review: the Mapping does not say whose notion of "value" applies. Under the OWL 2 datatype map
  the integers lie inside owl:real and float/double values are copies outside it, so
  `"1"^^xsd:double` is arguably not an integer; under everyday reading it is. For decimal and
  rational literals ("1.0"^^xsd:decimal, "2/2"^^owl:rational) both readings agree that they match.
  The ambiguity is real but confined to float/double, so CONFIRMED-NARROW.
- Lean: `xsdNNInt`, `nnint_rational_and_others`, `card_by_value`; they model the datatype-map
  reading and exclude float/double. Faithful to that choice.
- Minimal input: `inputs/m17-nnint-values.ttl` (eight max-cardinality restrictions: "1", "1.0",
  "1E0" as xsd:double, "1.0"^^xsd:decimal, "2/2"^^owl:rational, "1"^^xsd:float,
  " 1 "^^xsd:nonNegativeInteger, "1.5"^^xsd:decimal); `m17-nnint-values-no-rational.ttl` for
  owlready2.
- Implementations:

  | Tool | Version | Accepted as max-cardinality 1 |
  |---|---|---|
  | OWL API | 4.5.29 (ROBOT 1.9.11), 5.5.1 | only `" 1 "^^xsd:nonNegativeInteger`; all others become `owlapi/error#ErrorN` classes plus an annotation assertion (decimal 1.0 and rational 2/2 rejected) |
  | py-horned-owl | 3.0.0 | only `" 1 "^^xsd:nonNegativeInteger`; the other seven axioms are dropped silently |
  | owlready2 | 0.51 | everything, as `max(1.0)` and `max(1.5)`; crashes on the owl:rational literal ("Cannot read literal of datatype") |

  `out/m17-owlapi.txt`, `out/m17-horned.txt`, `out/m17-owlready.txt`.
- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. The tools disagree on the float/double case and, more
  importantly, OWL API and horned-owl reject decimal and rational literals that the text admits
  under either reading, and owlready2 accepts a non-integer. NORDF-24 ("every tool matches by
  value") tested only integer lexical forms; this result narrows it.

### XOWL-12: the list condition and a list entered from its middle

- Source observation: `owl-mapping-rdf.md`, Observation 18.
- Spec text: "it MUST NOT be possible to match the list pattern to two maximal subsets of G such
  that some list variable in the first pattern instance is matched to the same node as some
  (possibly different) variable in the second pattern instance. This is necessary in order to
  detect malformed lists such as lists with internal cycles, lists that share tails, and lists that
  cross." (Mapping 3); "At the end of this process, the graph G MUST be empty." (3.2.5).
- Review: with maximal meaning inclusion-maximal (as the earlier audit settled for NORDF-13), a
  list whose head is a middle cell of another list has only one maximal instance, so the condition
  does not fire, although such a list is a list sharing a tail, which the sentence names as the
  target. The parse still fails: whichever list is matched first consumes the shared cells, an
  `owl:unionOf` triple stays in G, and G must be empty. The translator's points (a) and (b) change
  no outcome. A condition that misses part of its stated purpose, with the outcome fixed by another
  rule: CONFIRMED-NARROW.
- Lean: `suffix_differs` (literal check `matchSeqLit` accepts, fast check `matchSeq` rejects);
  faithful.
- Minimal input: `inputs/m18-list-entered-from-middle.ttl` (`A ≡ unionOf(_:c1)`,
  `E ≡ unionOf(_:c2)`, list B, C, D from `_:c1`).
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | OWL API | 4.5.29 | `A ≡ ObjectUnionOf(B C D)`, `E ≡ ObjectUnionOf()` (empty union, not valid OWL 2) |
  | OWL API | 5.5.1 | load fails: NullPointerException "operands cannot be null or empty" |
  | py-horned-owl | 3.0.0 | `A ≡ ObjectUnionOf(B C D)`; E's axiom dropped silently |
  | owlready2 | 0.51 | `A ≡ B ∪ C ∪ D`, `E ≡ C ∪ D` |

  `out/m18-tools.txt`, `out/owlapi-5.5.1-m18.err`.
- Impact: DIVERGENT-CONSTRUCTED. Four behaviours; none reports the failure the text implies. The
  divergence comes from how tools handle shared list cells, not from the gap in the condition.

### XOWL-13: NORDF-17 strengthened

- Source observation: `owl-mapping-rdf.md`, Observation 6 (completion pass:
  `invprops_allows_original`, `invprops_allows_other`, `invprops_results_differ`).
- New claim: under the order-free reading `ParseRel`, both
  `InverseObjectProperties(ObjectInverseOf(p) q)` and `InverseObjectProperties(ObjectInverseOf(q) p)`
  are allowed, they are not structurally equivalent, so "the results MUST be structurally
  equivalent to the ones defined" (Mapping 3) does not single out one result.
- Review: correct. Table 11 matches `_:x owl:inverseOf *:y` with either triple, the text fixes no
  order, and the rest goes to Table 16. I read the three theorems (`OwlMappingRdf/Completion.lean`):
  they state exactly this. This does not raise the verdict. The MUST is still satisfiable (either
  output conforms); the two outputs are logically equivalent; and no conformance test of OWL 2
  Conformance (syntax checkers, entailment and consistency checkers) observes structural form. So
  NORDF-17 stays CONFIRMED-NARROW, and the item is ALREADY AUDITED. Impact as NORDF-17
  (DIVERGENT-CONSTRUCTED, OWL API 4.5.29, 5.5.1 and py-horned-owl differ); not re-run.

### XOWL-14: Balanced condition 4.4 names rdfs:subClassOf

- Source observation: `owl-rdf-based.md`, Observation 12.
- Spec text: "G2 does not contain: ... an annotation property axiom based on "rdfs:subClassOf",
  "rdfs:domain" and "rdfs:range" (see Table 16 in the OWL 2 RDF Mapping)." (7.3, Definition
  Balanced; Appendix 7 is "(Informative)"). Live text identical. Table 16 encodes
  SubAnnotationPropertyOf with rdfs:subPropertyOf.
- Verdict: CONFIRMED-NARROW, typo in an informative appendix; not in errata; no Part B.

### XOWL-15: ReflexiveProperty-001 tagged RL

- Source observation: `owl-profiles.md`, O18.
- Spec text: "OWL 2 RL supports all axioms of OWL 2 apart from disjoint unions of classes
  (DisjointUnion) and reflexive object property axioms (ReflexiveObjectProperty)" (Profiles 4.1,
  live text identical); the RL ObjectPropertyAxiom production (4.2.5, 6.3) has no
  ReflexiveObjectProperty; Conformance 3.2.6: "Each test should have one property assertion for
  each of the profiles". Test export https://www.w3.org/2009/11/owl-test/all.rdf: test
  New-Feature-ReflexiveProperty-001, status Approved, types ProfileIdentificationTest,
  PositiveEntailmentTest, ConsistencyTest, `test:profile` EL, QL and RL; premise
  `ReflexiveObjectProperty( :knows )`, conclusion `ObjectPropertyAssertion( :knows :Peter :Peter )`.
- Review: the Profiles text is unambiguous; the test's RL tag is wrong. Test cases are approved
  by the Working Group but are not normative text (Conformance 1: "This document does not contain
  actual test cases"). CONFIRMED-NARROW (data that contradicts its specification).
- Lean: `testsuite_reflexive_rl_disagreement`; faithful.
- Minimal input: `inputs/o18-ReflexiveProperty-001.ofn` (the functional-syntax premise, copied),
  `inputs/o18-ReflexiveProperty-001-premise.ttl` (the RDF/XML premise in Turtle).
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | OWL API OWL2RLProfile | 3.5.7, 4.0.2 | in RL (agrees with the tag) |
  | OWL API OWL2RLProfile | 4.5.29, 5.1.20, 5.5.1 | not in RL, "Axiom type not allowed in profile [ReflexiveObjectProperty]" (agrees with the text) |
  | OWL API EL/QL | all five | in EL and in QL (agree with tags and text) |
  | owlrl (OWLRL_Extension) | 7.6.2, rdflib 7.6.0 | `ex:Peter ex:knows ex:Peter` not derived, so an RL engine fails the RL-tagged positive entailment test |

  `out/o18-o19-owlapi-profiles.txt`, `out/o18-owlrl.txt`.
- Field evidence: OWL API issue 435 (https://github.com/owlcs/owlapi/issues/435, 2015): a user
  reports that "ReflexiveProperty should not be allowed" in RL but OWL API 4.0.2 accepts it; the
  maintainer fixed it ("Fixed QL and RL as they should have been"; "We had profile verification
  implemented but not run as part of the build"). The issue does not mention the test case.
  sparq-org/sparq, `inference-conformance-report.md`, lists New-Feature-ReflexiveProperty-001 as a
  PERMANENT failure: "the premise's ReflexiveObjectProperty is EXCLUDED from the RL grammar ...
  the export's RL tag notwithstanding" (found with `gh search code`, read-only). Blackcat-Informatics/purrdf,
  `crates/entail/src/entails/reflexivity.rs` and `crates/sparql-conformance/src/owl2_rl.rs`,
  document a dedicated mechanism added to pass this test, noting that Profiles 4.3 has no rule for
  it.
- Impact: WRONG-OR-DIVERGENT-REAL. RL engines that run the RL-tagged tests either fail this one or
  add special handling outside the profile; OWL API's RL checker answered differently before and
  after 2015.

### XOWL-16: "Plus and Minus Zero are Distinct" tagged EL

- Source observation: `owl-profiles.md`, O19.
- Spec text: "the following datatypes MUST NOT be used in OWL 2 EL: xsd:double, xsd:float, ..."
  (Profiles 2.2.1, live text identical); Conformance 2.1: profiles' reduced datatype sets are "a
  syntactic condition that must be met by documents in order to fall within the relevant profile".
  Test export: "Plus and Minus Zero are Distinct", status Approved, InconsistencyTest,
  `test:profile` EL and RL (negative QL); premise two DataPropertyAssertions with
  `"+0.0"^^xsd:float` and `"-0.0"^^xsd:float` and FunctionalDataProperty.
- Review: the EL tag contradicts the text. CONFIRMED-NARROW, as XOWL-15.
- Lean: `testsuite_float_el_disagreement`; faithful.
- Minimal input: `inputs/o19-PlusMinusZeroDistinct.ofn` (premise copied).
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | OWL API OWL2ELProfile | 3.5.7, 4.0.2, 4.5.29, 5.1.20, 5.5.1 | not EL: "Use of data range not in profile: xsd:float" (agrees with the text) |
  | OWL API OWL2RLProfile | all five | RL (agrees with tag and text) |
  | ELK | 0.6.0 (in ROBOT 1.9.11) | consistent (test expects inconsistent) |
  | HermiT | 1.4.5.456, 1.4.6 | inconsistent |
  | JFact | 4.0.4 | inconsistent |
  | Openllet | 2.6.5 | inconsistent |
  | Konclude | 0.7.0-1138 | consistent (see "Not done": a Konclude result outside this observation) |

  `out/o18-o19-owlapi-profiles.txt`, `out/o19-reasoners.txt`.
- Field evidence: aamedina/rdf ships `resources/owl/profile-EL.rdf` containing this test (split of
  the suite by profile tag; found with `gh search code`), so EL tools driven by that file are
  given it as an EL test. No report of the wrong tag found.
- Impact: WRONG-OR-DIVERGENT-REAL. Running the EL-tagged tests with an EL reasoner (ELK) fails this
  one, because of the tag.

### XOWL-17: `langtag` excludes private-use and grandfathered tags (auditor's finding)

- Source observation: none; found while checking `owl-structural.md` Observation 18 and its Lean
  `rfc4646_examples`, which proves `matchLangtag "i-enochian" = false` and
  `matchLangtag "x-whatever" = false` while the coverage row says the tags were "checked on all
  language tags of RFC 4646 Appendix B".
- Spec text: Syntax 2.3 (quoted in XOWL-3); RFC 4646 2.1: "Language-Tag = langtag / privateuse /
  grandfathered"; Appendix B lists "x-whatever (private use using the singleton 'x')" and
  "i-enochian (example of a grandfathered tag)" as valid tags.
- Review: by naming `langtag` rather than `Language-Tag`, OWL's languageTag excludes two classes of
  tags that BCP 47 treats as valid. Nothing in OWL motivates that; RDF's own language tags accept
  them. A literal reading that is clear but probably unintended: CONFIRMED-NARROW.
- Minimal input: `inputs/s18-privateuse-grandfathered.ofn` (`"x"@x-private`, `"y"@i-klingon`).
- Implementations: OWL API 4.5.29 and 5.1.9 accept both and call the ontology OWL 2 DL;
  py-horned-owl 3.0.0 accepts both; funowl 0.2.3 rejects (it rejects other tags too).
  `out/s18-privateuse.txt`.
- Impact: UNIFORM-REPAIR (the tested parsers accept the full `Language-Tag` set).

## Tools and versions

All reused from earlier audits, read-only (paths in `semweb_ext/newdefects/ext-owl/COMMANDS.txt`):
OpenJDK 21 (`-Xmx2g`); OWL API 3.5.7, 4.0.2, 4.5.29, 5.1.20, 5.5.1 (profile checkers, `PC.java` of
the owl-profiles audit); ROBOT 1.9.11 bundling OWL API 4.5.29, HermiT 1.4.5.456 (reports
1.4.1.432), JFact 4.0.4 (reports 1.2.1), ELK 0.6.0; OWL API 5.1.9 with HermiT 1.4.6 (reports
1.4.1.513) and Openllet 2.6.5 (reports 0.0.0); OWL API 5.5.1 with rdf4j 5.1.3 (`OwlProbe.java` of
the owl-rdf audit); Konclude v0.7.0-1138 (static Linux build); py-horned-owl 3.0.0 and funowl 0.2.3
(Python 3.12); owlready2 0.51, owlrl 7.6.2, rdflib 7.6.0. W3C test export
https://www.w3.org/2009/11/owl-test/all.rdf (copy saved by the translator). Live W3C pages
(owl2-syntax, owl2-mapping-to-rdf, owl2-rdf-based-semantics, owl2-profiles) fetched on 11 Dec 2026
and compared on the quoted passages: no differences from the saved copies.

## Not done

- XOWL-4 (versioning conventions) not tested: no tool behaviour decides it.
- XOWL-13 not re-run; the NORDF-17 outputs stand.
- The test suite was not scanned for further profile-tag errors; the translator scanned the 83
  functional-syntax premises for forbidden datatypes and RL-excluded constructs only. A complete
  check would run OWL API 5.5.1's three profile checkers on every premise and compare with every
  positive and negative `test:profile` assertion.
- No mailing-list search (public-owl-comments, public-owl-dev) for the two test-suite tags; the
  OWL errata pages and GitHub code and issue search were checked.
- Side result, not followed up: Konclude 0.7.0-1138 answers "consistent" on the approved
  inconsistency test "Plus and Minus Zero are Distinct" (`out/o19-reasoners.txt`), so it appears to
  identify +0.0 and -0.0 as floats; HermiT, JFact and Openllet answer inconsistent. Worth a separate
  check against Konclude's issue tracker.
- Side result: JFact 4.0.4 and Konclude 0.7.0 ignore `xsd:pattern` (consistent on a value that
  violates the only pattern, `out/d15-d17-*`); not an observation of this scope.
- Process note: my first OWL API 5.5.1 runs used the owl-rdf audit's `run_owlapi.sh`, which appends
  stderr to `$DATA/semweb-audit-scratch/newdefects/owl-rdf/tmp/owlapi.err`; a few stack traces
  (m17, m18) were appended to that scratch log before I switched to a copy
  (`semweb_ext/newdefects/ext-owl/java/run_owlapi.sh`) that writes to stdout. Nothing else outside my
  directories was written.
