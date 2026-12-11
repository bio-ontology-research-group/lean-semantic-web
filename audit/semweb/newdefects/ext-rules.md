# RIF (BLD, Core, PRD, FLD, SWC, DTB) and SWRL, December 2026 extension: audit of translation observations

## Summary

45 observations in scope: every observation added or materially rewritten by the completion pass (commit `ebb49b9` against `4147eed`) in `rif-bld-core.md` (13-19), `rif-prd.md` (O14-O20 and two test-file slips named only in the completion text), `rif-fld-swc.md` (16-22), `rif-dtb.md` (9 and 12, extended; 28-37) and `swrl.md` (17, rewritten; 21-30). Earlier entries NRULE-1 to NRULE-80 are in `rules.md` and are not repeated.

Verdicts: CONFIRMED-NORMATIVE 4, CONFIRMED-NARROW 30, KNOWN 3, ALREADY AUDITED 3, REFUTED 5.
Impact: WRONG-OR-DIVERGENT-REAL 3, DIVERGENT-CONSTRUCTED 3, UNIFORM-REPAIR 2, FOLLOWS-TEXT 7, NOT-TESTED 8, NO-EFFECT 0, n/a 22.

Method for the XML items: the schemas published at http://www.w3.org/2010/rif-schema/{bld,core,prd,fld}/ were fetched and found identical (whitespace and comments normalised) to the appendices of the saved Recommendations, so the published files are the normative schemas. Each instance was validated with three engines: libxml2 2.14.6 (the engine behind xmllint, through lxml 6.2.1; xmllint itself is not installed), Apache Xerces-J 2.12.2 and the JDK 21 built-in validator.

What matters most:
1. **PRD's normative schema is not a valid XML Schema** (XRULE-12; the translator's O18). The `Retract` target violates Unique Particle Attribution. libxml2 refuses to load PRD.xsd at all, so no PRD document can be validated with xmllint-type tools. Xerces and the JDK report the error, carry on, and then reject the two-term form `Retract(o s)`, including the serialisation printed in the PRD document itself (Example 8.9). A user reported the JAXB failure on public-rif-dev in June 2013; there was no reply and no fix.
2. **The BLD/Core schemas reject the WG's own example** (XRULE-3; translator's 15). §4.2 says a Base directive becomes `xml:base` on `<Document>`, but neither schema allows the attribute. All three validators reject Example 8 as printed and as published (`ex8.rif` in the WG's schema directory). They accept it once `xml:base` is removed.
3. **CoreCond.xsd declares a stray element `GROUNDUNITERM`** where the group was meant (XRULE-4; translator's 16). All three validators reject the valid Core fact `p(List(External(func:numeric-add(1 2))))` and accept `<Expr><GROUNDUNITERM>anything</GROUNDUNITERM></Expr>`. The same document is valid under BLD.

Also worth knowing:
- SWC row 3 of the OWL 2 RL embedding table (XRULE-22) became a tautology in the 2010 Recommendation. The Proposed Recommendation had the correct rule; the change-log "fix" added the head atom to the body.
- Two RIF test cases approved by the WG depend on wrong or unspecified values. Builtins_String asserts `substring("foobar" 3) = "bar"` (one-based indexing gives "obar"). Builtins_PlainLiteral uses the range "de-*", which lies outside the domain as written.
- Two DTB observations are refuted. XSD 1.1's floatingPointRound does return INF (its last step checks the bound). The XSD 5.4 decimal bound covers integers.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| XRULE-1 | BLD 4.3.3 / BLDRule.xsd | χ maps Import location to `<Const>` but schema types `location` as xs:anyURI text | KNOWN (first-edition Proposed Erratum 5, "No action"; still in 2nd ed.) | errata page; public-rif-comments 2009Oct/0009 | WRONG-OR-DIVERGENT-REAL (WG test files written that way were invalid in 2009; all 3 validators reject `<Const>`) |
| XRULE-2 | BLD 1, Examples 1/4/5/8 vs DTB 2.2.3 | Base `http://example.com/people#` + `John` is said to give `...people#John`; RFC 3986 gives `http://example.com/John` | CONFIRMED-NARROW (examples contradict normative resolution) | none found | FOLLOWS-TEXT (java.net.URI, Python, node, rdflib all give `http://example.com/John`) |
| XRULE-3 | BLD 4.2, Example 8; BLDRule/CoreRule.xsd | `xml:base` required by §4.2 is not allowed on `Document` by either schema | CONFIRMED-NORMATIVE | none found | WRONG-OR-DIVERGENT-REAL (WG's published `ex8.rif` rejected by libxml2, Xerces, JDK) |
| XRULE-4 | Core 10, CoreCond.xsd | `content-GROUNDEXPR.type` declares element `GROUNDUNITERM`, not the group: ground External in a list is invalid | CONFIRMED-NORMATIVE | none found | FOLLOWS-TEXT (3 validators: valid Core doc rejected, junk accepted) |
| XRULE-5 | BLD 2.4 vs schemas | annotated head conjunction `(* id *) And(p q) :- r` has schema-invalid χ image | CONFIRMED-NARROW (EBNF and schema agree; only §2.4's "every formula" disagrees) | none found | FOLLOWS-TEXT (3 validators reject) |
| XRULE-6 | BLD 4.1 | `rdf:plainLiteral` for rdf:PlainLiteral | CONFIRMED-NARROW typo | none found | n/a |
| XRULE-7 | Core 11 | media-type magic number gives 16 of 27 bytes (`http://www.w3.or`) | CONFIRMED-NARROW editorial | IANA page not reachable (404) | n/a |
| XRULE-8 | PRD 4.2.3/4.2.4 | LTTS final states = no-transition states, but PRS leaves T to the halting test | CONFIRMED-NARROW | none found | n/a |
| XRULE-9 | PRD 12.3 | Herbrand interpretation: "all ground formulas true ⊆ Herbrand base" unsatisfiable (And()) | CONFIRMED-NARROW editorial | none found | n/a |
| XRULE-10 | PRD 5.1.3 | two-argument imports make a document not well formed if read literally | CONFIRMED-NARROW | WG tests: 12 approved RDF_Combination tests list dialect PRD | NOT-TESTED (no PRD consumer) |
| XRULE-11 | PRD 5.1.2/5.1.3 | cyclic/self imports: recursive well-formedness not founded | CONFIRMED-NARROW | none found | NOT-TESTED |
| XRULE-12 | PRD 13, PRD.xsd `Retract` | target content model violates Unique Particle Attribution | KNOWN (public-rif-dev 2013Jun/0000, unanswered, unfixed) | https://lists.w3.org/Archives/Public/public-rif-dev/2013Jun/0000.html | WRONG-OR-DIVERGENT-REAL (libxml2 cannot load PRD.xsd; Xerces/JDK reject Example 8.9's `Retract(o s)`; JAXB failure reported) |
| XRULE-13 | PRD 9 EBNF | unbalanced `(` in UNITERM; `Priority ::= Const` vs integer | CONFIRMED-NARROW typo (informative) | same slip as NRULE-4 | n/a |
| XRULE-14 | PRD Example 7.1 | missing `External`, frame pattern shown as `<Member>`, `<then><And>` not closed | CONFIRMED-NARROW (example) | none found | n/a |
| XRULE-15 | PRD test files AssertRetract, AssertRetract2 | presentation syntax "unkown"/ex:john vs XML; missing `]` | CONFIRMED-NARROW (test PS typos; normative XML correct) | none found | n/a |
| XRULE-16 | FLD 2.10 vs Example 1 | argument names as constants, extra `)`, `avg`/`Avg` | CONFIRMED-NARROW (examples) | none found | n/a |
| XRULE-17 | FLD 4.2.1 | variable row prints `<Name>` for `<Var>`; "χbld" for χfld | CONFIRMED-NARROW typo | none found | n/a |
| XRULE-18 | FLD 4.2.2 vs FLDSkyline.xsd | table: `<directive><Import>`, `<Module><internal>`; schema: `DIRECTIVE-IMPORT`/`DIRECTIVE-MODULE` wrappers, no `internal` | CONFIRMED-NORMATIVE | none found | FOLLOWS-TEXT (3 validators reject the table form) |
| XRULE-19 | FLD 4.2.1 vs FLDBaseline.xsd | aggregate with m = 0 grouping variables needs ≥2 `declare`; `List()` gives empty `items` | CONFIRMED-NORMATIVE (aggregate); list part narrow | none found | FOLLOWS-TEXT (3 validators reject both) |
| XRULE-20 | FLD 4 Example 5 | xml:base not declared; stray text; no RIF namespace; annotation ids | CONFIRMED-NARROW (example; the "malformed start tag" claim is corrected: it is well-formed XML) | published Hamlet.rif is a corrected copy | DIVERGENT-CONSTRUCTED (Xerces-J 2.12.2 reports VALID, libxml2 and JDK INVALID: a Xerces quirk) |
| XRULE-21 | SWC 9.2.2.1 trN table | rows 3, 10, 15, 29, 32/34, 2 misprinted | CONFIRMED-NARROW (informative appendix) | none found | NOT-TESTED (no implementation of the embedding) |
| XRULE-22 | SWC 9.2.2.2 trO table | row 3 tautological, row 3a free `?yn`; regression introduced in the 2010 REC | CONFIRMED-NARROW (informative appendix) | PR 2010-05-11 had the correct row 3 | NOT-TESTED |
| XRULE-23 | DTB 4.5.1/4.8 (obs. 9, extended) | only a correction of the translation's remembered bounds | ALREADY AUDITED (NRULE-49) | | n/a |
| XRULE-24 | DTB 4.10.2.1 (obs. 12, new claim) | approved test Builtins_PlainLiteral uses range "de-*", outside the domain as written | CONFIRMED-NARROW (base claim NRULE-52) | none found | NOT-TESTED (no RIF engine) |
| XRULE-25 | DTB 2.2.1 | "absolute IRIs as in RFC 3987" excludes fragments, yet RIF's own IRIs have them | CONFIRMED-NARROW | none found | n/a |
| XRULE-26 | DTB 2.2.2 | UNICODESTRING: raw line breaks and unknown escapes unspecified | CONFIRMED-NARROW | none found | n/a |
| XRULE-27 | DTB 4.8.1.35-44 | date/time-valued functions cite the bound "for durations" | CONFIRMED-NARROW (copy slip) | none found | n/a |
| XRULE-28 | DTB 4.4.1 xs:integer | XSD 5.4 has no integer bound | REFUTED (the decimal bound covers integer values) | | n/a |
| XRULE-29 | DTB 4.4.1 date casts | XSD 5.4 year/millisecond bounds restrict casts | REFUTED (consequence of an explicit design; translation correction) | | n/a |
| XRULE-30 | DTB 4.10.1.1/4.10.2.1 | "valid" BCP 47 tags (registry) vs RDF-PLAINLITERAL's well-formed tags | CONFIRMED-NARROW | none found | n/a |
| XRULE-31 | DTB 4.8.1.22-24 | subtract-dateTimes/dates/times lack the conformance clause | CONFIRMED-NARROW (harmless asymmetry) | none found | n/a |
| XRULE-32 | DTB 4.8.1.27-33 | duration × xs:double exactness | REFUTED (a modelling choice, not a defect claim) | | n/a |
| XRULE-33 | XSD 1.1 floatingPointRound | near 2^1024 rounds out of the value space | REFUTED (the algorithm's last step returns ±INF) | | n/a |
| XRULE-34 | DTB 4.7.1.4, test Builtins_String | approved test expects `substring("foobar" 3) = "bar"`; one-based gives "obar" | CONFIRMED-NARROW (defect of the test, not of DTB) | none found | NOT-TESTED (no RIF engine) |
| XRULE-35 | SWRL 8.1 (obs. 17, rewritten) | `equal` by value | ALREADY AUDITED (NRULE-77) | | n/a |
| XRULE-36 | SWRL 8.5 / F&O WD 2004 10.7.1.1 | draft example says −1 month where the definition gives +1 | CONFIRMED-NARROW (cited draft; a second slip found: 10.7.3.1 "10 months" should be 11) | functions withdrawn from later F&O | FOLLOWS-TEXT (SWRLAPI returns P1M; Openllet has no built-in) |
| XRULE-37 | SWRL 8.5 `dateTime`, `date`, `time` | type of the timezone argument unstated | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED (SWRLAPI vs Openllet) |
| XRULE-38 | SWRL 8.5 `divide*Durations` | divisor type vs "remainder" wording | ALREADY AUDITED (NRULE-76) | | n/a |
| XRULE-39 | F&O WD 2004 10.7.4.1 | example "336 days" should be 336 days 19 hours | KNOWN (corrected in F&O 1.0 REC 10.8.2.1) | https://www.w3.org/TR/xpath-functions/ | NOT-TESTED (neither tool implements it) |
| XRULE-40 | SWRL 8 / XSD 1.0 vs 1.1 | year 0000 invalid in XSD 1.0, valid in 1.1 | CONFIRMED-NARROW | known XSD 1.0/1.1 difference | FOLLOWS-TEXT (Openllet rejects 0000 and declares the ontology inconsistent; SWRLAPI does not fire) |
| XRULE-41 | SWRL 8.1/8.4 | string order uses an unfixed "default collation" | CONFIRMED-NARROW | none found | UNIFORM-REPAIR (SWRLAPI and Openllet: code-point order) |
| XRULE-42 | SWRL 8.6 `anyURI` | no way to state an absent component; no userinfo | CONFIRMED-NARROW | none found | UNIFORM-REPAIR (Openllet: empty string = absent; SWRLAPI: not implemented) |
| XRULE-43 | swrl.owl | `DatavaluedPropertyAtom` argument2 `allValuesFrom rdfs:Literal`; Example 6.1-3 uses variables | CONFIRMED-NARROW (auxiliary file of a Member Submission) | related to NRULE-74 | NOT-TESTED |
| XRULE-44 | SWRL 8.2 xsd:double | IEEE results not representable exactly | REFUTED (IEEE semantics fully determined by XSD/F&O) | | n/a |
| XRULE-45 | SWRL 8 / F&O implicit timezone | no evaluation context for the implicit timezone | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED (SWRLAPI: fixed Z; Openllet: incomparable) |

## Details

### XRULE-1: Import location as `<Const>` vs xs:anyURI text
- Source observation: coverage/rif-bld-core.md, observation 13.
- Spec text: χ table "`<location>χbld(loc)</location>`" (BLD 4.3.3, https://www.w3.org/TR/rif-bld/#Mapping_of_the_RIF-BLD_Rule_Language); BLDRule.xsd `<xs:element name="location" type="xs:anyURI"/>`.
- Review: confirmed. `loc` is a rif:iri constant, χ of a constant is `<Const>`, and the schema forbids element content.
- Prior knowledge: the first-edition errata list it as Proposed Erratum 5 (No action), https://www.w3.org/2005/rules/wiki/Errata_First_Edition. In Oct 2009 A. Riazanov reported that BLD test premises using `<Const type="...#iri">` in `<location>` and `<profile>` do not validate, https://lists.w3.org/Archives/Public/public-rif-comments/2009Oct/0009.html. The current test repository uses bare text in all 26 files with `<location>`, so the tests were fixed and the table was not.
- Minimal input: `xml/import_location_const.rif`, `xml/import_location_text.rif`.
- Implementations: libxml2 2.14.6, Xerces-J 2.12.2 and JDK 21.0.11 all reject the Const form and accept the text form (`xml/validate_bld_core.out.txt`).
- Impact: WRONG-OR-DIVERGENT-REAL (historical). The WG's own test files were once written by the table and failed the schema. Anyone implementing χ from the table produces invalid documents.

### XRULE-2: Base IRIs ending in `#`
- Source observation: rif-bld-core.md, observation 14.
- Spec text: BLD 1: "The Base directive expands these relative IRIs to "http://example.com/people#Mary"^^rif:iri and "http://example.com/people#John"^^rif:iri". DTB 2.2.3: "Relative IRIs are combined with base IRIs as per ... [RFC-3986] using only the basic algorithm in Section 5.2" (https://www.w3.org/TR/rif-dtb/#Relative_IRIs).
- Review: confirmed. RFC 3986 §5.2.2-5.2.3 merges `John` with path `/people` to `/John`. The examples (Overview, Examples 1, 4, 5, 8) are not marked informative, but they are illustrations, and the resolution rule is a normative definition. The intended reading is clear (RFC 3986), so the verdict is narrow. The base `http://example.com/people#` is not even an `absolute-IRI` in RFC 3987's sense (see XRULE-25).
- Lean: `XmlTreatment.base_people_hash`, `example8_read`. Faithful.
- Prior knowledge: none found (web search; errata pages).
- Minimal input: `base/Resolve.java`.
- Implementations (`base/resolve.out.txt`): java.net.URI (JDK 21.0.11), Python 3.12.12 urljoin, node 20.19.2 WHATWG URL and rdflib 7.6.0 Turtle with that base all give `http://example.com/John`.
- Impact: FOLLOWS-TEXT. Any RIF/XML consumer that resolves through a standard XML Base or URI library gets IRIs different from those the document says. The constant John in Example 8 means `http://example.com/John`, not `...people#John`.

### XRULE-3: `xml:base` not allowed by the BLD and Core schemas
- Source observation: rif-bld-core.md, observation 15.
- Spec text: BLD 4.2 "A Base directive in the presentation syntax becomes an xml:base attribute [XML-Base] in the XML Document tag"; BLDRule.xsd and CoreRule.xsd `Document` has no attribute declaration or wildcard. Example 8: `<Document xml:base="http://example.com/people#" ...>`.
- Review: confirmed against the published schemas. XML Schema 1.0 has no exemption for `xml:base` (only `xsi:*` attributes are exempt). The schemas even import xml.xsd but never reference `xml:base`. By BLD's own definitions, the χ image of every document with a Base directive is not a valid document and so not admissible. Both texts are normative.
- Lean: `XmlTreatment.example8_xml_base_invalid`. Faithful.
- Prior knowledge: none found (errata pages; web search for the error).
- Minimal input: `xml/bld_ex8_published.rif` (byte copy of http://www.w3.org/2010/rif-schema/bld/ex8.rif), `xml/bld_example8_as_printed.rif` (extracted from the REC), `xml/bld_ex8_without_xmlbase.rif`.
- Implementations (`xml/validate_bld_core.out.txt`):

  | Tool | Result |
  |---|---|
  | libxml2 2.14.6 | INVALID ("attribute xml:base is not allowed") under BLD and Core; VALID without it |
  | Xerces-J 2.12.2 | INVALID (cvc-complex-type.3.2.2) under both; VALID without it |
  | JDK 21.0.11 | INVALID (cvc-complex-type.3.2.2) under both; VALID without it |

- Field evidence: the WG's published example file fails its own schema. No file in the RIF test repository uses `xml:base` (grep over the 154 `.rif` files), which is consistent with authors avoiding it.
- Impact: WRONG-OR-DIVERGENT-REAL. Producers that follow §4.2 emit documents that strict consumers reject, and the published example is one of them.

### XRULE-4: Core schema `GROUNDUNITERM` element
- Source observation: rif-bld-core.md, observation 16.
- Spec text: CoreCond.xsd `content-GROUNDEXPR.type`: `<xs:element name="GROUNDUNITERM"/>` (Core Appendix 10, https://www.w3.org/TR/rif-core/). Core EBNF: `GROUNDTERM ::= IRIMETA? (Const | List | 'External' '(' GROUNDUNITERM ')')`.
- Review: confirmed in the published file (line 373). The group `GROUNDUNITERM` (lines 162-171) exists and is evidently what was meant.
- Lean: `XmlSchema.core_ground_external_schema_gap`, `core_ground_external_document`. Faithful.
- Prior knowledge: none found.
- Minimal input: `xml/core_ground_list_external.rif` (χ of `p(List(External(func:numeric-add(1 2))))`), `xml/core_bogus_GROUNDUNITERM.rif`.
- Implementations: all three validators reject the first under CoreRule.xsd ("expected GROUNDUNITERM") and accept it under BLDRule.xsd. All three accept the second (arbitrary content) under Core and reject it under BLD (`xml/validate_bld_core.out.txt`).
- Field evidence: no file in the RIF test suite puts an External inside a list, so no published test hits it (`testsuite/CoreRule.*.out.txt`: no GROUNDUNITERM errors).
- Impact: FOLLOWS-TEXT. Validators follow the broken schema. A schema-checking Core consumer rejects a legal Core document whose BLD form is accepted.

### XRULE-5: annotated head conjunctions
- Source observation: rif-bld-core.md, observation 17.
- Spec text: BLD 2.4 "RIF-BLD allows every term and formula ... to be optionally preceded by one annotation"; EBNF `Implies ::= IRIMETA? (ATOMIC | 'And' '(' ATOMIC* ')') ':-' FORMULA` (no IRIMETA on the head And); schema `And-then.type` has no IRIMETA.
- Review: confirmed, but the informative EBNF and the normative schema agree with each other, so producers have one consistent target. Only §2.4's general wording disagrees. Narrow.
- Minimal input: `xml/annotated_head_and.rif`, `xml/unannotated_head_and.rif`. All three validators reject the first and accept the second under BLD and Core.
- Impact: FOLLOWS-TEXT.

### XRULE-6, XRULE-7 (editorial)
- XRULE-6 (rif-bld-core.md 18): BLD 4.1 lines "constants of the type rdf:plainLiteral" (twice); the datatype is rdf:PlainLiteral. Typo, not known.
- XRULE-7 (rif-bld-core.md 19): Core Appendix 11, "For utf-8, the hex is: 68 74 74 70 3a 2f 2f 77 77 77 2e 77 33 2e 6f 72". Decoded, that is `http://www.w3.or`, 16 of the 27 bytes of the namespace. Confirmed. The IANA registration page was not reachable (404), so whether IANA has the same text is not checked.

### XRULE-8: PRD final states
- Source observation: rif-prd.md, O14.
- Spec text: 4.2.3 "T ⊆ C is the set of final states, that is, the set of all the states c from which there are no transitions"; 4.2.4 "T ⊆ S, a set of final system states"; behaviour "depends on ... how the set T of final system states is precisely defined".
- Review: confirmed. A PRS is called an LTTS, but T is then left to the halting test. Whether a non-halted state has a transition with an empty action sequence (the transitive closure of →RIF-PRD) is not said. The intended reading (T = halting test) is clear. Narrow.

### XRULE-9: Herbrand interpretation
- Source observation: rif-prd.md, O15. Spec text (12.3): "the set of all the ground formulas which are true with respect to I ... is a subset of the corresponding Herbrand base". Confirmed: `And()` and every true ground conjunction are ground formulas outside the base. "Ground atomic formulas" is meant. Editorial.

### XRULE-10: two-argument imports
- Source observation: rif-prd.md, O16.
- Spec text: 5.1.3 "the locator IRI provided by all the import directives in D, if any, identify well-formed RIF-PRD documents"; 5.1.1 "RIF-PRD gives meaning to one-argument import directives only ... Two-argument import directives are provided to enable import of other types of documents".
- Review: confirmed. Read literally, any PRD document importing RDF is ill-formed. PRDTests.xml lists 12 approved RDF_Combination tests with `<dialect>PRD</dialect>` and two-argument imports (for example RDF_Combination_Blank_Node). The intended restriction to one-argument imports is clear from 5.1.1, so the verdict is narrow.
- Impact: NOT-TESTED (no PRD consumer installable).

### XRULE-11: cyclic imports
- Source observation: rif-prd.md, O17. Confirmed: "imported" is transitive and well-formedness is defined through imported documents, with no rule for cycles. The least and greatest fixed points differ on a self-importing document. Narrow, NOT-TESTED.

### XRULE-12: PRD schema violates Unique Particle Attribution
- Source observation: rif-prd.md, O18.
- Spec text: PRD.xsd `Retract/target`: `xs:choice` of `Atom`, `Frame`, group `TERM`, and `xs:sequence(TERM, TERM)` (Appendix 13, https://www.w3.org/TR/rif-prd/; published file identical). PRD 3.1.1: "Retract all slot values: If o and s are terms ..., then Retract(o s) is an atomic action"; 8.4.1.2 and Example 8.9 serialise it as `<target ordered="yes"><Var>?customer</Var><Const ...>...#status</Const></target>`.
- Review: confirmed with three processors; it is a schema-component constraint violation (cos-nonambig), so the normative schema is not a valid XML Schema 1.0 document.
- Lean: `retract_targets` (the Lean validator backtracks; this is the repaired reading).
- Prior knowledge: KNOWN. A. Bartnikiewicz, "RIF-PRD XSD violates UPA", public-rif-dev, 8 June 2013, https://lists.w3.org/Archives/Public/public-rif-dev/2013Jun/0000.html. It reports xjc failing with `cos-nonambig ... Const and ... Const` and proposes `<xs:group ref="TERM" minOccurs="1" maxOccurs="2"/>`. There was no reply, and the Second Edition (Feb 2013) and the published file still have the error. Not in the errata.
- Minimal input: `xml/prd_retract_1term_published.rif` (byte copy of the WG test Retract-premise.rif), `xml/prd_retract_ex8_9_pair.rif` (the same with Example 8.9's pair target), `xml/prd_retract_2.rif`, `xml/prd_retract_3.rif`, `xml/PRD-repaired.xsd` (the 2013 proposal applied).
- Implementations (`xml/validate_prd.out.txt`, `xml/validate_prd_repaired.out.txt`, `testsuite/PRD.*.out.txt`):

  | Tool | PRD.xsd itself | one-term target (WG test) | Example 8.9 pair target | with repaired schema |
  |---|---|---|---|---|
  | libxml2 2.14.6 | refuses to compile ("content model is not determinist", line 567) | cannot validate | cannot validate | 1-term and pair VALID, 3-term INVALID |
  | Xerces-J 2.12.2 | reports cos-nonambig, continues | VALID | INVALID (cvc-complex-type.2.4.d) | same as libxml2 |
  | JDK 21.0.11 | reports cos-nonambig, continues | VALID | INVALID | same as libxml2 |

- Field evidence: the 2013 JAXB report above. The WG test documents (all 154 `.rif` files) cannot be checked against PRD.xsd with libxml2/xmllint at all.
- Impact: WRONG-OR-DIVERGENT-REAL. Processors disagree on whether the schema is usable. The ones that continue reject a normative construct printed in the specification. The 2013 fix works in all three.

### XRULE-13 to XRULE-15 (PRD editorial)
- XRULE-13 (rif-prd.md O19): PRD 9 lines `UNITERM ::= (IRIMETA? Const) '(' (TERM* ')'` and `Priority ::= Const`. Confirmed, typo in an informative section. Same slip as NRULE-4.
- XRULE-14 (rif-prd.md O20): Example 7.1 confirmed as printed (`pred:numeric-greater-than-or-equal(?value 2000)` without External, `<Member>` for the frame pattern, `<then><And>` without `</And>`). Example only.
- XRULE-15 (rif-prd.md, completion-pass text "Two slips in the test files themselves"): confirmed in PRDTests.xml. AssertRetract's presentation syntax asserts `"unkown"` and uses `ex:john`, where the normative XML has `unknown` and `ex:John`. AssertRetract2's presentation syntax has `Retract (?X[ex:discount -> "10")`. Test-file typos; the normative XML is correct.

### XRULE-16, XRULE-17 (FLD editorial)
- XRULE-16 (rif-fld-swc.md 16): FLD Example 1: `"http://example.com/age"^^rif:iri->?X` against `Name ::= NCName | '"' UNICODESTRING '"'`; `External(pred:numeric-greater-than(?diffdays 10)))`; `avg{...}`/`count{...}` against `'Avg'`/`'Count'`. All confirmed in the saved text. The semantics section itself also writes `avg`, `count`. Examples only.
- XRULE-17 (rif-fld-swc.md 17): the χfld variable row prints `<Name>`. Confirmed. All three validators reject that form (`xml/fld_var_row_as_printed.rif`, `xml/validate_fld.out.txt`). Typo.

### XRULE-18: FLD directive rows vs the Skyline schema
- Source observation: rif-fld-swc.md, 18.
- Spec text: FLD 4.2.2 table: `<directive><Import>...</Import></directive>`, `<directive><Module><internal>χfld(name1)</internal><location>...` (https://www.w3.org/TR/rif-fld/). FLDSkyline.xsd: `directive` is a choice of elements `DIRECTIVE-IMPORT`/`DIRECTIVE-MODULE`, and `Module` has `Const|Expr` then `location`, with no `internal`.
- Review: confirmed. Both are normative parts of FLD (the schema is the reference for "valid RIF-FLD document", 4.1). The wrapper elements also break FLD's own convention that all-uppercase classes become groups and are "not visible in instance markup". BLD and Core put `Import` directly in `directive`.
- Lean: `chi_example4_not_valid`, `chi_example4_group_valid`.
- Minimal input: `xml/fld_directive_as_table.rif`, `xml/fld_directive_as_schema.rif`. All three validators reject the table form and accept the schema form.
- Impact: FOLLOWS-TEXT. No FLD consumer exists. A dialect designer specialising FLD gets contradictory directions.

### XRULE-19: aggregates without grouping variables; empty lists
- Source observation: rif-fld-swc.md, 19.
- Spec text: χfld row `AGGRFUNC{ variable variable1 ... variablem | compform }`, "m ≥ 0"; EBNF `AGGRFUNC '{' Var ('[' Var+ ']')? '|' FORMULA '}'`; FLDBaseline.xsd `AGGREGATE`: `<xs:element ref="declare" minOccurs="2" .../>`. List row with n ≥ 0 always emits `<items>`; `items` needs at least one TERM.
- Review: the aggregate part is confirmed and normative. `count{?X | φ}` (the semantics defines it with m = 0 allowed) has no valid XML at all. The list part is narrow: the schema accepts `<List/>`, so only the table's printed image is wrong (cf. NRULE-22 for PRD).
- Minimal input: `xml/fld_aggregate_m0.rif`, `xml/fld_aggregate_m1.rif`, `xml/fld_empty_list_items.rif`, `xml/fld_empty_list_noitems.rif`. All three validators: m = 0 INVALID, m = 1 VALID, `<items/>` INVALID, `<List/>` VALID.
- Impact: FOLLOWS-TEXT.

### XRULE-20: FLD Example 5
- Source observation: rif-fld-swc.md, 20.
- Review: partly corrected. The start tag `<Document xml:base="..."> dialect="FOL">` is well-formed XML: the tag ends after `xml:base`, and ` dialect="FOL">` becomes character content (checked with Python's XML parser). So "malformed" is wrong, but the example has no `dialect` attribute, carries stray text, and also lacks any `xmlns` declaration for the RIF namespace, which the observation does not mention. The published `Hamlet.rif` in the FLD schema directory is a corrected version (namespace and `dialect`, no `xml:base`) and is valid.
- Implementations (`xml/validate_fld.out.txt`): libxml2 and JDK report INVALID ("no matching global declaration" / cvc-elt.1.a). Xerces-J 2.12.2 reports VALID. A control (`<!DOCTYPE Foo [...]><Foo/>`) shows that Xerces-J 2.12.2 silently skips an undeclared root when a DOCTYPE is present, so the divergence comes from Xerces, not RIF.
- Impact: DIVERGENT-CONSTRUCTED. Worth knowing for anyone checking RIF examples, which all carry DOCTYPEs, with Xerces-J.

### XRULE-21: trN table (SWC 9.2.2.1)
- Source observation: rif-fld-swc.md, 21.
- Review: confirmed in the saved text for rows 15 (`ObjectSomeValuesFrom(DataProperty owl:Thing)`, a type error for a data property) and 29 (`DifferentIndividuals(I1 I2) ... SameIndividual(I1 Im) ... SameIndividual(Im-1 Im)`, where the SameIndividual atoms invert the meaning). Rows 3, 10, 32/34 and 2 were not re-read individually. The appendix is marked "(Informative)" (SWC §9 heading), so the verdict is narrow even though rows 15 and 29 would give wrong results.
- Impact: NOT-TESTED (no implementation of the embedding found).

### XRULE-22: trO table rows 3 and 3a (SWC 9.2.2.2)
- Source observation: rif-fld-swc.md, 22.
- Spec text (current REC): row 3 `Forall ?x ?y1 ... ?yn (trO(X, ?yn) :- And(trO(subClassExpression, ?x) trO(property1, ?x, ?y1) ... trO(propertyn, ?yn-1, ?yn) trO(X, ?yn)))`. Change log: "The expression trO(X, ?yn) has been added to the third row, second column; omitting this expression had been an oversight."
- Review: confirmed, with new evidence. The Proposed Recommendation of 11 May 2010 (https://www.w3.org/TR/2010/PR-rif-rdf-owl-20100511/) already had the head `trO(X, ?yn)` and a correct body without it. So the change made in the 22 June 2010 REC (https://www.w3.org/TR/2010/REC-rif-rdf-owl-20100622/, unchanged in the current version) added the head atom to the body and turned the rule into a tautology. Row 3a has head `trO(X, ?yn)` with `?yn` not quantified, where `?x` is meant (the PR's note "If n = 0, ?yn is ?x"). Informative appendix, so narrow. Implementers following it lose every `SubClassOf(C AllValuesFrom(...))` inference.
- Impact: NOT-TESTED.

### XRULE-23: DTB observation 9 (extended)
- The extension only records that the translator's remembered year bound was wrong and has been replaced by the transcribed XSD 1.1 §5.4 bounds. No new claim about the specification. ALREADY AUDITED (NRULE-49).

### XRULE-24: Builtins_PlainLiteral relies on an out-of-domain range
- Source observation: rif-dtb.md, 12 (completion-pass addition).
- Spec text: DTB 4.10.2.1 "the values of value space xs:string that correspond to valid language tags according to [BCP-47] for ?range ... If an argument value is outside of its domain, the truth value of the predicate is left unspecified."
- Review: confirmed. The approved test (status Approved, dialects Core/BLD/PRD) has `External(pred:matches-language-range("Schlagobers ist dasselbe wie Schlagsahne."@de-at "de-*"))` as a conjunct of the condition for `ex:ok()`. `de-*` is not a well-formed BCP 47 tag, so under the domain as written the test's outcome is unspecified, and a conformant engine may fail it. The base claim about `*` is NRULE-52.
- Impact: NOT-TESTED (no RIF engine installable).

### XRULE-25, XRULE-26, XRULE-27, XRULE-30, XRULE-31 (DTB wording)
- XRULE-25 (rif-dtb.md 28): DTB 2.2.1 says "The lexical space consists of all absolute IRIs as specified in [RFC-3987]". RFC 3987's `absolute-IRI = scheme ":" ihier-part [ "?" iquery ]` excludes fragments, while rif:iri constants such as `http://www.w3.org/2007/rif#iri` have fragments. The intended reading (an IRI with a scheme) is clear. Narrow.
- XRULE-26 (rif-dtb.md 29): DTB 2.2.2 says "UNICODESTRING, any Unicode string where quotes are escaped and additionally all the other escape sequences ... are allowed". Raw line breaks and unknown escapes are not addressed. Narrow.
- XRULE-27 (rif-dtb.md 30): confirmed for 4.8.1.35-44, for example "a value from the xs:dateTime value space outside what minimal conformance ... requires for durations". The same lines also have the typo `add-dayTimehDuration`. Copy slip, narrow.
- XRULE-30 (rif-dtb.md 33): DTB says "valid language tags according to [BCP-47]", while RDF-PLAINLITERAL §2 says its tags are "the well-formed rather than the valid class of conformance in BCP 47". A real mismatch between the two documents. Narrow.
- XRULE-31 (rif-dtb.md 34): confirmed that 4.8.1.22-24 have no conformance clause. Harmless. Narrow.

### XRULE-28: xs:integer bound (refuted)
- Source observation: rif-dtb.md, 31. XSD 1.1 §5.4: "must support decimal values whose absolute value can be expressed as i / 10^k ... i < 10^16 and k ≤ 16". Integers are decimal values, so "what minimal conformance requires for xs:integer" is well defined (16 digits). Not a defect.

### XRULE-29: year/millisecond bounds on casts (refuted)
- Source observation: rif-dtb.md, 32. The observation records the consequences of DTB's explicit reference to XSD 1.1 §5.4 (nonnegative years below 10000, milliseconds) and corrects the translation. Restrictive, but stated and consistent. Not a defect.

### XRULE-32: duration × xs:double (refuted)
- Source observation: rif-dtb.md, 35. The observation itself calls this a modelling choice, and it makes no claim that the specification is wrong. Not a defect.

### XRULE-33: XSD 1.1 floatingPointRound overflow (refuted)
- Source observation: rif-dtb.md, 36.
- Spec text (XSD 1.1 Part 2, Appendix, floatingPointRound): after rounding, "Return s × nV when nV < 2^cWidth × 2^eMax, positiveInfinity when s is positive, and negativeInfinity otherwise."
- Review: the final step catches exactly the case the observation describes: a value that rounds up to 2^53 × 2^971 = 2^1024 returns INF. Refuted.

### XRULE-34: Builtins_String asserts a zero-based substring
- Source observation: rif-dtb.md, 37.
- Spec text: DTB 4.7.1.4 "as in XPath-Functions, the first character of a string is located at position 1, not position 0". F&O 1.0 example `fn:substring("motor car", 6)` returns " car".
- Review: confirmed. The approved test Builtins_String (Core/BLD/PRD) has `"bar" = External(func:substring("foobar" 3))` as a conjunct of the condition for `ex:ok()`. One-based indexing gives "obar", so a conformant engine does not entail the conclusion and fails the test. In the same test, `"fo" = substring("foobar" 0 3)` is consistent with the F&O rounding rule. This is a defect of the test, not of DTB.
- Prior knowledge: none found (web search).
- Impact: NOT-TESTED (no RIF engine).

### XRULE-35, XRULE-38 (already audited)
- XRULE-35 (swrl.md 17): rewritten in place to record that NRULE-77's value reading is now the Lean choice. No new claim. ALREADY AUDITED (NRULE-77).
- XRULE-38 (swrl.md 23): the "remainder" wording is NRULE-76. The added point is that the F&O source divides by a number, which the observation already concludes. Implementations: neither SWRLAPI 2.1.4 (NoSuchMethodException `divideYearMonthDurations`) nor Openllet 2.6.5 ("No builtin", rule ignored) implements it (`swrl/swrlapi.out.txt`, `swrl/openllet.out.txt`).

### XRULE-36: draft F&O example −1 month
- Source observation: swrl.md, 21.
- Spec text: F&O WD 23 July 2004 10.7.1.1: `fn:subtract-dateTimes-yielding-yearMonthDuration(xs:dateTime("2004-04-30T00:00:00"), xs:dateTime("2004-03-28T09:00:00"))` "returns ... -1 month" (https://www.w3.org/TR/2004/WD-xpath-functions-20040723/).
- Review: confirmed. Counting from 2004-03-28T09:00 toward 2004-04-30T00:00 gives one whole month, positive. I found a second slip that the translator did not report: 10.7.3.1 says `fn:subtract-dates-yielding-yearMonthDuration(xs:date("2000-10-30"), xs:date("1999-11-28"))` gives "10 months", but by the definition (1999-11-28 to 2000-10-28 is 11 whole months) the answer is 11. These functions were withdrawn from later F&O drafts, so SWRL cites functions that exist only in a 2004 working draft.
- Minimal input: `swrl/o21_ym_draft_ex3.ofn`, `swrl/o21_ym_draft_ex1.ofn`.
- Implementations: SWRLAPI 2.1.4 + Drools 7.74.1 gives `"P1M"^^xsd:duration` for ex3 (the definition) and fails on ex1 with "Invalid date string does not match pattern". Openllet 2.6.5 ignores the rule ("No builtin").
- Impact: FOLLOWS-TEXT (the one implementation follows the definition, not the example).

### XRULE-37: timezone argument of `swrlb:dateTime`
- Source observation: swrl.md, 22.
- Spec text: SWRL 8.5 "... seconds the seventh argument, and timezone the eighth argument" (https://www.w3.org/Submission/SWRL/). The type is not given.
- Review: confirmed. Narrow (Member Submission).
- Minimal input: `swrl/o22_*.ofn`.
- Implementations (`swrl/swrlapi.out.txt`, `swrl/openllet.out.txt`):

  | Input | SWRLAPI 2.1.4 | Openllet 2.6.5 |
  |---|---|---|
  | check `dateTime("2004-04-30T10:00:00+05:00", 2004,4,30,10,0,0,"+05:00")` | false (no inference) | true |
  | bind ?r with tz `"+05:00"^^xsd:string` | `"2004-4-30T10:0:0GMT"^^xsd:dateTime` (invalid lexical form, timezone lost) | rule rejected ("Unsupported rule") |
  | tz as integer 300 or `PT5H` | error: cannot convert to xsd:string | rule rejected |

- Impact: DIVERGENT-CONSTRUCTED. The two tools give opposite truth values on the same check. SWRLAPI's binding mode emits a malformed dateTime.

### XRULE-39: draft F&O example "336 days"
- Source observation: swrl.md, 24.
- Review: confirmed in the 2004 WD (10.7.4.1: "returns ... 336 days"). F&O 1.0 REC 10.8.2.1 gives "336 days and 19 hours" for the same call, as the definition does. So the error was corrected in the successor. KNOWN (fixed).
- Implementations: neither tool implements `subtractDatesYieldingDayTimeDuration` (SWRLAPI NoSuchMethodException; Openllet "No builtin"). NOT-TESTED.

### XRULE-40: year 0000
- Source observation: swrl.md, 25.
- Review: confirmed. SWRL cites XML Schema Part 2 (1.0), which has no year 0. XSD 1.1, which OWL 2's datatype map uses, has year 0000. Narrow; the difference itself is documented in XSD 1.1.
- Minimal input: `swrl/o25_year0.ofn` (`lessThan("0000-01-01"^^xsd:date "0001-01-01"^^xsd:date)`).
- Implementations: Openllet 2.6.5 raises InvalidLiteralException ("'0000-01-01' is not in the lexical space") and reports the ontology inconsistent. SWRLAPI 2.1.4 does not fire the rule.
- Impact: FOLLOWS-TEXT (XSD 1.0 reading). Note that Openllet turns the literal into an inconsistency, which is stronger than the text requires.

### XRULE-41: default collation
- Source observation: swrl.md, 26. `lessThan` is "from XQuery ... op:compare". The default collation is not fixed by SWRL. Implementations: SWRLAPI and Openllet both make `lessThan("B" "a")` true and `lessThan("a" "B")` false, which is code-point order (`swrl/o26_*.ofn`). UNIFORM-REPAIR.

### XRULE-42: `swrlb:anyURI` components
- Source observation: swrl.md, 27. Confirmed: SWRL lists scheme, host, port, path, query, fragment, with no userinfo and no way to say "absent". Openllet 2.6.5 builds `http://example.org/p` from empty port/query/fragment strings (empty = absent, as the translator chose). It rejects the decomposition direction ("Unsupported rule"). SWRLAPI 2.1.4: "built-in not yet implemented". UNIFORM-REPAIR (one implementation).

### XRULE-43: swrl.owl argument2 restriction
- Source observation: swrl.md, 28.
- Spec text: swrl.owl `DatavaluedPropertyAtom` with `owl:onProperty #argument2; owl:allValuesFrom rdfs:Literal`. Example 6.1-3 gives `swrl:argument2 rdf:resource="#lat"`, a variable.
- Review: confirmed in the saved swrl.owl. In OWL Full semantics this only entails that the variable resource is a literal; it does not make the graph inconsistent. As a syntactic restriction it excludes the documented use of variables. Auxiliary file of a Member Submission. Narrow. Related to NRULE-74.
- Impact: NOT-TESTED (OWL API reads the swrl vocabulary as rules, not as axioms, so the restriction never reaches a reasoner).

### XRULE-44: xsd:double arithmetic (refuted)
- Source observation: swrl.md, 29. XSD Part 2 defines xsd:double as IEEE 754 binary64, and F&O defines arithmetic on it by IEEE 754. The results are fully determined. Treating them as a parameter is a limitation of the translation, not a defect.

### XRULE-45: implicit timezone
- Source observation: swrl.md, 30.
- Review: confirmed. F&O comparisons of timezone-less values use "an implicit timezone, provided by the evaluation context", and SWRL defines no context. Narrow.
- Minimal input: `swrl/o30_lt_tz_vs_notz.ofn` (`lessThan("2004-01-01T00:00:00Z", "2004-01-01T03:00:00")`), `swrl/o30_ge_tz_vs_notz.ofn`.
- Implementations (`swrl/o30.out.txt`): SWRLAPI 2.1.4 gives lessThan true. Running with host TZ=UTC, Asia/Kolkata and America/New_York gives the same answer, so it uses a fixed Z, not the host timezone. Openllet 2.6.5 says neither lessThan nor greaterThanOrEqual holds (XSD 1.0 partial order: incomparable).
- Impact: DIVERGENT-CONSTRUCTED.

## Tools and versions

- libxml2 2.14.6 through lxml 6.2.1 (venv of the earlier rules audit, `$DATA/newdefects/rules/v`). xmllint itself is not installed; it uses the same libxml2 schema engine.
- Apache Xerces-J 2.12.2 (`xercesImpl-2.12.2.jar`, `xml-apis-1.4.01.jar`, copied from the owlready2 bundle) through `tools/XV.java` with `org.apache.xerces.jaxp.validation.XMLSchemaFactory`.
- JDK 21.0.11 (Debian) built-in `SchemaFactory`.
- SWRLAPI 2.1.4 + Drools 7.74.1 (OWL API 4.5.29) and OWL API 5.5.1 + Openllet 2.6.5, installed by the earlier rules audit (probes `SwrlApiProbe`, `SProbe`).
- java.net.URI (JDK 21.0.11), Python 3.12.12 urllib, node 20.19.2 WHATWG URL, rdflib 7.6.0.
- Schemas: http://www.w3.org/2010/rif-schema/{bld,core,prd,fld}/ and http://www.w3.org/2001/xml.xsd, fetched 11 Dec 2026. RIF test repository: https://www.w3.org/2005/rules/test/repository/tc/ (154 `.rif` files).
- Inputs, commands and raw outputs: `semweb_ext/newdefects/ext-rules/` (see `RUN.txt`).

## Not done

- No RIF engine was run. No consumer for BLD, Core, PRD or FLD is installable here (as in `rules.md`), so XRULE-10, 11, 24 and 34 and the semantic side of XRULE-2 are judged from the text and the test files only.
- HermiT was not run on the SWRL inputs (it does not evaluate swrlb built-ins). SWRL coverage relies on SWRLAPI and Openllet only.
- The SWC embedding rows of XRULE-21 other than 15 and 29 were not re-read individually. No embedding implementation was looked for beyond a web search.
- The IANA registration for application/rif+xml (XRULE-7) could not be fetched (404).
- The mailing-list archives were searched by web search only (public-rif-comments, public-rif-dev, public-rif-wg). They were not read month by month.
