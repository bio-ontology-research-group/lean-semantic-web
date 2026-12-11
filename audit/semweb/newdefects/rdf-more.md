# RDF Schema 1.1, RDF 1.1 XML Syntax, XSD 1.1 Part 2 Datatypes: audit of translation observations

Group rdf-more, ids NRDFM-n. Coverage files (all NEW, every observation audited): `audit/semweb/coverage/rdf-schema.md` (O1-O10 = NRDFM-1..10), `audit/semweb/coverage/rdf-xml.md` (RDFXML-1..15 = NRDFM-11..25), `audit/semweb/coverage/xsd-datatypes.md` (Observations 1-23 = NRDFM-26..48). No coverage-table row or Completion-pass remark names a candidate that is not also an observation. Inputs, scripts and raw outputs: `semweb_ext/newdefects/rdf-more/` (commands in `COMMANDS.txt`). All runs 2026-12-11. The saved specification texts were compared with the live W3C documents (tags stripped, whitespace normalised): identical for all three.

## Summary

48 observations.

| Verdict | Count | Ids |
|---|---|---|
| CONFIRMED-NORMATIVE | 4 | NRDFM-14, 15, 26, 37 |
| CONFIRMED-NARROW | 33 | NRDFM-4, 6, 7, 11, 12, 13, 16-22, 24, 25, 27-36, 39-45, 48 |
| KNOWN | 2 | NRDFM-1, 23 |
| ALREADY AUDITED | 1 | NRDFM-3 |
| REFUTED | 8 | NRDFM-2, 5, 8, 9, 10, 38, 46, 47 |

| Impact class | Count | Ids |
|---|---|---|
| WRONG-OR-DIVERGENT-REAL | 1 | NRDFM-24 |
| DIVERGENT-CONSTRUCTED | 7 | NRDFM-12, 15, 17, 19, 22, 23, 25 |
| UNIFORM-REPAIR | 8 | NRDFM-1, 13, 14, 16, 21, 26, 32, 37 |
| FOLLOWS-TEXT | 1 | NRDFM-48 |
| NO-EFFECT | 3 | NRDFM-4, 18, 40 |
| NOT-TESTED | 19 | NRDFM-6, 7, 11, 20, 27-31, 33-36, 39, 41-45 (typos and editorial items) |
| n/a (refuted / already audited) | 9 | NRDFM-2, 3, 5, 8, 9, 10, 38, 46, 47 |

Results that matter most:

1. RDF/XML, relative `rdf:datatype` (NRDFM-15, CONFIRMED-NORMATIVE). Section 2.14 says the base IRI applies to rdf:datatype, but the normative action of 7.2.16 copies the attribute string unresolved. Parsers split exactly along the two readings: rdflib 7.2.1 and Jena riot 6.3.0/5.2.0 keep `"v"^^<#t>` (a relative IRI as datatype, which Jena then writes into N-Triples output), while pyoxigraph 0.5.14, RDF4J Rio 5.1.4 and rapper 2.0.16 resolve to `<http://example.org/dir/doc#t>`. The RDF 1.2 XML Syntax Working Draft (10 Dec 2026) fixes it: the attribute's `rdf-term` is "resolved against the base-iri accessor".
2. XSD 1.1, `'--02-29'` as gMonthDay (NRDFM-26, CONFIRMED-NORMATIVE, not found reported). The normative mapping in Appendix E sends `--02-29` through `newDateTime` with the year defaulted to 1 (not a leap year), and `normalizeSecond` turns it into `--03-01`. Section 3.3.12 allows `--02-29` explicitly. Saxon (SaxonC-HE 13.1), elementpath 5.1.4, Jena 6.3.0, xmlschema 4.3.2 and libxml2 2.14.6 all keep `--02-29` as a value of its own (UNIFORM-REPAIR). The step was added by the fix to W3C bug 3851 (2007), which dealt with 24:00:00 only.
3. RDF/XML corner cases on which the five parsers disagree, though the text is clear or silent: unqualified (no-namespace) elements (NRDFM-17: rdflib resolves them against the base, RDF4J resolves a node element to `base/#Thing` and rejects a property element, Jena, pyoxigraph and rapper reject); unknown `rdf:parseType` (NRDFM-19: rdflib, RDF4J and rapper give an XML literal as the text requires, Jena rejects the document, pyoxigraph silently drops the triple); a namespace that extends the RDF namespace (NRDFM-22: only rapper rejects it, the other four mint `rdf:morep`); whitespace inside an empty property element with rdf:resource (NRDFM-25: only Jena 6.3.0 reports the error the grammar requires); `rdf:nodeID="a."` (NRDFM-23: rapper and pyoxigraph write `_:a.`, which rapper, Jena and rdflib then refuse to read as N-Triples).
4. RDF Schema: the only substantive item, `S rdf:predicate P` "states that P is an instance of rdf:Property" against range rdfs:Resource (NRDFM-1), is RDF 1.1 erratum 31, fixed in RDF 1.2 Schema ("P is an instance of rdfs:Resource"). The translator's O10 guessed erratum 31 was about something else; it is this item.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NRDFM-1 | RDFS 1.1 §5.3.3 | `S rdf:predicate P` "states that P is an instance of rdf:Property", but range is rdfs:Resource | KNOWN | RDF 1.1 erratum 31 (Bosquet 2021, Cyganiak reply), fixed in RDF 1.2 Schema | UNIFORM-REPAIR (Jena 6.3.0 infer, owlrl 7.6.2 derive only rdfs:Resource) |
| NRDFM-2 | RDFS 1.1 §5.2.4 vs Note in §5.2 | "has one item ... indicated using rdf:first" vs "does not require ... a first element" | REFUTED | not found | n/a |
| NRDFM-3 | RDFS 1.1 §2.6-2.7 / RDF Semantics §9 | rdf:HTML, rdf:XMLLiteral classes not derivable | ALREADY AUDITED | newdefects/rdf-core.md NRDF-1 | n/a |
| NRDFM-4 | RDFS 1.1 Table 6.1 vs namespace documents | four rdfs:comment strings differ | CONFIRMED-NARROW (editorial) | not found | NO-EFFECT (comments only) |
| NRDFM-5 | RDFS 1.1 Table 6.1 vs §2.5-2.7 | datatypes listed as classes in the table only | REFUTED | follows from rdfs:Datatype ⊑ rdfs:Class | n/a |
| NRDFM-6 | rdf: namespace document vs RDFS 1.1 | extra RDF 1.2 terms; no rdf:_n axioms | CONFIRMED-NARROW | namespace document serves RDF 1.2 vocabulary (dc:date 2019-12-16) | NOT-TESTED (no behaviour) |
| NRDFM-7 | RDFS 1.1 §2.6, 2.7, 4, 5.1-5.3, 6 | domain/range sentences of list, container, reification terms sit in non-normative sections | CONFIRMED-NARROW (editorial) | same layout in RDF 1.2 Schema | NOT-TESTED (status only) |
| NRDFM-8 | RDFS 1.1 §5.1.1 | rdfs:Container not stated to be an rdfs:Class in prose | REFUTED | stated in Table 6.1 and namespace document | n/a |
| NRDFM-9 | RDFS 1.1 §3.4, 3.5 | reflexivity of subClassOf/subPropertyOf not stated | REFUTED | RDF Semantics governs (Introduction) | n/a |
| NRDFM-10 | RDF 1.1 errata #15, #31 | erratum text not comparable | REFUTED | erratum 31 links #ch_predicate: it is NRDFM-1 | n/a |
| NRDFM-11 | RDF/XML 1.1 §2 example links | 1.1 text links 2004 outputs that no longer match; "RDF1.1" typo in Example 7 | CONFIRMED-NARROW (editorial) | not in errata 18/20 | NOT-TESTED (editorial) |
| NRDFM-12 | RDF/XML 1.1 §7.2.17 | grammar production marked "non-normative" yet defines triples | CONFIRMED-NARROW | deliberate (Status, Changes 13-14); same in RDF 1.2 WD; noted in eclipse-rdf4j/rdf4j#6089 | DIVERGENT-CONSTRUCTED (see NRDFM-19, 24) |
| NRDFM-13 | RDF/XML 1.1 §5.3 | "append fragment to base" vs Note "fragment part ignored" | CONFIRMED-NARROW | same text in RDF 1.2 WD | UNIFORM-REPAIR (all 6 parsers strip the base fragment) |
| NRDFM-14 | RDF/XML 1.1 §7.2.21 | datatypeAttr allowed on empty property element, action makes a blank node and drops the datatype | CONFIRMED-NORMATIVE | not found; unchanged in RDF 1.2 WD | UNIFORM-REPAIR (all 6 give an empty typed literal) |
| NRDFM-15 | RDF/XML 1.1 §2.14 vs §7.2.16 | rdf:datatype not resolved against the base in the normative action | CONFIRMED-NORMATIVE | fixed in RDF 1.2 WD (attribute rdf-term resolved) | DIVERGENT-CONSTRUCTED (rdflib, Jena keep relative; oxigraph, RDF4J, rapper resolve) |
| NRDFM-16 | RDF/XML 1.1 §6.1.5 | comment/PI between characters splits the text event, document rejected | CONFIRMED-NARROW | same text in RDF 1.2 WD | UNIFORM-REPAIR (all 6 concatenate "abcd") |
| NRDFM-17 | RDF/XML 1.1 §6.1.2, 7.2.5-7.2.7 | no-namespace element gives a relative IRI; nothing forbids it | CONFIRMED-NARROW | not found | DIVERGENT-CONSTRUCTED (3 behaviours) |
| NRDFM-18 | RDF/XML 1.1 §5.4 constraint-id | "base-uri accessor of the matched attribute" does not exist | CONFIRMED-NARROW (editorial) | not found | NO-EFFECT (all use the element's base) |
| NRDFM-19 | RDF/XML 1.1 §7.2.20 | pattern says propertyEltList, action says any XML literal | CONFIRMED-NARROW | not found | DIVERGENT-CONSTRUCTED (Jena rejects, oxigraph drops, others literal; independent of content) |
| NRDFM-20 | RDF/XML 1.1 §7.2.19 | `f.string-value` for an element event | CONFIRMED-NARROW (editorial) | RDF 1.2 WD writes `f.rdf-term` | NOT-TESTED (editorial) |
| NRDFM-21 | RDF/XML 1.1 §7.2.18 | synthetic rdf:Description event lacks base, language, li-counter, parent | CONFIRMED-NARROW (narrowed: only the parent link is really missing) | same in RDF 1.2 WD | UNIFORM-REPAIR (all 6 agree) |
| NRDFM-22 | RDF/XML 1.1 §6, §5.1 | content of reserved-name elements; is declaring an rdf-ns+suffix namespace "use" | CONFIRMED-NARROW | not found | DIVERGENT-CONSTRUCTED (only rapper rejects rdf-ns+suffix; none drops xml-prefixed elements) |
| NRDFM-23 | RDF/XML 1.1 §6.1.7 | NCName nodeIDs may end in "." which BLANK_NODE_LABEL forbids | KNOWN | w3c/rdf-xml#127 (open) | DIVERGENT-CONSTRUCTED (rapper, pyoxigraph emit invalid `_:a.`) |
| NRDFM-24 | RDF/XML 1.1 §7.2.17, test xml-canon/test001 | test expects `<br></br>`; fn:serialize does not fix it | CONFIRMED-NARROW | eclipse-rdf4j/rdf4j#6068 (namespace injection into `<br/>`) | WRONG-OR-DIVERGENT-REAL (3 different lexical forms; rdf4j report) |
| NRDFM-25 | RDF/XML 1.1 §7.2.21 | whitespace content with rdf:resource matches no production | CONFIRMED-NARROW | not found; no suite test | DIVERGENT-CONSTRUCTED (only Jena 6.3.0 reports an error) |
| NRDFM-26 | XSD 1.1 E.3.6 with E.3.1 newDateTime | `--02-29` maps to `--03-01` (year defaults to 1) | CONFIRMED-NORMATIVE | not found; step added by W3C bug 3851 | UNIFORM-REPAIR (Saxon, elementpath, Jena, xmlschema, libxml2) |
| NRDFM-27 | XSD 1.1 E.1 digitSequenceValue | index base and "−" for "×" | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-28 | XSD 1.1 E.1 FractionDigitRemainderSeq | "(s_j − 10)" for "× 10" | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-29 | XSD 1.1 E.1 scientificMap | unsignedDecimalPtMap for a signed exponent | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-30 | XSD 1.1 E.1 canonical maps | unbound i, "log(n) div 1", index slip | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-31 | XSD 1.1 E.2 fragment maps | letter/numeral order and wrong fragment names | CONFIRMED-NARROW (typo) | noted as "bug" in SWI-Prolog xsd_grammar.pl | NOT-TESTED (typo) |
| NRDFM-32 | XSD 1.1 E.2 dayTimeDurationCanonicalMap | uses months and the year-month fragment map | CONFIRMED-NARROW (typo) | noted as "bug" in SWI-Prolog xsd_grammar.pl | UNIFORM-REPAIR (Saxon, elementpath print PT1H, P1DT12H) |
| NRDFM-33 | XSD 1.1 E.3.5 time/dateTime lexical maps | variable names do not match productions | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-34 | XSD 1.1 E.3.5 gDayLexicalMap | first Return line malformed | CONFIRMED-NARROW (typo) | noted as "bug" in SWI-Prolog xsd_grammar.pl | NOT-TESTED (typo) |
| NRDFM-35 | XSD 1.1 E.3.6 gMonthCanonicalMap | uses the day for the month | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-36 | XSD 1.1 E.3.6 dateTimeCanonicalMap etc. | "matches dateLexicalRep"; "less than 70" | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-37 | XSD 1.1 §3.4.26.1 vs E.2 | zero yearMonthDuration has no canonical form (3.4.26.1) vs 'P0M' (E.2) | CONFIRMED-NORMATIVE | not found | UNIFORM-REPAIR (Saxon, elementpath give P0M; no tool reports "none") |
| NRDFM-38 | XSD 1.1 §3.4.27 | prose regex vs facet pattern for dayTimeDuration | REFUTED | the two agree on duration's lexical space | n/a |
| NRDFM-39 | XSD 1.1 D.2.2 [56] | unbalanced parentheses in yearFrag | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-40 | XSD 1.1 §4.3.6.4 Note | whiteSpace order printed as preserve, collapse, replace | CONFIRMED-NARROW (error in a note) | not found | NO-EFFECT (xmlschema, libxml2 apply the normative constraint) |
| NRDFM-41 | XSD 1.1 §4.1.6 | primitive list omits QName, NOTATION; explicitTimezone not listed | CONFIRMED-NARROW (editorial) | not found | NOT-TESTED (no behaviour) |
| NRDFM-42 | XSD 1.1 §4.3.11 | totalDigits "no effect on NaN, INF, -INF" | CONFIRMED-NARROW (editorial leftover) | not found | NOT-TESTED (vacuous) |
| NRDFM-43 | XSD 1.1 §4.3.14.3 | explicitTimezone rule speaks of "a dateTime value" | CONFIRMED-NARROW (editorial) | not found | NOT-TESTED (editorial) |
| NRDFM-44 | XSD 1.1 §4.3.10.4 | "greater the" | CONFIRMED-NARROW (typo) | not found | NOT-TESTED (typo) |
| NRDFM-45 | XSD 1.1 §3.4.7-3.4.11 | "∩" in a pattern facet value | CONFIRMED-NARROW (editorial) | Appendix A gives the real facet | NOT-TESTED (editorial) |
| NRDFM-46 | XSD 1.1 §4.2.1 Note | ordered stays partial after derivation | REFUTED | stated deliberately | n/a |
| NRDFM-47 | XSD 1.1 §4.2.1.1 | union rules 3.1 and 3.2 overlap | REFUTED | overlapping cases always agree | n/a |
| NRDFM-48 | XSD 1.1 §4.3.8.4 | minExclusive = maxExclusive allowed in one step, forbidden across two | CONFIRMED-NARROW | same in XSD 1.0 | FOLLOWS-TEXT (xmlschema 1.0/1.1, libxml2) |

## Details

### NRDFM-1: rdf:predicate "states that P is an instance of rdf:Property"
- Source observation: rdf-schema.md, O1
- Spec text: "A triple of the form: S rdf:predicate P states that S is an instance of rdf:Statement, that P is an instance of rdf:Property and that the predicate of S is P. The rdfs:domain of rdf:predicate is rdf:Statement and the rdfs:range is rdfs:Resource." (§5.3.3, https://www.w3.org/TR/rdf-schema/#ch_predicate; §5.3 is non-normative)
- Review: the claim is correct: no RDF 1.1 Semantics axiom gives `P rdf:type rdf:Property`. §5.3 is non-normative and the Introduction says RDF Semantics wins on disagreement, so the effect is limited. Verdict KNOWN.
- Lean: `S5_3_3_predicate_not_Property` shows only that the ground rule engine does not derive the triple; it is not a countermodel. Faithful to the claim as worded ("not derived").
- Prior knowledge: RDF 1.1 errata, item 31 "Inconsistent description of the domain of rdf:property", linked to `#ch_predicate` (https://www.w3.org/2001/sw/wiki/RDF1.1_Errata#erratum_31). Original email https://www.w3.org/mid/CAHxabGGkvz45y8qVvQDzeTdDqw=c0H0dQZaS82v7kmfF2bWsew@mail.gmail.com; Cyganiak's summary https://www.w3.org/mid/A01EA499-B779-4CD2-A94E-25542B3FFAF5@cyganiak.de ("arguably it is the first statement that is problematic"). Fixed: RDF 1.2 Schema (TR and editor's draft, fetched 11 Dec 2026) reads "that P is an instance of rdfs:Resource".
- Minimal input: `rdfs/o1_predicate.ttl`, `rdfs/rdfs_vocab.ttl`
- Implementations: Jena 6.3.0 `infer --rdfs` derives `P rdf:type rdfs:Resource` only; owlrl 7.6.2 (rdflib 7.6.0) RDFS_Semantics with axiomatic triples: `P a rdf:Property ? False` (`rdfs/out/o1_reasoners.txt`).
- Field evidence: the erratum email is the only report found.
- Impact: UNIFORM-REPAIR. Readers of the RDF 1.1 prose only; reasoners follow the range.

### NRDFM-2: rdf:nil "has one item" vs "no first element required"
- Source observation: rdf-schema.md, O2
- Review: the "one item" sentence is informal prose in a non-normative section; the Note restricts what RDFS entails, not what an intended list means. The translator itself calls it "not a defect". REFUTED.

### NRDFM-3: rdf:HTML / rdf:XMLLiteral as classes
- Source observation: rdf-schema.md, O3
- Same finding as newdefects/rdf-core.md NRDF-1 (RDF Semantics §9 table); ALREADY AUDITED.

### NRDFM-4: Table 6.1 comments vs namespace documents
- Source observation: rdf-schema.md, O4
- Checked: `rdfs.ttl` has "The class of literal values, eg. textual strings and integers."; the table (rdf-schema.txt l.763-770) has "e.g." and "The class of HTML/XML literal values". Editorial; label/comment text has no semantic effect. CONFIRMED-NARROW, NO-EFFECT.

### NRDFM-5: datatypes listed as classes in Table 6.1
- Source observation: rdf-schema.md, O5
- Review: rdfs:Datatype ⊑ rdfs:Class makes the table rows consequences of the prose; nothing is inconsistent. REFUTED.

### NRDFM-6: namespace documents vs RDF Schema 1.1
- Source observation: rdf-schema.md, O6
- Checked: `rdf.ttl` contains rdf:JSON, rdf:CompoundLiteral, rdf:language, rdf:direction (domain rdf:CompoundLiteral). The namespace document now serves the RDF 1.2 vocabulary, so differences from a 2014 document are expected; rdf:_n cannot be listed in a finite document. CONFIRMED-NARROW, NOT-TESTED.

### NRDFM-7: domain/range statements in non-normative sections
- Source observation: rdf-schema.md, O7
- Checked: "This section is non-normative." follows the headings 2.6, 2.7, 4, 5.1, 5.2, 5.3 and 6 (rdf-schema.txt l.279-755). True, and the RDF Semantics axiomatic triples carry the normative content. Editorial; CONFIRMED-NARROW.

### NRDFM-8, NRDFM-9: missing class statement for rdfs:Container; reflexivity
- Source observations: rdf-schema.md, O8 and O9
- Review: RDF Schema is not an exhaustive axiomatisation; Table 6.1 states rdfs:Container is a class, and reflexivity belongs to RDF Semantics (rdfs6, rdfs10), which the Introduction makes authoritative. Omissions, not defects: REFUTED.

### NRDFM-10: errata #15 and #31 not comparable
- Source observation: rdf-schema.md, O10
- Review: the errata HTML (`errata2.html`) links erratum 31 to `https://www.w3.org/TR/rdf-schema/#ch_predicate`, and the linked emails discuss rdf:predicate. So erratum 31 is NRDFM-1, not a remark on §3.1-3.2. The translator's concern is resolved: REFUTED.

### NRDFM-11: example links and example text
- Source observation: rdf-xml.md, RDFXML-1
- Checked: the 1.1 document links `.../TR/2004/REC-rdf-syntax-grammar-20040210/example07.nt`, whose title is "RDF/XML Syntax Specification (Revised)"; Example 7 prints `dc:title="RDF1.1 XML Syntax"` while the others print "RDF 1.1 XML Syntax". Editorial, not in errata 18/20. CONFIRMED-NARROW.

### NRDFM-12: §7.2.17 marked non-normative
- Source observation: rdf-xml.md, RDFXML-2
- Spec text: "7.2.17 Production parseTypeLiteralPropertyElt — This section is non-normative." and Status: "the datatype XMLLiiteral is marked as non-normative in RDF 1.1. The (non-normative) algorithm for parsing XMLLiteral (Sec. 7.2.17) has been updated" (https://www.w3.org/TR/rdf-syntax-grammar/).
- Review: this was a deliberate Working Group decision (Changes items 13-14), kept in the RDF 1.2 Working Draft (6.2.17 "This section is non-normative"). It still leaves every `parseType="Literal"` and unknown-parseType element without a normative action, which is odd for a grammar. CONFIRMED-NARROW.
- Implementations and field evidence: see NRDFM-19 and NRDFM-24; eclipse-rdf4j/rdf4j#6089 (https://github.com/eclipse-rdf4j/rdf4j/issues/6089) cites the non-normative status when discussing comment and PI handling.
- Impact: DIVERGENT-CONSTRUCTED (behaviour in the parseType="Literal"/other area differs between parsers; see NRDFM-19, 24).

### NRDFM-13: fragment-only and empty references against a base with a fragment
- Source observation: rdf-xml.md, RDFXML-3
- Spec text: "a fragment identifier is transformed into an IRI by appending the fragment identifier to the in-scope base URI. The empty string is transformed into an IRI by substituting the in-scope base URI." followed by a Note "An empty same document reference "" resolves against the URI part of the base URI; any fragment part is ignored" (§5.3).
- Review: the Note and test xmlbase/test013 give the intended reading. Same text in the RDF 1.2 WD §4.3. CONFIRMED-NARROW.
- Minimal input: `rdfxml/x03_base_fragment.rdf` (base `http://example.org/file#frag`, `rdf:about="#foo"`, `rdf:ID="bar"`, `rdf:resource=""`)
- Implementations (`rdfxml/out/parsers_raw.txt`): rdflib 7.2.1, pyoxigraph 0.5.14, RDF4J Rio 5.1.4, Jena riot 6.3.0 and 5.2.0, rapper 2.0.16 all give `<http://example.org/file#foo>`, `<http://example.org/file#bar>`, object `<http://example.org/file>`.
- Impact: UNIFORM-REPAIR.

### NRDFM-14: rdf:datatype on an empty property element
- Source observation: rdf-xml.md, RDFXML-4
- Spec text: "emptyPropertyElt start-element(URI == propertyElementURIs ), attributes == set(idAttr?, ( resourceAttr | nodeIdAttr | datatypeAttr )?, propertyAttr*)) end-element()" and "If there are no attributes or only the optional rdf:ID attribute i then o := literal(literal-value:="", ...) ... Otherwise ... If neither, r := bnodeid(identifier := generated-blank-node-id())" (§7.2.21).
- Review: datatypeAttr is matched, the action never reads it, and the "Otherwise" branch makes a fresh blank node object. Note in 7.2.16 says "the empty literal case is defined in production emptyPropertyElt", so the evident intent is an empty typed literal, but no sentence says so. A literal implementation produces a different graph. The RDF 1.2 WD §6.2.22 has the same structure (only adds annotation attributes). No suite test covers it (grep of the 2014 suite). CONFIRMED-NORMATIVE (normative action gives an unintended result; two readings, blank node vs typed literal).
- Lean: `obs_empty_datatype` encodes exactly the literal reading (object a blank node). Faithful.
- Prior knowledge: none found (w3c/rdf-xml issues, rdf-tests, web search).
- Minimal input: `rdfxml/x04_empty_datatype.rdf` (xsd:string), `rdfxml/x04b_empty_datatype_int.rdf` (`http://example.org/dt`, both `<ex:p .../>` and `<ex:q ...></ex:q>`)
- Implementations: all six give `""^^<http://example.org/dt>` for x04b; for xsd:string rdflib, RDF4J, rapper print `""^^xsd:string`, pyoxigraph and Jena print `""` (the same RDF 1.1 literal). None produces a blank node.
- Impact: UNIFORM-REPAIR. Only a literal implementation (such as the Lean model) is affected.

### NRDFM-15: rdf:datatype is not resolved against the base
- Source observation: rdf-xml.md, RDFXML-5
- Spec text: "The base URI applies to all RDF/XML attributes that deal with IRIs which are rdf:about, rdf:resource, rdf:ID and rdf:datatype." (§2.14) against "If the rdf:datatype attribute d is given then o := typed-literal(literal-value := t.string-value, literal-datatype := d.string-value)" (§7.2.16), while rdf:about and rdf:resource use `resolve(e, ...)`.
- Review: §2 states that §6 and §7 take precedence, so the normative grammar keeps the raw string; RDF 1.1 Concepts requires datatype IRIs to be absolute IRIs, so the result is not even an RDF graph when the value is relative. Two readings with different results on a concrete document. RDF 1.2 WD fixes it: literalPropertyElt uses `d.rdf-term`, and an Attribute Event's rdf-term is "an IRI constructed from string-value resolved against the ·base-iri· accessor of the containing element" (https://www.w3.org/TR/rdf12-xml/, §5.1.4, §6.2.16). CONFIRMED-NORMATIVE for RDF 1.1 (fixed in the 1.2 draft; no 1.1 erratum).
- Lean: `obs_datatype_not_resolved` produces `TL "v" "#t"`, the literal reading. Faithful.
- Minimal input: `rdfxml/x05_relative_datatype.rdf` (base `http://example.org/dir/doc`, `rdf:datatype="#t"` and `rdf:datatype="dt"`)
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | rdflib | 7.2.1 | `"v"^^<#t>`, `"w"^^<dt>` (unresolved) |
  | Jena riot | 6.3.0, 5.2.0 | `"v"^^<#t>`, `"w"^^<dt>` written to N-Triples (unresolved) |
  | pyoxigraph | 0.5.14 | `<http://example.org/dir/doc#t>`, `<http://example.org/dir/dt>` |
  | RDF4J Rio | 5.1.4 | resolved, as pyoxigraph |
  | rapper | 2.0.16 | resolved, as pyoxigraph |
- Field evidence: no issue found in apache/jena or RDFLib/rdflib (`rdfxml/out/gh_search.txt`); no 2014 suite test uses a relative datatype.
- Impact: DIVERGENT-CONSTRUCTED. Documents that rely on xml:base for datatype IRIs load as different graphs in rdflib/Jena and in the other three parsers; Jena then writes N-Triples that are not valid.

### NRDFM-16: comments split text events
- Source observation: rdf-xml.md, RDFXML-6
- Review: §6 removes comments and PIs from the event mapping, but §6.1.5 builds a text event from "consecutive character information items"; whether characters separated by a dropped comment are consecutive is not said. Intent (concatenate) is clear from common XML practice. CONFIRMED-NARROW. Lean `obs_comment_splits_text` encodes the rejecting reading.
- Minimal input: `rdfxml/x06_comment_in_text.rdf`, `rdfxml/x06b_pi_in_text.rdf`
- Implementations: all six give `"abcd"` (Jena warns "XML Processing instruction - ignored").
- Impact: UNIFORM-REPAIR.

### NRDFM-17: elements without a namespace
- Source observation: rdf-xml.md, RDFXML-7
- Spec text: "URI Set to the string value of the concatenation of the value of the namespace-name accessor and the value of the local-name accessor." (§6.1.2); §6.1.4 forbids most non-namespaced attributes, no such rule for elements. §2.1 (informative) says "All QNames have a namespace name which is an IRI".
- Review: the normative grammar is silent; the result of the literal reading ("p") is not an absolute IRI, so it cannot be an RDF graph. Intended reading (reject) is suggested only by informative text. CONFIRMED-NARROW. Lean `obs_no_namespace_element` encodes the accepting literal reading.
- Minimal input: `rdfxml/x07_no_namespace_element.rdf` (`<p xmlns="">v</p>`), `rdfxml/x07b_no_namespace_node.rdf` (`<Thing xmlns="" rdf:about=.../>`), base `http://example.org/base/`
- Implementations: rdflib 7.2.1 accepts both, resolving against the base (`<http://example.org/base/p>`, type `<http://example.org/base/Thing>`); RDF4J 5.1.4 rejects the property element ("unqualified property element <p> not allowed") but accepts the node element as type `<http://example.org/base/#Thing>`; Jena 6.3.0/5.2.0 reject both ("Unqualified ... not allowed"); pyoxigraph rejects both ("XML namespaces are required"); rapper rejects both (with misleading messages naming 'RDF' and 'Description').
- Field evidence: apache/jena#2630 (unqualified attributes only), eclipse-rdf4j/rdf4j#841 (attributes); nothing on elements.
- Impact: DIVERGENT-CONSTRUCTED (three behaviours).

### NRDFM-18: constraint-id names an accessor that does not exist
- Source observation: rdf-xml.md, RDFXML-8
- Review: Attribute Events have no base-uri accessor; the element's is the only sensible reading. Editorial, CONFIRMED-NARROW.
- Minimal input: `rdfxml/x08_duplicate_id_two_bases.rdf` (same rdf:ID, same base, one base set on the property element itself)
- Implementations: every parser treats the two as the same IRI `http://example.org/b#x` (element base). They differ only in enforcement: pyoxigraph and RDF4J reject, rapper reports an error and continues, Jena warns, rdflib accepts silently. That difference is about enforcing constraint-id at all, not about this observation.
- Impact: NO-EFFECT for the observation.

### NRDFM-19: parseTypeOtherPropertyElt content
- Source observation: rdf-xml.md, RDFXML-9
- Spec text: "parseTypeOtherPropertyElt ... propertyEltList end-element()" and "All rdf:parseType attribute values other than the strings "Resource", "Literal" or "Collection" are treated as if the value was "Literal". This production matches and acts as if production parseTypeLiteralPropertyElt was matched." (§7.2.20)
- Review: pattern and prose disagree about what content is allowed; the prose intent is clear. CONFIRMED-NARROW. Same text in RDF 1.2 WD §6.2.21.
- Minimal input: `rdfxml/x09_parsetype_other_text.rdf` (text plus an element), `rdfxml/x09b_parsetype_other_props.rdf` (property element content, which fits both readings)
- Implementations: rdflib, RDF4J (with warning), rapper (with warning) give an rdf:XMLLiteral for both; Jena 6.3.0/5.2.0 reject both ("Not a legal value for rdf:parseType: 'Other'"); pyoxigraph 0.5.14 parses both and emits 0 triples.
- Field evidence: none found; no 2014 suite test uses an unknown parseType (grep: only Literal, Resource, Collection).
- Impact: DIVERGENT-CONSTRUCTED. The divergence does not depend on the content mismatch the translator found: Jena and pyoxigraph deviate from the clear "treated as Literal" rule even on content that fits both readings.

### NRDFM-20: `f.string-value` in 7.2.19
- Source observation: rdf-xml.md, RDFXML-10. Editorial (element events have no string-value; `f.subject` intended). The RDF 1.2 WD writes `f.rdf-term`, still not an Element Event accessor. CONFIRMED-NARROW, NOT-TESTED.

### NRDFM-21: the synthetic event of 7.2.18
- Source observation: rdf-xml.md, RDFXML-11
- Review: narrowed. Children of the content get base-uri from their own infoset [base URI] and language from their [parent]'s language (§6.1.2), and every Element Event starts with li-counter 1; so base, language and li-counter are not missing. What is missing is the link: the children's `parent` accessor is the infoset parent (the property element e), not the synthetic rdf:Description, so `e.parent.subject` in their actions literally reads the property element's subject. Intent clear. CONFIRMED-NARROW.
- Minimal input: `rdfxml/x11_resource_lang_li.rdf` (xml:lang and xml:base on the parseType="Resource" element, rdf:li inside)
- Implementations: all six give `_:b ex:q "x"@fr`, `_:b rdf:_1 <http://other.example/d/r>`, `_:b rdf:_2 "y"@fr`.
- Impact: UNIFORM-REPAIR.

### NRDFM-22: reserved names and extensions of the RDF namespace
- Source observation: rdf-xml.md, RDFXML-12 (and 12b)
- Spec text: "Element information items with reserved XML Names ... are not mapped to data model element events. These are all those with property [prefix] beginning with xml" (§6); "it is not permitted to use XML namespaces whose namespace name is the ·RDF namespace IRI· concatenated with additional characters" (§5.1).
- Review: both points are real gaps (fate of content; meaning of "use"). CONFIRMED-NARROW.
- Minimal input: `rdfxml/x12_xml_reserved_element.rdf` (`<xmlfoo:q>`), `x12b_rdfns_extended_declared.rdf` (declared only), `x12c_rdfns_extended_used.rdf` (used as `bad:p`)
- Implementations: x12: all six keep the triple `ex:s <http://example.org/xf#q> "w"`, i.e. none applies the reserved-name rule at all. x12b: rapper 2.0.16 rejects ("Declaring a namespace URI ... is forbidden"), the other five accept. x12c: rapper rejects; rdflib, pyoxigraph, RDF4J, Jena accept and produce predicate `rdf:morep`, a plain violation of §5.1.
- Impact: DIVERGENT-CONSTRUCTED.

### NRDFM-23: nodeID values ending in "."
- Source observation: rdf-xml.md, RDFXML-13
- Review: the 1.1 text is consistent (the label "is a function of" the identifier and "MUST match" BLANK_NODE_LABEL), but the identity function, the obvious choice, breaks on NCNames ending in ".". The mismatch is reported in w3c/rdf-xml#127 "Align blank node ID syntax with Turtle" (open; https://github.com/w3c/rdf-xml/issues/127): "RDF/XML allows to end with a `.`". KNOWN.
- Minimal input: `rdfxml/x13_nodeid_trailing_dot.rdf` (`rdf:nodeID="a."`)
- Implementations: rapper 2.0.16 writes `_:a. <http://example.org/ns#p> _:a. .`; pyoxigraph 0.5.14 serialises the same line. Re-reading that output fails in rapper ("Junk after terminating "."""), Jena riot 6.3.0 ("Expected IRI: Got: [DOT]") and rdflib ("Invalid line") (`rdfxml/out/x13_reparse.txt`). rdflib, RDF4J and Jena relabel and are fine.
- Impact: DIVERGENT-CONSTRUCTED: valid RDF/XML converted to N-Triples by rapper or pyoxigraph cannot be read back.

### NRDFM-24: XML literal form of an empty element
- Source observation: rdf-xml.md, RDFXML-14
- Review: the 2014 test xml-canon/test001 expects `<br></br>` (Exclusive XML Canonicalization form) while the non-normative 7.2.17 uses fn:serialize, whose serialization parameters are not fixed. CONFIRMED-NARROW.
- Minimal input: `rdfxml/x14_xmlliteral_empty_elem.rdf` (`<br/>`)
- Implementations: RDF4J 5.1.4, Jena 6.3.0/5.2.0, rapper: `"<br></br>"`; rdflib 7.2.1: `"<br/>"`; pyoxigraph 0.5.14: `"<br xmlns:rdf=\"...\" xmlns:ex=\"...\"></br>"`. Three different lexical forms, so three non-isomorphic graphs.
- Field evidence: eclipse-rdf4j/rdf4j#6068 (closed 24 Sep 2026; https://github.com/eclipse-rdf4j/rdf4j/issues/6068) reports RDF4J injecting inherited namespace declarations into a bare `<br/>` literal and failing RDF 1.2 suite tests rdf12-xml-an-13/14, which expect `<br></br>`; exactly the form pyoxigraph 0.5.14 still produces here.
- Impact: WRONG-OR-DIVERGENT-REAL.

### NRDFM-25: whitespace inside an empty property element with rdf:resource
- Source observation: rdf-xml.md, RDFXML-15
- Review: emptyPropertyElt has no `ws*`, literalPropertyElt does not allow rdf:resource; the grammar clearly rejects `<ex:p rdf:resource="..."> </ex:p>`, unlike resourcePropertyElt which allows surrounding ws. The strictness is surprising but not contradictory. CONFIRMED-NARROW. Lean `obs_ws_with_resource` encodes the rejection.
- Minimal input: `rdfxml/x15_ws_with_resource.rdf`
- Implementations: rdflib, pyoxigraph, RDF4J, Jena 5.2.0, rapper accept and give the triple; Jena 6.3.0 prints the triple then "ERROR ... Expected empty element after". No 2014 suite test.
- Impact: DIVERGENT-CONSTRUCTED (Jena 6.3.0 vs everyone else, including Jena 5.2.0).

### NRDFM-26: '--02-29' maps to --03-01
- Source observation: xsd-datatypes.md, Observation 1
- Spec text: gMonthDayLexicalMap: "Return ·newDateTime·(absent, ·monthFragValue·(M), ·dayFragValue·(D), absent, absent, absent, tz." newDateTime: "yr be Yr when Yr is not absent, otherwise 1 ... 1. ·normalizeSecond·(yr, mo, da, hr, mi, se) ... 3. Set the ·month· property of dt to absent when Mo is absent, otherwise mo. 4. Set the ·day· property ... otherwise da." normalizeDay: "Repeat until da is positive and not greater than ·daysInMonth·(yr, mo)". (E.3.1, E.3.6, https://www.w3.org/TR/xmlschema11-2/). §3.3.12 permits `--02-29` (Day-of-month Representations; the regular expression accepts it).
- Review: checked step by step: year 1 is not a leap year, daysInMonth(1,2) = 28, so da = 29 becomes mo = 3, da = 1, and steps 3-4 store the normalised mo, da. Appendix E is not marked non-normative, and 3.3.12.2 names gMonthDayLexicalMap as "the ·lexical mapping·". So `"--02-29"` and `"--03-01"` denote the same value by the letter, and the canonical form of `--02-29` is `--03-01`; this contradicts 3.3.12. gDay is not affected (its month defaults to 1, which has 31 days), so only gMonthDay `--02-29` is. CONFIRMED-NORMATIVE.
- Lean: `gMonthDay_feb29_literal` proves the lexical map gives month 3, day 1; faithful to the transcribed algorithm.
- Prior knowledge: XSD 1.1 errata page: none for Part 2. W3C bug 3851 (https://www.w3.org/Bugs/Public/show_bug.cgi?id=3851) inserted normalizeSecond into newDateTime in 2007 to fix 24:00:00; its comments do not mention February 29. W3C bug 3259 (https://www.w3.org/Bugs/Public/show_bug.cgi?id=3259) discusses the prose definition of --02-29, not this mapping. Not found reported.
- Minimal input: `xsd/xpath_values.txt`, `xsd/jena_values.rq`, `xsd/s01_gmonthday.xsd`
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | SaxonC-HE | 13.1 (saxonche 13.1.1) | `string(xs:gMonthDay('--02-29'))` = `--02-29`; eq `--03-01` false |
  | elementpath | 5.1.4 | same |
  | Jena ARQ | 6.3.0 | `"--02-29"^^xsd:gMonthDay = "--03-01"^^xsd:gMonthDay` false |
  | xmlschema | 4.3.2 (XSD 1.0 and 1.1) | `--02-29` valid, `--02-30` invalid |
  | libxml2 | 2.14.6 (lxml 6.2.1) | same |
  | rdflib | 7.2.1 | no value mapping for gMonthDay (value None; `eq` raises) |
- Field evidence: none found.
- Impact: UNIFORM-REPAIR. Only an implementation transcribing Appendix E literally is affected.

### NRDFM-27 .. NRDFM-31, NRDFM-33 .. NRDFM-36, NRDFM-39, NRDFM-44: typos in Appendix E, D.2.2 and 4.3.10.4
- Source observations: xsd-datatypes.md, Observations 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 19.
- One line each: all are evident typos in the printed algorithms, grammar or prose (checked in `spec.txt`, e.g. "greater the {value}" l.4915, gDayLexicalMap's eight-argument Return line l.8222). CONFIRMED-NARROW, not in the errata page ("None integrated"). Observations 6 and 9 are also flagged as "bug" in the comments of the SWI-Prolog XSD implementation `xsd_grammar.pl` (prolog_library_collection, https://eu.swi-prolog.org/pack/file_details/prolog_library_collection/prolog/xsd_grammar.pl?show=src: "Swap letter and numeral", "First return line is erroneous"). Observation 3's literal version contradicts the document's own example (Lean `fractionDigitRemainderSeq_literal_contradicts_example`), still a typo. NOT-TESTED.

### NRDFM-32: dayTimeDurationCanonicalMap
- Source observation: xsd-datatypes.md, Observation 7
- Spec text: "Let s be dt's ·months· ... Return sgn & 'P' & ·duYearMonthCanonicalFragmentMap·(| s |)." (E.2, l.7847-7860)
- Review: evident typo (seconds and the day-time fragment map are meant; months is always 0 for this type). CONFIRMED-NARROW. Lean `dayTimeDurationCanonicalMap_literal_wrong` is faithful.
- Prior knowledge: flagged in SWI-Prolog `xsd_grammar.pl`: "s' should be dt's seconds rather than months. duYearMonthCanonicalFragmentMap should be duDayTimeCanonicalFragmentMap." Not in W3C errata.
- Implementations: SaxonC-HE 13.1 and elementpath 5.1.4 give `PT1H` for `xs:dayTimeDuration('PT1H')`, `P1DT12H` for `PT36H`, `PT0S` for `P0D` (`xsd/out/xpath_*.txt`). Jena 6.3.0 does not canonicalise (`"PT36H"`, `"PT0H"` for a zero difference).
- Impact: UNIFORM-REPAIR.

### NRDFM-37: canonical form of the zero yearMonthDuration
- Source observation: xsd-datatypes.md, Observation 12
- Spec text: "The ·canonical mapping· is that of duration restricted in its range to the ·lexical space· ... Note: The yearMonthDuration value whose ·months· and ·seconds· are both zero has no ·canonical representation· in this datatype since its ·canonical representation· in duration ('PT0S') is not in the ·lexical space· of yearMonthDuration." (§3.4.26.1) against E.2: "·yearMonthDurationCanonicalMap· (ym) ... Return sgn & 'P' & ·duYearMonthCanonicalFragmentMap·(| m |)", which gives 'P0M' (in the lexical space).
- Review: stricter than the translator: it is not only the Note. The normative sentence before it ("canonical mapping is that of duration restricted in its range to the lexical space") already implies the zero value has none, since durationCanonicalMap(0) = 'PT0S'. E.2 defines a different function giving 'P0M'. Two normative definitions disagree on one value. CONFIRMED-NORMATIVE (small consequence: whether 'P0M' is canonical).
- Lean: `yearMonthDuration_zero_canonical` shows both values; faithful.
- Prior knowledge: not found in W3C errata or bugzilla searches. XPath F&O 3.1 (casting rules) prints the zero yearMonthDuration as P0M, which follows E.2.
- Implementations: SaxonC-HE 13.1 and elementpath 5.1.4: `string(xs:yearMonthDuration('P0Y'))` = `P0M`; Jena 6.3.0 prints `"P0Y"` (no canonicalisation); xmlschema 4.3.2 accepts `P0Y`, `P0M` as valid lexical forms.
- Impact: UNIFORM-REPAIR (no tool treats the zero value as lacking a canonical form; the two canonicalising tools use E.2).

### NRDFM-38: dayTimeDuration prose regex vs pattern facet
- Source observation: xsd-datatypes.md, Observation 13
- Review: the prose says "strings in the ·lexical space· of duration which match '[^YM]*[DT].*'", the facet is `[^YM]*(T.*)?`. Restricted to duration's lexical space (which needs at least one field) both select exactly the strings without Y and M fields; the prose is accurate about the result. REFUTED. (xmlschema 4.3.2 accepts P1D, PT1H, -P1DT2H and rejects P, PT, P1Y: `xsd/out/schema_tests.txt`.)

### NRDFM-40: whiteSpace order in the Note
- Source observation: xsd-datatypes.md, Observation 15
- Spec text: "Note: In order of increasing restrictiveness, the legal values for the whiteSpace facet are preserve, collapse, and replace." against the constraint "1 {value} is replace or preserve and the {value} of the parent whiteSpace is collapse" (§4.3.6.4).
- Review: the Note has replace and collapse swapped; the normative constraint is right. Error in a note: CONFIRMED-NARROW.
- Minimal input: `xsd/s15a_ws_collapse_to_replace.xsd`, `xsd/s15b_ws_replace_to_collapse.xsd`
- Implementations: xmlschema 4.3.2 (XSD 1.0 and 1.1) and libxml2 2.14.6 reject collapse → replace and accept replace → collapse.
- Impact: NO-EFFECT.

### NRDFM-41, 42, 43, 45: editorial items in Section 4 and 3.4
- Source observations: xsd-datatypes.md, Observations 16, 17, 18, 20.
- 16: §4.1.6 lists the primitives without QName and NOTATION and says whiteSpace is the only facet "in all cases except string", while 3.3.7.3 and others give explicitTimezone = optional (checked l.3836, l.1506-1898). CONFIRMED-NARROW.
- 17: §4.3.11 "It also has no effect on the values NaN, INF, and -INF." is vacuous for decimal (leftover from precisionDecimal). CONFIRMED-NARROW.
- 18: §4.3.14.3 "A dateTime value V" although the facet applies to all seven date/time primitives. CONFIRMED-NARROW.
- 20: "pattern = \i\c* ∩ [\i-[:]][\c-[:]]*" uses notation not in Appendix G; Appendix A (normative schema, l.6730) gives NCName's own facet `[\i-[:]][\c-[:]]*`, ANDed with Name's pattern by derivation. Clear intent: CONFIRMED-NARROW.
- All NOT-TESTED (no behaviour depends on them).

### NRDFM-46, NRDFM-47: ordered facet
- Source observations: xsd-datatypes.md, Observations 21 and 22.
- 21: the Note states deliberately that ordered is not recomputed; not a defect. REFUTED.
- 22: cases 3.1 and 3.2 of §4.2.1.1 overlap only when all basic members share one primitive whose ordered value is false, and then both give false (an atomic member inherits its primitive's value; an inner union of one primitive gets it via 3.1). No input gives two answers. REFUTED.

### NRDFM-48: minExclusive = maxExclusive
- Source observation: xsd-datatypes.md, Observation 23
- Spec text: "Schema Component Constraint: minExclusive <= maxExclusive: It is an ·error· for the value specified for ·minExclusive· to be greater than the value specified for ·maxExclusive· for the same datatype." (§4.3.8.4), against the strict "minInclusive < maxExclusive" and "minExclusive < maxInclusive", and maxExclusive valid restriction clause 4 ("{value} is less than or equal to the {value} of that minExclusive").
- Review: stricter than the translator's "editorial": the rules are asymmetric. The empty type minExclusive = maxExclusive = 5 is legal in one derivation step and illegal when split over two steps; the equally empty minInclusive = 5, maxExclusive = 5 is illegal. Not a contradiction, and empty value spaces are allowed elsewhere. CONFIRMED-NARROW. Same text in XSD 1.0 Second Edition (not re-fetched; see Not done).
- Minimal input: `xsd/s23a_minEx_eq_maxEx.xsd`, `s23b_minIn_eq_maxEx.xsd`, `s23c_minEx_eq_maxIn.xsd`, `s23d_minEx_eq_maxEx_twosteps.xsd`
- Implementations: xmlschema 4.3.2 (XSD 1.1 and 1.0 modes) and libxml2 2.14.6: s23a accepted (value 5 invalid), s23b, s23c, s23d rejected.
- Impact: FOLLOWS-TEXT.

## Tools and versions

| Tool | Version | Where |
|---|---|---|
| rdflib | 7.2.1 (owlrl run: 7.6.0) | `$DATA/rdf-model/wild/venv`; `$DATA/newdefects/owl-rdf/venv` |
| owlrl | 7.6.2 | `$DATA/newdefects/owl-rdf/venv` |
| pyoxigraph | 0.5.14 | `$DATA/rdf-model/wild/venv` |
| RDF4J Rio RDF/XML | 5.1.4 | jar fetched to `$DATA/newdefects/rdf-more/work/lib`, rest `$DATA/rdf-model/wild/rdf4j/lib`; runner `scripts/RioX.java` |
| Apache Jena riot, infer, arq | 6.3.0, 5.2.0 | `$DATA/rdf-model/wild/jena/ex` |
| Raptor rapper | 2.0.16 | system |
| SaxonC-HE | 13.1 (saxonche 13.1.1) | `$DATA/newdefects/rdf-more/venv` |
| elementpath | 5.1.4 | same venv |
| xmlschema | 4.3.2 | same venv |
| lxml / libxml2 | 6.2.1 / 2.14.6 | same venv |
| OpenJDK | 21.0.11 | system |

Specification sources: saved copies under `$DATA/full/{rdf-schema,rdf-xml,xsd-datatypes}/src/` (identical in text to the live W3C documents fetched 11 Dec 2026); RDF 1.2 Schema and RDF 1.2 XML Syntax Working Drafts (https://www.w3.org/TR/rdf12-schema/, https://www.w3.org/TR/rdf12-xml/, the latter dated 10 Dec 2026) and editor's drafts, saved under `$DATA/newdefects/rdf-more/dl/`.

## Not done

- No Xerces-J (XSD 1.1 build) or Saxon-EE schema validation; schema-level XSD tests used xmlschema and libxml2 only (libxml2 has no XSD 1.1 types).
- No literal-Appendix-E implementation was found to show NRDFM-26 or NRDFM-37 in a real tool; a search of the XSD 1.1 test suite (W3C xsdtests) for `--02-29` gMonthDay cases was not done.
- XSD 1.0 Second Edition text for NRDFM-48 and NRDFM-40 was not re-fetched; "same in XSD 1.0" rests on the libxml2 (XSD 1.0) behaviour and memory of the text.
- RDF/XML: the 2014 test suite was not run in full on the six parsers; the RDF 1.2 RDF/XML test suite (rdf-tests) was not checked for cases covering NRDFM-14, 15, 17, 19, 25.
- Side finding outside scope: elementpath 5.1.4 prints `string(xs:decimal('-0.0'))` as `-0` (Saxon: `0`), and Jena 6.3.0 evaluated `"--02-30"^^xsd:gMonthDay = "--02-30"^^xsd:gMonthDay` to true, suggesting it accepts an invalid gMonthDay; neither was followed up.
