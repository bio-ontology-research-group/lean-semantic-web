# OBO flat file format 1.4, OBO Graphs, SSSOM, BFO 2020: audit of translation observations

## Summary

20 observations reviewed (group `new-obo`, ids NOBO-1 to NOBO-20).

- Verdicts: CONFIRMED-NORMATIVE 4 (NOBO-9, 13, 16, 19); CONFIRMED-NARROW 15; KNOWN 1 (NOBO-20); REFUTED 0.
- Impact classes: UNIFORM-REPAIR 11; DIVERGENT-CONSTRUCTED 4; FOLLOWS-TEXT 1; NO-EFFECT 1; NOT-TESTED 3. No WRONG-OR-DIVERGENT-REAL case was found.
- Status of the documents: the OBO format document is an "Editor's Draft, May 2012" (never a Recommendation; its last change in the repository is 2022-01-17) and the live copy still contains every passage checked here. OBO Graphs is README documentation in a GitHub repository (commit 4cbeffa, same as the saved copy). SSSOM is a community standard whose three specification sections declare themselves normative; its repository HEAD (2026-12-10) still contains all four passages. BFO is ISO/IEC 21838-2 with GitHub release files.
- Results that matter most:
  1. SSSOM: the compatibility table that the specification says implementations MUST apply turns the legacy value `Logical` into `semapv:LogicalMatching`, and the specification's own schema rejects that value. sssom-py 0.4.23 rejects the converted file (NOBO-16).
  2. SSSOM OWL serialisation says nothing about `predicate_modifier: Not`; sssom-py then writes a negated mapping as a positive `EquivalentClasses` axiom that only carries an annotation (NOBO-19).
  3. OBO format: the table that maps a metadata Typedef gives object-property axioms for an annotation property (not OWL 2 DL), and the "inferred axioms" row 2 for `equivalent_to_chain` is unsound. ROBOT avoids both (it ignores row 2 and writes annotations for metadata Typedefs), so there is no harm in practice (NOBO-9, NOBO-13). Most other OBO format observations are typos in the grammar or tables where every parser tested follows the clearly intended reading.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NOBO-1 | `obo-format` Obs 2; OBO flat file format 1.4, section 2.3 (line termination) | EOL ends with one NewLineChar, so CR LF files are not derivable | CONFIRMED-NARROW | none found in oboformat issues | UNIFORM-REPAIR |
| NOBO-2 | `obo-format` Obs 6; OBO flat file format 1.4, sections 3.2 to 3.5 | Grammar has no white space between two adjacent values, guide lines are rejected as printed | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NOBO-3 | `obo-format` Obs 7; OBO flat file format 1.4, section 3.2 (header) | `import-Tag IRI or filepath` lets a bare filepath be a header clause | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NOBO-4 | `obo-format` Obs 8; OBO flat file format 1.4, sections 3.4 and 3.5 | Tag spelled `is-obsolete-BT` instead of `is_obsolete` | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED |
| NOBO-5 | `obo-format` Obs 12; OBO flat file format 1.4, section 2.6 and 2.2.2 | Commas must be escaped but OBOChar has no escape for a comma | CONFIRMED-NARROW | related open issue owlcollab/oboformat 54 | UNIFORM-REPAIR |
| NOBO-6 | `obo-format` Obs 19; OBO flat file format 1.4, sections 5.5 and 5.9.2 | XSD-Type translated like a non-canonical ID gives nonsense datatype IRIs | CONFIRMED-NARROW | related open issues 105 and 142 | UNIFORM-REPAIR |
| NOBO-7 | `obo-format` Obs 20; OBO flat file format 1.4, section 5.2.1 | Annotation assertion for metadata relationship has property and subject swapped | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NOBO-8 | `obo-format` Obs 21; OBO flat file format 1.4, sections 5.6 and 5.8 | `def` row uses T(def) but the vocabulary table only maps `definition` | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NOBO-9 | `obo-format` Obs 24; OBO flat file format 1.4, section 5.4 (inferred axioms) | Row 2 for equivalent_to_chain adds an axiom that does not follow | CONFIRMED-NORMATIVE | none found | NO-EFFECT |
| NOBO-10 | `obo-format` Obs 26; OBO flat file format 1.4, section 5.0.3 (ontology headers) | Generic header row uses T(ID) but a header has no ID | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NOBO-11 | `obo-format` Obs 32; OBO flat file format 1.4, section 5.0.3 (ontology headers) | synonymtypedef row says subsetdef (copy and paste) | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NOBO-12 | `obo-format` Obs 34; OBO flat file format 1.4, section 4.4.2 (header macros) | has-subclass row puts the prefix on the wrong identifier | CONFIRMED-NARROW | none found | NOT-TESTED |
| NOBO-13 | `obo-format` Obs 37; OBO flat file format 1.4, section 5.1 (declarations) | Metadata Typedef is an annotation property but gets object property axioms | CONFIRMED-NORMATIVE | related open issues 152 and 136 | UNIFORM-REPAIR |
| NOBO-14 | `obo-graphs` Obs 1; OBO Graphs README, basic example and owl mapping edges | README edges use `subj`, the schema and Java model use `sub` | CONFIRMED-NARROW | related closed issue geneontology/obographs 4 (rename), README not updated | DIVERGENT-CONSTRUCTED |
| NOBO-15 | `obo-graphs` Obs 2; OBO Graphs README-owlmapping, LogicalDefinitionAxioms | Says axioms go under the meta object, schema and model put them on the graph | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED |
| NOBO-16 | `sssom` Obs 2; SSSOM specification, TSV format, compatibility with pre-1.0 versions | Conversion table yields semapv:LogicalMatching, schema admits only semapv:LogicalReasoning | CONFIRMED-NORMATIVE | none found in issues | DIVERGENT-CONSTRUCTED |
| NOBO-17 | `sssom` Obs 5; SSSOM specification, supporting functions, hashing step 3 | Byte order of the 64-bit hash in hexadecimal is not stated | CONFIRMED-NARROW | issue 436 (hashing, closed) does not mention it | NOT-TESTED |
| NOBO-18 | `sssom` Obs 9; SSSOM specification, TSV format, metadata block | Every metadata line must have the same number of spaces, impossible for nested YAML | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NOBO-19 | `sssom` Obs 11; SSSOM specification, OWL serialisation | No rule for predicate_modifier Not, so a negated mapping becomes a positive axiom | CONFIRMED-NORMATIVE | related open issue 286, closed issue 40 | FOLLOWS-TEXT |
| NOBO-20 | `bfo` Obs 3; BFO 2020 OWL file (ISO 21838-2) and its README | Domain of exists at is entity, no derivation from the CLIF found | KNOWN | related open issues 41 and 123 in BFO-ontology/BFO-2020 | NOT-TESTED |

## Details

General note for the OBO format entries (NOBO-1 to NOBO-13): the saved document is `obo-format/src/obo-syntax.txt` (flattened text of "OBO Flat File Format 1.4 Syntax and Semantics [WORKING DRAFT], Editor's Draft: May 2012", official location https://owlcollab.github.io/oboformat/doc/obo-syntax.html, source repository https://github.com/owlcollab/oboformat). It is a draft, not a W3C Recommendation. By its own words the grammar (sections 2 to 3), the structure rules (4) and the translation tables (5) are the specification; section 8 is "Recommendations (informative)". I fetched the live copy (last change to the file 2022-01-17, commit dabac0e) and checked every passage below: all are unchanged, so none is "fixed". I searched the issue tracker for the relevant words (open and closed); issues are named where found. Tools: ROBOT 1.9.11 (OWL API OBO parser), fastobo 0.14.2 (Rust parser that follows the grammar closely), pronto 2.7.4 (built on fastobo). ROBOT, fastobo and pronto read OBO; only ROBOT writes OWL. All commands are in `semweb_ext/newdefects/new-obo/COMMANDS.md`.

### NOBO-1: CR LF line ends are not derivable from the grammar
- Source observation: `obo-format` Obs 2
- Spec text: "EOL ::= {WhiteSpaceChar} [ QualifierBlock ] {WhiteSpaceChar} [ HiddenComment ] {WhiteSpaceChar} NewLineChar" (saved file `obo-format/src/obo-syntax.txt`, section 2.3; NewlineChar in 2.2.1 is a single character, `\r | \n | U+000A | U+000C | U+000D`)
- Review: with one NewLineChar per EOL, `[Term]` CR LF `id:` does not match `'[Term]' nl id-Tag`, and the LF after an id line would be an empty line inside a frame, which no rule admits. The reading is literal but correct. Against a defect: the intent (any common line ending) is obvious, and OBO files with CR LF are common. Normative grammar, but the fix is clear, so CONFIRMED-NARROW.
- Lean: `crlf_rejected` states exactly this (printed grammar rejects the CR LF frame, LF frame accepted). Faithful.
- Prior knowledge: oboformat issues searched for "newline", "CRLF" (issues 33 and 49 are about other newline problems). No report of this.
- Minimal input: `cases/crlf.obo`, `cases/lf.obo`
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ROBOT convert | 1.9.11 | accepts both; `SubClassOf(<http://purl.obolibrary.org/obo/T_0000002> <http://purl.obolibrary.org/obo/T_0000001>)` (outputs/NOBO-1.robot.txt) |
| fastobo | 0.14.2 | `fastobo OK: frames= 2 header= ['format-version: 1.4', 'ontology: t1']` (outputs/NOBO-1.fastobo-pronto.txt) |
| pronto | 2.7.4 | `pronto OK: terms= ['T:0000001', 'T:0000002'] rels= []` |

- Field evidence: none needed; the parsers accept CR LF.
- Impact class UNIFORM-REPAIR: every parser accepts CR LF although the grammar does not; Windows-edited OBO files are affected only on paper.

### NOBO-2: no white space between adjacent values in the grammar
- Source observation: `obo-format` Obs 6
- Spec text: "treat-xrefs-as-relationship-Tag IDPrefix Rel-ID" (`obo-format/src/obo-syntax.txt`, section 3.2); the same slip occurs in `relationship-Tag Rel-ID Rel-ID` (3.4), `property_value-Tag Relation-ID ID` (3.5) and the synonym rules.
- Review: other productions write `ws` between values (for example `treat-xrefs-as-genus-differentia-Tag IDPrefix ws Rel-ID ws Class-ID`), and the guide's own example in the saved GO.format text is `treat-xrefs-as-relationship: MA homologous_to`, so the omission is a slip. Clear intended reading, hence NARROW.
- Lean: parse theorems on the printed and repaired readings; the printed reading rejects the guide lines. Faithful to the text.
- Prior knowledge: oboformat issue 62 ("Specification section 2.3", about `ws*` and `nl*` notation, comment says "ws issue fixed"); nothing on this rule.
- Minimal input: `cases/hdr.obo`
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ROBOT | 1.9.11 | `Annotation(<http://www.geneontology.org/formats/oboInOwl#treat-xrefs-as-relationship> "MA homologous_to")` (outputs/NOBO-2.robot.txt) |
| fastobo | 0.14.2 | `fastobo OK: frames= 5 header= [... 'treat-xrefs-as-relationship: MA homologous_to']` (outputs/NOBO-2.fastobo-pronto.txt) |
| pronto | 2.7.4 | parses, warning "cannot process `treat-xrefs-as-relationship: MA homologous_to` macro" |

- Field evidence: none needed.
- Impact class UNIFORM-REPAIR: all accept the guide's line.

### NOBO-3: `import-Tag IRI | filepath` precedence
- Source observation: `obo-format` Obs 7
- Spec text: "auto-generated-by-TVP | import-Tag IRI |" followed on the next line by "filepath |" (`obo-format/src/obo-syntax.txt`, section 3.2, header-clause)
- Review: `|` binds weaker than juxtaposition, so `filepath` alone is a header clause, and the last alternative `UnreservedToken ':' ...` suggests the intent was `import-Tag ( IRI | filepath )`. Intended reading is evident. Literal reading would admit any file-path-looking line anywhere in the header. NARROW.
- Lean: `printed_header_absorbs`; depends on `filepath` being a parameter, but the point (a bare alternative) is faithful.
- Prior knowledge: oboformat issues 15, 41, 106 (imports, IRI forms); none on this grammar slip.
- Minimal input: `cases/imp_nocolon.obo` (an import line, then a line `this line has no colon`), `cases/imp_ok.obo`
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ROBOT | 1.9.11 | `INVALID ONTOLOGY FILE ERROR Could not load a valid ontology from file: imp_nocolon.obo` (outputs/NOBO-3.robot.txt) |
| fastobo | 0.14.2 | `fastobo ERROR: SyntaxError expected HeaderClause (<stdin>, line 4)` (outputs/NOBO-3.fastobo-pronto.txt) |
| pronto | 2.7.4 | same error |

fastobo accepts the same header when line 4 is `foo: bar` (outputs/NOBO-3.fastobo-ok.txt).
- Field evidence: none.
- Impact class UNIFORM-REPAIR: the repaired reading is what everyone implements.

### NOBO-4: `is-obsolete-BT`
- Source observation: `obo-format` Obs 8
- Spec text: "relationship-Tag Rel-ID Rel-ID | is-obsolete-BT | replaced_by-Tag Rel-ID" (`obo-format/src/obo-syntax.txt`, section 3.4; also 3.5). Section 3.3 and the tables write `is_obsolete`.
- Review: pure spelling slip in two places; the tag table (4.4) and 5.8 use `is_obsolete`. A literal reader would accept `is-obsolete: true` as a boolean tag. NARROW.
- Lean: grammar-level only; faithful.
- Prior knowledge: oboformat issues searched ("obsolete"): 66, 21, 140 are about other things.
- Minimal input: `cases/obs.obo` (Typedef with `is-obsolete: true`), `cases/obs2.obo` (with `is_obsolete: true`)
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ROBOT | 1.9.11 | hyphen form is an unknown tag: `AnnotationAssertion(<http://www.geneontology.org/formats/oboInOwl#is-obsolete> <http://purl.obolibrary.org/obo/t4#oldrel> "true")`; underscore form: `AnnotationAssertion(owl:deprecated <http://purl.obolibrary.org/obo/t5#oldrel> "true"^^xsd:boolean)` (outputs/NOBO-4.robot.txt, NOBO-4b.robot.txt) |
| fastobo | 0.14.2 | `fastobo ERROR: SyntaxError expected EOI, Comment, or TypedefClause (<stdin>, line 12)` for the hyphen form (outputs/NOBO-4.fastobo-pronto.txt); underscore form parses |
| pronto | 2.7.4 | same error |

- Field evidence: none.
- Impact class DIVERGENT-CONSTRUCTED: ROBOT accepts the hyphen form as an ordinary annotation, fastobo and pronto reject it; neither treats it as the obsolete flag, which is what the literal text would require. Only a document that follows the typo is affected.

### NOBO-5: required escape for commas cannot be written
- Source observation: `obo-format` Obs 12
- Spec text: "Note that commas and square brackets in the xref need to be escaped." (`obo-format/src/obo-syntax.txt`, section 2.6). Grammar: "OBOChar ::= '\:' | '\"' | '\!' | '\' Alpha-Char | ( UniCodeChar - (NewLineChar | '\') )" (2.2.2). Prose in 2.2.2: "An OBOChar is either any non-newline unicode character, or a unicode character escaped by a backslash."
- Review: the prose of 2.2.2 and the guide's escape table (which lists `\,` and `\\`, and carries the note "this section needs to be brought in line with the formal spec") say any character can be escaped; the grammar admits only four escapes plus backslash-letter. So the grammar contradicts the surrounding prose; the prose gives the intended reading. NARROW.
- Lean: `xref_comma_escape`, `obochar_never_backslash`; faithful to the grammar.
- Prior knowledge: oboformat issue 54 "OBO format parser has problems with a comma in xref" (open, https://github.com/owlcollab/oboformat/issues/54): OWL API chose to accept unescaped commas in solitary `xref:` and escape on output, "Task: Change specs to reflect this behavior". Related, not the same point (this one is about the grammar having no `\,`). Section 8.1.4 of the draft says "When writing solitary 'xref' tags, the comma character should be escaped."
- Minimal input: `cases/xrefesc.obo` (`def: "d" [A:1\,2, B:3, C:back\\slash]`)
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ROBOT | 1.9.11 | `Annotation(<http://www.geneontology.org/formats/oboInOwl#hasDbXref> "A:1,2")` (outputs/NOBO-5.robot.txt); backslash pair becomes one backslash |
| fastobo | 0.14.2 | `fastobo clause: def: "d" [A:1,2, B:3, C:back\\slash]` (outputs/NOBO-5.fastobo-pronto.txt), keeps two backslashes |
| pronto | 2.7.4 | `pronto definition xrefs: ['C:back\\\\slash', 'A:1,2', 'B:3']` |

- Field evidence: issue 54 above (ChEBI xref with an unescaped comma).
- Impact class UNIFORM-REPAIR for `\,` (all three accept and unescape it). The tools differ on `\\` (ROBOT unescapes, fastobo and pronto keep both characters): a small constructed divergence.

### NOBO-6: XSD-Type translated by the identifier rule
- Source observation: `obo-format` Obs 19
- Spec text: "NonCanonical-Prefixed-ID T^prefix(Any-IDPrefix) '#' Any-LocalID" (`obo-format/src/obo-syntax.txt`, section 5.9.2); XSD-Type is used in `property_value-Tag Relation-ID ws ( QuotedString ws XSD-Type | ID )` (3.3). Only RO and BFO are predeclared as ID spaces (5.9.1).
- Review: `xsd:string` is a non-canonical prefixed ID (the local part is not digits) and has no idspace, so literally it becomes `http://purl.obolibrary.org/obo/xsd_#string`, not the XSD datatype. 5.5 and 5.6 then use `T^literal(Value XSD-Type)` without defining it. The prefix list in 5.0.4 (xsd predeclared) applies to owl-axioms only. Intended reading clear. NARROW.
- Lean: faithful at the translation level.
- Prior knowledge: oboformat issues 105 ("Improve management of property values datatypes", open) and 142 are in the same area; none reports this.
- Minimal input: `cases/hdr.obo` (property_value with `xsd:string` and `xsd:integer`)
- Implementations: ROBOT 1.9.11: `AnnotationAssertion(<http://example.org/q> <http://purl.obolibrary.org/obo/T_0000001> "5"^^xsd:integer)` and the `xsd:string` value as a plain literal `"hello"` (outputs/NOBO-6.robot.txt). fastobo and pronto do not translate to OWL.
- Field evidence: none.
- Impact class UNIFORM-REPAIR (one translator tested; it expands xsd correctly).

### NOBO-7: swapped arguments in the metadata relationship row
- Source observation: `obo-format` Obs 20
- Spec text: "on condition: is_metadata_tag(true) ∈ TypedefFrames[Rel-ID] AnnotationAssertion(T(Qualifiers) T(Class-ID) T(Rel-ID) T(Target-Class-ID) )" (`obo-format/src/obo-syntax.txt`, section 5.2.1)
- Review: OWL syntax is AnnotationAssertion(property subject value). The Typedef version in 5.5 has the property first (`AnnotationAssertion(T(Qualifiers) T(MetaRel-ID) T(Rel-ID) T(TargetRel-ID) )`), so the 5.2.1 row is inconsistent with it. Typo, clear intent. NARROW.
- Lean: faithful (translated with Rel-ID as property).
- Prior knowledge: none found.
- Minimal input: `cases/hdr.obo` (`relationship: md T:0000002`, md a metadata Typedef)
- Implementations: ROBOT 1.9.11: `AnnotationAssertion(<http://purl.obolibrary.org/obo/t2#md> <http://purl.obolibrary.org/obo/T_0000001> <http://purl.obolibrary.org/obo/T_0000002>)` (outputs/NOBO-7.robot.txt), property first.
- Field evidence: none.
- Impact class UNIFORM-REPAIR (one tool).

### NOBO-8: `def` against `definition`
- Source observation: `obo-format` Obs 21
- Spec text: "AnnotationAssertion(T(ann(Xrefs Qualifiers)) T(def) T(ID) T(String))" (`obo-format/src/obo-syntax.txt`, section 5.6); the vocabulary table in 5.8 has a row for `definition` (obo:IAO_0000115) and none for `def`.
- Review: without a row, T(def) is undefined; the generic row of 5.6 would give an ontology-relative IRI. Intended reading: `def` maps to the IAO definition property. NARROW.
- Lean: faithful.
- Prior knowledge: none found.
- Minimal input: `cases/hdr.obo` (`def: "a definition" [X:1]`)
- Implementations: ROBOT 1.9.11: `AnnotationAssertion(Annotation(<http://www.geneontology.org/formats/oboInOwl#hasDbXref> "X:1") <http://purl.obolibrary.org/obo/IAO_0000115> <http://purl.obolibrary.org/obo/T_0000001> "a definition")` (outputs/NOBO-8.robot.txt).
- Field evidence: none.
- Impact class UNIFORM-REPAIR (one tool).

### NOBO-9: inferred-axioms row 2 is unsound
- Source observation: `obo-format` Obs 24
- Spec text: "equivalent_to_chain(Rel1-ID Rel2-ID Qualifiers) is_transitive(Rel1-ID) SubObjectPropertyOf(ObjectPropertyChain( T(Rel-ID) T(Rel1-ID) ) T(Rel-ID) )" (`obo-format/src/obo-syntax.txt`, section 5.4). The text introduces the rows as "We can do some inference as part of translation".
- Review: let R = R1 o R2 (the meaning of equivalent_to_chain) and R1 transitive. Then R1 o R = R1 o R1 o R2, contained in R, so the sound axiom is `ObjectPropertyChain(T(Rel1-ID) T(Rel-ID)) -> T(Rel-ID)`. The printed row composes in the other order: R o R1 contained in R. Counter-model: R1 = {(0,1),(2,3)} (transitive), R2 = {(1,2)}, R = {(0,2)}; (0,2) in R and (2,3) in R1 but (0,3) is not in R. I re-derived this by hand and it is the one in the Lean theorem. Row 1 (R2 transitive) is sound. The claim in the text is that these axioms are inferred; the printed one is not entailed, so it changes the meaning of the ontology if added. The section is a normative part of the translation (sections 5 is the translation T). CONFIRMED-NORMATIVE.
- Lean: `inferred_row2_printed_unsound` (counter-model on naturals, `EquivChain` is full equivalence, so it holds for the strong reading) and `inferred_row2_repaired_sound`. Faithful.
- Prior knowledge: oboformat issues searched for "equivalent_to_chain": nothing. The text refers to a prover9 file that was not available to me.
- Minimal input: `cases/chain.obo` (r = chain of r1 (transitive) and r2)
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ROBOT | 1.9.11 | only the chain axiom, no section 5.4 axiom: `SubObjectPropertyOf(Annotation(<http://purl.obolibrary.org/obo/IAO_isReversiblePropertyChain> "true") ObjectPropertyChain(<http://purl.obolibrary.org/obo/t3#r1> <http://purl.obolibrary.org/obo/t3#r2>) <http://purl.obolibrary.org/obo/t3#r>)` (outputs/NOBO-9.robot.txt) |
| pronto | 2.7.4 | `NotImplementedWarning: cannot process `equivalent_to_chain: r1 r2` macro` (outputs/NOBO-9.fastobo-pronto.txt) |
| fastobo | 0.14.2 | parses, no semantics |

- Field evidence: none; no tool implements the row.
- Impact class NO-EFFECT: the unsound axiom is not generated by the tools tested. I did not run a reasoner on the counter-model (the argument is a two-line check and the Lean proof covers it).

### NOBO-10: generic header row uses an ID that does not exist
- Source observation: `obo-format` Obs 26
- Spec text: "<Tag>(String Qualifiers) AnnotationAssertion(T(Qualifiers) T(<Tag>) T(ID) T(String))" (`obo-format/src/obo-syntax.txt`, section 5.0.3)
- Review: a header has no id tag, so T(ID) has no referent. The natural reading is an ontology annotation. NARROW.
- Lean: faithful (ontology IRI chosen as subject by the translator, which is one repair among two).
- Prior knowledge: oboformat issue 116 "OWL axioms semantics need clarification" is unrelated; none found.
- Minimal input: `cases/hdr.obo` (`custom-header-tag: some value`, `remark: a remark`)
- Implementations: ROBOT 1.9.11: `Annotation(<http://www.geneontology.org/formats/oboInOwl#custom-header-tag> "some value")` and `Annotation(rdfs:comment "a remark")` (ontology annotations, outputs/NOBO-10.robot.txt).
- Field evidence: none.
- Impact class UNIFORM-REPAIR (one tool; the repair differs from the translator's "annotation assertion on the ontology IRI", but both are harmless).

### NOBO-11: synonymtypedef row says subsetdef
- Source observation: `obo-format` Obs 32
- Spec text: "synonymtypedef(ID String [Scope]) AnnotationProperty(T(ID)) SubAnnotationPropertyOf( T(ID) T(subsetdef) )" (`obo-format/src/obo-syntax.txt`, section 5.0.3). The 5.8 table maps `synonymtypedef` to oboInOwl:SynonymTypeProperty.
- Review: copy and paste from the subsetdef row, contradicted by 5.8. NARROW.
- Lean: faithful.
- Prior knowledge: oboformat issue 36 "The names of the synonymtypedefs get duplicated" (closed) concerns round trips only.
- Minimal input: `cases/hdr.obo`
- Implementations: ROBOT 1.9.11: `SubAnnotationPropertyOf(<http://purl.obolibrary.org/obo/t2#mysyn> <http://www.geneontology.org/formats/oboInOwl#SynonymTypeProperty>)` (outputs/NOBO-11.robot.txt).
- Field evidence: none.
- Impact class UNIFORM-REPAIR (one tool).

### NOBO-12: has-subclass macro row
- Source observation: `obo-format` Obs 34
- Spec text: "treat-xrefs-as-has-subclass(Prefix) xref(Prefix:B) ∈ Frame[A] is_a(Prefix:A) ∈ Frame[B]" (`obo-format/src/obo-syntax.txt`, section 4.4.2)
- Review: A is a frame id, so `Prefix:A` puts a prefix on the wrong identifier; B carries the prefix and the clause belongs to the frame of Prefix:B. The reverse-genus-differentia row has the same pattern plus an unbound `X:`. The intended meaning (B is_a A) is clear from "has-subclass". NARROW.
- Lean: `has_subclass_readings`; faithful.
- Prior knowledge: oboformat issue 2 "xref-differentiation" (closed) introduced the macros; no report of the table slip.
- Minimal input: `cases/hdr.obo` (header `treat-xrefs-as-has-subclass: HP`, a frame with `xref: HP:0000009`)
- Implementations: ROBOT 1.9.11 does not expand the macro: the output contains only `Annotation(<http://www.geneontology.org/formats/oboInOwl#treat-xrefs-as-has-subclass> "HP")` and no subclass axiom for HP:0000009 (outputs/NOBO-12.robot.txt). pronto 2.7.4: warning "cannot process `treat-xrefs-as-has-subclass: HP` macro".
- Field evidence: none.
- Impact class NOT-TESTED: none of the installable tools implement header macro expansion, so the two readings cannot be compared.

### NOBO-13: metadata Typedef typing
- Source observation: `obo-format` Obs 37
- Spec text: "AnnotationProperty(T(Rel-ID)) T^P(Clause-1)..P^C(Clause-n)" (`obo-format/src/obo-syntax.txt`, section 5.1, row for `is_metadata_tag(true)`). The T^P rows of 5.4 give `TransitiveObjectProperty`, `ObjectPropertyDomain`, `SubObjectPropertyOf` and so on.
- Review: a metadata Typedef is declared as an annotation property but every Typedef clause (domain, range, is_a, is_transitive, ...) is translated into an object-property axiom on the same IRI. That is not OWL 2 DL (no punning between property kinds), while the text says T translates into OWL DL ("a fragment of OWL DL", section 5). Example: a metadata Typedef with `domain:` or `is_transitive: true`. Section 4.2 forbids a metadata Typedef only in intersection_of, not elsewhere. Two readings are possible (drop such clauses or turn them into annotations); the text picks neither. CONFIRMED-NORMATIVE (a normative claim, "translates to OWL DL", is false for these inputs). I checked the DL violation directly.
- Lean: `metadata_typedef_typing` (uses `is_a` on a metadata Typedef, giving SubObjectPropertyOf on an annotation property). Faithful.
- Prior knowledge: oboformat issue 152 "Roundtrip to annotation properties does not work" (open, https://github.com/owlcollab/oboformat/issues/152), 136 and 135 (1.6 proposals to give annotation properties domain, range, is_a) and 147 (subAnnotationPropertyOf for is_a between Typedefs) show the area is unsettled; none states the typing clash.
- Minimal input: `cases/hdr.obo` (metadata Typedef `md` with `is_transitive: true` and `domain:`), `cases/metadata_typing_literal.ofn` (what the literal rules give)
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ROBOT convert | 1.9.11 | no object-property axiom: `AnnotationAssertion(<http://www.geneontology.org/formats/oboInOwl#is_transitive> <http://purl.obolibrary.org/obo/t2#md> "true"^^xsd:boolean)` and an `oboInOwl:domain` annotation (outputs/NOBO-13.robot.txt) |
| ROBOT validate-profile DL | 1.9.11 | on the literal output: `Cannot pun between properties: <http://example.org/t#md> [TransitiveObjectProperty(<http://example.org/t#md>) ...` (outputs/NOBO-13.robot-profile.txt) |

- Field evidence: none beyond the issues above.
- Impact class UNIFORM-REPAIR (one converter tested; it deviates from the literal rule in a sensible way). Who is affected: only a converter that follows the table literally.

### NOBO-14: README edges use `subj`
- Source observation: `obo-graphs` Obs 1
- Spec text: `"subj" : "UBERON:0002102",` (saved file `obo-graphs/src/README.md`, first example and "Basic OBO Graphs"; also the `==>` edges in `README-owlmapping.md`, which write `- subj: C`)
- Status: the documents are README files of the repository geneontology/obographs (saved copy is commit 4cbeffa, still the HEAD on 2026-11-04). They are documentation, not a standard text; the JSON schema `schema/obographs-schema.json` is the formal artefact. Edge in the schema, examples (`examples/basic.json`) and the Java model (`AbstractEdge.java`, property order `sub, pred, obj, meta`) uses `sub`.
- Review: the README examples disagree with the schema and every example file; the README itself writes `sub` in its allValuesFromEdges example. Clear intended reading, repository documentation. NARROW.
- Lean: `readmeCore_subj_lost` (README document decoded with the schema's names has no subject). Faithful.
- Prior knowledge: geneontology/obographs issue 4 "s/subj/sub/" (closed 2016-09-02, https://github.com/geneontology/obographs/issues/4, "currently inconsistent with bbop-graphs"): the rename was made but these README passages still say `subj` at the saved commit and at HEAD.
- Minimal input: `cases/readme_subj.json`, `cases/schema_sub.json`
- Implementations:

| Tool | Version | Result |
|---|---|---|
| jsonschema against the repository schema | 4.26.0 | `cases/readme_subj.json schema: VALID` (outputs/NOBO-14.jsonschema-obographspy.txt) |
| obographs (Python) | 0.1.0 | `ValidationError 1 validation error for GraphDocument | graphs.0.edges.0.sub | Field required` for the README form; the `sub` form gives `edges: [('UBERON:0002102', 'is_a', 'UBERON:0002101')]` |

The Java reference implementation was only read, not run (source `AbstractEdge.java`).
- Field evidence: none beyond issue 4.
- Impact class DIVERGENT-CONSTRUCTED: the schema accepts the README document (unknown members are allowed) while a reader that requires the subject rejects it. Whoever copies the README example gets edges without subject.

### NOBO-15: logicalDefinitionAxioms "under the meta object"
- Source observation: `obo-graphs` Obs 2
- Spec text: "All logical definitions go in a logicalDefinitionAxioms array object, placed immediately under the meta object" (saved file `obo-graphs/src/README-owlmapping.md`, section "LogicalDefinitionAxioms")
- Status: repository README (see NOBO-14); the line is unchanged at HEAD.
- Review: the schema has `logicalDefinitionAxioms` as a member of Graph (line 223 of the schema), the example `examples/logicalDefinitionTest.json` puts it on the graph, and the Java `AbstractGraph.java` lists it in the graph's property order and not in Meta. The sentence was copied from the synonyms section where "under the meta object" is right. NARROW.
- Lean: the choice is recorded in the coverage file; no theorem needed.
- Prior knowledge: obographs issues about logicalDefinitionAxioms (75, 89, 96) concern other points; no report of the placement wording.
- Minimal input: `cases/lda_in_graph.json` (example file), `cases/lda_in_meta.json` (same axioms placed under `meta`)
- Implementations: obographs (Python) 0.1.0: `cases/lda_in_graph.json ... graph-level logical definition axioms read: 1` and `cases/lda_in_meta.json ... graph-level logical definition axioms read: 0`, without any error (outputs/NOBO-15.jsonschema-obographspy.txt). The jsonschema check could not be used: the schema refers to `urn:jsonschema:...:Meta`, which does not resolve (`INVALID Unresolvable: ...`), a separate small defect of the schema file that I did not follow up.
- Field evidence: none.
- Impact class DIVERGENT-CONSTRUCTED: following the README literally loses the axioms silently in the tool tested.

### NOBO-16: legacy `Logical` converts to a value the schema rejects
- Source observation: `sssom` Obs 2
- Spec text: "Upon encountering a `match_type` slot, implementations supporting pre-1.0 versions MUST silently transform it into a `mapping_justification` slot" and the table row `Logical` to `semapv:LogicalMatching` (saved file `sssom/src/dev/spec-formats-tsv.txt`, section "Compatibility with pre-1.0 versions"; the schema pattern is in `sssom/src/sssom_schema.yaml` line 478 and lists `semapv:LogicalReasoning`, not `LogicalMatching`)
- Status: SSSOM specification, community standard maintained at https://github.com/mapping-commons/sssom. The intro of the specification states that the data model, serialisation formats and supporting sections "are normative", so the compatibility section is normative, though the legacy support is a MAY ("MAY additionally accept to parse files that were compliant to a previous version") with a MUST for the transformation once supported. HEAD (2026-12-10) still has the table row and the schema pattern as above.
- Review: two normative statements contradict each other: the table value is not admitted by the schema's pattern for `mapping_justification`. The other five legacy values convert to admitted values. Possible explanations: the vocabulary term is named `LogicalReasoning` and the table is stale, or the reverse. Observable consequence on a concrete input, below. CONFIRMED-NORMATIVE.
- Lean: `legacy_logical_not_admitted`. Faithful (it checks the table and the pattern separately).
- Prior knowledge: issues of mapping-commons/sssom searched for "match_type" and "LogicalMatching": no report found. The semapv vocabulary page could not be fetched here (w3id.org returned no usable page), so which of the two names the vocabulary really defines is unchecked.
- Minimal input: `cases/legacy_logical.sssom.tsv` (column `match_type`, value `Logical`), `cases/converted_logical.sssom.tsv` (the conversion the table prescribes), `cases/reasoning.sssom.tsv` (with `semapv:LogicalReasoning`)
- Implementations:

| Tool | Version | Result |
|---|---|---|
| sssom-py `sssom validate` | 0.4.23 (sssom-schema 1.1.0a6) | converted file: `Error: Your mapping set has 1 validation error:` and `'semapv:LogicalMatching' does not match '^semapv:(MappingReview|...` (outputs/NOBO-16.sssom-py.txt); the `LogicalReasoning` file validates silently |
| sssom-py | 0.4.23 | does not implement the conversion: legacy file gives `No attr for match_type [1 instances]` |
| SSSOM-Java (sssom-core 1.13.2, source read only) | 1.13.2 | `MatchTypeConverter.java` maps `Logical` to `semapv:LogicalMatching` (source, not run) |

- Field evidence: none found.
- Impact class DIVERGENT-CONSTRUCTED: the specification's own conversion produces a file that the specification's own validator rejects; sssom-py skips the conversion, the Java library follows the table. Affects people converting pre-1.0 mapping sets with `Logical` rows.

### NOBO-17: byte order of the hash in hexadecimal
- Source observation: `sssom` Obs 5
- Spec text: "Encode the hash computed in step 2 into uppercase hexadecimal, also known as" (saved file `sssom/src/dev/spec-support-hashing.txt`, "Step 3: Encode the hash into a hexadecimal string"; the sentence continues "Base16 encoding as defined in RFC 4648")
- Status: normative section of the SSSOM specification (same status as NOBO-16). The Example and Test vectors sections say "This section is not normative".
- Review: FNV-1a 64 yields a 64-bit number; Base16 of a byte string and hexadecimal of a number differ in byte order. The text speaks of encoding "the hash" and RFC 4648 encodes bytes, but does not say how the number becomes bytes. I recomputed the spec's example S-expression: the number written as an integer in hexadecimal gives `31307805B02F440A`, the little-endian byte string gives `0A442FB005783031`, which is what the example and the second test vector (`97170EB542E9AE8F`) show. The intended reading is fixed by the examples. NARROW.
- Lean: `hash_example`, `hash_example_big_endian`. Faithful.
- Prior knowledge: issue 436 "Define a standard hashing procedure" (closed) and 561, 563 (hashing of extensions, closed); no report of the byte order. The word "endian" occurs in no issue found.
- Minimal input: `cases/fnv.py`
- Implementations: independent Python computation: `integer as hex (big-endian): 31307805B02F440A`, `little-endian bytes hex   : 0A442FB005783031` (outputs/NOBO-17.python-fnv.txt). sssom-py 0.4.23 has no hashing code. SSSOM-Java `MappingHasher.fnv64` documents "an array of bytes in little endian" (source read, not run; sssom-core 1.13.2).
- Field evidence: none.
- Impact class NOT-TESTED: no runnable implementation of the hash was available (sssom-py lacks it; the Java library was only read). The two readings differ for the same input, as shown by the computation, but no implementation was observed choosing the wrong one.

### NOBO-18: "same number of space characters" in the metadata block
- Source observation: `sssom` Obs 9
- Spec text: "if so, every line MUST have the same number of space characters" (saved file `sssom/src/dev/spec-formats-tsv.txt`, "Metadata block")
- Status: normative SSSOM TSV section; unchanged at HEAD.
- Review: the metadata block is YAML; nested mappings such as `curie_map` need deeper indentation on their continuation lines, and every example in the specification (and in the saved test files) indents the prefixes by two spaces under `#curie_map:`. The MUST literally forbids nested block YAML. The intent is obviously to allow a uniform margin after `#`. NARROW.
- Lean: choice documented in the coverage file ("at least the first line's number of spaces, removed").
- Prior knowledge: none found.
- Minimal input: `cases/reasoning.sssom.tsv` (nested `#curie_map:` and `#  UBERON: ...`), `cases/flowyaml.sssom.tsv` (flow style, same margin on every line)
- Implementations: sssom-py 0.4.23 reads both and yields the same mapping (`"subject_id": "FBbt:00001234"`, outputs/NOBO-18.sssom-py.txt).
- Field evidence: all published SSSOM files use the nested form.
- Impact class UNIFORM-REPAIR (one implementation tested).

### NOBO-19: OWL serialisation has no rule for negated mappings
- Source observation: `sssom` Obs 11
- Spec text: "SubclassOf(meta, S, P some O)" and "| owl:equivalentClass | EquivalentClass(meta, S, O) |" (saved file `sssom/src/dev/spec-formats-owl.txt`)
- Status: normative serialisation section of the SSSOM specification; unchanged at HEAD (the printed names also unchanged).
- Review: (a) `SubclassOf` and `EquivalentClass` are not OWL functional syntax names, a typo with clear meaning; (b) the page says that all metadata slots become axiom annotations but gives no case for `predicate_modifier: Not`, whose meaning in the data model is "Negates the predicate" (schema, `predicate_modifier_enum`). A literal reading therefore asserts the positive axiom with an annotation that most OWL consumers ignore. Part (b) has observable consequences on the OWL side: a reasoner will infer equivalence from a mapping that states non-equivalence. CONFIRMED-NORMATIVE (omission with a wrong result on a concrete input).
- Lean: `negated_mapping_asserts`. Faithful to the literal reading.
- Prior knowledge: mapping-commons/sssom issue 40 "Negated mappings and the standardisation of mapping predicate modifiers" (closed) and 148; issue 286 "Schema does not clearly prescribe how to interpret SSSOM in OWL" (open, https://github.com/mapping-commons/sssom/issues/286). None reports this negation case in the OWL page by name.
- Minimal input: `cases/negated.sssom.tsv` (two mappings with `owl:equivalentClass`, the second with `predicate_modifier: Not`)
- Implementations:

| Tool | Version | Result |
|---|---|---|
| sssom-py `convert -O owl` | 0.4.23 | negated row: `FBbt:00001235 a owl:Class ; owl:equivalentClass UBERON:0005679 .` plus an `owl:Axiom` annotated `sssom:predicate_modifier sssom:NegatedPredicate` (outputs/NOBO-19.sssom-py.owl.ttl) |
| ROBOT convert of that file | 1.9.11 | `EquivalentClasses(Annotation(sssom:mapping_justification semapv:ManualMappingCuration) Annotation(sssom:predicate_modifier sssom:NegatedPredicate) <http://purl.obolibrary.org/obo/FBbt_00001235> <http://purl.obolibrary.org/obo/UBERON_0005679>)` (outputs/NOBO-19.robot.txt) |

- Field evidence: none found on real data (I did not search mapping sets for `Not` rows).
- Impact class FOLLOWS-TEXT: the reference Python tool does what the text literally says, and the result contradicts the meaning of the modifier. Affects anyone merging SSSOM-derived OWL into an ontology that has negated mappings.

### NOBO-20: domain of `exists at` is `entity`
- Source observation: `bfo` Obs 3
- Spec text: "ObjectPropertyDomain(<http://purl.obolibrary.org/obo/BFO_0000108> <http://purl.obolibrary.org/obo/BFO_0000001>)" (saved file `bfo/src/21838-2/owl/bfo-core.ofn`); "axioms in BFO OWL are valid just in case they are provable from one of the stronger BFO implementations" (`bfo/src/21838-2/README.md`)
- Status: BFO 2020 (ISO/IEC 21838-2) release files in https://github.com/BFO-ontology/BFO-2020, commit bd1fb61 = HEAD at 2026-10-06 and still the same axiom. The README rule is a statement about how the OWL file is to be read.
- Review: in the CLIF files `entity` is only a unary predicate implied by instantiating continuant or occurrent ([vgn-1], `universal-declaration.cl`); `exists-at` gives particular and an instantiated universal ([oap-1], [bee-1], `existence-instantiation.cl`). I looked for an axiom that every universal (or every particular) is subsumed by continuant or occurrent and found none, but I did not prove that no derivation exists and I have no model of the whole theory with a stray universal. So the observation is not established. The same mismatch is already discussed by the BFO maintainers.
- Lean: `bfo_core_owl_entailed` proves 191 of 192 axioms and leaves position 30 open; faithful, and the axiom is neither proved nor refuted.
- Prior knowledge: BFO-ontology/BFO-2020 issue 41 "domain of exists_at not well aligned with its Elucidation" (open, https://github.com/BFO-ontology/BFO-2020/issues/41; maintainers: "entity" in BFO is particular or universal, in OWL the domain of discourse does not contain classes) and issue 123 "The comment for [vgn-1] is a bit more inadequate" (open, https://github.com/BFO-ontology/BFO-2020/issues/123: "I'm glad you agree that the vegan axiom is inadequate"). These concern the same axiom and vgn-1, not non-derivability as such, hence KNOWN (partial) rather than a new finding.
- Minimal input: none.
- Implementations: not tested: no theorem prover (Prover9, Vampire, E) is installed and the repository's satisfying model was not used.
- Field evidence: only the issues above.
- Impact class NOT-TESTED.

## Tools and versions

- ROBOT 1.9.11 (`$DATA/vocabularies/wild/jars/robot.jar`, earlier round), OpenJDK 21.0.11, `-Xmx2g`.
- Python 3.12.12 venv in `$DATA/semweb-audit-scratch/newdefects/new-obo/venv`: fastobo 0.14.2, pronto 2.7.4, sssom 0.4.23 (sssom-schema 1.1.0a6, linkml 1.12.1, linkml-runtime 1.12.1), obographs 0.1.0, pydantic 2.14.4, jsonschema 4.26.0, rdflib 7.6.0.
- Sources read (not run): SSSOM-Java sssom-core 1.13.2 (`MappingHasher.java`, `MatchTypeConverter.java`, from Maven Central sources jar); geneontology/obographs `AbstractEdge.java`, `AbstractGraph.java`, `AbstractMeta.java` at HEAD.
- Live documents compared: owlcollab.github.io/oboformat/doc/obo-syntax.html (fetched 2026-12-12), mapping-commons/sssom `src/docs` at HEAD 0e4a95d, geneontology/obographs HEAD 4cbeffa, BFO-ontology/BFO-2020 HEAD bd1fb61. Issues were found with `gh search issues` (read only).

## Not done

- No reasoner run on the NOBO-9 counter-model (the argument is two lines plus the Lean proof).
- No tool implements the header macros (NOBO-12) or the hashing (NOBO-17, only the Java source was read), and no prover was available for NOBO-20.
- The Java reference implementations (obographs-core, SSSOM-Java) were read, not run: their dependencies were not installed to stay within the disk limit.
- The semapv vocabulary could not be fetched, so whether `semapv:LogicalMatching` exists there is unchecked (NOBO-16).
- The mapping sets and OBO files in the wild were not searched for instances of these defects; "Field evidence" is therefore mostly empty.
- An early test run of pronto on a file with an `import:` of example.org tried to download it and received HTTP 403; the file `cases/imp_ok.obo` should not be passed to pronto or ROBOT again. No personal or project data was sent.
