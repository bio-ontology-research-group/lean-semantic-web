# RDFa Core 1.1 (Third Edition) and HTML+RDFa 1.1: audit of translation observations

## Summary

24 observations. Verdicts: CONFIRMED-NORMATIVE 0, CONFIRMED-NARROW 24 (of which the Example 123 part of NRDFA-17 is also KNOWN, an erratum), REFUTED 0. No observation reaches CONFIRMED-NORMATIVE because for each one the intended reading is clear from other text and every tested processor uses it.
Impact classes (tested: 1, 2, 5, 6, 9, 10, 14): UNIFORM-REPAIR 5 (1, 2, 5, 6, 9), DIVERGENT-CONSTRUCTED 1 (10), FOLLOWS-TEXT 1 (14, one processor only), NO-EFFECT 0; the other 17 NOT-TESTED (editorial, or no behavioural difference conceivable).
What matters most: (1) Observations 1 and 2 are real gaps in the literal processing sequence (lists at document level; `@vocab` on a bare element), but pyRdfa3, rdf-rdfa and rdfa-streaming-parser all give the intended output, so the text is wrong and practice is consistent. (2) Observation 14 is a true contradiction between the informative Appendix B.1 ("any string", advises "true") and the normative Section 9 ("MUST be an absolute IRI"); the only processor that reads this predicate (Ruby rdf-rdfa) accepts any string. (3) Observation 10 (`datatype="_:d"`) is the only case where processors differ: pyRdfa3 emits a literal with a bogus datatype, the other two a plain literal.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NRDFA-1 | RDFa Core 7.5 | Starting at the document object drops lists whose subject is the document | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NRDFA-2 | RDFa Core 7.5 step 13 | Skip case drops `@vocab` of a bare element | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NRDFA-3 | 7.5 step 14 | "current subject" undefined in 7.2 | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-4 | 7.5 steps 5, 6 | `@about` present but evaluating to nothing | CONFIRMED-NARROW | none found | NOT-TESTED (ruby warns "Malformed IRI" and skips) |
| NRDFA-5 | 7.5 step 2 | Empty `@vocab`: usesVocabulary triple or not | CONFIRMED-NARROW | none found | UNIFORM-REPAIR (no triple, all three) |
| NRDFA-6 | 7.5 step 11 | Language on plain literal listed after last bullet | CONFIRMED-NARROW | none found | UNIFORM-REPAIR (language kept, all three) |
| NRDFA-7 | 7.2/7.5 source | Commented-out lines leave orphan `-->` | CONFIRMED-NARROW (editorial) | none found | NOT-TESTED |
| NRDFA-8 | 7.5 step 14 | "equivalent list": identity or IRI | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-9 | 7.5 | Blank node predicate not dropped | CONFIRMED-NARROW | none found | UNIFORM-REPAIR (all three drop it) |
| NRDFA-10 | 7.5 step 11 | `datatype="_:d"` not covered | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED |
| NRDFA-11 | 7.6 | Warning "prefix fails to be resolved" vs processed as IRI | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-12 | 6 `curie` | `http://x` lexically a CURIE | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-13 | 9 | Subject with both rdfa:prefix and rdfa:term | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-14 | App. B.1 vs 9 | rdfa:vocabulary "any string"/"true" vs absolute IRI | CONFIRMED-NARROW | none found | FOLLOWS-TEXT (B.1, one tool) |
| NRDFA-15 | App. B.1/B.2 | Turtle not valid; undeclared prefix | CONFIRMED-NARROW (editorial) | none found | NOT-TESTED |
| NRDFA-16 | App. A vs 7.4/A.1 | TERMorCURIEorAbsIRI definition; undefined schema type | CONFIRMED-NARROW (editorial) | none found | NOT-TESTED |
| NRDFA-17 | Examples 11, 52, 54, 67, 93, 121, 123, 129 | Examples disagree with rules | CONFIRMED-NARROW (Ex. 123 KNOWN, erratum) | erratum for 123 only | NOT-TESTED |
| NRDFA-18 | HTML+RDFa 3.5 | Pattern-clean removes the copied type triple | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-19 | 4.3 vs 7.5 | `@xml:base` has no step | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-20 | 10.1 | Non-normative section contains a MUST | CONFIRMED-NARROW (editorial) | none found | NOT-TESTED |
| NRDFA-21 | 7.5 step 4 | Ill-formed language tag | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-22 | 7.5 steps 5, 6, 10 | Presence versus evaluated value of `@rel`/`@rev` | CONFIRMED-NARROW | none found | NOT-TESTED |
| NRDFA-23 | 7.2 vs 7.5 | term mappings "null" vs list | CONFIRMED-NARROW (editorial) | none found | NOT-TESTED |
| NRDFA-24 | 5.2 | White space trimming only for token lists | CONFIRMED-NARROW | none found | NOT-TESTED |

## Details

### NRDFA-1: lists with the document as subject vanish when processing starts at the document object
- Source observation: coverage/rdfa.md, observation 1.
- Spec text: "Processing begins by applying the processing rules below to the document object, in the context of this initial evaluation context." (RDFa Core 7.5, https://www.w3.org/TR/rdfa-core/#s_sequence). Initial context: "the parent object is set to null"; step 8: "If in any of the previous steps a new subject was set to a non-null value different from the parent object ... the list mapping ... is set to a new, empty mapping"; step 14 emits a list only "if the equivalent list does not exist in the evaluation context".
- Review: I re-derived the trace. The document object has no attributes and is not "the root element", so its new subject stays null, skip flag stays false (the skip flag is set only when parent object is present and no @property, step 6). Step 13 then gives the root element parent object = parent subject = base. The root element acts as if `@about=""` (new subject = base), which equals the parent object, so step 8 creates no new list mapping; every list is added to the initial, shared mapping and step 14 finds it "in the evaluation context". So the literal reading never emits a list about the document. Against it: 7.1 says "In some environments there will be little difference between starting at the root element ... and starting at the document object", section 8.4 and the test suite expect lists, and the translator's translation of "document object" is a stretch (a DOM Document is not an element and the rules speak of elements). Nothing in the text says how rules apply to a non-element. Both readings are available, but only one is plausible and it is the one implemented; so CONFIRMED-NARROW (clear intended reading), not NORMATIVE.
- Lean: `chk_doc_object_lists` shows both options; it models the literal reading as default via `Options.startAtDocumentObject`, a modelling choice, not a proof about the text.
- Prior knowledge: none found. Searched the Core 1.1 errata (https://www.w3.org/2010/02/rdfa/errata.html; only the Example 123 quote erratum), W3C wiki errata list (https://www.w3.org/2001/sw/wiki/RDFa_1.1._Errata) and web search. Absence of evidence only.
- Minimal input: `obs1_lists.html`, `obs1_lists.xhtml`.
- Implementations: all give `<base> ex:rel (<a>)` and `<base> ex:prop ("hello")`, i.e. the intended output.

| Tool | Version | Result |
|---|---|---|
| pyRdfa3 (+rdflib) | 3.6.5 (rdflib 7.6.0) | lists emitted (`out_pyrdfa_obs12.txt`) |
| rdf-rdfa (Ruby 3.3.8) | 3.3.0 | lists emitted (`out_ruby_obs12.txt`) |
| rdfa-streaming-parser | 3.1.0 | lists emitted (`out_rdfastreaming_obs12.txt`) |

- Field evidence: none found.
- Impact class: UNIFORM-REPAIR. Nobody is affected in practice; implementers of a literal DOM-document start would be.

### NRDFA-2: `@vocab` on an element with no other RDFa attribute is not passed on
- Source observation: coverage/rdfa.md, observation 2.
- Spec text: "If the skip element flag is 'true' then the new evaluation context is a copy of the current context that was passed in to this level of processing, with the language and list of IRI mappings values replaced with the local values" (7.5 step 13). The default vocabulary is set only in the "Otherwise" bullets. Skip flag: "Additionally, if @property is not present then the skip element flag is set to 'true'" (step 5 last bullet).
- Review: confirmed. A `<div vocab="...">` with no other attribute has parent object present (inside any document where a subject exists), no @property, so skip is true, and step 2 stores `@vocab` only in the local default vocabulary, which the copy in step 13 omits. The omission is not in the language/IRI-mappings list either. HTML+RDFa Examples 7, 8, 10 (https://www.w3.org/TR/html-rdfa/, lines `<div vocab="http://schema.org/">` followed by `typeof="MusicEvent"`) are only meaningful under the intended reading. So the text contradicts the normative-looking examples. The examples are informative, the intended reading is unambiguous, hence CONFIRMED-NARROW. (Strictly a rule fails on a simple common input, but since "when in doubt choose the weaker" and a one-word fix is obvious, I kept NARROW.)
- Lean: `chk_skip_vocab` and option `Options.skipKeepsLocalVocab`: faithful to the literal text; modelling choice is only the default of the option.
- Prior knowledge: no erratum or issue found (same sources as above; a web search for the skip/vocab case returned nothing).
- Minimal input: `obs2_vocab.html`.
- Implementations: all three produce `_:b a schema:Person; schema:name "Bob"` plus `<base> rdfa:usesVocabulary schema:`; literal reading would give only the usesVocabulary triple.

| Tool | Version | Result |
|---|---|---|
| pyRdfa3 | 3.6.5 | vocab inherited |
| rdf-rdfa | 3.3.0 | vocab inherited |
| rdfa-streaming-parser | 3.1.0 | vocab inherited |

- Field evidence: none found beyond the spec's own examples.
- Impact class: UNIFORM-REPAIR. The text is wrong, practice consistent; anyone implementing from the algorithm text alone would break Schema.org markup of the common `<div vocab=...>` form.

### NRDFA-9, 10, 5, 6 (tested together on `misc_cases.html`)
- NRDFA-5 (empty `@vocab`): all three emit no `rdfa:usesVocabulary` triple for `vocab=""`; UNIFORM-REPAIR (matches the translator's choice).
- NRDFA-6 (language on plain literals with `datatype=""` or `@content`): all three attach `@en`; rdfa-streaming-parser serialises as rdf:langString (same RDF 1.1 term). UNIFORM-REPAIR.
- NRDFA-9 (`rel="_:p"`): the text yields a blank node predicate; pyRdfa3 and rdfa-streaming-parser emit no triple, Ruby logs "Malformed IRI _:p" and emits none. UNIFORM-REPAIR (the text should say that blank node predicates are dropped, as in RDF 1.1).
- NRDFA-10 (`datatype="_:d"`, text "val"): Ruby and rdfa-streaming-parser emit a plain (language-tagged) literal; Ruby warns "Malformed IRI _:d". pyRdfa3 emits `"val"^^<N1a1718a...>`, a literal whose datatype is the bnode label read as a relative IRI. DIVERGENT-CONSTRUCTED. Spec silent, verdict CONFIRMED-NARROW. Who is affected: nobody in practice (`_:` datatype is a nonsense input).
- Inputs/outputs: `misc_cases.html`, `out_pyrdfa_misc.txt`, `out_ruby_misc.txt`, `out_rdfastreaming_misc.txt`.

### NRDFA-14: rdfa:vocabulary value
- Source observation: coverage/rdfa.md, observation 14.
- Spec text: B.1 "Defines an IRI to be used as a default vocabulary; the value is can be any string; for documentation purposes it is advised to use the string 'true' or 'True'." and section 9 "The object literal for the rdfa:vocabulary predicate MUST be an absolute IRI." (https://www.w3.org/TR/rdfa-core/#initial-contexts, #s_rdfa-vocab). Section 9 also says the object "define[s] the default vocabulary", so "true" as a default vocabulary would be used to expand terms.
- Review: B.1 is inside Appendix B; B.1's descriptions are the RDFS text of the vocabulary, not a conformance requirement, but the Recommendation says everything not marked non-normative is normative, and Appendix B is not marked non-normative, so the contradiction is between two normative sentences. The B.1 sentence ("is can be" typo) is evidently a leftover from the first draft where the property was a flag; the same B.1 first sentence ("Defines an IRI") agrees with section 9. The consequence is observable only in initial-context documents, which are rare. Verdict CONFIRMED-NARROW (intended reading clear, section 9 is the specific rule).
- Lean: `chk_vocab_true` shows section 9 rejecting "true"; faithful.
- Prior knowledge: none found (errata list has only Example 123).
- Minimal input: `obs14_ctx.ttl` and `run_ctx.rb`.
- Implementations: Ruby rdf-rdfa Context#parse stores the value as is: "true" -> "true", "not an IRI at all" -> same, IRI -> IRI (`out_ruby_obs14.txt`), i.e. follows B.1, ignores the section 9 check. pyRdfa3 3.6.5 and rdfa-streaming-parser 3.1.0: no code reads rdfa:vocabulary (grep of installed sources); not tested further. The published initial context (rdfa-1.1) uses no rdfa:vocabulary (grep).
- Field evidence: none found.
- Impact class: FOLLOWS-TEXT (B.1) for the one tool that implements the predicate; for the others NOT-TESTED, no support. Affects only authors of custom initial contexts.

### Other observations (short reviews)
- NRDFA-3: "current subject" is used in step 14 but defined nowhere; intended reading (new subject, else parent subject) clear from 8.1.1. Editorial gap.
- NRDFA-4, 22: presence versus evaluated value of attributes; the rules do say "treated as if it were empty" for ignored values (7.4) but do not tie it to the step conditions. Ruby warns and skips the attribute (misc_cases output), consistent with the translator's choice. Narrow.
- NRDFA-7: orphan `-->` fragments visible in the published text (confirmed in the saved text near steps 1 and 13). Editorial.
- NRDFA-8: "equivalent list" undefined; identity reading consistent with "originally instantiated". Narrow, no test written.
- NRDFA-11, 12, 13, 21, 23, 24: gaps where the intended reading is clear; no test.
- NRDFA-15: confirmed in saved text: lines `rdfa:PrefixMapping dc:description "..." .` then `rdfs:subClassOf ...` (stray full stop) and `NMTOKEN` descriptions. Editorial.
- NRDFA-16: confirmed: `itemType="xh11d:SafeCURIEorCURIEorAbsIRI"` is used in the schema at TERMorCURIEorAbsIRIs while the union above defines other names. Editorial.
- NRDFA-17: example slips (Example 52 double slash `//jo/blog#bbq` confirmed in the saved text); Example 123 is the known erratum (https://www.w3.org/2010/02/rdfa/errata.html). KNOWN for that part, others unreported.
- NRDFA-18: pattern-clean of HTML+RDFa 3.5 (https://www.w3.org/TR/html-rdfa/#s_pattern); a literal reading is odd but harmless; narrow.
- NRDFA-19: `@xml:base` described in 4.3 but handled by no step; host-language hook is the obvious reading.
- NRDFA-20: section 10.1 is marked non-normative and contains a MUST; editorial.

## Tools and versions
- Python 3.12.12 venv (`$DATA/semweb-audit-scratch/newdefects/rdfa/venv`): pyRdfa3 3.6.5, rdflib 7.6.0, html5lib 1.1. Note: pyRdfa's `rdf_from_source` fails under rdflib 7 (`decoding str is not supported`); I used `graph_from_source` and serialised with rdflib.
- Ruby 3.3.8, gems rdf-rdfa 3.3.0, rdf 3.3.4, rdf-turtle 3.3.1 (`$DATA/.../rdfa/gems`).
- Node 20.19.2: rdfa-streaming-parser 3.1.0 (pulled in by rdf-parse 5.0.0; `$DATA/.../rdfa/node`).
- Commands: see `semweb_ext/newdefects/rdfa/README.txt` and the `run_*` scripts. Base IRI `http://example.org/base` for all runs. No online service used.

## Not done
- Apache Any23, Jena RDFa (Jena has none), the RDF Distiller and the Structured Data Linter (online): not used.
- The official rdfa.info test suite and its implementation reports were not fetched or run; I did not check whether it has test cases for document-level lists or `@vocab` on a bare element.
- Observations 3, 4, 8, 11-13, 15-24 got Part A review only; no tests for 4, 8, 11-13, 21-24.
- The Appendix B rdfa:vocabulary behaviour of pyRdfa3 and rdfa-streaming-parser is untested because they do not read the predicate.
