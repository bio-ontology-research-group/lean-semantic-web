# Web Annotation, ODRL 2.2 and Verifiable Credentials 2.0: audit of translation observations

Auditor group `annot-policy`, ids `NAP-1` to `NAP-63`. Date of all runs and downloads: 2026-12-11.
Inputs, scripts and raw outputs: `semweb_ext/newdefects/annot-policy/` (`COMMANDS.txt` lists every command and version).
Coverage files (all NEW, every observation audited): `audit/semweb/coverage/web-annotation.md` (Observations 1 to 27 = NAP-1 to NAP-27), `odrl.md` (Observations 1 to 16 = NAP-28 to NAP-43), `verifiable-credentials.md` (Observations 1 to 20 = NAP-44 to NAP-63). The ODRL "Completion pass (December 2026)" section and the table rows of the three files that say "wrong", "differs" or "contradicts" add no candidate defect beyond these observations (each such row points to one of them). No earlier audit covers these specifications, so nothing is ALREADY AUDITED.

Live versus saved: the live W3C copies fetched on 2026-12-11 of all five Recommendations, `anno.jsonld`, `oa.ttl`, `odrl.jsonld`, `ODRL22.ttl`, `credentials/v2` and `2018/credentials` are byte-identical to the translators' saved copies.

## Summary

63 observations (27 Web Annotation, 16 ODRL, 20 Verifiable Credentials).

| Verdict | Count | Ids |
|---|---|---|
| CONFIRMED-NORMATIVE | 4 | 41, 45, 46, 50 |
| CONFIRMED-NARROW | 26 | 2, 3, 7, 8, 12, 13, 14, 16, 17, 19, 22, 24, 30, 31, 32, 33, 36, 43, 44, 48, 49, 53, 54, 56, 60, 63 |
| KNOWN | 6 | 1, 6, 10, 11, 15, 28 |
| ALREADY AUDITED | 0 | |
| REFUTED | 27 | 4, 5, 9, 18, 20, 21, 23, 25, 26, 27, 29, 34, 35, 37, 38, 39, 40, 42, 47, 51, 52, 55, 57, 58, 59, 61, 62 |

| Impact class | Count | Ids |
|---|---|---|
| WRONG-OR-DIVERGENT-REAL | 2 | 1, 28 |
| DIVERGENT-CONSTRUCTED | 6 | 2, 16, 32, 41, 46, 49 |
| UNIFORM-REPAIR | 3 | 3, 8, 45 |
| FOLLOWS-TEXT | 2 | 10, 50 |
| NO-EFFECT | 3 | 11, 12, 44 |
| NOT-TESTED | 7 | 22, 24, 33, 43, 48, 53, 56 |
| n/a (refuted, or editorial/typo without Part B) | 40 | all others |

What matters most, in plain words:

1. **ODRL `cc:CommericalUse` (NAP-28, KNOWN, real effect).** The ODRL Vocabulary still prints the Creative Commons action as `http://creativecommons.org/ns#CommericalUse`; the ontology was corrected in 2021 (w3c/poe#304) but the document and the served `ODRL22.json` were not. The misspelling has spread into running validators: the Dataspace Protocol contract JSON Schema (IDSA `ids-specification`), go-dataspace `run-dsp`, the OEG `licensius` ODRL API validator and Prometheus-X `odrl-manager` all list only the misspelled action. ajv 8.20.0 on the Dataspace Protocol schema rejects the correct `cc:CommercialUse` and accepts the misspelled one.
2. **ODRL Set disjointness (NAP-41, CONFIRMED-NORMATIVE).** IM 2.1 (normative) and the Working Group's resolution of w3c/poe#280 say Set is *not* disjoint with the other Policy subclasses, yet VOC 3.2.3 and the published ontology still state `odrl:Set owl:disjointWith` Agreement, Assertion, Offer, Privacy, Request, Ticket. A policy typed Agreement and Set is inconsistent for HermiT, JFact, ELK (via ROBOT 1.9.11) and owlrl 7.6.2. No such policy was found in real data.
3. **ODRL JSON-LD context (NAP-32, new).** The published context maps `dataType` to `odrl:datatype` (not the ontology's `odrl:dataType`, and as an `xsd:anyType` literal) and `industry` to `odrl:industry:`. Five JSON-LD processors agree on these wrong IRIs. The same constraint therefore gives different graphs in JSON-LD and in Turtle. The Working Group's SHACL shapes (2017) also use `odrl:datatype`, so pySHACL and Jena SHACL report a two-value `dataType` in JSON-LD and miss the same error in Turtle. Real Turtle policies (DOME Marketplace) and RDF4J's vocabulary class use `odrl:dataType`.
4. **Verifiable Credentials date-times and verification (NAP-46, NAP-45).** 4.9 requires `validFrom` to be a `dateTimeStamp` (offset required), while 5.8 only says SHOULD and that values without an offset "MUST be interpreted as UTC". The W3C VC JSON Schema rejects `2010-01-01T19:23:24` (ajv, python-jsonschema), while `@digitalbazaar/vc` 7.3.0 accepts it. Separately, 7.1 step 4 literally requires the unsecured document returned by a securing mechanism to be a "conforming document", which by 1.3 must be secured; implementations check structure only.
5. **Web Annotation (NAP-1, NAP-2).** Model 3.2.2 names the class `Sound`, but the context only defines `Audio`. Five processors expand `"type": "Sound"` to a base-relative IRI. The issue is open (w3c/web-annotation#455) and was raised from IIIF, where manifests in the wild use both names. Model 3.3.2 says `email` is a mailto IRI, but the context makes it a literal (`foaf:mbox "mailto:..."`); this is not reported anywhere. (The Model's citation for mailto, `[rfc6086]`, is also wrong: RFC 6086 is SIP INFO. This is an extra editorial slip, not one of the observations.)

Refuted, among others: the ODRL "duty fulfilment" contradiction (NAP-37; the full sentence "That is, consequences are additional Duties that must also be fulfilled" settles it, after w3c/poe#267 and #275); the VC "Example 1 lacks issuer" and "Example 19 is a top-level document" points (NAP-62, NAP-51); and the VC vocabulary status/mentions mismatches (NAP-57, NAP-58), which concern the v2.1 draft now served at the namespace, not the Recommendation's v2 vocabulary.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NAP-1 | WA Model 3.2.2 / context | Model names class `Sound`; context defines only `Audio` | KNOWN (w3c/web-annotation#455, open, ErratumRaised) | #455; IIIF/api#2330 | WRONG-OR-DIVERGENT-REAL: 5 processors give `http://example.org/Sound`; IIIF reports manifests with both names |
| NAP-2 | WA Model 3.3.2 / context | `email` is a mailto IRI "Relationship"; context makes it a literal | CONFIRMED-NARROW (context is non-normative; Model text normative) | none found | DIVERGENT-CONSTRUCTED: all 5 processors give `foaf:mbox "mailto:..."`; WPT JSON schemas accept |
| NAP-3 | WA Model 1.4 | Relationship values must be IRI or object with `id`, but bodies without `id` are allowed | CONFIRMED-NARROW (general definition narrower than 3.2.4 etc.) | none | UNIFORM-REPAIR: WPT schemas accept TextualBody without id |
| NAP-4 | WA Model 4.2.7 | "exactly 1 type ... MUST include SvgSelector" | REFUTED (with one value, include = be) | — | n/a (WPT enum single value) |
| NAP-5 | WA Model 3.2.1 etc. | "MAY have exactly 1" without "MUST NOT be more than 1" | REFUTED (used consistently for 0..1) | #213 (closed) | n/a (WPT reads 0..1) |
| NAP-6 | WA Model 3.3.6 | "MAY be at exactly 0 or more" garbled | KNOWN (#449, label Errata, open) | #449 | n/a (typo) |
| NAP-7 | WA Model 5.1, 5.2 | `type` row says Property, elsewhere Relationship | CONFIRMED-NARROW (editorial) | none | n/a |
| NAP-8 | WA Vocab 3.1.2, 3.1.3 vs Model 5.1, 5.2 | Vocabulary "Required Predicates" as:first / as:next contradict the Model's conditions | CONFIRMED-NARROW (Model is explicit; vocabulary lines are summaries) | none | UNIFORM-REPAIR: WPT accepts Example 40 and a last page without next |
| NAP-9 | WA Model Ex. 40 and others | Examples omit SHOULD properties | REFUTED (SHOULD omissions in minimal examples) | — | n/a |
| NAP-10 | WA Model App. D | Composite/List/Independents absent from context | KNOWN (#456 open, #387, #369) | #456, #387, #369 | FOLLOWS-TEXT: 5 processors give base-relative `Composite` |
| NAP-11 | WA context / Vocab App. A | context keeps `reviewing`; App. A lacks `assessing` | KNOWN (#444, closed 2021: `assessing` added to live context; App. A not updated) | #444, #249 | NO-EFFECT: both expand; `oa:reviewing` undefined in ontology |
| NAP-12 | WA Vocab 2.3.14 / oa.ttl | `oa:autoDirection` missing from ontology | CONFIRMED-NARROW (file differs from document) | none (#245 is TOC only) | NO-EFFECT: processors produce `oa:autoDirection` |
| NAP-13 | WA Vocab Ex. 6, Ex. 45 | `oa:ltr` instead of `oa:ltrDirection` | CONFIRMED-NARROW (typo, two examples) | none | n/a |
| NAP-14 | WA Vocab 2.2.22, 2.2.23, D.3 | wrong IRI lines (sourceDate, Independents) | CONFIRMED-NARROW (typo) | none | n/a |
| NAP-15 | WA Vocab 2.1.12, 2.1.6 | Super Class Of / Range Of lines incomplete | KNOWN for superclass part (#439 open); Range Of part new | #439 | n/a (editorial) |
| NAP-16 | WA Vocab vs oa.ttl | equivalences/subproperty stated in document absent from ontology | CONFIRMED-NARROW (file differs from document) | none | DIVERGENT-CONSTRUCTED: owlrl on oa.ttl derives none of the 3 stated entailments |
| NAP-17 | WA Vocab Turtle examples | untyped literals for dateTime / nonNegativeInteger | CONFIRMED-NARROW (examples) | none | n/a |
| NAP-18 | WA Model 3.2.4 / Vocab 2.1.19 | consistent; translator says not a defect | REFUTED | — | n/a |
| NAP-19 | WA Model 4.2.6 | data position: byte/character wording; no non-negative clause | CONFIRMED-NARROW (wording; context types nonNegativeInteger) | #200 (related) | n/a |
| NAP-20 | WA Model App. A | no RangeSelector column | REFUTED (RangeSelector inherits its endpoint selectors' applicability) | — | n/a |
| NAP-21 | WA Model 3.2.1 | ltr/rtl/auto vs ltrDirection etc. | REFUTED (translator agrees) | — | n/a |
| NAP-22 | WA Model 3.3.3 / context | "class names MUST be prefixed with schema:" vs context term `Audience` | CONFIRMED-NARROW | #8 (origin) | NOT-TESTED (both spellings map to the same IRI by the context entry) |
| NAP-23 | WA Model 3.3.1 | only "Z" allowed | REFUTED (deliberate restriction) | — | n/a |
| NAP-24 | WA Model 3.3.1 | max-1 `created` unclear for Targets | CONFIRMED-NARROW (ambiguity, low stakes) | none | NOT-TESTED |
| NAP-25 | WA Model 3.3.2 | "SHOULD exactly 1 nickname, MAY 0" | REFUTED (redundant, consistent) | — | n/a |
| NAP-26 | WA Model 5.2 | page cannot know it is last | REFUTED (requirement on the publisher) | — | n/a |
| NAP-27 | WA Model 4.2.1 | tools.ietf.org IRIs, RFC 3023 obsolete | REFUTED (identifiers, not live references) | — | n/a |
| NAP-28 | ODRL VOC 4.4.8, 3.11.1, 3.12.1 | `cc:CommericalUse` misspelled | KNOWN (w3c/poe#304 closed for .ttl/.nt; #298, #328 open; w3c/odrl#11) | #304, #298, #328 | WRONG-OR-DIVERGENT-REAL: Dataspace Protocol schema rejects correct spelling (ajv); 4 more code bases copy it |
| NAP-29 | ODRL VOC 3.11.1, 3.14.9 | Core "Instances" lines list Common terms | REFUTED (presentation) | — | n/a |
| NAP-30 | ODRL IM 2.4 / ODRL22.ttl | 21 deprecated actions lack includedIn; duplicate triple on aggregate | CONFIRMED-NARROW (deprecated terms; duplicate triple KNOWN #298) | #298 | n/a |
| NAP-31 | ODRL VOC 3.14.9 | `device`, `system` (deprecated) listed as instances | CONFIRMED-NARROW | #328, #329 (related) | n/a |
| NAP-32 | ODRL context / ontology | `dataType`→`odrl:datatype` (literal), `industry`→`odrl:industry:` | CONFIRMED-NARROW (published context differs from vocabulary) | none (not in w3c/poe or w3c/odrl) | DIVERGENT-CONSTRUCTED: 5 processors; pySHACL and Jena SHACL give opposite results for JSON-LD vs Turtle |
| NAP-33 | ODRL VOC 3.2.1 note / IM Ex. 20, 21 | Agreement note excludes obligation-only Agreements | CONFIRMED-NARROW (note is non-normative and contradicts normative IM 2.1) | #235 (related) | NOT-TESTED |
| NAP-34 | ODRL IM Ex. 30 | `"permission": [ { } ]` | REFUTED (deliberate elision in a metadata example) | #268 | n/a |
| NAP-35 | ODRL IM 2.1 vs 2.10 | one conflict value vs several after merging | REFUTED (translator agrees) | — | n/a |
| NAP-36 | ODRL IM 2.5.1 vs VOC 5.3 | "only one of" vs "and/or" | CONFIRMED-NARROW (VOC 5.3 non-normative) | #255, #231 (history) | n/a |
| NAP-37 | ODRL IM 2.6.3 | duty fulfilment readings A vs B | REFUTED ("That is, consequences are additional Duties that must also be fulfilled") | #267, #275 (resolved 2017) | n/a |
| NAP-38 | ODRL IM 2.6.2 | end state of infringed prohibition without remedy | REFUTED (gap, not a defect) | — | n/a |
| NAP-39 | ODRL various | list of vague points | REFUTED (no single defect claim) | w3c/odrl formal-semantics issues | n/a |
| NAP-40 | ODRL IM 3.4 | `odrl:core` has no VOC entry | REFUTED (defined by IM 3.4) | #272 | n/a |
| NAP-41 | ODRL IM 2.1 vs VOC 3.2.3 / ODRL22.ttl | Set still disjoint with all Policy subclasses | CONFIRMED-NORMATIVE | #280 (resolution not carried into Set entry), #289 | DIVERGENT-CONSTRUCTED: HermiT, JFact, ELK, owlrl: inconsistent |
| NAP-42 | ODRL IM Ex. 33 | re-inheriting printed result | REFUTED (artefact) | — | n/a |
| NAP-43 | ODRL VOC 2.1 | `cc` namespace given as https | CONFIRMED-NARROW (non-ODRL identifiers are informative) | none | NOT-TESTED |
| NAP-44 | VC 4.2 | lists `status` instead of `credentialStatus` | CONFIRMED-NARROW (still in Editor's Draft) | none | NO-EFFECT: ajv, python-jsonschema, vc.js all accept a `status` key silently |
| NAP-45 | VC 1.3, 5.13, 7.1 | step 4 requires a conforming (= secured) document from an unsecured result | CONFIRMED-NORMATIVE | none | UNIFORM-REPAIR: vc.js checks structure of the input only; W3C schema has no proof requirement |
| NAP-46 | VC 4.9 vs 5.8 | no-offset validFrom forbidden (4.9) and given a meaning (5.8) | CONFIRMED-NORMATIVE | #1193 (origin), #1343 | DIVERGENT-CONSTRUCTED: W3C schema (ajv, python-jsonschema) rejects, vc.js 7.3.0 accepts |
| NAP-47 | VC 5.8 | regex allows 31 February | REFUTED (the text says so; XSD is normative) | — | n/a (aside: vc.js accepts 2010-02-31, schema validators reject) |
| NAP-48 | VC 4.6 vs 11.1 | name: single value vs arrays of language objects | CONFIRMED-NARROW (11 is non-normative) | none | NOT-TESTED (no tested tool constrains name) |
| NAP-49 | VC 4.3 | "ordered set" vs bare-string @context in Examples 18, 19, 31 | CONFIRMED-NARROW (Ex. 18/19 strings are on enveloped objects, governed by 4.13) | #1090 (related) | DIVERGENT-CONSTRUCTED: W3C schema rejects string, vc.js rejects for VC but accepts for VP |
| NAP-50 | VC 4.13 | holder requirement for self-asserted VC is circular | CONFIRMED-NORMATIVE | none | FOLLOWS-TEXT: ajv, python-jsonschema, vc.js accept such a VP without holder |
| NAP-51 | VC 1.3 / Ex. 19 | enveloped VP shown as top-level document | REFUTED (not presented as a conforming document) | — | n/a |
| NAP-52 | VC 7.1 | no-match and error cases unspecified | REFUTED (errors left open by "MAY produce different errors") | — | n/a |
| NAP-53 | VC 5.13 vs 7.1 | result item names differ | CONFIRMED-NARROW | none | NOT-TESTED |
| NAP-54 | VC B.2 | "credentialRefresh" for refreshService | CONFIRMED-NARROW (typo) | none | n/a |
| NAP-55 | VC 4.5 | "terms and absolute URL strings" | REFUTED (natural reading) | — | n/a |
| NAP-56 | VC B.2 | served vocabulary digests differ from B.2 (credentials and security) | CONFIRMED-NARROW (published files differ from the Recommendation) | #1442, #1261 (history); mismatch not reported | NOT-TESTED (no implementation checking digests found) |
| NAP-57 | VC vocabulary file | mentions list vs context (sec:authentication etc.) | REFUTED (v2.1 draft describing unpublished v2.1rc1 context; not the Recommendation) | — | n/a |
| NAP-58 | VC 5.10 vs vocabulary | properties "stable" vs reserved | REFUTED (v2 vocabulary source marks all four reserved; "stable" is the v2.1 draft) | #1506 | n/a |
| NAP-59 | VC 5.2 | @vocab contexts vs "define all terms" | REFUTED (undefined-terms context is itself a @vocab context) | #1534 | n/a |
| NAP-60 | VC 4.2 | list omits relatedResource (and reserved terms) | CONFIRMED-NARROW (relatedResource only; reserved terms rightly absent) | none | n/a |
| NAP-61 | VC 4.8 | id-only subject has no claim | REFUTED (requirement clear) | — | n/a (aside: all three tools accept id-only subjects) |
| NAP-62 | VC Ex. 1 | no issuer | REFUTED (non-normative template, 4.1) | — | n/a |
| NAP-63 | VC Ex. 28, 31 (17, 20, 21, 36) | example sources not valid JSON | CONFIRMED-NARROW (28 and 31 malformed; others deliberate elisions) | none | n/a |

## Details

Sources: the Web Annotation Data Model `https://www.w3.org/TR/annotation-model/` (WA Model), Vocabulary `https://www.w3.org/TR/annotation-vocab/` (WA Vocab), context `https://www.w3.org/ns/anno.jsonld`, ontology `http://www.w3.org/ns/oa#`; ODRL Information Model 2.2 `https://www.w3.org/TR/odrl-model/` (IM), Vocabulary & Expression 2.2 `https://www.w3.org/TR/odrl-vocab/` (VOC), `https://www.w3.org/ns/odrl.jsonld`, `https://www.w3.org/ns/odrl/2/ODRL22.ttl`; VC Data Model 2.0 `https://www.w3.org/TR/vc-data-model-2.0/` (VC). Normativity: WA Model 1.3 and VOC 2 / IM 1.2 make examples and notes non-normative; WA Vocab Appendix A (the context) is non-normative; ODRL VOC 3 states "Any reference to vocabulary items other than ODRL terms are considered to be informative"; VC Sections 4.1 and 11 are non-normative.

### NAP-1: Model class `Sound` is not a context term
- Source observation: web-annotation.md, Observation 1.
- Spec text: "Sound Class The class for a resource primarily intended to be heard." (WA Model 3.2.2); context: `"Audio": "dctypes:Sound"`.
- Review: confirmed. The Model is normative and uses `Sound`; the published context (and the IIIF Presentation 3 context, line 118, `"Audio": "dctypes:Sound"`) only defines `Audio`. Example 41 uses `Audio`.
- Lean: `model_terms_missing_from_context` is a list comparison; faithful.
- Prior knowledge: https://github.com/w3c/web-annotation/issues/455 (open, ErratumRaised, Jan 2025), raised from https://github.com/IIIF/api/issues/2330 (open).
- Minimal input: `cases/wa-sound/`.
- Implementations: jsonld.js 9.0.0, PyLD 3.3.0, rdflib 7.6.0, Ruby json-ld 3.3.2, Titanium 1.7.0: `"type": "Sound"` → `rdf:type <http://example.org/Sound>` (base-relative), `"type": "Audio"` → `dctypes:Sound`.
- Field evidence: IIIF/api#2330 reports "I'm seeing some manifests that use "Audio" and others that use "Sound"".
- Impact: WRONG-OR-DIVERGENT-REAL. Publishers who follow the Model's class name get a non-dctypes IRI in RDF.

### NAP-2: `email` is not IRI-coerced
- Source observation: web-annotation.md, Observation 2.
- Spec text: "email Relationship The email address associated with the agent, using the mailto: IRI scheme [rfc6086]." (WA Model 3.3.2); context `"email": "foaf:mbox"`; Vocab Example 94 `foaf:mbox <mailto:user1@example.org>`.
- Review: confirmed. A Relationship is, by Model 1.4, an IRI, and FOAF defines `foaf:mbox` as an inverse-functional object property; the context lacks `"@type": "@id"`, unlike the other 35 relationship keys. Verdict narrow because the context is non-normative (Vocab Appendix A); the effect is nevertheless certain for every user of the published context. Extra slip: `[rfc6086]` is "SIP INFO Method", the mailto RFC is 6068.
- Lean: `relationships_not_coerced` and `checkJson` (`mbox:literal-value`); faithful.
- Prior knowledge: none (w3c/web-annotation#269 only added the mbox example; #115 is about email_sha1).
- Minimal input: `cases/wa-email/`; `wpt/email-mailto.json`.
- Implementations: all 5 JSON-LD processors: `<.../user1> foaf:mbox "mailto:user1@example.org"` (plain literal). WPT annotation-model schemas (ajv 8.20.0): the document passes `annotationMusts` and the email "Implemented" assertion.
- Field evidence: GitHub code search found no published annotation using `email` with the anno context.
- Impact: DIVERGENT-CONSTRUCTED (all processors agree among themselves but contradict the Model's intent; the W3C test suite checks JSON only and cannot see it).

### NAP-3: Relationship definition excludes objects without `id`
- Source observation: web-annotation.md, Observation 3.
- Spec text: "The valid values for a Relationship are: a quoted string containing an IRI, an object that has the "id" property, or an array containing either of these" (WA Model 1.4); "The Body MAY have exactly 1 IRI that identifies it." (3.2.4).
- Review: the general definition contradicts the specific MAY-id clauses for Textual Bodies, Choices, Specific Resources; specific clauses clearly win. Narrow.
- Lean: `relationship_literal_reading` encodes the literal reading; faithful to the text.
- Minimal input / implementations: `wpt/textualbody-no-id.json` passes every assertion of WPT `annotationMusts.test` (ajv 8.20.0, draft-04; raw `wpt/out-wpt.txt`).
- Impact: UNIFORM-REPAIR (the W3C test suite follows the specific clauses).

### NAP-8: Vocabulary "Required Predicates" vs Model conditions for collections
- Source observation: web-annotation.md, Observation 8.
- Spec text: "as:OrderedCollection ... Required Predicates: as:first" (WA Vocab 3.1.2); "as:OrderedCollectionPage ... Required Predicates: as:next, as:items" (3.1.3); "If the current page is not the last page in the Collection, it MUST have a reference to the IRI of the page that follows it." (Model 5.2); "A Collection that has a total number of Annotations greater than 0 MUST have exactly 1 first page" (5.1).
- Review: real; a last page can never carry `as:next`, and `oa:Choice` (a subclass of `as:OrderedCollection`, 2.1.2) would inherit `as:first`. Narrow: the Vocabulary's per-class lines are summaries without RFC 2119 capitals, and the Model states the conditions explicitly.
- Lean: `ex40_profile` contrasts `checkJson` (Model) and `profileIssues` (Vocabulary); faithful.
- Minimal input: `wpt/ex40.json`, `wpt/lastpage.json`.
- Implementations: WPT `collectionMusts.test` and `pageMusts.test` (ajv 8.20.0): both documents pass; WPT treats `next` as optional ("assertionType": "may").
- Impact: UNIFORM-REPAIR.

### NAP-10: Composite, List, Independents not in the context
- Source observation: web-annotation.md, Observation 10.
- Review: Appendix D is "non-normative" and a "Proposed Model"; Vocabulary Appendix D says the classes "were consequently removed". Known.
- Prior knowledge: https://github.com/w3c/web-annotation/issues/456 (open, ErratumRaised), #387 (open), #369 (closed: removal).
- Minimal input: `cases/wa-composite/` (Example 42). All 5 processors: `rdf:type <http://example.org/Composite>`.
- Impact: FOLLOWS-TEXT (processors do what the published context dictates; the printed examples do not mean what they say).

### NAP-11: `reviewing` / `assessing`
- Source observation: web-annotation.md, Observation 11.
- Review: the live context has both terms; Vocab Appendix A prints only `reviewing` although F.5 says "Rename oa:reviewing to broader oa:assessing"; the ontology defines `oa:assessing` only.
- Prior knowledge: https://github.com/w3c/web-annotation/issues/444 (closed 2021-07-25: "The missing statement has been added"); #249.
- Minimal input: `cases/wa-motivation/`: all 5 processors give `oa:motivatedBy oa:reviewing` and `oa:assessing`.
- Impact: NO-EFFECT on processors; `oa:reviewing` is an IRI the ontology does not define.

### NAP-12: `oa:autoDirection` missing from the ontology
- Source observation: web-annotation.md, Observation 12. Confirmed in live `oa.ttl` (has `oa:ltrDirection`, `oa:rtlDirection`, no `oa:autoDirection`). No issue found (#245 concerns the table of contents only). `cases/wa-motivation/`: processors produce `oa:textDirection oa:autoDirection`. Impact NO-EFFECT (the ontology's range of `oa:textDirection` types it anyway; not run through a reasoner).

### NAP-16: Vocabulary equivalences absent from the ontology
- Source observation: web-annotation.md, Observation 16.
- Spec text: Vocab entries "Equivalent Classes: as:Note" (2.1.19 TextualBody), "Equivalent Properties: as:context" (hasScope), "Sub Property Of: dc:language" (processingLanguage).
- Review: confirmed; `oa.ttl` (2016-11-12) has none of these axioms. Narrow (file differs from document).
- Lean: `vocab_not_in_ontology`; faithful.
- Minimal input: `cases/wa-ontology-equivalences/`. owlrl 7.6.2: with live `oa.ttl` none of the three entailments holds; with the three axioms from the document added, all three hold (`out-owlrl.txt`).
- Impact: DIVERGENT-CONSTRUCTED (reasoning over the published ontology does not give what the normative vocabulary states).

### NAP-22, NAP-24: Audience prefixes, `created` cardinality for Targets
- Source observations: web-annotation.md, Observations 22 and 24. Both are real wording problems with low stakes. For NAP-22, "The properties and class names MUST be prefixed in the JSON with schema:" (Model 3.3.3) is contradicted by the context's own `Audience` term. For NAP-24, "There SHOULD be exactly 1 created property for Annotation and Body, and MUST NOT be more than 1. The property MAY be associated with other resources." (3.3.1) leaves the maximum for Targets open. Not tested.

### NAP-28: `cc:CommericalUse`
- Source observation: odrl.md, Observation 1.
- Spec text: "Identifier:  http://creativecommons.org/ns#CommericalUse" (VOC 4.4.8; also the Instances line of 3.11.1 and Included By of 3.12.1). Live `ODRL22.ttl`, `.nt` and `.rdf` have `cc:CommercialUse`; live `ODRL22.json` still has the misspelling (2 occurrences).
- Review: confirmed; narrow in itself because VOC 3 makes non-ODRL identifiers informative, but known and with real effect.
- Lean: `docVsOntology_only_cc_spelling`; faithful.
- Prior knowledge: https://github.com/w3c/poe/issues/304 (closed: ontology fixed), https://github.com/w3c/poe/issues/298 (open, Errata), https://github.com/w3c/poe/issues/328 (open, 2026), https://github.com/w3c/odrl/issues/11.
- Minimal input: `odrl-cc-spelling/` (copy of the Dataspace Protocol `contract-schema.json`, IDSA ids-specification, last commit 50f2a647ad, 2024-06-19).
- Implementations: ajv 8.20.0 (2019-09) on `definitions/Action`: `cc:CommercialUse` INVALID, `cc:CommericalUse` valid (`out-ajv.txt`).
- Field evidence (GitHub code search "CommericalUse", files read): International-Data-Spaces-Association/ids-specification `negotiation/message/schema/contract-schema.json` line 290; go-dataspace/run-dsp `odrl/validators.go` line 73; oeg-upm/licensius `odrlapi/.../ODRL.java` line 119; Prometheus-X-association/odrl-manager `src/models/odrl/Action.ts` line 8; also CaLi, rusadrl, VisionsOfficial/odrl-manager (listed by search, not opened).
- Impact: WRONG-OR-DIVERGENT-REAL. Dataspace connectors that validate against the Dataspace Protocol schema reject the correct Creative Commons IRI.

### NAP-30, NAP-31: deprecated actions and left operands
- Source observations: odrl.md, Observations 3 and 4. Confirmed with rdflib on live `ODRL22.ttl`. Of 72 actions, 23 have no `includedIn`: `use`, `transfer` and 21 deprecated ones. The VOC 3.14.9 Instances line lists the deprecated `device` and `system`. The duplicate `:includedIn odrl:use` is w3c/poe#298. Narrow (deprecated terms are retained from 2.1 for compatibility); no Part B.

### NAP-32: ODRL context maps `dataType` and `industry` to undefined IRIs
- Source observation: odrl.md, Observation 5.
- Spec text: context `"dataType": {"@type": "xsd:anyType", "@id": "odrl:datatype"}`, `"industry": "odrl:industry:"`; ontology `:dataType ... rdfs:range rdfs:Datatype` and `:industry a :LeftOperand`; IM 2.5.1 "A Constraint MAY have none or one dataType property value"; VOC 5.2 "Implementations producing ODRL expressions should include a @context property value using at least the URL http://www.w3.org/ns/odrl.jsonld".
- Review: confirmed on the live context, identical on GitHub `vocab/ODRL22.jsonld` (last change 2026-12-04, for `unit`). Narrow: the context file differs from the vocabulary. Not reported in w3c/poe or w3c/odrl (issues and PRs searched).
- Lean: `context_targets_not_in_ontology`, `context_name_mismatches`; faithful.
- Minimal input: `cases/odrl-ctx/`, `cases/odrl-compact/`, `cases/odrl-shacl/`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| jsonld.js, PyLD, rdflib, Ruby json-ld, Titanium | 9.0.0, 3.3.0, 7.6.0, 3.3.2, 1.7.0 | `leftOperand <odrl/2/industry:>`, `odrl/2/datatype "xsd:decimal"^^xsd:anyType` |
| same (compaction of `odrl:dataType`, `odrl:industry`) | jsonld.js, PyLD, Ruby, Titanium | output keys `odrl:dataType`, `odrl:industry` (short terms do not round-trip) |
| pySHACL with w3c/poe `shapesv2.ttl` | 0.40.2 | JSON-LD data (two `dataType` values): non-conforming (maxCount on `odrl:datatype`); same constraint in Turtle with `odrl:dataType`: conforms |
| Jena SHACL with the same shapes | 6.3.0 | same as pySHACL |

- Field evidence: GitHub code search for "odrl:datatype" (files opened): DOME-Marketplace/dome-odrl-profile `draft/policies/2002.ttl` uses `odrl:dataType`; eclipse-rdf4j `ODRL2.java` defines `DATA_TYPE` = `dataType`; ODRE-Framework/odre-python `pyodre/context.py` embeds the context with `odrl:datatype`; the WG's own shapes use `odrl:datatype`. The ecosystem holds both IRIs; no wrong result on a real policy was observed.
- Aside (not an observation): the live context also maps `unit` to a literal; fixed on GitHub on 2026-12-04 (w3c/poe#317) but not yet published.
- Impact: DIVERGENT-CONSTRUCTED.

### NAP-33: Agreement note vs obligation-only Agreements
- Source observation: odrl.md, Observation 6. VOC 3.2.1: "Note: An Agreement Policy MUST contain at least one Permission or Prohibition rule ...". IM 2.1 (normative): "A Policy MUST have at least one permission, prohibition, or obligation property values of type Rule". IM Examples 20 and 21 are Agreements with only an obligation. The non-normative note contradicts both. Narrow. Not tested (no ODRL validator applying the note was found).

### NAP-37: Duty fulfilment (refuted)
- Source observation: odrl.md, Observation 10.
- Spec text: "If its action has not been exercised, then all consequences must also be fulfilled to fulfil the Duty. That is, consequences are additional Duties that must also be fulfilled." (IM 2.6.3, first paragraph, quoted in full).
- Review: the observation's quote stops before the second sentence and drops the force of "also". Read in full, the first paragraph says what the later paragraph and 2.6.6 say: the original duty and the consequences must all be fulfilled (reading B). The Working Group discussed exactly this in 2017 and added the word "also", the second sentence and the Note on relaxing constraints. The IM change log says "Added explanation on satisfying duties that have triggered a consequence (Issue#267) (Issue#275)".
- Lean: `ex23_readings` separates `dutyFulfilledA` from `dutyFulfilled`; reading A is not a reading of the published text.
- Prior knowledge: https://github.com/w3c/poe/issues/267, https://github.com/w3c/poe/issues/275 (both closed 2017-10). The deeper problem these issues show, that a date-constrained original duty can no longer be fulfilled, is handled by the IM Note ("SHOULD provide mechanisms").

### NAP-41: Set is still disjoint with every Policy subclass
- Source observation: odrl.md, Observation 14.
- Spec text: "A Policy class MUST be disjoint will all Policy subclasses (except for Set)" (IM 2.1, normative); VOC 3.2.3 Set "Disjoint classes: Agreement, Assertion, Offer, Privacy, Request, Ticket"; VOC change log "Removed Set from disjoint Policy classes (Issue#280)"; ontology `:Set ... owl:disjointWith :Agreement, :Offer, :Privacy, :Request, :Ticket, :Assertion`.
- Review: confirmed on live `ODRL22.ttl` (rdflib: six `disjointWith` triples from Set). The resolution of #280 (riannella, 2017-10-26: "Remove "Set" from the list of disjoint classes") was applied to the six other entries and not to Set's own entry. Because `owl:disjointWith` is symmetric, Set remains disjoint with all six. Two normative texts (IM 2.1 and VOC 3.2.3 with the normative ontology) give opposite answers for a policy typed Agreement and Set.
- Lean: `policy_subclasses_disjoint` only proves the six non-Set subclasses pairwise disjoint; it does not state Set's disjointness, so it records the IM-consistent half, not the defect itself.
- Prior knowledge: https://github.com/w3c/poe/issues/280 (closed), https://github.com/w3c/poe/issues/289 (typo "will" fixed in ontology only). No report of the remaining Set axiom.
- Minimal input: `cases/odrl-set-disjoint/data.ttl` (Agreement + Set), control `data-control.ttl` (Agreement + Policy).
- Implementations:

| Tool | Version | data.ttl | control |
|---|---|---|---|
| HermiT via ROBOT | ROBOT 1.9.11 | inconsistent | consistent |
| JFact via ROBOT | ROBOT 1.9.11 | inconsistent | consistent |
| ELK via ROBOT | ROBOT 1.9.11 | inconsistent | consistent |
| owlrl | 7.6.2 | error "Disjoint classes ... Set and ... Agreement have a common individual" | no error |

- Field evidence: no real policy typed Set together with another subclass found (w3c/odrl `bp/` license corpus, 249 Turtle files: only `a odrl:Policy, odrl:Set`, which is consistent).
- Impact: DIVERGENT-CONSTRUCTED (reasoners follow the ontology against IM 2.1).

### NAP-43: `cc` namespace in VOC 2.1
- Source observation: odrl.md, Observation 16. VOC 2.1: "cc      https://creativecommons.org/ns#". The context, the ontology and every identifier in the document use `http`. Narrow, because VOC 3 makes non-ODRL identifiers informative. The `dcterms`/`dct` difference is only a prefix label and has no effect. Not tested.

### NAP-44: VC 4.2 lists `status`
- Source observation: verifiable-credentials.md, Observation 1. VC 4.2: "status Defined in Section 4.10 Status." The property is `credentialStatus`. The live Editor's Draft (w3c.github.io/vc-data-model, fetched 2026-12-11) still has `status`. Narrow, new. `vc/cases/c-status-key.json` (a `status` key) is accepted by ajv 8.20.0, python-jsonschema 4.26.0 and `@digitalbazaar/vc` 7.3.0: NO-EFFECT.

### NAP-45: Verification step 4 cannot require a secured document
- Source observation: verifiable-credentials.md, Observation 2.
- Spec text: "A conforming document MUST be secured by at least one securing mechanism" (VC 1.3); "Securing mechanism specifications MUST provide a verification algorithm that returns the information in the conforming document that has been secured, in isolation, without including any securing mechanism information, such as proof" (5.13); "If result.status is set to true, ensure that result.document is a conforming document. If it is not, set result.status to false" (7.1).
- Review: read literally, 7.1 step 4 fails for every input, because the returned document is by 5.13 unsecured and by 1.3 therefore not conforming. This is a normative check that can never succeed, so the verdict is CONFIRMED-NORMATIVE. The intended reading (structural requirements only) is clear, which is why practice is uniform.
- Lean: `checkDocument` vs `checkSecured` split; faithful to the intended reading.
- Prior knowledge: none found in w3c/vc-data-model issues.
- Implementations: `@digitalbazaar/vc` 7.3.0 `lib/index.js` `_verifyCredential` runs `_checkCredential` on the input credential before `jsigs.verify` and never requires the returned document to carry a proof; `_checkCredential` accepts `vc/cases/c-control.json` (no proof). The W3C VC JSON Schema has no `proof` requirement (`c-control.json` valid with ajv and python-jsonschema).
- Impact: UNIFORM-REPAIR.

### NAP-46: validFrom without offset
- Source observation: verifiable-credentials.md, Observation 3.
- Spec text: "If present, the value of the validFrom property MUST be a [XMLSCHEMA11-2] dateTimeStamp string value" (VC 4.9); "all time values expressed in conforming documents SHOULD be specified in dateTimeStamp format ... Time values that are incorrectly serialized without an offset MUST be interpreted as UTC." (5.8); a conforming verifier "MUST produce errors when non-conforming documents are detected" (1.3). Base context: `validFrom` typed `xsd:dateTime` (offset optional).
- Review: one verifier can reject `2010-01-01T19:23:24` under 4.9 and 1.3 while another accepts it under 5.8 and reads it as UTC. Both behaviours rest on normative text. The 5.8 sentence comes from the earlier `xsd:dateTime` wording (w3c/vc-data-model#1193) and was not reconciled when 4.9 moved to dateTimeStamp.
- Lean: `Req.validFromInvalid` and `toInstant`; faithful.
- Prior knowledge: https://github.com/w3c/vc-data-model/issues/1193, https://github.com/w3c/vc-data-model/issues/1343 (both closed; neither names the conflict).
- Minimal input: `vc/cases/c-validfrom-no-offset.json`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| W3C VC JSON Schema with ajv + ajv-formats | 8.20.0 / 3.0.1 | INVALID (pattern and format date-time) |
| W3C VC JSON Schema with python-jsonschema | 4.26.0 | INVALID |
| @digitalbazaar/vc `_checkCredential` | 7.3.0 | accepted (its `dateRegex` makes the offset optional) |

- Impact: DIVERGENT-CONSTRUCTED.

### NAP-47: 31 February (refuted)
- Source observation: verifiable-credentials.md, Observation 4. VC 5.8 itself says "the regular expression below allows for 31 days in every month" and "the regular expression in [XMLSCHEMA11-2] is the normative definition". There is no defect. Aside (`c-validfrom-feb31.json`): ajv and python-jsonschema reject `2010-02-31T00:00:00Z` (format date-time), while vc.js 7.3.0 accepts it, as the text foresees for regex-only checkers.

### NAP-48: `name` arrays
- Source observation: verifiable-credentials.md, Observation 5. VC 4.6: "the value of the name property MUST be a string or a language value object as described in 11.1". The non-normative 11.1 says "Multiple language value objects MAY be provided as an array value for the property", and Example 6 uses arrays for the issuer's name. Narrow. Not tested: neither W3C schema nor vc.js constrains `name`.

### NAP-49: `@context` as a bare string
- Source observation: verifiable-credentials.md, Observation 6.
- Spec text: "The value of the @context property MUST be an ordered set where the first item is a URL with the value https://www.w3.org/ns/credentials/v2." (VC 4.3). For enveloped objects: "The @context property of the object MUST be present and include a context" (4.13).
- Review: narrowed. Examples 18 and 19 put the string on enveloped objects, which are governed by the 4.13 wording. Example 31 is a VP but is invalid JSON anyway (NAP-63). The open question is real for a VC or VP itself: is a JSON-LD string an "ordered set" of one?
- Minimal input: `vc/cases/c-context-string.json`, `p-example18.json`, `p-example19-enveloped-toplevel.json`.
- Implementations: W3C VC/VP JSON Schemas (ajv 8.20.0, python-jsonschema 4.26.0) reject string contexts (`"type": "array"`), including the enveloped VC of the Recommendation's own Example 18. `@digitalbazaar/vc` 7.3.0 rejects a credential with a string context (it indexes `context[0]` of the string) but accepts Example 18 as a presentation (it wraps a string in an array). The translator accepts strings.
- Impact: DIVERGENT-CONSTRUCTED.

### NAP-50: Self-asserted credentials and `holder`
- Source observation: verifiable-credentials.md, Observation 7.
- Spec text: "A verifiable presentation that includes a self-asserted verifiable credential, which is secured only using the same mechanism as the verifiable presentation, MUST include a holder property." and "A verifiable credential in a verifiable presentation is considered self-asserted when the value of the issuer property of the verifiable credential is identical to the value of the holder property of the verifiable presentation." (VC 4.13).
- Review: confirmed. A VP without `holder` contains no self-asserted credential by definition, so the MUST can never be violated. On a VP that embeds an unsecured credential issued by the presenter and has no `holder`, the literal text accepts and the evident intent rejects. No text fixes the intended test.
- Lean: the translator's rule ("an embedded credential without its own proof requires a holder") is a repair, not the text.
- Prior knowledge: none found.
- Minimal input: `vc/cases/p-selfasserted-no-holder.json`.
- Implementations: ajv 8.20.0 and python-jsonschema 4.26.0 with the W3C VP schema: valid; `@digitalbazaar/vc` 7.3.0 `_checkPresentation`: accepted.
- Impact: FOLLOWS-TEXT (nothing enforces the intended requirement).

### NAP-51, NAP-52, NAP-55, NAP-59, NAP-61, NAP-62: refuted VC points
- NAP-51 (Observation 8): the VC text introduces Example 19 as "the basic structure of an enveloped verifiable presentation". It never calls it a conforming document, and the vocabulary does not make `EnvelopedVerifiablePresentation` a subclass of `VerifiablePresentation`. The W3C schema and vc.js reject it as a VP, which is consistent with this.
- NAP-52 (Observation 9): 7.1 ends "Implementations MAY produce different errors than described above", so error handling is left open on purpose.
- NAP-55 (Observation 12): "one or more terms and absolute URL strings" reads naturally as each value being one of the two.
- NAP-59 (Observation 16): the undefined-terms context the text requires is itself the one-line `@vocab` context `{"@vocab": "https://www.w3.org/ns/credentials/undefined-term#"}`, so treating `@vocab` contexts as defining all terms is the document's own model.
- NAP-61 (Observation 18): the requirement is clear, and a `type` is a claim. Aside: all three tools accept an id-only subject (`c-subject-id-only.json`).
- NAP-62 (Observation 19): Section 4.1 is non-normative and calls Example 1 "A template for creating prototype verifiable credentials" that a conforming issuer completes. All three tools reject it for the missing issuer, as expected.

### NAP-53: Result item names in 5.13 and 7.1
- Source observation: verifiable-credentials.md, Observation 10. 5.13 defines "boolean verified", "map verifiedDocument", "string mediaType". 7.1 says the result "will contain the status, document, mediaType, controller, controlledIdentifierDocument, warnings, and errors properties". The interface 7.1 calls is the 5.13 one, so the mapping is implied, not stated. Narrow. Not tested.

### NAP-56: Vocabulary digests in B.2 no longer match
- Source observation: verifiable-credentials.md, Observation 13.
- Spec text: "Implementations that depend on RDF vocabulary processing MUST ensure that the following vocabulary URLs used in the base context ultimately resolve to the following files when loading the JSON-LD serializations, which are normative. Other semantically equivalent serializations of the vocabulary files MAY be used" (VC B.2), digests `9db03c54...` (credentials) and `689af6f3...` (security).
- Review: confirmed, with the B.2 command: `https://www.w3.org/2018/credentials#` now gives `4c03cf32...` (it is the "Verifiable Credentials Vocabulary v2.1", dated 2026-11-29). The translator did not check `https://w3id.org/security#`, which now gives `02c4b488...`, so it no longer matches either. The base context still matches B.1. The B.2 MUST can still be met with local copies, so the verdict is narrow (published files differ from the Recommendation).
- Prior knowledge: https://github.com/w3c/vc-data-model/issues/1442 and #1261 (how the hashes were added); the mismatch itself is not reported.
- Impact: NOT-TESTED (no implementation that checks these digests was found).

### NAP-57, NAP-58: v2.1 draft vocabulary (refuted for the Recommendation)
- Source observations: verifiable-credentials.md, Observations 14 and 15. The "mentions" list in the served vocabulary belongs to `<https://www.w3.org/ns/credentials/v2.1rc1>`, a context that returns HTTP 404. The Recommendation's v2 vocabulary source (w3c/vc-data-model `vocab/credentials/v2/vocabulary.yml`) gives `ConfidenceMethod`, `RenderMethod`, `confidenceMethod` and `renderMethod` all `status: reserved`, which agrees with VC 5.10. Both differences are properties of the v2.1 draft and do not belong to the Recommendation; their real cause is NAP-56.

### NAP-60, NAP-63, NAP-54: editorial VC slips
- NAP-60: 4.2's list includes Section 5 properties (refreshService, termsOfUse, evidence) but omits `relatedResource` (5.3). The reserved `confidenceMethod` and `renderMethod` are rightly absent.
- NAP-63: Example 28 has a stray second `{`, and Example 31 has unquoted keys and a missing comma. Examples 17, 20, 21 and 36 are deliberate elisions or patterns.
- NAP-54: B.2 says "placed into the credentialRefresh property" for `RefreshService`; the property is `refreshService`.

### NAP-4, NAP-5, NAP-9, NAP-20, NAP-26, NAP-27: refuted Web Annotation points
- NAP-4: with "exactly 1 type", "include SvgSelector" and "be SvgSelector" coincide; WPT `svgSelectorTypeDetected` uses a single-value enum.
- NAP-5: "MAY have exactly 1" is used throughout for 0..1; WPT `processingLanguageValidIfPresent` uses maxItems 1.
- NAP-9: examples are minimal by design, and the omissions are SHOULD-level only.
- NAP-20: a RangeSelector applies wherever its start and end selectors do.
- NAP-26: the requirement binds the publisher, who knows which page is last.
- NAP-27: the IRIs are spec identifiers for `conformsTo`, not links that must be canonical or current.

## Tools and versions

| Tool | Version | Used for |
|---|---|---|
| jsonld.js | 9.0.0 (Node 20.19.2) | JSON-LD toRdf / compact |
| PyLD | 3.3.0 (Python 3.12.12) | same |
| rdflib | 7.6.0 | JSON-LD toRdf; ontology inspection |
| Ruby json-ld | 3.3.2 | JSON-LD |
| Titanium JSON-LD | 1.7.0 (OpenJDK 21.0.11) | JSON-LD |
| pySHACL | 0.40.2 | ODRL shapes |
| Apache Jena SHACL | 6.3.0 | ODRL shapes |
| ROBOT (HermiT, JFact, ELK) | 1.9.11 | ODRL consistency |
| owlrl | 7.6.2 | ODRL consistency; WA entailments |
| ajv / ajv-draft-04 / ajv-formats | 8.20.0 / 1.0.0 / 3.0.1 | WPT annotation-model schemas; W3C VC schemas; Dataspace Protocol schema |
| python-jsonschema (+ rfc3339-validator) | 4.26.0 (0.1.4) | W3C VC schemas |
| @digitalbazaar/vc | 7.3.0 | VC structural checks |
| WPT annotation-model | web-platform-tests/wpt commit in `wpt/wpt-commit.txt` (2026-12-11) | W3C Web Annotation test schemas |
| W3C VC JSON Schemas | w3c/vc-data-model main, schema commit 3dd6e25359 (2026-10-14) | VC validation |
| w3c/poe SHACL shapes | `semantics/shacl/shapesv2.ttl` (2017-09-14) | ODRL validation |

Exact commands: `semweb_ext/newdefects/annot-policy/COMMANDS.txt`.

## Not done

- No ODRL policy evaluator was run (for example SolidLab/odrl-force ODRL-Evaluator, or the OEG ODRL API validator as a service). The only duty-semantics observation (NAP-37) is refuted, so none was needed for it. NAP-33 (the Agreement note) is not tested.
- Lean files were not compiled. The theorem statements cited above were read, not re-checked.
- The VC securing path (Data Integrity or JOSE signatures) was not exercised end to end. NAP-45 rests on the source of `@digitalbazaar/vc` 7.3.0 and on its structural checks, not on a signed credential. Python VC libraries (pyvckit and similar) were not installed.
- Not tested: NAP-22, NAP-24, NAP-43, NAP-48, NAP-53, NAP-56. A later pass could check whether any wallet or verifier pins the B.2 digests (NAP-56).
- Field searches used GitHub code search only (first 20 to 30 hits). The newer Eclipse Dataspace Protocol repository was not checked for the `cc:CommericalUse` enum; the IDSA file is the one tested.
