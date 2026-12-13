# SPARQL 1.2, SPARQL-RL, LD Patch, SHACL 1.2, SHACL-AF/JS, ShapeMaps, SHACL Compact Syntax, XPath F&O 3.1: audit of translation observations

Group `new-query-shapes`, ids NQSX-1 to NQSX-21 (work list order). Inputs, commands and raw outputs: `semweb_ext/newdefects/new-query-shapes/` (`COMMANDS.md`, `cases/`, `outputs/`). Local paths in saved logs are written `$DATA`. Checks were done on 12 Dec 2026; "current" means the version fetched that day.

## Summary

21 observations. Verdicts: CONFIRMED-NORMATIVE 5 (NQSX-2, 10, 17, 18, 21); CONFIRMED-NARROW 12 (NQSX-1, 3, 4, 5, 6, 9, 11, 12, 13, 15, 19, 20); KNOWN 4 (NQSX-7, 8, 14, 16); REFUTED 0.
Impact: WRONG-OR-DIVERGENT-REAL 1 (NQSX-17); DIVERGENT-CONSTRUCTED 1 (NQSX-10); UNIFORM-REPAIR 11 (NQSX-1, 2, 12, 13, 14, 15, 16, 18, 19, 20, 21); FOLLOWS-TEXT 0; NO-EFFECT 1 (NQSX-6); NOT-TESTED 7 (NQSX-3, 4, 5, 7, 8, 9, 11).

What matters most:

- **SHACL Compact Syntax, datatype versus class (NQSX-17).** The rule "one of the RDF datatypes supported by SPARQL 1.1" names no list. On the published file `ebg-shapes.shaclc` (euBusinessGraph/eubg-data) Jena 6.3.0 turns `xsd:date`, `xsd:gYearMonth` and `xsd:gYear` into `sh:datatype`, while shaclc-parse 2.0.0 turns them into `sh:class`, which no literal can satisfy. With pySHACL, a date value then fails shapes from shaclc-parse and passes shapes from Jena. The shaclc-parse source carries the comment "Make sure all SPARQL supported datatypes are here".
- **sh:qualifiedValueShapesDisjoint outside the "refers" relation (NQSX-10, repeated in SHACL 1.2 Core).** On a shapes graph with no recursive shape by the definition, pySHACL fails on two of four test graphs, Jena fails with a stack error on all four, while TopBraid and Corese answer with opposite `sh:conforms` values on the same input.
- **XPath F&O 3.1 (NQSX-18, 21).** The `op:numeric-integer-divide` condition calls `fn:compare` on numbers, which Saxon and elementpath reject with XPTY0004; the double-to-float rule says truncation, but Saxon, RDF4J and Oxigraph round to nearest. All implementations repair silently. The F&O 4.0 draft has fixed the first and the two recipe typos, not the float rule.
- **Known and open in SPARQL-RL:** the undefined goal pattern and ill-formed head instantiations are items in w3c/data-shapes#1410 (open).

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NQSX-1 | `sparql12` Obs 4; SPARQL 1.2 Query Language, 17.2.3 and 18.6 | EBV of "1"^^xsd:boolean "returns that argument", which is not "true"^^xsd:boolean | CONFIRMED-NARROW | PR #265 made EBV a function (source of the wording); same in WD of 11 Dec 2026 | UNIFORM-REPAIR |
| NQSX-2 | `sparql12` Obs 5; SPARQL 1.2 Query Language, 18.6 Project | multiplicity formula has mu and mu' swapped: gives 0 for projected rows | CONFIRMED-NORMATIVE | text comes from PR #81 for issue #80 (closed 2023); the swap itself not reported; unchanged in WD of 11 Dec 2026 | UNIFORM-REPAIR |
| NQSX-3 | `sparql12` Obs 12; SPARQL 1.2 Query Language 4.4 and Protocol 2.1 | parameter "considered if there is no VERSION directive" versus "MUST use the version from the parameter" | CONFIRMED-NARROW | none found; unchanged in current drafts | NOT-TESTED |
| NQSX-4 | `sparql12` Obs 14; SPARQL 1.2 Query Results JSON, 1.1 and 6 | registration says "Optional parameters: None" although a version parameter is defined | CONFIRMED-NARROW | none found; unchanged in WD of 10 Dec 2026 | NOT-TESTED |
| NQSX-5 | `sparql12` Obs 17; SPARQL 1.2 Entailment Regimes, 1.1.3 | triple pattern set excludes nested triple patterns and literal subjects | CONFIRMED-NARROW | none found; same text in current WD | NOT-TESTED |
| NQSX-6 | `sparql12` Obs 23; SPARQL 1.2 Query Results CSV and TSV, section 4 | "triple term forms" where SPARQL 1.1 says "triple quoted forms" | CONFIRMED-NARROW | issue #39 (triple terms in TSV, open) is a different matter; same text in current WD | NO-EFFECT |
| NQSX-7 | `sparql-rl` Obs 7; SPARQL 1.2 RL, 6.5 evalRule | instantiation giving a non-triple (literal subject) has no stated outcome | KNOWN | w3c/data-shapes#1410 section 3.5 (open) | NOT-TESTED |
| NQSX-8 | `sparql-rl` Obs 8; SPARQL 1.2 RL, 4.1 Query | the "goal pattern" of the query operation is never defined | KNOWN | w3c/data-shapes#1410 section 4.2 (open); #1194 | NOT-TESTED |
| NQSX-9 | `sparql-rl` Obs 15; LD Patch (Working Group Note 2015), 4.3.1 | prose says the Bind result is _:b2, the examples bind _:b1 | CONFIRMED-NARROW | none found; same text on w3.org today | NOT-TESTED |
| NQSX-10 | `shacl12` Obs 3; SHACL 1.2 Core, 6.7.3 | "refers" ignores sibling shapes of sh:qualifiedValueShapesDisjoint, so a non-recursive graph can depend on its own negation | ALREADY AUDITED (SHACL-1): same gap, found in the earlier audit in SHACL 1.0, whose entry already notes the SHACL 1.2 draft | earlier internal audit SHACL-1; #1199 and #565 (open) on recursion do not name the gap | DIVERGENT-CONSTRUCTED |
| NQSX-11 | `shacl12` Obs 6; SHACL 1.2 SPARQL-Related Features, 7.3 | evalExpr(function, ...) is applied to the function resource instead of its body expression | CONFIRMED-NARROW | none found; Node Expressions 6.2 uses the body correctly | NOT-TESTED |
| NQSX-12 | `shacl-af` Obs 1; SHACL Advanced Features (Working Group Note 2017), 7 | Eval(v, $expression) has the arguments swapped | CONFIRMED-NARROW | none found; re-specified in SHACL 1.2 Node Expressions 7.1 | UNIFORM-REPAIR |
| NQSX-13 | `shacl-af` Obs 19; SHACL-JS (Working Group Note 2017), 7.3 | mapping omits the parameter values the document's own example needs | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NQSX-14 | `shape-syntax` Obs 2; ShapeMap Structure and Language (Community Group report 2017), 5 and 6 | grammar forbids `a` as predicate, Example 3 uses it | KNOWN | fixed in the editor's draft (commit f380ca56, grammar `predicate ::= iri or RDF_TYPE`) | UNIFORM-REPAIR |
| NQSX-15 | `shape-syntax` Obs 4; ShapeMap Structure and Language, 4 | "otherwise P's subject is A's object" should read "P's object" | CONFIRMED-NARROW | none found; still in the editor's draft of May 2019 | UNIFORM-REPAIR |
| NQSX-16 | `shape-syntax` Obs 6; ShapeMap Structure and Language, 3 and 4 | resolution can produce the same association twice, forbidden in section 3 | KNOWN | shexSpec/shape-map#14 (open); PR #15 made the fixed ShapeMap a set | UNIFORM-REPAIR |
| NQSX-17 | `shape-syntax` Obs 12; SHACL Compact Syntax (Community Group draft), propertyType rule | "datatypes supported by SPARQL 1.1" is an undefined list | CONFIRMED-NORMATIVE | none found in w3c/shacl or w3c/data-shapes; same text in current draft | WRONG-OR-DIVERGENT-REAL |
| NQSX-18 | `xpath-functions` Obs 2; XPath Functions 3.1, 4.2.5 op:numeric-integer-divide | condition applies fn:compare to numbers: type error, and no N qualifies when abs(arg1) is less than abs(arg2) | CONFIRMED-NORMATIVE | not in the 2017 errata; fixed in F&O 4.0 editor's draft of 11 Dec 2026 | UNIFORM-REPAIR |
| NQSX-19 | `xpath-functions` Obs 9; XPath Functions 3.1, 19.1.4 item 1 | recipe string 'T00:00:00 ' has a space, invalid with a timezone | CONFIRMED-NARROW | not in errata; fixed in F&O 4.0 editor's draft | UNIFORM-REPAIR |
| NQSX-20 | `xpath-functions` Obs 10; XPath Functions 3.1, 19.1.4 item 6 | recipe for gMonthDay uses xs:gYearMonth and misses a comma | CONFIRMED-NARROW | not in errata; fixed in F&O 4.0 editor's draft | UNIFORM-REPAIR |
| NQSX-21 | `xpath-functions` Obs 11; XPath Functions 3.1, 19.1.2.1 | double to float says the mantissa is truncated, IEEE conversion rounds to nearest | CONFIRMED-NORMATIVE | none found; same text in F&O 4.0 editor's draft | UNIFORM-REPAIR |

## Details

### NQSX-1: EBV of a boolean literal with lexical form "1"

- Source observation: `sparql12` Obs 4.
- Status: SPARQL 1.2 Query Language is a W3C Working Draft (current: 11 Dec 2026); sections 17.2.3 and 18.6 are normative.
- Spec text: "If the argument is a literal with a datatype IRI of xsd:boolean, and it has a valid lexical form, the EBV function returns that argument." and "such that EBV(t) is "true"^^xsd:boolean }" (17.2.3 and 18.6 Filter; saved `full/sparql12/src/sparql12-query.txt`; https://www.w3.org/TR/sparql12-query/).
- Review: read literally, EBV("1"^^xsd:boolean) is the term "1"^^xsd:boolean, and the Filter rule compares with the term "true"^^xsd:boolean, so a filter on "1"^^xsd:boolean would drop the solution. Against this: the table printed in the same section says `EBV("1"^^xsd:boolean)` is true, and the paragraph after it says "An EBV of true is represented as a literal ... with a lexical value of "true"". SPARQL 1.1 said "the EBV is the value of that argument". A careful reader resolves the conflict with the table, and the "is true" in 18.6 can be read at value level. Real wording slip, intended reading clear, so CONFIRMED-NARROW.
- Lean: `EBV` returns the argument and `filterAccepts` compares with the term "true", with `ebvBool` as the value reading; the first expresses the literal reading faithfully, the choice is a translation choice, not a spec statement.
- Prior knowledge: the 1.2 wording comes from PR #265 (EBV as a function, merged; https://github.com/w3c/sparql-query/pull/265) for issue #263. Issue #286 (https://github.com/w3c/sparql-query/issues/286, open) reports another EBV change (invalid lexical forms), not this one. Searched all issues and PRs of w3c/sparql-query by keyword. Current WD still has the sentence.
- Minimal input: `cases/NQSX-1/ebv_filter_1.rq`, `ebv_not_1.rq`, `ebv_if_1.rq`, `ebv_filter_data.rq` (+ `.ttl`).
- Implementations (all four runs in `outputs/NQSX-1.<tool>.txt`):

| Tool | Version | Result |
|---|---|---|
| Jena ARQ | 6.3.0 | FILTER("1"^^xsd:boolean) keeps the row; !"1"^^xsd:boolean is false |
| RDF4J | 5.3.2 | same; `ebv_filter_1.rq: rows(1)=[x="1"^^<http://www.w3.org/2001/XMLSchema#integer>]` |
| rdflib | 7.6.0 | same |
| Oxigraph | 0.5.14 | same |
| Comunica | 5.5.1 | same; `ebv_filter_data.rq` keeps :a ("1") and :b ("true"), drops "0" and "false" |

  Decisive line (`outputs/NQSX-1.rdf4j.txt`): `ebv_not_1.rq: rows(1)=[r="false"^^<http://www.w3.org/2001/XMLSchema#boolean>]`.
- Field evidence: none found beyond the engines' behaviour.
- Impact: UNIFORM-REPAIR. Five of five engines read the value; nobody drops "1"^^xsd:boolean. Affects only people writing a formal model from the 1.2 text.

### NQSX-2: Project multiplicity formula

- Source observation: `sparql12` Obs 5.
- Status: Working Draft (current 11 Dec 2026), 18.6 normative.
- Spec text: "multiplicity( μ | Project(Ψ, PV) ) = sum( multiplicity( μ' | Ψ ) | μ' in Ψ such that μ' = Proj(μ, PV) )" (18.6 Project; saved `sparql12-query.txt`; https://www.w3.org/TR/sparql12-query/).
- Review: μ is a mapping of Project(Ψ,PV), so it already lies in PV; the condition μ' = Proj(μ,PV) = μ holds only for μ' that have no variables outside PV. For SELECT ?s over rows binding ?s ?p ?o the sum is 0. The line above defines the same operator as the sequence [Proj(μ,PV) | μ in Ψ] with the right multiplicities, so two normative statements of one operator disagree. The correct condition is Proj(μ',PV) = μ. The SPARQL 1.1 line was `card[Project(Ψ, PV)](μ) = card[Ψ](μ)`; the formula was introduced by the fix for issue #80 and carries the swap from the proposal in that issue. CONFIRMED-NORMATIVE (a normative formula that gives a wrong multiplicity; the intended reading is clear, so the verdict is at the lower edge).
- Lean: `projectMultAsWritten` is 0 where `Project` gives 1; faithful (the statement is about the formula only).
- Prior knowledge: issue #80 "Errata: Defn of cardinality in Project" (https://github.com/w3c/sparql-query/issues/80, closed 25 May 2023) with PR #81 (https://github.com/w3c/sparql-query/pull/81, merged) and the Stack Overflow question https://stackoverflow.com/questions/76288858/cardinality-of-projection-in-the-sparql-1-1-recommendation. The issue text proposes the very formula that is in the draft, with the swapped condition. I found no report of the swap.
- Minimal input: `cases/NQSX-2/proj_dup.rq`, `proj_two.rq`, `proj_sub.rq` (+ data).
- Implementations: Jena 6.3.0, RDF4J 5.3.2, rdflib 7.6.0, Oxigraph 0.5.14, Comunica 5.5.1: all give 4 rows for `SELECT ?s { ?s ?p ?o }` over four triples (duplicates kept). Decisive line (`outputs/NQSX-2.jena.txt`): `proj_dup.rq: rows(4)=[s=<http://example.org/a>, s=<http://example.org/a>, s=<http://example.org/a>, s=<http://example.org/b>]`. The formula as written would give no rows.
- Field evidence: the Stack Overflow question above (reader confusion about the 1.1 formula).
- Impact: UNIFORM-REPAIR; affects formalisers and anybody building a proof or a test oracle from the formula.

### NQSX-3: version media-type parameter versus VERSION directive

- Source observation: `sparql12` Obs 12.
- Status: both Working Drafts (Query 11 Dec 2026, Protocol 20 Nov 2026); both sections normative.
- Spec text: "This is considered if there is no VERSION directive." (Query 4.4, `sparql12-query.txt`) and "When the version is indicated both in syntax and a parameter, they SHOULD be the same. If they differ, parsers MUST use the version from the parameter" (Protocol 2.1, `sparql12-protocol.txt`).
- Review: the two statements give opposite precedence for a request that carries both. The Query sentence has no RFC 2119 keyword and speaks of what is "considered"; the Protocol sentence is a MUST. One can read Query 4.4 as a statement about queries read without a protocol, and the Protocol as governing HTTP. The gap is real but a draft-stage inconsistency with a workable reading, so CONFIRMED-NARROW.
- Lean: `version_rules_conflict` shows the two rules select different versions; faithful to the literal reading.
- Prior knowledge: media type parameter added by PR #444 (https://github.com/w3c/sparql-query/pull/444); version design discussion in issue #241 (https://github.com/w3c/sparql-query/issues/241); protocol interoperability issue https://github.com/w3c/sparql-protocol/issues/45 (open) is about triple terms. None mentions the precedence. Both documents unchanged today.
- Minimal input: `cases/NQSX-3/ver_*.rq` (directive half only).
- Implementations (`outputs/NQSX-3.<tool>.txt`): Jena 6.3.0, Oxigraph 0.5.14 and Comunica 5.5.1 parse `VERSION "1.1"` with a triple term and `VERSION "9.9"` and run the query (version label ignored); RDF4J 5.3.2: `ver_1_2.rq: ERROR MalformedQueryException: Lexical error at line 1, column 8.  Encountered: '32' (32), after prefix "VERSION"`; rdflib 7.6.0: `ParseException ... found 'VERSION'`. No installed engine reads the version media-type parameter.
- Field evidence: none.
- Impact: NOT-TESTED. The conflict needs a server that handles the `version` parameter; none is installed here. The directive half shows that three engines ignore the label, so the precedence cannot matter for them.

### NQSX-4: version parameter missing from the JSON media type registration

- Source observation: `sparql12` Obs 14.
- Status: Working Draft of 10 Dec 2026; the media type section is normative ("Unless otherwise noted in the section heading, all sections ... are normative").
- Spec text: "The version Media Type parameter MAY be set to 1.2" (1.1) and "Optional parameters: None" (section 6); both in `sparql12-results-json.txt`; https://www.w3.org/TR/sparql12-results-json/. The XML registration lists only "charset".
- Review: the registration form for application/sparql-results+json lists no parameters while section 1.1 and the Protocol use `version`. A registration form is only submitted to IANA later, and the drafts add the parameter in prose; an unfinished draft rather than an error of a stable text. CONFIRMED-NARROW. I did not verify the claim about boolean results.
- Lean: observation only; no theorem cited.
- Prior knowledge: searched issues of sparql-results-json and sparql-results-xml (12 and 16 issues): only "MIME Type is now Media Type" and RFC updates (#54). Nothing on this.
- Minimal input and implementations: none. No server or registry behaviour to run.
- Field evidence: none.
- Impact: NOT-TESTED (registration text; no behaviour).

### NQSX-5: triple pattern set in the entailment document

- Source observation: `sparql12` Obs 17.
- Status: Working Draft; section 1.1.3 states it recaptures the Query definitions.
- Spec text: "A triple pattern is a member of the set: (I ∪ RDF-B ∪ V) x (I ∪ V) x (RDF-T ∪ V)," and, in the same section, "In the case of any differences, the SPARQL Query Language definitions are the normative ones." (`sparql12-entailment.txt`; https://www.w3.org/TR/sparql12-entailment/).
- Review: the set cannot contain `?r rdf:reifies <<( ?s ?p ?o )>>` (variables inside a triple term) or literal subjects, and still has blank nodes. The text itself says Query wins on differences, which resolves the conflict. An inaccurate recap, so CONFIRMED-NARROW.
- Lean: `isEntTriplePattern` as written; faithful.
- Prior knowledge: sparql-entailment issues (12): none on this. Same text today.
- Minimal input and implementations: no engine of the entailment document with triple terms is installed (Jena's inference models do not implement the 1.2 entailment regimes).
- Field evidence: none.
- Impact: NOT-TESTED (no implementation installable).

### NQSX-6: TSV, "triple term forms"

- Source observation: `sparql12` Obs 23.
- Status: Working Draft (10 Dec 2026), section 4 normative.
- Spec text: "except that the triple term forms for the lexical part of literals MUST NOT be used. These forms would allow raw newlines and tabs" (`sparql12-results-csv-tsv.txt`; https://www.w3.org/TR/sparql12-results-csv-tsv/).
- Review: SPARQL 1.1 says "triple quoted forms" (the `"""` long strings that allow raw newlines); "triple term" is a different 1.2 concept and has no lexical part. Search-and-replace slip; the next sentence ("must use the single quoted literal form") and the reason make the intent plain. CONFIRMED-NARROW.
- Lean: long-string forms never produced; faithful to the intended reading.
- Prior knowledge: issue #39 "Support for Triple Terms" (open) is about encoding triple terms, not this wording (https://github.com/w3c/sparql-results-csv-tsv/issues/39). Same text today.
- Minimal input: `cases/NQSX-6/tsv.ttl`, `tsv.rq` (literals with newline, tab, quotes).
- Implementations: Jena 6.3.0, RDF4J 5.3.2 and Oxigraph 0.5.14 write identical TSV with escapes; rdflib 7.6.0 has no TSV writer. Decisive line (`outputs/NQSX-6.jena.txt`): `<http://example.org/c>	"multi\nline with \"quotes\" and \ta raw tab"`.
- Field evidence: none.
- Impact: NO-EFFECT. No tested writer emits long-string forms.

### NQSX-7: head instantiation that is not an RDF triple

- Source observation: `sparql-rl` Obs 7.
- Status: SPARQL 1.2 RL is a Working Draft (7 Dec 2026); 6.5 is normative.
- Spec text: "let triple = subst(μ, TT)" followed by "add triple to S" (6.5 evalRule; `full/sparql-rl/src/rl.txt`; https://www.w3.org/TR/sparql12-rl/).
- Review: only the predicate position of a head template is restricted; a variable bound to a literal in subject position gives a non-triple, and the text says nothing. The observation is right and was already reported by a design review.
- Lean: `Triple.wf` drop; a modelling choice for an unspecified case.
- Prior knowledge: https://github.com/w3c/data-shapes/issues/1410 section 3.5 "Head instantiation can produce non-triples; behavior undefined" (open, 4 Dec 2026): same examples, and it notes that SPARQL CONSTRUCT skips such instantiations. Text unchanged in the current WD. KNOWN.
- Minimal input: `cases/NQSX-7/construct_literal_*.rq` (analogue only).
- Implementations: no SPARQL-RL engine exists in the public registries I searched (Jena 6.3.0 binary has no rules module; Maven group org.apache.jena lists only jena-shacl among the candidates). Only the CONSTRUCT analogue ran: Jena 6.3.0 and Oxigraph 0.5.14 skip the instantiation (`construct_literal_subject.rq: triples(1)=[<http://example.org/c> <http://example.org/q> <http://example.org/b>]`); rdflib 7.6.0 keeps `"lit"` as subject and as predicate. This says nothing about SPARQL-RL.
- Field evidence: none.
- Impact: NOT-TESTED.

### NQSX-8: undefined goal pattern of the query operation

- Source observation: `sparql-rl` Obs 8.
- Status: Working Draft, section 4.1 normative.
- Spec text: "Query has the effect of performing an infer operation, followed by matching the goal pattern to the combined base graph and inference graph." (`rl.txt`; https://www.w3.org/TR/sparql12-rl/).
- Review: no abstract syntax or production defines the goal pattern. Reported in the design review. KNOWN.
- Lean: sequence of triple patterns evaluated like a rule body; a modelling choice.
- Prior knowledge: https://github.com/w3c/data-shapes/issues/1410 section 4.2 "The query operation is a dangling definition" (open) and https://github.com/w3c/data-shapes/issues/1194 item E3 (closed); text unchanged in the current WD.
- Minimal input and implementations: none (no SPARQL-RL engine installable).
- Field evidence: none.
- Impact: NOT-TESTED.

### NQSX-9: LD Patch prose names the wrong blank node

- Source observation: `sparql-rl` Obs 15.
- Status: LD Patch is a W3C Working Group Note of 28 July 2015; a Note has no normative status.
- Spec text: "in order to identify the RDF Term to which this variable will be bound to – i.e. _:b2 in the target graph." (4.3.1 Bind; `full/sparql-rl/src/ldpatch.txt`; https://www.w3.org/TR/ldpatch/).
- Review: in Example 1 the node with `schema:url <https://www.w3.org/2012/ldp/wiki/F2F5>` is `_:b1`, and Example 3 gives `_:b1` the type `schema:Event`; `_:b2` is the TED node. Editorial slip in a non-normative Note. CONFIRMED-NARROW.
- Lean: `example20` expects `_:b1`; faithful.
- Prior knowledge: the same sentence is on w3.org today. No tracker is linked from the Note; I found no repository for it.
- Minimal input: none beyond the Note's Examples 1 and 2.
- Implementations: the reference implementation `ldpatch` 0.9 (PyPI, https://pypi.org/project/ldpatch/) pins rdflib 4.2.0, which does not build on Python 3.12; with a newer rdflib it fails at import (`ImportError: cannot import name 'pathname2url' from 'urllib'`). I did not patch it.
- Field evidence: none.
- Impact: NOT-TESTED.

### NQSX-10: sibling shapes are not "references"

- Source observation: `shacl12` Obs 3.
- Status: SHACL 1.2 Core is a Working Draft (4 Dec 2026); 6.7.3 and the textual definitions are normative.
- Spec text: "A shape s1 in an RDF graph G refers to shape s2 in G if it has s2 as value for some non-list-taking, shape-expecting parameter of some constraint component or s2 as a member of the value for some list-taking, shape-expecting parameter of some constraint component, or if it has s2 as value for sh:targetWhere or sh:condition." (`full/shacl12/src/shacl12-core.txt`, 6.7.3; https://www.w3.org/TR/shacl12-core/).
- Review: the sibling set of sh:qualifiedValueShapesDisjoint is reached backwards through sh:property, which "refers" does not follow. A graph with no recursive shape (by the transitive closure of "refers") can make shape P conform if and only if it does not conform (liar), or leave two readings (truth-teller). 1.2 extended "refers" to sh:targetWhere and sh:condition but not to siblings. The earlier internal audit (SHACL-1 in `audit/semweb/shacl.md`) found the same gap in the 2017 text; the 1.2 text is the same on this point. The text is explicit and the consequence observable, so CONFIRMED-NORMATIVE.
- Lean: `liar_not_recursive`, `truth_not_recursive` etc. (see SHACL-1); the 1.2 statement is the same definition plus two sources of "refers"; faithful. I did not re-read the Lean files in this round.
- Prior knowledge: recursion work in https://github.com/w3c/data-shapes/issues/565 and https://github.com/w3c/data-shapes/issues/1199 (both open). #1199 lists sh:qualifiedValueShapesDisjoint among non-monotone constructs but keeps the "refers" definition and says a shape outside any cycle is determinate, which this witness contradicts. #1298 (AI review of Core, closed) has no item on siblings. I found no report of this gap.
- Minimal input: `cases/NQSX-10/sibling-liar-shapes.ttl`, `sibling-truthteller-shapes.ttl`, `sibling-variant-liar-shapes.ttl`, `sibling-variant-truthteller-shapes.ttl`, `sibling-data.ttl` (copied from the earlier audit).
- Implementations (`outputs/NQSX-10.all.txt`; the four engines implement SHACL 1.0, whose text is identical here):

| Tool | liar | truth-teller | variant liar | variant truth-teller |
|---|---|---|---|---|
| pySHACL 0.40.2 | error "Validation path too deep!" | same error | conforms true | conforms true |
| Jena SHACL 6.3.0 | StackOverflowError | BootstrapMethodError (raised inside QualifiedValueShape.conformsSiblings) | StackOverflowError | StackOverflowError |
| TopBraid SHACL 1.5.0 | conforms true | conforms false | conforms false | conforms true |
| Corese 4.6.2 | conforms true | conforms false | conforms true | conforms false |

  Decisive lines: TopBraid, liar `sh:conforms  true`; TopBraid, truth-teller `sh:conforms  false;`; Corese, truth-teller `sh:conforms false ;`; Jena `Exception in thread "main" java.lang.StackOverflowError`.
- Field evidence: the wild survey of the earlier audit (`semweb_ext/wild/shacl/out/qvsd-analysis.txt`): 27 files use disjoint qualified shapes, none is recursive; so no real graph hits the case.
- Impact: DIVERGENT-CONSTRUCTED. Constructed input; engines disagree with each other (TopBraid and Corese give opposite answers on the truth-teller) and two crash.

### NQSX-11: evalExpr applied to the function resource

- Source observation: `shacl12` Obs 6.
- Status: SHACL 1.2 SPARQL-Related Features, Working Draft (19 Nov 2026); 7.3 normative.
- Spec text: "Let function be the corresponding custom list parameter function in the graph where it has been defined, with f as its IRI." and "Let rs be the output nodes of evalExpr(function, focusGraph, f, scope)" (`full/shacl12/src/shacl12-sparql.txt`, 7.3; https://www.w3.org/TR/shacl12-sparql/).
- Review: `function` is a resource, not a node expression; an IRI expression would output itself. Node Expressions 6.2 evaluates `evalExpr(body, ...)` with body the value of sh:bodyExpression, and the Note at the end of 7.3 says the focus node is the function IRI, so the intent is clear. Wording slip. CONFIRMED-NARROW.
- Lean: `Sparql.evalCustomSparqlFunction` uses the body; faithful to the intent.
- Prior knowledge: #1320 "SHACL SPARQL AI Review" (closed, https://github.com/w3c/data-shapes/issues/1320) does not list it; none found. Same text in the current draft.
- Minimal input and implementations: none. Jena SHACL 6.3.0 has no node-expression classes and pySHACL 0.40.2 has no code for sh:ListParameterExpressionFunction (searched its source); TopBraid SHACL 1.5.0 was not checked for it.
- Field evidence: none.
- Impact: NOT-TESTED.

### NQSX-12: Eval arguments swapped in sh:expression

- Source observation: `shacl-af` Obs 1.
- Status: SHACL Advanced Features is a W3C Working Group Note (8 June 2017); a Note has no normative status.
- Spec text: "For each value node v where Eval(v, $expression) returns a node set that is not equal to { true } there is a validation result" and, in section 6, "Eval($expr, $this) where the first argument $expr is the given expression, $this is the current focus node" (`full/shacl-af/src/shacl-af.txt`; https://www.w3.org/TR/shacl-af/).
- Review: arguments are swapped relative to the definition in section 6. Typo. SHACL 1.2 Node Expressions 7.1 re-specifies the constraint with `evalExpr($expr, data graph, focusNode, {"value": v})`, which keeps the shape's focus node and binds the value in the scope (a different semantics from the Note: v is no longer the context node). CONFIRMED-NARROW.
- Lean: `expressionResults` uses Eval($expression, v); faithful to the intended reading.
- Prior knowledge: none found in w3c/data-shapes (searched titles and bodies for sh:expression and SHACL-AF).
- Minimal input: `cases/NQSX-12/shapes.ttl`, `data.ttl` (property shape with `sh:expression [ sh:path ex:ok ]`; b has ok true, c has ok false).
- Implementations (`outputs/NQSX-12.all.txt`, `NQSX-12.pyshacl-advanced.txt`):

| Tool | Version | Result |
|---|---|---|
| pySHACL (with -a) | 0.40.2 | one violation, `sh:value ex:c` |
| TopBraid SHACL | 1.5.0 | one violation, `sh:value                      ex:c` |
| Jena SHACL | 6.3.0 | conforms (sh:expression not implemented) |
| Corese | 4.6.2 | conforms (not implemented) |

  Both implementations that support the component evaluate the expression with the value node as context, i.e. Eval($expression, v).
- Field evidence: none.
- Impact: UNIFORM-REPAIR (2 of 2 implementations). Note for readers of the 1.2 draft: its semantics differs from what these two implement.

### NQSX-13: SHACL-JS mapping omits the parameter values

- Source observation: `shacl-af` Obs 19.
- Status: SHACL-JS is a W3C Working Group Note (8 June 2017); no normative status.
- Spec text: "Otherwise, for each focus node F and each value node V, execute ?E using a mapping { "this" : F, "value" : V }." (7.3; `full/shacl-af/src/shacl-js.txt`; https://www.w3.org/TR/shacl-js/).
- Review: the Note's own example `hasMaxLength($value, $maxLength)` needs `$maxLength`; section 5 binds only names present in the mapping and passes `undefined` for the rest, so read literally the example fails. The parameter-value binding is the rule for SPARQL validators in SHACL 6.2.3, which the Note builds on, and the Note's own text for JavaScript-based functions says that all parameter values are mapped to the JavaScript arguments by the local name of the parameter property. Omission with a clear intended reading. CONFIRMED-NARROW.
- Lean: both variants (`ex_maxlen_as_specified`, `ex_maxlen_with_params`); faithful.
- Prior knowledge: none found.
- Minimal input: `cases/NQSX-13/shapes.ttl`, `data.ttl`, `hasMaxLength2.js` (the Note's example with the parameter renamed to `maxLen2`, to avoid redefining sh:maxLength).
- Implementations: pySHACL 0.40.2 with pyduktape2 0.5.0 (`--js`): decisive lines (`outputs/NQSX-13.pyshacl-js.txt`) `sh:resultMessage "Value has more than 3 characters" ;` and `sh:value "abcdef" ] .`. Its code adds the parameter values to the arguments (the repaired reading). No implementation following the literal text exists to compare.
- Field evidence: none.
- Impact: UNIFORM-REPAIR (one implementation tested).

### NQSX-14: `a` as predicate in ShapeMap grammar

- Source observation: `shape-syntax` Obs 2.
- Status: "ShapeMap Structure and Language", Draft Community Group Report 13 July 2017 (saved `shape-map.txt`); the maintained editor's draft is in shexSpec/shape-map. Normative by its conformance section for the grammar.
- Spec text: "[4 ] subjectTerm ::= iri | 'a'" with the triple-pattern production using `iri` as predicate, and "The keyword "a" is a shortcut for the rdf:type" (sections 5 and 6; `full/shape-syntax/src/shape-map.txt`; http://shex.io/shape-map-20170713).
- Review: the printed grammar admits `a` only as subject or object, but Example 3 uses `{FOCUS a <...>}` and the prose says it is a predicate shortcut. The editor's draft (gh-pages, ED of 9 May 2019) has `predicate ::= iri | RDF_TYPE` in production [4] and keeps the prose. Fixed in the draft, not in the 2017 report. KNOWN.
- Lean: `ex3_rejected_2017`, `ex3_a_subject_2017`, `ex3_editorsDraft`; faithful.
- Prior knowledge: fixed in commit f380ca56 "amend grammar" (13 Apr 2019) of https://github.com/shexSpec/shape-map; the repository's issues (14 listed, #9 to #25) have no separate report of this slip.
- Minimal input: `cases/NQSX-14/schema.shex`, `data.ttl`, `shapemap.txt` (`{FOCUS a <http://schema.example/Some/Type>}@<http://ex.example/S>`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| shex.js (@shexjs/cli) | 1.0.0-alpha.33 | accepts the map and selects n2, which fails: `validating <http://data.example/n2> as ex:S:` (passing nodes are not printed) |
| rudof | 0.3.45 | accepts; table lists n1 OK and n2 FAIL; n3 (other type) not selected |

- Field evidence: none beyond the implementations.
- Impact: UNIFORM-REPAIR (2 of 2). PyShEx 0.9.0 has no ShapeMap text resolver and was not used.

### NQSX-15: "P's subject is A's object"

- Source observation: `shape-syntax` Obs 4.
- Status and text as NQSX-14.
- Spec text: "If A's object is a focus selector or a wildcard, P's object is a fresh variable, otherwise P's subject is A's object." (section 4; `shape-map.txt`).
- Review: P's subject was set in the previous sentence; the second clause must set P's object. Slip with a clear reading. CONFIRMED-NARROW.
- Lean: `toSparql`, `resolve_fixed_subject`; faithful.
- Prior knowledge: the sentence is still in the editor's draft of 9 May 2019 (https://shexspec.github.io/shape-map/ source at gh-pages); none of the open issues #9 to #25 mentions it.
- Minimal input: `cases/NQSX-15/` with `{FOCUS <http://ex.example/p> <http://data.example/o1>}@<http://ex.example/S>`.
- Implementations: shex.js 1.0.0-alpha.33 validates n3 (printed, n1 passes silently) and not n2; rudof 0.3.45 lists n1 OK and n3 FAIL, not n2. Both select by object. Decisive line (`outputs/NQSX-15.shexjs.txt`): `validating <http://data.example/n3> as ex:S:`.
- Field evidence: none.
- Impact: UNIFORM-REPAIR (2 of 2).

### NQSX-16: duplicate associations in the fixed ShapeMap

- Source observation: `shape-syntax` Obs 6.
- Status and text as NQSX-14.
- Spec text: "No two shape associations in a ShapeMap may have the same combination of nodeSelector and shapeLabel" (section 3) and "For each triple T in G which matches P, the fixed ShapeMap has a shape association F" (section 4; `shape-map.txt`).
- Review: a node with two matching triples or a node listed explicitly and also selected yields the same association twice. The editor's draft states "A fixed ShapeMap is a set; if the same shape association is imputed multiple times, it appears in the fixed ShapeMap only once." KNOWN, fixed in the draft.
- Lean: `resolve_duplicates`, `resolveSet`; faithful.
- Prior knowledge: https://github.com/shexSpec/shape-map/issues/14 "conversion to fixed ShapeMap can easily fail" (open); PR #15 "QueryMap resolves to FixedMap query-to-fixed-set" (merged), https://github.com/shexSpec/shape-map/pull/15.
- Minimal input: `cases/NQSX-16/` (node with two rdf:type values, `{FOCUS a _}`, and the explicit-plus-pattern map `shapemap2.txt`).
- Implementations: shex.js 1.0.0-alpha.33 prints `http://data.example/n1@http://ex.example/S` once; rudof 0.3.45 prints one row for n1 in both maps.
- Field evidence: none.
- Impact: UNIFORM-REPAIR (2 of 2 collapse duplicates).

### NQSX-17: "datatypes supported by SPARQL 1.1" in SHACL-C

- Source observation: `shape-syntax` Obs 12.
- Status: SHACL Compact Syntax, community draft (SHACL Community Group, https://w3c.github.io/shacl/shacl-compact-syntax/); the translation rules are normative in the draft.
- Spec text: "propertyType: Let ?iri be the IRI derived from the propertyType using iri. If ?iri is one of the RDF datatypes supported by SPARQL 1.1 (such as xsd:string) then produce a triple ?property sh:datatype ?iri, otherwise ?property sh:class ?iri." (`full/shape-syntax/src/shacl-compact-syntax.txt`).
- Review: SPARQL 1.1 has no list of "supported datatypes" (its operator table names a few; the XSD types are all usable as typed literals). Whether xsd:date becomes sh:datatype or sh:class decides if every date value violates the shape. The current draft has the same sentence. Two independent implementations choose differently (below), so two conformant readings give different results on a concrete input. CONFIRMED-NORMATIVE.
- Lean: parameter `Params.isSparqlDatatype` with the 17.1 list as default (`propertyType_split`); faithful to the ambiguity.
- Prior knowledge: searched w3c/shacl (30 issues) and w3c/data-shapes (773 issues, compact-syntax ones included: #194, #201, #352, #385, #418) for the sentence: no report. shaclc-parse 2.0.0 source comment: `// TODO: Make sure all SPARQL supported datatypes are here`.
- Minimal input: `cases/NQSX-17/types.shaclc`, `date.shaclc` with `date-data.ttl`, and the published file `ebg-shapes.shaclc` (euBusinessGraph/eubg-data, commit 8fdcf949, 9 Aug 2021).
- Implementations:

| Tool | Version | Result on `ex:day xsd:date .` |
|---|---|---|
| Jena shacl parse | 6.3.0 | `sh:datatype xsd:date` (also xsd:anyURI, rdf:langString as datatypes) |
| shaclc-parse | 2.0.0 | `sh:class xsd:date`, `sh:class xsd:anyURI`; sh:datatype only for its own list |
| pySHACL on Jena's shapes | 0.40.2 | `Conforms: True` for a value "1990-05-17"^^xsd:date |
| pySHACL on shaclc-parse's shapes | 0.40.2 | `Message: Value does not have class xsd:date`, `Conforms: False` |

  Decisive lines: shaclc-parse on the published file (`outputs/NQSX-17.shaclc-parse.ebg.ttl`) `_:g_29 sh:class xsd:date.`; Jena on the same file (`outputs/NQSX-17.jena.ebg.ttl`) `                          sh:or        ( [ sh:datatype  xsd:date ]`. The published file declares `xsd:date|xsd:gYearMonth|xsd:gYear` for schema:foundingDate and schema:dissolutionDate.
- Field evidence: the file above (https://github.com/euBusinessGraph/eubg-data, model/ebg-shapes.shaclc, also copied into other repositories found by code search) is parsed into unsatisfiable `sh:class xsd:date` constraints by shaclc-parse. No user report found.
- Impact: WRONG-OR-DIVERGENT-REAL. Anyone using shaclc-parse on shapes with date or URI types gets shapes that reject all values.

### NQSX-18: op:numeric-integer-divide condition

- Source observation: `xpath-functions` Obs 2.
- Status: XPath and XQuery Functions and Operators 3.1 is a W3C Recommendation (21 March 2017); 4.2.5 is normative.
- Spec text: "the result is the largest (furthest from zero) xs:integer value $N such that the following expression is true: fn:abs($N * $arg2) le fn:abs($arg1) and fn:compare($N * $arg2, 0) eq fn:compare($arg1, 0)." (`full/xpath-functions/src/fo31.txt`; https://www.w3.org/TR/xpath-functions-31/).
- Review: two problems. (1) fn:compare takes xs:string arguments; a numeric argument is a type error under the function conversion rules (XPTY0004). (2) Even with a numeric compare, for abs(arg1) less than abs(arg2) only N = 0 passes the first term, and compare(0, 0) is 0 while compare(arg1, 0) is not, so no N qualifies (1 idiv 2, which the document's own example `(3.0, 4)` gives as 0). Both follow from the printed formula. CONFIRMED-NORMATIVE.
- Lean: `idivSpec` reads the sign condition as satisfied for N = 0; faithful to the repair.
- Prior knowledge: not in the 2017 errata (https://www.w3.org/XML/2007/qt-errata/xpath-functions-errata.html, fetched 12 Dec 2026). The F&O 4.0 editor's draft of 11 Dec 2026 reads "abs($N * $arg2) le abs($arg1) and ($N eq 0 or compare($N * $arg2, 0) eq compare($arg1, 0))". I found no issue in w3c/qtspecs or qt4cg/qtspecs mentioning it (keyword search of titles and bodies of issues and PRs).
- Minimal input: `cases/NQSX-18/exprs.txt`.
- Implementations:

| Tool | Version | `1 idiv 2` | `fn:compare(1, 0)` |
|---|---|---|---|
| Saxon-HE | 12.5 | 0 | warning "Evaluation will always throw a dynamic error: An item of type xs:integer cannot be converted to xs:string" |
| elementpath | 5.1.4 | 0 | `ERROR ElementPathTypeError: 'fn:compare' function at line 1, column 4: [err:XPTY0004] 1st argument has type <class 'int'> instead of <class 'str'>` |

  Decisive line (`outputs/NQSX-18.saxon.txt`): `1 idiv 2  =>  0`.
- Field evidence: none.
- Impact: UNIFORM-REPAIR. Affects only people implementing from the text.

### NQSX-19: date to dateTime recipe with a space

- Source observation: `xpath-functions` Obs 9.
- Status: F&O 3.1 Recommendation; 19.1.4 normative recipe.
- Spec text: "TV is xs:dateTime( fn:concat( SYR , '-', SMO , '-', SDA , 'T00:00:00 ', STZ ) )" (19.1.4 item 1; `fo31.txt`).
- Review: with a timezone the string is "2002-03-07T00:00:00 Z", not a lexical dateTime; whitespace collapsing only strips the ends. Typographical slip in a recipe; the intended result is plain. CONFIRMED-NARROW.
- Lean: `literal_recipe_differences`, `castDT`; faithful.
- Prior knowledge: not in the errata. F&O 4.0 editor's draft (11 Dec 2026) reads `'T00:00:00', STZ` without the space. No issue found.
- Minimal input: `cases/NQSX-19/exprs.txt`.
- Implementations: Saxon-HE 12.5 and elementpath 5.1.4 cast `xs:date("2002-03-07Z")` correctly (Saxon `2002-03-07T00:00:00Z`) and reject the recipe string. Decisive line (`outputs/NQSX-19.saxon.txt`): `FORG0001  Invalid dateTime value "2002-03-07T00:00:00 Z" (Second must be two digits)`; elementpath: `[err:FORG0001] Invalid datetime string '2002-03-07T00:00:00 Z'`.
- Field evidence: none.
- Impact: UNIFORM-REPAIR.

### NQSX-20: date or dateTime to gMonthDay recipe

- Source observation: `xpath-functions` Obs 10.
- Status: F&O 3.1 Recommendation; 19.1.4 item 6.
- Spec text: "TV is xs:gYearMonth( fn:concat( '--', SMO '-', SDA, STZ ) )" (cast to xs:gMonthDay; `fo31.txt`).
- Review: wrong constructor (gYearMonth for a gMonthDay target) and a missing comma after SMO; the heading says gMonthDay. CONFIRMED-NARROW.
- Lean: `literal_recipe_differences`; faithful.
- Prior knowledge: not in the errata; F&O 4.0 editor's draft has `xs:gMonthDay( concat( '--', SMO , '-', SDA , STZ ) )`. No issue found.
- Minimal input: `cases/NQSX-20/exprs.txt`.
- Implementations: Saxon-HE 12.5 casts `xs:date("2002-12-25Z")` to `--12-25Z` and rejects the recipe: `FORG0001  Cannot convert '--12-25Z' to a gYearMonth`; elementpath 5.1.4: `[err:FORG0001] Invalid datetime string '--12-25Z'`. Both accept xs:gMonthDay on the same string.
- Field evidence: none.
- Impact: UNIFORM-REPAIR.

### NQSX-21: double to float by truncation

- Source observation: `xpath-functions` Obs 11.
- Status: F&O 3.1 Recommendation; 19.1.2.1 normative.
- Spec text: "if m (the mantissa of SV) is outside the permitted range for the mantissa of an xs:float value (-2^24-1 to +2^24-1), then it is divided by 2^N where N is the lowest positive xs:integer that brings the result of the division within the permitted range, and the exponent e is increased by N. This is integer division (in effect, the binary value of the mantissa is truncated on the right)." (`fo31.txt`).
- Review: applied literally to the double nearest 0.1 (mantissa 7205759403792794, exponent -56) the rule gives 13421772 × 2^-27 = 0.09999999403953552, while the decimal path in the same section (`xs:float(SV cast as xs:string)`) and IEEE 754 conversion give 13421773 × 2^-27 = 0.10000000149011612. So `xs:float(0.1e0)` and `xs:float(0.1)` would differ by the text. The text is explicit about truncation, so two readings give different values; implementations all round to nearest. CONFIRMED-NORMATIVE.
- Lean: `double_to_float_examples`; faithful (literal truncation is what is modelled).
- Prior knowledge: not in the errata; same text in the F&O 4.0 editor's draft of 11 Dec 2026; no issue found in w3c/qtspecs or qt4cg/qtspecs.
- Minimal input: `cases/NQSX-21/exprs.txt`, `float_cast.rq`, `float_cast2.rq`, `trunc_calc.py`.
- Implementations:

| Tool | Version | `xs:double(xs:float(0.1e0))` |
|---|---|---|
| calculation of the literal text | Python 3.12 | 0.09999999403953552 (mantissa 13421772, exponent -27) |
| Saxon-HE | 12.5 | 0.10000000149011612 for 0.1e0, 0.1 and "0.1" |
| RDF4J | 5.3.2 | 0.10000000149011612 (SPARQL cast) |
| Oxigraph | 0.5.14 | 0.10000000149011612 (SPARQL cast) |
| Jena, rdflib, Comunica | 6.3.0, 7.6.0, 5.5.1 | do not narrow (0.1 stays a double; not comparable) |
| elementpath | 5.1.4 | 0.1 (floats kept as Python doubles; not comparable) |

  Decisive lines: `outputs/NQSX-21.saxon.txt` `xs:double(xs:float(0.1e0))  =>  0.10000000149011612`; `outputs/NQSX-21.truncation-calc.txt` `literal text (truncate mantissa): 0.09999999403953552 mantissa 13421772 exponent -27`.
- Field evidence: none; no user report found.
- Impact: UNIFORM-REPAIR (the three implementations that really narrow to 32 bits all round to nearest, none truncates).

## Tools and versions

Apache Jena 6.3.0 (ARQ, SHACL, shaclc), Eclipse RDF4J 5.3.2, rdflib 7.6.0, pyoxigraph 0.5.14, Comunica query-sparql-rdfjs-lite 5.5.1 with n3 (Node 22.24.0), pySHACL 0.40.2 (also with pyduktape2 0.5.0), TopBraid SHACL 1.5.0, Corese 4.6.2, shex.js @shexjs/cli 1.0.0-alpha.33, rudof 0.3.45, shaclc-parse 2.0.0, Saxon-HE 12.5, elementpath 5.1.4, OpenJDK 21.0.11, Python 3.12. Exact commands: `semweb_ext/newdefects/new-query-shapes/COMMANDS.md`. Current specification versions were fetched from w3.org, https://shexspec.github.io/shape-map/ (via the gh-pages branch), https://w3c.github.io/shacl/shacl-compact-syntax/ and https://qt4cg.org/specifications/xpath-functions-40/Overview.html; trackers read with `gh issue list` and `gh pr list` (read-only) for w3c/sparql-query, sparql-protocol, sparql-results-json, -xml, -csv-tsv, sparql-entailment, data-shapes, shacl, shexSpec/shape-map, w3c/qtspecs and qt4cg/qtspecs.

## Not done

- Lean files were not re-read in this round; the Lean notes above rest on the names and descriptions in the coverage files.
- NQSX-4: no media-type registry or HTTP server was queried; NQSX-3: no server that handles the `version` parameter was installed, so the precedence conflict was not exercised.
- NQSX-5, 7, 8, 11: no implementation of the entailment regimes with triple terms, of SPARQL-RL or of SHACL 1.2 node-expression functions exists in the registries I searched. NQSX-9: the LD Patch reference implementation does not run on a current Python.
- NQSX-14 to 16: PyShEx has no ShapeMap text resolver; only two engines were compared. NQSX-12 and 13: only the implementations named support sh:expression and SHACL-JS.
- Issue searches of the W3C and ShEx repositories were by keyword over titles and bodies; the XPath trackers were searched the same way, and a fix in the 4.0 draft without a matching issue may exist under other wording.
- The bounded search for published .shaclc files covered only one GitHub code-search query; other files may show the same effect.
