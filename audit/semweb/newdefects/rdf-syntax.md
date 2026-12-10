# Turtle family (N-Triples, N-Quads, Turtle, TriG) and RDF Dataset Canonicalization (RDFC-1.0): audit of translation observations

Group rdf-syntax, ids NSYN-n. Coverage files: `audit/semweb/coverage/turtle-family.md` (observations NT-1, TG-1, TTL-1 to TTL-8, "Other") and `audit/semweb/coverage/rdfc10.md` (observations 1 to 9). Inputs, scripts and raw outputs: `semweb_ext/newdefects/rdf-syntax/` (commands in `COMMANDS.txt`). All runs 2026-12-10.

## Summary

20 observations (the grouped "Other" counted once; pure typos included).

| Verdict | Count | Ids |
|---|---|---|
| CONFIRMED-NORMATIVE | 0 | |
| CONFIRMED-NARROW | 12 | NSYN-2, 3, 4, 5, 6, 7, 8, 11, 15, 16, 17, 19 |
| KNOWN | 3 | NSYN-1, 9, 10 |
| ALREADY AUDITED | 3 | NSYN-13, 14, 18 |
| REFUTED | 2 | NSYN-12, 20 |

| Impact class (Part B run) | Count | Ids |
|---|---|---|
| WRONG-OR-DIVERGENT-REAL | 0 | |
| DIVERGENT-CONSTRUCTED | 3 | NSYN-5 (`"A"@base`), NSYN-7 (lone surrogate in `\u`), NSYN-9 (`_:a:b` in N-Triples) |
| UNIFORM-REPAIR | 3 | NSYN-1 (comment and blank lines), NSYN-3 (collections), NSYN-17 (UTF-8); also the decoded space and `>` part of NSYN-7 |
| FOLLOWS-TEXT | 1 | NSYN-6 (grammar, not the prose, for doubles) |
| NO-EFFECT | 3 | NSYN-15 (shortest path), NSYN-16 (IRI escapes for valid IRIs), NSYN-19 (examples) |
| Not tested (typos, refuted, already measured) | 10 | NSYN-2, 4, 8, 10, 11, 12, 13, 14, 18, 20 |

Results that matter most:

1. No candidate in this group is a new CONFIRMED-NORMATIVE defect. The strongest one, the N-Triples/N-Quads grammar rejecting its own Example 1 (comment line) and any whitespace-only line, is real but KNOWN: it is RDF 1.1 erratum 24 (Patel-Schneider, 29 June 2017), fixed in RDF 1.2 by prose. All six parsers tested accept those documents (UNIFORM-REPAIR).
2. RDFC-1.0: Examples 7 and 9 print wrong hashes (verified by recomputing SHA-256), Example 8 omits `#` in every IRI. The Example 7 error was fixed in the editor's draft (w3c/rdf-canon PR 230, merged 20 Jan 2026); the Examples 8 and 9 errors are still in the editor's draft of 10 Dec 2026. Editorial only; all five canonicalisers give the correct values.
3. Side finding from Part B, not a specification defect: the spec is clear that ordering is by code point (Section 5, 4.6.3), yet rdf-canonize 5.0.0 sorts by UTF-16 code unit and gets different blank node labels and line order than four other implementations on valid input (known: digitalbazaar/rdf-canonize issue 52, w3c/rdf-canon issue 232). rdf-canonize 5.0.0 and Titanium 4.1.1 also do not write U+FFFE and U+FFFF as `￾` in literals as Appendix A requires.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NSYN-1 | N-Triples [1],[7] (also N-Quads) | `triple? (EOL triple)* EOL?` with `EOL ::= [#xD#xA]+` rejects Example 1, whitespace-only lines, a trailing comment line | KNOWN | RDF 1.1 erratum 24 (2017 email), fixed in 1.2 prose | UNIFORM-REPAIR (also: N3.js and Jena accept two triples on one line) |
| NSYN-2 | TriG, Example 3 | First comment wraps onto an uncommented line | CONFIRMED-NARROW (typo) | not in errata list | NOT-TESTED (typo) |
| NSYN-3 | Turtle 7.3 | Collection triples written `objectn-1 rdf:rest objectn` (objects, not list nodes) | CONFIRMED-NARROW | unchanged in RDF 1.2 CR text; no issue found | UNIFORM-REPAIR |
| NSYN-4 | Turtle 7.2 | Key for BLANK_NODE_LABEL "the string matching PN_LOCAL" should be the label | CONFIRMED-NARROW (editorial) | same wording in RDF 1.2 CR text | NOT-TESTED (editorial) |
| NSYN-5 | Turtle 6.5 note 7 | `"A"@base`, `"A"@prefix` explicitly "not defined" | CONFIRMED-NARROW | acknowledged in the spec; still in RDF 1.2 | DIVERGENT-CONSTRUCTED (rapper rejects) |
| NSYN-6 | Turtle 2.5.2 (non-normative) | Prose regex for double differs from grammar [21] | CONFIRMED-NARROW | none found | FOLLOWS-TEXT (grammar) |
| NSYN-7 | Turtle/N-Triples UCHAR | UCHAR decoding to forbidden characters, surrogates, above U+10FFFF: spec silent | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED (surrogates); UNIFORM-REPAIR (space, `>`) |
| NSYN-8 | Turtle, Example 9 | Displayed IRI has a literal `&amp;` (HTML double escape) | CONFIRMED-NARROW (typo) | none found | NOT-TESTED (typo) |
| NSYN-9 | N-Triples [141s]/PN_CHARS_U | PN_CHARS_U contains `:` in N-Triples, not in Turtle | KNOWN | RDF 1.1 erratum 30, fixed in 1.2; W3C rdf11 tests contradict the grammar | DIVERGENT-CONSTRUCTED |
| NSYN-10 | Turtle Examples 24, 26 | Missing prefix declaration (24, 26), missing triple (26) | KNOWN | RDF 1.1 errata 21 and 4 (fixed in 1.2) | NOT-TESTED (typo) |
| NSYN-11 | TriG [160s] NIL unused; state "five" vs "six" items; N-Triples section 2 not marked non-normative | Editorial leftovers | CONFIRMED-NARROW (typos) | none found | NSYN-11c: NO-EFFECT (all six parsers reject relative IRIs in N-Triples) |
| NSYN-12 | RDFC 4.4.3 step 2.1 | Quad with one blank node twice added twice | REFUTED | text says "the set of quads" | NOT-TESTED |
| NSYN-13 | RDFC 4.4.3 step 5.3 | Order of equal N-degree hashes unspecified | ALREADY AUDITED (RDFMODEL-4) | w3c/rdf-canon#233, open | already measured |
| NSYN-14 | RDFC 4.8.3 step 5.4 | Permutation order unspecified; first of equal paths wins | ALREADY AUDITED (RDFMODEL-4, same root cause) | w3c/rdf-canon#233 | already measured |
| NSYN-15 | RDFC 4.8.1 vs 4.8.3 step 5.4.6 | "shortest" (length first) vs plain code point order | CONFIRMED-NARROW | none found | NO-EFFECT (lengths cannot differ, argument) |
| NSYN-16 | RDFC Appendix A | No explicit rule for UCHAR vs native characters in IRIREF | CONFIRMED-NARROW | issues 81, 165, 166, 167 (literals) | NO-EFFECT for valid IRIs |
| NSYN-17 | RDFC 3.1 | Hash input is a string; byte encoding not stated | CONFIRMED-NARROW | issue 78 and PR 142 added a UTF-8 remark for ordering only | UNIFORM-REPAIR (UTF-8) |
| NSYN-18 | RDFC 3.1 / N-Quads | Language tag case not normalised | ALREADY AUDITED (RDFMODEL-5) | w3c/rdf-canon#155 | already measured |
| NSYN-19 | RDFC Examples 7, 8, 9 | Wrong hashes (7, 9), wrong captions (9), IRIs without `#` (8) | CONFIRMED-NARROW (editorial) | Example 7 fixed by PR 230 (merged 20 Jan 2026); 8 and 9 not fixed | NO-EFFECT |
| NSYN-20 | RDFC 4.8.3 step 3.1 | Blank predicate (generalized quads) hashed but never related | REFUTED (out of scope for RDF 1.1) | issue 233 comments mention RDF 1.2 triple terms only | NOT-TESTED |

## Details

### NSYN-1: N-Triples grammar rejects comment lines and whitespace-only lines
- Source observation: turtle-family.md, NT-1.
- Spec text: "triple? (EOL triple)* EOL?" with "EOL ::= [#xD#xA]+" (N-Triples [1],[7]); "Comments ... continue up-to, and excluding, the end of line (EOL) ... Comments are treated as white space." (Section 7, https://www.w3.org/TR/n-triples/). N-Quads has the same shape (`statement? (EOL statement)* EOL?`).
- Review: after `triple1 . # c` the first line break is an EOL token, the comment line is white space, and its own line break is a second EOL token. `EOL EOL` is not derivable from `(EOL triple)*`, so Example 1 (non-normative, but in the document) is not in the literal language. A whitespace-only line and a comment line before the final newline fail the same way; `[#xD#xA]+` only merges directly adjacent line breaks. I could not find a sentence that resolves it in the saved text. Verdict KNOWN rather than CONFIRMED-NORMATIVE because it was reported and fixed.
- Lean: `ex1_literal_reading_rejects` (NTriples.lean) states exactly this with the flag `mergeEol := false`; faithful. Note the Lean file also notes that the theorem depends on tokenising comments as white space, which the spec says.
- Prior knowledge: RDF 1.1 errata page, item 24 "Error in the N-Triples Grammar" (Patel-Schneider, technical, "Fixed in RDF 1.2"), https://www.w3.org/2001/sw/wiki/RDF1.1_Errata ; the email behind it, 29 June 2017: "Lines containing only whitespace and/or a comment are not permitted" (summary of https://lists.w3.org/Archives/Public/public-rdf-comments/2017Jun/0000.html), follow-up 7 July 2017 https://lists.w3.org/Archives/Public/public-rdf-comments/2017Jul/0013.html . RDF 1.2 N-Triples says "A blank line, consisting of only white space and/or a comment, may appear wherever a triple production is allowed" while the grammar line `statement? ( EOL statement )* EOL?` is unchanged (https://www.w3.org/TR/rdf12-n-triples/, read via fetch summary).
- Minimal input: `inputs/nt1_example1.nt`, `nt1_wsonly_line.nt`, `nt1_crlf_comment.nt`, `nt1_header_and_trailing_comment.nt`, `nt1_two_on_one_line.nt`, `nt1_leading_ws_no_final_eol.nt`, `nt1_blank_lines_ok.nt`.
- Implementations (outputs `out/nt1_ntriples_readers.txt`, `out/nt1_nquads_readers.txt`):

| Tool | Version | Example 1, whitespace-only line, CRLF + comment, header/trailing comment | Two triples on one line |
|---|---|---|---|
| rdflib | 7.2.1 | accepts all | rejects |
| pyoxigraph (oxttl) | 0.5.14 | accepts all | rejects |
| N3.js | 2.13.12 | accepts all | accepts (2 triples) |
| RDF4J Rio | 5.1.4 | accepts all | rejects |
| Jena riot (also `--strict`) | 6.3.0, 5.2.0 | accepts all | accepts (2 triples) |
| Raptor rapper | 2.0.16 | accepts all | rejects |

- Field evidence: none beyond the working-group thread; no parser enforces the literal grammar.
- Impact: UNIFORM-REPAIR. Everyone who writes N-Triples with comments is unaffected in practice. Side note: N3.js and Jena are lenient on a grammar-forbidden input (two triples on a line), so documents valid for them may be rejected by others.

### NSYN-3: Turtle 7.3, collection triples
- Source observation: turtle-family.md, TTL-1.
- Spec text: "Each object in the collection production has a curSubject set to a novel blank node B and a curPredicate set to rdf:first. For each object objectn after the first produces a triple: objectn-1 rdf:rest objectn . Finishing the collection production creates an additional triple curSubject rdf:rest rdf:nil" (Section 7.3, https://www.w3.org/TR/turtle/).
- Review: read literally, `(1 2)` yields `1 rdf:rest 2`, a triple with a literal subject. The list nodes B_i are what is meant; the "curSubject rdf:rest rdf:nil" triple is correct because curSubject is the last B at that point. The sentence is normative (Section 7.3 is not marked non-normative; only 7.4 is) but the intended reading is unambiguous from the examples (Examples 16 to 21 and section 7.4). CONFIRMED-NARROW.
- Lean: none specific; the translation uses the B_i chain.
- Prior knowledge: the RDF 1.2 Turtle candidate text has the identical sentence (fetched https://www.w3.org/TR/rdf12-turtle/). No issue found by search; absence of evidence.
- Minimal input: `inputs/ttl1_collection.ttl`.
- Implementations (`out/ttl_turtle_readers.txt`): rdflib 7.2.1, pyoxigraph 0.5.14, N3.js 2.13.12, Rio 5.1.4, Jena 6.3.0 and 5.2.0, rapper 2.0.16 all give 15 triples forming proper rdf:first/rdf:rest chains with `rdf:nil` terminators for `(1 2 3)`, `()` and `((:a) :b)`.
- Impact: UNIFORM-REPAIR. Spec readers writing a new parser from section 7.3 alone could be misled.

### NSYN-5: `"A"@base` and `"A"@prefix`
- Source observation: TTL-3.
- Spec text: "The strings '@prefix' and '@base' match the pattern for LANGTAG ... This specification does not define whether a quoted literal followed by either of these tokens (e.g. "A"@base) is in the Turtle language." (Turtle 6.5 note, saved text line 565).
- Review: the gap is deliberate and stated; not a hidden defect. Weakest verdict CONFIRMED-NARROW. The grammar itself derives `"A"@base` (LANGTAG), so the Lean choice (language tag) is the grammar's.
- Prior knowledge: still undefined in RDF 1.2 (fetched). 
- Minimal input: `inputs/ttl3_only_base.ttl`, `ttl3_only_prefix.ttl`, `ttl3_only_version.ttl`.
- Implementations (`out/ttl3_individual_readers.txt`):

| Tool | `"A"@base` | `"B"@prefix` | `"C"@version` |
|---|---|---|---|
| rdflib 7.2.1, pyoxigraph 0.5.14, Rio 5.1.4 | language tag | language tag | language tag |
| Jena 6.3.0 and 5.2.0 | language tag | language tag | language tag |
| N3.js 2.13.12 | language tag | language tag | error (treats `@version` as directive) |
| rapper 2.0.16 | error | error | not run |

- Field evidence: none found. Language tags "base" or "prefix" do not occur in practice.
- Impact: DIVERGENT-CONSTRUCTED; constructed input only, and the spec allows it.

### NSYN-7: UCHAR decoding to forbidden characters, surrogates, above U+10FFFF
- Source observation: TTL-5.
- Spec text: IRIREF `'<' ([^#x00-#x20<>"{}|^`\] | UCHAR)* '>'` (Turtle [18], N-Triples [8]); the sentence in N-Triples section 7 "Unicode code points only in the range U+0 to U+10FFFF inclusive are allowed." says nothing about escapes that decode to disallowed characters.
- Review: the specification is silent. An escape ` ` or `>` inside an IRIREF decodes to a character the unescaped production forbids, and `\uD800` is a code point but not a Unicode scalar value. Two conformant readings exist for surrogates, therefore real divergence; but with no statement in the text this is a gap, not a contradiction. CONFIRMED-NARROW.
- Prior knowledge: no issue found in the tracker searched (w3c/rdf-tests and rdf-turtle not exhaustively searched).
- Minimal input: `inputs/ttl5_uchar_space_in_iri.nt`, `ttl5_uchar_gt_in_iri.nt`, `ttl5_uchar_surrogate_iri.nt`, `ttl5_uchar_surrogate_literal.nt`, `ttl5_uchar_above_10ffff.nt`.
- Implementations (`out/ttl5_nt_edge_readers.txt`):

| Input | rdflib 7.2.1 | pyoxigraph 0.5.14 | N3.js 2.13.12 | Rio 5.1.4 | Jena 6.3.0 | Jena 5.2.0 | rapper 2.0.16 |
|---|---|---|---|---|---|---|---|
| IRI with ` ` | reject | reject | reject | reject | reject | reject | reject |
| IRI with `>` | reject | reject | reject | reject | reject | reject | reject |
| IRI with `\uD800` | accept (later UnicodeEncodeError when written) | reject | reject | reject | reject | accept with warning | accept, keeps escape |
| literal with `\uD800` | accept (same later error) | reject | reject | accept | reject | accept | accept, keeps escape |
| literal with `\U00110000` | reject | reject | reject | reject | reject | (not run, same family) | error but outputs triple |

- Field evidence: none searched in detail.
- Impact: DIVERGENT-CONSTRUCTED for surrogates (and between Jena 5.2.0 and 6.3.0); UNIFORM-REPAIR for decoded space and `>` (all reject, i.e. the text should say they are errors).

### NSYN-9: `:` in N-Triples blank node labels
- Source observation: TTL-7 (known).
- Spec text: N-Triples "[144s] PN_CHARS_U ::= PN_CHARS_BASE | '_' | ':'" used by BLANK_NODE_LABEL [141s]; Turtle's PN_CHARS_U has no `:`. So `_:a:b` is valid N-Triples under the printed grammar.
- Review: errata item 30 "Align blank node labels across NT and TTL" (Seaborne, technical, fixed in RDF 1.2). The W3C RDF 1.1 N-Triples test suite contradicts the grammar: `nt-syntax-bad-bnode-01` (`_::a`) and `-02` (`_:abc:def`) are negative syntax tests, "Colon in bnode label not allowed" (https://github.com/w3c/rdf-tests/tree/main/rdf/rdf11/rdf-n-triples). KNOWN.
- Minimal input: `inputs/w3c_nt-syntax-bad-bnode-01.nt`, `w3c_nt-syntax-bad-bnode-02.nt`, `nt_bnode_colon.nt`.
- Implementations (`out/ttl7_bnode_colon_readers.txt`): rdflib 7.2.1 accepts all three; rapper 2.0.16 accepts all three; pyoxigraph 0.5.14, N3.js 2.13.12, Rio 5.1.4, Jena 6.3.0 and 5.2.0 reject all three (agreeing with the test suite, against the 1.1 grammar text).
- Field evidence: no real data found; an unrelated GitHub project reports colon labels from its own generator being rejected (not a W3C-implementation report).
- Impact: DIVERGENT-CONSTRUCTED. rdflib and Raptor fail two W3C negative tests; the other four fail the printed 1.1 grammar.

### NSYN-15: "shortest" vs code point order in 4.8.1 and step 5.4.6
- Source observation: rdfc10.md, 4.
- Spec text: "we consider a gossip path encoded via the string s to be shortest provided that: 1. The length of s is less than or equal to the length of any other gossip path string s'. 2. If s and s' have the same length ..., s is code point ordered less than or equal to s'. For example, abc is shorter than bbc, whereas abcd is longer than bcd." (4.8.1, informative) versus step 5.4.6 "if ... path is less than chosen path when considering code point order" (https://www.w3.org/TR/rdf-canon/).
- Review: the two differ for strings of different lengths. They can only differ if two permutations of the same blank node list give paths of different length. In 5.4.4 every unlabelled node of the list receives a temporary identifier from the copy of issuer before any recursion, so the multiset of identifiers in the first part of the path is the same for all permutations; the recursion part only adds `_:id<64-hex-digit hash>` for the same set of nodes with ids already issued. The path length is therefore identical for all permutations of one list, and the 5.4.6 comparison is only ever between equal-length strings. This is an argument from the text, not a machine proof. Informative text only; CONFIRMED-NARROW.
- Lean: `early_exit_irrelevant` only checks examples; not a proof of this claim.
- Prior knowledge: searched w3c/rdf-canon issues for "shortest", "gossip path" (issues 111, 113, 134 on terminology); nothing on this inconsistency.
- Implementations: none can differ by the argument; NO-EFFECT.

### NSYN-16: Appendix A, IRIREF
- Source observation: rdfc10.md, 5.
- Spec text: "Each code point can be represented by only one of UCHAR, ECHAR, or unencoded character, where the relevant production allows for a choice in representation." followed by rules only for STRING_LITERAL_QUOTE (Appendix A, https://www.w3.org/TR/rdf-canon/#canonical-quads).
- Review: IRIREF allows UCHAR or native; Appendix A says "updates and extends Canonical N-Triples", and Canonical N-Triples says "Characters MUST NOT be represented by UCHAR" (N-Triples section 4). Read together, native characters. So the gap is small. Valid IRIs contain no character that needs escaping; only DEL, C1 controls and non-characters (not valid IRI characters anyway) leave room for doubt. CONFIRMED-NARROW.
- Prior knowledge: w3c/rdf-canon 81, 165, 166 and 167 (https://github.com/w3c/rdf-canon/pull/167) concern the escapes in literals ("characters outside of the XML Char production are encoded via UCHAR").
- Minimal input: `canon_inputs/c1_iri_nonascii_*.nq`, `c2_iri_*.nq`.
- Implementations (`out/canon/`, `out/canon_comparison_sorted.txt`): for a valid non-ASCII IRI (U+00E9, U+1F600) native or escaped input, pyoxigraph 0.5.14, rdf-canonize 5.0.0, Ruby rdf-normalize 0.7.0 and Titanium RDFC 4.1.1 all write native characters (PyLD 3.3.0 does not decode `\u` in its N-Quads input and so differs on the escaped form only). For DEL, C1 and U+FFFE inside an IRI: rdf-canonize, Titanium and PyLD write them native; pyoxigraph rejects at parse; rdf-normalize raises a writer error. These are not valid IRIs.
- Impact: NO-EFFECT for valid input.

### NSYN-17: byte encoding of the hash input
- Source observation: rdfc10.md, 6.
- Spec text: "The hash of a string s, is the lower-case, hexadecimal representation of the result of passing s through a cryptographic hash function." (Section 4.1, overview). Only the code point order definition mentions UTF-8.
- Review: unstated but obvious (UTF-8). CONFIRMED-NARROW.
- Evidence: for 12 two-blank-node datasets with astral and U+FF5E characters (`canon_inputs/c5_order_hash_*.nq`), an independent SHA-256 over UTF-8 reproduces the labels issued by pyoxigraph in all 12; hashing the same strings as UTF-16 (either byte order) fails in 8 to 11 of 12 (`out/obs6_hash_encoding_check.txt`). pyoxigraph, Ruby rdf-normalize, Titanium and PyLD agree with each other on 10 of 12 files; the remaining difference is NSYN-17a below.
- Prior knowledge: https://github.com/w3c/rdf-canon/issues/78 (point 1) and PR 142 added a note on UTF-8 and code point order only.
- Impact: UNIFORM-REPAIR (UTF-8 everywhere tested).
- Side finding (implementation, not specification): rdf-canonize 5.0.0 sorts by UTF-16 code unit. On `c5_order_hash_03/07` it issues the opposite labels to the other four, and on `c4_order_ground.nq` writes U+1F600 before U+FF5E. The specification text is explicit (Section 5 and 4.6.3, "Unicode code point order"), so this is an implementation defect; it is known (https://github.com/digitalbazaar/rdf-canonize/issues/52, open since 2022; https://github.com/w3c/rdf-canon/issues/232, test gap, 3 Oct 2026, proposal test078 in PR 234). Titanium 4.1.1 (Java) uses code point order here. Only inputs mixing U+E000 to U+FFFF with characters above U+FFFF in the compared position are affected.
- Side finding: for U+FFFE and U+FFFF in a literal, Appendix A requires `￾`/`￿` (not in XML 1.1 Char). pyoxigraph and rdf-normalize comply; rdf-canonize 5.0.0 and Titanium 4.1.1 write the raw character (inputs `c3_lit_fffe_*.nq`, `c3_lit_ffff_*.nq`). Ruby rdf-normalize 0.7.0 also writes a lone backslash in a literal unescaped (`c3_lit_quote_bslash_escaped`: `"a\"\b"` where `"a\"\\b"` is right). I did not look for existing reports of these.

### NSYN-19: errors in Examples 7, 8, 9
- Source observation: rdfc10.md, 8.
- Spec text and checks (SHA-256 recomputed, `python3 -I`):
  - Example 7: the paragraph "af54b9512b…_:c14n1, which hashes to 767a5e66f5…" is spurious (the arithmetic is right, the paragraph does not belong); the next paragraph says `b7956ea1d6…_:c14n1` hashes to fbc300de5a…, but it hashes to 2c0b377baf… (as Table 18 says).
  - Example 9: Table 21/22 print the first-degree hash a994e40b57… as the related hash; the related hash is sha256("o<http://example.com/#p1>" + a994e40b57…) = 3d96946f27… (as the "data to hash" line says). Table 27 "Result for e0" (fbc300de5a…, issuer {e0: b0}) is the result for e2: hash 39d609fcd8… with {e2: b0, e3: b1} (Table 24 in the REC text says e2). Captions of Tables 21 and 25 say "e2 related to e0" for rows that relate e3.
  - Example 8: `<http://example.com/p> <http://example.com/q> _:c14n0 .` where Example 2 with the stated directives (`BASE <http://example.com/>`, `PREFIX : <#>`) gives `<http://example.com/#p>`.
- Prior knowledge: Example 7 fixed in the editor's draft by https://github.com/w3c/rdf-canon/pull/230 (merged 2026-01-20; removes the spurious paragraph and corrects the hash). I fetched https://w3c.github.io/rdf-canon/spec/ on 2026-12-10: Table 27 still shows fbc300de5a… and Example 8 still has the IRIs without `#`. Not found as reported issues.
- Impact: NO-EFFECT (examples only); implementations produce the right values (the translator's test suite run reproduces them).

### One-line items
- NSYN-2 (TG-1): confirmed in the HTML: "# This document contains a same data as the" then "previous example." on its own line, so the printed Example 3 is not TriG. Typo, not in errata list.
- NSYN-4 (TTL-2): BLANK_NODE_LABEL row says the key is "the string matching the second argument, PN_LOCAL"; no such argument exists. Same wording in RDF 1.2 CR text (fetched). Editorial.
- NSYN-6 (TTL-4): Turtle 2.5.2 prose (non-normative section) gives mantissa regexes `[+-]?[0-9]+\.[0-9]+`, `[+-]?\.[0-9]+`, `[+-]?[0-9]`; grammar [21] also allows `1.e5` and `12e3`. All seven parser runs accept `1.e5`, `.5e3`, `1.5E+2` and `7E-1` as xsd:double (`out/ttl_turtle_readers.txt`); rdflib alone rewrites the lexical form (`1.e5` becomes `100000.0`). Follows the grammar.
- NSYN-8 (TTL-6): HTML source of Turtle Example 9 has `&amp;amp;`, displayed as `&amp;`. Typo.
- NSYN-10 (TTL-8): errata 21 (examples 24 and 26 missing prefix) and 4 (missing triple), both "Fixed in RDF 1.2" per https://www.w3.org/2001/sw/wiki/RDF1.1_Errata .
- NSYN-11: NIL unused in TriG, "five" vs "six" state items: typos. N-Triples section 2 "IRIs may be written only as absolute IRIs": all six parsers reject `<s> <p> <o> .` (`inputs/nt_relative_iri.nt`); NO-EFFECT.
- NSYN-12 (RDFC obs 1) REFUTED: the same step says "relating each blank node with the set of quads of which it is a component", so a quad containing a blank node twice is stored once; test 018 agrees.
- NSYN-13 (obs 2) ALREADY AUDITED: RDFMODEL-4, w3c/rdf-canon#233 (open; maintainer confirmed "a bug in our spec", 1 Nov 2026; later comment shows the defect also involves the graph name).
- NSYN-14 (obs 3): the choice of issuer among equal paths only matters if two different orderings give the same path string, which needs equal recursive hashes for different nodes, the same condition as #233 at depth. Same root cause as RDFMODEL-4; no separate witness found or sought.
- NSYN-18 (obs 7): RDFMODEL-5, w3c/rdf-canon#155.
- NSYN-20 (obs 9) REFUTED as a defect: RDFC-1.0 is defined on RDF 1.1 datasets; blank predicates cannot occur. Not tested (no tool accepts them in N-Quads).

## Tools and versions

| Tool | Version | Source |
|---|---|---|
| rdflib | 7.2.1 | pip (venv from the earlier audit) |
| pyoxigraph | 0.5.14 | pip |
| N3.js | 2.13.12 | npm |
| rdf-canonize | 5.0.0 | npm |
| PyLD | 3.3.0 | pip (URDNA2015; it rejects "RDFC-1.0") |
| Ruby rdf-normalize | 0.7.0 (rdf 3.3.4) | gem, `algorithm: :rdfc10` |
| Titanium RDFC (Java) | 4.1.1 (+ n-quads 2.2.0) | Maven Central jars |
| RDF4J Rio | 5.1.4 | Maven Central |
| Apache Jena riot | 6.3.0, 5.2.0 | apache archive tarballs |
| Raptor rapper | 2.0.16 | system package |
| gh CLI | 2.46.0 | system (read-only API calls on public issues) |

All installs are the earlier audit's (`$DATA/rdf-model/wild`); nothing new was installed. Scripts in `semweb_ext/newdefects/rdf-syntax/scripts/` (the N3.js and rdf-canonize drivers are copied to `$DATA/rdf-model/wild/js/_nd_*.mjs` to run next to `node_modules`).

## Not done

- No sophia_c14n (Rust), json-gold (Go) or dotNetRDF canonicalisation runs for the new inputs (the Rust and Go builds exist from the earlier audit; five canonicalisers suffice for the questions asked).
- Not run: the W3C Turtle/N-Triples test suites as a whole (only the two bnode colon tests and the inputs above).
- RDF4J has no N-Quads module in the reused install, so N-Quads was not run on Rio.
- NSYN-15 is argued from the text only; no instrumented implementation was used to confirm that path lengths never differ.
- No evidence from real published data was found for any item; none was searched for beyond the issue trackers named.
- Turtle/TriG parsers were not run on the TriG examples (TriG Example 3 typo is a copy-paste matter).
