# Linked Data Patch Format (LD Patch): Lean translation coverage

## Documents

- Linked Data Patch Format, **W3C Working Group Note 28 July 2015** (not a Recommendation: the Status section says it "was previously published as a Candidate Recommendation" and was taken "off the W3C Recommendation track" for lack of implementations). This version http://www.w3.org/TR/2015/NOTE-ldpatch-20150728/, fetched from https://www.w3.org/TR/ldpatch/. Editors Bertails, Champin, Sambra. Saved: `$DATA/semweb-audit-scratch/full/ld-patch/src/ldpatch.html` (text dump `ldpatch.txt`); the two figures of Appendix A as `src/fig-alt-update-list.svg`, `src/fig-alt-update-list-2.svg` (read for their labels only).
- Errata: the document links no errata page; https://www.w3.org/2015/ldpatch-errata answers 404. None saved.
- Test suite named on the title page, https://github.com/pchampin/ld-patch-testsuite (branch `master`), saved under `src/ts/ld-patch-testsuite-master/`: `manifest.ttl` (51 evaluation tests, 10 of them the document's examples), `manifest-syntax.ttl` (77 syntax tests), `turtle/manifest-ldpatch.ttl` (375 Turtle tests adapted to LD Patch). 503 tests in all.
- Lean: umbrella `Owl2Verify/SemWeb/Full/LdPatch.lean`, parts `Owl2Verify/SemWeb/Full/LdPatch/{Rdf, Syntax, Lexical, Parser, Exec, Theorems, Conformance, Examples1, Examples2, Examples3, TestSuiteBase, TestSuite1..5}.lean`, namespace `Owl2Verify.SemWeb.Full.LdPatch`. No other `Owl2Verify` module is imported. Only the idea of the `cps!` macro (string literal to code points at elaboration time) is taken from `Full/TurtleFamily/Base.lean`, re-implemented in `Rdf.lean`.
- Earlier work: there is no fragment module `Owl2Verify/SemWeb/*.lean` for LD Patch. LD Patch was already translated as the secondary document of `Full/SparqlRl` (`audit/semweb/coverage/sparql-rl.md`, 27 inventory items, files `SparqlRl/LdPatch/*`). This module is independent of it (not imported, nothing copied) and goes further: an executable parser of the concrete syntax instead of an EBNF recogniser, Turtle semantics of argument graphs, the official test suite, and general proofs. Where its observations are met again they are marked "already in sparql-rl.md".
- Generator scripts (test equipment, outside the repository): `$DATA/semweb-audit-scratch/full/ld-patch/gen/{gen.py, probe.py, final.py}`; probe output `scratch/probe.out`; axioms check `scratch/axioms.lean`, `scratch/axioms.out`; compile helper `scratch/c.sh`.

## Summary

- Inventory: **153 items**: **131 full, 5 simplified, 6 parameter, 0 omitted, 11 informative**. One row per grammar production (64), per error condition of 4.3.8 (11), per operation, per definition and per algorithm step; non-normative sections have one row each.
- Lean: 6,067 lines in 18 files, of which 2,870 lines are the generated test-suite files; **626 theorems** (126 written by hand, 500 generated test-suite theorems), 2 `example`s. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`.
- What is translated: the abstract patch (Section 3, 4.3), every terminal and non-terminal production of Section 6 as an executable parser on Unicode code points, Turtle semantics of `triples` and `collection` producing argument graphs (4.1), IRI resolution against the target IRI (a parameter), document-scoped blank nodes that are provably fresh for the target graph, path expressions (4.2), the seven operations (4.3.1-4.3.7, UpdateList by the Appendix A algorithm and its list-level meaning), every error condition of 4.3.8 with its status code, atomicity, unambiguous blank nodes (4.3.9), the four conformance classes (Section 3), the HTTP layer of a server, and the Appendix B constants.
- Validation: all 24 examples of the document and both figures; 500 of the 503 test-suite cases, proved in the kernel; the 3 others disagree, for a reason the document does not settle (Observation 13).
- The three most important limits, in plain words:
  1. The parser is a hand-written recursive-descent parser, not the EBNF itself. It agrees with the grammar on all 24 examples and on 218 syntax tests plus 284 evaluation tests of the official suite, but agreement with the EBNF is not proved. Keyword and token choices are made greedily ("AddNew" before "Add", a prefixed name before the keyword `a`).
  2. Things the document delegates are parameters or simplified: IRI resolution (RFC 3986) is a parameter, and the examples use a small sample resolver. Literals are kept as lexical form plus tag (no value spaces, no datatype or language-tag checks). An IRI whose `\u` escapes decode to forbidden characters is not rejected (Observation 13). What LDP and RFC 5789 decide around the PATCH request (allowed methods, preconditions, conflicting state, the success code) is a parameter; other media types are answered 415. Requests are served one at a time, so a GET sees the graph before or after a whole PATCH.
  3. Two claims are only checked on examples, not proved in general: that the Appendix A algorithm achieves the list-level meaning of 4.3.7, and that the ambiguous node `_:b1` of Example 24 cannot be reached by any path. Fuel bounds for the parser, list walks and the Cut closure are modelling notes, not proved sufficient.
- Possible defects in normative text: Observations 1 and 2. Both are editorial slips in prose of normative sections: 4.3.1 names `_:b2` where its own example gives `_:b1`, and 4.3.9 says removing `_:b2` leaves an equivalent graph where `_:b1` is meant. The second one is proved in `Examples3`: `example24_remove_b1`, `example24_remove_b2_not_equivalent`.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, 1 | Introduction, purpose, relation to SPARQL Update | - | informative | Non-normative. |
| 2.1 | Full example (Examples 1-3) | `Examples1.example2_status`, `example2_result`, `example2_iso`, `example1_size`; `TestSuite.t_spec_examples_1_2_3` | full | Non-normative, but used as checks. |
| 2.2 | rdf:List examples (Examples 4-18) | `Examples2.example4`, `example5_list`..`example17_list`, `example5_graph`..`example17_graph`; `TestSuite.t_spec_examples_4_*` | full | Checked at list level and at graph level (up to blank node names). |
| 3 | Non-normative parts; RFC 2119 keywords | - | informative | Editorial. Each keyword is translated where it occurs. |
| 3 | Four conformance classes | `ConformanceClass` | full | |
| 3 | Conforming document: "a Unicode string that conforms to the grammar" | `ConformingDocument` | simplified | Read as "the reference parser accepts it". That includes the parse-time checks of 4.3.8 (Observation 14). Not proved equal to the EBNF. |
| 3 | Conforming parser; result "a Linked Data patch" | `ConformingParser`, `parse_conforms`, `Patch` | full | |
| 3 | Literals: lexical form and an optional language tag or datatype IRI | `LitTag`, `Term.lit`, `pRDFLiteralOpt` | full | `^^xsd:string` is taken as the simple literal (Observation 11). |
| 3 | Conforming processor: semantics of Section 4; "return a new graph or update the input graph in place" | `ConformingProcessor`, `applyPatch`, `applyPatch_conforms` | full | Results compared up to the names of new blank nodes. In-place update and returning a new graph are the same function here. |
| 3 | Conforming server: PATCH as in LDP; "MUST handle errors as defined in the Error Handling section" | `ConformingServer`, `serve`, `serve_conforms`, `PatchRequest`, `HttpLayer`, `httpServe`, `ConformingHttpServer`, `httpServe_conforms` | parameter | A server receives HTTP PATCH requests (target, `Content-Type`, header fields, document). What LDP PATCH and RFC 5789 decide on their own (allowed methods, preconditions, conflicting state, 200 or 204 on success) is the argument `HttpLayer`; a document of another media type is answered 415; an LD Patch document is handled as 4.3.8 requires. The reference server is proved to conform for every HTTP layer. |
| 3 | Format IRI `http://www.w3.org/ns/formats/LD_Patch` | `formatIri` | full | |
| 4 | Target IRI and target graph; a prologue then statements; a prologue of prefixes; each statement binds or modifies | `parse` (argument `target`), `Patch`, `Stmt`, `pLdPatch` | full | |
| 4.1 | Turtle semantics for `triples` and `collection` give an "argument graph" | `pTriples`, `pPredObjList`, `pObjectList`, `pBNPL`, `mkCollection`, `collArcs`, `ArgGraph` | full | Turtle's semantics for these productions is written out, not imported. |
| 4.1 | "The base IRI used to resolve relative IRIs is the target IRI" | `PSt.base`, `Env.resolve`, `sampleEnv` | parameter | RFC 3986 resolution is `Env.resolve`. The sample resolver covers the examples only. |
| 4.1 | Variables allowed in subject and object positions | `PNode.var`, `pVarUseOpt`, `ESt.node` | full | |
| 4.1 | "The value of a variables is the last node to which it was bound" | `ESt.node`, `ESt.exec` (bind conses), `Examples3.rebind` | full | |
| 4.1 | "The scope of blank node identifiers is the whole LD Patch document" | `labelBNode`, `PSt.labels`, `Examples3.bnode_scope` | full | |
| 4.1 | Blank node identifiers denote fresh nodes, "distinct from any node initially present in the target graph" | `shiftTerm`, `Graph.freshBound`, `patch_bnode_fresh`, `shift_fresh_not_in`, `Examples3.bnode_no_interference` | full | Fresh nodes are numbered after the target graph's own fresh nodes. |
| 4.1 | Mechanisms for pre-existing blank nodes; pathological cases out of scope | - | informative | Informative. Its formal content is 4.3.9. |
| 4.2 | Path: Steps (after `/`) and Constraints, applied "in order from left to right" | `Path`, `PathElt`, `evalPath` | full | |
| 4.2 | `/` is a left-associated operator on node sets | `evalPath`, `evalElt` | full | |
| 4.2 | A Constraint is a predicate on the node set; inside a Filter that set "becomes the left operand for /" | `evalElt` (filter case) | simplified | Read as: the enclosed path runs from each node separately (Observation 5). |
| 4.2 | StepForward | `stepFwd`, `Step.fwd` | full | |
| 4.2 | StepBackward (`^`) | `stepBwd`, `Step.bwd` | full | |
| 4.2 | StepAt n >= 0: n `rdf:rest` arcs then one `rdf:first`, "equivalent to a sequence of n+1 StepForwards" | `stepAt`, `Examples3.stepAt_forwards` | full | |
| 4.2 | StepAt with negative n: "the n-th element from the end of the list" | `stepAt`, `listMembers`, `Examples3.stepAt_examples` | full | Needs a well-formed collection at the node (Observation 4). |
| 4.2 | Unicity `!`: "exactly one node" | `PathElt.unicity`, `unicity_one`, `Examples3.err_unicity` | full | A violation inside a filter is also 422 (Observation 6). |
| 4.2 | Filter `[ path ]`: keeps nodes from which the path reaches at least one node | `PathElt.filter`, `Examples3.stepBwd_filter` | full | |
| 4.2 | Filter `[ path = value ]`: keeps nodes from which the value is reached | `PathElt.filter`, `Examples1.example20` | full | |
| 4.3.1 | Bind binds an RDF term to a variable; exactly one node; usable afterwards; can be overridden | `Stmt.bind`, `ESt.exec`, `bind_effect`, `Examples3.rebind` | full | |
| 4.3.1 | Components Var, Value, Path; a missing Path is the empty path | `Stmt.bind`, `pStatement`, `pPath` | full | |
| 4.3.1 | Var: "a unique name"; `?` is not part of the name | `lexVAR1` | full | "Unique" against rebinding: Observation 8. |
| 4.3.1 | Value: the starting point of the path | `ESt.exec` (bind) | full | |
| 4.3.1 | Example 20: binds `?event` "i.e. _:b2" | `Examples1.example20`, `example20_ast` | full | The text says `_:b2`; the example graph gives `_:b1` (Observation 1). |
| 4.3.2 | Add: "All triples in g must be added" | `Stmt.add`, `add_effect`, `Examples1.example21` | full | |
| 4.3.2 | Add does not fail on existing triples | `add_not_422`, `Examples1.example21_existing` | full | |
| 4.3.3 | AddNew fails on an existing triple | `Stmt.addNew`, `addNew_effect`, `Examples1.addNew_deleteExisting` | full | |
| 4.3.4 | Delete: "All triples in g must be removed" | `Stmt.delete`, `delete_effect`, `Examples1.example22` | full | |
| 4.3.4 | Delete does not fail on missing triples | `delete_not_422`, `Examples1.example22_missing` | full | |
| 4.3.4 | Blank node identifiers in Delete match only nodes added earlier by the same document | `labelBNode`, `shiftTerm`, `Examples3.bnode_scope`, `bnode_no_interference` | full | |
| 4.3.5 | DeleteExisting fails on a missing triple | `Stmt.deleteExisting`, `deleteExisting_effect`, `Examples3.bnode_no_interference'` | full | |
| 4.3.6 | Cut: outgoing arcs of b, recursively for blank-node objects, then incoming arcs of b | `cutSet`, `cutRemoved`, `cutGraph`, `cut_isolates`, `cut_sub`, `Examples1.example23` | full | Closure runs `|G|+1` rounds (modelling note). |
| 4.3.7 | UpdateList "replaces a slice of a list by another list" | `sliceReplace`, `updateListAlg`, `Examples2.appendixA_agrees` | full | The processor uses Appendix A. Agreement with `sliceReplace` is checked on 10 slices, not proved. |
| 4.3.7 | Four components: variable or IRI, predicate, slice, argument graph with a collection | `Stmt.updateList`, `Coll`, `Coll.graph` | full | |
| 4.3.7 | Slice: optional 0-based `imin`, `imax`; negative counts from the end; omitted means the length; slice preceded by `imin` elements and spanning `imax - imin` | `Slice`, `normIdx`, `normSlice`, `sliceOf`, `normSlice_range`, `sliceReplace_length`, `sliceReplace_prefix`, `Examples2.slice_last` | full | |
| 4.3.7 | The six slice examples on `( "lorem" ... "amet" )` | `Examples2.slice_2_4`, `slice_0_`, `slice_3_`, `slice_m2_`, `slice_2_2`, `slice__` | full | |
| 4.3.8 | Atomic application, no partially modified representation; on failure no change applied | `serve`, `serve_atomic`, `httpServe_atomic`, `HttpReq`, `httpRun`, `committed`, `gets_committed`, `Examples3.atomic_example` | full | All-or-nothing on the result; with GET and PATCH requests served one at a time, every GET answers the initial graph or the graph after complete PATCHes (`gets_committed`), never a partially modified one. |
| 4.3.8 | Failures otherwise use the error codes of RFC 5789 Section 2 | `HttpLayer.precheck`, `httpServe`, `ConformingHttpServer` | parameter | RFC 5789 Section 2.2 codes that do not come from LD Patch (404, 405, 409 Conflicting state, 412) are given by the argument `HttpLayer.precheck`; 415 Unsupported patch document is answered for other media types; 400 and 422 as 4.3.8 names them. |
| 4.3.8 | Bind fails to match exactly one node: 422 | `EErr.bindNotOne`, `Examples3.err_bind` | full | |
| 4.3.8 | Unicity violated: 422 | `EErr.unicity`, `Examples3.err_unicity` | full | |
| 4.3.8 | Cut removes no triple: 422 | `EErr.cutNothing`, `Examples3.err_cut_nothing` | full | |
| 4.3.8 | Cut on a variable not bound to a blank node: 422 | `EErr.cutNotBNode`, `Examples3.err_cut_not_bnode` | full | |
| 4.3.8 | DeleteExisting removes a missing triple: 422 | `EErr.deleteExistingMissing`, `Examples1.addNew_deleteExisting` | full | |
| 4.3.8 | AddNew adds an existing triple: 422 | `EErr.addNewExisting`, `Examples1.addNew_deleteExisting` | full | |
| 4.3.8 | UpdateList: no unique object, or not a well-formed collection: 422 | `EErr.noUniqueObject`, `EErr.notCollection`, `listMembers`, `Examples3.err_updateList_object` | full | "Well-formed collection" defined by us (Observation 4). |
| 4.3.8 | Slice indexes in the wrong order: parse fails, 400 | `PErr.sliceOrder`, `pSlice`, `Examples3.err_slice_order` | simplified | Only indexes of the same sign can be compared before the list is known. Mixed signs out of order give 422 (Observation 3). |
| 4.3.8 | Index greater than the list length: 422 | `EErr.sliceRange`, `normIdx`, `Examples2.slice_too_long`, `Examples3.err_slice_length` | full | Negative indexes before the start are also 422 (Observation 7). |
| 4.3.8 | Undeclared prefix: parse fails, 400 | `PErr.undeclaredPrefix`, `pIriOpt`, `Examples3.err_prefix` | full | |
| 4.3.8 | Unbound variable: parse fails, 400 | `PErr.unboundVar`, `pVarUseOpt`, `varsBoundBefore`, `Examples3.err_unbound`, `Examples1.example2_parsed` | full | The processor also maps an unbound variable to 400 (`EErr.unbound`). |
| 4.3.8 | Note: 422 is defined in RFC 4918 | `EErr.code` | full | Only the number. |
| 4.3.9 | Unambiguous blank node: some IRI or literal n and path p with p({n}) = {b} | `Unambiguous`, `Ambiguous`, `Pathological`, `constNode` | full | |
| 4.3.9 | Example 24: `_:b2`, `_:b3` unambiguous; `_:b1` ambiguous | `Examples3.example24_b2`, `example24_b3`, `example24_b1_samples`; `TestSuite.t_spec_example24_positive`, `t_spec_example24_negative` | simplified | `_:b1` is checked on 4 sample paths only; the claim about all paths is not proved. |
| 4.3.9 | "if we remove _:b2 and all its triples ... semantically equivalent" | `Examples3.example24_remove_b1`, `example24_remove_b2_not_equivalent` | full | Proves the claim for `_:b1` and refutes it for `_:b2` (Observation 2). Simple entailment is used through the interpolation lemma of RDF 1.1 Semantics. |
| 4.3.9 | A graph of blank nodes only: all its nodes ambiguous | `allBlank_ambiguous` | full | Proved in general. |
| 4.3.9 | "only the unambiguous blank nodes ... can be handled"; non-lean graphs are pathological | - | informative | Informal claims; listed under "Stated claims not proved". |
| 5 | LD Patch compared to Turtle and SPARQL | - | informative | Non-normative. Its restrictions (VAR1 only, `@prefix` only) follow from the grammar, which is translated. |
| 6 | Production labels: `s` (SPARQL), `t` (Turtle), `*` (modified) | doc comments in `Lexical`, `Parser` | full | |
| 6 | [1] `ldpatch ::= prologue statement*` | `pLdPatch`, `pStatements`, `parse` | full | |
| 6 | [2] `prologue ::= prefixID*` | `pPrologue` | full | |
| 6 | [3] `statement` | `pStatement` | full | |
| 6 | [4] `bind` | `pStatement` (Bind / B) | full | |
| 6 | [5] `add` | `pStatement` (Add / A), `pBraced` | full | |
| 6 | [6] `addNew` | `pStatement` (AddNew / AN) | full | |
| 6 | [7] `delete` | `pStatement` (Delete / D) | full | |
| 6 | [8] `deleteExisting` | `pStatement` (DeleteExisting / DE) | full | |
| 6 | [9] `cut` | `pStatement` (Cut / C) | full | |
| 6 | [10] `updateList` | `pStatement` (UpdateList / UL) | full | |
| 6 | [11] `varOrIRI` | `pVarOrIRI` | full | |
| 6 | [12] `value` | `pValue` | full | |
| 6 | [13] `path` | `pPath` | full | |
| 6 | [14] `step` | `pStep` | full | |
| 6 | [15] `constraint` | `pConstraint`, `pPath` (`!`) | full | |
| 6 | [16] `slice` | `pSlice` | full | |
| 6 | [17] `INDEX` | `lexINDEX` | full | |
| 6 | [143s] `VAR1` | `lexVAR1` | full | |
| 6 | [166s] `VARNAME` | `lexVAR1`, `isVarNameChar` | full | |
| 6 | [4t] `prefixID` | `pPrefixIDOpt` | full | The IRI is resolved against the base. A later declaration of the same prefix wins (`TestSuite.t_prefix_override`). |
| 6 | [18] `graph` | `pGraph`, `pGraphRest` | full | |
| 6 | [6t] `triples` | `pTriples` | full | |
| 6 | [7t] `predicateObjectList` | `pPredObjList`, `pPredObjRest` | full | |
| 6 | [8t] `objectList` | `pObjectList` | full | |
| 6 | [9t] `verb` | `pVerbOpt` | full | `a` is `rdf:type`. A prefixed name is tried first. |
| 6 | [10t*] `subject` | `pTriples` | full | |
| 6 | [11t] `predicate` | `pVerbOpt`, `pIri` | full | |
| 6 | [12t*] `object` | `pObjectOpt` | full | |
| 6 | [13t] `literal` | `pLiteralOpt` | full | |
| 6 | [14t] `blankNodePropertyList` | `pBNPL` | full | |
| 6 | [15t] `collection` | `pCollection`, `pObjects`, `mkCollection` | full | |
| 6 | [16t] `NumericLiteral` | `lexNumericLiteral` | full | Datatypes `xsd:integer`, `xsd:decimal`, `xsd:double` as in Turtle. |
| 6 | [128s] `RDFLiteral` | `pRDFLiteralOpt` | full | |
| 6 | [133s] `BooleanLiteral` | `pLiteralOpt` | full | |
| 6 | [17] `String` | `lexString` | full | |
| 6 | [135s] `iri` | `pIriOpt`, `pIri` | full | |
| 6 | [136s] `PrefixedName` | `lexPrefixedName` | full | |
| 6 | [137s] `BlankNode` | `pBlankNodeOpt` | full | |
| 6 | [18] `IRIREF` | `lexIRIREF`, `lexIriBody`, `isIriExcluded` | full | As the production states: excluded characters are excluded where written literally; `UCHAR` escapes are accepted whatever they decode to, because the grammar and 4.3.8 name no error for them (Observation 13 records that the test suite expects 422). |
| 6 | [139s] `PNAME_NS` | `lexPNAME_NS` | full | |
| 6 | [140s] `PNAME_LN` | `lexPrefixedName` | full | |
| 6 | [141s] `BLANK_NODE_LABEL` | `lexBLANK_NODE_LABEL` | full | |
| 6 | [144s] `LANGTAG` | `lexLANGTAG` | full | |
| 6 | [19] `INTEGER` | `lexINTEGER` | full | |
| 6 | [20] `DECIMAL` | `lexDECIMAL` | full | |
| 6 | [21] `DOUBLE` | `lexDOUBLE` | full | |
| 6 | [154s] `EXPONENT` | `lexEXPONENT` | full | |
| 6 | [22] `STRING_LITERAL_QUOTE` | `lexShortBody` | full | |
| 6 | [23] `STRING_LITERAL_SINGLE_QUOTE` | `lexShortBody` | full | |
| 6 | [24] `STRING_LITERAL_LONG_SINGLE_QUOTE` | `lexLongBody` | full | |
| 6 | [25] `STRING_LITERAL_LONG_QUOTE` | `lexLongBody` | full | |
| 6 | [26] `UCHAR` | `lexUCHAR`, `hexNum` | full | |
| 6 | [159s] `ECHAR` | `lexECHAR` | full | |
| 6 | [161s] `WS` | `isWS`, `skipWS`, `ws` | full | Only WS is skipped between terminals; there are no comments (Observation 12). |
| 6 | [162s] `ANON` | `lexANON` | full | |
| 6 | [163s] `PN_CHARS_BASE` | `isPnCharsBase` | full | All 14 ranges. |
| 6 | [164s] `PN_CHARS_U` | `isPnCharsU` | full | |
| 6 | [166s] `PN_CHARS` | `isPnChars` | full | |
| 6 | [167s] `PN_PREFIX` | `lexPN_PREFIX`, `lexDotted`, `trimDots` | full | |
| 6 | [168s] `PN_LOCAL` | `lexPN_LOCAL`, `localFirst`, `localItem` | full | |
| 6 | [169s] `PLX` | `lexPLX` | full | |
| 6 | [170s] `PERCENT` | `lexPLX` | full | Kept as written, as in Turtle. |
| 6 | [171s] `HEX` | `isHex`, `hexVal` | full | |
| 6 | [172s] `PN_LOCAL_ESC` | `lexPLX`, `pnLocalEscChars` | full | The backslash is dropped. |
| A | Let spre, ppre, opre be s, p and the object of (s, p, ?) | `updateListAlg` | full | Non-normative appendix, translated anyway. |
| A | Repeat imin times: step along `rdf:rest` | `updateListAlg` (`Nat.repeat`) | full | |
| A | Let spost, ppost, opost be spre, ppre, opre | `updateListAlg` | full | |
| A | Repeat (imax - imin) times: remove the arc; remove the `rdf:first` arc to elt; Cut elt if it is a blank node; step | `updateListAlg`, `cutGraph` | full | Observation 9. |
| A | Remove (spre, ppre, opre) and (spost, ppost, opost) | `updateListAlg` | full | |
| A | Empty collection: add (spre, ppre, opost) | `updateListAlg` (`none` case) | full | |
| A | Non-empty collection: add its arcs, remove (lst, rdf:rest, rdf:nil), add (spre, ppre, fst) and (lst, rdf:rest, opost) | `updateListAlg` (`some` case), `Coll.graph`, `mkCollection` | full | |
| A | Fig. 1 and Fig. 2: `UpdateList :s :p 2..4 ("foo" "bar" "baz")` | `Examples2.fig2` | full | The expected list is read from the figure labels. |
| B | Media type `text/ldpatch`, type `text`, subtype `ldpatch` | `mediaType`, `mediaTypeParts`, `mediaType_parts` | full | |
| B | File extension `.ldp`; Macintosh file type `TEXT` | `fileExtension`, `macFileType` | full | |
| B | `charset` always UTF-8; encoding UTF-8; `\uXXXX` / `\UXXXXXXXX` escapes | `charsetOk`, `lexUCHAR`, `ConformingDocumentBytes`, `not_conformingBytes_of_undecodable` | parameter | The UTF-8 decoding (RFC 3629) is the explicit argument `decodeUtf8` of `ConformingDocumentBytes`; the charset test and the `\u` / `\U` escapes are translated; checked with the identity decoder on an ASCII document. |
| B | Magic number: `@prefix` near the beginning | `magic` | full | A permission ("may"), so only the string. |
| B | Security considerations | - | informative | No formal content. |
| B | Other registration fields (contact, interoperability, published specification, applications, intended usage, restrictions, change controller) | - | informative | No formal content. |
| C | Acknowledgements | - | informative | Acknowledgements; no requirement. |
| D | Change log | - | informative | Non-normative. |
| E.1 | [rdf11-concepts]: terms, triples, graphs | `Term`, `Triple`, `Graph`, `BNode`, `Iso`, `isoBy` | simplified | No literal value spaces, no datatype or IRI well-formedness checks. |
| E.1 | [Turtle], [sparql11-query]: borrowed productions and Turtle semantics | `Lexical`, `Parser` | full | Only what LD Patch uses. |
| E.1 | [RFC3986]/[RFC3987] reference resolution | `Env.resolve` | parameter | |
| E.1 | [BCP47] language tags | `lexLANGTAG` (syntax only) | parameter | Tags are kept as written. No validation or case normalisation beyond the LANGTAG production. |
| E.1 | [RFC5789], [LDP], [RFC4918]: PATCH, LDP PATCH, 422 | `serve`, `ConformingServer` | informative | Bibliography entry; the requirements it carries are the rows of 4.3.8 and Section 3. |
| E.1 | [rdf11-mt]: simple entailment (4.3.9 "semantically equivalent", "non-lean") | `Examples3.Entails` | informative | Bibliography entry; "semantically equivalent" in 4.3.9 is checked in `Examples3.Entails`. |

## Validation

- Section 2.1: Example 2 is parsed and applied to Example 1 by `serve`. The result is Example 3 up to a renaming of blank nodes given explicitly (`Examples1.example2_result`). Example 1 has 19 triples and Example 3 has 23 (`example1_size`).
- Section 2.2: each of Examples 5, 7, 9, 11, 13, 15, 17 applied to Example 4 gives the list printed in Examples 6, 8, ..., 18 (`example*_list`), and the whole graph up to blank node names (`example*_graph`). So the cells of the removed slice keep no arc.
- 4.3.7: the six slice examples (`slice_*`), "the last element ... always has the index -1" for every non-empty list (`slice_last`), and indexes beyond the length (`slice_too_long`).
- Appendix A: Fig. 1/Fig. 2 (`fig2`); Appendix A against `sliceReplace` on 10 slices, among them all the examples (`appendixA_agrees`).
- Examples 19-23 on Example 1: Bind with a filter (`example20`, `example20_ast`), without the filter (`example19_unfiltered`), Add, Delete and Cut (`example21`, `example21_existing`, `example22`, `example22_missing`, `example23`); AddNew and DeleteExisting (`addNew_deleteExisting`).
- 4.3.8: one theorem per listed condition (`Examples3.err_*`), atomicity (`atomic_example`, and in general `serve_atomic`).
- 4.1, 4.2: blank node scope and non-interference (`bnode_scope`, `bnode_no_interference`, `bnode_no_interference'`), rebinding (`rebind`), StepAt with negative indexes and its equivalence to StepForwards (`stepAt_examples`, `stepAt_forwards`), StepBackward and filters (`stepBwd_filter`), short keywords (`short_keywords`).
- Example 24 (4.3.9): `example24_b2`, `example24_b3`, `example24_b1_samples`, `example24_remove_b1`, `example24_remove_b2_not_equivalent`.
- Terminals: `lex_string`, `lex_names`, `lex_numbers`.
- Official test suite: **500 of 503 tests proved**, one theorem each, generated from the manifests: `TestSuite1` (`manifest.ttl`, 51 of 51), `TestSuite2` (`manifest-syntax.ttl`, 77 of 77), `TestSuite3` (Turtle-adapted syntax tests, 141 of 141), `TestSuite4`/`TestSuite5` (Turtle-adapted evaluation tests, 231 of 234). The three tests that disagree are `turtle-eval-bad-01`, `-02`, `-03`. Their patches contain IRIs whose `\u` escapes decode to a space, `<` and `>`. The suite expects 422; the translation accepts them (200), because the document lists no such error (Observation 13). Before stating the theorems, a probe outside the repository ran every test with `#eval`; the manifests' outcomes are the expected values. The only change to test files: whole-line `#` comments in Turtle data and result graphs are dropped, because the data-mode parser is test equipment. LD Patch files are copied verbatim.
- General theorems: `serve_atomic`, `serve_codes`, `serve_parse_error`, `serve_ok`, `serve_conforms`, `applyPatch_conforms`, `parse_conforms`, `add_effect`, `delete_effect`, `addNew_effect`, `deleteExisting_effect`, `add_not_422`, `delete_not_422`, `bind_effect`, `unicity_one`, `cut_isolates`, `cut_sub`, `patch_bnode_fresh`, `shift_fresh_not_in`, `run_append`, `normSlice_range`, `sliceReplace_length`, `sliceReplace_prefix`, `allBlank_ambiguous`, `iso_refl`.
- `#print axioms` on 27 main theorems (general results, examples, test-suite samples), in `scratch/axioms.lean`: each depends on at most `propext`, `Classical.choice`, `Quot.sound`.

## Stated claims not proved

- 4.3.7 and Appendix A: that the algorithm "implement[s] the UpdateList logic", that is, it gives the list-level result `sliceReplace` on every well-formed collection. Checked on 10 slices and all examples, not proved.
- 4.3.9: "_:b1 ... is ambigious as all path expressions that can match it would also match _:b2". Checked on 4 sample paths only.
- 4.3.9: "It is easy to see that only the unambiguous blank nodes of a graph can be handled in LD Patch". Not stated formally ("handled" is not defined).
- 4.3.9: "all non-lean graphs [rdf11-mt] are also pathological". Not proved: it needs RDF simple entailment.
- Modelling notes, not proved: the parser's fuel `4 * (length + 1)` is enough for every document it should accept; `|G| + 1` rounds reach the fixpoint of the Cut closure; `|G| + 1` steps suffice to walk any well-formed collection.
- Not proved: the parser accepts exactly the language of the EBNF of Section 6. It is tested on the 24 examples and on the documents of the 503 test-suite cases.

## Observations

1. 4.3.1: "the Bind operation creates a new variable called event, starting from the RDF Term <#> and following the path expression / schema:performerIn [ / schema:url = <https://www.w3.org/2012/ldp/wiki/F2F5> ] in order to identify the RDF Term to which this variable will be bound to – i.e. _:b2 in the target graph." In Example 1 the node with that `schema:url` is `_:b1`, and Example 3 adds `a schema:Event` to `_:b1`. Choice: `Examples1.example20` expects `_:b1`. Rating: possible defect in normative text (an editorial slip; the examples agree with each other). Already in sparql-rl.md (its Observation 15).
2. 4.3.9: "This kind of node is not particularly interesting in RDF, as its presence does not change the semantics of the graph. Indeed, if we remove _:b2 and all its triples from the graph above, the resulting graph would be semantically equivalent to the original graph." The node described is the ambiguous `_:b1`. Removing `_:b2` drops its `schema:workLocation` arc, and what is left does not entail Example 24. Removing `_:b1` keeps an equivalent graph. Choice: both directions are proved (`Examples3.example24_remove_b1`, `example24_remove_b2_not_equivalent`). Rating: possible defect in normative text (editorial: `_:b2` should read `_:b1`). New.
3. 4.3.8: "If the indexes in a slice expression are in the wrong order (e.g. 2868..42), then the parsing fails and a 400 (Bad Request) error status code MUST be returned." With negative indexes (4.3.7) the order of, say, `3..-4` is known only once the list is read. Choice: the parser compares only two indexes of the same sign (400). Mixed-sign slices that are reversed after normalisation give 422 (`Examples3.err_slice_order`). Rating: narrow (ambiguity). Already in sparql-rl.md (its Observation 13).
4. 4.3.8: "if this object is not a well-formed collection". The term is not defined. 4.2's negative StepAt also needs a list. Choice (`listMembers`): `rdf:nil`, or a node with exactly one `rdf:first` and exactly one `rdf:rest` whose rest is again well formed, with no cycle (a cycle exhausts the fuel). Rating: narrow (ambiguity). Already in sparql-rl.md (its Observation 18). The test suite agrees (`updatelist-malformed-2first`, `-2rest`, `updatelist-not-a-list`).
5. 4.2: "A Constraint behaves like a predicate function whose implicit parameter is the node set on which it is applied. In the context of a Filter, this implicit node set becomes the left operand for /." versus "keeps only the nodes that "satisfy" the enclosed path, i.e. those from which the enclosed path reaches at least one node." The first sentence suggests the enclosed path runs on the whole set; the second needs a test per node. Choice: per node (`evalElt`, filter case). Rating: narrow (ambiguity). New.
6. 4.2 and 4.3.8: "If a Unicity constraint is violated, then a HTTP 422 ... MUST be returned". It is not said whether this also holds for a `!` inside a filter, where a failed test could instead just drop the node. Choice: 422 (`Examples3.err_unicity`, second case). Rating: narrow (ambiguity). New.
7. 4.3.7 and 4.3.8: "If an index in a slice expression is greater than the length of the rdf:List, then a 422". A negative index pointing before the start (e.g. `-6..` on a 5-element list) is not covered. Choice: also 422 (`normIdx`). The suite's `updatelist-exceed-size-negative` expects 422 as well. Rating: narrow (ambiguity). New.
8. 4.3.1: "Var contains a unique name for the new variable" versus "Another Bind can override the value of a previously bound variable" and 4.1 "in case it appears in several Bind statements". Choice: names may be rebound (`Examples3.rebind`; suite test `bind-overriden`). Rating: narrow (wording). New.
9. Appendix A: "If elt is a blank node, Then apply the Cut operation on elt." Cut (4.3.6) also "removes all incoming arcs of b". So removing a list member that is a blank node also deletes every other arc into that node, including arcs from outside the list. Choice: transcribed as written. Rating: narrow (non-normative appendix). New.
10. Example 24 uses the prefixes `foaf:` and `schema:` without declaring them (under 4.3.8 a patch doing so would be a 400). Choice: the declarations are added in `Examples3.G24`; the test suite's copy also declares them. Rating: narrow (example). New.
11. Section 3: "Parsers should treat Literals as being composed of a lexical form and an optional language tag [BCP47] ... or datatype IRI." In RDF 1.1 every literal has a datatype, and a simple literal is an `xsd:string` literal, so `"x"` and `"x"^^xsd:string` are the same term. Choice: `^^xsd:string` is read as the simple literal (`pRDFLiteralOpt`), so Delete matches either way of writing it. Rating: narrow (ambiguity). New.
12. Section 6: the grammar defines `WS` but no comments, and says nothing about the case of keywords. Turtle and SPARQL, from which productions are borrowed, allow `#` comments. Choice: keywords are case-sensitive and only `WS` is skipped. No LD Patch file of the test suite uses comments; the suite's Turtle data file for Example 24 does (data graphs are test equipment here). Rating: narrow (ambiguity). Already in sparql-rl.md (its Observation 14).
13. Section 6 [18] `IRIREF ::= '<' ([^#x00-#x20<>"{}|^`\] | UCHAR)* '>'` and 4.3.8. An IRI written with escapes that decode to excluded characters (`< >`) matches the grammar, and 4.3.8 lists no error for it. The test suite (`turtle-eval-bad-01` to `-03`, adapted from Turtle's negative evaluation tests) expects 422. Choice: accepted, as the text says. These are the only 3 of 503 tests that disagree. Rating: narrow (the test suite asks for more than the text). New.
14. Section 3 "A conforming LD Patch document is a Unicode string that conforms to the grammar" versus 4.3.8, where an undeclared prefix or an unbound variable makes "the parsing fail", although the grammar does not exclude either. Choice: `ConformingDocument` means the parser accepts, checks included. Rating: narrow (ambiguity). New.
15. Section 6: the labels `[17]` (INDEX, String), `[18]` (graph, IRIREF) and `[166s]` (VARNAME, PN_CHARS) each occur twice, and `[4]`'s `path?` is redundant because `[13] path` already derives the empty string. Choice: transcribed as printed (the parser treats a missing path as the empty path). Rating: narrow (`[4]`: none). Already in sparql-rl.md (its Observations 16 and 17).
