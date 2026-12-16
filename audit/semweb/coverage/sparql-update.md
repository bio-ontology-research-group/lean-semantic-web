# SPARQL 1.1 Update: Lean translation coverage

## Documents

- SPARQL 1.1 Update, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-update/ (saved: `semweb-audit-scratch/full/sparql-update/src/update.html`, text copy `update.txt`).
- Errata: https://www.w3.org/2013/sparql-errata (section "Errata for SPARQL 1.1 Update": errata-update-1, -2, -3; saved `src/errata.html`).
- Grammar productions [29]-[51], Section 19.6 (blank node labels) and the grammar notes are in SPARQL 1.1 Query, https://www.w3.org/TR/sparql11-query/ Section 19 (saved `src/query.html`, extract `src/query-grammar.txt`); Update's Appendix C only points there.
- Lean: `Owl2Verify/SemWeb/Full/SparqlUpdate/Model.lean`, `Syntax.lean` (update grammar as a parser), `Validation.lean`, `Texts.lean` (the examples as request text), `Equivalences.lean` (COPY/MOVE/ADD/CLEAR theorems), `Behaviours.lean` (every operation with every behaviour), and `Owl2Verify/SemWeb/Full/SparqlUpdate.lean` (imports all six). Earlier fragment: `Owl2Verify/SemWeb/SparqlEntailment.lean` (finding SE-4), not imported, not edited.

## Summary

- Inventory: 118 items: 95 full, 3 simplified, 8 parameter, 1 omitted, 11 informative. The 3 simplified: atomicity of requests under concurrency (2.2), the store left after `LOAD SILENT` (text says "not specified"), and `sk_mu` freshness against stores of other requests (4.2.3). The omitted row is the character-level terminals of the grammar ([139]-[170]).
- Lean: 3,980 lines in 8 files (Model, Syntax, Validation, Texts, Equivalences, Behaviours, Media, and the top file); 118 theorems and 264 examples (`decide`, `decide +kernel`, `rfl`, short proofs), about 250 definitions. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`. Theorems depend only on `propext` and `Quot.sound` (`labelsOKB_iff` and `disjointB_iff` also on `Classical.choice`), checked with `#print axioms`; `decide +kernel` examples are checked by kernel evaluation and add no axiom (`#print axioms` on a named copy: `propext` only).
- Limits, in plain words: (1) The WHERE-pattern language and its evaluation function `eval'` are not translated (they belong to SPARQL Query); they are parameters, and the examples use a small evaluator and a small pattern parser written for this purpose that are not part of the specification. (2) The update grammar is parsed from tokens, not characters (the lexical terminals [139]-[170] are not transcribed); IRIs, literals and blank nodes are natural-number codes, graphs are lists of triples read as sets, and LOAD's document retrieval, the dataset described by USING clauses, and store behaviours the text leaves open (does the store record empty graphs, which graphs can be created, whether a missing source fails) are explicit parameters (`Params`, `Policy`, `Lex`). (3) Section 2.3 (entailment and consistency), concurrency and SERVICE atomicity are not modelled.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1.2 | Operation; Request (a sequence of zero or more operations) | `Update1`, `UpdateRequest` | full |  |
| 1.1.2 | QuadPattern, QuadData (QuadPattern without variables), GroupGraphPattern | `QuadPattern`, `QuadData`, `QuadPattern.noVars`, parameter `Pat` | parameter | GroupGraphPattern syntax and eval belong to SPARQL Query; abstract type `Pat` |
| 1.1.1 | Language forms are illustrative, grammar of Query governs | - | informative | editorial convention, no formal content |
| 2 | Graph Store: one unnamed default slot, zero or more named slots; named graphs addable and deletable | `Dataset`, `GraphStore`, `opCreate`, `opDrop` | full | same definition as 4.1.1 |
| 2 | Unnamed graph is default graph; may refer to separate graph, union, etc. (MAY) | - | informative | MAY: implementation freedom, states no requirement. |
| 2 | Store not authoritative; local copies | - | informative | informal |
| 2.1 | Relation between update service store and query service dataset | - | informative | informal, "no presumption" |
| 2.2 | Requests are sequences of operations | `UpdateRequest`, `execRequest` | full |  |
| 2.2 | Each request SHOULD be atomic: no effect or complete effect | `applyAtomic`, `applyAtomic_cases` | simplified | sequential single-threaded model; concurrency not modelled; SERVICE atomicity loss not modelled |
| 2.2 | Independent stores, no propagation | - | informative | informal |
| 2.3 | Entailment: DELETE may attempt to remove entailed statements; store MAY check consistency | - | informative | Both clauses are MAY; no requirement. |
| 3 | Request: operations separated by `;`, terminated by EOF, trailing `;` optional | `UpdateRequest`, `parseUpdate`, `parseUpdateSeq` | full | list of operations, and the token-level parser that reads `;`, an optional trailing `;` and EOF (checked in `Texts`) |
| 3 | MUST execute with same effects as sequentially in order | `execFrom`, `execFrom_append` | full |  |
| 3 | Operations succeed or fail; failure of any MUST abort the sequence | `Outcome`, `execFrom`, `execFrom_abort`, `runPrefix` | full | partial-success information modelled by `runPrefix` index |
| 3.1 | Graph update does not explicitly create/delete graphs; non-empty inserts implicitly create graphs (SHOULD), MUST fail if cannot | `insertWith`, `Policy.canCreate`, `createsDisallowed` | full | which graphs can be created is a policy parameter |
| 3.1 | Implementation MAY remove graphs left empty | `Policy.recordsEmpty`, `Policy.norm`, `Dataset.dropEmptyNamed` | full |  |
| 3.1 | Implicitly created graph behaves as if created by CREATE | `implicit_creation_eq_create` | full | theorem: inserting into a store gives the same graphs and names as CREATE first, then the insertion |
| 3.1.1 | INSERT DATA QuadData; ground triples; variables disallowed | `Update1.insertData`, `QuadPattern.noVars`, `Update1.WF` | full |  |
| 3.1.1 | Blank nodes in INSERT DATA inserted as fresh blank nodes disjoint from the store | `skTerm`, `execCore`, example `fresh` blank node check, `skTerm_ne_bnode` | full |  |
| 3.1.1 | Creates destination graph if absent (SHOULD); failure if cannot | `insertWith` | full |  |
| 3.1.1 | Triple already present is processed with no action | `unionG`, `mem_unionG` | full | set union |
| 3.1.1 | `INSERT DATA { GRAPH <g> {} }` does not create <g> | `Policy.proseEmptyGraphRule`, `obs_empty_graph_block_prose` | full | contradicts 4.2.3 literally, see Observations; both readings provided |
| 3.1.1 | Example 1, Example 2 | examples in Validation | full | checked by `decide` |
| 3.1.2 | DELETE DATA QuadData: no variables, no blank nodes | `Update1.deleteData`, `Update1.WF`, `QuadPattern.noBnodes` | full |  |
| 3.1.2 | Deleting non-existing triples has no effect | `opDeleteData`, `diffDS` | full |  |
| 3.1.2 | Examples 3, 4 | examples in Validation | full |  |
| 3.1.3 | DELETE/INSERT grammar: WITH, DeleteClause/InsertClause, USING, WHERE | `Update1.modify`, `ModifyClauses`, `UsingClause` | full | not both clauses omitted, by type |
| 3.1.3 | Solutions of WHERE instantiate DELETE then INSERT templates; unbound variable or illegal RDF construct drops that triple | `instTP`, `Triple.valid`, `instTemplate` | full |  |
| 3.1.3 | WITH defines graph for templates and WHERE absent USING; explicit GRAPH overrides | `elimWith`, `QuadPattern.wrapWith`, `elimWith_some`, `elimWith_using` | full |  |
| 3.1.3 | `WITH <g1> DELETE{..} INSERT{..} WHERE{..}` equivalent to `... USING <g1> WHERE` | `obs_with_vs_using_differ` | full | stated equivalence is not true in general, see Observations; 4.5 version is implemented |
| 3.1.3 | Deletion before insertion; WHERE evaluated once before delete | `opDeleteInsert`, example on delete/re-insert | full |  |
| 3.1.3 | USING / USING NAMED describe the dataset like FROM / FROM NAMED; WITH ignored for WHERE then | `Params.trDataset`, `defaultTrDataset`, USING example | parameter | how the dataset is obtained is implementation dependent (Note below Table 2); a default is given |
| 3.1.3 | Deleting from absent triples/graph succeeds with no effect | `diffDS` | full |  |
| 3.1.3 | Blank nodes prohibited in DELETE template (grammar Note 9) | `QuadPattern.noBnodes`, `Update1.WF` | full |  |
| 3.1.3 | INSERT into absent graph creates it (SHOULD); no data means no graph created | `insertWith` | full | empty-graph sentence: see 3.1.1 row |
| 3.1.3 | Blank nodes in INSERT re-instantiated per solution as in CONSTRUCT | `skTerm`, `BnodeReading`, `datasetP`, `se4_readings_differ` | full | both readings (sequence, distinct set) provided |
| 3.1.3 | Blank nodes in WHERE match like in Query | `evalPrime` (parameter), `evalS` instance | parameter |  |
| 3.1.3.1 | DELETE (informative): DELETE only form | `ModifyClauses.delOnly` | full | Example 6 checked (with erratum issue) |
| 3.1.3.2 | INSERT (informative): INSERT only; ground triples inserted if solution sequence non-empty | `ModifyClauses.insOnly`, example | full | Examples 8, 9, 10 checked |
| 3.1.3.3 | DELETE WHERE QuadPattern: pattern and template | `Update1.deleteWhere`, `quadToPat`, `execOp_deleteWhere_formal` | full | Examples 11, 12 checked |
| 3.1.4 | LOAD SILENT? IRIref (INTO GRAPH IRIref)?; no data removed from existing graph | `Update1.load`, `opLoad`, `execOp_load_formal` | full |  |
| 3.1.4 | Document retrieval and parsing | `Policy.loadDoc` | parameter | HTTP, serialisation parsing are out of scope |
| 3.1.4 | Failure if no RDF data retrievable (SHOULD), store unchanged; SILENT: success, store status unspecified | `execCore` load case, `Outcome.silently` | simplified | store left unchanged under SILENT (text leaves it unspecified) |
| 3.1.5 | CLEAR SILENT? (GRAPH iri | DEFAULT | NAMED | ALL) | `Update1.clear`, `GraphRefAll` | full |  |
| 3.1.5 | Need not remove empty graphs; MAY | `Policy.recordsEmpty` | full |  |
| 3.1.5 | `CLEAR GRAPH g` in principle same effect as DELETE { GRAPH g {?s ?p ?o} } WHERE {...} | `clear_graph_eq_delete`, example in Validation | full | theorem for stores that have the graph and hold valid triples, for any `eval'` with `SpoFaithful`; the small evaluator satisfies it (`miniE_spoFaithful`) |
| 3.1.5 | CLEAR DEFAULT may have further implications for union default graphs | - | informative | The text says the further implications are not specified; no requirement. |
| 3.1.5 | Missing graph: failure by default (SHOULD) on stores recording empty graphs, SILENT success; others always success | `execCore` clear case | full |  |
| 3.2 | Creation/destruction need not result in any action; default graph always exists | `Policy.recordsEmpty`, `opDropdef` | full |  |
| 3.2.1 | CREATE SILENT? GRAPH iri; failure if exists (SHOULD) or cannot create (MUST), SILENT; unchanged contents | `Update1.create`, `execCore`, `execOp_create_formal` | full |  |
| 3.2.2 | DROP SILENT? (GRAPH iri | DEFAULT | NAMED | ALL); DROP DEFAULT equivalent to CLEAR DEFAULT | `Update1.drop`, `opDrop*`, `execOp_dropDefault_eq_clearDefault` | full |  |
| 3.2.2 | Missing graph: failure by default, SILENT success | `execCore` drop case | full |  |
| 3.2.3 | COPY: shortcut `DROP SILENT to; INSERT {..} WHERE {..}`; copy onto itself no-op; destination created; MAY fail if input missing; SILENT success | `Update1.copy`, `expandCopy`, `execOp`, `copy_self_noop`, `copy_spec`, `copy_core_spec` | full | MAY-fail as `Policy.failOnMissingSource`; `copy_spec` states the effect (destination becomes the source graph, others unchanged) independently of the expansion; destination-created sentence fails for empty source, see Observations |
| 3.2.3 | Example 13 | example | full |  |
| 3.2.4 | MOVE: shortcut `DROP SILENT to; INSERT..; DROP from`; move onto itself no-op | `Update1.move`, `expandMove`, `expandMoveS`, `execOp`, `move_spec`, `move_self_noop`, `move_silent_eq_copy_silent_missing` | full | final DROP not SILENT in text: kept literally in `expandMove`; `execOp` gives the final DROP the MOVE's own SILENT flag (`expandMoveS`), so `MOVE SILENT` and `COPY SILENT` agree on a missing source (correction after the review of NSUE-4, see OBS-4) |
| 3.2.4 | Example 14 | example | full |  |
| 3.2.5 | ADD: equivalent to INSERT {..} WHERE {..} | `Update1.add`, `expandAdd`, `add_spec` | full | `add_spec`: the destination gains the source's triples, nothing else changes |
| 3.2.5 | Example 15 | example | full |  |
| 4.1.1 | Definition: Graph Store GS = {DG,(iri1,G1),...}; distinct IRIs | `Dataset`, `Dataset.WF` | full | graph = list read as a set |
| 4.1.1 | Note: GS also used as the RDF Dataset | `GraphStore` abbreviation | full |  |
| 4.1.2 | Definition: Update Operation Op(GS,Args) = GS', atomic, result GS' or GS on error | `Outcome`, `execOp`, `applyAtomic` | full |  |
| 4.2 | Notation union, intersect, minus on sets | `unionG`, `diffG`, `GEq` | full |  |
| 4.2.1 | Definition: Dataset-UNION (three cases for G) | `unionDS`, `unionDS_wf`, `unionDS_empty_right` | full | uses G'j per errata-update-2 |
| 4.2.1 | Note: Dataset-UNION(X) shorthand fold ending in {} | `unionAll` | full |  |
| 4.2.2 | Definition: Dataset-DIFF (two cases) | `diffDS`, `diffDS_wf`, `diffDS_empty_right` | full |  |
| 4.2.3 | Dataset(QuadPattern, mu, DS, GS): `{}` | `datasetQP .empty` | full |  |
| 4.2.3 | `{ TriplesTemplate? }`: default graph of all valid triples after sk_mu and substitution | `datasetQP .triples`, `instTemplate`, `instTP` | full |  |
| 4.2.3 | `GRAPH VarOrIri { TriplesTemplate? }`: empty default graph plus named graph if mu(VarOrIri) is a valid IRI | `datasetQP .graph`, `resolveVI` | full |  |
| 4.2.3 | `{ QuadPattern1 QuadPattern2 }`: Dataset-UNION | `datasetQP .seq` | full |  |
| 4.2.3 | sk_mu: new unique blank node per update request and per mu, different from DS and GS | `skTerm`, `Term.fresh`, `skTerm_inj`, `skTerm_ctx_inj` | simplified | uniqueness by construction of tagged names; disjointness from GS holds when GS holds no node tagged with the same request (not enforced) |
| 4.2.4 | Dataset(QuadPattern, P, DS, GS) = Dataset-UNION({Dataset(QP,mu,DS,GS) | mu in eval'(DS(DG),P)}) | `datasetP`, `datasetP_empty`, `datasetP_no_solutions` | full | comprehension over sequence or set: `BnodeReading` |
| 4.2.4 | eval' as eval of Query with SG equal to the active graph (blank nodes preserved) | `Params.evalPrime` | parameter | requirement is a property of the supplied function; the small instance `evalS` satisfies it |
| 4.2.4 | Example: DELETE { ?S ?P ?O } WHERE { ... FILTER isBlank(?S) } | example | full |  |
| 4.3.1 | Definition: OpInsertData | `opInsertData`, `execOp_insertData_formal` | full |  |
| 4.3.2 | Definition: OpDeleteData | `opDeleteData`, `execOp_deleteData_formal` | full |  |
| 4.3.3 | Definition: OpDeleteInsert | `opDeleteInsert`, `opDeleteInsert_dg_mem`, `opDeleteInsert_no_solutions` | full |  |
| 4.3.4 | Definition: OpLoad (two forms); graph(documentIRI) standardised apart | `opLoad`, `standardiseApart` | full | graph(documentIRI) is a parameter |
| 4.3.5 | Definition: OpClear (named graph) | `opClear`, `opClear_wf`, `opClear_absent` | full |  |
| 4.3.5 | OpCleardef, OpClearnamed, OpClearall | `opCleardef`, `opClearnamed`, `opClearall` | full |  |
| 4.3.5 | Note: stores that drop empty graphs: clear followed by drop | `Policy.norm` | full |  |
| 4.4.1 | Definition: OpCreate | `opCreate`, `opCreate_wf`, `opCreate_existing` | full |  |
| 4.4.1 | Note: stores dropping empty graphs | `Policy.norm` | full |  |
| 4.4.2 | Definition: OpDrop (named) | `opDrop`, `opDrop_wf`, `opDrop_absent` | full |  |
| 4.4.2 | OpDropdef = OpCleardef, OpDropnamed, OpDropall | `opDropdef`, `opDropnamed`, `opDropall`, `opDropdef_eq_opCleardef` | full |  |
| 4.5 | Assumption: PREFIXes expanded; WITH replaced by GRAPH wrapping | `elimWith`, prologue omitted from the syntax | full |  |
| 4.5 | Table 1 row `R1 ; R2`: Tr(Tr(GS,R1),R2) | `execFrom`, `execFrom_append` | full |  |
| 4.5 | Table 1 rows INSERT DATA, DELETE DATA | `execCore`, `execOp_insertData_formal`, `execOp_deleteData_formal` | full |  |
| 4.5 | Table 1 rows DELETE/INSERT, DELETE, INSERT (OpDeleteInsert with TrDataset) | `execCore`, `execOp_modify_formal`, `execOp_modify_delOnly_formal`, `execOp_modify_insOnly_formal` | full | statements assume Table 2 first row (`hTr`) |
| 4.5 | Table 1 row DELETE WHERE: OpDeleteInsert(GS, GS, QP, {}, QP) | `execOp_deleteWhere_formal` | full |  |
| 4.5 | Table 1 rows LOAD (two) | `execOp_load_formal` | full |  |
| 4.5 | Table 1 rows CLEAR (four), CREATE, DROP (four) | `execCore`, `execOp_clear_formal`, `execOp_create_formal` | full |  |
| 4.5 | SILENT flag in Table 1 rows: not mentioned in the table | `Outcome.silently`, `execCore_silent_succeeds` | informative | The text does not mention SILENT in Table 1; no requirement is stated there (Section 3 gives it). |
| 4.5 | COPY, MOVE, ADD understood as shortcuts | `expandCopy`, `expandMove`, `expandAdd` | full |  |
| 4.5 | Table 2: TrDataset(GS, UsingClause*) | `Params.trDataset`, `defaultTrDataset`, `defaultTrDataset_nil` | parameter | Note below table: implementation dependent |
| 5 | Conformance: via the update grammar | `Update1.WF`, `requestWF`, `parseUpdate` | full | grammar is in Query 19.8 (the document says "appendix B" in 5; the grammar appendix is C) |
| 5 | Use with Graph Store HTTP Protocol and Protocol | - | informative | The text says only that the specification is intended for use with the protocols; no requirement. |
| A | Security considerations (informative) | - | informative | no formal content |
| B | Media type `application/sparql-update`, extension, encodings | `updateMediaType`, `UpdateFile.hasMediaType`, `recommendedExtension`, `UpdateFile.hasRecommendedExtension`, `UpdateFile.hasRecommendedMacType`, `UpdateFile.isUtf8`, `UpdateFile.followsAppendixB`, `exampleFile_followsAppendixB` | full | Media type, the recommended extension `.ru` (lowercase), the recommended Macintosh file type `TEXT` and the always-UTF-8 encoding as predicates on a file description (`Media.lean`). |
| C / Query 19.8 | Productions [29] Update, [30] Update1 | `UpdateRequest`, `Update1`, `parseUpdateSeq`, `parseUpdate1` | full | the prologue is read by `parsePrologue` and expanded away |
| C / Query 19.8 | [31] Load, [32] Clear, [33] Drop, [34] Create, [35] Add, [36] Move, [37] Copy | `Update1.load` ... `Update1.copy`, `parseUpdate1` | full | every form with and without SILENT parsed in `Texts` |
| C / Query 19.8 | [38] InsertData, [39] DeleteData, [40] DeleteWhere | `Update1.insertData` ... `Update1.deleteWhere`, `parseUpdate1` | full | `INSERT DATA`, `DELETE DATA`, `DELETE WHERE` are two tokens |
| C / Query 19.8 | [41] Modify, [42] DeleteClause, [43] InsertClause, [44] UsingClause | `Update1.modify`, `ModifyClauses`, `UsingClause`, `parseModifyBody`, `parseUsings` | full | every combination parsed in `Texts` |
| C / Query 19.8 | [45] GraphOrDefault, [46] GraphRef, [47] GraphRefAll | `GraphOrDefault`, `GraphRefAll`, `parseGraphOrDefault`, `parseGraphRef`, `parseGraphRefAll` | full |  |
| C / Query 19.8 | [48] QuadPattern, [49] QuadData, [50] Quads, [51] QuadsNotTriples, [52] TriplesTemplate | `QuadPattern`, `QuadElem`, `Quads.toPattern`, `TP`, `parseQuadPattern`, `parseQuads`, `quadsLoop`, `triplesTemplate` | full | abstract tree plus parser; the property-list, object-list, `a`, `[]`, `[...]` and collection abbreviations are expanded as in Turtle (`tmpl` examples in `Texts`) |
| C / Query 19.8 | [53] GroupGraphPattern and the rest of the pattern/expression grammar | parameter `Pat`, `Grammar` | parameter | SPARQL Query; `Texts.miniGroup` is a small instance (triples, GRAPH, OPTIONAL, UNION, FILTER of three shapes), not part of the specification |
| C / Query 19.8 | Notes: no variables in QuadData; no blank node syntax in DELETE WHERE, DeleteClause, DELETE DATA | `QuadPattern.noVars`, `QuadPattern.noBnodes`, `Update1.WF`, `parseUpdateSeq` | full | enforced by the parser; `[]`, `[...]` and collections count as blank node syntax (OBS-12) |
| Query 19.6 | Blank node labels scoped to request; not reusable across two INSERT DATA or two WHERE clauses of a request | `labelsOK`, `labelsOKB`, `labelsOKB_iff`, `requestWF`, `parseUpdate`, `Params.patLabels` | full | the rule is checked by `parseUpdate`; the labels of a WHERE pattern come from the pattern grammar of Query (`Params.patLabels`, instance `SPat.labels`); cross-request freshness is the request number in `sk` (row 4.2.3) |
| Errata | errata-update-1: Example 6 filter direction | `ex6after` examples | full | checked both directions, see Observations |
| Errata | errata-update-2: Gj should be G'j in 4.2.1 | `unionDS` | full |  |
| Errata | errata-update-3: link targets of DeleteClause/InsertClause | - | informative | editorial links only |
| 3.1.3 | WHERE GroupGraphPattern "is evaluated as in a SPARQL query SELECT * WHERE GroupGraphPattern" | `Params.evalPrime` | parameter | evaluation of patterns belongs to SPARQL Query |
| 3.2.3-3.2.5 | COPY, MOVE, ADD "similar in operation to" / "equivalent to" their expansions, stated as what the operation does | `add_spec`, `copy_spec`, `move_spec`, `execOp_add_formal`, `execOp_copy_formal`, `execOp_move_formal` | full | theorems relate the executable operation to an independent description by graph at every reference (`Dataset.graphAt`), for any `eval'` with `SpoFaithful` |
| 4.2.1, 4.2.2 | Dataset-UNION and Dataset-DIFF graph by graph (three and two cases) | `lookupG_unionDS`, `lookupG_diffDS`, `mem_graphAt_unionDS`, `mem_graphAt_diffDS`, `mem_graphAt_unionAll` | full | the case distinction of the definitions as theorems on the graph named `iri` |
| C / Query 19.8 | [4] Prologue, [5] BaseDecl, [6] PrefixDecl | `parsePrologue`, `Lex.resolve`, `Lex.pnExpand` | full | `BASE` and `PREFIX` read; resolution of relative IRIs against the base and concatenation of prefix and local name are parameters of `Lex` (RFC 3986 not transcribed) |
| C / Query 19.8 | [75] TriplesSameSubject, [76] PropertyList, [77] PropertyListNotEmpty, [78] Verb, [79] ObjectList, [80] Object | `triplesSameSubject`, `propertyListNotEmpty`, `propertyListMore`, `objectList`, `parseVerb` | full | `;` and `,` lists, `a` as `rdf:type`; one-token lookahead as the LL(1) note says |
| C / Query 19.8 | [98] TriplesNode, [99] BlankNodePropertyList, [102] Collection, [104] GraphNode, [106] VarOrTerm, [107] VarOrIri, [108] Var, [109] GraphTerm | `graphNode`, `collection`, `mkList`, `parseVarOrTerm`, `parseVarOrIri` | full | `[]`, `[ ... ]`, `( ... )`, NIL expanded as in Turtle with fresh labels from `Lex.anonBase`; fuel `4 * length + 8` (not proved sufficient) |
| C / Query 19.8 | [129] RDFLiteral, [136] iri, [137] PrefixedName, [138] BlankNode | `parseRDFLiteral`, `parseIri`, `parseVarOrTerm` | full | lexical form, language tag and datatype are combined by parameters of `Lex` |
| C / Query 19.8 | Terminals [139]-[170] (IRIREF, PNAME_NS, PNAME_LN, BLANK_NODE_LABEL, VAR1/2, LANGTAG, numbers, strings, ECHAR, NIL, WS, ANON, PN_CHARS_BASE ...), case-insensitive keywords, longest match | `Tok`, `Kw` | omitted | the parser reads tokens, not characters; a character-level tokeniser needs the Unicode ranges of PN_CHARS_BASE and a longest-match scanner for about 35 terminal productions, not transcribed |

## Validation

Checks are in `Validation.lean`, `Texts.lean`, `Behaviours.lean`, proved by `decide` or `decide +kernel` over the executable semantics (store equality is `Dataset.equivB`, sound by `equivB_sound`); the theorems are in `Validation.lean` and `Equivalences.lean`.

- Examples 1-15 of Section 3 (INSERT DATA default and named graph, DELETE DATA, two-operation request, WITH DELETE/INSERT, DELETE with FILTER, WITH DELETE, INSERT between named graphs, INSERT with OPTIONAL over stored blank nodes, INSERT then DELETE in one request, DELETE WHERE with one and two GRAPH blocks, COPY, MOVE, ADD). Dates are encoded as year numbers; every example reproduces the document's "Data after" (Example 6 only with the filter as printed, see OBS-6).
- Example of 4.2.4 (DELETE with `isBlank(?S)` removing a triple with blank-node subject).
- Examples 1-15 and the 4.2.4 example again as request TEXT (`Texts.lean`): the request is written as the token list a lexer would produce (with `PREFIX` declarations, `;` and `,` lists, `a`, `FILTER`, `OPTIONAL`, `GRAPH`), parsed by `parseUpdate`, run on the "Data before" store, and compared with the "Data after" store. Example 6 as printed gives the printed data and with the erratum's `<` does not (OBS-6); Example 10 as printed (`dc:type`) does NOT give the printed data, while with `a` it does (OBS-11).
- The update grammar, production by production, on sentences and non-sentences (`Texts.lean`): empty request and prologue alone, trailing `;`, LOAD (with SILENT, INTO), CLEAR and DROP (all four forms of [47], each with SILENT), CREATE, ADD / MOVE / COPY (`GRAPH` optional, `DEFAULT`), INSERT DATA / DELETE DATA / DELETE WHERE (empty, GRAPH blocks, `.` placement), all combinations of WITH, DELETE, INSERT, USING, USING NAMED, the triples-template productions (`;`, `,`, `a`, literals with language tag and datatype, NIL, `[]`, `[ ... ]`, collections, prefixed names, undeclared prefix), Note 8 (no variables in QuadData), Note 9 (no blank node syntax in DELETE DATA, DELETE WHERE, DeleteClause), Section 19.6 (same blank node label in two INSERT DATA operations or two WHERE clauses rejected, allowed in one operation and between INSERT DATA and WHERE).
- Every operation with every stated behaviour (`Behaviours.lean`): INSERT DATA (existing triple, new graph, fixed-graph failure, non-recording store, empty GRAPH block under both readings, fresh blank nodes per request), DELETE DATA (absent triple and graph, emptied graph kept or dropped), DELETE/INSERT with WITH, USING, USING NAMED, WITH plus USING, explicit GRAPH overriding WITH, unbound variables, per-solution blank nodes, fixed-graph failure, DELETE WHERE with a graph variable, LOAD (default, INTO, SILENT, unretrievable document, fixed-graph failure), CLEAR and DROP (all forms, missing graph, SILENT, non-recording store, DROP DEFAULT keeps the slot), CREATE (new, existing, SILENT, cannot create), COPY, MOVE, ADD (each with and without SILENT, destination absent, onto itself, missing source with and without "MAY return failure", fixed-graph destination); the four clauses of Dataset(QuadPattern, mu, DS, GS) and `sk_mu`, OpInsertData, OpDeleteData, OpDeleteInsert, OpLoad, WITH elimination and TrDataset.
- Theorems tying stated equivalences to the model (`Equivalences.lean`): `add_spec`, `copy_spec`, `move_spec` (what the shortcuts do, independent of the expansions), `move_silent_eq_copy_silent_missing`, `clear_graph_eq_delete`, `implicit_creation_eq_create`, the pointwise characterisation of Dataset-UNION / Dataset-DIFF (`mem_graphAt_unionDS`, `mem_graphAt_diffDS`), `miniE_spoFaithful` (the small evaluator meets the hypothesis the theorems need), `labelsOKB_iff`.
- Each formal definition on a small store: Dataset-UNION, Dataset-DIFF, `unionAll`, OpClear (4 forms), OpCreate, OpDrop (4 forms), OpLoad (with blank-node standardising apart, default and named graph).
- Failure behaviour: LOAD of unretrievable document, SILENT, CREATE/CLEAR/DROP on missing or existing graphs, fixed-graph-set service, store that does not record empty graphs, abort of a request at the first failure, atomic and prefix results.
- Structural theorems: `unionDS_wf`, `diffDS_wf`, `opCreate_wf`, `opDrop_wf`, `opClear_wf`, `opDropdef_eq_opCleardef`, `unionDS_empty_right`, `diffDS_empty_right`, `opDeleteInsert_no_solutions`, `execFrom_append` (Table 1 `R1 ; R2`), `execFrom_abort`, `execOp_*_formal` (the executable `execOp` equals the formal `Op...` of Section 4 for INSERT DATA, DELETE DATA, DELETE/INSERT in its three forms, DELETE WHERE, LOAD, CLEAR, CREATE), `copy_self_noop`, `execCore_silent_succeeds`, `skTerm_inj`, `equivB_sound`.
- Earlier audit re-stated against the full model: SE-4 (`se4_readings_differ`: the sequence reading and the distinct-solution reading of the set comprehension in 4.2.4 give stores with 3 and 2 triples for one request).

## Stated claims not proved

- 3.1.5 "`CLEAR GRAPH IRIref` in principle has the same effect as ...": proved as `clear_graph_eq_delete` for stores holding valid triples and the graph.
- 3.2.3-3.2.5 equivalences of COPY/MOVE/ADD with their expansions: the expansions are the definitions here (with the self-copy exception); `add_spec`, `copy_spec`, `move_spec` now compare them with an independent description (graph at every reference before and after), for sources holding valid triples. Not proved: the statements for sources holding invalid triples (a literal subject cannot be in a store), and the MAY-fail variants beyond the examples.
- 4.1.2 atomicity of one operation ("either completely or leaves the Graph Store unchanged"): by construction (each operation is a total function); request-level atomicity: `applyAtomic_cases`.
- 2.2 atomicity of requests under concurrency: not modelled.
- Algebraic laws of Dataset-UNION and Dataset-DIFF (commutativity, associativity): the document does not state them; only well-formedness and identity laws were proved.
- `eval'` preserves blank nodes (4.2.4): a property of the parameter; for the small evaluator it holds by inspection and the `isBlank` example, and `miniE_spoFaithful` proves the part the theorems use (pattern `{ ?s ?p ?o }` returns one solution per stored triple, blank nodes included).
- The parser's fuel `4 * length + 8` is enough for every nesting (each level consumes a token): argued, not proved. The parser is not proved to accept exactly the language of the grammar; it is checked on a production-by-production set of sentences and non-sentences.
- 3.1 "If a graph is created implicitly ... MUST be functionally equivalent": proved as `implicit_creation_eq_create` for the graphs and names of the store, not for later behaviour under policies that drop empty graphs.

## Observations

OBS-1 (new; review NSUE-1: confirmed-normative, the formal model creates the graph, all six real stores follow the prose). 3.1.1 vs 4.2.3. Quote 3.1.1: "INSERT DATA { GRAPH <g> {} } ... does not create <g>" (same for INSERT in 3.1.3). Quote 4.2.3: "Dataset(QuadPattern, mu, DS, GS) is the Dataset consisting of an empty default graph, plus - in case mu(VarOrIri) yields a valid IRI - a named graph (mu(VarOrIri), G) such that G is composed by all valid RDF triples ...". With an empty template G is empty, Dataset-UNION adds the slot, so OpInsertData creates `<g>`. Choice: `execOp` follows the formal model by default; `Policy.proseEmptyGraphRule` follows the prose. Lean: `obs_empty_graph_block_creates_graph`, `obs_empty_graph_block_prose`. Not in the earlier audit.

OBS-2 (new; review NSUE-2: confirmed-normative, engines split between the two readings). 3.1.3 vs 4.5. Quote 3.1.3: "WITH <g1> DELETE { a b c } INSERT { x y z } WHERE { ... } is considered equivalent to: DELETE { GRAPH <g1> { a b c } } INSERT { GRAPH <g1> { x y z } } USING <g1> WHERE { ... }". Quote 4.5: "WITH clauses have been replaced by wrapping both the QuadPatterns in subsequent DELETE and INSERT clauses, and likewise - in the absence of USING and USING NAMED clauses - the GroupGraphPattern in the subsequent WHERE clause, into GRAPH patterns." The two differ when the WHERE pattern uses `GRAPH ?g` or other graphs: with USING the dataset has no named graphs, with wrapping it is the whole store. Choice: implement 4.5 (`elimWith`). Lean: `obs_with_vs_using_differ` (one request on a two-graph store gives different results under the two readings). Not in the earlier audit.

OBS-3 (new, minor; review NSUE-3: confirmed-narrow). 3.2.3: "If the destination graph does not exist, it will be created." The expansion given for COPY (`DROP SILENT <to>; INSERT ... WHERE { GRAPH <from> ... }`) creates nothing when the source graph is empty or missing, because an INSERT with no solutions adds no graph. Choice: expansion followed literally. Lean: `obs_copy_empty_source_creates_nothing`, `obs_copy_silent_missing_source`. Not in the earlier audit.

OBS-4 (new, minor; corrected after review). The expansion of MOVE in 3.2.4 ends in "DROP ( GRAPH IRIref_from | DEFAULT)" without SILENT, while 3.2.4 says "If SILENT is present, the result of the operation will always be success." The text does not say what the store looks like after a SILENT failure. Choice now: `expandMove` keeps the literal non-SILENT DROP, but `execOp` runs `expandMoveS`, whose final DROP carries the MOVE's own SILENT flag, so `MOVE SILENT <missing> TO <g>` drops `<g>` exactly as `COPY SILENT <missing> TO <g>` does (theorem `move_silent_eq_copy_silent_missing`; `obs_move_silent_missing_source`, `obs_copy_silent_missing_source`, `obs_move_missing_source_fails`). Earlier version: the literal DROP was wrapped by a SILENT that restored the old store, so MOVE SILENT left `<g>` untouched while COPY SILENT dropped it; the review (NSUE-4) found that asymmetry to be a modelling artefact (real engines treat COPY and MOVE alike) and it was removed. Review: confirmed-narrow; engines differ on what a SILENT failure leaves (Jena: destination unchanged; RDF4J, Oxigraph: dropped; rdflib: emptied), the specification does not decide it. Not in the earlier audit.

OBS-5 (already in the earlier audit as SE-4). 4.2.4: "Dataset-UNION( { Dataset(QuadPattern, μ, DS, GS) | μ in eval'(DS(DG),P) } )", the 4.2.1 Note calls the argument "a set of datasets", and 4.2.3 says blank nodes are "unique ... to each μ": duplicate solutions get separate or shared blank nodes. Choice: both, `BnodeReading`; default `perSolution`. Lean: `se4_readings_differ`.

OBS-6 (new, minor; review NSUE-6: confirmed-narrow). Erratum errata-update-1 says the FILTER in Example 6 "should be: FILTER ( ?date < "1970-01-01T00:00:00-02:00"^^xsd:dateTime ) ... The text above and example data are correct." With `<` the example deletes the 1948 book, but the printed "Data after" keeps the 1948 book and removes the 1977 one, which is what the original `>` produces. So the corrected request does not yield the printed data: prose ("old books (with date before year 1970)") and printed data disagree, and the erratum repairs only the request. Lean: both variants of Example 6 (the `>` request equals the printed data, the `<` request does not). Not in the earlier audit.

OBS-7 (new, minor; review NSUE-7: confirmed-narrow, typo). 4.2.1 second case: "Gj for iri = iri'j such that irij in graphNames(DS') minus graphNames(DS)". errata-update-2 corrects `Gj` to `G'j` "in the bulleted list"; the unprimed `irij` in the same line is left. In 4.2.3 and 4.2.4 `Dataset(QuadPattern, mu, DS, GS)` takes `DS` and `GS` but no clause uses them. Choice: primed names used; unused arguments kept. Not a semantic issue.

OBS-8 (new, minor; review NSUE-8: confirmed-narrow, allowed variability). 4.5 Note below Table 2: "How exactly an RDF Dataset is obtained from the USING and USING NAMED clauses (e.g. by dereferencing graph name IRIs and trying to retrieve them, or by picking those graphs from the existing Graph Store) is implementation dependent." If the dataset comes from retrieved documents, its blank nodes cannot be matched to blank nodes of GS, so a DELETE with USING cannot remove triples with blank nodes, although 4.2.4 calls matching "against existing blank nodes in the Graph Store" necessary. Choice: `Params.trDataset` is a parameter; the default picks the graphs from the store. Not in the earlier audit.

OBS-9 (the earlier audit's SE-5, refuted there as licensed by SHOULD). The operation definitions of Section 4 are total (`OpCreate(GS, iri) = GS` for an existing graph), while Section 3 requires failure in several cases (CREATE of an existing graph, missing graph in CLEAR/DROP, LOAD failure, creation in a fixed-graph service). Choice: formal operations literal; failure added in `execCore` under `Policy`.

OBS-10 (new, minor; review NSUE-10: confirmed-narrow, typo). 4.3.4: "OpLoad(GS, documentIRI) = Dataset-UNION(GS, { graph(documentIRI) } )" puts a graph where a dataset is needed. Read as the dataset with that default graph and no named graph, as in the second form "{ {}, (iri,graph(documentIRI)) }". Not in the earlier audit.

OBS-11 (new, minor; found while writing the examples as text). Example 10, second operation. Quote: "WITH <http://example/bookStore> DELETE { ?book ?p ?v } WHERE { ?book dc:date ?date ; dc:type dcmitype:PhysicalObject . FILTER ( ?date < "2000-01-01T00:00:00-02:00"^^xsd:dateTime ) ?book ?p ?v }" while the data before says `<http://example/book1> a dcmitype:PhysicalObject .` (`a` is `rdf:type`, not `dc:type`). Read literally the pattern matches nothing, so the printed "Data after" (book1 gone from bookStore) does not follow. Choice: both requests are checked: with `dc:type` the store is not the printed one, with `a` it is (`Texts.lean`, `ex10Tokens`). The existing hand-built Example 10 in `Validation.lean` uses `rdf:type` in the pattern, i.e. the repaired reading. Not in the earlier audit; an informative example, no effect on the formal model. Review (2nd round): CONFIRMED-NARROW (informative example), XQS-7; not in the errata; the SPARQL 1.2 Update draft now writes `a dcmitype:PhysicalObject` in the pattern.

OBS-12 (new, minor). Grammar notes: "Blank node syntax is not allowed in DELETE WHERE, the DeleteClause for DELETE, nor in DELETE DATA." The note does not say whether the abbreviations that denote blank nodes without a label (`[]`, `[ :p :o ]`, collections `( :a :b )`) count as blank node syntax. Choice: they do (the parser rejects them there, because they expand to blank nodes), consistent with the stated reason in 3.1.2 ("these do not make sense for deletion"). Lean: `Texts.lean` (`.anon` in DELETE DATA rejected). Not in the earlier audit. Review (2nd round): ALREADY AUDITED as NSQ-46 (confirmed, narrow; no effect), XQS-8.

## Completion pass (December 2026)

Rows moved from omitted or simplified to full: 3.1 "implicit creation behaves as CREATE" (omitted, now theorem `implicit_creation_eq_create`); 3.1.5 "CLEAR GRAPH has the effect of DELETE ..." (simplified, now theorem `clear_graph_eq_delete`); productions [48]-[52] with property lists, object lists, `a`, `[]`, `[...]`, collections (simplified, now parsed and expanded); Query 19.6 blank node label rule (simplified, now checked by `parseUpdate` on a request); Section 3 request syntax (`;`, trailing `;`, EOF), now parsed.

Rows added (8): 3.1.3 WHERE evaluated like `SELECT *` (parameter); the COPY/MOVE/ADD effect theorems; Dataset-UNION/DIFF graph by graph; Prologue [4]-[6]; [75]-[80]; [98]-[109]; [129], [136]-[138]; the lexical terminals [139]-[170] (omitted).

New Lean: `Syntax.lean` (token-level parser for the update grammar, 520 lines), `Texts.lean` (Examples 1-15 and 4.2.4 as request text, the grammar on sentences and non-sentences), `Equivalences.lean` (graph-by-graph characterisation of Dataset-UNION/DIFF; theorems `add_spec`, `copy_spec`, `move_spec`, `move_silent_eq_copy_silent_missing`, `clear_graph_eq_delete`, `implicit_creation_eq_create`, `labelsOKB_iff`, `miniE_spoFaithful`), `Behaviours.lean` (every operation with every behaviour, the clauses of 4.2.3). In `Validation.lean`: blank node syntax in a WHERE pattern now acts as a variable (Query 4.1.4) in the small evaluator, `patLabels` is now computed (`SPat.labels`), and the MOVE SILENT theorem was restated. In `Model.lean`: `expandMoveS` added, `execOp` for MOVE uses it, `Update1` derives `DecidableEq`. No declaration was renamed or removed; `obs_move_silent_missing_source` keeps its name but now states the repaired behaviour.

Corrections from the review report (`audit/semweb/newdefects/sparql-update-entailment.md`): NSUE-4 names the asymmetry between `MOVE SILENT` and `COPY SILENT` on a missing source as a modelling artefact; fixed (OBS-4, `expandMoveS`, `move_silent_eq_copy_silent_missing`). NSUE-1, 2, 3, 6, 7, 8, 10 were confirmed and the Lean was found faithful; NSUE-5 and 9 were already audited. No Update observation was refuted. The OBS-4 text, the 3.2.4 row and the `obs_move_*` theorems were rewritten; review verdicts were added to the observations.

Still simplified, with reasons: 2.2 atomicity under concurrency (a sequential single-threaded model; SERVICE atomicity loss); 3.1.4 store after `LOAD SILENT` failure (the text says "not specified"; the store is left unchanged); 4.2.3 `sk_mu` freshness (distinct per request, operation, solution and label by construction, but "different from any blank nodes used in DS or in GS" holds only when the store holds no node made for the same request number, an invariant of the caller, not proved over executions); 4.5 SILENT in Table 1 (the table does not mention SILENT; taken from Section 3).

Still omitted, with reasons: 1.1.1, 2 (two rows), 2.1, 2.2 (independent stores), A, B, errata-update-3: editorial, informative or registration text without formal content; 2.3 entailment and consistency (needs an entailment regime); 3.1.5 union default graph (explicitly left unspecified); 5 protocol use (other specifications); lexical terminals [139]-[170] (needs a character-level longest-match tokeniser with the Unicode ranges of PN_CHARS_BASE; the parser works on tokens).

Parameters unchanged: eval', pattern constructors, `graph(documentIRI)`, TrDataset, store policy flags, and the new `Lex` (prefix expansion, relative IRI resolution, literal formation, the `rdf:` IRIs).

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-query-shapes.md`. Its items for this module are XQS-7 (OBS-11, CONFIRMED-NARROW, fixed in the SPARQL 1.2 Update draft) and XQS-8 (OBS-12, already audited as NSQ-46).

Corrections: none needed; verdicts recorded at the end of OBS-11 and OBS-12. No Lean file changed, no declaration renamed or removed.

Reviewer claims not followed: none.

Rows moved to full: none. Counts unchanged (118 items: 94 full, 4 simplified, 8 parameter, 12 omitted); the simplified and omitted rows remain for the reasons in the Completion pass (concurrency, behaviour the text leaves "not specified", informative text, and the character-level terminals, which need the Unicode ranges of PN_CHARS_BASE).
