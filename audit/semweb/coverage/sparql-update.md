# SPARQL 1.1 Update: Lean translation coverage

## Documents

- SPARQL 1.1 Update, W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-update/ (saved: `semweb-audit-scratch/full/sparql-update/src/update.html`, text copy `update.txt`).
- Errata: https://www.w3.org/2013/sparql-errata (section "Errata for SPARQL 1.1 Update": errata-update-1, -2, -3; saved `src/errata.html`).
- Grammar productions [29]-[51], Section 19.6 (blank node labels) and the grammar notes are in SPARQL 1.1 Query, https://www.w3.org/TR/sparql11-query/ Section 19 (saved `src/query.html`, extract `src/query-grammar.txt`); Update's Appendix C only points there.
- Lean: `Owl2Verify/SemWeb/Full/SparqlUpdate/Model.lean` (1041 lines), `Owl2Verify/SemWeb/Full/SparqlUpdate/Validation.lean` (about 735 lines), `Owl2Verify/SemWeb/Full/SparqlUpdate.lean` (imports both). Earlier fragment: `Owl2Verify/SemWeb/SparqlEntailment.lean` (finding SE-4), not imported, not edited.

## Summary

- Inventory: 110 items: 84 full, 7 simplified, 7 parameter, 12 omitted (omitted = informative or non-formal text: Section 2 prose, 2.3 entailment, Appendices A and B, protocol references, one erratum about links).
- Lean: about 1,790 lines in 3 files; 69 theorems and 70 examples (`decide`/`rfl`/short proofs), about 157 definitions. No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`. Theorems depend only on `propext` and `Quot.sound` (checked with `#print axioms`).
- Limits, in plain words: (1) The WHERE-pattern language and its evaluation function `eval'` are not translated (they belong to SPARQL Query); they are parameters, and the examples use a small evaluator written for this purpose that is not part of the specification. (2) Graphs, IRIs, literals and blank nodes are abstract (lists of triples read as sets, natural-number codes); LOAD's document retrieval, the dataset described by USING clauses, and store behaviours the text leaves open (does the store record empty graphs, which graphs can be created, whether a missing source fails) are explicit parameters (`Params`, `Policy`). (3) Section 2.3 (entailment and consistency), concurrency and SERVICE atomicity are not modelled.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1.2 | Operation; Request (a sequence of zero or more operations) | `Update1`, `UpdateRequest` | full |  |
| 1.1.2 | QuadPattern, QuadData (QuadPattern without variables), GroupGraphPattern | `QuadPattern`, `QuadData`, `QuadPattern.noVars`, parameter `Pat` | parameter | GroupGraphPattern syntax and eval belong to SPARQL Query; abstract type `Pat` |
| 1.1.1 | Language forms are illustrative, grammar of Query governs | - | omitted | editorial convention, no formal content |
| 2 | Graph Store: one unnamed default slot, zero or more named slots; named graphs addable and deletable | `Dataset`, `GraphStore`, `opCreate`, `opDrop` | full | same definition as 4.1.1 |
| 2 | Unnamed graph is default graph; may refer to separate graph, union, etc. (MAY) | - | omitted | implementation freedom, no condition |
| 2 | Store not authoritative; local copies | - | omitted | informal |
| 2.1 | Relation between update service store and query service dataset | - | omitted | informal, "no presumption" |
| 2.2 | Requests are sequences of operations | `UpdateRequest`, `execRequest` | full |  |
| 2.2 | Each request SHOULD be atomic: no effect or complete effect | `applyAtomic`, `applyAtomic_cases` | simplified | sequential single-threaded model; concurrency not modelled; SERVICE atomicity loss not modelled |
| 2.2 | Independent stores, no propagation | - | omitted | informal |
| 2.3 | Entailment: DELETE may attempt to remove entailed statements; store MAY check consistency | - | omitted | needs an entailment regime; not formalised |
| 3 | Request: operations separated by `;`, terminated by EOF, trailing `;` optional | `UpdateRequest` (list) | full | concrete syntax not modelled, abstract list of operations |
| 3 | MUST execute with same effects as sequentially in order | `execFrom`, `execFrom_append` | full |  |
| 3 | Operations succeed or fail; failure of any MUST abort the sequence | `Outcome`, `execFrom`, `execFrom_abort`, `runPrefix` | full | partial-success information modelled by `runPrefix` index |
| 3.1 | Graph update does not explicitly create/delete graphs; non-empty inserts implicitly create graphs (SHOULD), MUST fail if cannot | `insertWith`, `Policy.canCreate`, `createsDisallowed` | full | which graphs can be created is a policy parameter |
| 3.1 | Implementation MAY remove graphs left empty | `Policy.recordsEmpty`, `Policy.norm`, `Dataset.dropEmptyNamed` | full |  |
| 3.1 | Implicitly created graph behaves as if created by CREATE | - | omitted | behavioural equivalence not stated formally; model creates the slot like OpCreate |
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
| 3.1.5 | `CLEAR GRAPH g` in principle same effect as DELETE { GRAPH g {?s ?p ?o} } WHERE {...} | example in Validation | simplified | checked on one example only, no general theorem |
| 3.1.5 | CLEAR DEFAULT may have further implications for union default graphs | - | omitted | explicitly unspecified |
| 3.1.5 | Missing graph: failure by default (SHOULD) on stores recording empty graphs, SILENT success; others always success | `execCore` clear case | full |  |
| 3.2 | Creation/destruction need not result in any action; default graph always exists | `Policy.recordsEmpty`, `opDropdef` | full |  |
| 3.2.1 | CREATE SILENT? GRAPH iri; failure if exists (SHOULD) or cannot create (MUST), SILENT; unchanged contents | `Update1.create`, `execCore`, `execOp_create_formal` | full |  |
| 3.2.2 | DROP SILENT? (GRAPH iri | DEFAULT | NAMED | ALL); DROP DEFAULT equivalent to CLEAR DEFAULT | `Update1.drop`, `opDrop*`, `execOp_dropDefault_eq_clearDefault` | full |  |
| 3.2.2 | Missing graph: failure by default, SILENT success | `execCore` drop case | full |  |
| 3.2.3 | COPY: shortcut `DROP SILENT to; INSERT {..} WHERE {..}`; copy onto itself no-op; destination created; MAY fail if input missing; SILENT success | `Update1.copy`, `expandCopy`, `execOp`, `copy_self_noop` | full | MAY-fail as `Policy.failOnMissingSource`; destination-created sentence fails for empty source, see Observations |
| 3.2.3 | Example 13 | example | full |  |
| 3.2.4 | MOVE: shortcut `DROP SILENT to; INSERT..; DROP from`; move onto itself no-op | `Update1.move`, `expandMove`, `execOp` | full | final DROP not SILENT in text, kept literally |
| 3.2.4 | Example 14 | example | full |  |
| 3.2.5 | ADD: equivalent to INSERT {..} WHERE {..} | `Update1.add`, `expandAdd` | full |  |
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
| 4.5 | SILENT flag in Table 1 rows: not mentioned in the table | `Outcome.silently`, `execCore_silent_succeeds` | simplified | semantics of SILENT taken from Section 3 |
| 4.5 | COPY, MOVE, ADD understood as shortcuts | `expandCopy`, `expandMove`, `expandAdd` | full |  |
| 4.5 | Table 2: TrDataset(GS, UsingClause*) | `Params.trDataset`, `defaultTrDataset`, `defaultTrDataset_nil` | parameter | Note below table: implementation dependent |
| 5 | Conformance: via the update grammar | `Update1.WF`, `requestWF` | full | grammar is in Query 19.8 |
| 5 | Use with Graph Store HTTP Protocol and Protocol | - | omitted | protocols out of scope |
| A | Security considerations (informative) | - | omitted | no formal content |
| B | Media type `application/sparql-update`, extension, encodings | - | omitted | registration data, no formal content |
| C / Query 19.8 | Productions [29] Update, [30] Update1 | `UpdateRequest`, `Update1` | full | Prologue expanded |
| C / Query 19.8 | [31] Load, [32] Clear, [33] Drop, [34] Create, [35] Add, [36] Move, [37] Copy | `Update1.load` ... `Update1.copy` | full |  |
| C / Query 19.8 | [38] InsertData, [39] DeleteData, [40] DeleteWhere | `Update1.insertData` ... `Update1.deleteWhere` | full |  |
| C / Query 19.8 | [41] Modify, [42] DeleteClause, [43] InsertClause, [44] UsingClause | `Update1.modify`, `ModifyClauses`, `UsingClause` | full |  |
| C / Query 19.8 | [45] GraphOrDefault, [46] GraphRef, [47] GraphRefAll | `GraphOrDefault`, `GraphRefAll` | full |  |
| C / Query 19.8 | [48] QuadPattern, [49] QuadData, [50] Quads, [51] QuadsNotTriples, [52] TriplesTemplate | `QuadPattern`, `QuadElem`, `Quads.toPattern`, `TP` | simplified | triples templates as lists of triple patterns; property lists, collections, `[]` syntax not expanded (Turtle-style abbreviations belong to Query) |
| C / Query 19.8 | [53] GroupGraphPattern and the rest of the pattern/expression grammar | parameter `Pat` | parameter | SPARQL Query |
| C / Query 19.8 | Notes: no variables in QuadData; no blank node syntax in DELETE WHERE, DeleteClause, DELETE DATA | `QuadPattern.noVars`, `QuadPattern.noBnodes`, `Update1.WF` | full |  |
| Query 19.6 | Blank node labels scoped to request; not reusable across two INSERT DATA or two WHERE clauses of a request | `labelsOK`, `requestWF`, `Params.patLabels` | simplified | labels of WHERE patterns obtained from a parameter; cross-request freshness realised by the request number in `sk` |
| Errata | errata-update-1: Example 6 filter direction | `ex6after` examples | full | checked both directions, see Observations |
| Errata | errata-update-2: Gj should be G'j in 4.2.1 | `unionDS` | full |  |
| Errata | errata-update-3: link targets of DeleteClause/InsertClause | - | omitted | editorial links only |

## Validation

All checks are in `Validation.lean`, proved by `decide` over the executable semantics (store equality is `Dataset.equivB`, sound by `equivB_sound`).

- Examples 1-15 of Section 3 (INSERT DATA default and named graph, DELETE DATA, two-operation request, WITH DELETE/INSERT, DELETE with FILTER, WITH DELETE, INSERT between named graphs, INSERT with OPTIONAL over stored blank nodes, INSERT then DELETE in one request, DELETE WHERE with one and two GRAPH blocks, COPY, MOVE, ADD). Dates are encoded as year numbers; every example reproduces the document's "Data after" (Example 6 only with the filter as printed, see OBS-6).
- Example of 4.2.4 (DELETE with `isBlank(?S)` removing a triple with blank-node subject).
- Each formal definition on a small store: Dataset-UNION, Dataset-DIFF, `unionAll`, OpClear (4 forms), OpCreate, OpDrop (4 forms), OpLoad (with blank-node standardising apart, default and named graph).
- Failure behaviour: LOAD of unretrievable document, SILENT, CREATE/CLEAR/DROP on missing or existing graphs, fixed-graph-set service, store that does not record empty graphs, abort of a request at the first failure, atomic and prefix results.
- Structural theorems: `unionDS_wf`, `diffDS_wf`, `opCreate_wf`, `opDrop_wf`, `opClear_wf`, `opDropdef_eq_opCleardef`, `unionDS_empty_right`, `diffDS_empty_right`, `opDeleteInsert_no_solutions`, `execFrom_append` (Table 1 `R1 ; R2`), `execFrom_abort`, `execOp_*_formal` (the executable `execOp` equals the formal `Op...` of Section 4 for INSERT DATA, DELETE DATA, DELETE/INSERT in its three forms, DELETE WHERE, LOAD, CLEAR, CREATE), `copy_self_noop`, `execCore_silent_succeeds`, `skTerm_inj`, `equivB_sound`.
- Earlier audit re-stated against the full model: SE-4 (`se4_readings_differ`: the sequence reading and the distinct-solution reading of the set comprehension in 4.2.4 give stores with 3 and 2 triples for one request).

## Stated claims not proved

- 3.1.5 "`CLEAR GRAPH IRIref` in principle has the same effect as DELETE { GRAPH IRIref { ?s ?p ?o } } WHERE { GRAPH IRIref { ?s ?p ?o } }": checked on one example only.
- 3.2.3-3.2.5 equivalences of COPY/MOVE/ADD with their expansions: the expansions are the definitions here (with the self-copy exception), so they hold by construction; no independent graph-copy function was compared against them.
- 4.1.2 atomicity of one operation ("either completely or leaves the Graph Store unchanged"): by construction (each operation is a total function); request-level atomicity: `applyAtomic_cases`.
- 2.2 atomicity of requests under concurrency: not modelled.
- Algebraic laws of Dataset-UNION and Dataset-DIFF (commutativity, associativity): the document does not state them; only well-formedness and identity laws were proved.
- `eval'` preserves blank nodes (4.2.4): a property of the parameter, true of the small evaluator by inspection only.

## Observations

OBS-1 (new). 3.1.1 vs 4.2.3. Quote 3.1.1: "INSERT DATA { GRAPH <g> {} } ... does not create <g>" (same for INSERT in 3.1.3). Quote 4.2.3: "Dataset(QuadPattern, mu, DS, GS) is the Dataset consisting of an empty default graph, plus - in case mu(VarOrIri) yields a valid IRI - a named graph (mu(VarOrIri), G) such that G is composed by all valid RDF triples ...". With an empty template G is empty, Dataset-UNION adds the slot, so OpInsertData creates `<g>`. Choice: `execOp` follows the formal model by default; `Policy.proseEmptyGraphRule` follows the prose. Lean: `obs_empty_graph_block_creates_graph`, `obs_empty_graph_block_prose`. Not in the earlier audit.

OBS-2 (new). 3.1.3 vs 4.5. Quote 3.1.3: "WITH <g1> DELETE { a b c } INSERT { x y z } WHERE { ... } is considered equivalent to: DELETE { GRAPH <g1> { a b c } } INSERT { GRAPH <g1> { x y z } } USING <g1> WHERE { ... }". Quote 4.5: "WITH clauses have been replaced by wrapping both the QuadPatterns in subsequent DELETE and INSERT clauses, and likewise - in the absence of USING and USING NAMED clauses - the GroupGraphPattern in the subsequent WHERE clause, into GRAPH patterns." The two differ when the WHERE pattern uses `GRAPH ?g` or other graphs: with USING the dataset has no named graphs, with wrapping it is the whole store. Choice: implement 4.5 (`elimWith`). Lean: `obs_with_vs_using_differ` (one request on a two-graph store gives different results under the two readings). Not in the earlier audit.

OBS-3 (new, minor). 3.2.3: "If the destination graph does not exist, it will be created." The expansion given for COPY (`DROP SILENT <to>; INSERT ... WHERE { GRAPH <from> ... }`) creates nothing when the source graph is empty or missing, because an INSERT with no solutions adds no graph. Choice: expansion followed literally. Lean: `obs_copy_empty_source_creates_nothing`, `obs_copy_silent_missing_source`. Not in the earlier audit.

OBS-4 (new, minor). The expansion of MOVE in 3.2.4 ends in "DROP ( GRAPH IRIref_from | DEFAULT)" without SILENT, while 3.2.4 says "If SILENT is present, the result of the operation will always be success." Choice: DROP kept literal; SILENT is a wrapper that turns any failure into success with the store as before the operation (the text leaves the store unspecified), so `MOVE SILENT <missing> TO <g>` leaves `<g>` untouched while `COPY SILENT <missing> TO <g>` drops it. Lean: `obs_move_silent_missing_source`. Not in the earlier audit.

OBS-5 (already in the earlier audit as SE-4). 4.2.4: "Dataset-UNION( { Dataset(QuadPattern, μ, DS, GS) | μ in eval'(DS(DG),P) } )", the 4.2.1 Note calls the argument "a set of datasets", and 4.2.3 says blank nodes are "unique ... to each μ": duplicate solutions get separate or shared blank nodes. Choice: both, `BnodeReading`; default `perSolution`. Lean: `se4_readings_differ`.

OBS-6 (new, minor). Erratum errata-update-1 says the FILTER in Example 6 "should be: FILTER ( ?date < "1970-01-01T00:00:00-02:00"^^xsd:dateTime ) ... The text above and example data are correct." With `<` the example deletes the 1948 book, but the printed "Data after" keeps the 1948 book and removes the 1977 one, which is what the original `>` produces. So the corrected request does not yield the printed data: prose ("old books (with date before year 1970)") and printed data disagree, and the erratum repairs only the request. Lean: both variants of Example 6 (the `>` request equals the printed data, the `<` request does not). Not in the earlier audit.

OBS-7 (new, minor). 4.2.1 second case: "Gj for iri = iri'j such that irij in graphNames(DS') minus graphNames(DS)". errata-update-2 corrects `Gj` to `G'j` "in the bulleted list"; the unprimed `irij` in the same line is left. In 4.2.3 and 4.2.4 `Dataset(QuadPattern, mu, DS, GS)` takes `DS` and `GS` but no clause uses them. Choice: primed names used; unused arguments kept. Not a semantic issue.

OBS-8 (new, minor). 4.5 Note below Table 2: "How exactly an RDF Dataset is obtained from the USING and USING NAMED clauses (e.g. by dereferencing graph name IRIs and trying to retrieve them, or by picking those graphs from the existing Graph Store) is implementation dependent." If the dataset comes from retrieved documents, its blank nodes cannot be matched to blank nodes of GS, so a DELETE with USING cannot remove triples with blank nodes, although 4.2.4 calls matching "against existing blank nodes in the Graph Store" necessary. Choice: `Params.trDataset` is a parameter; the default picks the graphs from the store. Not in the earlier audit.

OBS-9 (the earlier audit's SE-5, refuted there as licensed by SHOULD). The operation definitions of Section 4 are total (`OpCreate(GS, iri) = GS` for an existing graph), while Section 3 requires failure in several cases (CREATE of an existing graph, missing graph in CLEAR/DROP, LOAD failure, creation in a fixed-graph service). Choice: formal operations literal; failure added in `execCore` under `Policy`.

OBS-10 (new, minor). 4.3.4: "OpLoad(GS, documentIRI) = Dataset-UNION(GS, { graph(documentIRI) } )" puts a graph where a dataset is needed. Read as the dataset with that default graph and no named graph, as in the second form "{ {}, (iri,graph(documentIRI)) }". Not in the earlier audit.
