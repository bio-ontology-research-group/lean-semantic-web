# Shape Trees Specification: Lean translation coverage

## Documents

- Shape Trees Specification, W3C Solid Community Group draft ("CG-DRAFT", group `solidcg`), dated 2 September 2026; editors Eric Prud'hommeaux, Justin Bingham. This is a community-group draft, not a W3C Recommendation or a W3C working-group document.
- The URL given in the task, https://shapetrees.org/TR/specification/, no longer serves the specification: on 12 December 2026 the domain answered with an unrelated gambling page (saved as `src/shapetrees-org-hijacked.html` for the record, not used). The document was therefore taken from its official repository, https://github.com/shapetrees/specification (Bikeshed source `index.bs`, commit a17e0e5c of 2 September 2026), and its rendered copy at https://shapetrees.github.io/specification/ (`src/rendered.html`). The included files were saved too: `src/shapetrees-schema.shex` (the ShEx schema the document shows in its figures), `src/shapetrees.ttl` (the vocabulary), `src/snippets/project-tree.ttl`, `src/snippets/manager-multiple.ttl`, `src/snippets/manager-single.ttl`.
- Version check: the last copy served at the original URL (Wayback Machine, editor's draft of 3 December 2021, `src/wayback-shapetrees-org.html`) and the 2021 source (`src/index-2021.bs`, commit e64c5b25) differ from the translated version only in metadata, the namespace (`http://www.w3.org/ns/shapetrees#` became `https://w3id.org/shapetrees#`), one section anchor, and three missing `;` in the Turtle examples, fixed in 2026. The normative text is otherwise the same, so this translation covers the 2021 text as well, with the new namespace.
- No errata page exists.
- All saved under `<scratch>/full/shape-trees/src/`.
- Lean files: `LeanSemanticWeb/Specs/ShapeTrees.lean` (umbrella) and `LeanSemanticWeb/Specs/ShapeTrees/{Base,Tree,Algorithms,Operations,Examples,Runs,Virtual}.lean`, namespace `LeanSemanticWeb.Specs.ShapeTrees`. No other `LeanSemanticWeb` module is imported. The RDF model, the HTTP model and the small helpers are defined locally in `Base`. There is no earlier fragment module or audit report for Shape Trees, so every observation below is new.

## Summary

- Inventory: 136 items: 102 full, 19 simplified, 9 parameter, 0 omitted, 6 informative. There is one row per definition, per property-table row group, per ShEx shape, per algorithm or operation step (or group of steps that one declaration covers), per vocabulary integrity condition, per worked example, and per delegated specification. The informative rows are non-normative prose, the bibliography and terms with no formal content.
- Lean: 2,457 lines in 8 files, with 69 theorems and no `example`s. 48 theorems are `decide +kernel` checks on the document's snippets, tables, HTTP examples, and on complete runs of the operations. The other 21 are general proofs, or are derived from general proofs: what a positive validation result guarantees, the three Discover MUSTs, the Delete MUST, the two `Link` MUSTs for the reference server, the update guarantee, and the identity of the plant and unplant server sequences.
- How the translation is organised:
  - The abstract syntax covers shape trees, references, managers, assignments, descriptions and description sets.
  - The ShEx schema has eight shapes, each compiled by hand into a Boolean conformance check over an RDF graph.
  - The resource-server model holds resources, containment and stored managers.
  - The four algorithms of section 6 are total functions. Fuel bounds the depth of the containment hierarchy; the default is the number of resources plus one.
  - The six operations of section 5 have a client side (requests built through a `Net`, a function from requests to responses) and a server side. A reference server `handle` dispatches HTTP requests to them.
  - "Shape tree consistency" is a decidable predicate.
  - The platform-dependent parts are fields of `Env` and `PathEnv`: the shape language, dereferencing of tree IRIs, where managers are kept, URI parsing and minting, and ShExPath.
  - Several algorithm steps cannot be run as written. `Reading.repaired` holds the readings used, and `Reading.literal` follows the text where it can be followed.
- Main results:
  - `plant_matches_figure` and `plant_consistent`: planting the document's `<#ProjectTree>` on the filled hierarchy of the section-2 figure gives every resource the tree the figure lists, and the result is consistent.
  - `virtual_matches_figure`: the virtual-hierarchy figure is reproduced.
  - `plant_client_example`: the 5.2 `PUT` body is exactly `manager-multiple.ttl`.
  - Create, Update, Delete and Unplant runs are checked.
  - `assign_literal_diverges` and `selfRoot_breaks_unplant` show what the text of 6.1 does as written.
  - No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`. The main theorems depend at most on `propext`, `Classical.choice`, `Quot.sound`.
- The three most important limits, in plain words:
  1. The shape languages (ShEx, SHACL), ShExPath, RDF syntaxes, URI parsing and HTTP are parameters. The examples use stand-ins: a node conforms to `ex:XShape` when it is typed `ex:X`; a shape path is read as its final predicate; Turtle is transcribed by hand.
  2. The algorithms of section 6 contain steps that cannot be followed as written: a recursion on the wrong resource, variables used before they are set, the root assignment pointing to itself. The working translation repairs them in stated ways, so its behaviour is a reading of the text, not the text. The literal versions are kept for comparison.
  3. Several points are left open by the document, and each is fixed by a stated choice:
     - what happens when a validation fails inside an operation (here atomic rejection);
     - how the results of 6.3 step 4 are combined (here the first positive one);
     - which assignment of a parent is used when several contain trees (here the first);
     - what "shape tree consistency" means beyond "a sort of type-safety";
     - what the references of a virtual hierarchy require (here every resource reached must validate).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, 1 | Introduction prose | - | informative | Non-normative. |
| 1 | "shape tree consistency", "a sort of type-safety of resource hierarchies" | `consistent` | simplified | The text gives no definition. Read as: managers well-formed and at their advertised URI, at most one per resource, every assignment satisfied (6.4 and 3.2), and members of containers following `st:contains` and `rdfs:label` within the same planted hierarchy. |
| 1 | Semantics "CAN be implemented by a server-side agent, or by a client-side agent" | `handle`; `plantClient` etc. | full | Permission. Both sides are modelled. |
| 1.1 | Support from proxy or client-side library; client operations unchanged when the server adds support | `Net`, client functions | full | Clients see only `Net`, so their behaviour does not depend on who answers. The proxy prose itself is informative. |
| 2 | Def. shape tree: template, trees contain trees, terms from the vocabulary | `ShapeTree` | simplified | Contained trees are IRIs. Inline blank-node trees, which the schema allows, are assumed to be given an IRI. |
| 2 | Def. managed instance, managed resource ("primary resource") | `Server.manager?`, `Manager.managed?`, `treesOf` | simplified | A managed instance is not modelled separately from its managed resource. |
| 2 | "Every managed resource has an associated shape tree manager"; it becomes managed through Plant | `discover`, `managerUpdate` | full | |
| 2 | `st:expectsType` table: `st:Resource`, `st:Container`, `st:NonRDFResource` | `ResourceType`, `ResourceType.iri`, `ofIri?`, `ofIri_iri` | full | |
| 2 | `st:shape`: the resource conforms to the stated ShEx or SHACL shape | `Env.conforms` | parameter | Single-node conformance of the shape language. |
| 2 | Physical hierarchies: `st:contains` asserts a container that explicitly contains another managed resource | `ShapeTree.wf`, `memberOk` | full | |
| 2 | `S1 st:contains S2`; `S2` and its resources are "in-scope" of `S1` | `memberOk` | simplified | "In-scope" is read as: same planted hierarchy (`st:hasRootAssignment`). |
| 2 | Figure "physical hierarchy" with `project-tree.ttl` lines 1-29 | `projectTreeGraph`, `store0`, `plant_matches_figure`, `plant_consistent` | full | |
| 2 | Virtual hierarchy; def. shape tree reference (`st:referencesShapeTree`, `st:viaShapePath` or `st:viaPredicate`) | `Reference`, `Via`, `parseReference` | full | |
| 2 | Def. shape path: "a string that defines a traversal of a shape schema" [SHEXPATH] | `Via.shapePath`, `PathEnv.evalShapePath` | parameter | ShExPath is a separate draft. |
| 2 | Figure "virtual hierarchy" with `project-tree.ttl` lines 31-70 | `vstore`, `virtual_matches_figure`, `virtual_issue_type` | full | Observation 28. |
| 2 | { ST `st:expectsType` T }: T "MUST be one of" the three types | `ResourceType.ofIri?`, `conformsShapeTree`, `validateResource` | full | |
| 2 | { ST `rdfs:label` L }: at most one corresponding resource, named L; "static resource" | `validateResource` (step 2), `staticOk` | full | |
| 2 | { ST `st:shape` SH }: "at most one node which conforms" | `shapeFocus` | simplified | Without a focus node, exactly one conforming node is required (Observation 18). |
| 2 | { ST `st:contains` ST2 } | `ShapeTree.contains` | full | |
| 2 | { ST `st:references` STR }: the tree is "referenced through the instance data" | `virtualAssign`, `virtualValidity`, `virtualConsistent` | simplified | The document has no algorithm for references; reading in the doc comment. |
| 2 | { STR `st:referencesShapeTree` ST3 } | `Reference.referencesShapeTree`, `virtualAssign` | full | |
| 2 | { STR `st:viaShapePath` PATH } | `reached` | parameter | Evaluation by `PathEnv.evalShapePath`. |
| 2 | { STR `st:viaPredicate` PRED } | `reached` | full | Objects of PRED from the focus node. `PathEnv.docOf` maps a node to its resource (URI parsing, a parameter). |
| 2.1 | `<#ShapeTreeShape>` | `conformsShapeTree` | full | Recursion through nested shapes bounded by fuel. |
| 2.1 | `<#LocalOrExternalShape>` | `conformsLocalOrExternal`, `localOrExternal_any_iri` | full | Observation 22. |
| 2.1 | `<#ReservedShapeTree>` value set | `isReservedShapeTree` | full | |
| 2.1 | `<#ReferenceShape>` | `conformsReference`, `schema_rejects_two_vias` | full | Not displayed by the document (Observation 23). |
| 2.1, 3.3, 7 | ShEx semantics used by the schema | `arcs`, `exactlyOne`, `atMostOne`, `atLeastOne`, `isStringLit`, `isLanguageLit` | simplified | Compiled by hand for this schema: open shapes, no `EXTRA`, set semantics. The general ShEx semantics is not imported. The `xsd:language` lexical test is a parameter (`tagOk`). |
| 3.1 | Def. shape tree manager: associates a managed resource with one or more trees | `Manager` | full | |
| 3.1 | "No more than one shape tree manager may be associated with a managed resource" | `atMostOneManagerEach` | full | |
| 3.1 | "includes one or more shape tree assignments" | `Manager.wf` | full | |
| 3.1 | MUST advertise the manager by `Link` rel `st:managedBy` on requests of the resource | `AdvertisesManagedBy`, `handle_advertises_managedBy`, `planted_links` | full | Checked on GET and HEAD, for every resource (Observation 15). |
| 3.1 | MUST advertise the managed resource by `Link` rel `st:manages` on requests of the manager | `AdvertisesManages`, `handle_advertises_manages`, `Env.WF.primary_all`, `planted_links` | full | |
| 3.1 | Property table: `st:hasAssignment` | `Manager.assignments`, `parseManager`, `Manager.toGraph` | full | |
| 3.2 | Def. shape tree assignment | `Assignment` | full | |
| 3.2 | Root assignment set by Plant; later assignments reference it via `st:hasRootAssignment` | `Assignment.isRoot`, `RootRef`, `assignResource`, `plant_roots` | full | |
| 3.2 | All assignments of a manager "must all apply to the same managed resource" | `Manager.wf` | full | |
| 3.2 | Property table: `st:assigns`, `st:manages`, `st:hasRootAssignment` | `Assignment` fields, `parseAssignment`, `Assignment.toGraph` | full | |
| 3.2 | `st:focusNode` "only valid when the corresponding shape tree includes `st:shape`" | `Assignment.agreesWith` | full | |
| 3.2 | `st:shape` "must be equivalent to `st:shape` in the corresponding shape tree" | `Assignment.agreesWith`, `managerSingle_shape_suspicious` | full | Observation 20. |
| 3.2 | A root tree can be planted within an existing managed hierarchy | `managerUpdate` (several assignments per manager), `managerMultiple` | full | |
| 3.2 | Assignments of one manager may have different focus nodes | (no constraint) | full | Permission. |
| 3.2 | Table "Navigating a physical shape tree hierarchy" | `navRows`, `rootResourceOf`, `managers_match_table` | simplified | Only the three rows that the manager snippets cover are checked. The trees `ex:DataTree` etc. are not defined in the document. |
| 3.2 | Figure: manager for `/data/projects/` with two assignments | `managerMultipleGraph`, `managerMultiple`, `managerMultiple_parse` | full | |
| 3.2 | Figure: manager for `task-48` with one assignment | `managerSingleGraph`, `managerSingle`, `managerSingle_parse` | full | Manager URI assumed (`.shapetree`). |
| 3.3 | `<#ManagerShape>` | `conformsManager`, `managers_fail_schema`, `managers_typed_conform` | full | Observation 19. |
| 3.3 | `<#AssignmentShape>` | `conformsAssignment` | full | |
| 5 | Operations list; "defer to the implementing protocol as to the appropriate status code and composition of HTTP responses" | `Status`, `Response` | parameter | Abstract outcomes: ok, created, noContent, notFound, rejected, failed. |
| 5 | Note: servers may plant or unplant several assignments at once | `managerUpdate` (sets ADDED, REMOVED) | full | |
| 5.1 | Discover: description, input `RESOURCEURI`, output `MANAGER` | `discover`, `DiscoverResult` | full | |
| 5.1 | Step 1: HEAD or GET on `RESOURCEURI` | `discover` (`useGet`) | full | |
| 5.1 | Step 2: `MANAGERURI` from `Link` rel `st:managedBy` | `discover`, `linkTarget?`, `linkTarget?_mem` | full | |
| 5.1 | Step 3: missing: not a managed resource | `discover_noLink` | full | |
| 5.1 | Step 4: GET on `MANAGERURI` | `discover` | full | |
| 5.1 | Step 5: not found: MUST be considered unmanaged | `discover_notFound`, `discover_example_404` | full | |
| 5.1 | Step 5 (second): valid manager: MUST be considered managed | `discover_valid`, `validManager` | full | "Valid" is read as extractable and `Manager.wf`, not ShEx conformance (Observation 13). |
| 5.1 | HTTP examples (HEAD, GET, 404) | `net51`, `discover_example_managed`, `discover_example_404`, `discover_example_uris_differ` | full | The link target is adjusted to the URI that step 4 retrieves (Observation 12). |
| 5.2 | Plant description: create or update the manager; depth-first traversal of existing contents | `managerUpdate`, `assignResource` | full | |
| 5.2 | Client inputs `TR`, `TST`, OPTIONAL `FN` | `plantClient` | full | |
| 5.2 | Client step 1: Discover, `MANAGERURI` | `plantClient` | full | |
| 5.2 | Client step 2: PUT or PATCH; new `ASN` with assigns, manages, hasRootAssignment = ASN, shape and focus node | `plantClient` | full | A PUT with the whole manager is sent. A PATCH body is read as the whole updated manager (`umrOf`). Observation 21. |
| 5.2 | PUT example and `204 No Content` | `plant_client_example` | full | |
| 5.2 | Server steps 1-6: `MANAGER`, `R`, `UMR`, `EMR`, `ADDED`, `REMOVED` | `managerUpdate` | full | Assignments compared by IRI. `R` comes from `Env.primaryOf`. |
| 5.2 | Server step 7: unplant the removed assignments | `managerUpdate` | full | |
| 5.2 | Server step 8: Assign with `UMR`, `ASN`, `ASN`, `R`, `NULL` for each added `ASN` | `managerUpdate`, `plant_succeeds` | full | |
| 5.3 | Unplant description; "fail immediately if the shape tree to unplant is not the root shape tree assignment" | `managerUpdate` (root check) | full | Observation 14. |
| 5.3 | Client step 1: Discover | `unplantClient` | full | |
| 5.3 | Client step 2: failure on zero or several assignments of `TST` | `unplant_client_fails` | full | |
| 5.3 | Client step 3: single assignment: DELETE the manager | `unplant_client_delete` | full | |
| 5.3 | Client step 4: several: PUT or PATCH removing `ASN` | `unplant_client_put` | full | |
| 5.3 | Server steps 1-8 | `unplantServer`, `plantServer_eq_unplantServer`, `unplant_all` | full | Same procedure as 5.2 (Observation 16). |
| 5.4 | Create description; usable as plain HTTP | `createServer` | full | |
| 5.4 | Client: POST, PUT or PATCH with `Link` rel `st:TargetShapeTree` and `st:FocusNode` | `createClient`, `create_client_links` | full | Observation 11. |
| 5.4 | Server steps 1-4: `TR`, `TST`, `FN`, `PC` | `createServer`, `typeOfRequest` | full | `PC` is the POST target, or `Env.parentOf` for a PUT. The resource type comes from `rel="type"` or a binary body. |
| 5.4 | Server step 5: `CASN`; "If `CASN` is not found, the request can be passed through" | `containingAssignment`, `create_passthrough` | simplified | The first assignment of `PC` whose tree has a non-empty `st:contains` (Observation 17). |
| 5.4 | Server step 6: Validate Contained Resource, `AVR` | `createServer`, `create_rejected`, `create_binary_rejected` | full | A negative result rejects the request (the text is silent). |
| 5.4 | Server step 7: create `TR` | `Server.addRes` | full | |
| 5.4 | Server step 8: Assign with `NULL`, `CASN st:hasRootAssignment`, `CASN`, `TR`, `AVR` | `createServer`, `create_task`, `create_task_untargeted` | full | |
| 5.5 | Client: PUT or PATCH on `TR` | `updateClient` | full | |
| 5.5 | Server steps 1-5: validate `UR` against each assignment, then update | `updateServer`, `updateServer_validated`, `update_accepted`, `update_rejected` | full | A failing validation rejects the update (the text is silent). |
| 5.6 | Client: DELETE on `TR` | `deleteClient` | full | |
| 5.6 | Server: delete `TR`; the manager "MUST be removed with `TR`" | `deleteServer`, `deleteServer_removes_manager`, `delete_removes_manager` | full | Only `TR` is removed. Deleting a non-empty container is left to the protocol. |
| 6.1 | Inputs `RTMR`, `RTASN`, `PASN`, `R`, `AVR`; output | `assignResource`, `RootRef` | simplified | `RTMR` is never used by a step and is dropped (Observation 9). |
| 6.1 | Step 1: `ATPLANTROOT` | `assignResource` | full | |
| 6.1 | Step 2: `AVR` provided: `RST`, `RFN` from it | `assignResource` | full | `RST` is the matching tree of the 6.3 result. |
| 6.1 | Step 3: at the plant root: `RST` = `RTASN st:assigns`, validate, `RFN` | `assignResource`, `Reading.rootFocusFromAssignment` | simplified | Validated with the client's focus node, not `NULL` (Observation 7). |
| 6.1 | Step 4: not root, no `AVR`: Validate Contained Resource with `PASN st:assigns`, `R`, `RST`, `RFN` | `assignResource` | simplified | `RST` and `RFN` are not yet set, so `NULL` is passed (Observation 6). |
| 6.1 | Steps 5-6: `RMR`; new `RASN` with assigns, manages, hasRootAssignment, focusNode, shape | `assignResource`, `Reading.rootIsRtasn` | simplified | `st:hasRootAssignment` = `RTASN`, not `RASN`. At the root, `RASN` is the client's `ASN` (Observations 5, 8). |
| 6.1 | Steps 7-8: contained resources sorted containers first; recursive call | `Server.containedSorted`, `assignResource`, `Reading.recurseOnChild` | simplified | Recursion on `CR` with `PASN` = `RASN`, not on `R`. Skipped when the tree contains nothing (Observations 4, 10). |
| 6.1 | Step 9: create or update `RMR` | `Server.setAssignments` | full | Written after the children ("works its way back up"). |
| 6.1 | The text read literally | `Reading.literal`, `assign_literal_diverges`, `plant_literal_rejected`, `selfRoot_breaks_unplant` | full | |
| 6.2 | Unassign steps 1-6 | `unassignResource`, `unplant_all` | full | When no assignment has the given root, `R` is left alone (Observation 32). The manager is deleted when no assignment is left. |
| 6.3 | Inputs `ST`, `R`, OPTIONAL `TST`, `FN`; output fields | `validateContainedResource`, `VResult` | full | |
| 6.3 | Step 1: "If `TST st:contains` is empty, return a true validation result" | `validateContainedResource`, `validateContainedResourceLit`, `validateContained_literal_differs` | simplified | Read as `ST`. The literal reading is kept (Observation 2). |
| 6.3 | Step 2: `TST` not in `ST st:contains`: false | `validateContainedResource` | full | |
| 6.3 | Step 3: `TST` given: Validate Resource with `TST`, `R`, `FN` | `validateContainedResource`, `validateContained_matching_mem` | full | |
| 6.3 | Step 4: no `TST`: Validate Resource for each `CST` | `firstValid`, `firstValid_mem` | simplified | The first positive result wins (Observation 3). |
| 6.4 | Inputs `ST`, `R`, optional `FN`; output | `validateResource`, `VResult` | full | |
| 6.4 | Step 1: fail if `st:expectedType` is set and differs from the resource type | `validateResource`, `validateResource_valid_type` | full | Read as `st:expectsType` (Observation 1). |
| 6.4 | Step 2: fail if `rdfs:label` differs from the resource name | `validateResource`, `validateResource_valid_label` | full | The name comes from `Res.name` / `Env.nameOf`. |
| 6.4 | Step 3: fail if shape validation of the body fails | `validateResource`, `shapeFocus`, `validateResource_valid_shape` | full | The shape language is a parameter. |
| 6.4 | Step 4: positive result | `validateResource` | full | |
| 7.1 | Def. shape tree description; descriptions are organised into sets | `Description` | full | |
| 7.1 | Properties: `st:describes`, `st:inDescriptionSet`, `skos:prefLabel`, `skos:definition`, `skos:narrower`, `skos:broader` | `Description` fields | full | |
| 7.1 | `st:describesInstance`: "The object value must be a literal" | `describesInstanceOk` | full | |
| 7.1 | `<#DescriptionShape>` | `conformsDescription`, `description_conforms`, `description_langString_fails`, `description_two_narrower_fails` | full | Observations 24, 25. |
| 7.2 | Def. shape tree description set | `DescriptionSet` | full | |
| 7.2 | A resource with shape trees "can be OPTIONALLY linked" to a description set | `describedBySets` | simplified | The text names no property. `st:describedBy` from the vocabulary is used (Observation 30). |
| 7.2 | "made up of any number of shape tree descriptions" | `membersOf` | full | |
| 7.2 | SKOS `skos:narrower` and `skos:broader` "MAY be used to group or organize" within a set | `skosLinksInSet` | full | |
| 7.2 | Property `st:usesLanguage` (`xsd:language`) | `DescriptionSet.usesLanguage` | full | |
| 7.2 | `<#DescriptionSetShape>` | `conformsDescriptionSet` | full | Language-tag test is `tagOk`. |
| 8 | "triple", "RDF graph" (from RDF 1.1) | `Term`, `Triple`, `Graph` | full | |
| 8 | Client-side agent | `Net`, client functions | full | |
| 8 | Container (MAY use an LDP container) | `ResourceType.container`, `typeOfRequest` | simplified | LDP containers are recognised only through `rel="type"`. |
| 8 | Ecosystem | - | informative | No formal content. |
| 8 | Focus node | `Assignment.focusNode`, `shapeFocus`, `focusCandidates` | full | Candidates are the IRI subjects of the body. |
| 8 | Managed container; "MAY be an Instance Root" | managed resource with `rtype = .container` | simplified | "Instance Root" is not defined anywhere (Observation 31). |
| 8 | Non-RDF source | `ResourceType.nonRDF`, `Body.binary` | full | |
| 8 | Resource | `Res` | full | |
| 8 | Server-side agent: validation, maintaining managers | `handle` | full | |
| 8 | Shape: "a schema definition allowing validation of an RDF subject" | `Env.conforms` | parameter | |
| 8 | SKOS graph | - | informative | Definition of a term (a graph conforming to the SKOS Reference); the only requirement is that SKOS constructs MAY be used, which needs no check. |
| 8 | Unmanaged resource | `DiscoverResult.unmanaged`, `treesOf` = `[]` | full | |
| vocab | Every entry of `shapetrees.ttl` (classes, properties, domains, ranges, reserved trees) | `StTerm`, `vocabularyFile`, `declared` | full | Comments and labels are not kept. |
| vocab | Integrity: every `st:` domain and range class is declared | `domainsRangesDeclared`, `vocab_undeclared_domain` | full | Fails (Observation 27). |
| vocab | Integrity: reserved trees respect the range of `st:expectsType` | `reservedTreesRespectRange`, `vocab_expectsType_range` | full | Fails (Observation 26). |
| vocab | Reserved trees `st:ResourceTree`, `st:ContainerTree`, `st:NonRDFResourceTree` | `reservedTrees`, `Env.tree?` | full | |
| vocab | Terms used in the text but absent from the vocabulary (`st:TargetShapeTree`, `st:FocusNode`) | `StTerm`, `vocab_link_relations_missing` | full | |
| - | HTTP (methods, `Link` headers, responses) | `Request`, `Response`, `Link`, `Net` | parameter | Headers as data. Status codes are abstract. |
| - | RDF syntaxes (Turtle in all examples) | graphs given already parsed | parameter | The examples are transcribed by hand. |
| - | URI parsing: resource names, parents, fragments, minting new URIs and assignment IRIs | `Env.nameOf`, `Env.parentOf`, `Env.mintChild`, `Env.freshAssignmentId`, `PathEnv.docOf` | parameter | `Env.WF` states freshness and the manager URI round trip. |
| - | Dereferencing shape-tree IRIs and the server's manager location | `Env.trees`, `Env.managerUriOf`, `Env.primaryOf` | parameter | |
| - | LDP and Solid as hosting protocols | - | informative | Only referenced as hosting protocols; no requirement of its own. LDP has its own translation (`Ldp`). |
| - | Bibliography, copyright | - | informative | Bibliography and copyright; no requirement. |
| 1, 2, 5 | Informative notes (efficiency of providing `TST`/`FN`, "for completeness") | - | informative | No formal content. |

## Validation

- `project-tree.ttl` (sections 2 figures): `projectTree_conforms` (all eight trees satisfy `<#ShapeTreeShape>`), `projectTree_parse` (extraction gives exactly the trees the snippet states), `projectTree_wf`.
- Schema behaviour on small graphs: `schema_rejects_contains_on_resource`, `schema_rejects_extra_type`, `schema_rejects_two_vias`, `localOrExternal_any_iri`.
- Physical-hierarchy figure: `plant_succeeds`, `plant_matches_figure` (all ten rows), `plant_roots`, `plant_consistent`, `planted_links`, `planted_discover`.
- Virtual-hierarchy figure: `virtual_matches_figure` (all ten rows), `virtual_issue_type`.
- Manager snippets (3.2): `managerMultiple_parse`, `managerSingle_parse`, `managers_wf`, `managers_fail_schema`, `managers_typed_conform`, `managers_roundtrip`, `managerSingle_shape_suspicious`.
- Navigation table (3.2): `managers_match_table` (the two rows covered by the snippets, all columns).
- 5.1 HTTP examples: `discover_example_managed`, `discover_example_404`, `discover_example_uris_differ`.
- 5.2 PUT example: `plant_client_example`. 5.3 DELETE example and the other client branches: `unplant_client_delete`, `unplant_client_put`, `unplant_client_fails`. 5.4: `create_client_links`.
- Server sides on the planted hierarchy: `create_task`, `create_task_untargeted`, `create_rejected`, `create_binary_rejected`, `create_passthrough`, `update_accepted`, `update_rejected`, `delete_removes_manager`, `unplant_all`.
- Literal readings: `assign_literal_diverges`, `plant_literal_rejected`, `selfRoot_breaks_unplant`, `validateContained_literal_differs`.
- Vocabulary: `vocab_undeclared_domain`, `vocab_expectsType_range`, `vocab_link_relations_missing`.
- Descriptions (the document has no example; constructed): `description_conforms`, `description_langString_fails`, `description_two_narrower_fails`.
- General proofs: `validateResource_valid_type`, `validateResource_valid_label`, `validateResource_valid_shape`, `firstValid_mem`, `validateContained_matching_mem`, `discover_notFound`, `discover_valid`, `discover_noLink`, `deleteServer_removes_manager`, `updateServer_validated`, `respondRead_managedBy`, `handle_advertises_managedBy`, `handle_advertises_manages`, `Env.WF.primary_all`, `plantServer_eq_unplantServer`, `virtualAssign_head`, `ResourceType.ofIri_iri`, `linkTarget?_mem`.
- There is no official test suite. The reference implementations (shapetrees-java and others) were not used.

## Stated claims not proved

- Section 1: the operations ensure "shape tree consistency" when a server-side agent supports them. This is checked only on the runs above (`plant_consistent`, `create_task`), not proved in general. A general preservation theorem for Create, Update and Plant was not attempted.
- Section 1.1: "if shape tree support is later added to the server, the client's execution of shape tree operations does not change". This holds by construction (clients see only `Net`); there is no separate theorem.
- 5.2 description: the depth-first traversal validates and assigns "as it works its way back up". The repaired 6.1 is written that way, but no theorem states the order.
- That the literal recursion of 6.1 never terminates for every non-empty container and every fuel: shown only for fuels 12 and 40 on the example (`assign_literal_diverges`).
- 5.4 note: providing `TST` and `FN` makes server processing "more efficient": a complexity claim, not formalised.

## Observations

1. "Return a failing validation result if `ST st:expectedType` is set and is not the resource type of `R`" (6.4 step 1). No property `st:expectedType` exists; the vocabulary and section 2 use `st:expectsType`, which the schema makes mandatory, so "is set" is always true. Choice: read as `st:expectsType`. Rating: possible defect in normative text.
2. "If `TST st:contains` is empty, return a true validation result" (6.3 step 1). `TST` is the optional target tree. Read literally, a request naming a target tree that contains nothing, such as `st:NonRDFResourceTree`, is accepted into any managed container, without step 2 checking that the tree is allowed (`validateContained_literal_differs`). Choice: read as `ST`; the literal version is kept. Rating: possible defect in normative text.
3. "If `TST` is not provided then for each shape tree `CST` linked via `ST st:contains`: Call Validate Resource" (6.3 step 4). The text says neither how the several results become the one output "Matching shape tree in `ST st:contains`", nor what happens when several trees match. Choice: the first positive result in document order. Rating: narrow (ambiguity).
4. "For each contained resource `CR` in `CONTAINED`, starting with containers: Call Assign Shape Tree to Resource with inputs: `RTMR`, `RTASN`, `RASN`, `R`, `NULL`" (6.1). The call passes `R`, not `CR`, so the recursion revisits `R` forever and never reaches the contained resources (`assign_literal_diverges`, `plant_literal_rejected`). Choice: pass `CR`. Rating: possible defect in normative text.
5. "Let `st:hasRootAssignment` be `RASN`" (6.1, properties of the new assignment). This makes every assignment its own root. It contradicts 3.2 ("any subsequent assignment applied within that managed hierarchy reference it via `st:hasRootAssignment`"), the navigation table and `manager-single.ttl`. 6.2 finds assignments by `RTASN`, so a later Unplant leaves every descendant managed (`selfRoot_breaks_unplant`: 9 managers remain). Choice: `RTASN`. Rating: possible defect in normative text.
6. "If not `ATPLANTROOT` and `AVR` was not provided: Call Validate Contained Resource with inputs: `PASN st:assigns`, `R`, `RST`, `RFN`" (6.1). In this branch `RST` and `RFN` have not been set (they are set only when `AVR` is provided or at the plant root). Choice: `NULL`, `NULL`. Rating: possible defect in normative text (minor).
7. "If `AVR` was not provided call Validate Resource with inputs: `RST`, `R`, `NULL`" (6.1, at the plant root). The focus node the client put into the root assignment (5.2 client "Let `ASN st:focusNode` be `FN`") is ignored, and the validator has to find the focus node on its own. Choice: use the assignment's focus node (`Reading.rootFocusFromAssignment`). Rating: narrow (ambiguity).
8. "Let `RASN` be a new shape tree assignment created for `R`" (6.1). At the plant root, the root assignment `ASN` is already in the updated manager the client sent (5.2 server step 8 passes it as `RTASN`). A new one would duplicate it. Choice: at the root, `RASN` is `ASN` with its IRI kept. Rating: narrow (ambiguity).
9. "`RTMR`: The root shape tree manager of the planted hierarchy" (6.1 inputs). No step uses it. 5.2 passes `UMR` and 5.4 passes `NULL`. Choice: dropped. Rating: narrow.
10. "If `TST st:contains` is empty, return a true validation result" together with 6.1 "Let `RST` be the matching shape tree provided in the validation result". When the parent's tree contains nothing (e.g. `st:ContainerTree`, or `<#VirtualIssueTree>`, which is a container with no `st:contains`), the result names no matching tree, and the recursion of 6.1 has no `RST` for the children. Choice: the members of such a container stay unmanaged, as 5.4 step 5 does for creation. Rating: narrow (ambiguity).
11. "An HTTP `Link` header with the relation of `https://w3id.org/shapetrees#TargetShapeTree` if `SHAPETREEURI` is provided" (5.4 client). The inputs are named `TST` and `FN`; `SHAPETREEURI` and `FNURI` are not defined. Other editorial slips: "target resurce" (5.4 server inputs), and 5.6 server input "from the previous sequence" links to the 5.5 client. Choice: read as `TST`, `FN`. Rating: narrow (editorial).
12. 5.1 example: the HEAD response says `Link: <https://storage.example/meta/c560224b>; rel="https://w3id.org/shapetrees#managedBy"`, but step 4 then sends `GET https://storage.example/data/projects/.shapetree` (`discover_example_uris_differ`). Choice: the example network links the URI that step 4 retrieves. Rating: narrow (example).
13. "If `MANAGERURI` contains a valid shape tree manager, the resource at `RESOURCEURI` MUST be considered a managed resource" (5.1, the second step numbered 5). "Valid" is not defined, and the case of a manager resource that exists but is not valid is not covered. Choice: valid = extractable and well-formed by the prose of 3.1 and 3.2, not ShEx conformance (which the document's own examples fail, Observation 19). An invalid manager gives the separate result `invalid`. Rating: narrow (ambiguity).
14. "This operation will fail immediately if the shape tree to unplant is not the root shape tree assignment" (5.3 description). Neither the client steps nor the server steps of 5.3 contain this check. Choice: the server rejects removal of a non-root assignment. Rating: narrow.
15. "The server MUST advertise the URI of the shape tree manager for a given resource" (3.1), with 5.2 client step 1 "Let `MANAGERURI` be the URI of the Shape Tree Manager associated with `TR`". Planting on a resource that is not yet managed needs a manager URI before any manager exists. That works only if the `managedBy` link is advertised for unmanaged resources too, which 5.1 step 5 (404 on the manager) also presupposes. Choice: the link is advertised for every resource; the requirement is checked on GET and HEAD. Rating: narrow (ambiguity).
16. The server sequences of 5.2 and 5.3 are the same procedure: both compute `ADDED` and `REMOVED`, unplant the removed assignments and plant the added ones (`plantServer_eq_unplantServer`). Choice: one function. Rating: none.
17. "Let `CASN` be the shape tree assignment whose shape tree `CASNST` manages the allowed members of `PC` via `CASNST st:contains`" (5.4 server step 5). A container can carry several assignments (3.2), and more than one of their trees may have `st:contains`. Choice: the first such assignment. Rating: narrow (ambiguity).
18. "An { `ST` `st:shape` `SH` } triple indicates that managed resource `R` has at most one node which conforms to shape `SH`" (2). Read literally, a resource with no conforming node satisfies "at most one", yet 6.4 step 3 fails such a resource. Choice: without a focus node, exactly one conforming node is required, and it becomes the focus node. Rating: narrow (ambiguity).
19. `<#AssignmentShape> { a [st:Assignment] ; ... }` (3.3 schema), while the assignments in `manager-multiple.ttl`, `manager-single.ttl` and the 5.1 and 5.2 examples carry no `a st:Assignment`. The document's own managers therefore fail `<#ManagerShape>` (`managers_fail_schema`); with the type added they conform (`managers_typed_conform`). Choice: extraction does not require the type. Rating: narrow (example vs schema).
20. `manager-single.ttl`: `st:assigns ex:TaskTree ; ... st:shape ex:ProjectCollectionShape`. 3.2 requires the shape "equivalent to `st:shape` in the corresponding shape tree". The same shape is used for `ex:ProjectCollectionTree` in `manager-multiple.ttl`, and the task tree of `project-tree.ttl` has `ex:TaskShape` (`managerSingle_shape_suspicious`). Choice: none needed (the navigation trees are not defined). Rating: narrow (example).
21. "If `TST` has an `st:shape`: Let `ASN st:shape` be the object value of `TST st:shape`; Let `ASN st:focusNode` be `FN`" (5.2 client), with `FN` OPTIONAL. Without `FN` the assignment has a shape but no focus node, which the schema group `( st:focusNode IRI ; st:shape IRI ) ?` forbids. Choice: transcribed as written; the server fills in the focus node found by validation. Rating: narrow (schema vs algorithm).
22. `<#LocalOrExternalShape> @<#ShapeTreeShape> OR ((@<#ReservedShapeTree> OR IRI) AND {})` (2.1). Every IRI satisfies the second disjunct, so a contained tree named by an IRI is never checked against `<#ShapeTreeShape>`, and `@<#ReservedShapeTree>` adds nothing (`localOrExternal_any_iri`). Choice: transcribed as written. Rating: narrow (schema).
23. The figure "ShEx Schema for a Shape Tree" includes the schema with `show: 7-28`, but `<#ReferenceShape>` is on lines 30-35 and is shown in no figure, so the rendered document never displays the shape of a reference. Choice: translated from the schema file. Rating: narrow (presentation).
24. `skos:prefLabel xsd:string` in `<#DescriptionShape>`, while a description set declares its language with `st:usesLanguage`. Language-tagged labels (`rdf:langString`), the usual form, fail the shape (`description_langString_fails`). Choice: transcribed as written. Rating: narrow (schema).
25. `skos:narrower IRI ? ; skos:broader IRI?` (description schema), while 7.1 calls these "a poly-hierarchy link". At most one narrower and one broader link are allowed, which rules out poly-hierarchies (`description_two_narrower_fails`). Choice: transcribed as written. Rating: narrow (schema).
26. `st:expectsType rdfs:range [ owl:oneOf ( :Container :Resource ) ]` (vocabulary), while the same file declares `:NonRDFResourceTree :expectsType :NonRDFResource`, and section 2 allows three values (`vocab_expectsType_range`). Choice: section 2's three values. Rating: narrow (ontology file).
27. Other vocabulary slips:
    - `st:usesLanguage rdfs:domain :ShapeTreeDecoratorIndex`, a class declared nowhere (`vocab_undeclared_domain`);
    - `st:manages rdfs:domain :Manager` and `st:shape rdfs:domain :ShapeTree`, though both are used on assignments (3.2);
    - `st:referencesShapeTree` and `st:viaPredicate` declared `owl:DatatypeProperty` although their values are IRIs;
    - the `Link` relations `st:TargetShapeTree` and `st:FocusNode` of 5.4 are not declared (`vocab_link_relations_missing`).
    Choice: data kept as written; the text governs. Rating: narrow (ontology file).
28. `<#VirtualIssueTree> st:expectsType st:Container` (`project-tree.ttl`), while the other virtual trees use `st:Resource` and the figure writes the issues without a trailing slash, like the other non-container resources of that figure. With the issues as plain resources, exactly the two issues fail validation (`virtual_issue_type`). Choice: transcribed as written. Rating: narrow (example).
29. Example inconsistencies:
    - `project-tree.ttl` binds `ex:` to `http://www.example.com/ns/ex#`, while the manager snippets and the 5.x examples use `http://www.example/ns/ex#`;
    - the navigation table names trees (`ex:DataTree`, `ex:AttachmentTree`, `ex:DataCollectionTree`, `ex:ProjectCollectionTree`) that are defined nowhere, and its attachments use `ex:AttachmentTree` where the physical-hierarchy figure uses `st:NonRDFResourceTree`.
    Choice: each example keeps its own prefix. Rating: narrow (example).
30. "An RDF resource containing one or more shape trees can be OPTIONALLY linked to a shape tree description set" (7.2). No property is named; the vocabulary has `st:describedBy` and the snippet uses `<> st:describedBy ...`. Choice: `st:describedBy`. Rating: narrow (ambiguity).
31. "A Managed Container MAY be an Instance Root or hierarchically nested within the resource hierarchy" (8). "Instance Root" is defined nowhere in the document. Choice: not modelled beyond "managed container". Rating: narrow (editorial).
32. "Let `RASN` be the shape tree assignment to remove for `R` where `RTASN` is equivalent to `RASN st:hasRootAssignment`" (6.2). The text does not say what happens when there is no such assignment, for example a member that was planted separately inside the hierarchy (3.2 allows this). Choice: such a resource and its subtree are left alone. Rating: narrow (ambiguity).
33. "Return failure if `MANAGER` has zero or more than one shape tree assignments where `st:assigns` is `TST`" (5.3 client). Two root assignments of the same tree on one resource therefore cannot be unplanted by this client operation; the server-side operation can remove them. Choice: transcribed as written. Rating: narrow.
