# The W3C PROV family (PROV-DM, PROV-CONSTRAINTS, PROV-O): Lean translation coverage

## Documents

* PROV-DM: The PROV Data Model, W3C Recommendation 30 April 2013, `http://www.w3.org/TR/2013/REC-prov-dm-20130430/`, saved as `$DATA/semweb-audit-scratch/full/prov/src/prov-dm.html` (text extraction `txt/prov-dm.txt`).
* Constraints of the PROV Data Model (PROV-CONSTRAINTS), W3C Recommendation 30 April 2013, `http://www.w3.org/TR/2013/REC-prov-constraints-20130430/`, saved as `src/prov-constraints.html` (`txt/prov-constraints.txt`).
* PROV-O: The PROV Ontology, W3C Recommendation 30 April 2013, `http://www.w3.org/TR/2013/REC-prov-o-20130430/`, saved as `src/prov-o.html` (`txt/prov-o.txt`).
* The OWL file `https://www.w3.org/ns/prov-o` fetched as Turtle (`src/prov-o.ttl`, versionIRI `prov-o-20130430`; 1146 triples after parsing with `scripts/ttl.py`, `out/triples.json`).
* PROV errata page `https://www.w3.org/2011/prov/errata.html` (`src/prov-errata.html`); all downloads 2026-12-10.
* Lean: `Owl2Verify/SemWeb/Full/Prov.lean` and the parts `Owl2Verify/SemWeb/Full/Prov/{Dm,ConstraintsBasic,ConstraintsRules,Normalise,ConstraintsExamples,Ontology,Mapping}.lean`. Earlier fragment: `Owl2Verify/SemWeb/Vocabularies.lean`, report `audit/semweb/vocabularies.md` (findings VOC-1, VOC-2).

## Summary

* Inventory: 210 items. Full: 192; simplified: 9; parameter: 4; omitted: 5 (omitted items are informative overviews, prose, and free-text annotations).
* Lean: 4722 lines in 8 files, 74 theorems and 1 example, all closed by `decide` or short proofs. The rules of PROV-CONSTRAINTS are data (26 inference clauses, 2 key and 6 uniqueness constraints, 29 ordering clauses, 19 typing clauses, 109 impossibility clauses); the ontology is data generated from the Turtle file (106 declarations, 189 logical axioms, 357 structural annotations, 81 labels).
* The three most important limits: (1) the normaliser applies rules in one fixed order with fuel; that it terminates (Appendix A) and that its result is the normal form of the document is not proved, only that whatever it returns as `ok` is normal; and the document's claim that normal forms are unique up to isomorphism is false (VOC-1 reproduced on the full rule set). (2) Values and times are compared syntactically: the lexical and value spaces of the xsd datatypes are parameters, and co-reference of qualified names (namespace expansion) is a parameter of the bridge from PROV-DM to the constraint instances. (3) The PROV-O semantics is checked only on finite example graphs (saturation and a model check); no general theorem relates PROV-CONSTRAINTS validity to PROV-O consistency, and the PROV-DM to PROV-O mapping is assembled from tables rather than stated by the documents as one function.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| PROV-DM §2.1 Table 2 | Mapping of core concepts to types and relations | — | omitted | informative overview; the same content is normative in §5 |
| PROV-DM §2.3 Table 3 | Six components; "only the first three contain core structures" | `Dm.Component`, `Dm.Concept.component`, `Dm.core_only_in_first_three` | full | |
| PROV-DM §3 | PROV-N notation used for examples | `Dm.Examples` | simplified | examples written as Lean terms, no PROV-N parser |
| PROV-DM §5 Table 4 | Relations at a glance (subject, object, R/T/L letters) | `Dm.table4`, `Dm.table4_agrees_table8`, `Dm.table4_T_agrees` | full | wasInfluencedBy row has no letters |
| PROV-DM §5 Table 5 | Secondary optional elements of relations | the `Option` fields of the relation structures | simplified | not transcribed as a table; each optional element is an optional field |
| PROV-DM §5 Table 6 | Index of all types and relations, components, core marking | `Dm.Concept`, `Dm.Concept.component`, `Dm.Concept.isCore` | full | 28 concepts |
| PROV-DM §5.1.1 | Entity (id, attributes) | `Dm.Entity`, `Dm.Statement.entity` | full | |
| PROV-DM §5.1.2 | Activity (id, startTime, endTime, attributes) | `Dm.Activity` | full | |
| PROV-DM §5.1.3 | Generation (id, entity, activity, time, attributes) | `Dm.Generation` | full | |
| PROV-DM §5.1.4 | Usage | `Dm.Usage` | full | |
| PROV-DM §5.1.5 | Communication | `Dm.Communication` | full | |
| PROV-DM §5.1.6 | Start (trigger, starter) | `Dm.Start` | full | |
| PROV-DM §5.1.7 | End (trigger, ender) | `Dm.End` | full | |
| PROV-DM §5.1.8 | Invalidation | `Dm.Invalidation` | full | |
| PROV-DM §5.2.1 | Derivation (activity, generation, usage) | `Dm.Derivation` | full | |
| PROV-DM §5.2.2 | Revision (derivation with prov:type='prov:Revision') | `Dm.PredefinedType.revision`, `Dm.Statement.hasType` | full | |
| PROV-DM §5.2.3 | Quotation | `Dm.PredefinedType.quotation` | full | |
| PROV-DM §5.2.4 | Primary Source | `Dm.PredefinedType.primarySource` | full | |
| PROV-DM §5.3.1 | Agent; Person, Organization, SoftwareAgent | `Dm.Agent`, `Dm.PredefinedType` | full | |
| PROV-DM §5.3.2 | Attribution | `Dm.Attribution` | full | |
| PROV-DM §5.3.3 | Association (agent, plan); Plan | `Dm.Association`, `Dm.PredefinedType.plan` | full | |
| PROV-DM §5.3.4 | Delegation | `Dm.Delegation` | full | |
| PROV-DM §5.3.5 | Influence; Table 7 relations-to-influence mapping | `Dm.Influence`, `Dm.Statement.toInfluence`, `Dm.not_influences` | full | |
| PROV-DM §5.4.1 | Bundle constructor; document = descriptions plus bundles, bundle ids distinct | `Dm.BundleConstructor`, `Dm.Document`, `Dm.Document.wf`, `Dm.Statement.isBundleDescription` | full | |
| PROV-DM §5.4.2 | Bundle type | `Dm.PredefinedType.bundle` | full | |
| PROV-DM §5.5.1 | Specialization | `Dm.Specialization` | full | |
| PROV-DM §5.5.2 | Alternate | `Dm.Alternate` | full | |
| PROV-DM §5.6.1 | Collection, EmptyCollection | `Dm.PredefinedType` | full | |
| PROV-DM §5.6.2 | Membership | `Dm.Membership` | full | |
| PROV-DM §5.7.1 | Identifier; sameness of descriptions with the same identifier | `Dm.Identifier`, `Dm.Entity.sameAs` and siblings | full | |
| PROV-DM §5.7.2 | Attributes: at least one element present, pairs, value at most once | `Dm.Statement.wf` and its parts | full | "at least one" read as non-empty attribute list counts; see Observations |
| PROV-DM §5.7.2.1-5 | prov:label, location, role, type, value; Table 8 "Allowed In" | `Dm.ReservedAttribute`, `Dm.allowedIn`, `Dm.Statement.reservedAttrsAllowed`, `Dm.Statement.labelsAreStrings` | full | |
| PROV-DM §5.7.2.4 Table 9 | Predefined types and their core concept | `Dm.PredefinedType`, `Dm.Statement.typesMatchCore` | full | |
| PROV-DM §5.7.3 | Value: constant with datatype; xsd datatypes, prov:QUALIFIED_NAME | `Dm.Value` | parameter | lexical spaces and value spaces of the datatypes are not modelled; values compared as (lexical, datatype, lang) |
| PROV-DM §5.7.3 | Time: xsd:dateTime | `Dm.Time`, `Dm.TimeLexicalOk` | parameter | lexical check is a parameter of `Statement.timesOk` |
| PROV-DM §5.7.4 | Namespace declaration, default namespace, prov namespace | `Dm.Namespaces`, `Dm.Namespaces.lookup`, `Dm.QualifiedName.toIRI` | full | |
| PROV-DM §5.7.5 | Qualified name (prefix, local part), resolution to IRI | `Dm.QualifiedName`, `Dm.QualifiedName.resolves` | simplified | PROV-N lexical rules for local parts not checked |
| PROV-DM §6 | Extensibility points (subtypes via prov:type, application attributes, namespaces) | open `Dm.Attrs`, `Dm.Value.qname` | full | |
| PROV-DM §7 | Creating valid provenance (pointer to PROV-CONSTRAINTS) | — | omitted | no content of its own |
| PROV-DM App. A Table 10 | Cross-references to PROV-O and PROV-N | `Dm.table10`, `Dm.table10_complete`, `Ontology.dm_table10_names_declared` | full | |
| PROV-CONSTRAINTS §2.3 Table 1 | Summary of typing constraints | `Constraints.table1`, `Constraints.table1_agrees_typing50` | full | informative table, checked against Constraint 50 |
| PROV-CONSTRAINTS §2.5 Table 2 | Summary of inferences and constraints per type/relation | — | omitted | informative index |
| PROV-CONSTRAINTS §4 | Terms, constants, placeholders, existential variables; statements; instances | `Constraints.Term`, `Constraints.Stmt`, `Constraints.Instance` | full | |
| PROV-CONSTRAINTS §4 | Substitution, satisfaction of a formula | `Constraints.Subst`, `Constraints.SatisfiedBy` | full | |
| PROV-CONSTRAINTS §4 | Unification and merging | `Constraints.unify`, `Constraints.unify_sound`, `Constraints.keyStep` | full | unifier soundness proved; most-generality not proved |
| PROV-CONSTRAINTS §4 | Isomorphism of instances (renaming existential variables) | `Constraints.isoB`, `Constraints.Isomorphic` | full | search over injective renamings |
| PROV-CONSTRAINTS §4 | Rule forms: inference, uniqueness, key, ordering, typing, impossibility | `Constraints.Inference` … `Constraints.Impossibility` | full | |
| PROV-CONSTRAINTS §5.1 Def. 1 | Optional identifiers (fresh existential) | `Constraints.expandStmt` | full | |
| PROV-CONSTRAINTS §5.1 Def. 2 | Optional attributes (empty list) | `Constraints.expandStmt` | full | |
| PROV-CONSTRAINTS §5.1 Def. 3 | Short forms (missing trailing parameters) | `Constraints.padArgs`, `Constraints.padArgs_shortForm` | full | also pads PROV-N forms shorter than Def. 3 allows; see Observations |
| PROV-CONSTRAINTS §5.1 Def. 4, Table 3 | Expandable parameters ("-" becomes existential) vs non-expandable | `Constraints.expandablePositions`, `Constraints.expandAt` | full | |
| PROV-CONSTRAINTS §5.2 Inf. 5 | communication-generation-use | `Constraints.inf5` | full | |
| PROV-CONSTRAINTS §5.2 Inf. 6 | generation-use-communication | `Constraints.inf6` | full | |
| PROV-CONSTRAINTS §5.2 Inf. 7 | entity-generation-invalidation | `Constraints.inf7` | full | conclusion `[]` read as "some attributes", see Observations |
| PROV-CONSTRAINTS §5.2 Inf. 8 | activity-start-end | `Constraints.inf8` | full | |
| PROV-CONSTRAINTS §5.2 Inf. 9 | wasStartedBy | `Constraints.inf9` | full | |
| PROV-CONSTRAINTS §5.2 Inf. 10 | wasEndedBy | `Constraints.inf10` | full | |
| PROV-CONSTRAINTS §5.3 Inf. 11 | derivation-generation-use | `Constraints.inf11` | full | |
| PROV-CONSTRAINTS §5.3 Inf. 12 | revision-is-alternate | `Constraints.inf12` | full | prov:type read as "contains" |
| PROV-CONSTRAINTS §5.4 Inf. 13 | attribution-inference | `Constraints.inf13` | full | |
| PROV-CONSTRAINTS §5.4 Inf. 14 | delegation-inference | `Constraints.inf14` | full | |
| PROV-CONSTRAINTS §5.4 Inf. 15 | influence-inference (ten clauses) | `Constraints.inf15` | full | |
| PROV-CONSTRAINTS §5.5 Inf. 16 | alternate-reflexive | `Constraints.inf16` | full | `entity(e)` read as any attributes |
| PROV-CONSTRAINTS §5.5 Inf. 17 | alternate-transitive | `Constraints.inf17` | full | |
| PROV-CONSTRAINTS §5.5 Inf. 18 | alternate-symmetric | `Constraints.inf18` | full | |
| PROV-CONSTRAINTS §5.5 Inf. 19 | specialization-transitive | `Constraints.inf19` | full | |
| PROV-CONSTRAINTS §5.5 Inf. 20 | specialization-alternate | `Constraints.inf20` | full | |
| PROV-CONSTRAINTS §5.5 Inf. 21 | specialization-attributes | `Constraints.inf21` | full | |
| PROV-CONSTRAINTS §6.1 Con. 22 | key-object (entity, activity, agent) | `Constraints.key22` | full | |
| PROV-CONSTRAINTS §6.1 Con. 23 | key-properties (all relations with identifiers) | `Constraints.key23` | full | |
| PROV-CONSTRAINTS §6.1 Con. 24 | unique-generation | `Constraints.uc24` | full | |
| PROV-CONSTRAINTS §6.1 Con. 25 | unique-invalidation | `Constraints.uc25` | full | |
| PROV-CONSTRAINTS §6.1 Con. 26 | unique-wasStartedBy | `Constraints.uc26` | full | |
| PROV-CONSTRAINTS §6.1 Con. 27 | unique-wasEndedBy | `Constraints.uc27` | full | |
| PROV-CONSTRAINTS §6.1 Con. 28 | unique-startTime | `Constraints.uc28` | full | repeated `_attrs` treated as distinct |
| PROV-CONSTRAINTS §6.1 Con. 29 | unique-endTime | `Constraints.uc29` | full | |
| PROV-CONSTRAINTS §6.2.1 Con. 30 | start-precedes-end | `Constraints.oc30` | full | |
| PROV-CONSTRAINTS §6.2.1 Con. 31 | start-start-ordering | `Constraints.oc31` | full | |
| PROV-CONSTRAINTS §6.2.1 Con. 32 | end-end-ordering | `Constraints.oc32` | full | |
| PROV-CONSTRAINTS §6.2.1 Con. 33 | usage-within-activity | `Constraints.oc33` | full | |
| PROV-CONSTRAINTS §6.2.1 Con. 34 | generation-within-activity | `Constraints.oc34` | full | |
| PROV-CONSTRAINTS §6.2.1 Con. 35 | wasInformedBy-ordering | `Constraints.oc35` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 36 | generation-precedes-invalidation | `Constraints.oc36` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 37 | generation-precedes-usage | `Constraints.oc37` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 38 | usage-precedes-invalidation | `Constraints.oc38` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 39 | generation-generation-ordering | `Constraints.oc39` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 40 | invalidation-invalidation-ordering | `Constraints.oc40` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 41 | derivation-usage-generation-ordering | `Constraints.oc41` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 42 | derivation-generation-generation-ordering | `Constraints.oc42` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 43 | wasStartedBy-ordering | `Constraints.oc43` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 44 | wasEndedBy-ordering | `Constraints.oc44` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 45 | specialization-generation-ordering | `Constraints.oc45` | full | |
| PROV-CONSTRAINTS §6.2.2 Con. 46 | specialization-invalidation-ordering | `Constraints.oc46` | full | |
| PROV-CONSTRAINTS §6.2.3 Con. 47 | wasAssociatedWith-ordering | `Constraints.oc47` | full | |
| PROV-CONSTRAINTS §6.2.3 Con. 48 | wasAttributedTo-ordering | `Constraints.oc48` | full | |
| PROV-CONSTRAINTS §6.2.3 Con. 49 | actedOnBehalfOf-ordering | `Constraints.oc49` | full | |
| PROV-CONSTRAINTS §6.3 Con. 50 | typing (19 clauses) | `Constraints.typing50` | full | EmptyCollection read as "contains" |
| PROV-CONSTRAINTS §6.4 Con. 51 | impossible-unspecified-derivation-generation-use | `Constraints.ic51` | full | |
| PROV-CONSTRAINTS §6.4 Con. 52 | impossible-specialization-reflexive | `Constraints.ic52` | full | |
| PROV-CONSTRAINTS §6.4 Con. 53 | impossible-property-overlap (72 clauses) | `Constraints.ic53` | full | |
| PROV-CONSTRAINTS §6.4 Con. 54 | impossible-object-property-overlap (33 clauses) | `Constraints.ic54` | full | |
| PROV-CONSTRAINTS §6.4 Con. 55 | entity-activity-disjoint | `Constraints.ic55` | full | |
| PROV-CONSTRAINTS §6.4 Con. 56 | membership-empty-collection | `Constraints.ic56` | full | |
| PROV-CONSTRAINTS §7.1 | Normal form: apply definitions, inferences, uniqueness and key constraints until none applies | `Constraints.normalise`, `Constraints.normaliseRounds_normal` | simplified | executable with fuel; one fixed application order; the result is proved normal when `ok` is returned |
| PROV-CONSTRAINTS §7.1 | Validity: normal form exists, ordering graph has no strict cycle, typing and impossibility constraints hold | `Constraints.validate`, `Constraints.Valid`, `Constraints.Invalid` | full | relative to the normaliser above, with fuel |
| PROV-CONSTRAINTS §7.1 | Equivalence of instances (isomorphic normal forms; all invalid instances equivalent to each other or not, implementation choice) | `Constraints.equivalentB`, `Constraints.Equivalent` | parameter | the invalid-invalid case is the parameter `eqInvalid`, as the document leaves it open |
| PROV-CONSTRAINTS §7.2 | Bundles and documents: validity of each bundle and the toplevel; equivalence of documents bundle by bundle | `Constraints.PDocument`, `Constraints.validDocB`, `Constraints.equivalentDocB`, `Constraints.DocEquivalent` | simplified | executable check matches bundles greedily; the Prop version uses permutations |
| PROV-CONSTRAINTS §7 (bridge) | Reading PROV-DM descriptions as constraint statements | `Constraints.Bridge.toSurface`, `Constraints.Bridge.toPDocument` | parameter | co-reference of qualified names (`canon`) is a parameter |
| PROV-CONSTRAINTS §8 | Glossary: reflexive, symmetric, (strict) partial order, (strict) preorder, … | `Constraints.Examples.Glossary` | full | strict preorder ⇔ strict partial order proved |
| PROV-CONSTRAINTS App. A | Termination of normalisation via weak acyclicity | `Constraints.weaklyAcyclicB`, `Constraints.Examples.inferences_weakly_acyclic` | simplified | weak acyclicity of the inferences checked by `decide`; the termination theorem itself is not proved |
| PROV-O §1.3 Table 1 | Prefixes and namespaces | `Dm.provNamespaceIRI`, `Ontology.Name` | simplified | names abbreviated as strings (`owl:Thing`, `xsd:dateTime`) |
| PROV-O §2 | Three category lists (starting point, expanded, qualified) | `Ontology.section2StartingPoint` (and siblings), `Ontology.section2_lists_agree_with_file`, `Ontology.plan_two_categories` | full | |
| PROV-O §3.3 Table 2 | Qualification of starting-point properties (7 rows) | `Ontology.table2`, `Ontology.tables23_agree_with_file` | full | |
| PROV-O §3.3 Table 3 | Qualification of expanded properties (7 rows) | `Ontology.table3`, `Ontology.table3_influence_row` | full | the wasInfluencedBy row has no property chain in the file |
| PROV-O §3.3 | "All influence classes … are extensions of prov:Influence and either EntityInfluence, ActivityInfluence, or AgentInfluence" | `Ontology.qualified_classes_extend_kind` | full | |
| PROV-O §3.3 Example 7 | Qualified generation entails the unqualified one (property chain) | `Ontology.example7_chain_and_model` | full | |
| PROV-O OWL file | Logical axioms: subClassOf, disjointWith, subPropertyOf, domain, range, inverseOf, propertyChainAxiom (189) | `Ontology.axioms`, `Ontology.Axiom.Sat`, `Ontology.Model` | full | generated from the Turtle file by script |
| PROV-O OWL file | owl:maxCardinality 0 restriction (ActivityInfluence on hadActivity) | `Ontology.CE.maxCard` | full | |
| PROV-O OWL file | Reified axiom annotations (owl:Axiom, 8) | `Ontology.annotatedAxioms` | full | |
| PROV-O OWL file | Structural annotations prov:category, component, inverse, qualifiedForm, unqualifiedForm, sharesDefinitionWith, order, todo, dm, n, constraints, aq (357 assertions) | `Ontology.annotations` | full | |
| PROV-O OWL file | rdfs:label (81) | `Ontology.labels` | full | |
| PROV-O OWL file | Text annotations: rdfs:comment, prov:definition, prov:editorsDefinition, prov:editorialNote, rdfs:isDefinedBy, rdfs:seeAlso (244 assertions) | — | omitted | free text and links with no logical content |
| PROV-O §4 | Per-term prose definitions and examples (cross-reference) | — | omitted | prose; the logical content is in the file and covered above |
| PROV-O §4 Table 4 | Term index | `Ontology.P.all` | full | |
| PROV-O OWL semantics | OWL 2 Direct Semantics of the constructs used | `Ontology.Interp`, `Ontology.CE.sem`, `Ontology.Axiom.Sat` | simplified | datatypes (xsd:dateTime) treated as classes of the domain; datatype map delegated |
| PROV-O App. A Table 5 | Axioms outside OWL 2 RL (five listed) | `Ontology.appendixATable5`, `Ontology.union_axioms_six` | full | the file has six |
| PROV-O App. A Table 6 | Intersecting RL-compatible domains for hadActivity, hadRole | `Ontology.appendixA_table6` | full | |
| PROV-O App. B Table 5 | Names of inverses (44 rows) | `Ontology.appendixBInverses`, `Ontology.appendixB_inverse_names_agree`, `Ontology.appendixB_covers_annotated`, `Ontology.appendixB_domain_range_mismatches` | full | |
| PROV-O App. B | "it only defines two (prov:generated and prov:invalidated)" inverses | `Ontology.inverseOf_axioms` | full | the file has three |
| PROV-O ↔ PROV-DM | Mapping of PROV-DM descriptions to PROV-O triples through the qualification pattern | `Mapping.toTriples`, `Mapping.patterns_are_tables23`, `Mapping.fromTriples` | simplified | assembled from Tables 2, 3 and 10 and §4.3 term entries; bundles not mapped (PROV-O does not specify them); blank-node naming is a choice |
| PROV-O §3.1/§4.1 | prov:Activity | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:Agent | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:Entity | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:actedOnBehalfOf | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:endedAtTime | `Ontology.declarations`, `Ontology.axioms` | full | DatatypeProperty; 2 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:startedAtTime | `Ontology.declarations`, `Ontology.axioms` | full | DatatypeProperty; 2 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:used | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:wasAssociatedWith | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:wasAttributedTo | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:wasDerivedFrom | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:wasGeneratedBy | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.1/§4.1 | prov:wasInformedBy | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:Bundle | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:Collection | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:EmptyCollection | `Ontology.declarations`, `Ontology.axioms` | full | Class/NamedIndividual; 1 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:Location | `Ontology.declarations`, `Ontology.axioms` | full | Class; 0 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:Organization | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:Person | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:SoftwareAgent | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:alternateOf | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 2 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:atLocation | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 2 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:generated | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:generatedAtTime | `Ontology.declarations`, `Ontology.axioms` | full | DatatypeProperty; 2 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:hadMember | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:hadPrimarySource | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:influenced | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 1 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:invalidated | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:invalidatedAtTime | `Ontology.declarations`, `Ontology.axioms` | full | DatatypeProperty; 2 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:specializationOf | `Ontology.declarations`, `Ontology.axioms` | full | AnnotationProperty/ObjectProperty; 3 logical axioms with this subject; also declared AnnotationProperty (punning, see Observations) |
| PROV-O §3.2/§4.2 | prov:value | `Ontology.declarations`, `Ontology.axioms` | full | DatatypeProperty; 1 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:wasEndedBy | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:wasInvalidatedBy | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:wasQuotedFrom | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.2/§4.2 | prov:wasRevisionOf | `Ontology.declarations`, `Ontology.axioms` | full | AnnotationProperty/ObjectProperty; 4 logical axioms with this subject; also declared AnnotationProperty (punning, see Observations) |
| PROV-O §3.2/§4.2 | prov:wasStartedBy | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 4 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:ActivityInfluence | `Ontology.declarations`, `Ontology.axioms` | full | Class; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:AgentInfluence | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Association | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Attribution | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Communication | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Delegation | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Derivation | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:End | `Ontology.declarations`, `Ontology.axioms` | full | Class; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:EntityInfluence | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Generation | `Ontology.declarations`, `Ontology.axioms` | full | Class; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Influence | `Ontology.declarations`, `Ontology.axioms` | full | Class; 0 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:InstantaneousEvent | `Ontology.declarations`, `Ontology.axioms` | full | Class; 0 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Invalidation | `Ontology.declarations`, `Ontology.axioms` | full | Class; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Plan | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject; category both expanded and qualified |
| PROV-O §3.3/§4.3 | prov:PrimarySource | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Quotation | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Revision | `Ontology.declarations`, `Ontology.axioms` | full | Class; 1 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Role | `Ontology.declarations`, `Ontology.axioms` | full | Class; 0 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Start | `Ontology.declarations`, `Ontology.axioms` | full | Class; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:Usage | `Ontology.declarations`, `Ontology.axioms` | full | Class; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:activity | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:agent | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:atTime | `Ontology.declarations`, `Ontology.axioms` | full | DatatypeProperty; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:entity | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:hadActivity | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:hadGeneration | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:hadPlan | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:hadRole | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:hadUsage | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:influencer | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedAssociation | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedAttribution | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedCommunication | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedDelegation | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedDerivation | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedEnd | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedGeneration | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedInfluence | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 2 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedInvalidation | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedPrimarySource | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedQuotation | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedRevision | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedStart | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:qualifiedUsage | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 3 logical axioms with this subject |
| PROV-O §3.3/§4.3 | prov:wasInfluencedBy | `Ontology.declarations`, `Ontology.axioms` | full | ObjectProperty; 2 logical axioms with this subject |

## Validation

All of these are theorems checked by `decide` (a few with `decide +kernel`) and compile with zero errors.

* PROV-DM examples 17-50 (20 single descriptions: Examples 17-21, 23, 26, 27, 30, 31, 34, 36 with its plan, 37, 38, 43, 46, 48-50) are well-formed, have the expected types, and three malformed variants are rejected (`Dm.Examples.examples_wf`, `examples_types`, `wf_rejects`); Example 40 as a document with a bundle (`ex40_wf`, `ex40_bundle_descriptions`). Table 4 against Table 8, Table 6 against Table 10, Table 7 influences.
* PROV-CONSTRAINTS (in `Constraints.Examples`): unification cases of §4; Definitions 1-4 on the document's examples (`def1_def4_used`, `def2_def3_activity`, `def3_derivation_short`, `def4_derivation_with_activity`, `table3_association`); the §6.1 merging examples (generation of the Paris/Red example, activity merging) and a time conflict that makes the instance invalid; wasInformedBy is not transitive; one valid and one invalid instance for each kind of check: type disjointness (entity and activity), impossible specialization, unspecified derivation (Con. 51), member of an empty collection (Con. 56), derivation cycle (ordering), property overlap (Con. 53 and 54); equivalence of reordered and renamed instances; a document with bundles (validity and equivalence); the inferences are weakly acyclic and a non-terminating rule is not; Table 1 agrees with Constraint 50; the rule counts per constraint (`rule_counts`) and the partition of rules into normalisation stages (`stages_partition`).
* VOC-1 (earlier audit) reproduced on the full rule set: the instance `wasInformedBy(a2,a1); used(a2,e0); wasStartedBy(a3,e0,a1)` normalised with two rule orders gives normal forms of 12 and 8 statements, both valid and normal, not isomorphic (`voc1_full_model`, `voc1_both_normal`).
* PROV-O: §2 category lists against `prov:category`; all 14 rows of Tables 2-3 against the file's annotations, domains, ranges and property chains; Appendix A Tables 5 and 6; all 44 rows of Appendix B against `prov:inverse`; Example 7 saturates to the unqualified triple and satisfies all 189 axioms; an Activity-and-Entity resource violates disjointness; every PROV-O name in PROV-DM Table 10 is declared; the punning and the extra union axiom of VOC-2 (earlier audit) reproduced on the Turtle file.
* Mapping: the 14 patterns used are exactly Tables 2-3; PROV-DM Examples 19, 21, 27, 30, 31, 36 (with plan), 38, 43, 46, 48, 49, 50 mapped to triples, saturated, satisfy every PROV-O axiom; binary relations recovered from the triples; a revision is a derivation and an influence after saturation; the property chain recovers an unqualified triple.
* Axioms: a scratch file collecting the axioms of all 682 theorem constants under `Owl2Verify.SemWeb.Full.Prov` (source theorems plus generated equation lemmas) reports exactly `propext`, `Classical.choice`, `Quot.sound`.

## Stated claims not proved

* PROV-CONSTRAINTS §7.1 and Appendix A: normalisation terminates for every instance (only weak acyclicity of the inference rules is checked; the chase argument is not formalised).
* §7.1: "the normal form … is unique up to isomorphism" and independent of the order of rule application: false in general (VOC-1), so not provable; checked false on a witness.
* §7.1: validity and equivalence are decidable "in polynomial time" (no complexity statement).
* §7.1: equivalence is an equivalence relation; definitions, inferences and constraints preserve equivalence; a valid instance's normal form is a model of the constraints (only checked on examples).
* §4: the unifier is most general (only soundness of `unify` is proved).
* PROV-O §1: "PROV-O conforms to the OWL-RL profile" except for the listed axioms (only the union axioms are counted; the full OWL 2 RL grammar is not checked).
* PROV-O: the ontology is consistent (only finite example graphs are shown to be models).

## Observations

1. **VOC-1 reproduced (already in the earlier audit).** §7.1 "the normal form of a PROV instance is unique up to isomorphism": on the full rule set the witness instance has non-isomorphic normal forms of 12 and 8 statements depending on whether Inference 9 fires before the key constraints. Choice: the normaliser fixes one order; `Valid` is relative to it.
2. **Empty attribute list in rule conclusions** (not in earlier audit). Conclusions such as Inference 7 `entity(e,[])` and Inference 21 read literally as "holds with the empty list" would add junk statements and make Inference 21 loop with key merging. Choice: a conclusion with `[]` holds if some statement with any attributes matches (the reading supported by Appendix A's attribute translation).
3. **Inference 16 `entity(e)`** abbreviates `entity(e,[])` by Definition 2, which would make the hypothesis match only entities without attributes. Choice: any attributes.
4. **Inference 12 and Constraint 50**: "`[prov:type='prov:Revision']`" and Table 1's "`[prov:type='prov:EmptyCollection',...]`" are read as "the attribute list contains this pair".
5. **Constraint 28** reuses the name `_attrs` for both statements; treated as two distinct variables.
6. **Definition 2** lists "wasInvalidated" (typo for wasInvalidatedBy); **Definition 3** writes `wasAssociatedWith(id; e,attrs)` with `e` for an activity (editorial).
7. **Constraint 51** text: "g and u MUST NOT be -", while the rules have `-` in one position at a time; read per rule.
8. **Constraint 53** relation set omits wasDerivedFrom and wasInfluencedBy; the latter is deliberate (Inference 15), the former may be. Not changed.
9. **Constraint 47** introduced as "In the following inferences" (it is a constraint); **§7.1** cites "section 5.3"/"5.4" for type and impossibility constraints, which are §6.3/§6.4; **§6** intro says "three kinds of constraints", §1.2 says four; **§3** says equivalence checks that "normal forms are equal" while §7.1 says "isomorphic" (all editorial).
10. **Definition 3 and PROV-N**: PROV-N writes `used(ex:act, ex:in)` (two arguments without the identifier-less time), shorter than any short form of Definition 3. Choice: all missing trailing parameters are padded with `-` (needed to reproduce VOC-1).
11. **PROV-DM §5.7.2** "at least one MUST be present" is ambiguous on whether a non-empty attribute list counts as an optional element. Choice: it does.
12. **PROV-DM editorial**: Example 17 refers to "Section 5.7.4.4" (prov:type is §5.7.2.4); Example 25 lacks a closing `]`; agents' attributes are described as "a set" without "OPTIONAL"; erratum dm-1 (xsd namespace) is on the errata page.
13. **VOC-2 reproduced (already in the earlier audit).** PROV-O §1 says five axioms are outside OWL 2 RL and Appendix A Table 5 lists five; the file has a sixth union domain (`prov:qualifiedInfluence`). `prov:specializationOf` and `prov:wasRevisionOf` are declared both AnnotationProperty and ObjectProperty.
14. **No property chain for wasInfluencedBy** (not in earlier audit; possible new defect, low). Table 3's first row gives wasInfluencedBy / qualifiedInfluence / Influence / influencer like the other 13 rows, all of which have a property chain `qualifiedX o influencerProp ⊑ X` in the file; this row has none, so a qualified influence does not entail the unqualified one.
15. **Appendix B** says PROV-O "only defines two (prov:generated and prov:invalidated)" inverses; the file has three `owl:inverseOf` axioms (also prov:influenced). Appendix B gives the range of prov:influencer as a union; the file has `owl:Thing`. Appendix A and Appendix B both caption their table "Table 5". (Editorial; not in earlier audit.)
16. **prov:Plan** has two `prov:category` values (expanded, qualified) and is listed only among the qualified terms in §2; **prov:hadMember** has `prov:component "expanded"`, a category name, not a component name. (Editorial.)
17. **Errata not applied to the file**: erratum o-4 (hadMember is not a subproperty of wasInfluencedBy) and o-5 (generatedAtTime, invalidatedAtTime should not be defined) are still in the published Turtle. `prov:EmptyCollection` is declared both Class and NamedIndividual.
