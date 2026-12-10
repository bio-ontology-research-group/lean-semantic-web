# OWL 2 Structural Specification, OWL 2 datatype maps and rdf:PlainLiteral, OWL 2 Direct Semantics: audit of translation observations

Group owl-core, ids NOWL-1 to NOWL-44. Coverage files: `audit/semweb/coverage/owl-structural.md` (observations 1-16 = NOWL-1..16), `owl-datatypes.md` (observations 1-14 = NOWL-17..30), `owl-direct-semantics.md` (observations 1-14 = NOWL-31..44). Runs made on 2026-12-10. Inputs, drivers and raw outputs: `semweb_ext/newdefects/owl-core/` (`inputs/`, `java/`, `out/`, `run.sh`).

## Summary

44 observations.

- Verdicts: CONFIRMED-NORMATIVE 2, CONFIRMED-NARROW 19, KNOWN 3, ALREADY AUDITED 7, REFUTED 13.
- Impact (only for observations that got Part B work): UNIFORM-REPAIR 5, DIVERGENT-CONSTRUCTED 7, NO-EFFECT 1, NOT-TESTED 1, WRONG-OR-DIVERGENT-REAL 0.

The results that matter most:

1. **The inverse of owl:topObjectProperty is "simple" by the letter of Section 11.1 (NOWL-2, confirmed, normative).** So `ObjectMaxCardinality(1 ObjectInverseOf(owl:topObjectProperty))` is OWL 2 DL as written, although the same restriction on owl:topObjectProperty is not. Every tool that checks simplicity ignores the letter here: the OWL API profile checkers (4.5.29, 5.1.9), HermiT (1.4.5, 1.4.6) and JFact all treat the inverse as non-simple or as the universal role. Openllet and Konclude do not check simplicity, and both call the test ontology consistent, which is wrong (it is inconsistent). They also answer wrongly or crash on plain owl:topObjectProperty, so those wrong answers are not caused by this defect. Not reported before as far as I could find.
2. **The rdf:PlainLiteral langRange example contradicts its own normative table (NOWL-24, KNOWN: OWL erratum 7, Spero 2014, never fixed), and HermiT follows the wrong example.** HermiT 1.4.5 and 1.4.6, and the HermiT bundled with owlready2, all reject `"abc"@de-Latn-DE` for the range `"de-DE"`. That is the example's basic filtering; the normative table requires extended filtering, under which the tag matches. JFact and Konclude ignore the facet altogether (they even accept `@fr`), and Openllet crashes on it. No tool tested implements the normative table.
3. **Datatype details split the reasoners (constructed inputs only).** `"a b"^^xsd:anyURI` is a legal literal in XSD 1.1, which OWL 2 cites; OWL 2's own sentence says the value space is the set of IRIs. HermiT and Openllet reject the literal, Konclude accepts it, and JFact accepts it except under a range axiom (NOWL-21). `"1 / 2"^^owl:rational`: HermiT and JFact throw an error; Openllet and Konclude read it as one half (NOWL-17). `DisjointClasses(A A B)` (erratum 6, KNOWN): everything built on the OWL API reads a set and says consistent, while Konclude and owlrl read a list and say inconsistent (NOWL-7). The Direct Semantics definition of conjunctive query answering (NOWL-39, confirmed, normative) makes an anonymous individual in a query denote an arbitrary element. No query engine does that; Konclude, Openllet and owlready2 also disagree among themselves on the existential case.

Also: the Section 3.7 ban on declaring `owl:`, `rdf:`, `rdfs:`, `xsd:` prefixes (NOWL-8) is broken by the W3C OWL 2 Primer and by every functional-syntax file the OWL API, funowl or horned-owl writes. All five parsers tested accept such documents. Even a redeclaration of `owl:` to a different IRI is honoured by all of them. horned-owl goes the other way and rejects the specification's own Section 3.7 example because `owl:` is not declared (already reported as horned-owl issues #351 and #374).

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NOWL-1 | Syntax 9.2.4, 9.2.8, 9.2.11 | Shortcut expansions write ObjectInverseOf(OPE), ungrammatical when OPE is itself an inverse | CONFIRMED-NARROW | not found | UNIFORM-REPAIR |
| NOWL-2 | Syntax 11.1 | ObjectInverseOf(owl:topObjectProperty) is simple | CONFIRMED-NORMATIVE | not found | UNIFORM-REPAIR |
| NOWL-3 | Syntax 11.2 | "contains only simple object properties" literally covers fillers | CONFIRMED-NARROW | not found | UNIFORM-REPAIR |
| NOWL-4 | Syntax 11.2, example | Printed order for hasAuntInLaw is not transitive nor inverse-closed | CONFIRMED-NARROW (editorial) | not found | - |
| NOWL-5 | Syntax 11.2 | n-ary EquivalentObjectProperties gives no → edges | ALREADY AUDITED (OWLSTRUCT-1) | - | - |
| NOWL-6 | Syntax 11.2 | Third anonymous-individual condition rejects the Francis example | ALREADY AUDITED (OWLSTRUCT-4) | - | - |
| NOWL-7 | Syntax 2.1/9.x (erratum 6) | DisjointClasses(foo foo bar): set vs positional reading | KNOWN (erratum 6, unfixed) | Patel-Schneider 2014 | DIVERGENT-CONSTRUCTED |
| NOWL-8 | Syntax 3.7 | Declaring owl: (even with its standard IRI) is forbidden | CONFIRMED-NARROW | not found | UNIFORM-REPAIR |
| NOWL-9 | Syntax 11.2 | topDataProperty restriction forbids Declaration(DataProperty(owl:topDataProperty)) | CONFIRMED-NARROW | not found | UNIFORM-REPAIR |
| NOWL-10 | Syntax 5.8.1/5.8.2 | Typing vs declaration-consistency scope differ | REFUTED | - | - |
| NOWL-11 | Syntax 9.4 | Scope of "MUST NOT occur in datatype restrictions or literals" | REFUTED | - | - |
| NOWL-12 | Syntax 11.2 | Anonymous-individual graph: multigraph or simple graph | REFUTED | - | - |
| NOWL-13 | Syntax 8.4 | n-ary data property restrictions can never be well-formed | REFUTED | - | - |
| NOWL-14 | Syntax 9.3.2 | "the following axiom" followed by two axioms | CONFIRMED-NARROW (editorial) | - | - |
| NOWL-15 | Syntax 5.7, UML figure | "lexicalValue" vs "lexical form" | CONFIRMED-NARROW (editorial) | - | - |
| NOWL-16 | Syntax 8.2.1 | Simplicity proviso on the ObjectSomeValuesFrom shortcut unnecessary | REFUTED | - | - |
| NOWL-17 | Syntax 4.1 (owl:rational) | "whitespace within the grammar MUST be ignored": spaces in lexical forms? | CONFIRMED-NARROW | not found | DIVERGENT-CONSTRUCTED |
| NOWL-18 | Syntax 4.1, Table 4 | Facet space of owl:rational admits irrational bounds | REFUTED | - | - |
| NOWL-19 | Syntax 4.1 | Are non-normative XSD facets in the OWL facet space? | CONFIRMED-NARROW | not found | DIVERGENT-CONSTRUCTED |
| NOWL-20 | Syntax 4.1 | "lexical forms listed in Section 5.4" (there are none); owl:rational minimum exceeds xsd:integer minimum | CONFIRMED-NARROW | not found | NO-EFFECT |
| NOWL-21 | Syntax 4.6 | "value space of xsd:anyURI is the set of all IRIs" contradicts XSD 1.1 | CONFIRMED-NARROW | XSD WG bugs (liberal anyURI) | DIVERGENT-CONSTRUCTED |
| NOWL-22 | Syntax 4.7 | dateTime comparison for two offset-less values | ALREADY AUDITED (checked sound) | - | - |
| NOWL-23 | PlainLiteral 2 | Character count explanation incomplete; example axiom not functional syntax | CONFIRMED-NARROW (editorial) | not found | - |
| NOWL-24 | PlainLiteral 3 | langRange example contradicts extended filtering (de-latn-de) | KNOWN (erratum 7, unfixed) | Spero 2014 | DIVERGENT-CONSTRUCTED |
| NOWL-25 | PlainLiteral 5.1.1 | Two mandatory parameters, but "if $arg2 is present" | CONFIRMED-NARROW (editorial) | not found | - |
| NOWL-26 | PlainLiteral 5.1.3 | Returns "" although declared `as xs:language` | CONFIRMED-NARROW | RIF-DTB repairs it | NOT-TESTED |
| NOWL-27 | PlainLiteral 5.2.1 | XQuery bodies of plfn:compare are not valid XQuery | CONFIRMED-NARROW (editorial) | not found | - |
| NOWL-28 | PlainLiteral 5.3.1 | plfn:length heading vs definition differ in `?` | CONFIRMED-NARROW (editorial) | not found | - |
| NOWL-29 | PlainLiteral 3 vs Syntax 4.3 | Extended vs basic language ranges | REFUTED | - | - |
| NOWL-30 | Syntax 4.8 | Cites RDF Concepts 2004 for rdf:XMLLiteral | REFUTED | - | - |
| NOWL-31 | DS 2.2.1/2.2.2 | No Table 2 | CONFIRMED-NARROW (editorial) | - | - |
| NOWL-32 | DS 2.2.2 | "(DT)DT" should be "(DR)DT" | CONFIRMED-NARROW (editorial) | - | - |
| NOWL-33 | DS 2.2.2, Table 3 | Arity of a data range never defined | REFUTED | - | - |
| NOWL-34 | DS 2.1 | ⋅FS not indexed by datatype | ALREADY AUDITED (OWLSTRUCT-3) | - | - |
| NOWL-35 | DS 2.1 | V_FA: facet pair taken from any datatype | ALREADY AUDITED (OWLSTRUCT-3) | - | - |
| NOWL-36 | DS 2.1 | ⋅LT undefined for literals of defined datatypes | REFUTED | - | - |
| NOWL-37 | DS Tables 5-7, 10 | Index reading of n-ary axioms (erratum 6) | KNOWN (erratum 6) | Patel-Schneider 2014 | DIVERGENT-CONSTRUCTED (see NOWL-7) |
| NOWL-38 | DS 2.5 | "MinObjectCardinality" etc. are not construct names | CONFIRMED-NARROW (editorial) | not found | - |
| NOWL-39 | DS 2.5 | Anonymous individuals in conjunctive queries and in CE denote arbitrary elements | CONFIRMED-NORMATIVE | not found as a defect; literature uses the existential reading | DIVERGENT-CONSTRUCTED |
| NOWL-40 | DS 2.5 | Range of query variables unspecified | REFUTED | - | - |
| NOWL-41 | DS 2.2.3 | #S for infinite S | REFUTED | - | - |
| NOWL-42 | DS 2.5 | "occurs in O1": imports counted? | REFUTED | - | - |
| NOWL-43 | DS 3 | Theorem DS1 false | ALREADY AUDITED (OWLSTRUCT-2) | - | - |
| NOWL-44 | DS 2.3.5 | Keys and anonymous individuals (RL prp-key) | ALREADY AUDITED (PROF-2) | - | - |

## Details

### NOWL-1: Shortcut expansions produce ObjectInverseOf of an inverse

- Source observation: owl-structural.md, observation 1.
- Spec text: "Each such axiom can be seen as a syntactic shortcut for the following axiom: SubClassOf( owl:Thing ObjectMaxCardinality( 1 ObjectInverseOf( OPE ) ) )" (9.2.8); likewise "EquivalentObjectProperties( OPE[1] ObjectInverseOf( OPE[2] ) )" (9.2.4) and "SubObjectPropertyOf( OPE ObjectInverseOf( OPE ) )" (9.2.11), https://www.w3.org/TR/owl2-syntax/ . Section 6.1.1 allows `ObjectInverseOf( ObjectProperty )` only.
- Review: true as stated. OPE ranges over object property expressions (the grammar of the three axioms takes `ObjectPropertyExpression`), so with OPE = ObjectInverseOf(P) the shortcut is not a well-formed expression. The repair is evident: use INV(OPE) of Section 11.1, which the same document defines. The passages are normative, but "can be seen as a syntactic shortcut" is explanatory and the meaning is fixed independently by the Direct Semantics tables. Editorial, so CONFIRMED-NARROW.
- Lean: `parse_no_double_inverse` shows that the grammar rejects a double inverse; the shortcut theorems use INV. Faithful.
- Prior knowledge: not in the errata (https://www.w3.org/2001/sw/wiki/OWL_Errata) or the public-owl-comments archive (index searched by subject); web search found nothing.
- Minimal input: `inputs/t2-double-inverse.ofn`, `inputs/t2b-double-inverse-sub.ofn`, `java/Shortcuts.java`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| OWL API `asOWLSubClassOfAxiom`, `asSubObjectPropertyOfAxioms`, `asSubPropertyAxioms` | 4.5.29, 5.1.9 | expands with INV: InverseFunctionalObjectProperty(ObjectInverseOf(p)) becomes `SubClassOf(owl:Thing ObjectMaxCardinality(1 p))`; factory refuses to build a double inverse (4.x: "ObjectInverseOf can only be applied to Object Properties"; 5.x: parameter type) |
| OWL API functional parser | 4.5.29, 5.1.9 | rejects `ObjectInverseOf(ObjectInverseOf(ex:p))` |
| Konclude | 0.7.0-1138 | rejects ("Encountered ObjectInverseOf ... while parsing 'iri'") |
| horned-owl (py-horned-owl) | 3.0.0 | rejects ("expected IRI within ObjectInverseOf") |
| funowl | 0.2.3 | accepts it and silently reads it as a single inverse: `SubObjectPropertyOf(ObjectInverseOf(ObjectInverseOf(ex:p)) ex:q)` becomes `p⁻ ⊑ q` (RDF output `_:x owl:inverseOf ex:p; rdfs:subPropertyOf ex:q`), which means something different |

- Field evidence: none found.
- Impact: UNIFORM-REPAIR. The OWL API implements the shortcuts with INV. The funowl misreading is a parser bug on ungrammatical input, not a consequence of the spec wording.

### NOWL-2: The inverse of owl:topObjectProperty is simple

- Source observation: owl-structural.md, observation 2.
- Spec text: "An object property expression OPE is composite in the set of axioms Ax if OPE is equal to owl:topObjectProperty or owl:bottomObjectProperty, or Ax contains an axiom ..." and "An object property expression OPE is simple in Ax if, for each object property expression OPE' such that OPE' →* OPE holds, OPE' is not composite." (Syntax 11.1, https://www.w3.org/TR/owl2-syntax/#Property_Hierarchy_and_Simple_Object_Property_Expressions). Section 11.2 says the simple-role restriction "is necessary in order to guarantee decidability".
- Review: tried to refute through the → relation. INV(owl:topObjectProperty) = ObjectInverseOf(owl:topObjectProperty) is in AllOPE(Ax) whenever owl:topObjectProperty occurs. The only OPE' with OPE' →* ObjectInverseOf(top) are itself and the inverses of declared subproperties of top. owl:topObjectProperty itself never → its inverse unless a symmetry axiom is stated. None of these is composite, so the inverse is simple although its extension is ΔI×ΔI, the same as top. No other sentence (the 11.2 restrictions, the Direct Semantics 2.5 restriction) mentions the inverse. Concrete divergence: `ClassAssertion(ObjectMaxCardinality(1 ObjectInverseOf(owl:topObjectProperty)) a)` with `DifferentIndividuals(a b)` is OWL 2 DL by the letter and not by the evident intent, which is the reading every simplicity checker applies. Whether global counting breaks decidability is not claimed: with nominals, "at most n elements of C" is expressible anyway. The defect is about DL membership, which the text makes normative. CONFIRMED-NORMATIVE (low practical weight).
- Lean: `top_inverse_simple` decides `simpleB .literal [] 3 topOPE = some false ∧ simpleB .literal [] 3 (INV topOPE) = some true`. With the empty axiom list, top's composite status comes only from the first clause, so the computation reflects the literal definition faithfully.
- Prior knowledge: errata; public-owl-dev threads on the top property (https://lists.w3.org/Archives/Public/public-owl-dev/2009OctDec/0025.html, https://lists.w3.org/Archives/Public/public-owl-dev/2010OctDec/0027.html; these concern the hierarchy, not simplicity of the inverse); web search. Not found.
- Minimal input: `inputs/t1a-topinv-maxcard.ofn` (correct answer: inconsistent), `t1c-topinv-functional.ofn` (inconsistent), `t1d-topinv-disjoint.ofn` (inconsistent), `t1e-topinv-maxcard2-consistent.ofn` (consistent); controls with plain top `t1b-top-maxcard.ofn`, `t1f-top-functional.ofn`.
- Implementations (t1a / t1c / t1d / t1e; control t1b):

| Tool | Version | Inverse of top | Plain top (control) |
|---|---|---|---|
| OWL API OWL2DLProfile | 4.5.29, 5.1.9 | not DL: "UseOfNonSimplePropertyInCardinalityRestriction / ...FunctionalPropertyAxiom / ...DisjointPropertiesAxiom" | not DL |
| HermiT | 1.4.5.456 (ROBOT), 1.4.6.519, owlready2's copy | refuses: "Non-simple property 'ObjectInverseOf(owl:topObjectProperty)'" | refuses |
| JFact | 4.0.4 | t1a, t1c inconsistent (correct), t1d exception "Universal role in the disjoint roles axiom", t1e consistent (correct) | inconsistent (correct) |
| Openllet | 2.6.5 | t1a, t1c consistent (WRONG), t1d inconsistent, t1e consistent; warns "Ignoring transitivity and/or complex subproperty axioms for _TOP_OBJECT_PROPERTY_" | consistent (WRONG) |
| Konclude | 0.7.0-1138 (official static build) | t1a consistent (WRONG), t1c segfault, t1d consistent (WRONG), t1e consistent | t1b, t1f segfault |
| ELK | 0.6.0 | consistent everywhere (ignores cardinality; not meaningful) | same |

- Field evidence: none found (no user reports; the pattern is artificial).
- Impact: UNIFORM-REPAIR. Every tool that checks simplicity treats the inverse of top as non-simple, against the letter of 11.1. The tools that answer wrongly (Openllet, Konclude) do so on plain top as well. Affects only writers of profile checkers that follow the text literally.

### NOWL-3: Scope of "contains only simple object properties"

- Source observation: owl-structural.md, observation 3.
- Spec text: "Each class expression and each axiom in Ax of type from the following two lists contains only simple object properties. ObjectMinCardinality, ObjectMaxCardinality, ObjectExactCardinality, and ObjectHasSelf. ..." (Syntax 11.2). Direct Semantics 2.5 has the same wording ("can contain only object property expressions that are simple").
- Review: "contains" naturally includes nested subexpressions, so `ObjectMaxCardinality(1 r ObjectSomeValuesFrom(t C))` with t transitive is excluded by the letter. SROIQ (Horrocks, Kutz, Sattler 2006) restricts only the role of the number restriction, and that is clearly intended. CONFIRMED-NARROW (ambiguity with a clearly intended reading).
- Lean: `scope_readings` (own reading true, contained reading false on the same axioms). Faithful.
- Prior knowledge: not found (errata, web search).
- Minimal input: `inputs/t10-simple-scope-filler.ofn`.
- Implementations: OWL API 4.5.29 and 5.1.9 profile: in DL. HermiT 1.4.5 and 1.4.6, JFact 4.0.4, Openllet 2.6.5, Konclude 0.7.0: all accept it and say consistent.
- Field evidence: none searched beyond the tools.
- Impact: UNIFORM-REPAIR. All tools use the intended reading.

### NOWL-4: hasAuntInLaw example order (editorial)

CONFIRMED-NARROW. The four printed pairs are generators, not a transitive, inverse-closed order (Syntax 11.2 example). The reader has to take the closure. Lean `aunt_hierarchy_decide` checks exactly this. Not known; no Part B.

### NOWL-5, NOWL-6

ALREADY AUDITED: OWLSTRUCT-1 (n-ary EquivalentObjectProperties) and OWLSTRUCT-4 (third anonymous-individual condition) in `audit/semweb/owl-structural.md`, with Part B in `audit/semweb/wild/owl-structural.md`.

### NOWL-7: Set-valued arguments, DisjointClasses(foo foo bar) (erratum 6)

- Source observation: owl-structural.md, observation 7 (same point as owl-direct-semantics.md observation 7, NOWL-37).
- Spec text: Syntax 9.1.3 "DisjointClasses( CE[1] ... CE[n] ) states that all of the class expressions CE[i], 1 ≤ i ≤ n, are pairwise disjoint" with Direct Semantics Table 6 "(CE[j])C ∩ (CE[k])C = ∅ for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k", against Syntax 2.1/3.4 structural equivalence, which treats such arguments as sets.
- Review: KNOWN, OWL erratum 6 (Patel-Schneider, "Error/infelicity in syntactic constructs taking a set of arguments", https://lists.w3.org/Archives/Public/public-owl-comments/2014Apr/0000.html). Listed on https://www.w3.org/2001/sw/wiki/OWL_Errata; the documents were never revised.
- Lean: `erratum6_structEq`, `erratum6_semantics`, `disjointClasses_repeated`. Faithful.
- Minimal input: `inputs/t7-disjoint-duplicate.ofn` and its RDF form `inputs/t7-disjoint-duplicate.nt` (`owl:AllDisjointClasses` with members list (A A B)), each with `ClassAssertion(A a)`.
- Implementations:

| Tool | Version | Reading | Result |
|---|---|---|---|
| OWL API parser (functional and RDF) | 4.5.29, 5.1.9 | set: the axiom becomes `DisjointClasses(A B)` | - |
| HermiT | 1.4.5, 1.4.6, owlready2 copy | set (via OWL API or own loading) | consistent |
| Openllet | 2.6.5 | set (via OWL API) | consistent |
| JFact | 4.0.4 | set (via OWL API) | consistent |
| Konclude | 0.7.0-1138 (functional and Turtle input) | positional | **inconsistent** |
| owlrl (OWL 2 RL rule cax-adc) | 7.6.2 | positional | **inconsistent** ("Disjoint classes ...#A and ...#A have a common individual") |
| horned-owl, funowl | 3.0.0, 0.2.3 | keep the duplicate in their structures | (no reasoning) |

- Field evidence: not searched (duplicates cannot come out of OWL API writers, which use sets; they would have to be hand-written or produced by RDF tools).
- Impact: DIVERGENT-CONSTRUCTED. The same document is consistent for the OWL-API-based reasoners and inconsistent for Konclude and the RL rules. The RL answer also matches the RDF-Based Semantics, which reads list positions.

### NOWL-8: The ban on declaring standard prefix names

- Source observation: owl-structural.md, observation 8.
- Spec text: "An ontology document MUST contain at most one such declaration per prefix name, and it MUST NOT declare a prefix name listed in Table 2." (Syntax 3.7, https://www.w3.org/TR/owl2-syntax/#Functional-Style_Syntax). Unchanged since the 2009 edition.
- Review: the sentence is normative and unambiguous: `Prefix(owl:=<http://www.w3.org/2002/07/owl#>)` makes a document non-conforming. It conflicts with W3C's own informative OWL 2 Primer: its functional-syntax appendix declares `Prefix(owl:=<http://www.w3.org/2002/07/owl#>)` and `Prefix(xsd:=...)` (https://www.w3.org/TR/owl2-primer/, checked in the saved copy). Practice ignores the rule completely. The rule has a purpose: a redeclaration to another IRI must not change what owl: means. But that purpose does not need to ban the identical declaration. This is a conflict between normative text and an informative document and practice, with an evident relaxation, so CONFIRMED-NARROW.
- Lean: `parse_rejects_owl_prefix` (the strict parser rejects the usual header). Faithful to the literal rule.
- Prior knowledge: not in the errata; no thread found. Web search for the sentence found only 2008-2009 Working Group messages on prefix names, none about this rule.
- Minimal input: `inputs/t8a-owl-prefix-same.ofn` (owl: redeclared to its own IRI), `t8b-owl-prefix-other.ofn` (owl: redeclared to `http://example.org/other#`), `t8c-no-prefix-control.ofn` (conforming), `t8d-spec-3.7-example.ofn` (the specification's own 3.7 example).
- Implementations:

| Tool | Version | t8a (forbidden) | t8b (forbidden, other IRI) | t8c / t8d (conforming) |
|---|---|---|---|---|
| OWL API parser | 4.5.29, 5.1.9 | accepts | accepts, `owl:B` becomes `http://example.org/other#B` | accepts |
| OWL API functional writer (ROBOT convert) | 4.5.29 | writes `Prefix(owl:=...)`, `rdf:`, `rdfs:`, `xsd:`, `xml:` itself | - | - |
| Konclude | 0.7.0-1138 | accepts | accepts, class `http://example.org/other#B` | accepts |
| horned-owl | 3.0.0 | accepts; its writer also emits `Prefix(owl:=...)` | accepts, `http://example.org/other#B` | **rejects both: "undefined prefix"** |
| funowl | 0.2.3 | accepts; its writer emits all five Table 2 prefixes | accepts (`owl:B`) | accepts |

- Field evidence: every functional-syntax file written by the OWL API (and hence by Protégé and ROBOT) breaks the MUST NOT, as does the W3C Primer. horned-owl requires the declaration that the specification forbids. This is reported upstream as https://github.com/phillord/horned-owl/issues/351 (closed) and https://github.com/phillord/horned-owl/issues/374 (open, regression in 6.0.0). The reporter asks that the four prefixes "expand to their standard IRIs unless the document declares them", which also tolerates redeclaration.
- Impact: UNIFORM-REPAIR. No parser enforces the ban, and all of them even honour a redeclaration to a different IRI, which the ban was meant to prevent. Affects anyone who writes a strict parser to the letter of 3.7 (it would reject most real functional-syntax files).

### NOWL-9: Restriction on owl:topDataProperty and declarations

- Source observation: owl-structural.md, observation 9.
- Spec text: "The owl:topDataProperty property occurs in Ax only in the superDataPropertyExpression part of SubDataPropertyOf axioms." (Syntax 11.2).
- Review: Ax contains declaration axioms, so the letter forbids `Declaration(DataProperty(owl:topDataProperty))`, and even annotation assertions about the IRI. The stated rationale (Theorem DS1, axioms about datatypes) concerns only logical axioms. Clear intended reading, so CONFIRMED-NARROW.
- Lean: none specific; the module chooses the literal reading.
- Prior knowledge: not found.
- Minimal input: `inputs/t9a-topdata-declared.ofn`; control `t9b-topdata-domain-control.ofn` (`DataPropertyDomain(owl:topDataProperty C)`, which the rule is really about).
- Implementations: t9a is accepted by all (OWL API 4.5.29 and 5.1.9 profile: in DL; HermiT 1.4.5 and 1.4.6, Openllet, JFact, Konclude: consistent). Side result on the control t9b: the OWL API profile checkers (both versions) report it as **in OWL 2 DL**, so they do not implement this restriction at all. HermiT refuses it ("owl:topDataProperty is only allowed to occur in the super property position of SubDataPropertyOf axioms"); Openllet, JFact and Konclude accept it silently.
- Field evidence: none searched.
- Impact: UNIFORM-REPAIR (no tool applies the literal text to declarations). Separately, the OWL API profile checker misses the restriction itself.

### NOWL-10: Typing constraints vs declaration consistency (REFUTED)

Both 5.8.1 ("occurs in some axiom in Ax", Ax the axiom closure) and 5.8.2 ("occurring in the axiom closure of O") range over the same set of axioms, so there is no difference of scope. That ontology annotations are outside both is consistent and intentional (annotations carry no semantics). No defect.

### NOWL-11: Scope of 9.4 "MUST NOT occur in datatype restrictions or literals" (REFUTED)

The reason given in the same sentence ("such datatypes have empty lexical spaces and therefore they MUST NOT occur in literals") holds wherever the definition sits, so the question of ontology versus closure does not change any outcome. A literal of a defined datatype has no value in either case.

### NOWL-12: Multigraph vs simple graph for anonymous individuals (REFUTED)

Two assertions between the same pair are rejected under either reading: by the forest condition in a multigraph, by the second condition in a simple graph. A redundant condition is not a defect, and no input is classified differently.

### NOWL-13: n-ary data property restrictions (REFUTED)

Intentional. Syntax 7 says: "This specification currently does not define data ranges of arity more than one; however, by allowing for n-ary data ranges, the syntax of OWL 2 provides a 'hook' allowing implementations to introduce extensions", and 8.4 repeats it.

### NOWL-14, NOWL-15 (editorial)

CONFIRMED-NARROW, editorial. 9.3.2 says "the following axiom" and then gives two axioms. The UML figure label "lexicalValue" differs from the text's "lexical form". Not known; no Part B.

### NOWL-16: Proviso in 8.2.1 (REFUTED)

"Provided that OPE is simple" is needed for the shortcut to stay inside OWL 2 DL (ObjectMinCardinality requires a simple property). It is a correct proviso, not a defect.

### NOWL-17: Whitespace in owl:rational lexical forms

- Source observation: owl-datatypes.md, observation 1.
- Spec text: "The owl:rational datatype supports lexical forms defined by the following grammar (whitespace within the grammar MUST be ignored and MUST NOT be included in the lexical forms of owl:rational, and single quotes are used to introduce terminal symbols): numerator '/' denominator" (Syntax 4.1).
- Review: the second clause ("MUST NOT be included in the lexical forms") supports the strict reading: `"1 / 2"` is not a lexical form. The first clause can be read as "ignore whitespace you meet", and two implementations behave as if they read it that way. Ambiguity with a fairly clear intended reading, so CONFIRMED-NARROW.
- Lean: `rationalLex "1 / 2" = none` (modelling choice, strict reading).
- Prior knowledge: not found.
- Minimal input: `inputs/t6d-rational-space.ofn`; `t6g-rational-space-eq.ofn` (functional property with "1 / 2" and "1/2": consistent if both mean one half); `t6h-rational-space-neq.ofn` ("1 / 2" and "1/3": inconsistent if "1 / 2" is read).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| OWL API profile | 4.5.29, 5.1.9 | in DL (does not check owl:rational lexical forms) |
| HermiT | 1.4.5, 1.4.6, owlready2 copy | error: NumberFormatException "For input string: "1 "" |
| JFact | 4.0.4 | error: NumberFormatException (JFact fails on every owl:rational literal, see NOWL-20) |
| Openllet | 2.6.5 | reads it as 1/2: t6g consistent, t6h inconsistent |
| Konclude | 0.7.0-1138 | reads it as 1/2: t6g consistent, t6h inconsistent |

- Field evidence: none.
- Impact: DIVERGENT-CONSTRUCTED.

### NOWL-18: Irrational bounds in the facet space of owl:rational (REFUTED)

Facet values in an OWL 2 DL ontology come from literals, and owl:real has no lexical forms, so an irrational bound can never be written. A facet space larger than what literals can reach has no observable consequence. (The datatype indexing of facets is OWLSTRUCT-3.)

### NOWL-19: Non-normative XSD facets

- Source observation: owl-datatypes.md, observation 3.
- Spec text: "the definitions of the value space, the lexical space, and the facet space are provided by XML Schema; furthermore, the normative constraining facets for the datatype are xsd:minInclusive, xsd:maxInclusive, xsd:minExclusive, and xsd:maxExclusive" (4.1); "this section lists the normative constraining facets that OWL 2 implementations MUST support" (Section 4 intro); 7.5 requires each pair to be "contained in the facet space of DT".
- Review: read together, the text implies that xsd:totalDigits is in the facet space of xsd:decimal (taken from XSD), that supporting it is optional, and that a restriction using it is OWL 2 DL. The text never says so directly, and the OWL API reads it the other way. CONFIRMED-NARROW (an under-stated rule that tools read differently).
- Lean: models only normative facets (modelling choice).
- Prior knowledge: not found.
- Minimal input: `inputs/t11-totaldigits.ofn` (range `DatatypeRestriction(xsd:decimal xsd:totalDigits 2)`, value "123"; inconsistent under XSD).
- Implementations: OWL API 4.5.29 and 5.1.9 profile: **not DL** ("Facet in datatype restriction does not belong to restricted datatype: totalDigits"). HermiT 1.4.5 and 1.4.6: UnsupportedFacetException (allowed, since the facet is optional). Openllet 2.6.5: ArrayIndexOutOfBoundsException. JFact 4.0.4 and Konclude 0.7.0: consistent, i.e. they silently ignore the facet. That is wrong under XSD semantics; a tool may decline the facet, but not drop it silently.
- Impact: DIVERGENT-CONSTRUCTED.

### NOWL-20: Minimum lexical support ("Section 5.4 of XML Schema"; owl:rational vs xsd:integer)

- Source observation: owl-datatypes.md, observation 4.
- Spec text: "it MUST support at least the lexical forms listed in Section 5.4 of XML Schema Datatypes, which can be mapped to the primitive values commonly found in modern implementation platforms" (4.1) and, for owl:rational, "it MUST support at least the lexical forms where the numerator and the denominator are in the value space of xsd:long".
- Review: XSD 1.1 Section 5.4 ("Partial Implementation of Infinite Datatypes") lists value limits (decimals with at most 16 digits, 4-digit years, milliseconds), not lexical forms. So the cross-reference has to be reinterpreted, and the 16-digit decimal minimum does not even cover xsd:long. The owl:rational minimum (19-digit numerator and denominator) exceeds the xsd:integer and xsd:long minimum. That is an inconsistency between minimum conformance levels, not a contradiction (an implementation may do more). CONFIRMED-NARROW.
- Lean: modelling choice only.
- Prior knowledge: not found.
- Minimal input: `inputs/t6a-rational-long-eq.ofn` ("9223372036854775807/1"^^owl:rational equals "9223372036854775807"^^xsd:integer: consistent), `t6b` (off by one: inconsistent), `t6c` (1/3 = 2/6: consistent), `t6e` (two 19-digit integers: inconsistent), `t6f` (19-digit denominators: inconsistent).
- Implementations: HermiT 1.4.5 and 1.4.6, Openllet 2.6.5 and Konclude 0.7.0 give the correct answer on all of them. JFact 4.0.4 handles the 19-digit integers (t6e) but throws NumberFormatException on every owl:rational literal, so it violates the owl:rational MUST outright, independently of the inconsistency discussed here.
- Impact: NO-EFFECT (every tool that supports owl:rational handles the xsd:long range for both datatypes).

### NOWL-21: Value space of xsd:anyURI

- Source observation: owl-datatypes.md, observation 5.
- Spec text: OWL: "According to XML Schema, the value space of xsd:anyURI is the set of all IRIs. Although each IRI has a string representation, IRIs are not strings. The value space of xsd:anyURI can therefore be seen as an "isomorphic copy" of a subset of the value space of xsd:string." (Syntax 4.6). XSD 1.1, cited normatively: "The value space of anyURI is the set of finite-length sequences of zero or more characters ... that match the Char production from [XML]", and the lexical space is the same, "neither the syntactic constraints defined by the definitions of individual schemes nor the generic syntactic constraints defined by [RFC 3987] and [RFC 3986] ... are part of this datatype" (XSD 1.1 Part 2, 3.3.17, https://www.w3.org/TR/xmlschema11-2/#anyURI).
- Review: OWL's sentence attributes to XML Schema something that XSD 1.1 explicitly denies; it reflects XSD 1.0. The sentence is descriptive ("According to XML Schema") and Section 4 delegates definitions to XSD, so XSD 1.1 should win. But a reader, or an implementer, can take OWL's sentence as the rule: then `"a b"^^xsd:anyURI` is malformed and the anyURI value space is smaller. The two readings differ on concrete literals. Since the sentence presents itself as a summary of another specification, CONFIRMED-NARROW rather than normative.
- Lean: lexical space is the parameter `Params.anyURILexical`; `xsd11AnyURILexical` instantiates XSD 1.1. Faithful as a parameterisation.
- Prior knowledge: the XSD Working Group deliberately made anyURI liberal (W3C bugs 3264, 4048, 6089: https://www.w3.org/Bugs/Public/show_bug.cgi?id=4048, https://www.w3.org/Bugs/Public/show_bug.cgi?id=6089; https://lists.w3.org/Archives/Public/www-xml-schema-comments/2010JulSep/0049.html). No OWL erratum.
- Minimal input: `inputs/t5a-anyuri-space.ofn` (`"a b"^^xsd:anyURI`), `t5b-anyuri-angle.ofn` (`"http://example.org/<x>"`), `t5c-anyuri-control.ofn`, `t5d-anyuri-range-space.ofn` (with `DataPropertyRange(p xsd:anyURI)`); control for literal checking `t5e-malformed-integer-control.ofn`.
- Implementations (XSD 1.1 reading: t5a, t5b, t5d consistent):

| Tool | Version | t5a / t5b | t5d | Note |
|---|---|---|---|---|
| OWL API profile | 4.5.29, 5.1.9 | in DL | in DL | does flag the integer control as LexicalNotInLexicalSpace, so it accepts anyURI per XSD 1.1 |
| HermiT | 1.4.5, 1.4.6, owlready2 copy | MalformedLiteralException | MalformedLiteralException | IRI reading |
| Openllet | 2.6.5 | inconsistent | inconsistent | IRI reading |
| JFact | 4.0.4 | consistent | **inconsistent** | does not check the literal unless a range forces it |
| Konclude | 0.7.0-1138 | consistent, no warning | consistent | XSD 1.1 reading (Konclude does warn on the malformed integer control) |

- Field evidence: none searched in published ontologies.
- Impact: DIVERGENT-CONSTRUCTED. The OWL API profile checker and Konclude follow XSD 1.1, HermiT and Openllet follow OWL's sentence, and JFact mixes the two.

### NOWL-22

ALREADY AUDITED: "Checked and found sound" in `audit/semweb/owl-structural.md` (xsd:dateTime equality and order, `owlLt_iff_xsdLt`).

### NOWL-23: Character count and the example axiom (editorial)

CONFIRMED-NARROW, editorial. 1,112,033 is the correct size of the XML `Char` production, but the explanation omits the 29 excluded control characters (`char_count_explanation`). The example `ClassAssertion( MinCardinality( n a:property DatatypeRestriction( xs:string xs:length 1 ) ) a:i )` is not OWL 2 functional syntax: it should use DataMinCardinality, the `xsd:` prefix and a typed literal. Not known; no Part B.

### NOWL-24: langRange example contradicts RFC 4647 extended filtering

- Source observation: owl-datatypes.md, observation 8.
- Spec text: Table 1: "all pairs of the form < "abc" , "lc-langtag" > such that "lc-langtag" matches v under extended filtering as specified in Section 3.3.2 of [RFC4647]"; then "( rdf:langRange "de-DE" ) ... but not ... the pairs < "abc" , "de-deva" > and < "abc" , "de-latn-de" > (because these do not match the language range "de-DE" according to RFC 4647)" (rdf:PlainLiteral Section 3, https://www.w3.org/TR/rdf-plain-literal/). RFC 4647 3.3.2: "the extended language range "de-*-DE" (or its synonym "de-DE") matches all of the following tags: ... de-Latn-DE"; the example's wording is the basic-filtering example of RFC 4647 3.3.1.
- Review: the de-latn-de half of the example is wrong (de-deva is right). The table is normative, the example informative. KNOWN.
- Lean: `langRange_example_contradicts_rfc4647` (extended matching of "de-DE" against "de-latn-de" is true). Faithful.
- Prior knowledge: OWL erratum 7, Simon Spero, 2 May 2014 (https://lists.w3.org/Archives/Public/public-owl-comments/2014May/0000.html: "the examples are taken from the basic filtering section ... The test cases in the extended filtering specification explicitly list that value as a match"). Ian Horrocks added it to the errata list on 5 Aug 2014 (https://lists.w3.org/Archives/Public/public-owl-comments/2014Aug/0002.html). The document was never revised.
- Minimal input: `inputs/t4-langrange-<tag>.ofn` for tags de-Latn-DE, de-DE, de-DE-1996, de-Deva, fr: `"abc"@tag` asserted under `DataAllValuesFrom(p DatatypeRestriction(rdf:PlainLiteral rdf:langRange "de-DE"))`. Consistent means the tag matches. Table 1: de-DE, de-DE-1996, de-Latn-DE consistent; de-Deva, fr inconsistent.
- Implementations:

| Tool | Version | de-DE | de-DE-1996 | de-Latn-DE | de-Deva | fr | Follows |
|---|---|---|---|---|---|---|---|
| HermiT | 1.4.5.456, 1.4.6.519, owlready2 copy | cons. | cons. | **incons.** | incons. | incons. | the example (basic filtering), not Table 1 |
| JFact | 4.0.4 | cons. | cons. | cons. | **cons.** | **cons.** | ignores langRange |
| Konclude | 0.7.0-1138 | cons. | cons. | cons. | **cons.** | **cons.** | ignores langRange |
| Openllet | 2.6.5 | exception (ArrayIndexOutOfBounds) on all | | | | | unsupported |

- Field evidence: no bug reports found for HermiT's langRange (web search). No real data searched.
- Impact: DIVERGENT-CONSTRUCTED. HermiT, the only tool that implements the facet, implements the erroneous example, so `"..."@de-Latn-DE` is rejected where the normative table accepts it. The other tools do not implement the facet at all.

### NOWL-25, NOWL-27, NOWL-28 (editorial)

CONFIRMED-NARROW, editorial, not known, no Part B. plfn:PlainLiteral-from-string-lang has two mandatory parameters but its summary speaks of "$arg2 ... if present". The plfn:compare XQuery bodies have no final `else` and a missing comma (the prose gives the result). The plfn:length heading takes `rdf:PlainLiteral` but the declared definition takes `rdf:PlainLiteral?`.

### NOWL-26: plfn:lang-from-PlainLiteral returns "" as xs:language

- Source observation: owl-datatypes.md, observation 10.
- Spec text: "plfn:lang-from-PlainLiteral( $arg as rdf:PlainLiteral ) as xs:language ... returns the empty string if $arg is an rdf:PlainLiteral data value of the form s" (5.1.3). XSD 1.1 3.4.3: the empty string is not in the value space of language.
- Review: a typed XQuery implementation would raise a type error on a tag-less value, and plfn:compare (5.2.1) calls this function on exactly such values. The intended result is clearly the empty string. CONFIRMED-NARROW.
- Lean: `lang_from_PlainLiteral_result_not_language`. Faithful.
- Prior knowledge: not reported as such. RIF-DTB 4.10.1.3, the adapted function, returns `""^^xs:string` (https://www.w3.org/TR/rif-dtb/), i.e. a sibling specification repairs the type.
- Impact: NOT-TESTED. I found no implementation of the plfn XQuery functions to run.

### NOWL-29: Extended vs basic language ranges (REFUTED)

As the observation says, OWL 2 (4.3, "only basic language ranges ... are supported") restricts the facet values and rdf:PlainLiteral allows more. That is a restriction, not a conflict.

### NOWL-30: RDF Concepts 2004 for rdf:XMLLiteral (REFUTED)

A dated normative reference is a scope limit of a 2012 document, not a defect. The RDF 1.1 misalignment of plain literals is raised in Spero's 2014 message (point 2), cited under NOWL-24.

### NOWL-31, NOWL-32, NOWL-38 (editorial)

CONFIRMED-NARROW, editorial, not known, no Part B. The Direct Semantics numbers its tables 1 and 3 with no Table 2. It writes "(DT)DT ⊆ (ΔD)^n" for an n-ary data range DR. Section 2.5 uses the non-existent names "MinObjectCardinality, MaxObjectCardinality, ExactObjectCardinality" for ObjectMinCardinality etc.

### NOWL-33: Arity of a data range (REFUTED)

The Direct Semantics builds on the Structural Specification, which defines arity: "Each data range is associated with a positive arity ... All datatypes have arity one", plus the arity rules for intersection, union, complement and oneOf (Syntax 7, 7.1-7.4).

### NOWL-34, NOWL-35

ALREADY AUDITED: OWLSTRUCT-3 (one ⋅FS for all datatypes; its text quotes the ⋅FA definition too). NOWL-35's V_FA point has the same root. Syntax 7.5 already requires each facet pair to be in the facet space of the restricted datatype, so the loose V_FA has no effect inside OWL 2 DL.

### NOWL-36: ⋅LT and literals of defined datatypes (REFUTED)

Syntax 9.4 forbids literals of defined datatypes ("MUST NOT occur in literals"), Syntax 11.2 restricts datatypes to the map, rdfs:Literal and definitions, and 2.5 requires the vocabulary. So such a literal never needs a value.

### NOWL-37

KNOWN (erratum 6). The Direct Semantics side of NOWL-7; tests and impact are there (DIVERGENT-CONSTRUCTED).

### NOWL-39: Anonymous individuals in conjunctive queries and in class expressions of inference problems

- Source observation: owl-direct-semantics.md, observation 9.
- Spec text: "an interpretation I ... is a model of an OWL 2 ontology O w.r.t. D if an interpretation J ... exists such that ⋅J coincides with ⋅I on all named individuals and J satisfies O" (2.4); "a Boolean conjunctive query Q is a closed formula of the form ∃ x1 , ... , xn , y1 , ... , ym : [ A1 ∧ ... ∧ Ak ] where each Ai is an atom of the form C(s), OP(s,t), or DP(s,u) with ... s and t individuals or some variable xj"; "Q is an answer w.r.t. O and D if Q is true in each model of O" (2.5, https://www.w3.org/TR/owl2-direct-semantics/#Inference_Problems).
- Review: individuals in VI include anonymous ones (2.1, "VI is a set of individuals (named and anonymous)"). A model I constrains ⋅I only on named individuals, so in Q = C(_:b) the element (_:b)I is arbitrary, and Q is an answer only if every element is in C in every model. Take O = {ClassAssertion(C _:x)} and Q = C(_:x), even with the same node ID. Then O entails the ontology {ClassAssertion(C _:y)} (Ontology Entailment uses J, so the individual is existential), but Q is not an answer. Two inference problems of the same section treat the same content differently. Instance checking avoids this by requiring "a a named individual"; the query definition does not. The same arbitrariness affects ObjectHasValue(P _:x) in CE, CE1, CE2 (OWL 2 DL bans anonymous individuals there only inside ontologies). The defect is in normative text and changes answers. CONFIRMED-NORMATIVE, low practical weight, since real engines answer SPARQL rather than this definition.
- Lean: no theorem states the counterexample. `QueryTrue` evaluates individual terms with ⋅I, which is the literal reading.
- Prior knowledge: not reported as a defect. The literature on query answering over OWL treats anonymous individuals in conjunctive queries as existential variables (Kollia and Glimm, "Optimizing SPARQL Query Answering over OWL Ontologies", JAIR 2013, https://arxiv.org/pdf/1402.0576). The SPARQL 1.1 OWL 2 Direct Semantics entailment regime goes through ontology entailment, i.e. existentially (https://www.w3.org/TR/sparql11-entailment/).
- Minimal input: `inputs/t3a-anon-assert.ofn` with `q3a-ask-bnode.rq` (ASK { _:b a ex:C }; literal DS reading: no; existential: yes) and `q3a-select-var.rq`; `inputs/t3b-exist.ofn` (`ClassAssertion(ObjectSomeValuesFrom(p D) a)`) with `q3b-ask-bnode.rq` (literal: no; existential: yes) and `q3b-ask-var.rq` (distinguished variable: no).
- Implementations:

| Tool | Version | t3a bnode | t3b bnode | t3b ?y | Reading |
|---|---|---|---|---|---|
| Konclude SPARQL | 0.7.0-1138 | true | **true** | false | query blank nodes existential |
| Openllet SPARQL-DL (Jena 3.13.1) | 2.6.5, default `TREAT_ALL_VARS_DISTINGUISHED=true` | true | **false** | false | query blank nodes distinguished |
| Openllet SPARQL-DL | 2.6.5, option set to false | true | true | false | existential |
| owlready2 native SPARQL after HermiT | 0.51 | match | no match | no match | graph matching over materialised triples |

- Field evidence: none beyond the literature above.
- Impact: DIVERGENT-CONSTRUCTED. No engine follows the literal definition: all answer yes on t3a, where the literal text says no. On t3b the engines disagree among themselves: Konclude yes, Openllet no by default, owlready2 no. Affects anyone who takes Section 2.5 as the specification of conjunctive query answering.

### NOWL-40: Range of query variables (REFUTED)

x-variables occur only in individual positions and y-variables only in the data position of DP(s,u). Since (DP)DP ⊆ ΔI × ΔD and classes and object properties are subsets of ΔI and ΔI × ΔI, a one-sorted reading gives the same answers as a two-sorted one.

### NOWL-41: #S for infinite S (REFUTED)

The cardinality of an infinite set is standard mathematics: "≥ n" holds and "≤ n" fails. No alternative reading is reasonable.

### NOWL-42: "occurs in O1" and imports (REFUTED)

The semantics of an ontology is that of its axiom closure throughout the document (2.3.7), and the restriction speaks of simplicity "in the axiom closure Ax of O". Reading "occurs in O1" over O1's closure is the only reading that fits the stated purpose (decidability of entailment of O1).

### NOWL-43, NOWL-44

ALREADY AUDITED: OWLSTRUCT-2 (Theorem DS1 false) and PROF-2 (`prp-key` on anonymous individuals, `audit/semweb/owl-profiles.md`).

## Tools and versions

| Tool | Version | How obtained / run |
|---|---|---|
| OWL API (parser, OWL2DLProfile, functional writer, shortcut methods) | 5.1.9 and 4.5.29 | 5.1.9 jars from an existing local classpath (`$HOME/minimize/hermit_cp`); 4.5.29 inside ROBOT 1.9.11 `robot.jar` (earlier audit download). Drivers `java/Run.java`, `java/Shortcuts.java` |
| HermiT | 1.4.6.519 (with OWL API 5.1.9), 1.4.5.456 (in ROBOT), owlready2's bundled copy | as above; owlready2 via `java/or2_run.py` |
| Openllet | 2.6.5 (`openllet-dist-2.6.5.jar`, with jaxb-api 2.3.1, javax.activation-api 1.2.0) | OWL API 5.1.9; SPARQL-DL engine with Apache Jena 3.13.1 (archive.apache.org binary), driver `java/OpenlletQuery.java` |
| JFact | 4.0.4 | in ROBOT 1.9.11 |
| ELK | 0.6.0 | in ROBOT 1.9.11 (ignores cardinality, facets and nominals; its "consistent" answers are not evidence) |
| Konclude | v0.7.0-1138, official release `Konclude-v0.7.0-1138-Linux-Docker-Compiled-x64-GCC4.8.4-Static-Qt5.12.10` from https://github.com/konclude/Konclude/releases | `Konclude consistency -w 1 -i F`, `Konclude sparqlfile -w 1 -i F -s Q -o R`, `classification -o`. A locally built Konclude under `$HOME/konclude-build` hung or crashed on trivial inputs and was not used |
| owlready2 | 0.51 | earlier audit venv (Python 3.12) |
| owlrl, rdflib | 7.6.2, 7.6.0 | earlier audit venv; `java/owlrl_t7.py` |
| py-horned-owl (horned-owl) | 3.0.0 | pip into `$DATA/semweb-audit-scratch/newdefects/owl-core/venv`; `java/pyparsers.py` |
| funowl | 0.2.3 | same venv |
| Java | OpenJDK 21.0.11, `-Xmx2g` | |

Exact commands: `semweb_ext/newdefects/owl-core/run.sh`. Raw outputs: `semweb_ext/newdefects/owl-core/out/` (absolute paths replaced by `$DATA`, `$HOME`).

## Not done

- FaCT++: not available (JFact, its Java port, tested instead). Pellet proper (owlready2's bundled copy) not run: it fails under Java 21 (earlier audit); Openllet covers that family.
- No published ontologies were scanned for any of these patterns (inverse of top in cardinalities, duplicate disjointness arguments, anyURI literals with spaces, langRange restrictions, owl:rational with spaces). The only real-data evidence is for NOWL-8: OWL API, funowl and horned-owl writers, the W3C Primer, and horned-owl issues 351 and 374.
- No implementation of the plfn XQuery functions was found (NOWL-26).
- The decidability question for NOWL-2 (whether letting the inverse of top into counting breaks SROIQ decidability) was argued, not proved.
- SPARQL-DL engines other than Konclude and Openllet (SPARQL-OWL / OWL-BGP over HermiT, Stardog, GraphDB, RDFox) were not run.
- No Lean was compiled; the theorems were only read.
