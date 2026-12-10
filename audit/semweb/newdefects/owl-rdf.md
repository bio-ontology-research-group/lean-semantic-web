# OWL 2 Mapping to RDF Graphs and OWL 2 RDF-Based Semantics: audit of translation observations

## Summary

26 observations (11 from `audit/semweb/coverage/owl-rdf-based.md`, 15 from
`audit/semweb/coverage/owl-mapping-rdf.md`).

- Verdicts: CONFIRMED-NORMATIVE 3, CONFIRMED-NARROW 9, KNOWN 2, ALREADY AUDITED 3, REFUTED 9.
- Impact (Part B, where done): UNIFORM-REPAIR 4, DIVERGENT-CONSTRUCTED 3, NO-EFFECT 2, NOT-TESTED 2,
  WRONG-OR-DIVERGENT-REAL 0; typos and refuted/already-audited items had no Part B.

What matters most:

1. **NORDF-1 (RDF-Based Semantics, Table 5.7) is real.** Read as written, the semantic condition for
   datatype restrictions quantifies over every property f1 and every value v1 of the first list cell,
   so owl:topObjectProperty (which relates every individual to every individual) must be a facet and
   every individual a constraining value. With the OWL 2 datatype map every graph containing a
   datatype restriction with at least one facet is unsatisfiable. The Working Group's own approved
   test suite contradicts this: `consistent-dataproperty-disjointness` and `Consistent-dateTime` are
   approved consistency tests for the RDF-Based semantics and contain such restrictions. An earlier
   WG draft named the facet IRIs explicitly; the generalisation to arbitrary f1 ∈ IP introduced the
   bug, unchanged from the 2009 Recommendation into the 2012 edition. Not in the errata. Every tool
   tested (owlrl 6.0.2 and 7.6.2, HermiT, Jena) follows the intended reading.
2. **NORDF-12 (Mapping, 3.2.3 + 3.2.5)**: read as written, every ontology annotation is returned
   twice, once more as an AnnotationAssertion on the ontology IRI. No parser does this (OWL API 4.5.29
   and 5.5.1, py-horned-owl 3.0.0, owlready2 0.51): uniform repair.
3. **Tool divergence on corner cases of the reverse mapping** (NORDF-17, NORDF-7, NORDF-14): for
   `InverseObjectProperties(ObjectInverseOf(p) q)`, OWL API 4 and 5 return different pairs of axioms
   (each with a tautology added), py-horned-owl drops the axiom (the fact that p and q are equivalent
   is lost), and OWL API 4.5.29 does not even write it to RDF. For `owl:AllDisjointClasses ( C C D )`
   owlrl reports an inconsistency (position reading, as in the RDF-Based semantics) while OWL API +
   HermiT collapse the list to a set and find the ontology consistent (known erratum 6 territory).
   Plain literals come back as `"abc"^^xsd:string` in OWL API but as `"abc"` (rdf:PlainLiteral) in
   py-horned-owl (known OWL API issues #172/#174).

Refuted: the "list rule rejects all lists of length ≥ 2" reading (NORDF-13; "maximal" is maximal under
inclusion, so a tail is not a maximal match), plus seven items the translators themselves marked as
not defects or that other text resolves.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NORDF-1 | RDF-Based Semantics, Table 5.7 | Facet premise quantifies over all properties; every faceted datatype restriction unsatisfiable | CONFIRMED-NORMATIVE | Not found; contradicted by approved W3C tests; WG draft shows intended reading | UNIFORM-REPAIR |
| NORDF-2 | RDF-Based Semantics, 4.2 | "otherwise IL("s"^^u) is not in LV" also covers unknown datatype IRIs, unlike RDF Semantics 2004 | CONFIRMED-NORMATIVE (low severity) | Not found | NO-EFFECT |
| NORDF-3 | RDF-Based Semantics, Table 6.2, 6.2 text | `rdf:ObjectProperty` and `owl:subClassOf` typos (informative appendix) | CONFIRMED-NARROW | Not found; typo copied into a published Turtle file | n/a (typo) |
| NORDF-4 | RDF-Based Semantics, Table 5.6 | n-ary owl:onProperties uses undefined tuple membership in ICEXT | CONFIRMED-NARROW | Not found | NOT-TESTED |
| NORDF-5 | RDF-Based Semantics, 5.7 | IF2V is not a function if two facet IRIs denote the same individual | CONFIRMED-NARROW | Not found | NOT-TESTED |
| NORDF-6 | RDF-Based Semantics, 4.2 | Facet-value condition is a condition on D stated on interpretations | REFUTED | — | — |
| NORDF-7 | RDF-Based Semantics, Tables 5.9-5.11 | Repeated classes in disjointUnionOf / AllDisjointClasses forced empty; empty chain = identity | KNOWN (repeated members; erratum 6) | Erratum 6, public-owl-comments 2014; not fixed | DIVERGENT-CONSTRUCTED |
| NORDF-8 | RDF-Based Semantics, 7.2 technical note | `( F , v ) FS` drops the datatype index | CONFIRMED-NARROW | Not found | n/a (editorial, informative) |
| NORDF-9 | RDF-Based Semantics, 7.3 Step 1 | ΔD := LV not disjoint from ΔI | ALREADY AUDITED | audit/semweb/owl-rdf-based.md, "Checked and found sound" | — |
| NORDF-10 | RDF-Based Semantics, Table 4.1 | IR, LV, IP redefined as class extensions | REFUTED | — | — |
| NORDF-11 | RDF-Based Semantics, 8/9 | Comprehension conditions inconsistent | REFUTED (claim is correct) | — | — |
| NORDF-12 | Mapping to RDF, 3.2.3 + 3.2.5 | Ontology annotations also returned as AnnotationAssertions on the ontology node | CONFIRMED-NORMATIVE | Not found | UNIFORM-REPAIR |
| NORDF-13 | Mapping to RDF, 3 (list notation) | List rule read literally rejects every list of length ≥ 2 | REFUTED | — | (shared tails: tools diverge, see details) |
| NORDF-14 | Mapping to RDF, Table 1 / 3 | Reverse direction for plain literals not stated | KNOWN | owlcs/owlapi #172, #174, #19 | DIVERGENT-CONSTRUCTED |
| NORDF-15 | Mapping to RDF, 2.3.1 | List of axiom types with a main triple omits four types | CONFIRMED-NARROW | Not found | NO-EFFECT |
| NORDF-16 | Mapping to RDF, Table 1 (EquivalentClasses) | T(CE2) written twice | CONFIRMED-NARROW | Not found | UNIFORM-REPAIR |
| NORDF-17 | Mapping to RDF, Tables 11 + 16 | InverseObjectProperties(ObjectInverseOf(P) Q) depends on match order | CONFIRMED-NARROW | Not found | DIVERGENT-CONSTRUCTED |
| NORDF-18 | Mapping to RDF, Table 1 | ObjectPropertyAssertion(ObjectInverseOf(P) a b) comes back swapped | REFUTED | — | — |
| NORDF-19 | Mapping to RDF, 3.2.5 | Annotated AnnotationAssertion leaves owl:Axiom triples | ALREADY AUDITED | OWLRDF-1 | — |
| NORDF-20 | Mapping to RDF, 3 | Match removal per match vs per round | ALREADY AUDITED | OWLRDF-2 | — |
| NORDF-21 | Mapping to RDF, Tables 14, 16 | Three typos ("object property expression" for DR, "amd", CE(x) vs *:x) | CONFIRMED-NARROW | Not found | n/a (typo) |
| NORDF-22 | Mapping to RDF, 3.2.5 | "Annotated axioms parsed first" vs blank-node axioms | REFUTED | — | — |
| NORDF-23 | Mapping to RDF, Tables 5, 17 | Table 5 order; "possible necessary side triples" | REFUTED | — | — |
| NORDF-24 | Mapping to RDF, Table 13 | ObjectHasSelf matched by lexical form, cardinalities by value | CONFIRMED-NARROW | Not found | UNIFORM-REPAIR |
| NORDF-25 | Mapping to RDF, Table 13 | Anonymous individuals in ObjectOneOf/ObjectHasValue not parsed | REFUTED | — | — |
| NORDF-26 | Mapping to RDF, 3 / Structural Spec CP 3.1 | AllDecl needs built-in declarations | REFUTED | — | — |

## Details

### NORDF-1: Table 5.7 makes every datatype restriction with a facet unsatisfiable

- Source observation: `coverage/owl-rdf-based.md`, Observation 2.
- Spec text (Section 5.7, Table 5.7, normative, https://www.w3.org/TR/owl2-rdf-based-semantics/):
  "if: s sequence of z1 , … , zn ∈ IR , f1 , … , fn ∈ IP , ( z , d ) ∈ IEXT(I(owl:onDatatype)) ,
  ( z , s ) ∈ IEXT(I(owl:withRestrictions)) , ( z1 , v1 ) ∈ IEXT(f1) , … , ( zn , vn ) ∈ IEXT(fn)
  then: f1 , … , fn ∈ IODP , v1 , … , vn ∈ LV , ( f1 , v1 ) , … , ( fn , vn ) ∈ IFS(d) ,
  ICEXT(z) = ICEXT(d) ∩ IF2V(d)(( f1 , v1 )) ∩ … ∩ IF2V(d)(( fn , vn ))".
- Review. I checked the quantification against the saved text with care. The conventions of
  Section 5 ("Unscoped variables: If no explicit scope is given for a variable "x" … x ∈ IR") give no
  special scope to f1…fn or v1…vn; they occur only in the premise and conclusion of an if-then
  condition, so the only reading is universal: for every z, d, s, z1…zn and every choice of
  properties fk and values vk with (zk, vk) ∈ IEXT(fk), the conclusion holds. The premise does not
  say "fk is a facet" or "the facet triple of zk". Table 5.3 (normative) fixes
  IEXT(I(owl:topObjectProperty)) = IR × IR, so taking n = 1, f1 = I(owl:topObjectProperty) and any
  v1 forces owl:topObjectProperty ∈ IODP, IR ⊆ LV and (I(owl:topObjectProperty), v) ∈ IFS(d) for
  every individual v, i.e. every individual is a constraining value of d. Under the OWL 2 datatype
  map (Section 4.1 requires LV to contain all value spaces, so the strings are individuals) a
  string is not a constraining value of xsd:integer, so the condition cannot hold. (rdf:type with
  v1 = I(rdfs:Resource), or owl:sameAs with v1 = z1, give further unwanted consequences.) The facet
  triple in the list is not even needed: any restriction whose list has one cell triggers it. Text
  against: the prose introduction to 5.7 ("restricting the original datatype by means of a set of
  facet-value pairs") and Table 8.5 make the intent plain, but neither restricts the quantifier in the
  normative table. Verdict CONFIRMED-NORMATIVE: a normative condition that is unsatisfiable on a
  concrete input (`nordf1-d-somevalues-int.ttl`), contradicted by the WG's approved test cases.
- Lean: `t57_every_individual_is_facet_value`, `datatype_restriction_unsat`, `g57_inconsistent`
  (Validation.lean). Faithful: the Table 5.7 field quantifies over an arbitrary list of
  (zk, fk, vk) with fk ∈ IP, exactly as the table; the proof instantiates f1 with
  owl:topObjectProperty via the Table 5.3 row. The only modelling assumption is the hypothesis that
  some data value is not a constraining value of xsd:integer, which holds for the OWL 2 datatype map.
- Prior knowledge: OWL errata page (https://www.w3.org/2001/sw/wiki/OWL_Errata, 9 entries, none on
  the RDF-Based Semantics); the 2009 Recommendation has the same table
  (https://www.w3.org/TR/2009/REC-owl2-rdf-based-semantics-20091027/). The WG wiki draft
  https://www.w3.org/2007/OWL/wiki/FullSemanticsDatatypeRestrictions.html wrote the premise with
  named facet IRIs, "(y_1, v_1) ∈ EXT_I(S_I(xsd:facet_1)), …", i.e. the intended reading; the
  generalisation to fk ∈ IP lost that restriction. The W3C OWL 2 test cases
  (https://www.w3.org/2009/11/owl-test/all.rdf) contain two Approved ConsistencyTests with semantics
  DIRECT and RDF-BASED that use faceted restrictions: `consistent-dataproperty-disjointness`
  (xsd:integer, minInclusive/maxInclusive 18) and `Consistent-dateTime` (xsd:dateTime, minInclusive
  / maxInclusive). Under the literal Table 5.7 both are RDF-Based inconsistent. Web search for an
  erratum or mailing-list report: none found. The Schneider-Sutcliffe first-order translation of
  OWL 2 Full (https://arxiv.org/abs/1108.0155) was not checked line by line.
- Minimal input: `semweb_ext/newdefects/owl-rdf/nordf1-d-somevalues-int.ttl` (intended: `:q a :RE`;
  literal: inconsistent, and e.g. `owl:topObjectProperty a owl:DatatypeProperty`, `:q a rdfs:Literal`);
  `nordf1-c-somevalues.ttl` (string facets); `nordf1-w3c-*.ofn` (the two W3C tests).
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | owlrl (OWLRL_Extension, datatype restrictions) | 7.6.2 / rdflib 7.6.0; 6.0.2 / rdflib 6.3.2 | derives `:q a :RE`, no error, none of the literal-reading consequences (intended reading) |
  | HermiT via ROBOT | ROBOT 1.9.11 | `ClassAssertion(:RE :q)`, consistent (Direct Semantics, intended) |
  | ELK, Whelk via ROBOT | ROBOT 1.9.11 | no inference (no datatype restriction support) |
  | Jena OWL micro/mini/full rule reasoners | 5.2.0 | valid, no inference (no support) |
  | W3C OWL 2 test suite | 2009 approved | two RDF-Based consistency tests with faceted restrictions |

  Side finding: owlrl 7.6.2 fails on any restriction with a string facet (minLength etc.):
  `RestrictedDatatype.py` compares `facet == RDF.langRange`, and rdflib's closed RDF namespace raises
  "term 'langRange' not in namespace", so `nordf1-c-somevalues.ttl` yields no `:q a :RE`
  (`nordf1-owlrl-entailment.out`). The same happens with owlrl 6.0.2/rdflib 6.3.2. Not found in the
  OWL-RL issue tracker.
- Field evidence: no user report found. No RDF-Based (OWL 2 Full) reasoner that implements Table 5.7
  literally is available.
- Impact: UNIFORM-REPAIR. Every implementation and the WG test suite use the intended reading; the
  defect affects anyone building an OWL 2 Full reasoner or a formalisation directly from the table.

### NORDF-2: Section 4.2 puts literals with unknown datatype IRIs outside LV

- Source observation: `coverage/owl-rdf-based.md`, Observation 1.
- Spec text (4.2, normative): "IL("s"^^u) = L2V(d)(s), provided that d is a datatype of D, IS(u) = d,
  and s is in the lexical space LS(d); otherwise IL("s"^^u) is not in LV." RDF Semantics 2004 5.1:
  "if <aaa,x> is in D then for any typed literal "sss"^^ddd in V with I(ddd) = x, if sss is in the
  lexical space of x then IL("sss"^^ddd) = L2V(x)(sss), otherwise IL("sss"^^ddd) is not in LV", and
  "Typed literals whose type is not in the datatype map of the interpretation are treated as before,
  i.e. as denoting some unknown thing" (https://www.w3.org/TR/2004/REC-rdf-mt-20040210/).
- Review: the RDF-Based paragraph opens "From the RDF Semantics specification …" and says a
  D-interpretation must meet the RDF Semantics' conditions, so it presents itself as a restatement;
  but its "otherwise" also covers u not denoting a datatype of D, which RDF Semantics leaves open.
  Consequence: `ex:a rdfs:label "s"^^ex:dt` (rdfs:label ⊆ IR × LV, Table 5.3) forces ex:dt to denote
  one of the datatypes of D whose lexical space contains "s", hence entails
  `ex:dt rdf:type rdfs:Datatype`; under RDF Semantics 2004 it does not. The two readings (the
  restatement, the referenced definition) give different entailments on a concrete graph, so
  CONFIRMED-NORMATIVE; but the intended reading (follow RDF Semantics) is evident and the effect only
  shows in entailments about datatype IRIs, so severity is low.
- Lean: `unknown_datatype_literal` with `DConds.IL_unknown`. Faithful (it is slightly weaker than the
  text: it drops the lexical-space clause, which only makes the proved consequence more robust).
- Prior knowledge: errata page, web search: nothing. RDF 1.1 Semantics changed the treatment of
  unrecognised datatypes, but the RDF-Based Semantics still refers to RDF 2004.
- Minimal input: `nordf2-unknown-datatype.ttl`.
- Implementations: owlrl 7.6.2 and Jena 5.2.0 (rdfs, OWL mini, OWL full) do not derive
  `ex:dt rdf:type rdfs:Datatype` and report no problem (`nordf2.out`). These are incomplete rule
  reasoners, so their silence does not show a choice of reading.
- Field evidence: literals with datatypes outside the OWL 2 map used as values of annotation or
  datatype properties are common (for example GeoSPARQL's `geo:wktLiteral`), but I found no reasoner
  or report that hits the stronger condition.
- Impact: NO-EFFECT (no implementation of this part of the RDF-Based semantics).

### NORDF-3: Section 6 typos (rdf:ObjectProperty, owl:subClassOf)

- Source: `coverage/owl-rdf-based.md`, Observation 5. Section 6 is "Appendix: Axiomatic Triples
  (Informative)"; Table 6.2 has "owl:topObjectProperty rdf:type rdf:ObjectProperty ." and 6.2's prose
  says "C1 owl:subClassOf C2". CONFIRMED-NARROW (informative typos; not in errata). Lean
  `table6_derivable` shows it is the only non-derivable triple of Tables 6.1-6.5.
- Field note (no Part B required): the typo has been copied into a published Turtle transcription of
  the axiomatic triples, `owl2spec.ttl` in https://github.com/davidvlaminck/OTLToShacl (line 197,
  `owl:topObjectProperty rdf:type rdf:ObjectProperty .`, last changed 2023-01-04).

### NORDF-4: Table 5.6, n-ary owl:onProperties uses undefined tuple membership

- Source: Observation 3. Text: "ICEXT(z) = { x | ∃ y1 , … , yn : ( x , yk ) ∈ IEXT(pk) for each
  1 ≤ k ≤ n and ( y1 , … , yn ) ∈ ICEXT(c) }"; ICEXT(c) is a set of individuals, and no tuple
  extension is defined. The feature is explicitly optional ("Implementations are not required to
  support the semantic conditions for owl:onProperties, but MAY support them in order to realize
  n-ary dataranges with arity ≥ 2"), and OWL 2 defines no n-ary data ranges. CONFIRMED-NARROW.
- Lean: modelled by a parameter `tupleExt`; not a claim of a defect beyond the undefined notion.
- Impact: NOT-TESTED: no implementation supports n-ary data ranges.

### NORDF-5: IF2V is not a function when two facet IRIs co-denote

- Source: Observation 4. Text: "IF2V(d)(( I(F) , v )) := F2V(d)(( F , v ))". Nothing in the
  RDF-Based semantics makes I(xsd:minInclusive) ≠ I(xsd:maxInclusive), so for interpretations that
  identify them the definition assigns two different sets to one argument. Either such
  interpretations are tacitly excluded (then every graph entails
  `xsd:minInclusive owl:differentFrom xsd:maxInclusive`, a hidden consequence) or IF2V is a relation;
  the text does not say. Real but only matters for graphs or interpretations that equate facet IRIs.
  CONFIRMED-NARROW.
- Lean: `IF2V` modelled as a relation (union over names); a modelling choice, no theorem claims more.
- Impact: NOT-TESTED: owlrl matches facets by IRI (`RestrictedDatatype.py`), which is the IRI-based
  reading; no implementation reasons with sameAs between facet IRIs.

### NORDF-6: facet-value condition stated on interpretations

- Source: Observation 6. Section 4.1 already says that for the OWL 2 datatype map "it is ensured
  that there are datatypes available for all the facet values". The 4.2 condition only excludes
  (by having no interpretations) extended datatype maps that violate this, which is a plausible
  intended well-formedness requirement. No conformant input reads differently. REFUTED.

### NORDF-7: repeated classes in disjointness lists; empty property chains

- Source: Observation 7.
- Spec text: Tables 5.9 and 5.10 state disjointness for list positions j ≠ k (e.g. "ICEXT(cj) ∩
  ICEXT(ck) = ∅ for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k"), so a class occurring twice
  must be empty. Table 5.11 with n = 0 gives the identity (reflexivity).
- Review: the empty chain is the mathematically natural reading and is outside OWL 2 DL
  (ObjectPropertyChain needs at least two properties): not a defect. The repeated-member case is the
  known problem behind OWL 2 erratum 6 ("Error/infelicity in syntactic constructs taking a set of
  arguments", Patel-Schneider): the Structural Specification treats the arguments as a set, so the
  Direct Semantics drops the repeat, while the RDF-Based semantics (list positions) makes the class
  empty. KNOWN.
- Prior knowledge: https://www.w3.org/2001/sw/wiki/OWL_Errata (entry 6, no status);
  https://lists.w3.org/Archives/Public/public-owl-comments/2014Apr/0000.html,
  https://lists.w3.org/Archives/Public/public-owl-comments/2014Apr/0001.html (Motik: a repeated class
  is not a valid structural construct), https://lists.w3.org/Archives/Public/public-owl-comments/2014Aug/0001.html
  (added to the errata list). Not fixed (no new edition).
- Minimal input: `nordf7-dup-disjoint.ttl` (`owl:AllDisjointClasses ( C C D )`, `x a C`),
  `nordf7-dup-disjointunion.ttl` (`A owl:disjointUnionOf ( C C )`, `x a A`).
- Implementations:

  | Tool | Version | AllDisjointClasses (C C D) + x a C | disjointUnionOf (C C) + x a A |
  |---|---|---|---|
  | owlrl (RL, RL+extras, RDFS+RL) | 7.6.2 | inconsistent ("Disjoint classes C and C have a common individual x") | no error (disjointUnionOf not in OWL 2 RL) |
  | OWL API parse | 4.5.29, 5.5.1 | `DisjointClasses(C D)` (repeat dropped) | `DisjointUnion(A C)` |
  | HermiT via ROBOT | 1.9.11 | consistent | consistent |
  | Jena OWL rule reasoners | 5.2.0 | valid | valid |
- Field evidence: not searched in published ontologies; none found in issue trackers.
- Impact: DIVERGENT-CONSTRUCTED: an OWL 2 RL / RDF-Based tool (owlrl) and a DL toolchain
  (OWL API + HermiT) give opposite consistency answers on the same file.

### NORDF-8: Section 7.2 technical note drops the datatype index

- Source: Observation 8. Informative note; "( F , v ) FS := F2V(d)(( F , v ))" omits d, which the
  Direct Semantics' ⋅FS needs when two datatypes share a facet-value pair. CONFIRMED-NARROW
  (editorial, informative). No Part B.

### NORDF-9: Section 7.3 Step 1 domains overlap

- ALREADY AUDITED: `audit/semweb/owl-rdf-based.md`, "Checked and found sound", Correspondence Theorem
  note on Step 1 (`rdfbased_lv_not_disjoint`).

### NORDF-10 and NORDF-11

- Observation 10 (Table 4.1 agrees with the tuple components) and Observation 11 (the
  comprehension-condition inconsistency claim is correct) are recorded by the translator as "no
  defect". REFUTED as defects.

### NORDF-12: ontology annotations are also parsed as annotation assertions

- Source: `coverage/owl-mapping-rdf.md`, Observation 1.
- Spec text (https://www.w3.org/TR/owl2-mapping-to-rdf/, normative): 3.2.3 "Let x be the node that
  was matched in G to *:x or _:x according to the patterns from Table 4; then, ANN(x) determines the
  set of ontology annotations of OG." 3.2.5 "Next, for each blank node or IRI x such that x ∉ RIND,
  and for each annotation Annotation( annotation1 ... annotationn AP y ) ∈ ANN(x) … the following
  annotation assertion is added to OG: AnnotationAssertion( annotation1 ... annotationn AP x y )".
  Table 8 adds to RIND only nodes typed owl:Axiom, owl:Annotation, owl:AllDisjointClasses,
  owl:AllDisjointProperties, owl:AllDifferent, owl:NegativePropertyAssertion.
- Review: nothing removes the header node from the 3.2.5 loop or empties ANN(x) after 3.2.3; RIND is
  explicitly the only exclusion. Section 3 requires conforming parsers to produce results
  "structurally equivalent to the ones defined", so the literal result (ontology annotation plus an
  AnnotationAssertion on the ontology IRI, or on a blank node for an anonymous ontology) differs
  from what every parser returns. The Section 1 claim (logical equivalence) survives because
  annotations carry no Direct-Semantics meaning. CONFIRMED-NORMATIVE (structurally different parse
  results on a concrete input), with an obvious intended reading.
- Lean: `ontAnn_literal_adds_assertion`, `ontAnn_literal_not_roundtrip` (and the
  `skipHeaderAssertions` variant that round-trips). Faithful to the text.
- Prior knowledge: errata page, web search, OWL API issues: nothing found.
- Minimal input: `nordf12-ontology-annotation.ttl`, `nordf12-anon-ontology-annotation.ttl`.
- Implementations:

  | Tool | Version | Result |
  |---|---|---|
  | OWL API | 4.5.29 (ROBOT 1.9.11), 5.5.1 | ontology annotation only, no AnnotationAssertion |
  | py-horned-owl | 3.0.0 | named ontology: OntologyAnnotation only; anonymous ontology: annotation dropped altogether |
  | owlready2 | 0.51 | stored as ontology metadata, no individual |
- Field evidence: none found.
- Impact: UNIFORM-REPAIR (side finding: py-horned-owl loses annotations of anonymous ontologies).

### NORDF-13: list rule "rejects every list of length ≥ 2"

- Source: Observation 2. Text (Section 3): "it MUST NOT be possible to match the list pattern to two
  maximal subsets of G such that some list variable in the first pattern instance is matched to the
  same node as some … variable in the second pattern instance. This is necessary in order to detect
  malformed lists such as lists with internal cycles, lists that share tails, and lists that cross."
- Review: the translator's reading treats every tail as a "maximal" match. But a tail's triples are a
  proper subset of the triples matched from the head, so the tail is not a maximal subset under
  inclusion; with that reading the rule rejects exactly shared tails and crossing lists, as its
  stated purpose says. The earlier audit read it the same way. REFUTED.
- Note (observed, not required): on two lists sharing a tail (`nordf13-list-sharedtail.ttl`), which
  the rule is meant to reject, tools disagree: OWL API 4.5.29 and 5.5.1 return `E ≡ ObjectUnionOf(X)`
  (list silently truncated; the meaning changes), py-horned-owl drops E's axiom, owlready2 returns
  `E ≡ X | C | D`. None rejects.

### NORDF-14: reverse direction of the plain-literal rows

- Source: Observation 3. Table 1 maps "abc@"^^rdf:PlainLiteral to "abc" and "abc@langTag"^^
  rdf:PlainLiteral to "abc"@langTag; Section 3 copies literals from G without saying how an RDF plain
  literal becomes a structural literal. The Structural Specification's abbreviation ("literals whose
  datatype is rdf:PlainLiteral can be abbreviated … as plain RDF literals") suggests the inverse of
  Table 1; under RDF 1.1, where "abc" is "abc"^^xsd:string, the last row of Table 1 gives
  "abc"^^xsd:string instead. Both denote the same data value.
- Prior knowledge: KNOWN in OWL API: https://github.com/owlcs/owlapi/issues/172 ("OWL 2 is not
  compatible with RDF 1.1"), https://github.com/owlcs/owlapi/issues/174 ("Default datatype to
  plainLiteral"), https://github.com/owlcs/owlapi/issues/19. Not addressed in the OWL 2 documents.
- Minimal input: `nordf14-lit-plain.ttl`.
- Implementations: OWL API 4.5.29 and 5.5.1 return `"abc"^^xsd:string` (and the same for
  `"def"^^xsd:string`); py-horned-owl 3.0.0 returns SimpleLiteral `"abc"` (rdf:PlainLiteral) for both
  `"abc"` and `"def"^^xsd:string`; both keep `"abc"@en`.
- Impact: DIVERGENT-CONSTRUCTED (structural only: different functional-syntax output and structural
  diffs; no semantic difference).

### NORDF-15: 2.3.1 list of axiom types is incomplete

- Source: Observation 4. The general first sentence of 2.3.1 ("If the row of Table 1 corresponding to
  the type of ax' contains a single main triple …") covers SubAnnotationPropertyOf,
  AnnotationPropertyDomain/Range and DatatypeDefinition; only the following enumerating sentence
  omits them. CONFIRMED-NARROW (editorial).
- Minimal input: `nordf15-annprop-axioms.ofn`. OWL API 4.5.29/5.5.1 write all four with owl:Axiom
  reification; OWL API 4, 5 and py-horned-owl 3.0.0 read all four back with their annotations
  (`nordf15-*.out`). Impact: NO-EFFECT.

### NORDF-16: T(CE2) appears twice in the EquivalentClasses row

- Source: Observation 5. Read as two invocations, a complex middle operand would be emitted twice
  with different blank nodes; the intended reading (one translation per operand) is evident.
  CONFIRMED-NARROW.
- Minimal input: `nordf16-equiv3.ofn` (`EquivalentClasses(A ObjectSomeValuesFrom(p B) C)`).
  OWL API 4.5.29 and 5.5.1 write `A ≡ C`, `C ≡ [restriction]`; py-horned-owl 3.0.0 writes `A ≡ C`,
  `A ≡ [restriction]` (`nordf16-equiv3-write.out`, `nordf16-17-horned-write.out`). Each writer
  emits the restriction once and avoids the chained layout of Table 1. Impact: UNIFORM-REPAIR.

### NORDF-17: InverseObjectProperties( ObjectInverseOf( P ) Q ) depends on match order

- Source: Observation 6. T gives `_:b owl:inverseOf P` and `_:b owl:inverseOf Q`; both match Table 11
  ("_:x owl:inverseOf *:y"), so OPE(_:b) is ObjectInverseOf(P) or ObjectInverseOf(Q), and the other
  triple is parsed by Table 16 as the axiom. Both results are logically equivalent (P ≡ Q), but the
  structural result is not determined. CONFIRMED-NARROW (harmless nondeterminism in the text).
- Lean: `invprops_inverse_first` (one order only; the other order is not explored).
- Minimal input: `nordf17-invprops.ttl` (the two triples), `nordf17-invprops-forward.ofn`.
- Implementations:

  | Tool | Version | Parse of the two triples | Write of the axiom |
  |---|---|---|---|
  | OWL API | 4.5.29 | `InverseObjectProperties(p ObjectInverseOf(q))` and tautology `InverseObjectProperties(q ObjectInverseOf(q))` | writes nothing for the axiom (dropped) |
  | OWL API | 5.5.1 | `InverseObjectProperties(ObjectInverseOf(p) q)` and tautology `InverseObjectProperties(ObjectInverseOf(p) p)` | `[ owl:inverseOf p, q ]` |
  | py-horned-owl | 3.0.0 | nothing (axiom lost) | cannot parse the axiom in functional syntax |
  | owlready2 | 0.51 | no inverse recorded | — |
- Field evidence: no issue found in owlcs/owlapi or horned-owl trackers.
- Impact: DIVERGENT-CONSTRUCTED. The divergence comes from implementation bugs around this pattern
  rather than from the spec's nondeterminism itself; py-horned-owl and OWL API 4 (on writing) lose
  the axiom's meaning.

### NORDF-18: ObjectPropertyAssertion with ObjectInverseOf comes back swapped

- Source: Observation 7. Table 1 translates it to `a2 OP a1`; Section 1 claims only logical
  equivalence, which holds. REFUTED.

### NORDF-19 and NORDF-20

- ALREADY AUDITED: OWLRDF-1 and OWLRDF-2 in `audit/semweb/owl-rdf-based.md`, re-stated as
  `owlrdf1_leftover` and `owlrdf2_leftover_four`.

### NORDF-21: typographical slips in Tables 14 and 16

- Confirmed in the saved text: Table 14 header "then DR(_:x) is set to this object property
  expression"; Table 16 DatatypeDefinition condition "DR(*:x) ≠ ε amd DR(y) ≠ ε"; Table 16
  DisjointUnion row uses `*:x` in the pattern and result but "CE(x) ≠ ε" in the condition.
  CONFIRMED-NARROW (editorial), not in errata.

### NORDF-22: "annotated axioms parsed first" and blank-node axioms

- Resolved by the text just before it (3.2.5): "In case of the patterns for owl:AllDisjointClasses,
  owl:AllDisjointProperties, owl:AllDifferent, and owl:NegativePropertyAssertion, axiom annotations
  are defined by ANN(_:x). For all other axioms, axiom annotations are obtained by additionally
  matching patterns from Table 17". REFUTED.

### NORDF-23: Table 5 application order; "possible necessary side triples"

- "Side triples" is defined in 2.3.1 ("the other triples from the corresponding row of Table 1 —
  called side triples"). For Table 5 I checked every pair of rows: each removed triple that is a
  premise of another row (owl:Class, rdfs:Class) is removed in either order through another row, so
  sequential and all-at-once application give the same G. REFUTED.

### NORDF-24: ObjectHasSelf matched by lexical form, cardinalities by value

- Source: Observation 13. Table 13 writes `_:x owl:hasSelf "true"^^xsd:boolean`, while Section 3
  says "NN_INT(n) can be matched to any literal whose value n is a nonnegative integer". Read
  literally, `"1"^^xsd:boolean` (same value) does not match. The intent (value-based) is likely but
  not stated. CONFIRMED-NARROW.
- Minimal input: `nordf24-hasself.ttl` (hasSelf with `"true"^^xsd:boolean`, `"1"^^xsd:boolean`,
  plain `"true"`; maxCardinality with `"01"^^xsd:nonNegativeInteger`, `"1"^^xsd:integer`, plain `"1"`).
- Implementations: OWL API 4.5.29 and 5.5.1, py-horned-owl 3.0.0 and owlready2 0.51 all parse all
  six as ObjectHasSelf / max-cardinality 1, including the plain-string forms that no reading allows.
- Impact: UNIFORM-REPAIR (value-based, and more lenient than either reading).

### NORDF-25 and NORDF-26

- Observation 14 (anonymous individuals in ObjectOneOf/ObjectHasValue not parsed: outside OWL 2 DL
  by Structural Specification 11.2) and Observation 15 (AllDecl needs the built-in declarations of
  CP 3.1) are recorded by the translator as not defects. REFUTED.

## Tools and versions

- owlrl 7.6.2 with rdflib 7.6.0, owlrl 6.0.2 with rdflib 6.3.2, owlready2 0.51 (Python 3.12.12
  venvs); py-horned-owl 3.0.0 (venv of the earlier audit).
- OWL API 4.5.29 (as bundled in ROBOT 1.9.11), OWL API 5.5.1 (distribution jar with rdf4j 5.1.3 and
  commons-rdf-api 0.5.0); ROBOT 1.9.11 with HermiT, ELK, Whelk; Apache Jena 5.2.0 (OWL micro, mini,
  full and RDFS rule reasoners); OpenJDK 21.0.11.
- W3C OWL 2 test cases, https://www.w3.org/2009/11/owl-test/all.rdf (unpacked copy).
- Commands and wrappers: `semweb_ext/newdefects/owl-rdf/COMMANDS.txt`, `run_owlrl.py`,
  `query_owlrl.py`, `run_jena.sh` (`JenaProbe.java`), `run_owlapi.sh` (`OwlProbe.java`),
  `horned_probe.py`, `horned_write.py`, `owlready_probe.py`, `owlready_classes.py`.

## Not done

- No OWL 2 Full / RDF-Based reasoner implementing Tables 5.x is freely installable; GraphDB and
  RDFox skipped as instructed. NORDF-1/2/4/5 are therefore tested only against rule reasoners,
  Direct-Semantics reasoners and the WG test suite.
- Openllet via ROBOT is not available in ROBOT 1.9.11 ("unknown reasoner: openllet"); not run
  separately.
- Jena's ontology API (jena-ontapi) structural view was not tested for the Mapping items.
- Published ontologies were not scanned for repeated members in disjointness lists (NORDF-7),
  shared list tails (NORDF-13) or InverseObjectProperties with an inverse (NORDF-17).
- The public-owl-comments archive was searched by web search only, not read in full; the
  Schneider-Sutcliffe OWL 2 Full axiomatisation was not checked for Table 5.7.
- No Lean files were compiled.
