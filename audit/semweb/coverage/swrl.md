# SWRL: A Semantic Web Rule Language Combining OWL and RuleML: Lean translation coverage

## Documents

| Document | Version | URL | Saved file |
|---|---|---|---|
| SWRL: A Semantic Web Rule Language Combining OWL and RuleML | W3C Member Submission, 21 May 2004 | https://www.w3.org/submissions/SWRL/ | `$DATA/semweb-audit-scratch/full/swrl/src/swrl.html` (text: `swrl.txt`) |
| swrlx.xsd (XML schema, linked from Section 5) | SWRL 0.6 | https://www.w3.org/submissions/SWRL/swrlx.xsd | `.../src/swrlx.xsd` |
| swrl.owl (OWL ontology, linked from Section 6) | 1.1 2004/05/21 | https://www.w3.org/submissions/SWRL/swrl.owl | `.../src/swrl.owl` |
| XQuery 1.0 and XPath 2.0 Functions and Operators (source of Section 8) | W3C Working Draft, 23 July 2004 | https://www.w3.org/TR/2004/WD-xpath-functions-20040723/ | `$DATA/semweb-audit-scratch/full/swrl/complete/src/` |
| XML Schema Part 2: Datatypes (Appendix E, durations and dateTimes) | W3C Recommendation | https://www.w3.org/TR/xmlschema-2/ | same directory |
| RFC 3986 (section 5, reference resolution) | IETF STD 66, January 2005 | https://www.rfc-editor.org/rfc/rfc3986 | same directory (`rfc3986.txt`) |
| swrl.rdf (RDF Schema, linked from Section 6) | 1.1 2004/05/21 | https://www.w3.org/submissions/SWRL/swrl.rdf | `.../src/swrl.rdf` |

No errata page exists (https://www.w3.org/submissions/SWRL/errata.html returns 404). The document is a Member Submission: its section 8 and the schemas are part of the submission; the linked schema files are used only for element and property names.

## Summary

Inventory: 194 items. Status: 162 full, 5 simplified, 18 parameter, 3 omitted, 6 informative.

Lean: 4,657 lines in ten files (`Owl2Verify/SemWeb/Full/Swrl.lean` 28, `Swrl/Numeric.lean` 239, `Swrl/Calendar.lean` 549, `Swrl/Uri.lean` 205, `Swrl/Builtins.lean` 990, `Swrl/BuiltinChecks.lean` 182, `Swrl/Core.lean` 917, `Swrl/Concrete.lean` 487, `Swrl/XmlSyntax.lean` 589, `Swrl/RdfSyntax.lean` 462), 59 theorems and 194 `example`s, no `sorry`, no `axiom`, no `native_decide`. All ten files compile with zero errors. `#print axioms` on the main theorems: only `propext`, `Classical.choice`, `Quot.sound`.

Three most important limits:
1. The OWL layer SWRL sits on (descriptions, axioms, interpretations; OWL S&AS) is a minimal fragment written for this module, not the full OWL semantics; entailment is relative to it. The OWL XML and OWL RDF syntaxes are read only for that fragment.
2. All 79 built-ins have their stated relation, with the cited XQuery/XPath definitions transcribed (exact rationals, date/time/duration arithmetic of XML Schema Appendix E, RFC 3986). What stays a parameter is only: `xsd:float` and `xsd:double` arithmetic, `sin`/`cos`/`tan`, non-integer powers, values of unknown datatypes (`External.rel`), and the regular-expression dialect, the Unicode case mapping and the implicit timezone (`Context`).
3. The XML and RDF syntaxes are recognised and translated at the level of XML trees and RDF graphs; XML and RDF/XML text parsing is not modelled, and the translation to the abstract syntax, which the text states only through examples, is an evident one.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Rule reading: antecedent implies consequent; conjunction of atoms | `Interp.SatRule`, `Binding.SatAntecedent`, `Binding.SatConsequent` | full |  |
| 1 | Empty antecedent trivially true, empty consequent trivially false | `SatRule_empty_antecedent`, `SatRule_empty_consequent`, `SatRule_empty_empty_false` | full | proved |
| 1 | Lloyd-Topor split of conjunctive consequents into atomic rules (claimed 'easily') | `Interp.SatRule_split` | full | proved for non-empty consequents |
| 1 | Atom forms C(x), P(x,y), sameAs, differentFrom | `Atom` | full |  |
| 1 | Claim: OWL DL extended with rules is undecidable | - | omitted | stated claim, not proved (see below) |
| 2 | Namespace table (rdf, rdfs, xsd, owl) | `section2Namespaces`, `rdfNS`, `rdfsNS`, `xsdNS`, `owlNS`, `owlThing` | full | second correction pass: the four rows of the table transcribed and checked (`RdfSyntax.lean`) |
| 2 | EBNF notation conventions | (Lean inductive types) | full |  |
| 2.1 | axiom ::= rule | `Axiom.rule` | full |  |
| 2.1 | rule ::= 'Implies(' [URIreference] {annotation} antecedent consequent ')' | `Rule` | full | text says 'set of atoms', grammar says sequence: sequence kept; `SatAntecedent_perm` shows order is irrelevant |
| 2.1 | antecedent ::= 'Antecedent(' {atom} ')' | `Antecedent` | full | possibly empty list |
| 2.1 | consequent ::= 'Consequent(' {atom} ')' | `Consequent` | full | possibly empty list |
| 2.1 | atom ::= description '(' i-object ')' | `Atom.description` | full |  |
| 2.1 | atom ::= dataRange '(' d-object ')' | `Atom.dataRange` | full |  |
| 2.1 | atom ::= individualvaluedPropertyID '(' i-object i-object ')' | `Atom.individualvaluedProperty` | full |  |
| 2.1 | atom ::= datavaluedPropertyID '(' i-object d-object ')' | `Atom.datavaluedProperty` | full |  |
| 2.1 | atom ::= sameAs '(' i-object i-object ')' | `Atom.sameAs` | full |  |
| 2.1 | atom ::= differentFrom '(' i-object i-object ')' | `Atom.differentFrom` | full |  |
| 2.1 | atom ::= builtIn '(' builtinID {d-object} ')'; builtinID ::= URIreference | `Atom.builtIn` | full | any URI, not only swrlb, as in the text |
| 2.1 | i-object ::= i-variable | individualID | `IObject` | full |  |
| 2.1 | d-object ::= d-variable | dataLiteral | `DObject`, `DataLiteral` | full | dataLiteral from OWL S&AS (typed or plain literal) |
| 2.1 | i-variable ::= 'I-variable(' URIreference ')' | `IVariable` | full |  |
| 2.1 | d-variable ::= 'D-variable(' URIreference ')' | `DVariable` | full |  |
| 2.1 | Safety: only variables of the antecedent occur in the consequent | `Rule.Safe`, `Atom.ivars`, `Atom.dvars` | full | as a predicate, not enforced by the type (the text calls it a condition) |
| 2.1 | OWL Lite: class atoms may be restricted to class names | `Atom.OwlLite` | full |  |
| 2.1 | Property/description/data range of an atom must be of the right kind (prose 'where C is an OWL description ... P is an OWL property') | `Atom.WellTyped`, `Rule.WellFormed`, `Vocabulary` | simplified | OWL DL typing of names is delegated to OWL S&AS; the vocabulary of declared names (`Vocabulary`) is the explicit argument of `Rule.WellFormed`. Status simplified: a fixed OWL fragment, not an explicit argument. |
| 2.1 | Rule URI reference and annotations: no semantic effect | `Interp.SatRule_name_irrelevant` | full | proved (rfl) |
| 2.1 | Claim: sameAs/differentFrom are syntactic sugar, no added expressive power | - | omitted | stated claim, not proved; only `sameAs_differentFrom_complement` proved |
| 2.1 | Claim: safety does not restrict expressive power | - | omitted | stated claim, not proved |
| 2.1 | OWL abstract syntax base: description, dataRange, annotation, axioms and facts, ontology | `Description`, `DataRange`, `Annotation`, `OwlAxiom`, `Ontology` | simplified | OWL S&AS is another specification; `Description`, `DataRange`, `Annotation`, `OwlAxiom`, `Ontology` are the fragment on which the SWRL part is defined (named, boolean, oneOf, property restrictions; subClass, equivalent, disjoint, property axioms, facts). Status simplified: a fixed OWL fragment, not an explicit argument. |
| 2.2 | Human readable syntax 'antecedent => consequent' with ?x variables | - | informative | The text says it is informal ('neither an exact syntax nor a mapping'); the examples in Section 4 are in abstract syntax. |
| 2.2 | Functional notation ?x = op:numeric-add(3,?z) for functional built-ins | `Atom.functionalForm` | full | as the translation to a builtIn atom |
| 3.1 | Abstract OWL interpretation I = <R, EC, ER, L, S, LV> | `Interp`, `Interp.WF` | simplified | The OWL interpretation is delegated to OWL S&AS (one EC for classes and datatypes, as in the text); `Interp` is the structure the SWRL semantics is stated over and `Interp.WF` carries the OWL conditions of the fragment. Status simplified: a fixed OWL fragment, not an explicit argument. |
| 3.1 | Extension of EC to descriptions and data ranges | `Interp.dext`, `Interp.rext` | simplified | OWL S&AS semantics of descriptions and data ranges is delegated; `Interp.dext`, `Interp.rext` give it for the constructors of `Description`. Status simplified: a fixed OWL fragment, not an explicit argument. |
| 3.1 | Datatype map augmented with built-in relations (tuples) | `Interp.D`, `Interp.ImplementsSwrlb`, `swrlbMap` | parameter | datatype map is a field; the Section 8 reading is `ImplementsSwrlb`; `swrlbMap_implements` shows it exists for every value map |
| 3.1 | Suggestion: implement the Section 8 built-ins for implemented datatypes | `Interp.ImplementsSwrlb`, `standardLex` | informative | A suggestion (no requirement); the lexical maps of the implemented datatypes are given by `standardLex`, other datatypes become `ext` values. |
| 3.1 | Binding B(I): extends I, S maps i-variables into EC(owl:Thing), L maps d-variables into LV | `Binding`, `Binding.S`, `Binding.L`, `Binding.S_indiv`, `Binding.L_lit` | full | A binding is the interpretation plus the variable maps `S` (i-variables into EC(owl:Thing)) and `L` (d-variables into LV); i-variables and individual names are separate namespaces (Observation 5). |
| 3.1 | Table row C(x): S(x) in EC(C) | `Binding.SatAtom` (description) | full |  |
| 3.1 | Table row D(z): S(z) in EC(D) | `Binding.SatAtom` (dataRange) | full | The satisfaction condition is `L(z)` in EC(D) because z is a data variable or value (Observation 1: `S(z)` as written is not defined on data objects). |
| 3.1 | Table row P(x,y): <S(x),S(y)> in ER(P) | `Binding.SatAtom` (individualvaluedProperty) | full |  |
| 3.1 | Table row Q(x,z): <S(x),L(z)> in ER(Q) | `Binding.SatAtom` (datavaluedProperty) | full |  |
| 3.1 | Table row sameAs(x,y): S(x) = S(y) | `Binding.SatAtom` (sameAs) | full |  |
| 3.1 | Table row differentFrom(x,y): S(x) /= S(y) | `Binding.SatAtom` (differentFrom) | full |  |
| 3.1 | Table row builtIn(r,z1..zn): <S(z1)..S(zn)> in D(f) | `Binding.SatAtom` (builtIn) | full | The satisfaction condition uses `D(r)` and `L(zi)` (Observation 2: `S(zi)` and `D(f)` as written are not defined for data objects and built-in names). |
| 3.1 | Built-ins need not have fixed arity; wrong arity is unsatisfiable, not an error | `builtinCore_wrong_arity`, `builtinRel_wrong_arity` | full | proved for the concrete built-ins |
| 3.1 | Binding satisfies an antecedent iff it is empty or every atom holds | `Binding.SatAntecedent` | full |  |
| 3.1 | Binding satisfies a consequent iff non-empty and every atom holds | `Binding.SatConsequent` | full |  |
| 3.1 | Rule satisfied iff every binding satisfying the antecedent satisfies the consequent | `Interp.SatRule` | full |  |
| 3.1 | Axiom/fact satisfaction unchanged from OWL | `Interp.SatOwl`, `Interp.SatAxiom` | simplified | Delegated to OWL S&AS ("unchanged from OWL"); `Interp.SatOwl` and `Interp.SatAxiom` give it for the OWL fragment of `OwlAxiom`. Status simplified: a fixed OWL fragment, not an explicit argument. |
| 3.1 | Interpretation satisfies an ontology iff it satisfies every axiom and fact | `Interp.SatOntology` | full |  |
| 3.1 | Ontology consistent iff satisfied by at least one interpretation | `Ontology.Consistent` | full | interpretations restricted to well-formed ones |
| 3.1 | O2 entailed by O1 iff every interpretation satisfying O1 satisfies O2 | `Ontology.Entails`, `Ontology.EntailsUnder` | full | `EntailsUnder` adds a class of admissible interpretations (datatype map); entailment is reflexive and transitive (proved) |
| 4 | Example 4.1-1 | `ex4_1_1`, `ex4_1_1_sat`, `ex4_1_1_unsat` | full | checked, see Validation |
| 4 | Example 4.1-2 | `ex4_1_2`, `ex4_1_2_equiv` | full | checked, see Validation |
| 4 | Example 4.1-3 | `ex4_1_3` | full | checked, see Validation |
| 4 | Example 4.1-4 | `ex4_1_4` | full | checked, see Validation |
| 5 | XSD swrlx.xsd, namespaces swrlx, ruleml, owlx, xsd | `swrlxNS`, `rulemlNS`, `owlxNS`, `XNode`, `Dialect` | full | XML trees with namespaces and attributes; the schema read in two dialects (`text`, `xsd`; Observation 12) |
| 5 | element Ontology (swrlx:name; content choice list) | `XOntology`, `XOntologyItem`, `parseOntology?`, `parseOntologyItem?` | simplified | swrlx:name vs owlx:name per dialect; owlx header elements and declarations (VersionInfo, Imports, Class, ...) are carried by name only: their content models belong to OWL XML |
| 5 | element ruleml:var[axiom] (variable declaration) | `XOntologyItem.var` | full |  |
| 5 | element ruleml:imp[axiom] (_rlab?, owlx:Annotation*, _body, _head) | `XImp`, `XImp.toRule` | full |  |
| 5 | element ruleml:_rlab (ruleml:href) | `XImp.rlab` | full |  |
| 5 | elements ruleml:_body, ruleml:_head (swrlx:atom*) | `XImp.body`, `XImp.head` | full |  |
| 5 | model group swrlx:atom | `XAtom` | full |  |
| 5 | element swrlx:classAtom (owlx:description, iObject) | `XAtom.classAtom`, `parseAtom?` | simplified | content model (description, iObject) validated; `owlx:description` is parsed only for the constructors of `Description` (`parseDescription?`): the rest of OWL XML is another specification |
| 5 | element swrlx:datarangeAtom (owlx:datarange, dObject) | `XAtom.datarangeAtom`, `parseAtom?` | simplified | content model validated; `owlx:datarange` parsed for `Datatype` and `OneOf` (`parseDataRange?`) |
| 5 | element swrlx:individualPropertyAtom (property, iObject, iObject) | `XAtom.individualPropertyAtom`, `parseAtom?` | full |  |
| 5 | element swrlx:datavaluedPropertyAtom (property, iObject, dObject) | `XAtom.datavaluedPropertyAtom`, `parseAtom?` | full |  |
| 5 | element swrlx:sameIndividualAtom (iObject*) | `XAtom.sameIndividualAtom`, `parseAtom?` | full | translation to binary sameAs is a choice (Observations) |
| 5 | element swrlx:differentIndividualsAtom (iObject*) | `XAtom.differentIndividualsAtom`, `parseAtom?` | full | translation is a choice; the schema names it `differentIndividualAtom` (dialect `xsd`) |
| 5 | element swrlx:builtinAtom (builtin, dObject*) | `XAtom.builtinAtom`, `parseAtom?` | full | text allows zero arguments, the schema at least one (dialect; `xml_dialects`) |
| 5 | model group swrlx:iObject (owlx:Individual | ruleml:var) | `XIObject` | full |  |
| 5 | model group swrlx:dObject (owlx:DataValue | ruleml:var) | `XDObject`, `XDataValue` | full |  |
| 5 | element ruleml:var[ID] (reference to a variable) | `XIObject.var`, `XDObject.var` | full |  |
| 5 | Mapping XML to the abstract syntax (implicit in the examples) | `XAtom.toAtoms`, `XImp.toRule`, `parseImp?` | informative | The text states no mapping (it appears only through the examples); the evident translation `XAtom.toAtoms`, `XImp.toRule`, `parseImp?` is validated on all examples (`xml5_atoms`, `xml5_1_rules`). |
| 5 | Content-model validation: required attributes (`swrlx:property`, `swrlx:builtin`, `ruleml:href`), number and order of children, `_rlab` empty | `parseAtom?`, `parseImp?`, `xml_invalid` | full | each atom element has its own content model |
| 5 | Text and `swrlx.xsd` differ: atom names, `builtinAtom` arity, ontology name attribute | `Dialect`, `xml_dialects` | full | both readings are checkable (Observation 12) |
| 5 | `owlx:DataValue`, `owlx:Individual`, `owlx:Class` and the OWL XML class constructors used by rules | `parseDataValue?`, `parseDataRange?`, `parseDescription?`, `parseIndividualFacts?` | simplified | only the OWL XML elements for the fragment `Description`/`DataRange`/facts |
| 5.1 | Example 5-1 (XML) | `ex5_1`, XML tree `xml5_1` | full |  |
| 5.1 | Example 5-2 (XML) | `ex5_2a`, `ex5_2b`, XML tree `xml5_2a`, `xml5_2b` | full |  |
| 5.1 | Example 5-3 (XML) | `ex5_3a`, `ex5_3b`, XML tree `xml5_3a`, `xml5_3b` | full |  |
| 5.1 | Example 5-4 (XML) | `ex5_4a`, `ex5_4b`, XML tree `xml5_4a`, `xml5_4b` | full |  |
| 5.1 | Example 5-5 (XML) | `ex5_5`, XML tree `xml5_5` | full | translated by `rfl` check |
| 5.1 | Example 5.1-1 (XML) | `ex5_1_1`, `ex5_1_1_is_4_1_1`, XML tree `xml5_1_1` | full |  |
| 5.1 | Example 5.1-2 (XML) | `ex5_1_2`, XML tree `xml5_1_2` | full |  |
| 5.1 | Example 5.1-3 (XML) | `ex5_1_3`, XML tree `xml5_1_3` | full | entities written as prefixes |
| 5.1 | Example 5.1-4 (XML) | `ex5_1_4a`, `ex5_1_4b`, `ex5_1_4c`, XML trees `xml5_1_4a`, `xml5_1_4b`, `xml5_1_4c`, `xml5_1_4_background1`, `xml5_1_4_background2`, `xml5_1_4` | full | the three rules and the background ontology (declarations, `SubClassOf`, individuals with facts) as trees; `xml5_1_4_ontology`; an anonymous individual nested in a property value has no counterpart in the abstract syntax and is carried by name |
| 5.1 | Example 5.1-5 (XML) | `ex5_1_5`, `ex5_1_5_not_safe`, XML tree `xml5_1_5` | full |  |
| 5.1 | Example 5.1-6 (XML) | `ex5_1_6`, `intModel_discount_atom`, XML tree `xml5_1_6` | full |  |
| 6 | swrl:Variable (class) | `RdfDocument.variables` | full |  |
| 6 | ruleml:Imp with ruleml:body / ruleml:head (collections) | `RdfImp` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:ClassAtom (classPredicate, argument1) | `RdfAtom.classAtom`, `Graph.readAtom`, `Graph.readDescription` | simplified | class expressions read from the OWL RDF mapping for named classes, intersection, union, complement, oneOf and some/all/hasValue restrictions only; cardinality and datatype restrictions of OWL RDF are not read |
| 6 | Linked swrl.owl/swrl.rdf: swrl:DataRangeAtom (dataRange, argument1) | `RdfAtom.dataRangeAtom`, `Graph.readDataRange` | full | datatype URI or `owl:DataRange` with `owl:oneOf` of literals |
| 6 | Linked swrl.owl/swrl.rdf: swrl:IndividualPropertyAtom (propertyPredicate, argument1, argument2) | `RdfAtom.individualPropertyAtom` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:DatavaluedPropertyAtom | `RdfAtom.datavaluedPropertyAtom` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:SameIndividualAtom | `RdfAtom.sameIndividualAtom` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:DifferentIndividualsAtom | `RdfAtom.differentIndividualsAtom` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:BuiltinAtom (builtin, arguments list) | `RdfAtom.builtinAtom`, `Graph.readAtom`, `Graph.readList` | full | `swrl:arguments` read as an `rdf:first`/`rdf:rest` collection |
| 6 | Cardinality and typing restrictions of swrl.owl (OWL ontology for SWRL) | `swrlOwlClasses`, `swrlOwlObjectProperties`, `Graph.WellFormed` | full | all twelve classes of swrl.owl with their `allValuesFrom`, `cardinality 1` and `maxCardinality 1` restrictions as data, checked on a graph; `swrl:argument2` read strictly (`rdfs:Literal`) fails for variables (Observation 28) |
| 6 | RDF/XML syntax, XSLT mapping from XML syntax to RDF | - | informative | The text only remarks that the mapping 'could be easily accomplished'; it states no requirement. |
| 6 | Translation RDF to abstract syntax (implicit) | `Graph.imps`, `Graph.toDocument`, `RdfDocument.atom`, `RdfDocument.rule` | informative | The text states no mapping (it appears only through the examples); the evident translation is validated on the three examples (`g6_1_1_reads`, `g6_1_2_reads`, `g6_1_3_reads`). |
| 6 | RDF triples, `rdf:first`/`rdf:rest` collections | `RTerm`, `Triple`, `Graph`, `Graph.readList`, `mkList` | full | `rdf:parseType="Collection"` expanded |
| 6 | swrl.owl classes `Imp`, `Variable`, `Atom`, `AtomList`, ..., `DataRangeAtom`, object properties, `rdf:nil` as `swrl:AtomList` | `swrlOwlClasses`, `swrlOwlObjectProperties`, `swrlOwlIndividuals` | full | transcribed from swrl.owl |
| 6 | Strict reading of `swrl:argument2` as `rdfs:Literal` rejects Example 6.1-3 | `Graph.kindOk`, `examples_wellFormed` | full | both readings proved (Observation 28) |
| 6.1 | Example 6.1-1 (RDF) | `ex6_1_1`, `ex6_1_1_is_5_1_2`, graph `g6_1_1` | full |  |
| 6.1 | Example 6.1-2 (RDF) | `ex6_1_2`, `ex6_1_2_is_5_1_3`, graph `g6_1_2` | full |  |
| 6.1 | Example 6.1-3 (RDF) | `ex6_1_3`, `ex6_1_3_ne_5_1_4b`, graph `g6_1_3` | full | differs from 5.1-4 in the head argument |
| 7/7.1 | Usage suggestions and cautions (restrict class atoms to named classes, DLP) | `Atom.OwlLite` (named-class restriction only) | informative | non-normative advice; the named-class restriction is `Atom.OwlLite` |
| 8 | Built-ins identified in the swrlb namespace; built-ins in builtin atoms | `swrlbNS`, `Builtin.uri`, `Builtin.ofURI?`, `Builtin.ofURI?_uri` | full | namespace with '#' separator (Observations) |
| 8 | Argument-count conditions of all built-ins | `Builtin.arity`, `Arity.ok` | full | read off the text; n-ary built-ins require at least one operand (modelling choice) |
| 8 | Value space for the built-ins | `Value`, `Sem`, `Value.sem`, `External` | parameter | concrete values int/bool/string/untyped/list; `xsd:*` and `xdt:*` values by lexical form (`ext`) parsed into `Sem` (numbers, durations, dateTime, date, time, g-types, anyURI); only `xsd:float`/`xsd:double`, unknown datatypes and malformed lexical forms of unknown kind stay abstract (parameter) |
| 8.1 | swrlb:equal | `Builtin.equal`, `builtinCoreO`, `Sem.eqv`, `Sem.lt` | full | value equality as `op:numeric-equal`, so `1` equals `1.0` (Observation 17, review NRULE-77); `xsd:float`/`xsd:double` and unknown datatypes through `External.rel` |
| 8.1 | swrlb:notEqual | `Builtin.notEqual`, `builtinCoreO`, `Sem.eqv`, `Sem.lt` | full | value comparison by `Sem` for numbers (1 equals 1.0), booleans, strings, plain literals, durations, dateTime/date/time/g-types (F&O 10.4, 10.7 comparison functions); `xsd:float`/`xsd:double` and unknown datatypes through `External.rel` |
| 8.1 | swrlb:lessThan | `Builtin.lessThan`, `builtinCoreO`, `Sem.eqv`, `Sem.lt` | full | value comparison by `Sem` for numbers (1 equals 1.0), booleans, strings, plain literals, durations, dateTime/date/time/g-types (F&O 10.4, 10.7 comparison functions); `xsd:float`/`xsd:double` and unknown datatypes through `External.rel` |
| 8.1 | swrlb:lessThanOrEqual | `Builtin.lessThanOrEqual`, `builtinCoreO`, `Sem.eqv`, `Sem.lt` | full | value comparison by `Sem` for numbers (1 equals 1.0), booleans, strings, plain literals, durations, dateTime/date/time/g-types (F&O 10.4, 10.7 comparison functions); `xsd:float`/`xsd:double` and unknown datatypes through `External.rel` |
| 8.1 | swrlb:greaterThan | `Builtin.greaterThan`, `builtinCoreO`, `Sem.eqv`, `Sem.lt` | full | value comparison by `Sem` for numbers (1 equals 1.0), booleans, strings, plain literals, durations, dateTime/date/time/g-types (F&O 10.4, 10.7 comparison functions); `xsd:float`/`xsd:double` and unknown datatypes through `External.rel` |
| 8.1 | swrlb:greaterThanOrEqual | `Builtin.greaterThanOrEqual`, `builtinCoreO`, `Sem.eqv`, `Sem.lt` | full | value comparison by `Sem` for numbers (1 equals 1.0), booleans, strings, plain literals, durations, dateTime/date/time/g-types (F&O 10.4, 10.7 comparison functions); `xsd:float`/`xsd:double` and unknown datatypes through `External.rel` |
| 8.2 | swrlb:add | `Builtin.add`, `builtinCoreO`, `builtinRel` | full | `op:numeric-add` on exact rationals `Q`; `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:subtract | `Builtin.subtract`, `builtinCoreO`, `builtinRel` | full | `op:numeric-subtract`; `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:multiply | `Builtin.multiply`, `builtinCoreO`, `builtinRel` | full | `op:numeric-multiply`; `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:divide | `Builtin.divide`, `builtinCoreO`, `builtinRel` | full | `op:numeric-divide`: exact quotient, divisor zero unsatisfiable; `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:integerDivide | `Builtin.integerDivide`, `builtinCoreO`, `builtinRel` | full | `op:numeric-integer-divide` (`numIdiv`, truncation toward zero); `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:mod | `Builtin.mod`, `builtinCoreO`, `builtinRel` | full | `op:numeric-mod` (`numMod`, sign of the dividend); `idiv_mod_identity` proved; `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:pow | `Builtin.pow`, `builtinCoreO`, `builtinRel` | full | integer exponents exactly (`powInt`), negative exponents as reciprocals; non-integer exponents through `External.rel` (irrational results); `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:unaryPlus | `Builtin.unaryPlus`, `builtinCoreO`, `builtinRel` | full | `op:numeric-unary-plus`; `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:unaryMinus | `Builtin.unaryMinus`, `builtinCoreO`, `builtinRel` | full | `op:numeric-unary-minus`; `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:abs | `Builtin.abs`, `builtinCoreO`, `builtinRel` | full | `fn:abs`; `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:ceiling | `Builtin.ceiling`, `builtinCoreO`, `builtinRel` | full | `fn:ceiling` (`Q.ceil`); `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:floor | `Builtin.floor`, `builtinCoreO`, `builtinRel` | full | `fn:floor` (`Q.floor`); `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:round | `Builtin.round`, `builtinCoreO`, `builtinRel` | full | `fn:round`: floor(x + 1/2) (`fnRound`); `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:roundHalfToEven | `Builtin.roundHalfToEven`, `builtinCoreO`, `builtinRel` | full | `fn:round-half-to-even` (`fnRoundHalfToEven`), precision as optional third argument (not in the text, Observation 15); `xsd:float`/`xsd:double` operands through `External.rel` |
| 8.2 | swrlb:sin | `Builtin.sin`, `builtinCoreO`, `builtinRel` | parameter | transcendental function with no XQuery source and no stated domain (Observation 15); always `External.rel` |
| 8.2 | swrlb:cos | `Builtin.cos`, `builtinCoreO`, `builtinRel` | parameter | transcendental function with no XQuery source and no stated domain (Observation 15); always `External.rel` |
| 8.2 | swrlb:tan | `Builtin.tan`, `builtinCoreO`, `builtinRel` | parameter | transcendental function with no XQuery source and no stated domain (Observation 15); always `External.rel` |
| 8.3 | swrlb:booleanNot | `Builtin.booleanNot`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:stringEqualIgnoreCase | `Builtin.stringEqualIgnoreCase`, `builtinCoreO`, `builtinRel` | parameter | Unicode case mapping: `Context.caseMap` (default `asciiCaseMapping`); the relation itself is defined |
| 8.4 | swrlb:stringConcat | `Builtin.stringConcat`, `builtinCoreO`, `builtinRel` | full | xsd:string only, n-ary |
| 8.4 | swrlb:substring | `Builtin.substring`, `builtinCoreO`, `builtinRel` | full | XQuery fn:substring for integer positions |
| 8.4 | swrlb:stringLength | `Builtin.stringLength`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:normalizeSpace | `Builtin.normalizeSpace`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:upperCase | `Builtin.upperCase`, `builtinCoreO`, `builtinRel` | parameter | Unicode case mapping `Context.caseMap.upper` (core Lean has ASCII only); the relation itself is defined |
| 8.4 | swrlb:lowerCase | `Builtin.lowerCase`, `builtinCoreO`, `builtinRel` | parameter | Unicode case mapping `Context.caseMap.lower`; the relation itself is defined |
| 8.4 | swrlb:translate | `Builtin.translate`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:contains | `Builtin.contains`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:containsIgnoreCase | `Builtin.containsIgnoreCase`, `builtinCoreO`, `builtinRel` | parameter | Unicode case mapping: `Context.caseMap`; the relation itself is defined |
| 8.4 | swrlb:startsWith | `Builtin.startsWith`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:endsWith | `Builtin.endsWith`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:substringBefore | `Builtin.substringBefore`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:substringAfter | `Builtin.substringAfter`, `builtinCoreO`, `builtinRel` | full |  |
| 8.4 | swrlb:matches | `Builtin.«matches»`, `builtinCoreO`, `builtinRel` | parameter | XPath/XML Schema regular-expression dialect and Unicode categories: `Context.regex.isMatch` (default `literalEngine`: literal matching only) |
| 8.4 | swrlb:replace | `Builtin.replace`, `builtinCoreO`, `builtinRel` | parameter | XPath/XML Schema regular-expression dialect and Unicode categories: `Context.regex.replace` (default `literalEngine`: literal matching only) |
| 8.4 | swrlb:tokenize | `Builtin.tokenize`, `builtinCoreO`, `builtinRel` | parameter | XPath/XML Schema regular-expression dialect and Unicode categories: `Context.regex.tokenize` (default `literalEngine`: literal matching only) |
| 8.5 | swrlb:yearMonthDuration | `Builtin.yearMonthDuration`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:dayTimeDuration | `Builtin.dayTimeDuration`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:dateTime | `Builtin.dateTime`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:date | `Builtin.date`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:time | `Builtin.time`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:addYearMonthDurations | `Builtin.addYearMonthDurations`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractYearMonthDurations | `Builtin.subtractYearMonthDurations`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:multiplyYearMonthDuration | `Builtin.multiplyYearMonthDuration`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:divideYearMonthDurations | `Builtin.divideYearMonthDurations`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:addDayTimeDurations | `Builtin.addDayTimeDurations`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractDayTimeDurations | `Builtin.subtractDayTimeDurations`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:multiplyDayTimeDurations | `Builtin.multiplyDayTimeDurations`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:divideDayTimeDuration | `Builtin.divideDayTimeDuration`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractDates | `Builtin.subtractDates`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractTimes | `Builtin.subtractTimes`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:addYearMonthDurationToDateTime | `Builtin.addYearMonthDurationToDateTime`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:addDayTimeDurationToDateTime | `Builtin.addDayTimeDurationToDateTime`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractYearMonthDurationFromDateTime | `Builtin.subtractYearMonthDurationFromDateTime`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractDayTimeDurationFromDateTime | `Builtin.subtractDayTimeDurationFromDateTime`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:addYearMonthDurationToDate | `Builtin.addYearMonthDurationToDate`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:addDayTimeDurationToDate | `Builtin.addDayTimeDurationToDate`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractYearMonthDurationFromDate | `Builtin.subtractYearMonthDurationFromDate`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractDayTimeDurationFromDate | `Builtin.subtractDayTimeDurationFromDate`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:addDayTimeDurationToTime | `Builtin.addDayTimeDurationToTime`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractDayTimeDurationFromTime | `Builtin.subtractDayTimeDurationFromTime`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractDateTimesYieldingYearMonthDuration | `Builtin.subtractDateTimesYieldingYearMonthDuration`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.5 | swrlb:subtractDateTimesYieldingDayTimeDuration | `Builtin.subtractDateTimesYieldingDayTimeDuration`, `builtinCoreO`, `builtinRel` | full | XSD Part 2 Appendix E and F&O 10.x functions transcribed (`DT.addDur`, `subtractDateTimes*`); implicit timezone `Context.implicitTimezone` (a parameter, see row below) |
| 8.6 | swrlb:resolveURI | `Builtin.resolveURI`, `builtinCoreO`, `builtinRel` | full | RFC 3986 section 5.2 (`resolveUri?`, checked on all of section 5.4) |
| 8.6 | swrlb:anyURI | `Builtin.anyURI`, `builtinCoreO`, `builtinRel` | full | RFC 3986 section 5.3 recomposition (`composeUri?`); the empty string stands for an undefined component (Observation 27) |
| 8.7 | swrlb:listConcat | `Builtin.listConcat`, `builtinCoreO`, `builtinRel` | full | list values (OWL Full only, per the text) |
| 8.7 | swrlb:listIntersection | `Builtin.listIntersection`, `builtinCoreO`, `builtinRel` | full | reading: same members as the common members (Observations) |
| 8.7 | swrlb:listSubtraction | `Builtin.listSubtraction`, `builtinCoreO`, `builtinRel` | full | reading: same members as the difference |
| 8.7 | swrlb:member | `Builtin.member`, `builtinCoreO`, `builtinRel` | full |  |
| 8.7 | swrlb:length | `Builtin.length`, `builtinCoreO`, `builtinRel` | full |  |
| 8.7 | swrlb:first | `Builtin.first`, `builtinCoreO`, `builtinRel` | full |  |
| 8.7 | swrlb:rest | `Builtin.rest`, `builtinCoreO`, `builtinRel` | full | undefined (unsatisfiable) on the empty list |
| 8.7 | swrlb:sublist | `Builtin.sublist`, `builtinCoreO`, `builtinRel` | full | contiguous block; first argument contains the second |
| 8.7 | swrlb:empty | `Builtin.empty`, `builtinCoreO`, `builtinRel` | full |  |
| 8 | Concrete built-in relation and its delegation rule | `builtinCore`, `builtinConcrete`, `builtinRel` | full | `concrete_independent_of_rel` proves the parameter is only consulted outside the concrete fragment; `builtinCoreO_ge_int` proves `greaterThanOrEqual` on integers |
| 8 | Unknown or mis-spelt built-in URI is unsatisfiable (Section 3: not an error) | `swrlbMap_unknown`, `Builtin.ofURI?` | full | proved |
| 8 | Exact numbers: rationals with cross-multiplication equality | `Q` (Numeric.lean) | full | support for 8.1 and 8.2 |
| 8 | Typed value semantics: `Sem`, `Value.sem`, value equality and order | `Sem`, `Value.sem`, `Sem.eqv`, `Sem.lt` | full | lexical forms of xsd and xdt numbers, durations, dateTime, date, time, g-types, anyURI |
| 8.2 | XQuery numeric functions as cited | `fnRound`, `fnRoundHalfToEven`, `numIdiv`, `numMod`, `powInt` | full | F&O 6.2.x and 6.4.x examples checked by `decide` |
| 8.5 | XML Schema Part 2 Appendix E: adding durations to dateTimes | `DT.addDur`, `dayLoop`, `fQuotient`, `modulo`, `maximumDayInMonthFor` | full | transcribed step by step |
| 8.5 | Lexical forms of dateTime, date, time, g-types and durations | `parseDateTime?`, `parseDate?`, `parseTime?`, `parseG*?`, `parseDuration?` | full | with timezone handling (Observation 22) |
| 8.5 | Implicit timezone of the evaluation context (F&O 10.3, 10.7) | `Context.implicitTimezone` | parameter | the value is supplied by the host, not by the text |
| 8.4 | Default collation for string comparison | `Sem.lt` | full | code point order assumed (Observation 26) |
| 8.6 | RFC 3986 section 5: parsing, merge, `remove_dot_segments`, recomposition | `parseUriRef?`, `transformReference`, `removeDotSegments`, `recompose`, `rfc3986_normal_examples`, `rfc3986_abnormal_examples` | full | all examples of section 5.4 |

## Validation

Numeric (`Swrl/Numeric.lean`): the F&O examples of 6.2.x (round, round-half-to-even) and 6.4.x (idiv, mod), exact decimals, by `decide`.

Calendar (`Swrl/Calendar.lean`): XML Schema Appendix E examples of adding durations to dateTimes; F&O 10.4 to 10.7 examples (dateTime, date, time subtraction, addition of durations, comparison with the implicit timezone), by `decide`.

Uri (`Swrl/Uri.lean`): `rfc3986_normal_examples` and `rfc3986_abnormal_examples`, all examples of RFC 3986 section 5.4.

Builtins (`Swrl/Builtins.lean`, `Swrl/BuiltinChecks.lean`), by `decide` / `decide +kernel`:
- `builtin_count` (79 built-ins listed in 8.1 to 8.7), `ofURI_uri`, `Builtin.ofURI?_uri` (URIs identify built-ins), `swrlbMap_unknown` (an unknown URI is unsatisfiable).
- Section 3 permissiveness: `swrlb:add` with one argument is unsatisfiable (`sat .add [n 5] = false`); general theorem `builtinRel_wrong_arity`.
- Example 5.1-5 `multiply`, Example 5.1-6 `greaterThanOrEqual` (`builtinCoreO_ge_int`); `mod` and `integerDivide` sign rules; `idiv_mod_identity` (the identity (a idiv b)*b + (a mod b) = a quoted in 8.2).
- A check for every one of the 79 built-ins, including the worked examples of the cited F&O definitions (rounding, decimals, durations, dateTime arithmetic, timezone handling, resolve-uri examples), 1 equals 1.0 for `equal`, string built-ins (`substring`, `translate`, `substring-before/after`, `normalize-space`), list built-ins, untyped-literal ordering with differing language tags.
- `concrete_independent_of_rel`: the parameter is never consulted for concrete built-ins; `External.empty` makes `sin` false.

Core (`Swrl/Core.lean`):
- Examples 4.1-1 to 4.1-4 as rules (`ex4_1_1` ... `ex4_1_4`), all safe (`ex4_safe`); `ex4_1_1_wellFormed`; `owlLite_examples` (4.1-4 is not OWL Lite).
- Example 4.1-1 semantically: `ex4_1_1_sat` (model with the uncle fact satisfies the rule), `ex4_1_1_unsat` (model without it does not, witnessed by an explicit binding), `exModel_wf`.
- Example 4.1-2: `ex4_1_2_equiv` proves the text's "logically equivalent" claim for the rule and `SubClassOf(Student Person)` (mutual entailment).
- Section 3 facts: empty antecedent / empty consequent (`SatRule_empty_antecedent`, `SatRule_empty_consequent`, `SatRule_empty_empty_false`), unconditional facts (`SatRule_unconditional`), Lloyd-Topor split (`SatRule_split`), monotonicity in the antecedent, atom-order irrelevance, annotations irrelevant, `sameAs`/`differentFrom` complementary, `swrlbMap_implements`.

Concrete (`Swrl/Concrete.lean`):
- Example 5-5 translation to chained `sameAs` (`example` by `rfl`); `ex5_1_1_is_4_1_1` (XML 5.1-1 is abstract 4.1-1); `xml_examples_translate`; `xml_examples_safe` (5.1-1 to 5.1-4, 5.1-6); `ex5_1_5_not_safe`.
- `ex6_1_1_is_5_1_2`, `ex6_1_2_is_5_1_3` (RDF examples equal their XML counterparts), `ex6_1_3_ne_5_1_4b`, `ex4_1_3_ne_5_1_3` (see Observations).
- `intModel_discount_atom`: in an integer model, the built-in atom of Example 5.1-6 holds iff 500 <= total, through the datatype map.

XmlSyntax (`Swrl/XmlSyntax.lean`): `xml5_1_ok`; `xml5_atoms` (the trees of Examples 5-2 to 5-5 parse to the atoms of `Concrete.lean`); `xml5_1_rules` (the trees of Examples 5.1-1 to 5.1-6 parse to the transcribed rules); `xml5_1_4_ontology` (the background ontology of Example 5.1-4 has 12 items and 3 rules); `xml_dialects` (text against schema); `xml_invalid` (missing attributes, wrong child counts and order are rejected).

RdfSyntax (`Swrl/RdfSyntax.lean`): `g6_1_1_reads`, `g6_1_2_reads`, `g6_1_3_reads` (the three example graphs read to the documents of `Concrete.lean`, including the class expression of the head of 6.1-3); `g6_1_1_is_5_1_2`; `examples_wellFormed` (restrictions of swrl.owl; strict and lenient reading of `swrl:argument2`); `illFormed_graphs` (missing `swrl:argument1`, two `swrl:head` values).

No earlier fragment module for SWRL exists (`Owl2Verify/SemWeb/Rif.lean` covers RIF, a different specification; the audit has no SWRL report), so no earlier headline finding could be re-stated.

## Stated claims not proved

- Section 1: "OWL DL becomes undecidable when extended in this way as rules can be used to simulate role value maps".
- Section 2.1: sameAs/differentFrom "do not increase the expressive power"; safety "does not, in fact, restrict the expressive power".
- Sections 1 and 2.1: Lloyd-Topor "easily": proved only in the form `SatRule_split` (equivalence of a rule with its atomic-head splits, for non-empty consequents).
- Example 4.1-2: equivalence with `Class(Student partial Person)` (the `partial` form is outside the OWL fragment); proved for `SubClassOf`.
- Section 6: the semantics of the RDF graphs as an RDF semantic extension (the text says it is unknown); the XSLT translation XML to RDF.
- Section 7.1: usage suggestions (no formal content).

## Observations

None is in an earlier audit (no earlier SWRL audit exists), so all are new.

1. Table, row D(z). Quote: `D(z) | S(z) ∈ EC(D)`. z is a data variable or a data value, but S maps individual names and i-variables. Choice: L(z).
2. Table, row builtIn. Quote: `builtIn(r,z1,...,zn) | <S(z1),...,S(zn)> ∈ D(f)`. The atom names r, the condition names f, and S is applied to data objects. Choice: D(r) and L(zi).
3. Section 3: "Note that rule annotations have no semantic consequences and neither do the URI references associated with rules. This is different from the situation for OWL itself, where annotations do not have semantic consequences." The last sentence says "different" but repeats the same property (probably "do have"). Choice: no semantic consequences.
4. Section 3: "an atom is satisfied by an interpretation Ι under the conditions given" while the conditions are on a binding B(Ι). Choice: atoms are satisfied by bindings.
5. Section 3: a binding "extends I such that S maps i-variables ...", but variables are URI references, like individual names. If a variable and an individual share a URI, "extends" would force them to agree. Choice: separate namespaces (`Binding.ivar` and `I.S`).
6. Section 3 example: "builtIn(op:numeric-add ?x 5) is simply unsatisfiable"; Section 8 defines `swrlb:add`, with `op:numeric-add` only as the XQuery source name. The only identification mechanism in the text for built-ins in atoms is the swrlb namespace.
7. Safety. Quote (2.1): "only variables that occur in the antecedent of a rule may occur in the consequent". Example 5.1-5 puts the built-in atom `multiply(inches, feet, 12)` in the head, and `inches` occurs only in the head. Proved: `ex5_1_5_not_safe`. The semantics still gives the rule a meaning (universal over bindings), so the example is not meaningless, but it is not safe.
8. Example 4.1-3 `creator(I-variable(z) I-variable(x))` against Example 5.1-3 `vra:creator` with arguments x then z: the XML version is announced as the same rule but has the arguments the other way round. Proved: `ex4_1_3_ne_5_1_3`.
9. Example 4.1-4: the informal rule has no `Style(?y)` atom, the abstract-syntax version has `Style(I-variable(y))`, with y unconnected to any other atom.
10. Example 6.1-3 is "a repetition of the complex rule from Example 5.1-4", but its head applies the description to `#airport`, while the XML rule applies it to `loc`; the body is the same. Proved: `ex6_1_3_ne_5_1_4b`. Also `owl:Item` in the RDF `owl:oneOf` list is not an OWL RDF term.
11. Namespaces of built-ins. Section 8: "identified using the http://www.w3.org/2003/11/swrlb namespace" (no `#`), but Examples 5.1-5 and 5.1-6 write `&swrlb;#multiply`; Example 5.1-5 writes `&xsd;#int` while 5.1-3 and 5-3 write `&xsd;int`. Choice: `swrlbNS` ends in `#`; the 5.1-5 literal is kept as written (`xsd` namespace plus `#int`), so with an `xsd` namespace ending in `#` it is not an xsd integer and denotes an `ext` value.
12. XML schema against text. The text names `swrlx:differentIndividualsAtom`, `swrlx.xsd` has `differentIndividualAtom`. The text allows `builtinAtom` content `( swrlx:dObject* )`, `swrlx.xsd` requires at least one (minOccurs 1). The "Parents" lists omit uses: `swrlx:dObject` lists only `datavaluedPropertyAtom` (also used in `datarangeAtom`, `builtinAtom`); `swrlx:iObject` omits `datavaluedPropertyAtom`. Choice: the element structure of the text.
13. `sameIndividualAtom` and `differentIndividualsAtom` take `( swrlx:iObject* )` (zero or more), but the abstract syntax and the RDF vocabulary are binary. Choice: chain of `sameAs`, all pairs of `differentFrom`; one argument becomes `owl:Thing(x)` (trivially true; an empty expansion would turn an otherwise non-empty consequent into an empty, hence false, one); zero arguments are untranslatable.
14. swrl.owl/swrl.rdf. `DataRangeAtom.argument1` is restricted to `owl:Thing` although a data range atom takes a data object; `argument2` is an `rdf:Property` while `argument1` is an `owl:ObjectProperty`; the entity `ruleml` is bound to the swrl namespace, while Section 5 uses the namespace `http://www.w3.org/2003/11/ruleml`. `swrl:Variable` is one class, so i-variables and d-variables are told apart only by position.
15. Section 8.2. `swrlb:roundHalfToEven`: "rounded to the given precision" but no precision argument is listed (choice: optional third argument). `swrlb:add` and `multiply`: "the second argument through the last argument" fixes no minimum (choice: at least one operand). `swrlb:mod` and `swrlb:integerDivide` say "Satisfied if" while the others say "iff". `swrlb:pow`, `sin`, `cos`, `tan` have no XQuery source and no stated domain.
16. Section 8.5. `swrlb:subtractDayTimeDurationFromDate`: "minus the yearMonthDuration the third argument" (a dayTimeDuration is meant). `swrlb:divideYearMonthDurations` and `divideDayTimeDuration`: "the arithmetic remainder ... divided by" (a quotient is meant). The built-ins are delegated, so no choice was needed.
17. Section 8.1. `swrlb:equal`: "the first argument and the second argument are the same" does not say whether `1` and `1.0` (or `"1"`) are the same. `swrlb:notEqual` is "the negation of swrlb:equal", which makes it hold for ill-typed pairs, while `lessThan` requires both to be in an implemented type. `lessThanOrEqual` is "less than ... or equal", so it holds of equal booleans or lists although `lessThan` has no ordering for them. Choice (revised in the completion pass, review NRULE-77): `equal` compares by value, as `op:numeric-equal` and the tools do, so `1` equals `1.0` (`Sem.eqv`); values of different families (a number and a string) are not equal; `notEqual` is its negation for well-formed tuples (still requiring the right number of arguments). The earlier choice was structural equality of the lexical values. Review: structural equality was a literal reading; the value reading is the repair applied to the Lean. Review (2nd round): ALREADY AUDITED, XRULE-35 (NRULE-77).
18. Section 8.7. `listIntersection` ("a list containing elements found in both") and `listSubtraction` do not fix order, duplicates, or whether extra elements are allowed; `sublist` ("the list the first argument contains the list the second argument") does not say contiguous or not; the name suggests the opposite direction. Choice: same members as the common members/difference; contiguous block, first contains second. The note that these built-ins are "not usable in OWL DL or OWL Lite" sits uneasily with the claim that SWRL extends OWL DL; in OWL DL the list built-ins are vacuous.
19. Sections 1 and 2.1: "a (possibly empty) set of atoms" against the grammar `{ atom }` (a sequence). Choice: sequence; order and repetition are semantically irrelevant (`SatAntecedent_perm`).
20. Section 3 gives satisfaction for rules and says "The semantic conditions relating to axioms and ontologies are unchanged", but does not say whether interpretations are quantified over a fixed datatype map for entailment. Choice: `Entails` over all well-formed interpretations and `EntailsUnder` for a restricted class.
21. F&O draft 10.7.1.1 (the XQuery 1.0 and XPath 2.0 Functions and Operators working draft of 23 July 2004, the source of `swrlb:subtractDateTimesYieldingYearMonthDuration`). Quote: `fn:subtract-dateTimes-yielding-yearMonthDuration(xs:dateTime("2004-04-30T00:00:00"), xs:dateTime("2004-03-28T09:00:00")) returns a xdt:yearMonthDuration value corresponding to -1 month.` The definition ("starting from $arg2 and counting towards $arg1, the maximum number of actual whole months") gives 1 month for these arguments, as the first example (11 months) does. Choice: the definition; `subtractDateTimesMonths`. Review (2nd round): CONFIRMED-NARROW, XRULE-36. The review found a second slip in the same draft: 10.7.3.1 says `fn:subtract-dates-yielding-yearMonthDuration(xs:date("2000-10-30"), xs:date("1999-11-28"))` is "10 months", while the definition gives 11 (1999-11-28 plus 11 months is 2000-10-28); checked in the saved draft and added as a check in `Calendar.lean` (SWRL has no built-in for this function, so only the shared month count is checked). SWRLAPI returns P1M for the −1 month example, as the definition says.
22. Section 8.5. `swrlb:dateTime`: "the xsd:dateTime representation consisting of the year the second argument, ..., and timezone the eighth argument" (also `date`, `time`). The type of the timezone argument is not stated (minutes, a string such as `+05:00`, or an `xdt:dayTimeDuration`). Choice: an integer number of minutes or the lexical timezone string or a dayTimeDuration are all accepted as the same timezone (`Sem.tz?`); a missing timezone is an empty string. Review (2nd round): CONFIRMED-NARROW, XRULE-37 (SWRLAPI and Openllet give opposite truth values on the same check).
23. Section 8.5. `swrlb:divideYearMonthDurations` is plural and "from XQuery op:divide-yearMonthDuration", whose divisor is a number (a `yearMonthDuration` divided by a `decimal`, result a `yearMonthDuration`, rounded), while the text says "the arithmetic remainder of the yearMonthDuration the second argument divided by the third argument" (see Observation 16). Choice: the F&O function (a duration divided by a number gives a duration, `[.ym r, .ym a, .num k]`; for dayTime likewise). Review (2nd round): ALREADY AUDITED, XRULE-38 (NRULE-76).
24. F&O draft 10.7.4.1. Quote: `fn:subtract-dates-yielding-dayTimeDuration(xs:date("2000-10-30"), xs:date("1999-11-28Z")) returns an xdt:dayTimeDuration value corresponding to 336 days` (with implicit timezone +05:00). The definition (dates as dateTimes at 00:00:00, adjusted to the implicit timezone) gives 336 days and 19 hours; the later F&O Recommendation agrees with the definition. Choice: the definition, checked in `Calendar.lean`. Review (2nd round): KNOWN, XRULE-39 (corrected in the F&O 1.0 Recommendation, 10.8.2.1).
25. XML Schema Part 2 (dateTime lexical form, "-0001", Appendix E): XML Schema 1.0 has no year 0 (the year before 1 is -1), while XML Schema 1.1 and ISO 8601 have year 0000; the F&O draft cites 1.0. Choice: 1.0 (`readYear` rejects the year 0000; negative years and years with more than four digits are accepted; the proleptic Gregorian arithmetic of Appendix E is used without a year 0 shift, `daysFromCivil`). Review (2nd round): CONFIRMED-NARROW, XRULE-40 (Openllet rejects year 0000 and reports the ontology inconsistent).
26. Section 8.1 and 8.4: string comparison (`lessThan`, `greaterThan`, ...) uses "the default collation" of XQuery, which the text never fixes. Choice: code point order (`String` order on code points). Review (2nd round): CONFIRMED-NARROW, XRULE-41 (SWRLAPI and Openllet both use code-point order, as chosen here).
27. Section 8.6. `swrlb:anyURI`: "the first argument is a URI reference consisting of the scheme the second argument, host the third argument, port the fourth argument, path the fifth argument, query the sixth argument, and fragment the seventh argument". The text has no way to say that a component is absent (a URI without port, query or fragment) and mentions no `userinfo`. Choice: the empty string is an undefined component (RFC 3986 section 5.3 recomposition: `//` only with an authority, `:` only with a port, `?` and `#` only with a component); `composeUri?`. Review (2nd round): CONFIRMED-NARROW, XRULE-42 (Openllet also reads the empty string as absent).
28. swrl.owl. `swrl:DatavaluedPropertyAtom` restricts `swrl:argument2` with `owl:allValuesFrom rdfs:Literal`, but in Example 6.1-3 the argument is a variable (`#lat`, `#lon`), a resource typed `swrl:Variable`, not a literal. Read strictly, Example 6.1-3 does not meet the restrictions of swrl.owl (`examples_wellFormed`). Choice: both readings are defined (`Graph.WellFormed strict`); the lenient one accepts a `swrl:Variable` there. Review (2nd round): CONFIRMED-NARROW, XRULE-43. Clarification from the review: read as OWL Full axioms, the restriction only entails that the variable resource is a literal and does not make the graph inconsistent; it excludes the documented use of variables only when read as a syntactic restriction, which is the strict reading here (`Graph.WellFormed strict`).
29. Section 8.2. The F&O example for `op:numeric-multiply` and others use `xs:double` values (for example 2.3 as a double), whose results depend on IEEE 754 rounding (2.3 is not representable), which XML Schema and F&O fix. Choice: `xsd:float` and `xsd:double` operands are a parameter (`External.rel`); decimals and integers are exact. Review (2nd round): refuted, XML Schema defines xsd:double as IEEE 754 binary64 and F&O defines its arithmetic by IEEE 754, so the results are fully determined (XRULE-44). Not a defect of the text: keeping `xsd:float`/`xsd:double` as a parameter is a limitation of this translation (no IEEE arithmetic in this module).
30. F&O 10.3 and 10.7: the comparison and subtraction of `xs:date`, `xs:time` and `xs:dateTime` values without a timezone uses "an implicit timezone, provided by the evaluation context". SWRL does not provide a context. Choice: `Context.implicitTimezone` is a parameter (minutes; default 0). Review (2nd round): CONFIRMED-NARROW, XRULE-45 (SWRLAPI uses a fixed Z, Openllet treats the values as incomparable).

## Completion pass (December 2026)

Rows moved from simplified, parameter or omitted to full:
- Section 8.1: `lessThan`, `lessThanOrEqual`, `greaterThan`, `greaterThanOrEqual` (from simplified), `equal`, `notEqual` (now by value).
- Section 8.2: `add`, `subtract`, `multiply`, `divide`, `integerDivide`, `mod`, `pow`, `unaryPlus`, `unaryMinus`, `abs`, `ceiling`, `floor`, `round`, `roundHalfToEven` (from simplified: integers only before; now exact rationals with the F&O definitions).
- Section 8.5: all 27 date, time and duration built-ins (from parameter), with XML Schema Appendix E.
- Section 8.6: `resolveURI`, `anyURI` (from parameter), with RFC 3986.
- Section 5: namespaces and schema (from simplified), Example 5.1-4 with its background ontology (from simplified).
- Section 6: swrl.owl restrictions (from omitted), `swrl:DataRangeAtom` (from simplified).
- Section 8: Observation 17 revised (equal by value).

Rows added (11, 183 to 194 items): content-model validation of the XML elements; text and schema dialects; the OWL XML elements rules use; RDF triples and collections; swrl.owl classes and properties; strict reading of `swrl:argument2`; unknown built-in URI; exact numbers; typed value semantics; F&O numeric functions; Appendix E; lexical forms of date/time; implicit timezone; default collation; RFC 3986 (the rows listed in the table are 17 and replace some earlier single-row statements; the net inventory change is 11).

Corrections made:
- The SWRL entries NRULE-61 to NRULE-80 of the review are all CONFIRMED-NARROW and match Observations 1 to 20; none is refuted, so no "Review: refuted" lines. NRULE-77 (`equal` on 1 and 1.0) is applied: `equal` compares by value (Observation 17 edited in place).
- NRULE-66 and NRULE-71 (unknown or mis-spelt built-in URIs): proved `swrlbMap_unknown`.
- NRULE-67, NRULE-74, NRULE-78 are covered by Observations 7, 14 and 18 (unchanged).
- `External` has a `ctx : Context` field in place of the field `regex`; `Builtin.delegated` is now `sin`, `cos`, `tan` only. `xsdNS`, `parseNat?`, `parseInt?` moved from `Core.lean` to `Numeric.lean` (same names).
- Example proof `intModel_discount_atom` re-proved on top of `builtinCoreO_ge_int`.

Remaining simplified, parameter or omitted, with the reason:
- Simplified: OWL layer and interpretation rows (OWL S&AS is another specification); rows 3.1 on `standardLex` (lexical maps only for the xsd types the module values need); XML ontology header elements, `owlx:description` and `owlx:datarange` content (OWL XML Presentation Syntax is another specification); RDF class-expression reading (OWL RDF mapping is another specification); the XML-to-abstract and RDF-to-abstract translations (stated by the text only through examples).
- Parameter: datatype map and value space (`xsd:float`, `xsd:double` rounding, unknown datatypes); `sin`, `cos`, `tan` (no XQuery source, no stated domain); `matches`, `replace`, `tokenize` (XPath regular-expression dialect and Unicode categories); `upperCase`, `lowerCase`, `containsIgnoreCase`, `stringEqualIgnoreCase` (Unicode case mapping; core Lean has ASCII only); implicit timezone (supplied by the host).
- Omitted: undecidability, sameAs/differentFrom and safety expressiveness claims (stated, not proved); the human-readable syntax (explicitly informal); RDF/XML parsing and the XSLT mapping (other specifications; the text says "easily accomplished"); Section 7 usage advice (non-normative).

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-rules.md` (XRULE-35 to XRULE-45 concern this module).

Corrections:
- XRULE-44 (Observation 29, refuted): review note added; the observation now says IEEE 754 results are fixed by XML Schema and F&O and that the `xsd:float`/`xsd:double` parameter is a limit of this translation. No Lean declaration presented it as a defect (doc comments in `Numeric.lean` and `Builtins.lean` only say the arithmetic is a parameter); unchanged.
- XRULE-36 (Observation 21): the second draft slip the review found (F&O draft 10.7.3.1, "10 months" where the definition gives 11) was checked in the saved draft and added as an `example` in `Calendar.lean` (month count of 2000-10-30 minus 1999-11-28 is 11).
- XRULE-43 (Observation 28): the review's clarification (as OWL Full axioms the restriction is not inconsistent; it excludes variables only as a syntactic restriction) added to the observation; the Lean strict reading is the syntactic one, unchanged.
- Review notes added to Observations 17 and 21 to 30 (ALREADY AUDITED 17, 23; KNOWN 24; CONFIRMED-NARROW 21, 22, 25 to 28, 30; refuted 29).
- No declaration renamed or removed; no theorem statement changed.

Reviewer claims not followed: none.

Rows moved to full: Section 2 namespace table (new `section2Namespaces` with two checks in `RdfSyntax.lean`; the rdf, rdfs and owl names were already defined there).

Counts: before 158 full, 17 simplified, 13 parameter, 6 omitted, 4,628 lines, 191 examples; after 159 full, 16 simplified, 13 parameter, 6 omitted, 4,657 lines, 194 examples, 59 theorems.

Still simplified, parameter or omitted: as listed in the completion pass above (OWL S&AS layer, OWL XML and OWL RDF syntaxes, the XML/RDF-to-abstract translations given only by examples: other specifications or not stated in the text; IEEE floating point, `sin`/`cos`/`tan`, regular expressions, Unicode case mapping, implicit timezone: parameters; stated claims not proved, the informal human-readable syntax, RDF/XML parsing and XSLT, usage advice: omitted).
