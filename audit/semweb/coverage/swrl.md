# SWRL: A Semantic Web Rule Language Combining OWL and RuleML: Lean translation coverage

## Documents

| Document | Version | URL | Saved file |
|---|---|---|---|
| SWRL: A Semantic Web Rule Language Combining OWL and RuleML | W3C Member Submission, 21 May 2004 | https://www.w3.org/submissions/SWRL/ | `$DATA/semweb-audit-scratch/full/swrl/src/swrl.html` (text: `swrl.txt`) |
| swrlx.xsd (XML schema, linked from Section 5) | SWRL 0.6 | https://www.w3.org/submissions/SWRL/swrlx.xsd | `.../src/swrlx.xsd` |
| swrl.owl (OWL ontology, linked from Section 6) | 1.1 2004/05/21 | https://www.w3.org/submissions/SWRL/swrl.owl | `.../src/swrl.owl` |
| swrl.rdf (RDF Schema, linked from Section 6) | 1.1 2004/05/21 | https://www.w3.org/submissions/SWRL/swrl.rdf | `.../src/swrl.rdf` |

No errata page exists (https://www.w3.org/submissions/SWRL/errata.html returns 404). The document is a Member Submission: its section 8 and the schemas are part of the submission; the linked schema files are used only for element and property names.

## Summary

Inventory: 183 items. Status: 98 full, 39 simplified, 39 parameter, 7 omitted.

Lean: 2,108 lines in four files (`Owl2Verify/SemWeb/Full/Swrl.lean`, `Swrl/Builtins.lean` 678, `Swrl/Core.lean` 930, `Swrl/Concrete.lean` 485), 44 theorems and 58 `example`s, no `sorry`, no `axiom`, no `native_decide`. All four files compile with zero errors. `#print axioms` on all main theorems: only `propext`, `Classical.choice`, `Quot.sound`.

Three most important limits:
1. The OWL layer SWRL sits on (descriptions, axioms, interpretations; OWL S&AS) is a minimal fragment written for this module, not the full OWL semantics; entailment is relative to it.
2. Of the 79 built-ins, comparisons, integer maths, booleans, strings (ASCII case mapping) and lists are concrete; sin/cos/tan, all 27 date/time/duration built-ins, the 2 URI built-ins, the regular-expression ones and any non-integer numbers are parameters (`External`).
3. The XML and RDF concrete syntaxes are data types only; the OWL descriptions inside atoms are taken in abstract-syntax form (delegated to the OWL XML and RDF/XML specifications), and the XML/RDF to abstract syntax translation is an evident one, not stated in the text.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Rule reading: antecedent implies consequent; conjunction of atoms | `Interp.SatRule`, `Binding.SatAntecedent`, `Binding.SatConsequent` | full |  |
| 1 | Empty antecedent trivially true, empty consequent trivially false | `SatRule_empty_antecedent`, `SatRule_empty_consequent`, `SatRule_empty_empty_false` | full | proved |
| 1 | Lloyd-Topor split of conjunctive consequents into atomic rules (claimed 'easily') | `Interp.SatRule_split` | full | proved for non-empty consequents |
| 1 | Atom forms C(x), P(x,y), sameAs, differentFrom | `Atom` | full |  |
| 1 | Claim: OWL DL extended with rules is undecidable | - | omitted | stated claim, not proved (see below) |
| 2 | Namespace table (rdf, rdfs, xsd, owl) | `xsdNS`, `owlThing` | simplified | only the names actually used are defined; rdf and rdfs unused |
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
| 2.1 | Property/description/data range of an atom must be of the right kind (prose 'where C is an OWL description ... P is an OWL property') | `Atom.WellTyped`, `Rule.WellFormed`, `Vocabulary` | simplified | OWL DL typing is delegated to OWL S&AS; modelled by a vocabulary of declared names |
| 2.1 | Rule URI reference and annotations: no semantic effect | `Interp.SatRule_name_irrelevant` | full | proved (rfl) |
| 2.1 | Claim: sameAs/differentFrom are syntactic sugar, no added expressive power | - | omitted | stated claim, not proved; only `sameAs_differentFrom_complement` proved |
| 2.1 | Claim: safety does not restrict expressive power | - | omitted | stated claim, not proved |
| 2.1 | OWL abstract syntax base: description, dataRange, annotation, axioms and facts, ontology | `Description`, `DataRange`, `Annotation`, `OwlAxiom`, `Ontology` | simplified | OWL S&AS is another specification; minimal fragment (named, boolean, oneOf, property restrictions; subClass, equivalent, disjoint, property axioms, facts) |
| 2.2 | Human readable syntax 'antecedent => consequent' with ?x variables | - | omitted | explicitly informal ('neither an exact syntax nor a mapping'); examples in 4 are given in abstract syntax |
| 2.2 | Functional notation ?x = op:numeric-add(3,?z) for functional built-ins | `Atom.functionalForm` | full | as the translation to a builtIn atom |
| 3.1 | Abstract OWL interpretation I = <R, EC, ER, L, S, LV> | `Interp`, `Interp.WF` | simplified | one EC for classes and datatypes (as in the text); OWL S&AS conditions modelled by `WF` (minimal) |
| 3.1 | Extension of EC to descriptions and data ranges | `Interp.dext`, `Interp.rext` | simplified | only the constructors of `Description` |
| 3.1 | Datatype map augmented with built-in relations (tuples) | `Interp.D`, `Interp.ImplementsSwrlb`, `swrlbMap` | parameter | datatype map is a field; the Section 8 reading is `ImplementsSwrlb`; `swrlbMap_implements` shows it exists for every value map |
| 3.1 | Suggestion: implement the Section 8 built-ins for implemented datatypes | `Interp.ImplementsSwrlb`, `standardLex` | simplified | lexical maps only for xsd integers, boolean, string, untyped; other datatypes become `ext` values |
| 3.1 | Binding B(I): extends I, S maps i-variables into EC(owl:Thing), L maps d-variables into LV | `Binding`, `Binding.S`, `Binding.L`, `Binding.S_indiv`, `Binding.L_lit` | simplified | extension represented as variable maps; variables and individuals in separate namespaces (Observations) |
| 3.1 | Table row C(x): S(x) in EC(C) | `Binding.SatAtom` (description) | full |  |
| 3.1 | Table row D(z): S(z) in EC(D) | `Binding.SatAtom` (dataRange) | simplified | L(z) used instead of S(z) (Observations) |
| 3.1 | Table row P(x,y): <S(x),S(y)> in ER(P) | `Binding.SatAtom` (individualvaluedProperty) | full |  |
| 3.1 | Table row Q(x,z): <S(x),L(z)> in ER(Q) | `Binding.SatAtom` (datavaluedProperty) | full |  |
| 3.1 | Table row sameAs(x,y): S(x) = S(y) | `Binding.SatAtom` (sameAs) | full |  |
| 3.1 | Table row differentFrom(x,y): S(x) /= S(y) | `Binding.SatAtom` (differentFrom) | full |  |
| 3.1 | Table row builtIn(r,z1..zn): <S(z1)..S(zn)> in D(f) | `Binding.SatAtom` (builtIn) | simplified | D(r) and L(zi) used (Observations) |
| 3.1 | Built-ins need not have fixed arity; wrong arity is unsatisfiable, not an error | `builtinCore_wrong_arity`, `builtinRel_wrong_arity` | full | proved for the concrete built-ins |
| 3.1 | Binding satisfies an antecedent iff it is empty or every atom holds | `Binding.SatAntecedent` | full |  |
| 3.1 | Binding satisfies a consequent iff non-empty and every atom holds | `Binding.SatConsequent` | full |  |
| 3.1 | Rule satisfied iff every binding satisfying the antecedent satisfies the consequent | `Interp.SatRule` | full |  |
| 3.1 | Axiom/fact satisfaction unchanged from OWL | `Interp.SatOwl`, `Interp.SatAxiom` | simplified | only the OWL fragment of `OwlAxiom` |
| 3.1 | Interpretation satisfies an ontology iff it satisfies every axiom and fact | `Interp.SatOntology` | full |  |
| 3.1 | Ontology consistent iff satisfied by at least one interpretation | `Ontology.Consistent` | full | interpretations restricted to well-formed ones |
| 3.1 | O2 entailed by O1 iff every interpretation satisfying O1 satisfies O2 | `Ontology.Entails`, `Ontology.EntailsUnder` | full | `EntailsUnder` adds a class of admissible interpretations (datatype map); entailment is reflexive and transitive (proved) |
| 4 | Example 4.1-1 | `ex4_1_1`, `ex4_1_1_sat`, `ex4_1_1_unsat` | full | checked, see Validation |
| 4 | Example 4.1-2 | `ex4_1_2`, `ex4_1_2_equiv` | full | checked, see Validation |
| 4 | Example 4.1-3 | `ex4_1_3` | full | checked, see Validation |
| 4 | Example 4.1-4 | `ex4_1_4` | full | checked, see Validation |
| 5 | XSD swrlx.xsd, namespaces swrlx, ruleml, owlx, xsd | (documented in `Concrete.lean`) | simplified | namespaces and schema are not modelled as data; element structure is |
| 5 | element Ontology (swrlx:name; content choice list) | `XOntology`, `XOntologyItem` | simplified | OWL XML content carried as `OwlAxiom` or opaque `header` |
| 5 | element ruleml:var[axiom] (variable declaration) | `XOntologyItem.var` | full |  |
| 5 | element ruleml:imp[axiom] (_rlab?, owlx:Annotation*, _body, _head) | `XImp`, `XImp.toRule` | full |  |
| 5 | element ruleml:_rlab (ruleml:href) | `XImp.rlab` | full |  |
| 5 | elements ruleml:_body, ruleml:_head (swrlx:atom*) | `XImp.body`, `XImp.head` | full |  |
| 5 | model group swrlx:atom | `XAtom` | full |  |
| 5 | element swrlx:classAtom (owlx:description, iObject) | `XAtom.classAtom` | parameter | owlx:description delegated to OWL XML Presentation Syntax (abstract form used) |
| 5 | element swrlx:datarangeAtom (owlx:datarange, dObject) | `XAtom.datarangeAtom` | parameter | owlx:datarange delegated |
| 5 | element swrlx:individualPropertyAtom (property, iObject, iObject) | `XAtom.individualPropertyAtom` | full |  |
| 5 | element swrlx:datavaluedPropertyAtom (property, iObject, dObject) | `XAtom.datavaluedPropertyAtom` | full |  |
| 5 | element swrlx:sameIndividualAtom (iObject*) | `XAtom.sameIndividualAtom` | full | translation to binary sameAs is a choice (Observations) |
| 5 | element swrlx:differentIndividualsAtom (iObject*) | `XAtom.differentIndividualsAtom` | full | translation is a choice |
| 5 | element swrlx:builtinAtom (builtin, dObject*) | `XAtom.builtinAtom` | full |  |
| 5 | model group swrlx:iObject (owlx:Individual | ruleml:var) | `XIObject` | full |  |
| 5 | model group swrlx:dObject (owlx:DataValue | ruleml:var) | `XDObject`, `XDataValue` | full |  |
| 5 | element ruleml:var[ID] (reference to a variable) | `XIObject.var`, `XDObject.var` | full |  |
| 5 | Mapping XML to the abstract syntax (implicit in the examples) | `XAtom.toAtoms`, `XImp.toRule` | simplified | not stated in the text; evident translation, validated on the examples |
| 5.1 | Example 5-1 (XML) | `ex5_1` | full |  |
| 5.1 | Example 5-2 (XML) | `ex5_2a`, `ex5_2b` | full |  |
| 5.1 | Example 5-3 (XML) | `ex5_3a`, `ex5_3b` | full |  |
| 5.1 | Example 5-4 (XML) | `ex5_4a`, `ex5_4b` | full |  |
| 5.1 | Example 5-5 (XML) | `ex5_5` | full | translated by `rfl` check |
| 5.1 | Example 5.1-1 (XML) | `ex5_1_1`, `ex5_1_1_is_4_1_1` | full |  |
| 5.1 | Example 5.1-2 (XML) | `ex5_1_2` | full |  |
| 5.1 | Example 5.1-3 (XML) | `ex5_1_3` | full | entities written as prefixes |
| 5.1 | Example 5.1-4 (XML) | `ex5_1_4a`, `ex5_1_4b`, `ex5_1_4c` | simplified | only the three rules; the background ontology axioms and facts are not transcribed |
| 5.1 | Example 5.1-5 (XML) | `ex5_1_5`, `ex5_1_5_not_safe` | full |  |
| 5.1 | Example 5.1-6 (XML) | `ex5_1_6`, `intModel_discount_atom` | full |  |
| 6 | swrl:Variable (class) | `RdfDocument.variables` | full |  |
| 6 | ruleml:Imp with ruleml:body / ruleml:head (collections) | `RdfImp` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:ClassAtom (classPredicate, argument1) | `RdfAtom.classAtom` | simplified | class expression / range content is OWL RDF/XML (delegated), abstract form used |
| 6 | Linked swrl.owl/swrl.rdf: swrl:DataRangeAtom (dataRange, argument1) | `RdfAtom.dataRangeAtom` | simplified | class expression / range content is OWL RDF/XML (delegated), abstract form used |
| 6 | Linked swrl.owl/swrl.rdf: swrl:IndividualPropertyAtom (propertyPredicate, argument1, argument2) | `RdfAtom.individualPropertyAtom` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:DatavaluedPropertyAtom | `RdfAtom.datavaluedPropertyAtom` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:SameIndividualAtom | `RdfAtom.sameIndividualAtom` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:DifferentIndividualsAtom | `RdfAtom.differentIndividualsAtom` | full |  |
| 6 | Linked swrl.owl/swrl.rdf: swrl:BuiltinAtom (builtin, arguments list) | `RdfAtom.builtinAtom` | full |  |
| 6 | Cardinality and typing restrictions of swrl.owl (OWL ontology for SWRL) | - | omitted | not transcribed; only the atom shapes |
| 6 | RDF/XML syntax, XSLT mapping from XML syntax to RDF | - | omitted | delegated/informal ('could be easily accomplished') |
| 6 | Translation RDF to abstract syntax (implicit) | `RdfDocument.atom`, `RdfDocument.rule` | simplified | evident translation; variables identified by declaration |
| 6.1 | Example 6.1-1 (RDF) | `ex6_1_1`, `ex6_1_1_is_5_1_2` | full |  |
| 6.1 | Example 6.1-2 (RDF) | `ex6_1_2`, `ex6_1_2_is_5_1_3` | full |  |
| 6.1 | Example 6.1-3 (RDF) | `ex6_1_3`, `ex6_1_3_ne_5_1_4b` | full | differs from 5.1-4 in the head argument |
| 7/7.1 | Usage suggestions and cautions (restrict class atoms to named classes, DLP) | `Atom.OwlLite` (named-class restriction only) | omitted | non-normative advice; the named-class restriction is `Atom.OwlLite` |
| 8 | Built-ins identified in the swrlb namespace; built-ins in builtin atoms | `swrlbNS`, `Builtin.uri`, `Builtin.ofURI?`, `Builtin.ofURI?_uri` | full | namespace with '#' separator (Observations) |
| 8 | Argument-count conditions of all built-ins | `Builtin.arity`, `Arity.ok` | full | read off the text; n-ary built-ins require at least one operand (modelling choice) |
| 8 | Value space for the built-ins | `Value`, `External` | parameter | concrete values int/bool/string/untyped/list; every other datatype is an abstract `ext` value |
| 8.1 | swrlb:equal | `Builtin.equal`, `builtinCore`/`External.rel` | full | equality of values (same kind); other kinds via `ext` parameter |
| 8.1 | swrlb:notEqual | `Builtin.notEqual`, `builtinCore`/`External.rel` | full | negation of equal, with correct arity |
| 8.1 | swrlb:lessThan | `Builtin.lessThan`, `builtinCore`/`External.rel` | simplified | int, string, untyped literal orderings; other types parameter |
| 8.1 | swrlb:lessThanOrEqual | `Builtin.lessThanOrEqual`, `builtinCore`/`External.rel` | simplified | less or equal; other types parameter |
| 8.1 | swrlb:greaterThan | `Builtin.greaterThan`, `builtinCore`/`External.rel` | simplified | as lessThan |
| 8.1 | swrlb:greaterThanOrEqual | `Builtin.greaterThanOrEqual`, `builtinCore`/`External.rel` | simplified | as lessThanOrEqual |
| 8.2 | swrlb:add | `Builtin.add`, `builtinCore`/`External.rel` | simplified | integers; other numeric types parameter |
| 8.2 | swrlb:subtract | `Builtin.subtract`, `builtinCore`/`External.rel` | simplified | integers |
| 8.2 | swrlb:multiply | `Builtin.multiply`, `builtinCore`/`External.rel` | simplified | integers |
| 8.2 | swrlb:divide | `Builtin.divide`, `builtinCore`/`External.rel` | simplified | integers: exact quotient only; decimals parameter |
| 8.2 | swrlb:integerDivide | `Builtin.integerDivide`, `builtinCore`/`External.rel` | simplified | integers, truncation toward zero |
| 8.2 | swrlb:mod | `Builtin.mod`, `builtinCore`/`External.rel` | simplified | integers, sign of the dividend; identity `idiv_mod_identity` proved |
| 8.2 | swrlb:pow | `Builtin.pow`, `builtinCore`/`External.rel` | simplified | integers, with negative exponents only for bases 1 and -1 |
| 8.2 | swrlb:unaryPlus | `Builtin.unaryPlus`, `builtinCore`/`External.rel` | simplified | integers |
| 8.2 | swrlb:unaryMinus | `Builtin.unaryMinus`, `builtinCore`/`External.rel` | simplified | integers |
| 8.2 | swrlb:abs | `Builtin.abs`, `builtinCore`/`External.rel` | simplified | integers |
| 8.2 | swrlb:ceiling | `Builtin.ceiling`, `builtinCore`/`External.rel` | simplified | integers (identity) |
| 8.2 | swrlb:floor | `Builtin.floor`, `builtinCore`/`External.rel` | simplified | integers (identity) |
| 8.2 | swrlb:round | `Builtin.round`, `builtinCore`/`External.rel` | simplified | integers (identity) |
| 8.2 | swrlb:roundHalfToEven | `Builtin.roundHalfToEven`, `builtinCore`/`External.rel` | simplified | integers, precision as optional third argument (not in the text) |
| 8.2 | swrlb:sin | `Builtin.sin`, `builtinCore`/`External.rel` | parameter | real numbers |
| 8.2 | swrlb:cos | `Builtin.cos`, `builtinCore`/`External.rel` | parameter | real numbers |
| 8.2 | swrlb:tan | `Builtin.tan`, `builtinCore`/`External.rel` | parameter | real numbers |
| 8.3 | swrlb:booleanNot | `Builtin.booleanNot`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:stringEqualIgnoreCase | `Builtin.stringEqualIgnoreCase`, `builtinCore`/`External.rel` | simplified | ASCII case folding only |
| 8.4 | swrlb:stringConcat | `Builtin.stringConcat`, `builtinCore`/`External.rel` | full | xsd:string only, n-ary |
| 8.4 | swrlb:substring | `Builtin.substring`, `builtinCore`/`External.rel` | full | XQuery fn:substring for integer positions |
| 8.4 | swrlb:stringLength | `Builtin.stringLength`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:normalizeSpace | `Builtin.normalizeSpace`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:upperCase | `Builtin.upperCase`, `builtinCore`/`External.rel` | simplified | ASCII only (`Char.toUpper`) |
| 8.4 | swrlb:lowerCase | `Builtin.lowerCase`, `builtinCore`/`External.rel` | simplified | ASCII only |
| 8.4 | swrlb:translate | `Builtin.translate`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:contains | `Builtin.contains`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:containsIgnoreCase | `Builtin.containsIgnoreCase`, `builtinCore`/`External.rel` | simplified | ASCII case folding only |
| 8.4 | swrlb:startsWith | `Builtin.startsWith`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:endsWith | `Builtin.endsWith`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:substringBefore | `Builtin.substringBefore`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:substringAfter | `Builtin.substringAfter`, `builtinCore`/`External.rel` | full |  |
| 8.4 | swrlb:matches | `Builtin.«matches»`, `builtinCore`/`External.rel` | parameter | regular-expression engine `RegexEngine.isMatch` |
| 8.4 | swrlb:replace | `Builtin.replace`, `builtinCore`/`External.rel` | parameter | `RegexEngine.replace` |
| 8.4 | swrlb:tokenize | `Builtin.tokenize`, `builtinCore`/`External.rel` | parameter | `RegexEngine.tokenize` |
| 8.5 | swrlb:yearMonthDuration | `Builtin.yearMonthDuration`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:dayTimeDuration | `Builtin.dayTimeDuration`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:dateTime | `Builtin.dateTime`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:date | `Builtin.date`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:time | `Builtin.time`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:addYearMonthDurations | `Builtin.addYearMonthDurations`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractYearMonthDurations | `Builtin.subtractYearMonthDurations`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:multiplyYearMonthDuration | `Builtin.multiplyYearMonthDuration`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:divideYearMonthDurations | `Builtin.divideYearMonthDurations`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:addDayTimeDurations | `Builtin.addDayTimeDurations`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractDayTimeDurations | `Builtin.subtractDayTimeDurations`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:multiplyDayTimeDurations | `Builtin.multiplyDayTimeDurations`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:divideDayTimeDuration | `Builtin.divideDayTimeDuration`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractDates | `Builtin.subtractDates`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractTimes | `Builtin.subtractTimes`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:addYearMonthDurationToDateTime | `Builtin.addYearMonthDurationToDateTime`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:addDayTimeDurationToDateTime | `Builtin.addDayTimeDurationToDateTime`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractYearMonthDurationFromDateTime | `Builtin.subtractYearMonthDurationFromDateTime`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractDayTimeDurationFromDateTime | `Builtin.subtractDayTimeDurationFromDateTime`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:addYearMonthDurationToDate | `Builtin.addYearMonthDurationToDate`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:addDayTimeDurationToDate | `Builtin.addDayTimeDurationToDate`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractYearMonthDurationFromDate | `Builtin.subtractYearMonthDurationFromDate`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractDayTimeDurationFromDate | `Builtin.subtractDayTimeDurationFromDate`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:addDayTimeDurationToTime | `Builtin.addDayTimeDurationToTime`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractDayTimeDurationFromTime | `Builtin.subtractDayTimeDurationFromTime`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractDateTimesYieldingYearMonthDuration | `Builtin.subtractDateTimesYieldingYearMonthDuration`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.5 | swrlb:subtractDateTimesYieldingDayTimeDuration | `Builtin.subtractDateTimesYieldingDayTimeDuration`, `builtinCore`/`External.rel` | parameter | `External.rel` (calendar arithmetic) |
| 8.6 | swrlb:resolveURI | `Builtin.resolveURI`, `builtinCore`/`External.rel` | parameter | URI resolution |
| 8.6 | swrlb:anyURI | `Builtin.anyURI`, `builtinCore`/`External.rel` | parameter | URI composition |
| 8.7 | swrlb:listConcat | `Builtin.listConcat`, `builtinCore`/`External.rel` | full | list values (OWL Full only, per the text) |
| 8.7 | swrlb:listIntersection | `Builtin.listIntersection`, `builtinCore`/`External.rel` | full | reading: same members as the common members (Observations) |
| 8.7 | swrlb:listSubtraction | `Builtin.listSubtraction`, `builtinCore`/`External.rel` | full | reading: same members as the difference |
| 8.7 | swrlb:member | `Builtin.member`, `builtinCore`/`External.rel` | full |  |
| 8.7 | swrlb:length | `Builtin.length`, `builtinCore`/`External.rel` | full |  |
| 8.7 | swrlb:first | `Builtin.first`, `builtinCore`/`External.rel` | full |  |
| 8.7 | swrlb:rest | `Builtin.rest`, `builtinCore`/`External.rel` | full | undefined (unsatisfiable) on the empty list |
| 8.7 | swrlb:sublist | `Builtin.sublist`, `builtinCore`/`External.rel` | full | contiguous block; first argument contains the second |
| 8.7 | swrlb:empty | `Builtin.empty`, `builtinCore`/`External.rel` | full |  |
| 8 | Concrete built-in relation and its delegation rule | `builtinCore`, `builtinConcrete`, `builtinRel` | full | `concrete_independent_of_rel` proves the parameter is only consulted outside the concrete fragment |

## Validation

Builtins (`Swrl/Builtins.lean`), all by `decide`:
- `builtin_count` (79 built-ins listed in 8.1 to 8.7), `ofURI_uri`, `Builtin.ofURI?_uri` (URIs identify built-ins).
- Section 3 permissiveness: `swrlb:add` with one argument is unsatisfiable (`sat .add [n 5] = false`); general theorem `builtinRel_wrong_arity`.
- Example 5.1-5 `multiply`, Example 5.1-6 `greaterThanOrEqual`; `mod` and `integerDivide` sign rules; `idiv_mod_identity` (the identity (a idiv b)*b + (a mod b) = a quoted in 8.2).
- String built-ins on the XQuery F&O reference values (`substring`, `translate`, `substring-before/after`, `normalize-space`); list built-ins; untyped-literal ordering with differing language tags.
- `concrete_independent_of_rel`: the parameter is never consulted for concrete built-ins.

Core (`Swrl/Core.lean`):
- Examples 4.1-1 to 4.1-4 as rules (`ex4_1_1` ... `ex4_1_4`), all safe (`ex4_safe`); `ex4_1_1_wellFormed`; `owlLite_examples` (4.1-4 is not OWL Lite).
- Example 4.1-1 semantically: `ex4_1_1_sat` (model with the uncle fact satisfies the rule), `ex4_1_1_unsat` (model without it does not, witnessed by an explicit binding), `exModel_wf`.
- Example 4.1-2: `ex4_1_2_equiv` proves the text's "logically equivalent" claim for the rule and `SubClassOf(Student Person)` (mutual entailment).
- Section 3 facts: empty antecedent / empty consequent (`SatRule_empty_antecedent`, `SatRule_empty_consequent`, `SatRule_empty_empty_false`), unconditional facts (`SatRule_unconditional`), Lloyd-Topor split (`SatRule_split`), monotonicity in the antecedent, atom-order irrelevance, annotations irrelevant, `sameAs`/`differentFrom` complementary, `swrlbMap_implements`.

Concrete (`Swrl/Concrete.lean`):
- Example 5-5 translation to chained `sameAs` (`example` by `rfl`); `ex5_1_1_is_4_1_1` (XML 5.1-1 is abstract 4.1-1); `xml_examples_translate`; `xml_examples_safe` (5.1-1 to 5.1-4, 5.1-6); `ex5_1_5_not_safe`.
- `ex6_1_1_is_5_1_2`, `ex6_1_2_is_5_1_3` (RDF examples equal their XML counterparts), `ex6_1_3_ne_5_1_4b`, `ex4_1_3_ne_5_1_3` (see Observations).
- `intModel_discount_atom`: in an integer model, the built-in atom of Example 5.1-6 holds iff 500 <= total, through the datatype map.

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
17. Section 8.1. `swrlb:equal`: "the first argument and the second argument are the same" does not say whether `1` and `1.0` (or `"1"`) are the same. `swrlb:notEqual` is "the negation of swrlb:equal", which makes it hold for ill-typed pairs, while `lessThan` requires both to be in an implemented type. `lessThanOrEqual` is "less than ... or equal", so it holds of equal booleans or lists although `lessThan` has no ordering for them. Choice: literal reading (structural equality of values; `notEqual` still requires the right number of arguments).
18. Section 8.7. `listIntersection` ("a list containing elements found in both") and `listSubtraction` do not fix order, duplicates, or whether extra elements are allowed; `sublist` ("the list the first argument contains the list the second argument") does not say contiguous or not; the name suggests the opposite direction. Choice: same members as the common members/difference; contiguous block, first contains second. The note that these built-ins are "not usable in OWL DL or OWL Lite" sits uneasily with the claim that SWRL extends OWL DL; in OWL DL the list built-ins are vacuous.
19. Sections 1 and 2.1: "a (possibly empty) set of atoms" against the grammar `{ atom }` (a sequence). Choice: sequence; order and repetition are semantically irrelevant (`SatAntecedent_perm`).
20. Section 3 gives satisfaction for rules and says "The semantic conditions relating to axioms and ontologies are unchanged", but does not say whether interpretations are quantified over a fixed datatype map for entailment. Choice: `Entails` over all well-formed interpretations and `EntailsUnder` for a restricted class.
