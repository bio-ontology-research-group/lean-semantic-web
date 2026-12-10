# RIF Datatypes and Built-Ins 1.0 (Second Edition): Lean translation coverage

## Documents

- RIF Datatypes and Built-Ins 1.0 (Second Edition), W3C Recommendation, https://www.w3.org/TR/rif-dtb/ (the whole document, saved as text; section 5 and the change log read).
- RIF-BLD, https://www.w3.org/TR/rif-bld/, read only for the Ilist/Itail identity used by list flattening.
- The errata page referred to by the specification could not be retrieved (page not found); it was not consulted.
- XML Schema Datatypes 1.1 (lexical and value spaces, minimal conformance Section 5.4) and XPath Functions and Operators were not saved; the XSD and F&O details are modelled from the specification's own text and from memory (see Observation 9).
- Earlier fragment: Owl2Verify/SemWeb/Rif.lean with audit/semweb/rif.md (not edited, not imported).

## Summary

- Lean files: Owl2Verify/SemWeb/Full/RifDtb.lean and parts under Owl2Verify/SemWeb/Full/RifDtb/ (16 files, 3597 lines).
- Coverage rows: 326: full 256, simplified 47, parameter 20, omitted 3.
- Catalogue: 118 built-in functions and 118 built-in predicates (35 casts, 6 numeric, not, 13 string, 44 date/time, 5 PlainLiteral, 14 list; 35 guards, 35 negative guards, 6 numeric, 3 boolean, 4 string, 28 date/time, 2 XML, 1 language range, 2 list, iri-string, literal-not-identical).
- About 364 definitions, 22 theorems and 425 executable examples (`decide`).
- Concrete and executable: integers and decimals (own normalised rational Q), booleans, strings, lists, dates, times and durations (exact rational instants).
- Parameters (structure Params): floating point (FloatFormat), BCP 47, XML well-formedness and canonical form, absolute-IRI test, IRI denotation, Unicode case mapping, regular expression engine, implicit timezone. Params.ref is a test instance only.
- No sorry, axiom, native_decide, unsafe, partial, opaque, implemented_by or extern.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2.1 | Constant "literal"^^<symbolSpaceIri>; literal must be in the lexical space | Const, Const.valid | full |  |
| 2.2 | Base directive Base(<iri>) (absolute IRI) | Directives.base, Directives.wf | full |  |
| 2.2 | Prefix directive Prefix(p <v>), p alphanumeric starting with a letter | Directives.prefixes, isPrefixName, Directives.wf | full |  |
| 2.2 | Assumed prefixes xs, rdf, rif, func, pred | standardPrefixes, Dt.xsNs, Dt.rdfNs, Dt.rifNs, Dt.funcNs, Dt.predNs | full |  |
| 2.2 | Abbreviation of a constant via the directives | Directives.expand, Directives.expandRef | full |  |
| 2.2.1 | Definition (Symbol space): named subset of Const; each symbol in exactly one symbol space | SymbolSpace, Const (carries exactly one space identifier) | full |  |
| 2.2.1 | Lexical space: non-empty set of Unicode strings | SymbolSpace.lexical, Params.xml_nonempty, Params.iri_nonempty, Validation.witness | full | non-emptiness proved by witnesses for the 33 xs: spaces and rif:local; for rdf:XMLLiteral and rif:iri it is a proof field of Params |
| 2.2.1 | Identifier: absolute IRI; identifiers are not constants | SymbolSpace.id : String, Dt.iri | full |  |
| 2.2.1 | Different symbol spaces cannot share identifier or short name | SymbolSpace.distinctIds, distinctShortNames, Validation.stdSymbolSpaces_distinct | full | proved for the standard family; rif:iri and rif:local get short names iri and local, which the document does not give |
| 2.2.1 | Short names are NCNames used for the guard predicates | Dt.shortName, Dt.guardName | simplified | for rdf:PlainLiteral the short name is `text` (as listed) but the guards use `PlainLiteral`; both kept (Observation 1) |
| 2.2.1/2.3 | Symbol space and datatype xs:anyURI: lexical space, value space, lexical-to-value mapping | Dt.anyURI, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | simplified | lexical space = every string (XSD 1.1); value = the string |
| 2.2.1/2.3 | Symbol space and datatype xs:base64Binary: lexical space, value space, lexical-to-value mapping | Dt.base64Binary, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | decoded to bytes; space characters ignored; padding checks |
| 2.2.1/2.3 | Symbol space and datatype xs:boolean: lexical space, value space, lexical-to-value mapping | Dt.boolean, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:date: lexical space, value space, lexical-to-value mapping | Dt.date, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:dateTime: lexical space, value space, lexical-to-value mapping | Dt.dateTime, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | seven-property model, 24:00:00 mapped to next day, timezone range checked |
| 2.2.1/2.3 | Symbol space and datatype xs:dateTimeStamp: lexical space, value space, lexical-to-value mapping | Dt.dateTimeStamp, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | dateTime with timezone |
| 2.2.1/2.3 | Symbol space and datatype xs:double: lexical space, value space, lexical-to-value mapping | Dt.double, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | parameter | value space and rounding are the FloatFormat parameter (IEEE 754 binary64 instance `FloatFormat.ieee 53 (-1022) 1023`) |
| 2.2.1/2.3 | Symbol space and datatype xs:float: lexical space, value space, lexical-to-value mapping | Dt.float, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | parameter | FloatFormat parameter (IEEE binary32 instance) |
| 2.2.1/2.3 | Symbol space and datatype xs:hexBinary: lexical space, value space, lexical-to-value mapping | Dt.hexBinary, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | decoded to bytes |
| 2.2.1/2.3 | Symbol space and datatype xs:decimal: lexical space, value space, lexical-to-value mapping | Dt.decimal, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | value space = rationals with terminating decimal expansion (`Q.isDecimal`) |
| 2.2.1/2.3 | Symbol space and datatype xs:integer: lexical space, value space, lexical-to-value mapping | Dt.integer, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:long: lexical space, value space, lexical-to-value mapping | Dt.long, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:int: lexical space, value space, lexical-to-value mapping | Dt.int, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:short: lexical space, value space, lexical-to-value mapping | Dt.short, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:byte: lexical space, value space, lexical-to-value mapping | Dt.byte, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:nonNegativeInteger: lexical space, value space, lexical-to-value mapping | Dt.nonNegativeInteger, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:positiveInteger: lexical space, value space, lexical-to-value mapping | Dt.positiveInteger, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:unsignedLong: lexical space, value space, lexical-to-value mapping | Dt.unsignedLong, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:unsignedInt: lexical space, value space, lexical-to-value mapping | Dt.unsignedInt, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:unsignedShort: lexical space, value space, lexical-to-value mapping | Dt.unsignedShort, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:unsignedByte: lexical space, value space, lexical-to-value mapping | Dt.unsignedByte, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:nonPositiveInteger: lexical space, value space, lexical-to-value mapping | Dt.nonPositiveInteger, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:negativeInteger: lexical space, value space, lexical-to-value mapping | Dt.negativeInteger, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:string: lexical space, value space, lexical-to-value mapping | Dt.string, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:normalizedString: lexical space, value space, lexical-to-value mapping | Dt.normalizedString, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:token: lexical space, value space, lexical-to-value mapping | Dt.token, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:language: lexical space, value space, lexical-to-value mapping | Dt.language, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*` |
| 2.2.1/2.3 | Symbol space and datatype xs:Name: lexical space, value space, lexical-to-value mapping | Dt.Name, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | XML 1.1 NameStartChar/NameChar ranges |
| 2.2.1/2.3 | Symbol space and datatype xs:NCName: lexical space, value space, lexical-to-value mapping | Dt.NCName, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:NMTOKEN: lexical space, value space, lexical-to-value mapping | Dt.NMTOKEN, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:time: lexical space, value space, lexical-to-value mapping | Dt.time, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | 24:00:00 maps to 00:00:00 |
| 2.2.1/2.3 | Symbol space and datatype xs:dayTimeDuration: lexical space, value space, lexical-to-value mapping | Dt.dayTimeDuration, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | (months, seconds) model |
| 2.2.1/2.3 | Symbol space and datatype xs:yearMonthDuration: lexical space, value space, lexical-to-value mapping | Dt.yearMonthDuration, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | (months, seconds) model |
| 2.2.1/2.3 | rdf:PlainLiteral: lexical space, value space (strings and <string, lang> pairs), mapping | Dt.plainLiteral, plainLex, Val.pl | parameter | language-tag validity is Params.langTag (BCP 47 delegated); the IRI is listed as ...#text (Observation 1) |
| 2.2.1/2.3 | rdf:XMLLiteral: lexical space, value space, mapping | Dt.xmlLiteral, Params.xmlWF, Params.xmlCanon | parameter | well-formedness and canonical XML delegated to RDF Concepts; value represented by its canonical string |
| 2.2.1 | rif:iri: lexical space = absolute IRIs (RFC 3987); no value space | rifIriSpace, Params.absIri, Params.iriDenot | parameter | RFC 3987 grammar not transcribed; `Params.ref` uses an approximation for tests only |
| 2.2.1 | rif:local: lexical space = that of xs:string | rifLocalSpace | full |  |
| 2.2.1 | Not all Unicode strings are valid lexical parts (example "a+2"^^xs:decimal) | Const.valid, Validation examples | full |  |
| 2.2.1 | Dialects include the listed symbol spaces; additional ones allowed | stdSymbolSpaces (36 + 1 listed; list-based, extensible) | full |  |
| 2.2.2 | EBNF: ANGLEBRACKIRI, SYMSPACE, CURIE, Const ::= "UNICODESTRING"^^SYMSPACE \| CONSTSHORT | SymRef, ConstSyntax.long | simplified | abstract syntax over already-tokenised strings; the text-level lexing of IRI_REF, PNAME_LN, PNAME_NS, UNICODESTRING escapes and langtag is not transcribed |
| 2.2.2 | CONSTSHORT: <iri> and CURIE shortcut for rif:iri | ConstSyntax.shortIri | full |  |
| 2.2.2 | CONSTSHORT: "..." shortcut for xs:string | ConstSyntax.shortString | full |  |
| 2.2.2 | CONSTSHORT: NumericLiteral shortcut for xs:integer / xs:decimal / xs:double (no shortcut for "1"^^xs:decimal) | ConstSyntax.shortNumeric, classifyNumeric | full |  |
| 2.2.2 | CONSTSHORT: _NCName shortcut for rif:local (only valid NCNames) | ConstSyntax.shortLocal | full |  |
| 2.2.2 | CONSTSHORT: "..."@langtag shortcut for rdf:PlainLiteral | ConstSyntax.shortPlain | simplified | langtag not validated; the constant's lexical form is s@langtag in the symbol space listed as ...#text |
| 2.2.2 | Reused nonterminals (IRI_REF, PNAME_LN, PNAME_NS, NumericLiteral, NCName, UNICODESTRING, langtag) | SymRef, classifyNumeric, isNCName | parameter | defined in SPARQL/XML-Namespaces/BCP-47; only NumericLiteral and NCName are decided here |
| 2.2.3 | Relative IRIs resolved against the base with RFC 3986 5.2 only (no normalization) | IriResolver, resolveBasic, Directives.resolveIri | parameter | resolver is a parameter; `resolveBasic` is a best-effort reference implementation checked on RFC 3986 examples |
| 2.2.3 | At most one Base directive per document; xml:base in XML syntax | Directives.base : Option String | simplified | xml:base (XML syntax) omitted |
| 2.3 | Definition (Datatype): symbol space with value space and lexical-to-value mapping | Dt, Dt.inVS, Dt.lexToVal | full |  |
| 2.3 | DTS: set of datatypes of a dialect | Params.dts | full |  |
| 2.3 | List of datatypes with derivation sub-items | Dt.all, Dt.parent, Dt.derivesFrom, Dt.intRange | full | 35 datatypes; subset relations checked on witnesses |
| 2.3 | Value spaces / mappings of xs: datatypes are those of XSD | Dt.inVS, Dt.lexToVal | simplified | XSD 1.1 transcribed for the lexical and value spaces used here; XSD facets other than the ones named are not modelled; float/double via parameter |
| 2.3 | Value space and mapping of rdf:PlainLiteral from RDF-PLAINLITERAL; of rdf:XMLLiteral from RDF Concepts | plainLex, Params.xmlWF, Params.xmlCanon | parameter |  |
| 3.1 | Built-ins are External(Expr) with Expr a positional term | Term.external, externalCall | full |  |
| 3.1 | Schema of a built-in f with n arguments: (?X1 ... ?Xn; f(?X1 ... ?Xn)) | builtinSchema, FuncSpec.schema, PredSpec.schema | full |  |
| 3.1 | Named-argument built-ins (RIF-BLD) | Term.named | simplified | syntax only; no built-in of this document uses them |
| 3.2 | Iexternal(σ) for a built-in function must be that function | ExtInterp.Iexternal, ExtInterp.RespectsFunc, FuncSpec.eval | full | outside the domain unspecified: respects_func_exists, respects_func_modify |
| 3.2 | Itruth maps domain elements to t/f only | ExtInterp.Itruth : Obj → Bool | full |  |
| 3.2 | Itruth ∘ Iexternal(σ) agrees with the predicate specification | ExtInterp.RespectsPred, PredSpec.eval | full |  |
| 3.2 | Mappings specified by this document for every built-in | rifDtbCatalogue (118 functions, 118 predicates) | full |  |
| 4 | For each built-in: name, external schema, mapping, domains | FuncSpec, PredSpec, Arity | full |  |
| 4 | Arguments outside the domain: value/truth value unspecified, may vary between implementations | FuncSpec.inDomain, respects_func_unique, respects_func_exists, respects_func_modify, Validation (two interpretations) | full |  |
| 4 | Implementations may abort; only safe interchange is with datatype guards | — | omitted | informative advice, no formal content |
| 4 | Differences from XPath-Functions (errors, functions vs predicates, empty sequence) | none[] none-returning evals; no empty sequences | full |  |
| 4.1.1 | Identity of typed literals through "=" (same point of the value space) | Val equality (DecidableEq Val) | parameter | the "=" predicate belongs to RIF-BLD; here identity of values |
| 4.1.1.1 | pred:literal-not-identical (both values in some datatype of DTS and different) | predLiteralNotIdentical | full |  |
| 4.2 | Schema family (?arg1; pred:is-literal-DATATYPE(?arg1)); no domain restriction; t iff in the value space | guardPred | full |  |
| 4.2 | pred:is-literal-anyURI | guardPred Dt.anyURI | full |  |
| 4.2 | pred:is-literal-base64Binary | guardPred Dt.base64Binary | full |  |
| 4.2 | pred:is-literal-boolean | guardPred Dt.boolean | full |  |
| 4.2 | pred:is-literal-date | guardPred Dt.date | full |  |
| 4.2 | pred:is-literal-dateTime | guardPred Dt.dateTime | full |  |
| 4.2 | pred:is-literal-dateTimeStamp | guardPred Dt.dateTimeStamp | full |  |
| 4.2 | pred:is-literal-double | guardPred Dt.double | full |  |
| 4.2 | pred:is-literal-float | guardPred Dt.float | full |  |
| 4.2 | pred:is-literal-hexBinary | guardPred Dt.hexBinary | full |  |
| 4.2 | pred:is-literal-decimal | guardPred Dt.decimal | full |  |
| 4.2 | pred:is-literal-integer | guardPred Dt.integer | full |  |
| 4.2 | pred:is-literal-long | guardPred Dt.long | full |  |
| 4.2 | pred:is-literal-int | guardPred Dt.int | full |  |
| 4.2 | pred:is-literal-short | guardPred Dt.short | full |  |
| 4.2 | pred:is-literal-byte | guardPred Dt.byte | full |  |
| 4.2 | pred:is-literal-nonNegativeInteger | guardPred Dt.nonNegativeInteger | full |  |
| 4.2 | pred:is-literal-positiveInteger | guardPred Dt.positiveInteger | full |  |
| 4.2 | pred:is-literal-unsignedLong | guardPred Dt.unsignedLong | full |  |
| 4.2 | pred:is-literal-unsignedInt | guardPred Dt.unsignedInt | full |  |
| 4.2 | pred:is-literal-unsignedShort | guardPred Dt.unsignedShort | full |  |
| 4.2 | pred:is-literal-unsignedByte | guardPred Dt.unsignedByte | full |  |
| 4.2 | pred:is-literal-nonPositiveInteger | guardPred Dt.nonPositiveInteger | full |  |
| 4.2 | pred:is-literal-negativeInteger | guardPred Dt.negativeInteger | full |  |
| 4.2 | pred:is-literal-PlainLiteral | guardPred Dt.plainLiteral | full |  |
| 4.2 | pred:is-literal-string | guardPred Dt.string | full |  |
| 4.2 | pred:is-literal-normalizedString | guardPred Dt.normalizedString | full |  |
| 4.2 | pred:is-literal-token | guardPred Dt.token | full |  |
| 4.2 | pred:is-literal-language | guardPred Dt.language | full |  |
| 4.2 | pred:is-literal-Name | guardPred Dt.Name | full |  |
| 4.2 | pred:is-literal-NCName | guardPred Dt.NCName | full |  |
| 4.2 | pred:is-literal-NMTOKEN | guardPred Dt.NMTOKEN | full |  |
| 4.2 | pred:is-literal-time | guardPred Dt.time | full |  |
| 4.2 | pred:is-literal-dayTimeDuration | guardPred Dt.dayTimeDuration | full |  |
| 4.2 | pred:is-literal-yearMonthDuration | guardPred Dt.yearMonthDuration | full |  |
| 4.2 | pred:is-literal-XMLLiteral | guardPred Dt.xmlLiteral | full |  |
| 4.3 | Schema family (?arg1; pred:is-literal-not-DATATYPE(?arg1)); t iff in some value space of DTS but not in DATATYPE's | negGuardPred | full | the document writes `is-literal-not-String` in prose and `is-literal-not-string` in the list (Observation 2) |
| 4.3 | pred:is-literal-not-anyURI | negGuardPred Dt.anyURI | full |  |
| 4.3 | pred:is-literal-not-base64Binary | negGuardPred Dt.base64Binary | full |  |
| 4.3 | pred:is-literal-not-boolean | negGuardPred Dt.boolean | full |  |
| 4.3 | pred:is-literal-not-date | negGuardPred Dt.date | full |  |
| 4.3 | pred:is-literal-not-dateTime | negGuardPred Dt.dateTime | full |  |
| 4.3 | pred:is-literal-not-dateTimeStamp | negGuardPred Dt.dateTimeStamp | full |  |
| 4.3 | pred:is-literal-not-double | negGuardPred Dt.double | full |  |
| 4.3 | pred:is-literal-not-float | negGuardPred Dt.float | full |  |
| 4.3 | pred:is-literal-not-hexBinary | negGuardPred Dt.hexBinary | full |  |
| 4.3 | pred:is-literal-not-decimal | negGuardPred Dt.decimal | full |  |
| 4.3 | pred:is-literal-not-integer | negGuardPred Dt.integer | full |  |
| 4.3 | pred:is-literal-not-long | negGuardPred Dt.long | full |  |
| 4.3 | pred:is-literal-not-int | negGuardPred Dt.int | full |  |
| 4.3 | pred:is-literal-not-short | negGuardPred Dt.short | full |  |
| 4.3 | pred:is-literal-not-byte | negGuardPred Dt.byte | full |  |
| 4.3 | pred:is-literal-not-nonNegativeInteger | negGuardPred Dt.nonNegativeInteger | full |  |
| 4.3 | pred:is-literal-not-positiveInteger | negGuardPred Dt.positiveInteger | full |  |
| 4.3 | pred:is-literal-not-unsignedLong | negGuardPred Dt.unsignedLong | full |  |
| 4.3 | pred:is-literal-not-unsignedInt | negGuardPred Dt.unsignedInt | full |  |
| 4.3 | pred:is-literal-not-unsignedShort | negGuardPred Dt.unsignedShort | full |  |
| 4.3 | pred:is-literal-not-unsignedByte | negGuardPred Dt.unsignedByte | full |  |
| 4.3 | pred:is-literal-not-nonPositiveInteger | negGuardPred Dt.nonPositiveInteger | full |  |
| 4.3 | pred:is-literal-not-negativeInteger | negGuardPred Dt.negativeInteger | full |  |
| 4.3 | pred:is-literal-not-PlainLiteral | negGuardPred Dt.plainLiteral | full |  |
| 4.3 | pred:is-literal-not-string | negGuardPred Dt.string | full |  |
| 4.3 | pred:is-literal-not-normalizedString | negGuardPred Dt.normalizedString | full |  |
| 4.3 | pred:is-literal-not-token | negGuardPred Dt.token | full |  |
| 4.3 | pred:is-literal-not-language | negGuardPred Dt.language | full |  |
| 4.3 | pred:is-literal-not-Name | negGuardPred Dt.Name | full |  |
| 4.3 | pred:is-literal-not-NCName | negGuardPred Dt.NCName | full |  |
| 4.3 | pred:is-literal-not-NMTOKEN | negGuardPred Dt.NMTOKEN | full |  |
| 4.3 | pred:is-literal-not-time | negGuardPred Dt.time | full |  |
| 4.3 | pred:is-literal-not-dayTimeDuration | negGuardPred Dt.dayTimeDuration | full |  |
| 4.3 | pred:is-literal-not-yearMonthDuration | negGuardPred Dt.yearMonthDuration | full |  |
| 4.3 | pred:is-literal-not-XMLLiteral | negGuardPred Dt.xmlLiteral | full |  |
| 4.4.1 | Casting schema family (?arg; DATATYPE-IRI(?arg)); domain = values castable per F&O 17.1 | castFunc, castTo | simplified | F&O 17.1 cast table implemented on values (a value's type annotation is not tracked, see Observation 11); float/double to string only where FloatFormat.canon is defined |
| 4.4.1 | xs:anyURI(?arg) | castFunc Dt.anyURI | full | only from xs:string/xs:anyURI; every string castable as RIF requires |
| 4.4.1 | xs:base64Binary(?arg) | castFunc Dt.base64Binary | full |  |
| 4.4.1 | xs:boolean(?arg) | castFunc Dt.boolean | full |  |
| 4.4.1 | xs:date(?arg) | castFunc Dt.date | simplified | min-conformance restriction modelled as \|year\| ≤ 9999 |
| 4.4.1 | xs:dateTime(?arg) | castFunc Dt.dateTime | simplified | min-conformance restriction modelled as \|year\| ≤ 9999 and 3 fractional digits |
| 4.4.1 | xs:dateTimeStamp(?arg) | castFunc Dt.dateTimeStamp | simplified | as dateTime, plus timezone required |
| 4.4.1 | xs:double(?arg) | castFunc Dt.double | parameter | rounding by FloatFormat |
| 4.4.1 | xs:float(?arg) | castFunc Dt.float | parameter | rounding by FloatFormat |
| 4.4.1 | xs:hexBinary(?arg) | castFunc Dt.hexBinary | full |  |
| 4.4.1 | xs:decimal(?arg) | castFunc Dt.decimal | simplified | min-conformance restriction modelled as ≤ 16 total digits |
| 4.4.1 | xs:integer(?arg) | castFunc Dt.integer | simplified | min-conformance restriction modelled as ≤ 16 total digits |
| 4.4.1 | xs:long(?arg) | castFunc Dt.long | full |  |
| 4.4.1 | xs:int(?arg) | castFunc Dt.int | full |  |
| 4.4.1 | xs:short(?arg) | castFunc Dt.short | full |  |
| 4.4.1 | xs:byte(?arg) | castFunc Dt.byte | full |  |
| 4.4.1 | xs:nonNegativeInteger(?arg) | castFunc Dt.nonNegativeInteger | full |  |
| 4.4.1 | xs:positiveInteger(?arg) | castFunc Dt.positiveInteger | full |  |
| 4.4.1 | xs:unsignedLong(?arg) | castFunc Dt.unsignedLong | full |  |
| 4.4.1 | xs:unsignedInt(?arg) | castFunc Dt.unsignedInt | full |  |
| 4.4.1 | xs:unsignedShort(?arg) | castFunc Dt.unsignedShort | full |  |
| 4.4.1 | xs:unsignedByte(?arg) | castFunc Dt.unsignedByte | full |  |
| 4.4.1 | xs:nonPositiveInteger(?arg) | castFunc Dt.nonPositiveInteger | full |  |
| 4.4.1 | xs:negativeInteger(?arg) | castFunc Dt.negativeInteger | full |  |
| 4.4.1 | xs:string(?arg) | castFunc Dt.string | simplified | float/double only when canonical form is defined; rdf:XMLLiteral accepted as RIF adds |
| 4.4.1 | xs:normalizedString(?arg) | castFunc Dt.normalizedString | full |  |
| 4.4.1 | xs:token(?arg) | castFunc Dt.token | full |  |
| 4.4.1 | xs:language(?arg) | castFunc Dt.language | full |  |
| 4.4.1 | xs:Name(?arg) | castFunc Dt.Name | full |  |
| 4.4.1 | xs:NCName(?arg) | castFunc Dt.NCName | full |  |
| 4.4.1 | xs:NMTOKEN(?arg) | castFunc Dt.NMTOKEN | full |  |
| 4.4.1 | xs:time(?arg) | castFunc Dt.time | full |  |
| 4.4.1 | xs:dayTimeDuration(?arg) | castFunc Dt.dayTimeDuration | full |  |
| 4.4.1 | xs:yearMonthDuration(?arg) | castFunc Dt.yearMonthDuration | full |  |
| 4.4.2 | rdf:XMLLiteral(?arg): domain xs:string values in the lexical space of rdf:XMLLiteral | castFunc Dt.xmlLiteral | parameter | lexical space is Params.xmlWF |
| 4.4.3 | rdf:PlainLiteral(?arg): domain = union of XSD value spaces; mapping as cast to xs:string | castFunc Dt.plainLiteral | simplified | same limits as the cast to xs:string; function IRI taken as ...#PlainLiteral (Observation 1) |
| 4.4.4 | pred:iri-string(?arg1 ?arg2) | predIriString, Params.iriDenot | parameter | I("str"^^rif:iri) is the parameter iriDenot; absolute-IRI test is Params.absIri |
| 4.5.1 | Numeric function family func:numeric-BINOP: domain, promotion rules a1', a2' | numericFunc, promote, numBin, numCmp | simplified | integers/decimals exact; float/double via FloatFormat; results restricted to 16 total digits (Observation 3); decimal division with non-terminating quotient is outside the domain |
| 4.5.1 | func:numeric-add | numericFunc "numeric-add" | simplified | see 4.5.1 family row |
| 4.5.1 | func:numeric-subtract | numericFunc "numeric-subtract" | simplified | see 4.5.1 family row |
| 4.5.1 | func:numeric-multiply | numericFunc "numeric-multiply" | simplified | see 4.5.1 family row |
| 4.5.1 | func:numeric-divide | numericFunc "numeric-divide" | simplified | see 4.5.1 family row |
| 4.5.1 | func:numeric-integer-divide | numericFunc "numeric-integer-divide" | simplified | see 4.5.1 family row |
| 4.5.1 | func:numeric-mod | numericFunc "numeric-mod" | simplified | see 4.5.1 family row |
| 4.5.2.1 | pred:numeric-equal | numericPred "numeric-equal" | full | NaN: equal/lt/gt false; the derived predicates are defined exactly as the text says |
| 4.5.2.2 | pred:numeric-less-than | numericPred "numeric-less-than" | full | NaN: equal/lt/gt false; the derived predicates are defined exactly as the text says |
| 4.5.2.3 | pred:numeric-greater-than | numericPred "numeric-greater-than" | full | NaN: equal/lt/gt false; the derived predicates are defined exactly as the text says |
| 4.5.2.4 | pred:numeric-not-equal | numericPred "numeric-not-equal" | full | NaN: equal/lt/gt false; the derived predicates are defined exactly as the text says |
| 4.5.2.5 | pred:numeric-less-than-or-equal | numericPred "numeric-less-than-or-equal" | full | NaN: equal/lt/gt false; the derived predicates are defined exactly as the text says |
| 4.5.2.6 | pred:numeric-greater-than-or-equal | numericPred "numeric-greater-than-or-equal" | full | NaN: equal/lt/gt false; the derived predicates are defined exactly as the text says |
| 4.6.1.1 | func:not | funcNot | full | mapping line names func:numeric-mod (typo, Observation 4) |
| 4.6.2.1 | pred:boolean-equal | boolPred "boolean-equal" | full |  |
| 4.6.2.2 | pred:boolean-less-than | boolPred "boolean-less-than" | full |  |
| 4.6.2.3 | pred:boolean-greater-than | boolPred "boolean-greater-than" | full |  |
| 4.7.1.1 | func:compare | funcCompare | full | 3-argument form: domain of ?collation is empty, so unspecified |
| 4.7.1.2 | func:concat | funcConcat | full | arguments cast to xs:string |
| 4.7.1.3 | func:string-join | funcStringJoin | full |  |
| 4.7.1.4 | func:substring | funcSubstring | full | fn:round positions, NaN/INF handled with extended reals |
| 4.7.1.5 | func:string-length | funcStringLength | full | length in code points |
| 4.7.1.6 | func:upper-case | funcUpper | parameter | Unicode case mapping is Params.upper |
| 4.7.1.7 | func:lower-case | funcLower | parameter | Params.lower |
| 4.7.1.8 | func:encode-for-uri | funcEncodeForUri | full | UTF-8 percent encoding |
| 4.7.1.9 | func:iri-to-uri | funcIriToUri | full | schema variable ?iri vs ?arg mismatch (Observation 5) |
| 4.7.1.10 | func:escape-html-uri | funcEscapeHtmlUri | full | schema variable ?uri vs ?arg mismatch (Observation 5) |
| 4.7.1.11 | func:substring-before | funcSubstringBefore | full | codepoint collation only |
| 4.7.1.12 | func:substring-after | funcSubstringAfter | full | codepoint collation only |
| 4.7.1.13 | func:replace | funcReplace | parameter | XPath regular expressions: Params.regex.replaceP |
| 4.7.2.1 | pred:contains | predContains | full |  |
| 4.7.2.2 | pred:starts-with | predStartsWith | full |  |
| 4.7.2.3 | pred:ends-with | predEndsWith | full | schema is written fn:ends-with (Observation 5) |
| 4.7.2.4 | pred:matches | predMatches | parameter | Params.regex.matchP; mapping text says pred:matches (Observation 5) |
| 4.8.1.1 | func:year-from-dateTime | funcsExtract entry "year-from-dateTime" | full |  |
| 4.8.1.2 | func:month-from-dateTime | funcsExtract entry "month-from-dateTime" | full |  |
| 4.8.1.3 | func:day-from-dateTime | funcsExtract entry "day-from-dateTime" | full |  |
| 4.8.1.4 | func:hours-from-dateTime | funcsExtract entry "hours-from-dateTime" | full |  |
| 4.8.1.5 | func:minutes-from-dateTime | funcsExtract entry "minutes-from-dateTime" | full |  |
| 4.8.1.6 | func:seconds-from-dateTime | funcsExtract entry "seconds-from-dateTime" | full |  |
| 4.8.1.7 | func:year-from-date | funcsExtract entry "year-from-date" | full |  |
| 4.8.1.8 | func:month-from-date | funcsExtract entry "month-from-date" | full |  |
| 4.8.1.9 | func:day-from-date | funcsExtract entry "day-from-date" | full |  |
| 4.8.1.10 | func:hours-from-time | funcsExtract entry "hours-from-time" | full |  |
| 4.8.1.11 | func:minutes-from-time | funcsExtract entry "minutes-from-time" | full |  |
| 4.8.1.12 | func:seconds-from-time | funcsExtract entry "seconds-from-time" | full |  |
| 4.8.1.13 | func:years-from-duration | funcsExtract entry "years-from-duration" | full |  |
| 4.8.1.14 | func:months-from-duration | funcsExtract entry "months-from-duration" | full |  |
| 4.8.1.15 | func:days-from-duration | funcsExtract entry "days-from-duration" | full |  |
| 4.8.1.16 | func:hours-from-duration | funcsExtract entry "hours-from-duration" | full |  |
| 4.8.1.17 | func:minutes-from-duration | funcsExtract entry "minutes-from-duration" | full |  |
| 4.8.1.18 | func:seconds-from-duration | funcsExtract entry "seconds-from-duration" | full |  |
| 4.8.1.19 | func:timezone-from-dateTime | funcsExtract entry "timezone-from-dateTime" | full |  |
| 4.8.1.20 | func:timezone-from-date | funcsExtract entry "timezone-from-date" | full |  |
| 4.8.1.21 | func:timezone-from-time | funcsExtract entry "timezone-from-time" | full |  |
| 4.8.1.22 | func:subtract-dateTimes | funcsDuration entry "subtract-dateTimes" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.23 | func:subtract-dates | funcsDuration entry "subtract-dates" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.24 | func:subtract-times | funcsDuration entry "subtract-times" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.25 | func:add-yearMonthDurations | funcsDuration entry "add-yearMonthDurations" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.26 | func:subtract-yearMonthDurations | funcsDuration entry "subtract-yearMonthDurations" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.27 | func:multiply-yearMonthDuration | funcsDuration entry "multiply-yearMonthDuration" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.28 | func:divide-yearMonthDuration | funcsDuration entry "divide-yearMonthDuration" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.29 | func:divide-yearMonthDuration-by-yearMonthDuration | funcsDuration entry "divide-yearMonthDuration-by-yearMonthDuration" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.30 | func:add-dayTimeDurations | funcsDuration entry "add-dayTimeDurations" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.31 | func:subtract-dayTimeDurations | funcsDuration entry "subtract-dayTimeDurations" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.32 | func:multiply-dayTimeDuration | funcsDuration entry "multiply-dayTimeDuration" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.33 | func:divide-dayTimeDuration | funcsDuration entry "divide-dayTimeDuration" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.34 | func:divide-dayTimeDuration-by-dayTimeDuration | funcsDuration entry "divide-dayTimeDuration-by-dayTimeDuration" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.35 | func:add-yearMonthDuration-to-dateTime | funcsAddDur entry "add-yearMonthDuration-to-dateTime" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.36 | func:add-yearMonthDuration-to-date | funcsAddDur entry "add-yearMonthDuration-to-date" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.37 | func:add-dayTimeDuration-to-dateTime | funcsAddDur entry "add-dayTimeDuration-to-dateTime" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.38 | func:add-dayTimeDuration-to-date | funcsAddDur entry "add-dayTimeDuration-to-date" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.39 | func:add-dayTimeDuration-to-time | funcsAddDur entry "add-dayTimeDuration-to-time" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.40 | func:subtract-yearMonthDuration-from-dateTime | funcsAddDur entry "subtract-yearMonthDuration-from-dateTime" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.41 | func:subtract-yearMonthDuration-from-date | funcsAddDur entry "subtract-yearMonthDuration-from-date" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.42 | func:subtract-dayTimeDuration-from-dateTime | funcsAddDur entry "subtract-dayTimeDuration-from-dateTime" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.43 | func:subtract-dayTimeDuration-from-date | funcsAddDur entry "subtract-dayTimeDuration-from-date" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.1.44 | func:subtract-dayTimeDuration-from-time | funcsAddDur entry "subtract-dayTimeDuration-from-time" | simplified | domain restricted to values within XSD 5.4 minimal conformance, modelled by dtConf/durConf (simplified: not checked against saved text, Observation 9) |
| 4.8.2.1 | pred:dateTime-equal | predsDateTime entry "dateTime-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.2 | pred:dateTime-less-than | predsDateTime entry "dateTime-less-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.3 | pred:dateTime-greater-than | predsDateTime entry "dateTime-greater-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.4 | pred:date-equal | predsDateTime entry "date-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.5 | pred:date-less-than | predsDateTime entry "date-less-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.6 | pred:date-greater-than | predsDateTime entry "date-greater-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.7 | pred:time-equal | predsDateTime entry "time-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.8 | pred:time-less-than | predsDateTime entry "time-less-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.9 | pred:time-greater-than | predsDateTime entry "time-greater-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.10 | pred:duration-equal | predsDateTime entry "duration-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.11 | pred:dayTimeDuration-less-than | predsDateTime entry "dayTimeDuration-less-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.12 | pred:dayTimeDuration-greater-than | predsDateTime entry "dayTimeDuration-greater-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.13 | pred:yearMonthDuration-less-than | predsDateTime entry "yearMonthDuration-less-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.14 | pred:yearMonthDuration-greater-than | predsDateTime entry "yearMonthDuration-greater-than" | full | implicit timezone is Params.implicitTz |
| 4.8.2.15 | pred:dateTime-not-equal | predsDateTime entry "dateTime-not-equal" | full |  |
| 4.8.2.16 | pred:dateTime-less-than-or-equal | predsDateTime entry "dateTime-less-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.17 | pred:dateTime-greater-than-or-equal | predsDateTime entry "dateTime-greater-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.18 | pred:date-not-equal | predsDateTime entry "date-not-equal" | full |  |
| 4.8.2.19 | pred:date-less-than-or-equal | predsDateTime entry "date-less-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.20 | pred:date-greater-than-or-equal | predsDateTime entry "date-greater-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.21 | pred:time-not-equal | predsDateTime entry "time-not-equal" | full |  |
| 4.8.2.22 | pred:time-less-than-or-equal | predsDateTime entry "time-less-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.23 | pred:time-greater-than-or-equal | predsDateTime entry "time-greater-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.24 | pred:duration-not-equal | predsDateTime entry "duration-not-equal" | full |  |
| 4.8.2.25 | pred:dayTimeDuration-less-than-or-equal | predsDateTime entry "dayTimeDuration-less-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.26 | pred:dayTimeDuration-greater-than-or-equal | predsDateTime entry "dayTimeDuration-greater-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.27 | pred:yearMonthDuration-less-than-or-equal | predsDateTime entry "yearMonthDuration-less-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8.2.28 | pred:yearMonthDuration-greater-than-or-equal | predsDateTime entry "yearMonthDuration-greater-than-or-equal" | full | implicit timezone is Params.implicitTz |
| 4.8 | Date/time values: seven components; timezone optional; normalisation to UTC before comparing | DTV, DateV, TimeV, Dur, dtInstant | full | preamble text calls the sixth component 'second' (Observation 27) |
| 4.9.1 | pred:XMLLiteral-equal | predsXml | parameter | equality of canonical strings (Params.xmlCanon) |
| 4.9.2 | pred:XMLLiteral-not-equal | predsXml | parameter | 'same domains as pred:XMLLiteral-equal' (text says pred:time-not-equal, Observation 6) |
| 4.10.1.1 | func:PlainLiteral-from-string-lang | funcsPlainLiteral entry | full | language tag validity is Params.langTag |
| 4.10.1.2 | func:string-from-PlainLiteral | funcsPlainLiteral entry | full |  |
| 4.10.1.3 | func:lang-from-PlainLiteral | funcsPlainLiteral entry | full |  |
| 4.10.1.4 | func:PlainLiteral-compare | funcsPlainLiteral entry | full |  |
| 4.10.1.5 | func:PlainLiteral-length | funcsPlainLiteral entry | full |  |
| 4.10.2.1 | pred:matches-language-range | predsPlainLiteral | parameter | RFC 4647 basic filtering implemented; range must be a valid tag per Params.langTag (Observation 12) |
| 4.11 | Lists vs XPath sequences (zero-based, nested, atomic ≠ singleton) | Obj.lst, Obj.openl | full |  |
| 4.11.1 | Position numbering: from zero, negative counts back | normPos | full |  |
| 4.11.2 | Item comparison by RIF equality (not datatype equality) | Obj.beq, BEq Obj | simplified | identity of domain elements (structural), not equality derived from a rule set; the document notes that entailments may fail for non-literal items |
| 4.11.3.1 | pred:is-list (Ilist or Itail range) | predsList | full | general open lists with a non-list tail: Obj.openl |
| 4.11.3.2 | pred:list-contains | predsList | full |  |
| 4.11.4.1 | func:make-list | funcsList entry "make-list" | full |  |
| 4.11.4.2 | func:count | funcsList entry "count" | full |  |
| 4.11.4.3 | func:get | funcsList entry "get" | full |  |
| 4.11.4.4 | func:sublist | funcsList entry "sublist" | full | examples and text disagree (Observation 13); examples followed |
| 4.11.4.5 | func:append | funcsList entry "append" | full |  |
| 4.11.4.6 | func:concatenate | funcsList entry "concatenate" | full |  |
| 4.11.4.7 | func:insert-before | funcsList entry "insert-before" | full |  |
| 4.11.4.8 | func:remove | funcsList entry "remove" | full |  |
| 4.11.4.9 | func:reverse | funcsList entry "reverse" | full |  |
| 4.11.4.10 | func:index-of | funcsList entry "index-of" | full |  |
| 4.11.4.11 | func:union | funcsList entry "union" | full | informal mapping in the document, formalised as ordered de-duplicated lists (Observation 14) |
| 4.11.4.12 | func:distinct-values | funcsList entry "distinct-values" | full | informal mapping in the document, formalised as ordered de-duplicated lists (Observation 14) |
| 4.11.4.13 | func:intersect | funcsList entry "intersect" | full | informal mapping in the document, formalised as ordered de-duplicated lists (Observation 14) |
| 4.11.4.14 | func:except | funcsList entry "except" | full | informal mapping in the document, formalised as ordered de-duplicated lists (Observation 14) |
| 6 | External terms External(τ), τ positional/named/frame/equality/classification; External(p τ) shorthand | Term, Term.external | simplified | term syntax restricted to the constructors needed for schemas |
| 6 | Definition (Schema for external term): (?X1 ... ?Xn; τ), distinct variables of τ, order matters | Schema, Schema.wf, Schema.varsOk, Schema.canonTerm, Schema.equiv | full | definition requires τ positional or named-argument; its own examples use frames (Observation 25): Schema.wf literal, Schema.wfFLD general |
| 6 | Instantiation of a schema by simultaneous substitution | Schema.InstOf, Term.subst | full |  |
| 6 | A variable cannot be an instantiation, so External(?X) is not well-formed | Validation.var_not_instance | full |  |
| 6 | Definition (Coherent set of external schemas) | Coherent, Validation.builtinSchemas_coherent | full |  |
| 6 | External schemas are not part of the language (part of the grammar) | — | omitted | explanatory remark |
| 7 | Appendix: changes from CR | — | omitted | non-normative change log |


## Validation

- Every part compiles with zero errors (one deprecation warning in Semantics).
- Examples in Validation.lean and Check*.lean check: lexical and value spaces and mappings of the datatypes, symbol-space distinctness, directives and shortcuts, relative-IRI resolution, schema instantiation and coherence, every list example of Section 4.11, the examples of the XPath functions the built-ins adapt (numeric, string, date/time, duration), guards and negative guards, casts.
- Theorems: symbol-space identifiers and short names distinct; xs:string value space inside rdf:PlainLiteral; integer inside decimal; two schemas with swapped variables are not coherent; a variable is not an instance; the catalogue schemas are coherent; respects_func_unique / exists / modify; guard totality; negative guard = complement on DTS; numeric-not-equal = not numeric-equal; compare antisymmetry; union = distinct-values of concatenate; reverse involutive; count of make-list.
- Axioms: all 22 theorems depend only on propext, Classical.choice and Quot.sound (subsets of these); checked with #print axioms in a scratch file outside the repository. Examples use decide (and decide +kernel), no native_decide.

## Stated claims not proved

- "Different symbol spaces cannot share identifier or short name" is proved for the standard family only, not for every dialect.
- The informal claim that implementations follow F&O exactly is not proved; only the examples are checked.
- Behaviour with the parameters (float rounding, regular expressions, case mapping) is checked only on Params.ref; the properties required of a parameter are fields or proof fields of Params.
- Entailment-level claims of Section 4.11 (e.g. reasoning about lists with open tails) are not proved.

## Observations

Each entry: section, verbatim quote, choice made, whether already in the earlier audit.

1. Section 2.2.1 / 2.3. Quote: "rdf:PlainLiteral (http://www.w3.org/1999/02/22-rdf-syntax-ns#text), short name: text." The guards are named pred:is-literal-PlainLiteral and the casting function is rdf:PlainLiteral. Choice: Symbol-space IRI modelled as listed (#text); guard names use PlainLiteral through a separate guardName; cast IRI taken as #PlainLiteral. Status: new (possible defect: the RDF-PLAINLITERAL datatype IRI is ...#PlainLiteral).
2. Section 4.3. Quote: "we use pred:is-literal-not-String for the negative guard predicate for xs:string" while the list names pred:is-literal-not-string. Choice: Lower-case string used. Status: new (typo).
3. Section 4.5.1. Quote: "...or a value from the xs:decimal value spaces expressible with sixteen total digits, i.e., RIF requires minimal conformance" (the word "outside" used in the duration sections is missing). Choice: Read as: results needing more than 16 total digits are outside the domain. Status: new (wording defect).
4. Section 4.6.1.1. Quote: "Iexternal( ?arg ; func:numeric-mod(?arg) )(a1) = res such that res is the result of fn:not(a1)" Choice: Mapping modelled for func:not. Status: new (copy-paste error).
5. Sections 4.7.1.9, 4.7.1.10, 4.7.2.3, 4.7.2.4. Quote: Schema "( ?uri ;func:escape-html-uri( ?arg ) )"; the ends-with schema is written with fn:ends-with; the matches mapping reads "pred:matches(i p f) returns true". Choice: Schemas normalised to pred:/func: names with the argument variables of the mapping. Status: new (typos).
6. Section 4.9.2. Quote: "The predicate pred:time-not-equal has the same domains as pred:XMLLiteral-equal" Choice: Read as pred:XMLLiteral-not-equal. Status: new (typo).
7. Section 4.8.2.24. Quote: "The predicate pred:duration-equal has the same domains as pred:duration-equal and is true whenever pred:duration-equal is false." Choice: Read as pred:duration-not-equal. Status: new (typo).
8. Sections 4.8.2.26, 4.8.2.28. Quote: The or-equal schemas for dayTimeDuration and yearMonthDuration name pred:dayTimeDuration-greater-than and pred:yearMonthDuration--greater-than. Choice: Normalised to the or-equal names. Status: new (typos).
9. Sections 4.5.1, 4.8. Quote: "RIF requires minimal conformance as defined in Section 5.4 of [XML Schema Datatypes]" Choice: Section 5.4 of XSD is not in the saved text. Bounds modelled from memory (dtConf, durConf, decOk: at most 16 total digits, year range and 3 fractional second digits): simplified, not checked against saved text. Status: new (the limits are not stated in this document).
10. Section 4.1.1.1 / 4.3. Quote: "The semantics of negative guards may be surprising." Choice: Implemented exactly: a negative guard is true iff the value is in the value space of some datatype of DTS and not in the named one. Status: already noted by the document.
11. Section 4.4.1. Quote: Casting is defined on values of the F&O type system. Choice: The source type annotation is not tracked at the value level, so a zero duration casts to its canonical string by value (P0M vs PT0S). Status: new (limit).
12. Section 4.10.2.1. Quote: "values of value space xs:string that correspond to valid language tags according to [BCP-47] for ?range" Choice: The range * of RFC 4647 is not a valid BCP-47 tag, so is outside the domain; modelled literally. Status: new (possible defect).
13. Section 4.11.4.4. Quote: "Ilist(ti ... tj) ... such that i and j correspond to positions between 0 and n ... In case i is omitted it defaults to n." The examples show sublist(l 0 5) and sublist(l 0 10) on a five-element list, and sublist(l 0 0) = List(). Choice: Followed the examples and prose: exclusive stop, clamped; a missing start is 0 (not n). Status: new (possible defect: formal mapping contradicts examples).
14. Section 4.11.4. Quote: func:union, intersect, except and distinct-values are described informally. Choice: Formalised as ordered, duplicate-free lists; union = distinct-values of concatenate (theorem). Status: new (informal text).
15. Section 4.11.4 make-list. Quote: Domains list ?item0 ... ?itemn, inconsistent with schema indices. Choice: Variadic. Status: new (typo).
16. Sections 4.8.1.13, 4.8.1.14. Quote: years-from-duration and months-from-duration lack the sentence "unspecified outside the domain". Choice: Same treatment as the others. Status: new (omission).
17. Section 4 preamble. Quote: Arguments outside the domain: the value is unspecified and may vary between implementations. Choice: ExtInterp with respects_func_exists / respects_func_modify; two interpretations differing outside the domain are exhibited. Status: already in earlier audit (rif.md: ill-typed built-in arguments, not a finding).
18. Section 2.1 / 2.2.1. Quote: Constants of different lexical form in one symbol space. Choice: "01"^^xs:integer and "1"^^xs:integer have the same value but are distinct constants; stated as examples. Status: already in earlier audit (RIF-1).
25. Section 6. Quote: "τ is a positional or a named-argument term." The Appendix examples use frames ?X[foo->?Y] and an External with an equality/classification. Choice: Schema.wf literal reading; Schema.wfFLD general reading. Status: new (possible defect: definition vs own examples).
27. Section 4.8. Quote: Date/time values are "represented as seven components" with a sixth component called "second". Choice: Seven-property model used. Status: new (minor wording).
