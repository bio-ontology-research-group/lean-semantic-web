# RIF Datatypes and Built-Ins 1.0 (Second Edition): Lean translation coverage

## Documents

- RIF Datatypes and Built-Ins 1.0 (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-dtb/ (saved as dtb.html / dtb.txt; section 5 and the change log read).
- RIF-BLD, https://www.w3.org/TR/rif-bld/ (bld.txt), read for the Ilist/Itail identity and the semantics of equality.
- XML Schema Definition Language 1.1 Part 2: Datatypes, https://www.w3.org/TR/xmlschema11-2/ (xsd11.txt): lexical and value spaces, floatingPointRound, Section 5.4 minimal conformance.
- XPath Functions and Operators 1.0, https://www.w3.org/TR/xpath-functions/ (fo10.txt): the functions the built-ins are adapted from, Section 10.1.1, 10.6, 17.1.
- rdf:PlainLiteral, https://www.w3.org/TR/rdf-plain-literal/ (plainliteral.txt).
- SPARQL 1.0 Query Language, grammar Appendix A (sparql10.txt): terminals reused by Section 2.2.2.
- RFC 3986 (rfc3986.txt), RFC 3987 (rfc3987.txt), RFC 5646 (rfc5646.txt), RFC 4647 (rfc4647.txt), fetched from www.rfc-editor.org in the completion pass.
- Saved under <scratch>/full/rif-dtb/src/.
- The errata page referred to by the specification could not be retrieved (page not found); it was not consulted.
- Earlier fragment: Owl2Verify/SemWeb/Rif.lean with audit/semweb/rif.md (not edited, not imported).

## Summary

- Lean files: Owl2Verify/SemWeb/Full/RifDtb.lean and parts under Owl2Verify/SemWeb/Full/RifDtb/ (18 part files, 4441 lines; before the completion pass 16 files, 3597 lines).
- Coverage rows: 331: full 318, simplified 0, parameter 10, omitted 0, informative 3.
- Catalogue: 118 built-in functions and 118 built-in predicates (35 casts, 6 numeric, not, 13 string, 44 date/time, 5 PlainLiteral, 14 list; 35 guards, 35 negative guards, 6 numeric, 3 boolean, 4 string, 28 date/time, 2 XML, 1 language range, 2 list, iri-string, literal-not-identical).
- About 471 definitions, 23 theorems and 641 executable examples (`decide`, `decide +kernel`, `rfl`).
- Concrete and executable: integers and decimals (own normalised rational Q), IEEE floats as XSD defines them, booleans, strings, lists, dates, times and durations (exact rational instants); the grammars of IRIs (RFC 3987), language tags (RFC 5646), constants (Section 2.2.2), IRI resolution (RFC 3986) and extended filtering (RFC 4647).
- Remaining parameters (structure Params): rdf:XMLLiteral well-formedness and canonical form, the interpretation of IRI constants, Unicode case mapping, XPath regular expressions, the implicit timezone. Params.ref is a test instance only.
- Three most important limits: rdf:XMLLiteral (needs an XML parser and exclusive canonicalisation); `fn:upper-case`/`fn:lower-case` (Unicode case tables); `fn:matches`/`fn:replace` (XPath regular-expression engine).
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
| 2.2.1 | Lexical space: non-empty set of Unicode strings | SymbolSpace.lexical, Params.xml_nonempty, Validation.witness | full | non-emptiness proved by witnesses for the 35 datatypes (`witness`), rif:local and rif:iri (examples in Validation); for rdf:XMLLiteral it is the proof field Params.xml_nonempty |
| 2.2.1 | Identifier: absolute IRI; identifiers are not constants | SymbolSpace.id : String, Dt.iri | full |  |
| 2.2.1 | Different symbol spaces cannot share identifier or short name | SymbolSpace.distinctIds, distinctShortNames, Validation.stdSymbolSpaces_distinct | full | proved for the standard family; rif:iri and rif:local get short names iri and local, which the document does not give |
| 2.2.1 | Short names are NCNames used for the guard predicates | Dt.shortName, Dt.guardName | full | both the listed short name `text` and the guard name `PlainLiteral` are kept (Observation 1) |
| 2.2.1/2.3 | Symbol space and datatype xs:anyURI: lexical space, value space, lexical-to-value mapping | Dt.anyURI, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | XSD 1.1 3.3.17 (saved text): lexical space = value space = strings of XML `Char` characters (`allXmlChars`); every such string castable, as RIF requires |
| 2.2.1/2.3 | Symbol space and datatype xs:base64Binary: lexical space, value space, lexical-to-value mapping | Dt.base64Binary, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | decoded to bytes; space characters ignored; padding checks |
| 2.2.1/2.3 | Symbol space and datatype xs:boolean: lexical space, value space, lexical-to-value mapping | Dt.boolean, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:date: lexical space, value space, lexical-to-value mapping | Dt.date, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:dateTime: lexical space, value space, lexical-to-value mapping | Dt.dateTime, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | seven-property model, 24:00:00 mapped to next day, timezone range checked |
| 2.2.1/2.3 | Symbol space and datatype xs:dateTimeStamp: lexical space, value space, lexical-to-value mapping | Dt.dateTimeStamp, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | dateTime with timezone |
| 2.2.1/2.3 | Symbol space and datatype xs:double: lexical space, value space, lexical-to-value mapping | Dt.double, Dt.inVS, Dt.lexToVal, xsdDouble, Params.XsdFloats | full | XSD 1.1 3.3.5: m * 2^e, |m| < 2^53, -1074 <= e <= 971, +-0, +-INF, NaN; lexical mapping rounds with floatingPointRound(nV, 53, -1074, 971) = `xsdDouble` (`FloatFormat.ieee 53 (-1022) 1023`); a dialect satisfying `Params.XsdFloats` uses it (Params.ref does); overflow to ±INF as in IEEE (Observation 36, refuted on review) |
| 2.2.1/2.3 | Symbol space and datatype xs:float: lexical space, value space, lexical-to-value mapping | Dt.float, Dt.inVS, Dt.lexToVal, xsdFloat, Params.XsdFloats | full | XSD 1.1 3.3.4: |m| < 2^24, -149 <= e <= 104; floatingPointRound(nV, 24, -149, 104) = `xsdFloat`; required by `Params.XsdFloats` (Observation 36) |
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
| 2.2.1/2.3 | Symbol space and datatype xs:string: lexical space, value space, lexical-to-value mapping | Dt.string, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | XSD 1.1 3.3.1: strings of XML `Char` characters (`allXmlChars`); added in the completion pass |
| 2.2.1/2.3 | Symbol space and datatype xs:normalizedString: lexical space, value space, lexical-to-value mapping | Dt.normalizedString, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:token: lexical space, value space, lexical-to-value mapping | Dt.token, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:language: lexical space, value space, lexical-to-value mapping | Dt.language, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*` |
| 2.2.1/2.3 | Symbol space and datatype xs:Name: lexical space, value space, lexical-to-value mapping | Dt.Name, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | XML 1.1 NameStartChar/NameChar ranges |
| 2.2.1/2.3 | Symbol space and datatype xs:NCName: lexical space, value space, lexical-to-value mapping | Dt.NCName, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:NMTOKEN: lexical space, value space, lexical-to-value mapping | Dt.NMTOKEN, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full |  |
| 2.2.1/2.3 | Symbol space and datatype xs:time: lexical space, value space, lexical-to-value mapping | Dt.time, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | 24:00:00 maps to 00:00:00 |
| 2.2.1/2.3 | Symbol space and datatype xs:dayTimeDuration: lexical space, value space, lexical-to-value mapping | Dt.dayTimeDuration, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | (months, seconds) model |
| 2.2.1/2.3 | Symbol space and datatype xs:yearMonthDuration: lexical space, value space, lexical-to-value mapping | Dt.yearMonthDuration, Dt.inVS, Dt.lexToVal, Dt.symbolSpace | full | (months, seconds) model |
| 2.2.1/2.3 | rdf:PlainLiteral: lexical space, value space (strings and <string, lang> pairs), mapping | Dt.plainLiteral, plainLex, Val.pl | full | lexical form `abc@langTag`, `langTag` empty or matching RFC 5646 `langtag` (`bcp47WF`, transcribed; well-formed class as RDF-PLAINLITERAL Sec. 2 says); characters restricted to XML `Char` (RDF-PLAINLITERAL Sec. 2); the IRI is listed as ...#text (Observation 1) |
| 2.2.1/2.3 | rdf:XMLLiteral: lexical space, value space, mapping | Dt.xmlLiteral, Params.xmlWF, Params.xmlCanon | parameter | well-formedness and canonical XML delegated to RDF Concepts; value represented by its canonical string |
| 2.2.1 | rif:iri: lexical space = absolute IRIs (RFC 3987); no value space | rifIriSpace, isAbsIri | full | lexical space = RFC 3987 `IRI` production (`isAbsIri`, transcribed ABNF, see the RFC 3987 row); no value space; the denotation of IRI constants is Params.iriDenot (row 4.4.4); Observation 28 for `IRI` vs `absolute-IRI` |
| 2.2.1 (RFC 3987 2.2) | ABNF of IRIs: IRI, ihier-part, iauthority, iuserinfo, ihost, IP-literal, IPvFuture, IPv6address, IPv4address, dec-octet, ireg-name, port, ipath-abempty/absolute/rootless/noscheme/empty, isegment(-nz)(-nc), ipchar, iquery, ifragment, iunreserved, ucschar, iprivate, pct-encoded, sub-delims, absolute-IRI, irelative-ref, IRI-reference | iriP, ihierPart, iauthority, ihost, ipLiteral, ipvFuture, ipv6address, ipv4address, decOctet, iregName, port, ipathAbempty, ipathAbsolute, ipathRootless, isegmentNzNc, ipcharP, iquery, ifragment, iunreservedC, ucschar, iprivate, pctEncoded, subDelimsC, absoluteIriP, irelativeRef, iriReferenceP | full | completion pass; backtracking recogniser exploring every alternative; checks in CheckComplete (IPv6, IPvFuture, non-ASCII host, invalid percent escape, two fragments) |
| 2.2.1/2.3 (XSD 1.1 3.3.1, 3.3.17) | Characters of xs:string, xs:anyURI, rif:local: XML `Char` production | xmlCharC, allXmlChars | full | completion pass |
| 2.2.1/2.3 (RFC 5646 2.1) | ABNF of `langtag`: language, extlang, script, region, variant, extension, singleton, privateuse | langtagP, languageP, extlangP, scriptP, regionP, variantP, extensionP, singletonP, privateuseP, bcp47WF | full | completion pass; grandfathered tags and private-use-only tags are `Language-Tag` alternatives, not `langtag`, so they are rejected as RDF-PLAINLITERAL requires |
| 2.2.1 | rif:local: lexical space = that of xs:string | rifLocalSpace | full |  |
| 2.2.1 | Not all Unicode strings are valid lexical parts (example "a+2"^^xs:decimal) | Const.valid, Validation examples | full |  |
| 2.2.1 | Dialects include the listed symbol spaces; additional ones allowed | stdSymbolSpaces (36 + 1 listed; list-based, extensible) | full |  |
| 2.2.2 | EBNF: ANGLEBRACKIRI, SYMSPACE, CURIE, Const ::= "UNICODESTRING"^^SYMSPACE \| CONSTSHORT | ConstSyntax, SymRef, parseConstText, parseSymRef, scanString | full | `parseConstText` recognises the EBNF at text level and returns the abstract `ConstSyntax`; IRI_REF, PNAME_*, NumericLiteral and the escapes transcribed from the saved SPARQL 1.0 grammar (Observation 29) |
| 2.2.2 | CONSTSHORT: <iri> and CURIE shortcut for rif:iri | ConstSyntax.shortIri | full |  |
| 2.2.2 | CONSTSHORT: "..." shortcut for xs:string | ConstSyntax.shortString | full |  |
| 2.2.2 | CONSTSHORT: NumericLiteral shortcut for xs:integer / xs:decimal / xs:double (no shortcut for "1"^^xs:decimal) | ConstSyntax.shortNumeric, classifyNumeric | full |  |
| 2.2.2 | CONSTSHORT: _NCName shortcut for rif:local (only valid NCNames) | ConstSyntax.shortLocal | full |  |
| 2.2.2 | CONSTSHORT: "..."@langtag shortcut for rdf:PlainLiteral | ConstSyntax.shortPlain | full | langtag checked with `langtagP` in `parseConstText`; the constant's lexical form is s@langtag in the symbol space listed as ...#text (Observation 1) |
| 2.2.2 | Reused nonterminals (IRI_REF, PNAME_LN, PNAME_NS, NumericLiteral, NCName, UNICODESTRING, langtag) | iriRefP, pnameLnP, pnameNsP, pnPrefixP, pnLocalP, numericLiteralP, scanString, isNCName, langtagP | full | IRI_REF, PNAME_LN, PNAME_NS, PN_PREFIX, PN_LOCAL, NumericLiteral, UNICODESTRING escapes transcribed from SPARQL 1.0; NCName from XML Names; langtag from RFC 5646 |
| 2.2.3 | Relative IRIs resolved against the base with RFC 3986 5.2 only (no normalization) | resolveRfc3986, parseUriRef, resolveRef, removeDotSegments, mergePaths, UriRef.recompose, Directives.expandText, IriResolver, resolveBasic | full | `resolveRfc3986`: RFC 3986 Sec. 5.2.2 (strict) with 5.2.3 merge, 5.2.4 remove_dot_segments, Appendix B parsing and 5.3 recomposition transcribed, no normalisation; all examples of RFC 3986 Sec. 5.4 checked; `Directives.expandText` uses it; the earlier `resolveBasic` is kept but superseded |
| 2.2.3 | At most one Base directive per document; xml:base in XML syntax | Directives.base : Option String | full | At most one Base directive per document is the type `Option String` of the field `Directives.base`; in the XML syntax the same base IRI is given by xml:base, which is the same field (the XML serialisation itself is defined in RIF-BLD, not here) |
| 2.3 | Definition (Datatype): symbol space with value space and lexical-to-value mapping | Dt, Dt.inVS, Dt.lexToVal | full |  |
| 2.3 | DTS: set of datatypes of a dialect | Params.dts | full |  |
| 2.3 | List of datatypes with derivation sub-items | Dt.all, Dt.parent, Dt.derivesFrom, Dt.intRange | full | 35 datatypes; subset relations checked on witnesses |
| 2.3 | Value spaces / mappings of xs: datatypes are those of XSD | Dt.inVS, Dt.lexToVal | full | lexical spaces, value spaces and mappings (and the facets defining the derived types) of the 33 xs: datatypes transcribed from the saved XSD 1.1 text; xs:float/xs:double see their rows |
| 2.3 (XSD 1.1 5.4) | Minimal conformance bounds referred to by 4.4.1, 4.5.1 and 4.8.1: decimals with 16 total digits; years 0..9999; seconds to milliseconds; durations within +-119999 months and +-31622400 seconds, milliseconds | decOk, yearConf, msConf, dtConf, dateConf, timeConf, durConf | full | completion pass; transcribed from the saved XSD 1.1 text (the first version had them from memory, Observation 9) |
| 2.3 | Value space and mapping of rdf:PlainLiteral from RDF-PLAINLITERAL; of rdf:XMLLiteral from RDF Concepts | plainLex, Params.xmlWF, Params.xmlCanon | parameter | rdf:PlainLiteral is transcribed (rows above); rdf:XMLLiteral needs an XML parser and exclusive canonicalisation (Params.xmlWF, Params.xmlCanon) |
| 3.1 | Built-ins are External(Expr) with Expr a positional term | Term.external, externalCall | full |  |
| 3.1 | Schema of a built-in f with n arguments: (?X1 ... ?Xn; f(?X1 ... ?Xn)) | builtinSchema, FuncSpec.schema, PredSpec.schema | full |  |
| 3.1 | Named-argument built-ins (RIF-BLD) | Term.named | full | named-argument terms are a constructor of `Term`; no built-in of this document uses them, so nothing further to transcribe |
| 3.2 | Iexternal(σ) for a built-in function must be that function | ExtInterp.Iexternal, ExtInterp.RespectsFunc, FuncSpec.eval | full | outside the domain unspecified: respects_func_exists, respects_func_modify |
| 3.2 | Itruth maps domain elements to t/f only | ExtInterp.Itruth : Obj → Bool | full |  |
| 3.2 | Itruth ∘ Iexternal(σ) agrees with the predicate specification | ExtInterp.RespectsPred, PredSpec.eval | full |  |
| 3.2 | Mappings specified by this document for every built-in | rifDtbCatalogue (118 functions, 118 predicates) | full |  |
| 4 | For each built-in: name, external schema, mapping, domains | FuncSpec, PredSpec, Arity | full |  |
| 4 | Arguments outside the domain: value/truth value unspecified, may vary between implementations | FuncSpec.inDomain, respects_func_unique, respects_func_exists, respects_func_modify, Validation (two interpretations) | full |  |
| 4 | Implementations may abort; only safe interchange is with datatype guards | — | informative | informative advice, no formal content |
| 4 | Differences from XPath-Functions (errors, functions vs predicates, empty sequence) | none[] none-returning evals; no empty sequences | full |  |
| 4.1.1 | Identity of typed literals through "=" (same point of the value space) | rifEquality, Val equality (DecidableEq Val) | full | `rifEquality`: Itruth(I(x = y)) = t iff I(x) = I(y) (RIF-BLD semantics of equality): equality of domain elements; typed literals denote points of the value spaces |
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
| 4.4.1 | Casting schema family (?arg; DATATYPE-IRI(?arg)); domain = values castable per F&O 17.1 | castFunc, castTo | full | F&O 17.1 cast table on values; the document says the conversions are "defined equivalently" for every type of the value; where F&O depends on the source type (zero duration) the value-level reading is taken (Observation 11) |
| 4.4.1 | xs:anyURI(?arg) | castFunc Dt.anyURI | full | only from xs:string/xs:anyURI; every string castable as RIF requires |
| 4.4.1 | xs:base64Binary(?arg) | castFunc Dt.base64Binary | full |  |
| 4.4.1 | xs:boolean(?arg) | castFunc Dt.boolean | full |  |
| 4.4.1 | xs:date(?arg) | castFunc Dt.date | full | domain restriction transcribed from XSD 1.1 Sec. 5.4 (saved text): `decOk`, `yearConf`, `msConf` (Observations 31, 32) |
| 4.4.1 | xs:dateTime(?arg) | castFunc Dt.dateTime | full | domain restriction transcribed from XSD 1.1 Sec. 5.4 (saved text): `decOk`, `yearConf`, `msConf` (Observations 31, 32) |
| 4.4.1 | xs:dateTimeStamp(?arg) | castFunc Dt.dateTimeStamp | full | domain restriction transcribed from XSD 1.1 Sec. 5.4 (saved text): `decOk`, `yearConf`, `msConf` (Observations 31, 32) |
| 4.4.1 | xs:double(?arg) | castFunc Dt.double | full | rounding by `Params.dbl` = `xsdDouble` under `Params.XsdFloats` |
| 4.4.1 | xs:float(?arg) | castFunc Dt.float | full | rounding by `Params.flt` = `xsdFloat` under `Params.XsdFloats` |
| 4.4.1 | xs:hexBinary(?arg) | castFunc Dt.hexBinary | full |  |
| 4.4.1 | xs:decimal(?arg) | castFunc Dt.decimal | full | domain restriction transcribed from XSD 1.1 Sec. 5.4 (saved text): `decOk`, `yearConf`, `msConf` (Observations 31, 32) |
| 4.4.1 | xs:integer(?arg) | castFunc Dt.integer | full | domain restriction transcribed from XSD 1.1 Sec. 5.4 (saved text): `decOk`, `yearConf`, `msConf` (Observations 31, 32) |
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
| 4.4.1 | xs:string(?arg) | castFunc Dt.string | full | canonical forms of F&O 17.1.2; float/double canonical form by the format (shortest round-tripping digits); rdf:XMLLiteral accepted as RIF adds |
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
| 4.4.3 | rdf:PlainLiteral(?arg): domain = union of XSD value spaces; mapping as cast to xs:string | castFunc Dt.plainLiteral | full | same cast as xs:string; function IRI taken as ...#PlainLiteral (Observation 1) |
| 4.4.4 | pred:iri-string(?arg1 ?arg2) | predIriString, isAbsIri, Params.iriDenot | parameter | I("str"^^rif:iri) is the parameter Params.iriDenot (the interpretation of IRI constants belongs to the dialect); the absolute-IRI test is the transcribed `isAbsIri` |
| 4.5.1 | Numeric function family func:numeric-BINOP: domain, promotion rules a1', a2' | numericFunc, promote, numBin, numCmp | full | F&O 6.2 transcribed (promotion, integer and decimal exact, division by zero outside the domain); the 16-digit result bound is XSD 5.4 `decOk` (Observation 3); float/double through `Params.dbl`/`Params.flt` (`xsdDouble`/`xsdFloat` under `Params.XsdFloats`) |
| 4.5.1 | func:numeric-add | numericFunc "numeric-add" | full | see 4.5.1 family row |
| 4.5.1 | func:numeric-subtract | numericFunc "numeric-subtract" | full | see 4.5.1 family row |
| 4.5.1 | func:numeric-multiply | numericFunc "numeric-multiply" | full | see 4.5.1 family row |
| 4.5.1 | func:numeric-divide | numericFunc "numeric-divide" | full | see 4.5.1 family row |
| 4.5.1 | func:numeric-integer-divide | numericFunc "numeric-integer-divide" | full | see 4.5.1 family row |
| 4.5.1 | func:numeric-mod | numericFunc "numeric-mod" | full | see 4.5.1 family row |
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
| 4.8.1.22 | func:subtract-dateTimes | funcsDuration entry "subtract-dateTimes" | full | domain = dateTimeStamp / date or time with timezone, no conformance clause in the text; corrected in the completion pass (the first version applied a duration bound, Observation 34) |
| 4.8.1.23 | func:subtract-dates | funcsDuration entry "subtract-dates" | full | domain = dateTimeStamp / date or time with timezone, no conformance clause in the text; corrected in the completion pass (the first version applied a duration bound, Observation 34) |
| 4.8.1.24 | func:subtract-times | funcsDuration entry "subtract-times" | full | domain = dateTimeStamp / date or time with timezone, no conformance clause in the text; corrected in the completion pass (the first version applied a duration bound, Observation 34) |
| 4.8.1.25 | func:add-yearMonthDurations | funcsDuration entry "add-yearMonthDurations" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`) |
| 4.8.1.26 | func:subtract-yearMonthDurations | funcsDuration entry "subtract-yearMonthDurations" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`) |
| 4.8.1.27 | func:multiply-yearMonthDuration | funcsDuration entry "multiply-yearMonthDuration" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`); multiplication/division by the double argument in `Params.dbl` (Observation 35) |
| 4.8.1.28 | func:divide-yearMonthDuration | funcsDuration entry "divide-yearMonthDuration" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`); multiplication/division by the double argument in `Params.dbl` (Observation 35) |
| 4.8.1.29 | func:divide-yearMonthDuration-by-yearMonthDuration | funcsDuration entry "divide-yearMonthDuration-by-yearMonthDuration" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`) |
| 4.8.1.30 | func:add-dayTimeDurations | funcsDuration entry "add-dayTimeDurations" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`) |
| 4.8.1.31 | func:subtract-dayTimeDurations | funcsDuration entry "subtract-dayTimeDurations" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`) |
| 4.8.1.32 | func:multiply-dayTimeDuration | funcsDuration entry "multiply-dayTimeDuration" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`); multiplication/division by the double argument in `Params.dbl` (Observation 35) |
| 4.8.1.33 | func:divide-dayTimeDuration | funcsDuration entry "divide-dayTimeDuration" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`); multiplication/division by the double argument in `Params.dbl` (Observation 35) |
| 4.8.1.34 | func:divide-dayTimeDuration-by-dayTimeDuration | funcsDuration entry "divide-dayTimeDuration-by-dayTimeDuration" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 (`durConf`, `decOk`) |
| 4.8.1.35 | func:add-yearMonthDuration-to-dateTime | funcsAddDur entry "add-yearMonthDuration-to-dateTime" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.36 | func:add-yearMonthDuration-to-date | funcsAddDur entry "add-yearMonthDuration-to-date" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.37 | func:add-dayTimeDuration-to-dateTime | funcsAddDur entry "add-dayTimeDuration-to-dateTime" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.38 | func:add-dayTimeDuration-to-date | funcsAddDur entry "add-dayTimeDuration-to-date" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.39 | func:add-dayTimeDuration-to-time | funcsAddDur entry "add-dayTimeDuration-to-time" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.40 | func:subtract-yearMonthDuration-from-dateTime | funcsAddDur entry "subtract-yearMonthDuration-from-dateTime" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.41 | func:subtract-yearMonthDuration-from-date | funcsAddDur entry "subtract-yearMonthDuration-from-date" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.42 | func:subtract-dayTimeDuration-from-dateTime | funcsAddDur entry "subtract-dayTimeDuration-from-dateTime" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.43 | func:subtract-dayTimeDuration-from-date | funcsAddDur entry "subtract-dayTimeDuration-from-date" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
| 4.8.1.44 | func:subtract-dayTimeDuration-from-time | funcsAddDur entry "subtract-dayTimeDuration-from-time" | full | conformance clause transcribed from XSD 1.1 Sec. 5.4 for the result type (`dtConf`, `dateConf`, `timeConf`; Observation 30) |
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
| 4.10.1.1 | func:PlainLiteral-from-string-lang | funcsPlainLiteral entry | full | the language tag must be well formed (`bcp47WF`, Observation 33) |
| 4.10.1.2 | func:string-from-PlainLiteral | funcsPlainLiteral entry | full |  |
| 4.10.1.3 | func:lang-from-PlainLiteral | funcsPlainLiteral entry | full |  |
| 4.10.1.4 | func:PlainLiteral-compare | funcsPlainLiteral entry | full |  |
| 4.10.1.5 | func:PlainLiteral-length | funcsPlainLiteral entry | full |  |
| 4.10.2.1 | pred:matches-language-range | predsPlainLiteral, langRangeMatches, extendedFilter | full | RFC 4647 Sec. 3.3.2 extended filtering transcribed (`extendedFilter`, RFC examples checked); the range must be a well-formed tag (`bcp47WF`) as the domain says (Observations 12, 33). Corrected in the completion pass: the first version used basic filtering |
| 4.10.2.1 (RFC 4647 3.3.2) | Extended filtering, steps 1-4 (wildcard, singleton stop, skipping tag subtags) | extendedFilter | full | completion pass; the RFC's examples for `de-*-DE` checked |
| 4.11 | Lists vs XPath sequences (zero-based, nested, atomic ≠ singleton) | Obj.lst, Obj.openl | full |  |
| 4.11.1 | Position numbering: from zero, negative counts back | normPos | full |  |
| 4.11.2 | Item comparison by RIF equality (not datatype equality) | itemEq, Obj.beq, BEq Obj | full | `itemEq`: equality of domain elements, which is RIF equality (Itruth(I(x = y)) = t iff I(x) = I(y)); `1` and `1.0e0` are different items (checked); the entailment caveat of the text concerns proofs from rule sets, not the semantics |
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
| 6 | External terms External(τ), τ positional/named/frame/equality/classification; External(p τ) shorthand | Term, Term.external | full | every term form Section 6 uses (positional, named, frame, equality, membership, subclass, list) is a constructor of `Term` |
| 6 | Definition (Schema for external term): (?X1 ... ?Xn; τ), distinct variables of τ, order matters | Schema, Schema.wf, Schema.varsOk, Schema.canonTerm, Schema.equiv | full | definition requires τ positional or named-argument; its own examples use frames (Observation 25): Schema.wf literal, Schema.wfFLD general |
| 6 | Instantiation of a schema by simultaneous substitution | Schema.InstOf, Term.subst | full |  |
| 6 | A variable cannot be an instantiation, so External(?X) is not well-formed | Validation.var_not_instance | full |  |
| 6 | Definition (Coherent set of external schemas) | Coherent, Validation.builtinSchemas_coherent | full |  |
| 6 | External schemas are not part of the language (part of the grammar) | — | informative | explanatory remark ("It is important to keep in mind ..."): states no requirement |
| 7 | Appendix: changes from CR | — | informative | non-normative change log |


## Validation

- Every part compiles with zero errors, in dependency order, ending with Owl2Verify/SemWeb/Full/RifDtb.lean (completion pass, December 2026).
- Validation.lean and Check*.lean check: lexical and value spaces and mappings of the datatypes, symbol-space distinctness, directives and shortcuts, relative-IRI resolution, schema instantiation and coherence, every list example of Section 4.11, the examples of the XPath functions the built-ins adapt (numeric, string, date/time, duration), guards and negative guards, casts.
- CheckComplete.lean (completion pass): RFC 3987 IRIs (valid and invalid, IPv6, IPvFuture, non-ASCII, SPARQL A.5 `abc#def` / `abc##def`); RFC 5646 tags (RDF-PLAINLITERAL's `en-fubar`, extlang, variants, extensions, private use; grandfathered and malformed tags rejected); a hand-transcribed sample of the RIF WG test suite (every conjunct of Builtins_List and Builtins_PlainLiteral, the parameter-free conjuncts of Builtins_String; two disagreements, Observations 12 and 37); all normal and abnormal examples of RFC 3986 Section 5.4 and the RIF-DTB 2.2.3 example; RFC 4647 Section 3.3.2 examples for `de-*-DE`; the text-level constant grammar on every example of Section 2.2.2 plus escapes and failures; XSD 5.4 bounds at their edges; the F&O 10.6 examples of the duration functions (multiply, divide, by INF, by zero, NaN), 10.8 subtraction examples; IEEE edge values of xs:double and xs:float; item comparison (4.11.2) separating `1` and `1.0e0`.
- Theorems: symbol-space identifiers and short names distinct; xs:string value space inside rdf:PlainLiteral; integer inside decimal; two schemas with swapped variables are not coherent; a variable is not an instance; the catalogue schemas are coherent; respects_func_unique / exists / modify; guard totality; negative guard = complement on DTS; numeric-not-equal = not numeric-equal; compare antisymmetry; union = distinct-values of concatenate; reverse involutive; count of make-list; Params.ref satisfies Params.XsdFloats.
- Axioms: the theorems depend only on propext, Classical.choice and Quot.sound (subsets of these); checked with #print axioms in a scratch file outside the repository. Examples use decide, decide +kernel and rfl, no native_decide.

## Stated claims not proved

- "Different symbol spaces cannot share identifier or short name" is proved for the standard family only, not for every dialect.
- The claim of 4.4.1 that the F&O conversions "are defined equivalently" for every type of a value is not proved (it is false for the zero duration, Observation 11).
- The claim that the built-ins follow F&O exactly is checked only on the examples.
- Behaviour with the remaining parameters (XML, case mapping, regular expressions) is checked only on Params.ref; the properties required of a parameter are fields or proof fields of Params.
- Entailment-level claims of Section 4.11 (e.g. reasoning about lists with open tails) are not proved.
- The recognisers of RFC 3987 and RFC 5646 are checked on examples; no proof that they accept exactly the ABNF languages (they are direct transcriptions with full backtracking).

## Observations

Each entry: section, verbatim quote, choice made, whether already in the earlier audit.

1. Section 2.2.1 / 2.3. Quote: "rdf:PlainLiteral (http://www.w3.org/1999/02/22-rdf-syntax-ns#text), short name: text." The guards are named pred:is-literal-PlainLiteral and the casting function is rdf:PlainLiteral. Choice: Symbol-space IRI modelled as listed (#text); guard names use PlainLiteral through a separate guardName; cast IRI taken as #PlainLiteral. Status: new (possible defect: the RDF-PLAINLITERAL datatype IRI is ...#PlainLiteral). Review (NRULE-41): confirmed; the WG test Builtins_PlainLiteral and the riftr converter use ...#PlainLiteral.
2. Section 4.3. Quote: "we use pred:is-literal-not-String for the negative guard predicate for xs:string" while the list names pred:is-literal-not-string. Choice: Lower-case string used. Status: new (typo).
3. Section 4.5.1. Quote: "...or a value from the xs:decimal value spaces expressible with sixteen total digits, i.e., RIF requires minimal conformance" (the word "outside" used in the duration sections is missing). Choice: Read as: results needing more than 16 total digits are outside the domain. Status: new (wording defect).
4. Section 4.6.1.1. Quote: "Iexternal( ?arg ; func:numeric-mod(?arg) )(a1) = res such that res is the result of fn:not(a1)" Choice: Mapping modelled for func:not. Status: new (copy-paste error).
5. Sections 4.7.1.9, 4.7.1.10, 4.7.2.3, 4.7.2.4. Quote: Schema "( ?uri ;func:escape-html-uri( ?arg ) )"; the ends-with schema is written with fn:ends-with; the matches mapping reads "pred:matches(i p f) returns true". Choice: Schemas normalised to pred:/func: names with the argument variables of the mapping. Status: new (typos).
6. Section 4.9.2. Quote: "The predicate pred:time-not-equal has the same domains as pred:XMLLiteral-equal" Choice: Read as pred:XMLLiteral-not-equal. Status: new (typo).
7. Section 4.8.2.24. Quote: "The predicate pred:duration-equal has the same domains as pred:duration-equal and is true whenever pred:duration-equal is false." Choice: Read as pred:duration-not-equal. Status: new (typo).
8. Sections 4.8.2.26, 4.8.2.28. Quote: The or-equal schemas for dayTimeDuration and yearMonthDuration name pred:dayTimeDuration-greater-than and pred:yearMonthDuration--greater-than. Choice: Normalised to the or-equal names. Status: new (typos).
9. Sections 4.5.1, 4.8. Quote: "RIF requires minimal conformance as defined in Section 5.4 of [XML Schema Datatypes]" Choice: Section 5.4 of XSD is not in the saved text. Bounds modelled from memory (dtConf, durConf, decOk: at most 16 total digits, year range and 3 fractional second digits): simplified, not checked against saved text. Status: new (the limits are not stated in this document). Completion pass: XSD 1.1 was saved and Section 5.4 transcribed (decOk, yearConf, msConf, dtConf, dateConf, timeConf, durConf); the remembered year bound |year| <= 9999 was wrong (5.4 says nonnegative years below 10000), see Observation 32. Review (2nd round): ALREADY AUDITED, XRULE-23 (NRULE-49; the extension corrects only the translation).
10. Section 4.1.1.1 / 4.3. Quote: "The semantics of negative guards may be surprising." Choice: Implemented exactly: a negative guard is true iff the value is in the value space of some datatype of DTS and not in the named one. Status: already noted by the document. Review: refuted, the document itself says so.
11. Section 4.4.1. Quote: Casting is defined on values of the F&O type system. Choice: The source type annotation is not tracked at the value level, so a zero duration casts to its canonical string by value (P0M vs PT0S). Status: new (limit).
12. Section 4.10.2.1. Quote: "values of value space xs:string that correspond to valid language tags according to [BCP-47] for ?range" Choice: The range * of RFC 4647 is not a valid BCP-47 tag, so is outside the domain; modelled literally. Status: new (possible defect). Completion pass: "valid" read as well-formed (Observation 33); with extended filtering a range such as de-*-DE would match tags, but it is not a well-formed tag either, so it is outside the domain as well. The WG test Builtins_PlainLiteral uses the range de-* and expects true: under the domain as written its truth value is unspecified (checked). Review (2nd round): CONFIRMED-NARROW, XRULE-24 (base claim NRULE-52).
13. Section 4.11.4.4. Quote: "Ilist(ti ... tj) ... such that i and j correspond to positions between 0 and n ... In case i is omitted it defaults to n." The examples show sublist(l 0 5) and sublist(l 0 10) on a five-element list, and sublist(l 0 0) = List(). Choice: Followed the examples and prose: exclusive stop, clamped; a missing start is 0 (not n). Status: new (possible defect: formal mapping contradicts examples). Review (NRULE-53): confirmed; the only WG test (Builtins_List, sublist 0 5) agrees with the examples.
14. Section 4.11.4. Quote: func:union, intersect, except and distinct-values are described informally. Choice: Formalised as ordered, duplicate-free lists; union = distinct-values of concatenate (theorem). Status: new (informal text).
15. Section 4.11.4 make-list. Quote: Domains list ?item0 ... ?itemn, inconsistent with schema indices. Choice: Variadic. Status: new (typo).
16. Sections 4.8.1.13, 4.8.1.14. Quote: years-from-duration and months-from-duration lack the sentence "unspecified outside the domain". Choice: Same treatment as the others. Status: new (omission).
17. Section 4 preamble. Quote: Arguments outside the domain: the value is unspecified and may vary between implementations. Choice: ExtInterp with respects_func_exists / respects_func_modify; two interpretations differing outside the domain are exhibited. Status: already in earlier audit (rif.md: ill-typed built-in arguments, not a finding).
18. Section 2.1 / 2.2.1. Quote: Constants of different lexical form in one symbol space. Choice: "01"^^xs:integer and "1"^^xs:integer have the same value but are distinct constants; stated as examples. Status: already in earlier audit (RIF-1).
25. Section 6. Quote: "τ is a positional or a named-argument term." The Appendix examples use frames ?X[foo->?Y] and an External with an equality/classification. Choice: Schema.wf literal reading; Schema.wfFLD general reading. Status: new (possible defect: definition vs own examples).
27. Section 4.8. Quote: Date/time values are "represented as seven components" with a sixth component called "second". Choice: Seven-property model used. Status: new (minor wording).
28. Section 2.2.1. Quote: "The lexical space consists of all absolute IRIs as specified in [RFC-3987]". RFC 3987 has a production `absolute-IRI` that excludes fragments, yet the document calls its own identifiers such as http://www.w3.org/2007/rif#iri absolute IRIs ("a sequence of Unicode characters that form an absolute IRI"). Choice: the `IRI` production (scheme required, fragment allowed), `isAbsIri`. Status: new (wording). Review (2nd round): CONFIRMED-NARROW, XRULE-25.
29. Section 2.2.2. Quote: "UNICODESTRING, any Unicode string where quotes are escaped and additionally all the other escape sequences defined in ... grammarEscapes and ... codepointEscape are allowed." SPARQL's string literals exclude raw line feeds and carriage returns; this definition does not. Choice: raw line breaks accepted, a backslash followed by any other character rejected (`scanString`). Status: new (underspecified). Review (2nd round): CONFIRMED-NARROW, XRULE-26.
30. Sections 4.8.1.35 to 4.8.1.44. Quote: "does not result in ... a value from the xs:dateTime value space outside what minimal conformance as defined in Section 5.4 of [XML Schema Datatypes] requires for durations." The result is a dateTime, date or time, but the clause names the bound for durations. Choice: the bound of the result type (dtConf, dateConf, timeConf). Status: new (wording defect, copy of the duration clause). Review (2nd round): CONFIRMED-NARROW, XRULE-27 (copy slip; the same lines also have the typo `add-dayTimehDuration`).
31. Section 4.4.1, xs:integer. Quote: "outside what minimal conformance ... requires for xs:integer." XSD 1.1 Section 5.4 states its bound for decimal values. Choice: the 16-digit decimal bound applied to integers (xs:integer is derived from xs:decimal). Status: new (minor). Review (2nd round): refuted, integers are decimal values, so the 5.4 decimal bound covers them (XRULE-28); not a defect, the choice above is simply what the text says.
32. Section 4.4.1, xs:date / xs:dateTime / xs:dateTimeStamp. XSD 1.1 Section 5.4: processors "must support nonnegative year values less than 10000" and "second values to milliseconds". Choice: casts producing a negative year, a year above 9999 or more than three fractional second digits are outside the domain; casts to xs:time have no such clause. The first translation used |year| <= 9999 from memory (correction of the translation, not of the document). Status: new. Review (2nd round): refuted, a stated and consistent consequence of DTB's explicit reference to XSD 1.1 Section 5.4, not a defect (XRULE-29).
33. Sections 4.10.1.1, 4.10.2.1. Quote: "values of value space xs:string that correspond to valid language tags according to [BCP-47]". BCP 47 distinguishes well-formed tags (grammar) from valid ones (registry); RDF-PLAINLITERAL uses the well-formed class. Choice: well-formed (`bcp47WF`), registry not consulted. Status: new (ambiguity). Review (2nd round): CONFIRMED-NARROW, XRULE-30.
34. Sections 4.8.1.22 to 4.8.1.24. The domains of subtract-dateTimes, subtract-dates and subtract-times have no conformance clause, unlike every other duration-valued function of 4.8.1. Choice: no bound, so a difference longer than one leap year is in the domain (checked). The first translation applied the duration bound here. Status: new (asymmetry, harmless). Review (2nd round): CONFIRMED-NARROW, XRULE-31.
35. Sections 4.8.1.27, .28, .32, .33 (F&O 10.6.3, 10.6.4, 10.6.8, 10.6.9). The second argument is an xs:double; F&O says "the result of multiplying the value of $arg1 by $arg2" without saying whether the product is exact. Choice: the argument is promoted to xs:double, the product or quotient is computed in xs:double (`Params.dbl`) and its exact value is the result (yearMonth results rounded to the nearest month as F&O says). The F&O examples (PT2H10M times 2.1 is PT4H33M) hold. Status: new (modelling choice). Review (2nd round): refuted, a modelling choice of the translation, no claim that the specification is wrong (XRULE-32).
36. XSD 1.1 floatingPointRound (used by the lexical mapping of xs:double and xs:float). The algorithm decides overflow before rounding, so a number just below 2^1024 rounds to 2^53 * 2^971 = 2^1024, which is not in the value space ("m ... less than 2^53"); IEEE 754 gives INF. Choice: `xsdDouble`/`xsdFloat` round to INF (IEEE). Status: new; a defect of XSD 1.1, not of RIF-DTB. Review (2nd round): refuted, the algorithm's last step ("Return s × nV when nV < 2^cWidth × 2^eMax, positiveInfinity when s is positive, and negativeInfinity otherwise", checked in the saved XSD 1.1 text) returns ±INF exactly in this case, so XSD 1.1 agrees with IEEE and with the Lean choice (XRULE-33). The doc comment of `xsdDouble` now says so.
37. Section 4.7.1.4 and the WG test Builtins_String. Quote: "as in XPath-Functions, the first character of a string is located at position 1, not position 0." The approved test asserts `func:substring("foobar" 3) = "bar"` (zero-based) next to `func:substring("foobar" 0 3) = "fo"` (one-based). Choice: the text; the value is "obar" (checked). Status: new (defect of the test case, not of the document). Review (2nd round): CONFIRMED-NARROW, XRULE-34 (defect of the test, not of DTB).

## Completion pass (December 2026)

Counts before: 326 rows (full 256, simplified 47, parameter 20, omitted 3), 3597 lines, 22 theorems, 425 examples. After: 331 rows (full 317, simplified 1, parameter 10, omitted 3), 4439 lines, 23 theorems, 641 examples.

New part files: Grammars.lean (RFC 3987 IRIs, RFC 5646 langtag, RFC 3986 Section 5.2 resolution with Appendix B parsing, RFC 4647 extended filtering, XML Char), Complete.lean (text-level grammar of constants, RFC 3986 expansion of constants, RIF equality and item comparison, XSD float formats), CheckComplete.lean (checks of all of these). RifDtb.lean now imports every part.

Corrections from the review (audit/semweb/newdefects/rules.md, NRULE-41 to 60):
- NRULE-50 (Observation 10) refuted: "Review: refuted, the document itself says so" added; no Lean declaration claims it as a defect.
- NRULE-41 and NRULE-53 confirmed as normative; review notes added to Observations 1 and 13; the Lean keeps the readings recorded there.
- The other DTB entries were confirmed narrow or already audited; nothing in the report says the translation is wrong.

Other corrections found in this pass:
- matches-language-range used basic filtering; RDF-PLAINLITERAL 5.3.2 says extended filtering (RFC 4647 3.3.2), now `extendedFilter`.
- Minimal-conformance bounds were from memory; now transcribed from the saved XSD 1.1 Section 5.4 (years 0..9999 instead of |year| <= 9999; durations: months within +-119999, seconds within +-31622400, milliseconds).
- subtract-dateTimes/-dates/-times had a duration bound the text does not have (Observation 34).
- dividing a duration by +-INF gives the zero duration (F&O 10.6.4, 10.6.9); the first version left it outside the domain.
- xs:string, xs:anyURI, rif:local and the strings of rdf:PlainLiteral are restricted to XML `Char` characters (XSD 1.1 3.3.1, 3.3.17; RDF-PLAINLITERAL Section 2). Theorem `Validation.string_vs_in_plainLiteral` restated accordingly: it said every Lean string is in both value spaces; it now says the xs:string value space is included in that of rdf:PlainLiteral.
- Params: fields `langTag`, `absIri`, `iri_nonempty` removed (replaced by the transcribed `bcp47WF` and `isAbsIri`); `approxAbsIri` kept, unused.
- Casts to xs:normalizedString, xs:token, xs:language, xs:Name, xs:NCName, xs:NMTOKEN from a value that is not a string were outside the domain; F&O 17.5 casts to xs:string first and then down, so `xs:NCName("de"^^xs:hexBinary)` is "DE" (found through the WG test Builtins_String; checked).
- Multiplying/dividing durations now go through xs:double arithmetic (Observation 35); older checks of these functions were re-run.
- Every earlier check still holds after these changes; none was removed or had its expected value changed. Six `decide` examples in Validation.lean now use `decide +kernel` (the elaborator ran out of memory on the IRI and language-tag recognisers), and `scanString` was rewritten with plain structural recursion so that the kernel can evaluate it.

Rows moved to full: short names; xs:anyURI, xs:string (characters), xs:double, xs:float; rdf:PlainLiteral lexical/value space; rif:iri lexical space; EBNF of constants; the "..."@langtag shortcut; reused nonterminals; relative IRIs; named-argument built-ins; XSD value spaces; identity of typed literals; the casting family and the casts to xs:date, xs:dateTime, xs:dateTimeStamp, xs:decimal, xs:integer, xs:double, xs:float, xs:string, rdf:PlainLiteral; the numeric family and its six functions; func:subtract-dateTimes to func:subtract-dayTimeDuration-from-time (4.8.1.22 to 4.8.1.44); matches-language-range; item comparison; External terms (Section 6).

Rows added: RFC 3987 IRI ABNF; XML Char; RFC 5646 langtag ABNF; XSD 1.1 Section 5.4 bounds; RFC 4647 extended filtering.

Still simplified or parameter, with reasons:
- 2.2.3 xml:base (simplified): belongs to the XML syntax of RIF-BLD, another document.
- rdf:XMLLiteral lexical space, value space, cast, XMLLiteral-equal/-not-equal (parameter): needs an XML 1.0 parser and Exclusive XML Canonicalization.
- Value space and mapping of rdf:XMLLiteral from RDF Concepts (parameter): same reason.
- pred:iri-string (parameter): the interpretation of IRI constants is part of a dialect's semantic structure, not of this document.
- func:upper-case, func:lower-case (parameter): Unicode case mapping tables.
- func:replace, pred:matches (parameter): XPath regular-expression engine (F&O 7.6).
- 4.1.1 identity through "=" is now full; the implicit timezone used by the 4.8.2 comparisons stays a parameter field (implementation-defined in F&O) but those rows were already full.
- Omitted (informative, no formal content): the abort advice of Section 4, the remark that external schemas are not part of the language, the change log.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-rules.md` (XRULE-23 to XRULE-34 concern Observations 9, 12 and 28 to 37).

Corrections:
- XRULE-33 (Observation 36, refuted): checked in the saved XSD 1.1 text: the last step of floatingPointRound returns ±INF unless the rounded value is below 2^cWidth × 2^eMax, so XSD 1.1 agrees with IEEE. Review note added; the doc comment of `xsdDouble` (`Complete.lean`), which pointed to the observation as an "overflow edge", now states the agreement. No Lean statement depended on the claim.
- XRULE-28 (Observation 31, refuted): wording changed from "gives a bound for decimals only" to "states its bound for decimal values"; review note says the bound covers integers. Lean unchanged (it already applies the decimal bound).
- XRULE-29 (Observation 32, refuted) and XRULE-32 (Observation 35, refuted): review notes added; neither was presented as a defect in the Lean.
- Review notes added to Observations 9 (ALREADY AUDITED), 12, 28, 29, 30, 33, 34, 37 (CONFIRMED-NARROW).
- No declaration renamed or removed; no theorem statement changed.

Reviewer claims not followed: none.

Rows moved to full: none. Remaining: 2.2.3 xml:base (simplified, XML syntax of RIF-BLD); rdf:XMLLiteral, iri-string, case mapping, regular expressions (parameters); informative advice and change log (omitted). Counts unchanged (331 rows: full 317, simplified 1, parameter 10, omitted 3; 4441 lines, 23 theorems).
