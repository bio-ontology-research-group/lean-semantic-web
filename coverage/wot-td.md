# Web of Things (WoT) Thing Description 1.1: Lean translation coverage

## Documents

- Web of Things (WoT) Thing Description 1.1, W3C Recommendation 5 December 2023,
  https://www.w3.org/TR/wot-thing-description11/ (dated URL
  https://www.w3.org/TR/2023/REC-wot-thing-description11-20231205/), downloaded 12 December 2026,
  saved as `semweb-audit-scratch/full/wot-td/src/td11.html` and as text `src/td11.txt` (all line
  numbers quoted in the Lean example data refer to `td11.txt`).
- Errata page, https://w3c.github.io/wot-thing-description/errata11.html (latest update 27 August
  2026, 5 recorded errata, all editorial: tabbed-example display, the JSON Schema and TM schema
  `@context` typing, two ontology-file fixes, ontology HTML links; each says it "does not affect
  the WoT TD 1.1 HTML specification"), saved as `src/errata11.html`. No erratum has formal
  content for this translation.
- The TD 1.1 JSON Schema of Appendix B (https://www.w3.org/2022/wot/td-schema/v1.1, version
  "1.1-12-March-2025"), saved as `src/td-schema-v1.1.json`, read only as a cross-check (it is
  non-normative); not translated.
- The 2.0 draft is not part of the task and was not used. No earlier fragment module or audit
  report exists for this area. No other `LeanSemanticWeb` module is imported and no definitions were
  copied from other modules.

## Summary

- Normative items in the inventory: 195 (one row per item below; each Class table counts as one
  item, its rows are all translated).
- full: 152; simplified: 24; parameter: 15; omitted: 4; informative: 19 (informative rows state no requirement and are not counted as items).
- Lean: 15 files, 4,605 lines (`LeanSemanticWeb/Specs/WotTd.lean` and
  `LeanSemanticWeb/Specs/WotTd/*.lean`), of which about 850 lines are the examples transcribed
  mechanically as data.
- 30 named theorems and 76 `example` checks; no `sorry`, `axiom`, `native_decide`, `partial`,
  `opaque`, `unsafe`, `implemented_by` or `extern`. Main results: `ex1_minimalValid`,
  `ex15_ex16_equivalent` and `ex17_ex18_equivalent` (the AND / OR laws of 5.3.3.4 / 6.3.4 for
  every Consumer), `satisfied_mono`, `ex51_expansion`, `ex57_merge_patch`,
  `minimum_two_to_five_ok`, `combo_table_vs_prose`.
- Three most important limits:
  1. JSON-LD is not processed: TDs are checked as JSON, so context-dependent meaning (prefix
     expansion, `@type` semantics, RDF conversion, SHACL) is outside the model; Basic Validation
     takes the semantic check as a parameter.
  2. Data schemas are validated with a hand-written JSON Schema draft 7 subset; JSON numbers are
     exact decimals (no IEEE `double`); regular expressions, `format` checks, URI syntax, RFC 3339,
     BCP 47 and URI resolution are parameters; URI Template expansion covers only `{v}`, `{?v}` and
     `{/v}` with string values.
  3. Thing behaviour (8), protocol bindings, deployment security and privacy (10, 11) are stated
     as properties over abstract structures whose content the TD does not fix; for the Thing Model,
     the merge algorithm of `tm:extends` is a choice (JSON Merge Patch, as for `tm:ref`), and the
     last derivation step (adding communication and security metadata) is a parameter.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, Status, 1, 1.1, 1.2, 3 | Introduction, terminology (non-normative) | - | informative | Non-normative; Examples 1-3 are translated and checked. |
| 2 | RFC 2119 / BCP 14 keywords | - | informative | Editorial; each keyword is translated where it occurs. |
| 2 | "A Thing Description instance complies with this specification if it follows the normative statements in 5 ... and 6" | `minimalValid`, `recommendationsMet` | simplified | MUST-level checks on the TD alone; SHOULDs separate. |
| 4 | TD 1.1 IRI `https://www.w3.org/2022/wot/td/v1.1` | `td11Context` | full | |
| 4 | Table 1 Namespaces used in TDs | `tdNamespaces` | full | |
| 4 | Table 2 Namespaces used in TMs | `tmNamespaces` | full | |
| 4 | Context file dereferencing, expansion to IRIs, caching, breaking changes need a new namespace | - | omitted | JSON-LD processing and vocabulary versioning policy not modelled. |
| 5.1 | Four independent Vocabularies | `tdModelWith` (grouped by vocabulary) | full | |
| 5.2 | Object: Term, or set of name-value pairs; duplicate names possible but not considered | `Obj`, `Key`, `Lit`, `noDuplicateMembers` | full | |
| 5.2 | Array (numeric names) | `Obj.isArray` | full | |
| 5.2 | Map (non-vocabulary Term names, unique) | `Obj.isMap` | full | `strict` flag for the vocabulary condition (Observation 6). |
| 5.2 | Class, Signature; Simple Type = empty Signature | `ClassDef`, `Model.signature`, `isSimpleTypeClass` | full | |
| 5.2 | Assignment Function (partial) | `Model.assignFn`, `Assign` | full | "with default" read as mandatory-with-default (Observation 12). |
| 5.2 | Type Function (partial) | `Model.typeFn`, `TExpr` | full | |
| 5.2 | Instance Relation (two constraints) | `instOf`, `isInstance` | full | Fuel from the Object's depth. |
| 5.2 | Simple Types by lexical form; XSD list | `SimpleType`, `InstParams.lex`, `lexJson` | parameter | XSD lexical forms delegated; 6.1 JSON mapping given. |
| 5.2 | Parameterized Classes (Map of C, Array of C) | `TExpr.mapOf`, `TExpr.arrayOf` in `instOf` | full | |
| 5.2 | Subclass (every instance of the former is one of the latter) | `IsSubclass` | full | Declared subclass statements not proved semantic (see claims). |
| 5.2 | Class definitions as tables; "mandatory" / "optional" | `Model`, `Row`, `Assign` | full | |
| 5.2 | Global Default Value function; relaxation of the Instance Relation; "with default" column | `defaultValue`, `InstParams.relaxed`, `Assign.withDefault` | simplified | The function needs the Form context as extra arguments (Observation 13). |
| 5.3 | TD Processor MUST satisfy Class instantiation constraints | `RespectsClasses` | full | |
| 5.3 | Terms and values case sensitive | `String` equality throughout | full | |
| 5.3.1.1 | Table 3 Thing Level (22 rows) | `thingClass` | full | Literal and example readings of "Map of MultiLanguage" (Observation 5). |
| 5.3.1.1 | `@context` MUST contain the TD 1.1 IRI | `ctxHasTd11` | full | |
| 5.3.1.1 | With possible TD 1.0 consumers: TD 1.0 IRI first, TD 1.1 second | `ctxForTd10Consumers`, `ctxTd10Rule` | full | Whether TD 1.0 consumers are possible is a parameter. |
| 5.3.1.1 | TD 1.1 consumers MUST accept TD 1.0 TDs | `AcceptsTd10` | parameter | TD 1.0 conformance not translated. |
| 5.3.1.1 | Array elements anyURI or Map; RECOMMENDED one Map | `ctxArrayElemsOk`, `ctxOneMap` | full | |
| 5.3.1.1 | Maps MAY define prefixes | `ctxPrefixes` | full | |
| 5.3.1.1 | One Map SHOULD define `@language` with a BCP 47 tag | `ctxLanguage`, `ctxLanguageOk` | full | BCP 47 is a parameter. |
| 5.3.1.1 | Base direction by STRING-META; bidi isolation SHOULD; producers SHOULD use RLM / bidi controls | - | omitted | Presentation of text; Unicode bidi not modelled. |
| 5.3.1.1 | Thing-level forms MUST contain `op` with meta-operation values | `metaOps`, `thingFormsOk` | full | |
| 5.3.1.1 | Data schema of property meta-interactions (combined ObjectSchema) | `metaPropertySchema` | full | |
| 5.3.1.1 | readmultipleproperties request data: Array of names | `readMultipleRequest` | full | |
| 5.3.1.2 | Table 4 InteractionAffordance | `interactionAffordanceClass` | full | |
| 5.3.1.2 | forms "cannot be empty" | `affFormsNonEmpty` | full | |
| 5.3.1.2 | uriVariables not ObjectSchema / ArraySchema | `uriVarsScalar`, `uriVariablesOk` | full | |
| 5.3.1.2 | Affordance-level variable takes precedence | `effectiveUriVar` | full | |
| 5.3.1.2 | Subclasses Property / Action / Event | `supers` fields | full | |
| 5.3.1.3 | Table 5 PropertyAffordance; subclass of InteractionAffordance and DataSchema | `propertyAffordanceClass` | full | |
| 5.3.1.3 | Form `op` in a Property MUST be among read/write/observe/unobserve | `AffKind.allowedOps`, `affOpsOk` | full | |
| 5.3.1.3, 5.3.1.5 | Notes (good practice, observation mechanism) | - | informative | Non-normative notes. |
| 5.3.1.4 | Table 6 ActionAffordance | `actionAffordanceClass` | full | |
| 5.3.1.4 | Form `op` in an Action MUST be invoke / query / cancel | `affOpsOk` | full | |
| 5.3.1.5 | Table 7 EventAffordance | `eventAffordanceClass` | full | |
| 5.3.1.5 | Form `op` in an Event MUST be subscribe / unsubscribe | `affOpsOk` | full | |
| 5.3.1.6 | Table 8 VersionInfo | `versionInfoClass` | full | |
| 5.3.1.6 | Semantic versioning recommended | `isSemver`, `versionSemverOk` | full | Three numbers separated by dots, read with the SemVer 2.0.0 grammar (no leading zeros, pre-release and build suffixes); examples checked. |
| 5.3.1.7 | MultiLanguage: names BCP 47 tags MUST, values strings MUST | `multiLanguageOk` | full | BCP 47 is a parameter. |
| 5.3.2 | Data schema = subset of JSON Schema; draft 7 processor can consume it | `validate`, `valid` | simplified | Subset semantics written out; JSON Schema itself not translated. |
| 5.3.2 | Additional JSON Schema terms ignored unless extended | `validate` (unknown terms ignored) | full | |
| 5.3.2 | application/json processed by JSON Schema; other types via Binding Templates | `contentTypeUsesSchema` | simplified | Mappings to other content types delegated (not modelled). |
| 5.3.2 | Table 9 content types that MAY use a data schema | `dataSchemaContentTypes` | full | |
| 5.3.2.1 | Table 10 DataSchema | `dataSchemaClass` | full | |
| 5.3.2.1 | `default` SHOULD validate against its schema | `defaultsValidate` | simplified | Every object with a `default` member read as its schema. |
| 5.3.2.1 | Subclasses selected by the value of `type` | `ClassDef.disc`, `Model.selected`, `Model.rowsFor` | full | |
| 5.3.2.1 | `format` MAY be used; unknown values SHOULD succeed | `formatOk`, `SchemaParams.knownFormat` | parameter | Format checks delegated; unknown formats succeed. |
| 5.3.2.1 | "any type" = JSON-Schema-compatible types | `TExpr.anyType`, `typeMatches` | full | |
| 5.3.2.2 | Table 11 ArraySchema | `arraySchemaClass`; `validate` items/minItems/maxItems | full | |
| 5.3.2.3 | BooleanSchema | `booleanSchemaClass` | full | |
| 5.3.2.4 | Table 12 NumberSchema | `numberSchemaClass`, `numericOk` | simplified | `double` = any JSON number (exact decimal). |
| 5.3.2.5 | Table 13 IntegerSchema | `integerSchemaClass`, `typeMatches` | full | |
| 5.3.2.4-5 | `multipleOf` strictly greater than 0 | `multipleOfPositive` | simplified | Checked on every `multipleOf` member. |
| 5.3.2.6 | Table 14 ObjectSchema; `required` semantics | `objectSchemaClass`; `validate` | full | |
| 5.3.2.7 | Table 15 StringSchema; length in code points | `stringSchemaClass`, `stringOk` | full | |
| 5.3.2.7 | `pattern` in the ECMA-262 dialect | `SchemaParams.patternMatch` | parameter | |
| 5.3.2.7 | contentEncoding (RFC 2045 / 4648), contentMediaType (RFC 2046) | table rows | simplified | Values not interpreted. |
| 5.3.2.8 | NullSchema: only `null` | `nullSchemaClass`, `typeMatches` | full | |
| 5.3.3 | Secure transport (TLS / DTLS) needed | - | informative | States that security schemes need secure transport and points to section 10 and the Architecture; no requirement of its own. |
| 5.3.3.1 | `scheme` value MUST be in the TD vocabulary or an extension | `schemesDefined` | full | Extension scheme names are a parameter. |
| 5.3.3.1 | No keys / passwords MUST be stored in the TD | `noSecrets` | parameter | What is sensitive is a parameter. |
| 5.3.3.1 | A scheme is satisfied when all its requirements are met | `satisfied` | full | Non-combo requirements are a parameter (`atomic`). |
| 5.3.3.1 | `in` values header / query / body / cookie / uri / auto | `schemeIn`, `inValues`, `inValuesApiKey` | simplified | Locations named; placement into a request not modelled. |
| 5.3.3.1 | body: `name` MUST be a JSON Pointer relative to the input schema, not starting with # | `parsePointer`, `bodyNamesOk` | full | |
| 5.3.3.1 | body: insertion MUST be possible; `-` MAY append; element MUST be required and a string; no name = whole body; not for simple types | `insertBody`, `bodyLocOk`, `bodyTarget`, `bodyInsertable` | simplified | Array "required" read as minimum length. |
| 5.3.3.1 | uri SHOULD only if query not applicable | `uriOnlyIfNoQuery` | parameter | Applicability of query is outside the TD. |
| 5.3.3.1 | uri: URIs MUST be templates including the variable | `uriSchemeTemplatesOk`, `templateVars` | full | |
| 5.3.3.1 | auto: `name` SHOULD NOT be set | `autoNoName` | full | |
| 5.3.3.1 | Several parameters: repeat definitions and combine with combo | - | informative | Advice. |
| 5.3.3.1 | Security URI variable names MUST be distinct from other URI variables | `securityUriVarsDistinct` | full | |
| 5.3.3.1 | Table 16 SecurityScheme; subclasses by `scheme` value | `securitySchemeClass`, `schemeSubclasses` | full | |
| 5.3.3.2 | NoSecurityScheme: nothing required | `satisfied` (nosec case) | full | |
| 5.3.3.3 | AutoSecurityScheme: negotiated at runtime | `securitySubclasses` | parameter | Negotiation outside the TD (`atomic`). |
| 5.3.3.4 | Table 17 ComboSecurityScheme | `securitySubclasses` | full | Both rows "mandatory" as printed (Observation 1). |
| 5.3.3.4 | Exactly one of oneOf / allOf MUST; two or more names | `comboOk` | full | |
| 5.3.3.4 | Only compatible schemes combined with allOf | `allOfCompatible` | parameter | Compatibility is a parameter. |
| 5.3.3.4 | `security` array has allOf semantics; oneOf = alternative forms | `securitySatisfied`, `affordanceAccessible`, `satisfied_allOf`, `satisfied_oneOf`, `ex15_ex16_equivalent`, `ex17_ex18_equivalent` | full | |
| 5.3.3.5 | Table 18 BasicSecurityScheme | `securitySubclasses` | full | |
| 5.3.3.6 | Table 19 DigestSecurityScheme | `securitySubclasses` | full | |
| 5.3.3.7 | Table 20 APIKeySecurityScheme | `securitySubclasses` | full | |
| 5.3.3.8 | Table 21 BearerSecurityScheme; formats jwt / jws / cwt / jwe; other formats MAY via extensions | `securitySubclasses` | simplified | Token formats not interpreted. |
| 5.3.3.8 | bearer implied by oauth2 | - | informative | Advice. |
| 5.3.3.9 | Table 22 PSKSecurityScheme | `securitySubclasses` | full | |
| 5.3.3.10 | Table 23 OAuth2SecurityScheme | `securitySubclasses` | full | |
| 5.3.3.10 | code flow: authorization and token MUST; client flow: token MUST, authorization MUST NOT | `oauth2FlowsOk` | full | |
| 5.3.3.10, 5.3.4.2 | Form scopes SHOULD come from an active OAuth2 scheme | `formScopesOk`, `reachableSchemes` | full | |
| 5.3.4.1 | Table 24 Link | `linkClass` | full | |
| 5.3.4.1 | `sizes` pattern {Height}x{Width}, only for icon | `sizesPatternOk`, `linkSizesOk` | full | |
| 5.3.4.1 | `hreflang` a BCP 47 tag | `hreflangOk` | full | BCP 47 is a parameter. |
| 5.3.4.1 | Table 25 best practice relation types and occurrences | `bestPracticeRelations`, `relOccurrencesOk`, `relCount` | full | |
| 5.3.4.2 | Table 26 Form | `formClass`, `formOpTypeColumn` | full | |
| 5.3.4.2 | contentCoding values (IANA registry) | - | informative | "Possible values ... can be found, e.g., in the IANA HTTP content coding registry": no requirement. |
| 5.3.4.2 | Operation types MUST be restricted to Table 27 | `opTypes`, `opsWellKnown` | full | |
| 5.3.4.2 | Consumer may choose any working form and keep using it | - | informative | Permission ("may choose"); no requirement. |
| 5.3.4.2.1 | Table 28 op values to data schemas (non-normative) | `opDataSchemas`, `readView`, `writeView` | full | Informative table translated. |
| 5.3.4.2.2 | No `response`: response content type = form content type (MUST be assumed) | `responseContentType`, `formContentType` | full | |
| 5.3.4.2.2 | `response` MUST be present when the response content type differs | `ResponsesDeclared` | full | Thing behaviour abstract. |
| 5.3.4.2.2 | additional response contentType MUST if it differs | `ResponsesDeclared`, `additionalContentTypes` | full | |
| 5.3.4.2.2 | additional response `schema` MUST if the schema differs | `AdditionalSchemasDeclared` | full | |
| 5.3.4.3 | Table 29 ExpectedResponse (no Default Value) | `expectedResponseClass` | full | |
| 5.3.4.4 | Table 30 AdditionalExpectedResponse; `schema` names a schemaDefinitions entry | `additionalExpectedResponseClass`, `additionalSchemasDefined` | full | |
| 5.4 | TD Processor MUST follow Default Values | `fillDefaults`, `FollowsDefaults` | full | |
| 5.4 | Table 31 (16 rows) | `defaultTable`, `defaultValue`, `propertyOpDefaults`, `formOpDefault` | simplified | Both readOnly and writeOnly true: first row taken (Observation 2). |
| 6 | TD Processor MUST serialize / deserialize JSON per 6.1, 6.3 | `serialize`, `deserialize`, `Obj.toJson`, `Json.toObj` | simplified | Round trip checked on examples only. |
| 6 | JSON-LD alignment; raw JSON or JSON-LD processing | - | omitted | JSON-LD not modelled. |
| 6 | UTF-8 MUST | `validUtf8`, `documentBytesOk` | full | RFC 3629 table. |
| 6 | No byte order mark MUST NOT; processors MAY ignore it | `hasBom`, `stripBom` | full | |
| 6.1 | Class instance = JSON object, one member per pair | `Obj.toJson`, `pairsToJson` | full | |
| 6.1 | string / anyURI as JSON strings | `lexJson` | full | URI syntax a parameter. |
| 6.1 | dateTime as RFC 3339 date-time MUST | `lexJson` (`isDateTime`) | parameter | RFC 3339 delegated. |
| 6.1 | dateTime SHOULD use `Z` | `dateTimesUseZ` | full | |
| 6.1 | integer / unsignedInt without fraction or exponent | `JNum.lexInteger`, `lexJson` | full | |
| 6.1 | double as JSON number | `lexJson` | simplified | No IEEE double. |
| 6.1 | boolean as JSON boolean | `lexJson` | full | |
| 6.1 | Array as JSON array ordered by numeric name; Map as JSON object | `pairsToJson`, `insertByIdx` | full | |
| 6.2 | Default Values may be omitted; omitted members interpreted identically | `sameUpToDefaults` | full | |
| 6.3.1 | Root JSON object with `@context` containing the TD 1.1 IRI MUST | `rootShapeOk`, `ctxHasTd11` | full | |
| 6.3.1 | Thing pairs MUST be root members; version ... events MUST be objects; links / forms arrays of objects; security string or string array | `rootShapeOk`, `Obj.toJson` | full | |
| 6.3.2 | Each human-readable string MUST be processed independently | `DirectionIndependent` | full | |
| 6.3.2 | `@direction` MAY be "ltr", "rtl" or null | `ctxDirectionOk` | full | |
| 6.3.2 | First-strong fallback SHOULD; MAY infer direction from language tags | `UsesFirstStrong` | parameter | First-strong rule delegated. |
| 6.3.2 | MultiLanguage serialized as JSON object with BCP 47 names MUST | `multiLanguageOk` | full | |
| 6.3.2 | MultiLanguage objects SHOULD share the language set | `multiLanguageSameSet` | full | |
| 6.3.2 | title / description MAY be default text; SHOULD have titles / descriptions counterparts | `titleTitlesCorrespond` | full | |
| 6.3.2 | Negotiated language: `@language` MUST be present | `negotiatedLanguageOk` | full | Whether negotiation happened is a parameter. |
| 6.3.2 | Negotiated TDs SHOULD prefer title / description; Things MAY not support negotiation; HTML not for direction | `negotiatedPrefersPlain` | full | After a successful negotiation the TD has a plain string `title` and no `titles` / `descriptions` MultiLanguage objects (the SHOULD); whether negotiation happened is an argument. "Things MAY not support negotiation" is a permission; HTML for direction is covered by 10.5. |
| 6.3.3 | VersionInfo pairs serialized as members | `Obj.toJson`, `versionInfoClass` | full | |
| 6.3.4 | Map of SecurityScheme serialized; names strings, values objects; subclass terms as members | `rootShapeOk`, table check | full | |
| 6.3.4 | At least one definition MUST be activated at the Thing level; names defined | `securityActivated` | full | |
| 6.3.4 | Form-level security MAY, overrides Thing level | `effectiveSecurity` | full | |
| 6.3.4.1 | Security arrays with several elements deprecated; combo SHOULD | `noDeprecatedSecurityArray` | full | |
| 6.3.4.2 | Several forms combine security "OR"; one security member "AND" | `affordanceAccessible`, `securitySatisfied` | full | |
| 6.3.5 | properties Map serialized; pairs from PA / IA / DS Signatures; forms one or more objects | table check, `affFormsNonEmpty` | full | |
| 6.3.6 | actions Map; input / output objects; forms one or more | table check, `affFormsNonEmpty` | full | |
| 6.3.7 | events Map; subscription / data / cancellation objects; forms one or more | table check, `affFormsNonEmpty` | full | |
| 6.3.8 | Link pairs serialized; relation values recommended | `linkClass`, `relOccurrencesOk` | full | |
| 6.3.9 | Form pairs serialized; MAY add prefixed protocol terms | `formClass` (extra terms unconstrained) | full | |
| 6.3.9.1 | Template variables MUST be collected in uriVariables (Thing or affordance) | `templateVarsDeclared` | full | Literal and security-aware readings (Observation 9). |
| 6.3.9.1 | uriVariables values serialized via DataSchema | `thingClass`, `interactionAffordanceClass` | full | |
| 6.3.9.1 | uriVariables mainly for properties / events; avoid in new designs | - | informative | Advice. |
| 6.3.9.2 | contentType = media type with `;` parameters | `contentTypeUsesSchema` | simplified | Media type grammar not modelled; parameters split at `;`. |
| 6.3.9.3 | `response` MUST be an object with contentType | `responsesOk` | full | |
| 6.3.9.4 | additionalResponses; success false = error | `outputContentType` | full | |
| 6.3.9.5 | contentMediaType / contentEncoding | `stringSchemaClass` | full | |
| 6.3.9.6 | Top-level forms; writeall / writemultiple: writable properties; readall / readmultiple: readable | `metaPropertySchema`, `readView`, `writeView` | simplified | Expectations stated informally; views given. |
| 6.3.10 | Where data schemas apply; pairs serialized; properties object; enum / required / oneOf arrays; items object or array of objects | table check (`TExpr`) | full | |
| 6.3.10 | readOnly / writeOnly usage | `readView`, `writeView`, `ex42_views` | full | |
| 6.3.10 | unit: recommended from well-known vocabularies | - | informative | Advice. |
| 6.4 | Media type application/td+json, CoAP Content-Format 432 | `tdMediaType`, `tdCoapContentFormat` | full | |
| 6.5.1 | Minimal Validation | `minimalValid` | full | All MUST-level TD-only checks of this translation. |
| 6.5.2 | Basic Validation (contexts, SHACL) | `basicValid` | parameter | Semantic check is a parameter. |
| 6.5.3 | Full Validation incl. behavioural assertions | `FullValid` | simplified | Behavioural parts over abstract structures. |
| 7 | Context extension `@context` Array (non-normative) | `ctxArrayElemsOk`, `ctxPrefixes` | full | |
| 7.1 | Semantic annotation with `@type`; extra members allowed | `typeRow`; table check ignores extension terms | full | |
| 7.2 | Protocol bindings via extensions | - | informative | Pointer to 8.3; states no requirement. |
| 7.3 | Additional security schemes MUST be Subclasses of SecurityScheme | `schemesDefined` (`extSchemes`), Example 49 check | full | In a section marked non-normative (Observation 26). |
| 8.1 | Required mechanism MUST be specified; unrequired MUST NOT; else TD invalid | `SecurityAccurate`, `specifiedMechanisms` | full | |
| 8.2 | Consumer MUST generate data per the schemas; MUST NOT generate undescribed data | `ConsumerGeneratesDescribed`, `describedOnly` | full | |
| 8.2 | TD MUST accurately describe returned and accepted data | `DataAccurate` | full | |
| 8.2 | Thing MAY return additional data (additionalProperties / additionalItems true) | `validate` | full | |
| 8.2 | Consumer MUST accept additional data | `ConsumerAcceptsAdditional` | full | |
| 8.2 | Consumer MUST generate URIs per templates, base, href | `ConsumerUrisOk`, `allowedUris` | parameter | RFC 3986 resolution a parameter; RFC 6570 simplified. |
| 8.2 | URI Templates, base, href MUST accurately describe the interface | `UrisAccurate` | full | |
| 8.3 | Forms MUST follow the binding of their URI scheme | `FormsFollowBindings`, `uriScheme` | parameter | Binding requirements delegated. |
| 8.3 | Forms MUST accurately describe accepted requests | `FormsAccurate` | full | `describes` relation a parameter. |
| 8.3.1 | HTTP vocabulary prefix `htv` | `htvNamespace` | full | |
| 8.3.1 | No method: Table 32 Default Value MUST be assumed | `httpDefaultMethod`, `formHttpMethod`, `isHttpHref` | full | |
| 8.3.1 | htv:methodName not permitted with several op values; processor expands op values | `noMethodWithMultipleOps`, `expandForm`, `expandHttpForms`, `ex51_expansion` | full | |
| 8.3.2 | Other bindings | - | informative | Says other bindings are intended to be standardized elsewhere and integrated by context extension; no requirement. |
| 9.1 | A TD instantiated from a TM SHOULD be valid per the TM | `ValidForModel` | full | |
| 9.1 | TM validation without mandatory terms; types still apply unless placeholder | `tmTypeValid`, `InstParams.ignoreMandatory`, `InstParams.anyTypeStr` | full | |
| 9.2 | TM `@type` MUST contain tm:ThingModel; `@context` MUST as in a TD | `isThingModel`, `tmDeclOk` | full | |
| 9.2 | tm vocabulary intended only in TMs; TMs valid without forms, base, security | `usesTmVocab`, `tmTypeValid` | full | |
| 9.3.1 | Changes SHOULD be reflected in version; `model`; `instance` MUST be omitted | `versionReflectsChange`, `tmVersionOk` | full | |
| 9.3.2 | Extension MUST use a tm:extends link; inherits all definitions; may overwrite | `extendsTargets`, `resolveDoc`, `resolveTargets` | simplified | Merge algorithm for extends chosen: JSON Merge Patch (Observation 18). |
| 9.3.2 | SHOULD NOT overwrite affordance names; SHOULD NOT invalidate instance values | `affordanceNamesKept`, `NoWidening` | simplified | The name rule read as disjoint names (Observation 15). |
| 9.3.2 | tm:ref SHOULD reuse; pattern URI # JSON Pointer MUST; empty URI = same document | `splitRef`, `tmRefOk`, `tmRefsOk`, `resolveRefs` | full | |
| 9.3.2 | Referenced definition and its dependencies MUST be assumed | `resolveRefs` | simplified | Context-extension dependencies are not carried into `@context`. |
| 9.3.2 | Note: percent-encoding of tm:ref | - | informative | Note. |
| 9.3.2 | Overwrite with the same name MUST; JSON Merge Patch MUST; null removes | `mergePatch`, `mergePatchO`, `ex57_merge_patch` | full | |
| 9.3.2 | Transitive extension; infinite loops MUST NOT | `resolveDoc`, `extendsCycleFree` | full | Fuel cuts any loop. |
| 9.3.3 | Composition: tm:submodel links MUST; instanceName MAY | `submodels` | full | |
| 9.3.3 | Default strategy: one TD per model with collection / item links | - | informative | "The default recommendation" is a way to generate TDs that "can be reflected" by collection / item links; permission, no keyword. |
| 9.3.3 | Single TD MUST avoid name collisions | `noNameCollision`, `composeSingle` | full | |
| 9.3.4 | tm:optional MUST be used; top-level array; JSON Pointers; resolve to whole affordances | `tmOptionalOk`, `tmOptionalPointers` | full | |
| 9.3.5 | Placeholder MAY; MUST be substituted | `substJ`, `substString`, `noPlaceholders` | full | |
| 9.3.5 | Pattern `{{2}[ -~]+}{2}` MUST; identifier name | `placeholderIds`, `placeholdersWellFormed`, `pieces` | simplified | Shortest match (Observation 20). |
| 9.3.5 | Placeholder MUST be within the value; non-string value temporarily a string, original type restored | `placeholderUseOk`, `soleplaceholder?`, `substJ` | full | |
| 9.4 | TM MUST allow a valid TD (no inconsistencies) | `TmConsistent` | full | |
| 9.4 | Steps 1-6 to a Partial TD (resolve, drop tm:extends links, drop tm:ThingModel, required / optional interactions, placeholders) | `tmToPartialTd`, `removeAffordance` | full | |
| 9.4 | Final step: complete communication / security metadata MUST | `deriveTd` (`complete`) | parameter | The completion is the generator's. |
| 9.4 | id placeholder recommended; avoid metadata in id | - | informative | Advice (checked on Example 65). |
| 9.4 | rel "type" at most once MUST | `relTypeAtMostOnce` | full | |
| 10.1 | TDs SHOULD come through mutually authenticated channels; MAY provider-only for persons | `tdChannelOk`, `Deployment` | parameter | |
| 10.2 | Context interception mitigations | - | informative | Mitigation advice in lower case ("should first attempt HTTP over TLS"); no normative keyword. The SHOULD of 10.1 is in the deployment row. |
| 10.3, 10.7, 11.1-11.3 | Tokens SHOULD; memory limits SHOULD; vetted contexts SHOULD / no remote contexts SHOULD NOT; mutable ids SHOULD; authorized access SHOULD | `deploymentRecommendations` | simplified | Deployment facts are fields of `Deployment`. |
| 10.4 | auto scheme MAY be used against scanning | `autoSchemeName` | full | |
| 10.5 | HTML markup SHOULD NOT be used for internationalization | `noHtmlMarkup` | simplified | Tag-like `<` detection. |
| 10.6 | JSON-LD serialization MUST NOT be passed through eval() | - | omitted | Implementation property, no model of code execution. |
| 11.4, 11.5 | id SHOULD NOT contain metadata; ids SHOULD be distributed (UUID), SHOULD NOT be centrally assigned | `idRecommendations` | simplified | Metadata test a parameter; UUID read as `urn:uuid:`. |
| 11.6 | PII policy advice | - | informative | "strongly suggested" policy advice for deployers without a normative keyword; no requirement on TDs. |
| 12.1, 12.2 | Media type registrations td+json, tm+json | `tdReg`, `tmReg`, `tmMediaType` | full | |
| 12.3 | CoAP Content-Formats 432 (TD), 433 (TM) | `tdCoapContentFormat`, `tmCoapContentFormat` | full | 12.3 says "- (tbd)" for the TM (Observation 23). |
| A, B, C, D, E, F, G | Appendices | Examples 68-70 checked; `contentTypeCase`, `outputContentType` (C); Appendix D subclass check | informative | Appendices are non-normative; examples 68-70 and the Appendix D subclass check are still checked. |
| Errata | 5 editorial errata | - | informative | The errata are editorial and change no requirement. |

## Validation

All checks are `decide +kernel` (or a short proof) in `Examples1.lean` / `Examples2.lean`
unless stated. Expected values come from the document's text, never from running the code.

- Example 1 and 2: Minimal Validation (`ex1_minimalValid`, `ex2_minimalValid`); without `title`
  or `security` they fail; the default relaxation of 5.2 is needed; HTTP defaults GET / PUT / POST
  as stated in 1.1.
- Example 3, 52: TM declaration, versioning, TM typing; Example 3 is not a valid TD.
- Example 4 (6.2): Default Values reproduce the second tab for security definitions, properties
  and actions; the event part differs (`ex4_event_tabs_differ`).
- Examples 7-11: `@language`, `@direction`, MultiLanguage maps, title / titles correspondence,
  VersionInfo; the literal Table 3 type of `titles` rejects Example 9 (`ex9_titles_literal_type`).
- Examples 13-21: nosec, form-level override, deprecated arrays, combo, the equivalences
  `ex15_ex16_equivalent` (for all Consumers) and `ex17_ex18_equivalent`, OAuth2 flows and scopes,
  `uri` security templates and distinct names; the literal 6.3.9.1 rule rejects Examples 20 / 21
  (`ex20_templateVars_literal`).
- Examples 22-23: body locator; inserting `/auth/key` into Example 23's schema yields Example 22's
  (`ex23_insertion_gives_ex22`).
- Examples 24-26, 41: data validation with required members, bounds, enums, additional members.
- Examples 27-31: Link and Form instances, hreflang, relation counts.
- Examples 32-34: template variables; the expansions to `http://example.org/weather/bogota` and
  `.../bogota/?unit=celsius_value` stated in 6.3.9.1.
- Examples 35-40: Table 9, response content types and Appendix C cases 2A / 2B, additional
  response schemas, meta forms and readmultipleproperties.
- Example 42: Table 28 read / write views (`ex42_views`).
- Examples 43, 44, 49: context extension Arrays, extended VersionInfo, extension security scheme.
- Examples 50-51: HTTP methods and multi-op expansion (`ex51_expansion`), event part of 50
  differs (`ex50_event_differs`).
- Examples 53-58: extension and import resolution, the Merge Patch result stated under Example 57
  (`ex57_merge_patch`), Example 58 (`ex58_not_extending`).
- 9.3.2 minimum rule: 2 → 0 widens (`minimum_two_to_zero_widens`), 2 → 5 does not, proved for
  every JSON value (`minimum_two_to_five_ok`); Figure 6 models one and two (`figure6_widenings`);
  Example 66 widens (`ex66_widens`); loops detected.
- Examples 59-63: submodels, collisions, composition equals Example 61's names, tm:optional
  derivations; Example 63 (`ex63_optional_inherited`).
- Example 64: placeholders and derivation equal to the third tab except `@type`
  (`ex64_derivation`); Example 65 rel type once.
- Examples 66-67: derivation titles (`ex66_ex67_titles`), Example 67 valid.
- Examples 68-70: Minimal Validation of all six tabs; tab equality up to defaults for 69 and, up to
  `cov:methodName`, for 68 (`ex68_tabs`); Example 70's identifier types.
- 6.1 round trip on Examples 1 and 70; Tables 26 / 27 agree; Appendix D subclass statement.
- General lemmas: `satisfied_allOf`, `satisfied_oneOf`, `satisfied_mono`.
- No official test suite with machine-readable expected results was used; the Appendix B JSON
  Schema was read only to confirm the reading of combo (one of oneOf / allOf required).

## Stated claims not proved

- 5.3.1.3 / 5.3.1.4 / 5.3.1.5 / 5.3.2.x / 5.3.3.x subclass statements and Appendix D's
  "ObjectSchema ... a sub-class of DataSchema" as semantic Subclasses (`IsSubclass`): only the
  declared `supers` are recorded.
- Abstract: TD 1.1 is a superset of TD 1.0 and 1.0 documents remain compatible (TD 1.0 not
  translated).
- 6.2: assigning defaults twice changes nothing (idempotence of `fillDefaults`) - not proved in
  general; checked on examples.
- 6.1: `serialize (deserialize j) = j` in general - checked on Examples 1 and 70 only.
- 5.3.2: "A JSON Schema processor for JSON Schema draft 7 can consume a data schema"; 6.3.10 "can
  be fed directly into JSON Schema validator implementations".
- 5.3.3.4 / 6.3.4.1 equivalences as general theorems over all TDs (proved on Examples 15 / 16 and
  17 / 18 for every Consumer, plus the general unfolding lemmas).
- 9.1: "Thing Model definitions will also be valid if there are no JSON members like forms ..."
  in general (checked on the example TMs).
- 9.3.2: transitivity of extension holds by construction of `resolveDoc`; no separate theorem.
- 8.2: "behaves as if additionalProperties: true" holds by construction of `validate`; no
  separate theorem.

## Observations

1. 5.3.3.4 / Table 17: "Exactly one of either oneOf or allOf vocabulary terms MUST be included."
   while Table 17 lists `oneOf` "mandatory" and `allOf` "mandatory". Choice: tables translated as
   printed; `combo_table_vs_prose` shows that no combo definition meets both, so under the literal
   tables Examples 16, 18 and 21 fail Minimal Validation. The Appendix B JSON Schema follows the
   prose. Possible defect in normative text.
2. 5.4 / Table 31, Form `op`: "readproperty and writeproperty when readOnly and writeOnly are set
   to false or ... readproperty when readOnly is set to true or ... writeproperty when writeOnly is
   set to true". With both true two values apply (`propertyOpDefault_both`). Choice: the first
   applicable row. Possible defect in normative text.
3. Table 31: Event forms default to "Array of string with the elements subscribeevent and
   unsubscribeevent", but Example 4 (second tab) and Example 50 (second tab) show
   `"op": "subscribeevent"`; Examples 68 and 69 agree with the table. Example 50's first tab also
   adds `"readOnly": true` absent from Example 1, and the tabs of Examples 50 / 51 carry different
   ids. Choice: the table (`ex4_event_tabs_differ`, `ex50_event_differs`). Narrow (example).
4. Table 10 marks DataSchema `readOnly` / `writeOnly` "with default", while Table 31 says "The
   default value for this vocabulary term applies only to the PropertyAffordance level definition.
   In other contexts, such as DataSchema definitions, the vocabulary term is optional"; Example 4
   (second tab) adds them to an Event's `data` schema. Choice: Table 31 for defaults, Table 10 as
   printed for the class (`withDefault_rows_vs_table31`). Possible defect in normative text (two
   normative tables disagree).
5. Table 3 (and Tables 4, 10, 16): `titles` / `descriptions` "Map of MultiLanguage", while 5.3.1.7
   defines MultiLanguage itself as "A Map providing a set of human-readable texts"; read literally
   the value would be a Map of such Maps, and Example 9 is rejected. Choice: both readings
   (`tdModelLiteral`, `tdModel`); checks use the examples' reading (`ex9_titles_literal_type`).
   Narrow (ambiguity in a Type column).
6. 5.2: a Map is an Object whose names are "Terms (that do not belong to any Vocabulary)";
   Example 34's `uriVariables` has the name `unit`, a DataSchema term, so it is not a Map under the
   literal definition (`ex34_unit_not_strict_map`). Choice: vocabulary condition off by default.
   Narrow (ambiguity).
7. 5.2: "an Object is an instance of a Class if ... both satisfied": a bare Term satisfies both
   constraints for any Class without mandatory terms (e.g. DataSchema), and the empty Object is
   both an Array and a Map (`term_is_dataschema_literally`). Choice: require a set of pairs (6.1
   "A Class instance MUST be serialized as a JSON object"). Narrow (ambiguity).
8. Examples 22 / 23 write `"action"` for `actions`, place `required` on the affordance, and give
   `input` without `type` / `properties`; in Example 23 only `on` keeps `"required": ["auth"]`.
   Narrow (example).
9. 6.3.9.1 "the URI Template variables MUST be collected in the JSON-object based uriVariables
   member", while 5.3.3.1 lets a `uri` security scheme declare a template variable that is not in
   `uriVariables` (Examples 20, 21). Choice: Minimal Validation counts security-declared names
   (`ex20_templateVars_literal`). Narrow (ambiguity).
10. 6.3.9.1 motivates Example 32 with "?lat=35&lon=139" but the template uses `long`; Example 40's
    request uses `unitSystem=metric` where the enumeration has `metric_value`, and mixes the hosts
    `mything` and `mylamp`. Narrow (example).
11. Examples 29 and 30 give the link type as `" application/td+json"` (leading space). Narrow
    (example).
12. 5.2 defines the Assignment Function as returning true or false, while the tables use three
    values ("mandatory", "optional", "with default"). Choice: "with default" = mandatory with a
    Default Value, so it is relaxed by 5.2's default rule. Narrow (ambiguity).
13. 5.2 "The function takes a Class name and another Vocabulary Term as input and returns an
    Object", but Table 31's Form `op` depends on the enclosing affordance and its readOnly /
    writeOnly, and AdditionalExpectedResponse `contentType` on the enclosing Form. Choice: extra
    context arguments (`defaultValue`). Narrow (ambiguity).
14. Example 58 is said to extend Example 53 but its link has `"rel": "extends"`, not `tm:extends`;
    under 9.3.2 nothing is inherited (`ex58_not_extending`). Narrow (example).
15. 9.3.2 "Definitions SHOULD NOT be overwritten in such a way that possible instance values are no
    longer valid", but Example 66 (9.5) overwrites the `maximum` 100 of `dim` with 200
    (`ex66_widens`); the companion rule "SHOULD NOT overwrite the JSON names defined within the
    properties ... Map" is hard to reconcile with redefining `dim` at all. Choice: both as stated
    (`NoWidening`, `affordanceNamesKept`). Narrow (example; ambiguity of the name rule).
16. Example 67, "The expected Thing Description that is derived from" Example 66, has the title
    "Smart Lamp Control" and no title on `dim`; the derivation keeps the inherited "Smart Lamp
    Control with Dimming" and "Dimming level" (`ex66_ex67_titles`). Narrow (example).
17. Example 60's Ventilation TD has two `security` members (`ex60b_duplicate_member`); its LED TD
    is titled "LED Thing Model". Narrow (example).
18. 9.3.2 gives JSON Merge Patch only for `tm:ref`; for `tm:extends` no merge algorithm is named.
    With Merge Patch, Example 63 still inherits Example 62's `"tm:optional": ["/events/overheating"]`,
    so the Event stays optional although the text says the extension makes it mandatory
    (`ex63_optional_inherited`). Narrow (ambiguity).
19. Example 64's derived TD has `"@type": "Thing"` while 9.4 only says "The tm:ThingModel value of
    the top-level @type MUST be removed"; it also writes the number -20 as -20.0 (same JSON number)
    (`ex64_derivation`). Narrow (example).
20. 9.3.5 pattern "{{2}[ -~]+}{2}": `[ -~]` includes `}`, so a greedy match of `{{A}} and {{B}}` is
    one placeholder with identifier `A}} and {{B`. Choice: shortest match. Narrow (ambiguity).
21. Example 68's "with Default Values" tab adds `cov:methodName` to the Property and Action forms
    and drops the Event form's `"cov:methodName": "GET"`; up to that member the tabs agree after
    assigning defaults (`ex68_tabs`). Narrow (example).
22. Example 70: the subscription returns `subscriptionID` typed "string", the cancellation expects
    it typed "integer". Narrow (example).
23. 12.3 "The Content-Format ID for WoT Thing Description is 432 and for the WoT Thing Model is -
    (tbd)", while 12.3.2 gives "ID: 433". Choice: 433. Possible defect in normative text (editorial
    impact).
24. 9.3.4 "The value of tm:optional MUST provide JSON Pointer [RFC6901] references to the required
    interaction model definitions" - the pointers designate the optional ones. Choice: pointers to
    affordances. Narrow (wording).
25. 9.2 "A Thing Model MAY NOT contain instance specific Protocol Binding and security information"
    - "MAY NOT" is not a BCP 14 keyword; read as a permission to omit. Narrow (wording).
26. 7.3 "Additional security schemes MUST be Subclasses of the Class SecurityScheme" is a MUST in a
    section marked "This section is non-normative". Choice: translated as a requirement. Narrow.
27. Tables 18, 19, 21 allow `in` values "header, query, body, cookie, or auto" while the `name`
    row says "Name for query, header, cookie, or uri parameters". Choice: the `in` lists as printed.
    Narrow (ambiguity).
