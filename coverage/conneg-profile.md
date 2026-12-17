# Content Negotiation by Profile: Lean translation coverage

## Documents

- Content Negotiation by Profile, **W3C Working Draft 20 November 2026** (a draft on the Recommendation track, not a Recommendation), https://www.w3.org/TR/2026/WD-dx-prof-conneg-20261120/ (latest: https://www.w3.org/TR/dx-prof-conneg/; editors Svensson, Atkinson, Car, Taghzouti; Dataset Exchange Working Group). Saved: `<scratch>/full/conneg-profile/src/dx-prof-conneg.html` (text copy `dx-prof-conneg.txt`, made with `lynx -dump`). This saved version is what is translated. The document has no errata page (it is a draft); none was saved.
- Test suite named in the document header: https://github.com/w3c/prof-conneg-testing (section 10 names `conneg-prof-testing`, which GitHub redirects to the same repository). Saved: the repository listing (`src/testsuite-repo.json`) and its README (`src/testsuite-README.md`). It is an Apache JMeter suite for testing live servers ("will soon contain a Test Suite ..."); it has no static test cases that could be stated in Lean, so none are checked.
- Lean files: `LeanSemanticWeb/Specs/ConnegProfile.lean` (umbrella) and `LeanSemanticWeb/Specs/ConnegProfile/{Model,Http,Qsa,Examples}.lean`, namespace `LeanSemanticWeb.Specs.ConnegProfile`. No other `LeanSemanticWeb` module is imported; the small character-list helpers (`startsWithL`, `trimL`, `splitFirst`, `unangle`, `unquote`) follow the pattern of `LeanSemanticWeb.Specs.Ldn.Http` and were rewritten locally. There is no earlier fragment module or audit report for this specification, so every observation below is new.

## Summary

- Inventory: 136 items, one row each below: **88 full, 15 simplified, 15 parameter, 0 omitted, 18 informative**. One row per definition, MUST / SHOULD / MAY clause (a sentence with two duties and one declaration has one row), table, code listing, group of examples, and delegated specification.
- Lean: 2613 lines in 5 files; 60 theorems and 30 `example`s. The document's examples are checked by `decide +kernel` in the 30 `example`s and 5 theorems of file `Examples`, plus `cnpr_hierarchy` and `token_scope_per_resource`; the other 53 theorems are general proofs (or, for `ex6_redirect_ok` and `qsa_not_qsaAlt'`, short proofs about one instance).
- Main results: `select_followsOrder`, `select_usesDefault`, `select_exact_first` (the 7.3.2 best-match order and default fallback, for any registry and any representations), `refServer_followsOrder`, `refServer_indicates` (a reference abstract server meets 7.3 / 7.3.2), `TokenMap.unambiguous_resolve` (7.2), `negotiate_profile_dominates`, `negotiate_ignores_profiles` (8.2), `tokenMapOfLinks_tokenLinks`, `HttpServer.tokensIndicated_of_present` (8.2.1.2), `httpFP_implementsAll` (the HTTP profile implements both Abstract Model functions), `parseProfileList_enc` and `qsaFP_implements` (round trip: every abstract request with well-formed identifiers is expressible as a QSA request and read back), `lookupKey_extra`, `qsaToAbstract_extra` (R.2.1.d), `qsa_to_qsaAlt` and `qsa_not_qsaAlt'` (the claimed QSA / QSA-alt relation holds only with key announcement), `FunctionalProfile.Extends.implementsAll` (7), `Examples.ex10_mapping` (Figure 3 mapping reproduces Example 10's Turtle), `Examples.dims_not_independent` (7.1 vs 8.2). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`; every checked theorem depends at most on `propext`, `Classical.choice`, `Quot.sound`.
- The three most important limits, in plain words: (1) HTTP itself is a parameter model: requests and responses are records, the `Link` header is a list of already-parsed link values (the examples' headers were transcribed by hand), media-type negotiation is exact matching only, and body formats (HTML, JSON) are parameters; the `Accept-Profile` and QSA parsers are reference implementations without quoted strings or percent-decoding. (2) Several duties are vague in the text and are translated in one stated reading: the "best match" order with several preferences (client order first, then exact before narrower), the scope of a token, what "deliverable" means for list profiles, and how a server "indicates" a narrower profile on redirect; see Observations. (3) The document's conformance notions for real servers ("SHOULD demonstrate conformance by a published mapping", dereferenceable profile URIs, the test suite) cannot be checked statically; the server duties are stated as propositions over any server and are proved only for reference servers and small instances.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, Status, Overview | Front matter | - | informative | No formal content. |
| 1 | Introduction (non-normative) | - | informative | Introduction; its DCAT / GeoDCAT-AP scenario is used as a check (`Examples.select ... geoDcatAp`). |
| 2 | Normative sections; BCP 14 keywords | - | informative | Editorial; each keyword is translated where it occurs. |
| 2 | Note: profiles' own conformance out of scope | - | informative | States no requirement: conformance of the profiles themselves is out of scope. |
| 3 | specification | `Specification`, `Registry`, `Registry.lookup` | full | `profileOf` holds the `prof:isProfileOf` links. |
| 3 | data specification | `SpecKind.data` | informative | A definition that states no requirement; `SpecKind.data` is the sort label used by the hierarchy rows. |
| 3 | functional specification | `SpecKind.functional` | informative | A definition that states no requirement; `SpecKind.functional` is the sort label used by the hierarchy rows. |
| 3 | profile | `Specification.isProfile`, `Registry.parents` | full | |
| 3 | profile "of the same sort" | `Registry.kindsCoherent` | full | `general` targets impose no sort. |
| 3 | data profile | `Registry.isDataProfile` | full | |
| 3 | functional profile | `Registry.isFunctionalProfile` | full | |
| 3 | client, server | `Server`, `HttpServer`, `QsaSystem` | parameter | `Server`, `HttpServer`, `QsaSystem` are abstract structures; connection semantics of clients and servers are RFC 9110's and are the parameters of the HTTP model. |
| 3 | resource (RFC 3986) | `URI` | parameter | URIs are strings; RFC 3986 syntax delegated. |
| 3 | representation | `Representation` | parameter | `Representation` carries the data-model fields (id, format, conformsTo, per-profile default); the content of a representation and its media-type semantics are delegated (RFC 9110, media types). |
| 3 | metadata | - | informative | No formal content beyond RFC 3986. |
| 3 | request, response | `Request`, `Response` | full | Abstract forms of 7.3. |
| 3 | token | `Token`, `TokenMap` | full | |
| 4 | Namespace table (10 prefixes) | `namespaces`, `expand`, `namespaces_prefixes_distinct` | full | `rdf` added for A.4. |
| 7 | FPs "MUST implement these Abstract Model functions" | `FunctionalProfile`, `FunctionalProfile.ImplementsAll` | full | A concrete request may implement several abstract ones. |
| 7 | FPs MAY extend; MUST NOT invalidate | `FunctionalProfile.Extends`, `FunctionalProfile.Extends.implementsAll` | simplified | "Invalidate" read as losing an implementation link. |
| 7 | Data model "MUST be used by all Functional Profiles" | `FunctionalProfile.alternates` | simplified | Each FP gives a reading of responses into `AltrDescription`. |
| 7 | SHOULD demonstrate conformance by a published mapping | `linksToAltr` (HTTP), `QsaSystem.altrOf` (QSA) | simplified | The mapping exists for both FPs; publication not modelled. |
| 7.1 | Client / server roles, may be reversed | - | informative | No formal content. |
| 7.1 | Aspects "will not affect each other" | `IndependentDimensions`, `Examples.dims_not_independent` | full | Observation 2. |
| 7.2 | Resource MUST be identified by a URI | `Request` (field `resource : URI`) | full | By construction. |
| 7.2 | Profile MUST be identified by URI or token | `ProfileId`, `ProfileId.identified`, `ProfileId.resolve` | full | |
| 7.2 | URI SHOULD be HTTP and dereference | `isHttpUri`, `ProfileId.httpShould`, `ProfileId.derefShould` | parameter | HTTP scheme test translated; what an HTTP URI dereferences to is a delegated argument (`derefs` of `ProfileId.derefShould`). |
| 7.2 | Other URIs (URNs) MAY be used | (no constraint) | full | |
| 7.2 | Token MUST unambiguously identify the profile | `TokenMap.unambiguous`, `TokenMap.unambiguous_resolve` | full | Observation 1 (scope). |
| 7.2 | Server MUST declare the token context | `Server.tokens` | simplified | The declaration is a mapping per resource (9.1); how it is published is per FP. |
| 7.3 | Two request types; client MUST be able to make both | `Request.listProfiles`, `Request.getByProfile` | full | |
| 7.3 | Server MUST respond with the respective responses | `Server.RespondsInKind` | full | Redirect counted as a get response (7.3.2). |
| 7.3.1 | List known before or after a request | - | informative | No formal content. |
| 7.3.1 | List request independent or part of another FP's request | `listIsRequest`, `httpImplements` | simplified | In HTTP a plain GET implements both a list and a default get. |
| 7.3.1 | Listed profiles identified by URI or mappable token | `Server.ListIdentified` | full | |
| 7.3.1 | MUST NOT list undeliverable profiles | `Server.Deliverable`, `Server.ListsOnlyDeliverable` | full | "Deliverable" reading in the doc comment. |
| 7.3.1 | Example 4 | `Examples.ex4Req`, `Examples.ex4Links` and the two examples after them | full | |
| 7.3.2 | Client MUST identify profile by URI or mapped token | `ClientRequestOk` | full | |
| 7.3.2 | Client MAY ask for several profiles in order | `Request.getByProfile` (`prefs`) | full | |
| 7.3.2 | SHOULD best match; MUST follow the order exact, then next most specific | `rankFrom`, `rank`, `LexLe`, `bestOf`, `FollowsOrder`, `UsesDefault`, `select`, `select_followsOrder`, `select_usesDefault`, `select_exact_first`, `Server.FollowsPreferenceOrder`, `refServer`, `refServer_followsOrder` | full | Reading in Observation 4. |
| 7.3.2 | Conformance "via a hierarchy (i.e. transitively)" | `distF`, `dist`, `dist_self`, `Representation.conformsTrans`, `Representation.distTo` | full | Fuel = number of known specifications (enough for acyclic chains). |
| 7.3.2 | HEAD: same as GET, body MUST be empty, late headers MAY be omitted | `HttpServer.HeadLikeGet`, `HttpServer.ConformsMust` (empty body) | simplified | Any header may be omitted (which ones are "determined only while generating the content" is not identifiable); Observation 6. |
| 7.3.2 | Redirect MUST indicate the selected profile | `Server.RedirectIndicatesChoice`, `Examples.ex6_redirect_ok` | full | |
| 7.3.2 | Redirect SHOULD indicate a narrower profile (if known) | `Server.RedirectIndicatesNarrower` | parameter | What the server "knows" of the target is an argument. |
| 7.3.2 | Note on httpRange-14 | - | informative | Informative note. |
| 7.3.2 | SHOULD indicate each independent profile | `indicatesIndependent`, `Server.IndicatesIndependent`, `indicatesIndependent_self`, `refServer_indicates` | full | |
| 7.3.2 | Examples 5, 6, 7 and the GeoDCAT-AP / StatDCAT-AP response | `Examples` (sections 7.3.2) | full | |
| 7.4 | Data model MUST be used to describe representations | `AltrDescription`, `AltrDescription.allReps`, `AltrDescription.profiles`, `AltrDescription.default_mem` | full | |
| 7.4 | MAY be presented in other modelling systems | `AltrDescription.toGraph`, `linksToAltr` | full | A permission; RDF and Link renderings given. |
| 7.4 | Figure 1 (model diagram) | `altrOntology` | informative | A diagram of the model; its content is translated from the OWL form (A.4.1) and 7.4 rows. |
| 7.5 | MAY implement several FPs; precedence QSA over HTTP | `precedence`, `precedence_qsa`, `precedence_http` | full | |
| 7.5 | Precedence for other FPs "will need to be established" | - | informative | The text says precedence "will need to be established" and gives no requirement (Issue 505). |
| 8.1 | `cnpr` namespace, Figure 2 (four profiles), register of 4 | `cnprNs`, `cnprHttp`, `cnprQsa`, `cnprQsaAlt`, `cnprRrd`, `cnprRegister`, `cnpr_register_four` | full | |
| 8.1 | Other FPs MAY be defined; conformance to a conforming FP suffices | `FunctionalProfile.ImplementsAll`, `FunctionalProfile.Extends.implementsAll` | full | Conformance to this specification is conformance of any functional profile that implements every abstract request; further profiles are further `FunctionalProfile` values. |
| 8.1 | `cnpr:rrd` Resource Representation Description | `cnprRrd`, `cnprAnnotations`; content via `R_1_2_a`, `Server.IndicatesIndependent` | full | The profile is declared (URI, label, comment, scope note) and its stated content, that a server indicates the profiles a GetResource response conforms to, is `Server.IndicatesIndependent` / `R_1_2_a`; the text gives it no further clauses. |
| 8.2 | `Accept-Profile` defined by the IETF draft | `parseAcceptProfile`, `parseProfileElem` | parameter | [PROF-IETF] grammar delegated; a reference parser is used. |
| 8.2 | POST/PUT out of scope; `Link rel=profile` in POST/PUT | `requestContentProfiles` | full | |
| 8.2 | SHOULD treat unlisted-profile representations as non-interpretable; profile dominates | `profileScore`, `mediaScore`, `negRank`, `negotiate`, `negotiate_profile_dominates`, `HttpServer.ProfileDominates` | full | Media matching itself simplified (exact type). |
| 8.2 | Without `Accept-Profile`, profile dimension SHOULD be ignored | `negotiate_ignores_profiles` | full | |
| 8.2 | Response SHOULD list all profiles the representation conforms to | `HttpServer.ListsAllProfiles` | full | |
| 8.2.1 | R.1.1.a Link header with default and alternates | `R_1_1_a` | full | |
| 8.2.1 | R.1.1.b default `canonical`, others `alternate` | `R_1_1_b` | full | |
| 8.2.1 | Example 8 | `Examples.ex8Links` and its example | full | |
| 8.2.1 | Content-Location MAY; direct URIs in Link | `linkToRep_direct`, `Examples.ex9Links` | full | |
| 8.2.1.1 | Link = context, target, rel, target attributes (RFC 8288) | `LinkValue`, `LinkValue.param`, `profileLinks`, `isRepLink` | parameter | RFC 8288 grammar delegated; values transcribed. |
| 8.2.1.1 | Figure 3 mapping (6 rows) | `linkToRep`, `linksToAltr`, `Examples.ex10_mapping` | full | `profile` and `formats` both read (Observation 9). |
| 8.2.1.1 | Example 10 | `Examples.ex10Links`, `Examples.ex10Graph`, `Examples.ex10_mapping` | full | Blank nodes numbered in order. |
| 8.2.1.2 | SHOULD indicate the URI of every token | `HttpServer.TokensIndicated`, `HttpServer.tokensIndicated_of_present` | full | |
| 8.2.1.2 | MUST one Link per pair; target `prof:Profile`; `rel=type`, `token`, `anchor` | `profProfile`, `tokenLink`, `tokenOfLink`, `tokenMapOfLinks`, `tokenLinks`, `tokenMapOfLinks_tokenLinks`, `HttpServer.TokenLinksPresent` | full | |
| 8.2.1.2 | MAY add more attributes | (no constraint); Example 12 | full | |
| 8.2.1.2 | Examples 11, 12 | `Examples.ex11Link`, `Examples.ex12Links` | full | |
| 8.2.2 | GET with `Accept-Profile` | `httpImplements`, `httpFP`, `httpFP_implementsAll` | full | |
| 8.2.2 | R.1.2.a MUST `Link rel=profile` for the profile returned | `R_1_2_a` | full | Also for 303 (Example 6). |
| 8.2.2 | R.1.2.b URIs MUST be in angle brackets | `parseProfileElem`, `isTokenL`, `R_1_2_b` | simplified | Reference parser; unbracketed URIs rejected because `:` is not a token character. |
| 8.2.2 | R.1.2.c comma-delimited or separate headers | `splitOutside`, `parseAcceptProfile`, `parseAcceptProfileFields`, `R_1_2_c` | simplified | No quoted strings. |
| 8.2.2 | R.1.2.d q-values after `;` as ordering | `parseQ`, `qOfParams`, `insertByQ`, `sortByQ`, `profilePrefs`, `sortByQ_const`, `profilePrefs_const`, `R_1_2_d` | full | q = 0 dropped (RFC 9110). |
| 8.2.2 | Example 13 | `Examples` (8.2.2 section) | full | Including the 8.2 dominance case. |
| 8.2.2 | RECOMMENDED alternates after negotiation | `HttpServer.AlternatesAfterNegotiation` | full | |
| 8.2 | HTTP FP conformance (MUST / SHOULD bundles) | `HttpServer.ConformsMust`, `HttpServer.ConformsShould` | full | |
| 8.3.1 | QSA FP functionally equivalent; not exclusive | `qsaFP`, `qsaExpressible`, `qsaEncode`, `qsaFP_implements` | full | For identifiers that can be written into a value (Observation 18). |
| 8.3.1 | Two QSA forms | `QsaKeys`, `stdKeys` | full | |
| 8.3.1 | Note: conformance indication not required | - | informative | Note. |
| 8.3.1.1 | QSA syntax `?`, `&`, `=` | `splitAll`, `parsePairs`, `QsaRequest`, `QsaRequest.ofUri`, `lookupKey` | simplified | No percent-decoding at this level; fragment not split. |
| 8.3.1.1 | R.2.1.a / R.3.1.a token MUST be appended as QSA | `QsaSystem.R_x_1_a`, `qsaToAbstract` | full | |
| 8.3.1.1 | R.2.1.c / R.3.1.c token MUST be mappable | `QsaSystem.R_x_1_c` | full | Via Link or body (body mapping a parameter). |
| 8.3.1.1 | R.2.1.d / R.3.1.d extra QSA MUST NOT change profile negotiation | `lookupKey_extra`, `qsaToAbstract_extra`, `QsaSystem.R_x_1_d` | full | |
| 8.3.1.1 | Examples 14, 15 | `Examples.ex15Req` and its example | full | |
| 8.3.1.1 | Note on URL length | - | informative | Informative. |
| 8.3.1.2 | QSA FP is a profile of QSA-alt | `qsa_to_qsaAlt`, `fixedKeySystem`, `qsa_not_qsaAlt`, `qsa_not_qsaAlt'` | full | Observation 3. |
| 8.3.1.2 | R.2.2.a `_profile` MUST | `QsaSystem.R_2_2_a` | full | |
| 8.3.1.2 | R.2.2.b `_mediatype` SHOULD | `QsaSystem.R_2_2_b` | full | |
| 8.3.1.2 | QSA-alt: any RFC 3986 key MAY (R.3.2.a); discovery MUST | `QsaSystem.R_3_2_a`, `QsaSystem.KeysDiscoverable` | full | |
| 8.3.2 | R.2.3.a `_profile=alt` SHOULD | `QsaSystem.listReq`, `QsaSystem.R_2_3_a` | full | |
| 8.3.2 | R.3.3.a other pair MAY (e.g. `_view=alternates`), discovery MUST | `QsaSystem.R_3_3_a`, `QsaSystem.KeysDiscoverable` | full | |
| 8.3.2 | R.2.3.b / R.3.3.c list all profiles SHOULD | `QsaSystem.R_x_3_b` | full | |
| 8.3.2 | R.2.3.c / R.3.3.d Link header SHOULD | `QsaSystem.R_x_3_c` | full | |
| 8.3.2 | R.2.3.d / R.3.3.e body MAY | `QsaSystem.bodyAltr`, `QsaSystem.altrOf` | parameter | Body formats not fixed by the document. |
| 8.3.2 | R.2.3.e / R.3.3.f MAY negotiate the body's Media Type | `qsaMediaPrefs` | full | A permission. |
| 8.3.2 | Example 16 | `Examples` (Example 16) | parameter | Link header and request are checked; the JSON body is a delegated format (JSON) and is not parsed. |
| 8.3.2.1 | R.2.4.a / R.3.4.a MUST communicate data-model information | `QsaSystem.R_x_4_a` | full | |
| 8.3.2.1 | R.2.4.b,c / R.3.4.b,c by Link or body | `QsaSystem.altrOf` | parameter | Body reading is `bodyAltr`. |
| 8.3.2.1 | Example 17 | `Examples.ex17Rows` and its example | parameter | The HTML table is transcribed as rows; HTML is delegated. |
| 8.3.2.2 | R.2.2.c / R.3.2.e IANA Media Type tokens SHOULD | `QsaSystem.R_x_2_iana` | parameter | IANA registry an argument. |
| 8.3.2.2 | Note (media type URIs); no central profile register | - | informative | Informative. |
| 8.3.2.2 | Profiles MUST be identified by URI; tokens MAY; MUST provide token discovery | `QsaSystem.R_x_1_c` | full | |
| 8.3.2.2 | QSA SHOULD follow 8.2.1.2 for tokens | `tokenMapOfLinks` in `QsaSystem.R_x_1_c` | simplified | Link or body accepted. |
| 8.3.2.3 | R.2.1.b / R.3.1.b resource URL SHOULD NOT be a QSA value; Example 18 | `QsaSystem.R_x_1_b`, Example 18 check | simplified | Test: no other pair has an http(s) URI value. |
| 8.3.3 | MUST allow `_profile`; MUST accept tokens and URIs | `qsaToAbstract`, `parseProfileList`, `parseQsaElem`, `QsaSystem.AcceptsEither`, `parseProfileList_enc` | full | |
| 8.3.3 | Encoded / unencoded URIs MAY | `QsaSystem.decode` | parameter | Percent-decoding (RFC 3986) delegated. |
| 8.3.3 | URIs MUST be in angle brackets | `parseQsaElem` | full | Unbracketed URIs rejected. |
| 8.3.3 | QSA-alt: key of choice MUST, with discovery | `QsaSystem.KeysDiscoverable` | full | |
| 8.3.3 | SHOULD allow several profiles; MUST give an ordered list | `parseProfileList`, `QsaSystem.HonoursOrder` | full | |
| 8.3.3 | MUST `Link rel=profile`; MAY other ways | `QsaSystem.IndicatesProfile` | full | |
| 8.3.3 | SHOULD escaped URIs, MAY unescaped | `QsaSystem.decode` | parameter | |
| 8.3.3 | SHOULD Media Type preference order | `qsaMediaPrefs` | simplified | The list is read; its use in selection is not modelled. |
| 8.3.4 | QSA-alt MUST allow discovery of the key and of the `alt` pair | `QsaSystem.KeysDiscoverable` | full | R.3.2.b (both), R.3.2.d. |
| 8.3.4 | SHOULD allow discovery of Media Type and other keys | `QsaSystem.KeysDiscoverable` (Media Type part) | simplified | Other dimensions not modelled. |
| 8.3.4 | SHOULD headers in any response; MAY body; SHOULD in the default response | `QsaSystem.AltAnnounces` | full | |
| 8.3.4 | Example 19 | `Examples.viewKeys`, `Examples.ex20Links` | full | |
| 8.3.4 | SHOULD indicate an `altr`-conformant representation; Example 20 | `altrModelUri`, `QsaSystem.AnnouncesAltrRep`, Example 20 check | full | Observation 11. |
| 9.1 | `token` attribute: client MAY use instead of `anchor` URI | `tokenOfLink`, `tokenMapOfLinks` | full | |
| 9.1 | Token scope per resource by default | `Server.tokens`, `token_scope_per_resource` | full | |
| 9.1 | ABNF `token / quoted-string` | `isTchar`, `isTokenL`, `isQdtext`, `isQuotedPairChar`, `quotedInnerOk`, `isQuotedString`, `tokenAttrValueOk` | full | RFC 9110 `token / quoted-string` including `qdtext` and `quoted-pair` escapes (checked by an `example` in `Examples`); Observation 10. |
| 9.1 | Example 21 | Examples 11/21 check | full | |
| 10 | Test suite | - | informative | Names a JMeter suite for live servers; states no requirement and has no static cases. |
| 11-14 | Implementations, Acknowledgements, Changes, Security and Privacy | - | informative | Non-normative. |
| A.1 | Itemized requirements R.1.1.a to R.3.4.c | `R_1_1_a` ... `R_1_2_d`, `QsaSystem.R_*` (rows above) | full | Each ID mapped in the rows above; Observation 15. |
| A.2 | Code Listing 1 (spec and four profiles in PROF) | `connegSpecUri`, `cnprRegistry`, `cnprAnnotations`, `cnprAnnotations_registry`, `cnpr_hierarchy` | full | Specification and four profiles with their `prof:isProfileOf` links, labels, comments and scope notes as written; Observation 12. |
| A.2 | Why QSA profiles QSA-alt | `qsa_to_qsaAlt`, `qsa_not_qsaAlt'` | full | |
| A.3 | Conformance claims with `dcterms:conformsTo` | A.3 checks in `Examples` (hierarchy; Code Listing 2 claim) | full | Claims through the hierarchy and the Code Listing 2 conformance claim of `cnpr:qsa-alt` are checked; the DCAT title, description and endpoint properties of the listing state no requirement. |
| A.4.1 | Code Listing 3 (OWL ontology) | `OntDecl`, `altrOntology`, `OntDecl.triples`, `rdfsStep`, `rdfsClose` | simplified | Declarations, domains, ranges, sub-properties; annotations omitted; Observation 7. |
| A.4.2 | Code Listing 4 (Media Type extension) | `altrExtension`, `Representation.isProfilesDefault`, `AltrDescription.profilesDefaultUnique` | simplified | Observation 8. |
| A.4.2 | Example 22 | `Examples.ex22` and its example | full | Intended content transcribed. |
| A.4.3 | Examples 23, 24 | `Examples.ex23`, `Examples.ex23Graph`, `Examples.ex23_render`, `Examples.ex23_resource_is_representation`, Example 24 check | full | |
| A.5 | DCAT distributions (Code Listing 5) | - | informative | Informative; open DCAT issue. |
| B.1 | Delegated specifications: RFC 3986, RFC 8288, RFC 9110, [PROF-IETF], DCTERMS, OWL 2, DCAT 3 | `URI`, `LinkValue`, `HttpRequest`, `HttpResponse`, `Method`, `parseAcceptProfile`, `OntDecl` | parameter | Only the parts the document uses; RDF/OWL semantics reduced to the RDFS rules used. |

## Validation

- 7.2: HTTP URI vs URN, ambiguous token maps (two `example`s).
- 1 / 7.3.2: DCAT hierarchy (`dcat_registry_ok`), choice of GeoDCAT-AP, default for no or unknown profile, nearest narrower profile, GeoDCAT-AP / StatDCAT-AP independent indication.
- 7.3.1 Example 4 (QSA list request and its Link header); 7.3.2 Examples 5, 6 (`ex6_redirect_ok`), 7.
- 8.2.1 Examples 8, 9, 10 (`ex10_mapping`: the Figure 3 mapping of the Link header equals the document's Turtle), 17 (same information as rows).
- 8.2.1.2 / 9.1 Examples 11, 12, 21 (token links, the token map, `token` value syntax).
- 8.2.2 Example 13 (parse, order by q, negotiated Turtle conforming to x), the R.1.2.b/c cases (unbracketed URN rejected, separate fields), the 8.2 profile-dominance case, and `dims_not_independent`.
- 7.5 precedence (QSA over `Accept-Profile`).
- 8.3 Examples 14, 15, 16, 18, 19, 20 and the 8.3.3 ordered list `profile-z,<http://example.org/profile/y>,profile-x`.
- A.2 hierarchy (`cnpr_hierarchy`), A.3 claims, A.4 Examples 22, 23 (`ex23_render`, `ex23_resource_is_representation`), 24, sizes of the two ontology listings.
- No official test cases: the test suite is a JMeter suite for live servers (Documents).

## Stated claims not proved

- 7 / 8.3.1: "This functional profile is functionally equivalent to the HTTP Headers functional profile": only that both implement every abstract request is proved (`httpFP_implementsAll`; `qsaFP_implements` for expressible identifiers). Equivalence of responses is not stated in checkable form.
- 7.3.2 / A.1: that the HTTP Headers functional profile, as specified, always lets a server meet the best-match order together with the 8.2 negotiation rule: not proved (the two rank differently when the client lists several profiles with q-values; `select` and `negotiate` are separate reference procedures).
- 8.2.1.1: the Link header "is able to communicate alternate data profiles for a resource as per the Alternate Profiles Data Model": shown for the examples (`ex10_mapping`), not for every description (e.g. a description with two representations that share URI, format and profile cannot be told apart in a Link header, as Example 24's comment notes).
- A.2: "anything conformant with the QSA Functional Profile profile would necessarily by conformant with the QSA Alternate Keywords Functional Profile": refuted as stated (`qsa_not_qsaAlt'`), proved under key announcement (`qsa_to_qsaAlt`).

## Observations

1. "it MUST unambiguously identify the data profile within a request/response pair of messages" (7.2); "mappable to a URI within one particular client/server message pair" (7.3.1); "a token mapping unambiguously to a URI within the session" (7.3.2); "within one particular client/server session" (8.3.1.1); "per default limited to the current resource" (9.1). Five different scopes for the same token mapping. Choice: one mapping per resource (`Server.tokens`), required to be unambiguous. Narrow (ambiguity).
2. "These aspects are to be treated independently so content negotiation for a resource involving negotiation by profile and negotiation by any other aspects will not affect each other" (7.1) against "a representation that conforms to a listed profile, but has a low preference score on other dimensions, SHOULD be considered as more desired than a representation with a higher preference score on other dimensions" (8.2). Under 8.2 the Media Type served depends on the profile preference (`dims_not_independent`). Choice: 8.2 is implemented in `negotiate`; 7.1 is stated as `IndependentDimensions`. Possible defect in normative text.
3. "The two profiles are the "QSA Functional Profile" and "QSA Alternate Keywords Functional Profile" with the former being a profile of the latter. This is due to the former containing more stringent conformance rules" (8.3.1.2; also A.2). The QSA Alternate Keywords profile has a MUST the QSA profile lacks ("servers conforming to this functional profile additionally MUST present a mechanism to allow clients to discover what value is used", 8.3.1.2; 8.3.4 "only relevant for servers claiming conformance to the "QSA Alternate Keywords Functional Profile""), so a server meeting every MUST of the QSA profile need not conform to the QSA-alt profile (`qsa_not_qsaAlt'`). Choice: both stated literally; the inclusion holds with key announcement (`qsa_to_qsaAlt`). Possible defect in normative text.
4. "The server SHOULD attempt to reply with a profile that best matches the client request. The order of preference a server MUST follow to determine a best matching profile is: an exact match, followed the next most specific profile that the resource representation conforms to" (7.3.2). With several requested profiles it is not said whether client order or exactness comes first, and a SHOULD and a MUST govern the same choice. Choice: client order first, then distance in the hierarchy (exact = 0), as a MUST on any representation actually returned (`FollowsOrder`), default when nothing matches. Narrow (ambiguity).
5. "a server responds with either a specific data profile for a resource conforming to a requested profile ... or it responds with a default data profile" (7.3). A server returns a representation, not a profile. Choice: a representation response with the profiles indicated (`Response.representation`). Narrow (wording).
6. "then the response should be the same as for a GET method, including headers and status code, except that the body MUST be empty. It is important to note that headers, for which the value is determined only while generating the response content, MAY be omitted" (7.3.2). Lower-case "should" next to a MUST; which headers are late is not identifiable. Choice: empty body is a MUST; the rest is a SHOULD-bundle in which any header may be omitted (`HttpServer.HeadLikeGet`). Narrow (ambiguity).
7. "altr:hasDefaultRepresentation a owl:ObjectProperty ; ... rdfs:domain altr:Representation ; rdfs:subPropertyOf altr:hasRepresentation" (A.4.1, Code Listing 3). Every use (Examples 10, 22, 23) has a resource as subject, which the domain then types as an `altr:Representation` (`ex23_resource_is_representation`); `altr:hasRepresentation` has domain `rdfs:Resource`. Choice: translated as written. Narrow (ontology file).
8. "ex:defaultFormat a owl:DataTypeProperty ; ... rdfs:domain rdfs:range xsd:boolean" (A.4.2, Code Listing 4): `rdfs:domain` has no object and `owl:DataTypeProperty` is not the OWL name `owl:DatatypeProperty`; Example 22 uses `ex:isProfilesDefault` instead, does not declare `ex:` or `:`, and has a `.` after `dcterms:conformsTo <...z>` in `:rep-3` that ends the statement early. Choice: range `xsd:boolean`, no domain; Example 22 transcribed as intended (`Representation.isProfilesDefault`). Narrow (example, ontology file).
9. "dcterms:Standard: a target attribute of profile indicates the URI of an instance of dcterms:Standard, if present" (8.2.1.1, Figure 3) while every Link example uses `formats="..."`, and 8.2.1.1's own walk-through of Example 9 lists `formats="urn:example:profile:x"`. Choice: both `profile` and `formats` read as `dcterms:conformsTo` (`linkToRep`). Narrow (ambiguity).
10. "The ABNF for the profile attribute's value is token / quoted-string" (9.1, the section on the `token` attribute). Choice: read as the `token` attribute's value (`tokenAttrValueOk`). Narrow (wording).
11. "indicate that a representation of the resource is available that conforms to the Alternate Profiles Data Model identified by the URI http://www.w3.org/ns/dx/conneg/altr" (8.3.4) while Example 20, 8.3.4's next paragraph and the ontology use `http://www.w3.org/ns/dx/connegp/altr`. Choice: the `connegp` form (`altrModelUri`). Possible defect in normative text (a wrong identifier in a SHOULD clause).
12. Code Listing 1 (A.2) gives the specification the URI `https://www.w3.org/TR/dx-connegp/` and cites "§ 7.2", "§ 7.3", "§ 6.3.2" for what are now 8.2, 8.3 and 7.3.2; the test suite is `prof-conneg-testing` in the header and `conneg-prof-testing` in 10. Choice: the listing's URI is used as written. Narrow (appendix, references).
13. QSA tokens ("prof-01", "profile-x") are never given a syntax. Choice: RFC 9110 `token`, which also makes "URIs MUST be enclosed in angled brackets" checkable (a URI has `:`). Narrow (ambiguity).
14. Example 20 lacks the comma between its third and fourth link values and gives the HTML representation `type="application/html"` while its URL says `format=text/html` (Example 19 has `text/html`). Choice: transcribed as four link values with the types written. Narrow (example).
15. A.1.3 uses the ID R.3.2.b for two different requirements (the key, and the `alt` pair) and has no R.3.3.b. Choice: both covered by `QsaSystem.KeysDiscoverable`. Narrow (appendix).
16. "the relation "type" is used to inform that the anchor resource is of type "dcterms:Standard"" (Examples 11 and 21) while the link target is `http://www.w3.org/ns/dx/prof/Profile`. Choice: the target as written (`profProfile`). Narrow (example).
17. R.2.1.a "A profile ... is indicated by token which MUST be appended" and R.2.2.a "the QSA key _profile MUST be used to indicate a profile token" drop the "or URI" of 8.3.1.2 and 8.3.3. Choice: tokens and URIs (8.3.3 "servers MUST accept either"). Narrow (appendix).
18. "For this request, the reserved token alt SHOULD be used, e.g. _profile=alt" (8.3.2). A get request for a single profile whose token is `alt` reads as list profiles, so it cannot be made by QSA. Choice: excluded in `qsaExpressible`. Narrow (ambiguity).
