# Access Control Policy (ACP), Solid-OIDC and WebID 1.0: Lean translation coverage

## Documents

- Access Control Policy (ACP), Version 0.9.0, 2022-05-18, W3C Solid Community Group. **Not a W3C Standard**: the status section says "published by the Solid Community Group as an Editor's Draft"; this version https://solidproject.org/TR/2022/acp-20220518. Fetched from https://solidproject.org/TR/acp. Saved: `$DATA/semweb-audit-scratch/full/solid-auth/src/acp.html` (text copy `acp.txt`). Main document, covered first and completely.
- ACP ontology, http://www.w3.org/ns/solid/acp, fetched with `Accept: text/turtle` (`dc:issued "2022-05-18"`). Saved: `.../src/acp.ttl`.
- Solid-OIDC, Version 0.1.0, 2022-03-28, W3C Solid Community Group ("Publication as Version 0.1.0 does not imply endorsement by the W3C Membership"); this version https://solidproject.org/TR/2022/oidc-20220328. Fetched from https://solidproject.org/TR/oidc. Saved: `.../src/oidc.html` (`oidc.txt`). Second document.
- WebID 1.0, Web Identity and Discovery, **Draft Community Group Report, 05 March 2014**, WebID Community Group ("not a W3C Standard nor is it on the W3C Standards Track"; "internal draft document"). Fetched from https://www.w3.org/2005/Incubator/webid/spec/identity/. Saved: `.../src/webid.html` (`webid.txt`). Third document.
- No errata pages exist for these documents. The Solid-OIDC test suite (https://solid.github.io/solid-oidc-tests/) was not used.
- Lean files: `LeanSemanticWeb/Specs/SolidAuth.lean` (umbrella) and `LeanSemanticWeb/Specs/SolidAuth/{Rdf,Acp,AcpServer,AcpExamples,WebId,Oidc,Time,Cross}.lean`, namespace `LeanSemanticWeb.Specs.SolidAuth`. The module imports no other `LeanSemanticWeb` module; the small RDF term/graph layer is written afresh in the style of `SolidWac.Rdf` (nothing copied verbatim; `SolidWac` is neither imported nor edited). There is no earlier fragment module or audit report for ACP, Solid-OIDC or WebID, so every observation is new.

## Summary

- Inventory: 125 items (83 full, 13 simplified, 11 parameter, 3 omitted, 15 informative). ACP with its ontology: 63 rows; Solid-OIDC: 40 rows; WebID: 22 rows. Nothing is "omitted: not reached"; the three omitted rows are requirements without a formal model here (ACP 7.2 lifecycle SHOULD, Solid-OIDC 11.1 TLS, 11.2 SHOULDs); informative rows are non-normative sections and permissions (MAY).
- Lean: 2556 lines in 9 files; 84 theorems and 2 `example` declarations, of which 44 are pure `decide`/`rfl` checks of worked examples, ontology data and the reference servers, and the rest proofs (agreement of each executable definition with the proposition that transcribes its normative sentence; the pseudocode against the readings of the text; the reference servers against the server clauses). No `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by`, `extern`. `#print axioms` (scratch file outside the repository) on 22 main theorems: only `propext`, `Classical.choice`, `Quot.sound` (some use a subset).
- Central results: `matcherSat_iff`, `policySat_literal_iff`, `effectivePolicies_iff`, `mem_grantAccessModes` (ACP 6.2-6.5 executable = normative); `pseudocode_asWritten_eq_literal` / `pseudocode_fixed_eq_intended` with `ex431_literal` / `ex431_intended` (Observation 1); `ref_success_iff` (the reference ACP server grants exactly per 6.3); `refExchange_sound` (Solid-OIDC: an issued access token names a WebID whose profile lists the issuer and is bound to a valid DPoP key); `token_context_issuer_authoritative`, `jane_reads` (Solid-OIDC token feeding an ACP Context end to end).
- The three most important limits, in plain words: (1) All cryptography and the protocols the documents build on (OAuth 2.0, OpenID Connect Core and Discovery, DPoP, JWT/JWK, UMA, TLS, VC validation) are parameters: the model checks that the right checks are called in the right places, not that they are secure. (2) HTTP, JSON-LD processing, Turtle/RDFa parsing and URI parsing/resolution are not modelled; requests and responses are records of the fields the clauses mention, and the resource hierarchy for ACP ancestors is a parameter. (3) Where the texts are inconsistent one documented reading is taken, most importantly ACP 6.4, whose literal text makes `acp:allOf`-only Policies unsatisfiable against the document's own example; both readings are provided and the literal one is the default.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| ACP 1.1 | RDF terminology (IRI, literal, blank node, graph, IRI equality, literal term equality) | `Term`, `Triple`, `Graph` | simplified | Literal datatype and language tag share one string field; equality is structural. |
| ACP 1.2 | Namespace prefix table | `acpPrefixTable`, `acpNs` .. `owlNs` | full | |
| ACP 1.3 | ACP terminology (non-normative) | - | informative | Non-normative. |
| ACP 1.4 | Example graphs (non-normative) | - | informative | Non-normative; checked anyway (`ex14_grant`, `ex14_carol`). |
| ACP 1.5 | Data model diagram (non-normative) | - | informative | Non-normative diagram. |
| ACP 1.6 | Ontology: the 8 classes | `ontClasses`, `ontologyGraph` | full | Labels kept; `dc:description` texts not stored. |
| ACP 1.6 | Ontology: the 21 properties with domain, range, sub-property, inverse axioms | `ontProps`, `OntProp.triples` | full | Records whether `a rdf:Property` is stated (Observation 9). |
| ACP 1.6 | Ontology: the 6 named individuals and their types | `ontIndividuals`, `alwaysSatisfiedInOntology` | full | |
| ACP 1.6 | Ontology integrity (declared domains/ranges, symmetric inverses, attributes = sub-properties) | `ontology_integrity`, `ontology_counts` | full | |
| ACP 1.6 | Ontology comment: "Both the acp:resource property and its inverse acp:accessControlResource MUST be taken into account" | `acrOf`, `acrNodes`, `inverse_link_counts` | full | |
| ACP 1.6 | Ontology comment on `acp:AccessControl`: member Access Controls included as `acp:accessControl` in the effective authorization graph | `effectiveAcr`, `effectiveAcr_policies` | simplified | Read as: ancestors' member Access Controls only (Observation 6). |
| ACP 1.6 | Ontology comments on `acp:Policy`, `acp:Matcher` (repeat ACP 6) | see ACP 6 rows | full | Same text as the specification. |
| ACP 2 | Conformance: normative parts, RFC 2119/8174 key words | - | informative | No formal content. |
| ACP 3.1 | `acp:Context`: describes instances of resource access | `Context`, `contextOf` | full | A Context is its set of attribute statements. |
| ACP 3.1 | `acp:attribute` and its eight sub-properties (target, mode, agent, creator, owner, client, issuer, vc) | `V.attr`, `specAttributes`, `attrValues` | full | Multi-valued (Observation 11). |
| ACP 3.2 | Context extensibility: sub-properties of `acp:attribute` | `declaredAttributes`, `subPropClosure`, `declaredAttributes_chain` | full | Every IRI that the graph declares a sub-property of `acp:attribute`, directly or through a chain of `rdfs:subPropertyOf` statements, is an attribute; checked on `ex:tag` (3.2.1) and on a two-step chain. |
| ACP 4.1 | `acp:AccessControlResource` | `Acr`, `acrNodes`, `acrOf` | full | |
| ACP 4.1 | `acp:resource` (inverse of `acp:accessControlResource`) | `Acr.resource`, `acrOf`, `AuthStore.acrsOf` | full | |
| ACP 4.1 | `acp:accessControl` | `Acr.accessControl` | full | |
| ACP 4.1 | `acp:memberAccessControl`: "transitively connects ACRs of member resources" | `Acr.memberAccessControl`, `effectivePolicies`, `ex621` | full | Transitivity via all ancestors. |
| ACP 4.2 | `acp:AccessControl`, `acp:apply` | `AccessControl`, `accessControlOf` | full | |
| ACP 4.3 | `acp:Policy`, `acp:allow`, `acp:deny` | `Policy`, `policyOf` | full | |
| ACP 4.3 | `acp:allOf`: all MUST be satisfied | `policySat`, `PolicySatisfied` | full | |
| ACP 4.3 | `acp:anyOf`: at least one MUST be satisfied | `policySat`, `PolicySatisfied` | full | Observation 1. |
| ACP 4.3 | `acp:noneOf`: all MUST NOT be satisfied | `policySat`, `PolicySatisfied` | full | |
| ACP 4.4 | `acp:Matcher` | `Matcher`, `matcherOf` | full | |
| ACP 4.4 | `acp:agent` in a Matcher: at least one MUST match | `agentMatches`, `valueMatches` | full | |
| ACP 4.4 | `acp:PublicAgent` MUST match all Contexts | `agentMatches`, `publicAgent_matches_all` | full | |
| ACP 4.4 | `acp:AuthenticatedAgent` MUST match Contexts that contain an agent | `agentMatches`, `authenticatedAgent` | full | |
| ACP 4.4 | `acp:CreatorAgent` MUST match where a defined creator matches the defined agent | `agentMatches` | full | Some agent value equals some creator value. |
| ACP 4.4 | `acp:OwnerAgent` (likewise for owners) | `agentMatches`, `ex441_owner` | full | |
| ACP 4.4 | `acp:client` in a Matcher | `clientMatches` | full | |
| ACP 4.4 | `acp:PublicClient` MUST match all Contexts | `clientMatches`, `ex441_clientC` | full | |
| ACP 4.4 | `acp:issuer` in a Matcher | `issuerMatches`, `ex441_issuer_needed` | full | |
| ACP 4.4 | `acp:PublicIssuer` MUST match all Contexts | `issuerMatches` | full | |
| ACP 4.4 | `acp:vc` in a Matcher: VC types, at least one MUST match | `vcMatches` | full | |
| ACP 4.4 | "A VC type present in the Context MUST be a valid VC presented as part of the resource access request" | `ContextVcsValid` | parameter | VC validation (VC Data Model) is the parameter `validPresented` (Observation 14). |
| ACP 4.4 | `acp:AlwaysSatisfiedRestriction`: defined instances make a restriction always satisfied; default is not satisfied | `MatchEnv.always`, `alwaysOf`, `empty_matcher_unsatisfied` | full | Any value typed so matches for any attribute (Observation 8). |
| ACP 4.5 | Implementations supporting other attributes SHOULD define matching algorithms | `MatchEnv.extMatch`, `noExt`, `ex451_tagged` | parameter | |
| ACP 5.1 | `acp:AccessGrant`, `acp:context`, `acp:grant` | `GrantGraph`, `GrantGraph.toGraph`, `toGraph_grants` | full | |
| ACP 5.2 | `acp:AccessMode`: no fixed modes; any mode, e.g. ACL modes | `Term` as mode | full | Modes are arbitrary terms. |
| ACP 6.1 | "An ACP engine MUST grant exactly those Access Modes allowed by Effective Policies" | `resolve`, `ref_success_iff` | full | Read together with 6.3 (Observation 13). |
| ACP 6.1.1 | `resolveAccessControl` pseudocode | `resolveAccessControl`, `resolve_eq_pseudocode` | full | |
| ACP 6.2 | Effective Policies: applied by an AC of an ACR of the resource, or by a member AC of an ACR of an ancestor | `effectivePolicies`, `ControlsAccess`, `effectivePolicies_iff` | full | Hierarchy is the parameter `parent`; fuel proved sufficient given a decreasing depth (`ancestorsF_complete`). |
| ACP 6.2.2 | `gatherEffectivePolicies` pseudocode | `gatherEffectivePolicies` | full | |
| ACP 6.3 | Granted iff a satisfied Effective Policy allows and none denies | `grantAccessModes`, `Granted`, `mem_grantAccessModes`, `deny_overrules` | full | |
| ACP 6.3.2 | `grantAccessModes` pseudocode | `grantAccessModes` | full | |
| ACP 6.4 | Satisfied Policy (four bullets) | `policySat`, `PolicySatisfied`, `policySat_literal_iff`, `PolicyReading` | full | Literal reading default; intended reading provided (Observation 1). |
| ACP 6.4.2 | `isSatisfiedPolicy` pseudocode | `isSatisfiedPolicyPC`, `pseudocode_asWritten_eq_literal`, `pseudocode_fixed_eq_intended` | full | Observation 2. |
| ACP 6.5 | Satisfied Matcher: at least one attribute; each defined attribute has a matching value | `matcherSat`, `MatcherSatisfied`, `matcherSat_iff` | full | |
| ACP 6.5 | Match spec attributes by IRI equality and literal term equality | `valueMatches` | full | Also applied to target, mode, creator, owner in a Matcher (Observation 11). |
| ACP 6.5.2 | `isSatisfiedMatcher`, `agentMatches`, `clientMatches`, `issuerMatches`, `vcMatches` pseudocode | `isSatisfiedMatcherPC`, `agentMatchesPC` .. `vcMatchesPC`, `pcAsWritten`, `pcOntology` | full | Single-valued Context as in the pseudocode; `https` constants kept (Observation 3). |
| ACP 7.1 | Resource servers MUST provide ACP servers with Contexts | `contextOfRequest`, `RefServer.ctxOf` | simplified | Which attributes the Context carries is the model's choice. |
| ACP 7.1 | ... and MUST authorize per grant graphs | `AuthorizesPerGrant`, `ref_authorizesPerGrant` | full | |
| ACP 7.1 | Link `rel=acl` to the controlled resource's ACRs | `LinksAcl`, `ref_linksAcl`, `srv_get_x` | full | Link targets are terms (Observation 12). |
| ACP 7.1 | Sufficient membership information to resolve ancestor ACRs | `AuthStore.parent`, `RefServer.parent` | parameter | |
| ACP 7.2 | Requests targeting an ACR: Link `rel=type` `acp:AccessControlResource` | `AcrTypeLink`, `ref_acrTypeLink` | full | |
| ACP 7.2 | OPTIONS on an ACR: Link `rel=acp:grant` per supported mode | `OptionsGrantLinks`, `ref_optionsGrantLinks`, `srv_options_acr` | full | |
| ACP 7.2 | OPTIONS on an ACR: Link `rel=acp:attribute` per supported attribute | `OptionsAttributeLinks`, `ref_optionsAttributeLinks` | full | |
| ACP 7.2 | ACP engines MAY be resource servers | `RefServer` | full | The reference server is both. |
| ACP 7.2 | ACR lifecycle SHOULD follow resource lifecycle | - | omitted | No formal content. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| ACP | Acknowledgements, references | - | informative | Acknowledgements and references. |
| ACP 4.3-6.5 | Example boxes (non-normative) | `AcpEx.*` | full | Every example with an outcome stated in prose is checked (see Validation). |
| Solid-OIDC 1-4 | Introduction, out of scope, terminology (WebID, JWT, JWK, DPoP, PKCE), core concepts, basic flow (non-normative) | `Crypto`, `IsWebId` | informative | Non-normative; the delegated notions are parameters where used. |
| Solid-OIDC 5 | Applications SHOULD use a dereferenceable Client ID | `DereferenceableClientId` | full | |
| Solid-OIDC 5.1 | Client ID Document MUST be `application/ld+json` unless content negotiation | `ServedAsJsonLd` | full | |
| Solid-OIDC 5.1 | MUST use the normative JSON-LD `@context` | `UsesNormativeContext`, `appDoc_ok` | full | |
| Solid-OIDC 5.1 | ... so that it is a JSON serialization of an RFC 7591 registration | `ClientIdDocument` | simplified | Record of the members; JSON-LD processing not modelled. |
| Solid-OIDC 5.1 | OP MUST dereference and match Client-supplied parameters | `opMatches` | simplified | Matching read as equal `client_id` and requested scopes included (Observation 18). |
| Solid-OIDC 5.1 | `redirect_uri` MUST be in `redirect_uris` | `opMatches`, `appDoc_ok` | full | |
| Solid-OIDC 5.1.1 | The JSON-LD context (defined, at its URL) | `oidcContextUrl`, `ctxTerms` | full | |
| Solid-OIDC 5.1.1 | Client ID Documents referencing the context MUST use HTTPS | `HttpsClientId` | full | Read as the scheme of `client_id` (Observation 17). |
| Solid-OIDC 5.2 | Non-dereferenceable identifiers MUST be registered (dynamic or static) | `ClientIdAcceptable` | full | |
| Solid-OIDC 6 | Dereferencing the WebID gives the WebID Profile | `Verifier.fetchProfile`, `profileDocument` | parameter | |
| Solid-OIDC 6.1 | Issuer discovery: statements `?webid solid:oidcIssuer ?iss` | `oidcIssuers`, `alice_issuers` | full | |
| Solid-OIDC 6.1 | Profile MUST include one or more issuer statements | `ProfileListsIssuer` | full | |
| Solid-OIDC 6.1.1 | Link-header issuers MAY be sent but MUST be the same as the RDF | `LinkIssuersSame`, `alice_link_same` | simplified | Anchors assumed already resolved. |
| Solid-OIDC 6.1.1 | Client MUST treat the RDF body as canonical, MAY use links | `clientIssuers`, `link_optimisation_sound` | full | |
| Solid-OIDC 7 | The `webid` scope | `webidScope` | full | |
| Solid-OIDC 8 | Given client credentials or a proper Client ID Document, and a valid DPoP proof, the OP MUST return a DPoP-bound ID Token | `ClauseTokenInstantiation`, `refOp`, `refOp_instantiation` | simplified | Combined with the 8.1 claims, so stated for requests with the `webid` scope; "proper" is a parameter. |
| Solid-OIDC 8.1 | Client MUST send a DPoP proof valid per DPoP section 5 | `Crypto.dpopValid` | parameter | |
| Solid-OIDC 8.1 | Claims `webid`, `iss` (valid URL of the OP), `aud` (array incl. `azp` and `solid`), `azp`, `cnf` | `TokenClaimsOk`, `janeToken_claims`, `string_aud_fails` | full | URL validity and thumbprint are parameters. |
| Solid-OIDC 8.1 | Claims `iat`, `exp` | `TokenClaimsOk`, `IdToken.issuedAt`, `IdToken.expiresAt`, `IdToken.validAt`, `refOp_validAt` | full | `iat` is the time of issue and `exp` the time at which the token becomes invalid: a token is valid at `now` when `iat <= now < exp`; the reference OP's token is valid for exactly 3600 seconds. |
| Solid-OIDC 8.1.1 | ID Token validated per OIDC Core 3.1.3.7 | `Verifier.oidcCoreValid` | parameter | |
| Solid-OIDC 8.1.1 | Verifier MUST perform issuer discovery with the `webid` claim | `verifyIdToken`, `verified_issuer_listed` | full | |
| Solid-OIDC 8.1.1 | Verifier MUST use OIDC Discovery for OP keys unless obtained otherwise | `Verifier.oidcCoreValid` | parameter | |
| Solid-OIDC 9.1 | Unauthenticated request to a protected resource: 401 and `WWW-Authenticate` | `ClauseUnauthenticated` | full | |
| Solid-OIDC 9.1 | `WWW-Authenticate` MUST include `as_uri` unless the scheme has another mechanism | `ClauseUnauthenticated` | full | The exempt schemes are a parameter. |
| Solid-OIDC 9.1 | AS SHOULD implement UMA 2.0 | `AsMetadata.uma` | parameter | |
| Solid-OIDC 9.2 | UMA AS: `#IDToken` profile MUST be supported and advertised in `uma_profiles_supported` | `ClauseUmaProfile` | simplified | Support itself is modelled only through advertisement and the exchange clause. |
| Solid-OIDC 9.2 | UMA AS MUST be capable of exchanging a valid ID Token for an access token | `ClauseAsExchanges`, `refExchange_exchanges` | full | |
| Solid-OIDC 9.2 | Note: clients can push claims (upgraded RPT) | - | informative | Note. |
| Solid-OIDC 9.2 | AS MUST perform 9.3 DPoP Validation and 8.1.1 ID Token Validation | `ClauseAsValidates`, `refExchange_validates`, `refExchange_sound` | full | |
| Solid-OIDC 9.3 | A DPoP proof valid per DPoP 4.3 MUST be present | `dpopValidation`, `no_proof_no_token` | parameter | Presence is modelled; validity is `Crypto.dpopValid`. |
| Solid-OIDC 9.3 | Token MUST be validated per DPoP section 6 | `dpopValidation` | simplified | Only the `cnf.jkt` = key thumbprint binding. The "MAY perform additional verification" is not used. |
| Solid-OIDC 10 | Conforming OP MUST include `webid` in `scopes_supported` | `AdvertisesSolidOidc`, `discovery_example` | full | |
| Solid-OIDC 11, 11.1 | Intro; BCP 195 TLS requirements apply | - | omitted | Delegated, no formal content here. |
| Solid-OIDC 11.1 | Tokens and Client/User credentials MUST only be transmitted over TLS | `ClauseTls` | full | Observation 16. |
| Solid-OIDC 11.2 | AS SHOULD assign low-trust policies to anonymous clients; SHOULD expire ephemeral Client IDs | - | omitted | No formal content. Status omitted: a SHOULD, RECOMMENDED or MUST is a requirement. |
| Solid-OIDC 11.3 | Client secrets SHOULD NOT be stored in browser local storage | `ClauseNoLocalSecret` | full | |
| Solid-OIDC 11.4, 12, 13 | Client trust, ID Token reuse, acknowledgments (non-normative) | - | informative | Non-normative sections. |
| Solid-OIDC App. A | Full JSON-LD context (version, protected, prefixes, 15 term definitions) | `ctxVersion`, `ctxProtected`, `oidcNs`, `ctxTerms`, `ctx_terms_facts` | full | |
| Solid-OIDC Conf. | Lower-case key words normative; conformant algorithms | - | informative | No formal content (applied when reading, e.g. 8.1.1 "must"). |
| WebID 1 | (non-normative) Profile MUST be available as `text/turtle`, MAY in other formats | `ClauseTurtle` | full | Same requirement as WebID 2 and 5. |
| WebID 2 | Requesting Agent, Server, Service | `RequestingAgent`, `HttpReq`, `HttpResp` | simplified | A server is a request-to-response function. |
| WebID 2 | WebID: URI with HTTP or HTTPS scheme denoting an Agent | `IsWebId` | simplified | Denotation not modelled (Observation 20). |
| WebID 2 | Hash WebIDs: the URI without fragment denotes the Profile Document | `hashProfileDoc`, `bob_profile_doc` | full | |
| WebID 2 | Fragmentless WebIDs: HTTP request MUST return 303 with Location to the Profile | `Clause303`, `host_303` | full | |
| WebID 2 | WebID Profile: RDF document uniquely describing the Agent | `Graph` | simplified | "uniquely describes" has no formal content here. |
| WebID 2 | Server MUST provide a `text/turtle` representation | `ClauseTurtle`, `host_turtle`, `bob_host_serves` | full | |
| WebID 2 | MAY be available in RDFa, RDF/XML on request | - | informative | A pure permission (MAY). |
| WebID 2.1 | Namespace `foaf` | `foafNs` | full | |
| WebID 3 | WebID URI must dereference to a document the user controls | `ClauseControls` | parameter | "controls" is a parameter (Observation 21). |
| WebID 3 | Note: 303 vs hash URIs | - | informative | Note. |
| WebID 4 | Overview (non-normative) | - | informative | Non-normative overview. |
| WebID 5 | Servers MUST at least provide Turtle; other formats allowed if parseable | `ClauseTurtle` | full | Second half: no formal content. |
| WebID 5.1 | Vocabulary URI definitions should be found by dereferencing | - | informative | No formal content. |
| WebID 5.1.1 | Personal information properties `foaf:name`, `foaf:knows`, `foaf:img` (SHOULD) | `personalInfoProps`, `example1_props` | full | Section marked non-normative but uses SHOULD. |
| WebID 5.2 | Turtle profiles should be served as `text/turtle` (non-normative) | `ClauseTurtle` | full | |
| WebID 5.3 | Plain-HTML profiles SHOULD link `rel=alternate` to a machine-readable format | `ClauseAlternate` | simplified | Only `text/turtle` alternates recognised. |
| WebID 5.4, 5.5 | Privacy, security considerations (non-normative) | `example6_alice_mismatch` | informative | Example checked (Observation 22). |
| WebID 6 | Fetch the profile unless a valid cached copy exists; result is a queryable graph | `fetchProfile` | full | Cache and its validity are parameters of `RequestingAgent`. |
| WebID 6 | Requesting agent MUST parse Turtle, MAY parse RDF/XML and RDFa | `ClauseParsesTurtle`, `RequestingAgent.parse` | parameter | Parsers are parameters. |
| WebID 6 | Note: prefer `text/turtle` by q-value; example Accept header | `prefersTurtle`, `accept_example` | full | |
| WebID 6 | Cache-control headers for freshness | - | informative | The text says the agent "can use" HTTP cache control headers: a permission. |

## Validation

- ACP ontology: `ontology_counts` (8 classes, 21 properties, 6 individuals, counted from the Turtle file), `ontology_integrity`, `always_satisfied_individuals`, `untyped_properties`.
- ACP 1.4 (context, authorization and grant graph): `ex14_grant` ("The access mode acl:Read is granted to Bob"), `ex14_grant_graph_context`, `ex14_carol`.
- ACP 3.2.1 / 4.5.1 extension attribute `ex:tag`: `ex321_context`, `ex451_tagged`, `ex451_no_algorithm`.
- ACP 4.1.1 and the inverse property: `ex411_acr`, `inverse_link_counts`.
- ACP 4.3.1: `ex431_intended` (prose outcome), `ex431_literal` (literal 6.4 grants nothing).
- ACP 4.4.1: `ex441_alice`, `ex441_owner`, `ex441_other`, `ex441_issuer_needed`, `ex441_clientC` ("anyone using client C will have Read access"), `ex441_clientD`.
- ACP 6.2.1: `ex621` (X: Policies E, F; members Y and Z: Policy G).
- ACP 6.3.1: `ex631` (the three cases of the prose), `ex631_as_written`.
- ACP 6.4.1: `ex641` (all four bullets, eight Matcher assignments).
- ACP 6.5.1: `ex651` (agent, creator, wrong client, Family Member VC).
- ACP 4.4 individuals and pseudocode: `publicAgent_matches_all`, `authenticatedAgent`, `pseudocode_https_constant`, `pseudocode_agrees_651` (six Contexts).
- ACP 7 reference server: `srv_get_x`, `srv_write_x`, `srv_options_acr`; general proofs `ref_authorizesPerGrant`, `ref_linksAcl`, `ref_acrTypeLink`, `ref_optionsGrantLinks`, `ref_optionsAttributeLinks`, `ref_success_iff`.
- Solid-OIDC: `appDoc_ok` (5.1 example Client ID Document), `ctx_terms_facts`, `example_member_not_in_context` (Appendix A), `alice_issuers`, `alice_link_same` (6.1, 6.1.1 examples), `janeToken_claims`, `string_aud_fails` (8.1 example token), `discovery_example` (10), `refOp_instantiation`, `refExchange_validates`, `refExchange_exchanges`, `refExchange_sound`.
- WebID: `bob_profile_doc` (WebID 3 example), `example1_props` (Example 1), `bob_host_serves`, `host_turtle`, `host_303`, `example6_alice_mismatch` (Examples 5, 6), `accept_example` (WebID 6 Note).
- Across documents: `token_context_issuer_authoritative`, `jane_exchanged`, `jane_reads`, `no_proof_no_token`.
- No official test suite was used.

## Stated claims not proved

- Solid-OIDC 6.1: issuer discovery "prevents a malicious OpenID Provider from issuing otherwise valid ID Tokens for arbitrary WebIDs". Only the bookkeeping part is proved (`verified_issuer_listed`, `refExchange_sound`: an accepted token's issuer is listed in the WebID's profile); the security of signatures, TLS and profile hosting is assumed through parameters.
- Solid-OIDC 8.1: the DPoP proof "is used to bind the OIDC ID Token to a public key"; modelled as the `cnf.jkt` equality, with the thumbprint a parameter.
- WebID 4: the profile contains "a Concise Bounded Description ... that distinguishes the referent of that WebID from all other things in the world" (no formal content here).
- WebID 5.5: HTTPS, DNSSEC/DANE remove "all the simple man-in-the-middle attacks" (non-normative security claim).
- ACP states no theorems; its claim that member control is transitive (4.1.1, 6.2.1) is proved (`effectivePolicies_iff`, `ex621`).

## Observations

1. "A Policy MUST be satisfied if and only if: it references at least one Matcher via an acp:allOf or acp:anyOf property; and, all of its acp:allOf Matchers are satisfied; and, at least one of its acp:anyOf Matchers is satisfied; and, none of its acp:noneOf Matchers are satisfied." (ACP 6.4; repeated in the ontology comment of `acp:Policy`). Read literally, a Policy with no `acp:anyOf` Matcher is never satisfied, which makes the first bullet redundant and contradicts 4.3.1 ("Policy A will allow acl:Read for instances of resource access satisfying both Matcher B and Matcher C", a Policy with only `acp:allOf`) and the pseudocode comment ("the policy is satisfied if it has an 'all of' condition and no 'any of' condition"). Choice: both readings (`PolicyReading`); the literal one is the default; `literal_needs_anyOf`, `ex431_literal`, `ex431_intended`. Possible defect in normative text.
2. "return policy.allOfMatchers.size !== 0 && policy.anyOfMatchers === 0" (ACP 6.4.2): compares a Set with the number 0, always false, so the pseudocode as written agrees with the literal text of Observation 1 and not with its own comment. Choice: both versions (`isSatisfiedPolicyPC`, `pseudocode_asWritten_eq_literal`, `pseudocode_fixed_eq_intended`). Narrow (pseudocode, non-normative).
3. `const publicAgent = "https://www.w3.org/ns/solid/acp#PublicAgent"` and the other five constants (ACP 6.5.2) use `https`, while the namespace of ACP 1.2 and the ontology is `http://www.w3.org/ns/solid/acp#`. As written, a Matcher using `acp:PublicAgent` is not matched by the pseudocode. Choice: normative model uses the namespace; pseudocode kept with both constant sets (`pseudocode_https_constant`). Narrow (pseudocode).
4. "acp:anyOf [ acp:client acp:PublicClient ; ] , acp:noneOf [ ... ]" and "acp:client:PublicClient ;" (ACP 4.4.1, last example) are not valid Turtle. Choice: read as `;` and `acp:client acp:PublicClient` (`authG441`). Narrow (example).
5. "acp:anyOf ex:matcherD, matcherE ;" (ACP 6.4.1) uses an unprefixed name, and the prose "Depending on the satisfaction of Matchers B, C, D, E and F" omits G, which the bullets use. Choice: `ex:matcherE`, G included (`ex641`). Narrow (example).
6. "All Access Controls controlling member resources access via the acp:memberAccessControl property MUST be included in the set of Access Controls linked as acp:accessControl in the effective authorization graph of a resource." (ontology comment on `acp:AccessControl`) can be read as making a container's own member Access Controls apply to the container, against 6.2.1 "The member Access Controls are not taken into account at this level." Choice: only ancestors' member Access Controls (`effectiveAcr`). Narrow (ontology file).
7. The 6.3.1 example Policies (`ex:policyB acp:allow acl:Read, acl:Write .`, `ex:policyC acp:deny acl:Write .`) have no Matchers, so by 6.4 neither can ever be satisfied; the prose is hypothetical. Choice: Matchers added for the check (`ex631`), the as-written case checked separately (`ex631_as_written`). Narrow (example).
8. "Defined instances of the Always Satisfied Restriction class are used in Matcher restrictions to indicate that the restriction is always satisfied." (ACP 4.4): neither 6.5 nor the pseudocode says how such a value is evaluated or for which attributes. Choice: any value typed `acp:AlwaysSatisfiedRestriction` (in the ontology or the authorization graph) matches for any attribute. Narrow (ambiguity).
9. Eleven of the 21 ontology properties (`acp:memberAccessControl`, the eight attributes, `acp:context`, `acp:grant`) have no `a rdf:Property`, unlike the others (`untyped_properties`). Choice: recorded as data. Narrow (ontology file).
10. ACP 1.4: the context graph has `ex:clientApplicationY` and `ex:identityProviderZ`, the grant graph's `acp:context` repeats them as `ex:ClientApplicationY` and `ex:IdentityProviderZ`, which under IRI equality are different IRIs. Choice: the grant graph carries the Context it was computed from (`ex14_grant_graph_context`). Narrow (example).
11. "at least one value of each defined attribute matches the Context" (ACP 6.5): the pseudocode handles only agent, client, issuer and vc and treats the Context's agent, client and issuer as single values, while 3.1.1 shows a Context with two clients and 3.1 defines target, mode, creator and owner as attributes too. Choice: multi-valued Contexts; the other four attributes in a Matcher match by IRI / literal term equality as 6.5's second sentence says. Narrow (ambiguity).
12. "conforming resource servers MUST include a Link header with the rel value of acl and controlled resources' ACRs as the link target" (ACP 7.1): most example ACRs are blank nodes (1.4, 4.2.1, 4.3.1, 6.3.1), which cannot be a link target. Choice: link targets are terms; the server check uses an IRI-named ACR. Narrow (ambiguity).
13. "An ACP engine MUST grant exactly those Access Modes allowed by Effective Policies." (ACP 6.1) says nothing of denial, which 6.3 makes decisive. Choice: 6.1 read through 6.3. Narrow (ambiguity).
14. "acp:vc ... define a set of types of Verifiable Credentials ... A VC type present in the Context MUST be a valid VC presented" (ACP 4.4) mixes a type and a credential. Choice: a parameter predicate on the VC-type values of a Context (`ContextVcsValid`). Narrow (ambiguity).
15. ACP's status section calls the 0.9.0 version published under /TR/2022/ "an Editor's Draft". Choice: the saved version translated as is. None.
16. Solid-OIDC 11 begins "This section is non-normative", yet 11.1 to 11.3 use MUST and SHOULD and 11.4 carries its own non-normative mark. Choice: 11.1 to 11.3 translated as normative. Narrow (ambiguity).
17. "Client ID Documents that reference this JSON-LD context MUST use the HTTPS scheme." (Solid-OIDC 5.1.1): a document has no scheme. Choice: the `client_id` URI must be `https` (`HttpsClientId`). Narrow (ambiguity).
18. "the OP MUST dereference the Client ID Document and match any Client-supplied parameters with the values in the Client ID Document" (Solid-OIDC 5.1): "match" is undefined per parameter. Choice: equal `client_id`, requested scopes among the document's scopes, `redirect_uri` among `redirect_uris` (`opMatches`); `SelfIdentifying` (client_id equals the dereferenced URI) is stated separately. Narrow (ambiguity).
19. The 5.1 example Client ID Document uses `post_logout_redirect_uris`, which the `@protected` context of Appendix A does not define, so a JSON-LD processor drops it (`example_member_not_in_context`). Choice: kept as a record field. Narrow (example, context file).
20. "A WebID is an HTTP URI" (WebID 1, title of 3) against "A WebID is a URI with an HTTP or HTTPS scheme" (WebID 2, and Solid-OIDC 2). Choice: the definition of WebID 2. Narrow (ambiguity).
21. "The WebID HTTP URI must be one that dereferences to a document the user controls." (WebID 3) is lower case in a document whose other requirements use RFC 2119 capitals and that defines no key-word convention. Choice: translated as a requirement with `controls` a parameter. Narrow (ambiguity).
22. WebID 5.4 Example 6 lists `acl:agent <http://example.edu/p/Alice#Msc>`, while Examples 1 and 5 identify Alice as `https://example.edu/p/Alice#MSc`; under IRI equality the rule does not grant Alice access (`example6_alice_mismatch`). Example 6 also begins `<#FriendsOnly> ;`, which is not valid Turtle. Narrow (example).
23. Solid-OIDC 8 requires the OP to "return A DPoP-bound OIDC ID Token" given client credentials and a valid DPoP proof, without mentioning user authentication or consent; the 8.1 claims are required only "With the webid scope". Choice: the clause is stated for requests with the `webid` scope (`ClauseTokenInstantiation`). Narrow (ambiguity).
