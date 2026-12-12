import Owl2Verify.SemWeb.Full.ActivityStreams.Context
/-!
# The normative context against the vocabulary, and the context examples of Core 2.1 and 5

Expected values: the term tables of the Vocabulary and the context file; the expansions stated
in Core 5.1 ("The property name term expands to http://example.org/term and the value ex:Foo
expands to http://example.org/Foo") and Core 5.2 ("the bar property will be mapped to the "blank
node" _:bar").
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- The context has 148 entries besides `@vocab`, which is `_:`. -/
theorem normative_size : normativeTerms.length = 148 ∧ normative.vocab = some "_:" := by decide +kernel

/-- Every type of the vocabulary is a context term expanding to its URI. -/
theorem ctx_covers_types :
    allCls.all (fun c => expandIri normative true c.key == (clsInfo c).uri) = true := by decide +kernel

/-- Every property of the vocabulary is a context term expanding to its URI (`id`, `type` to the
keywords `@id`, `@type`). -/
theorem ctx_covers_terms :
    allTerms.all (fun t => expandIri normative true t.key == (termInfo t).uri) = true := by decide +kernel

/-- The coercion the "Range" row calls for: `@id` when the range admits a vocabulary type (or the
ordered list), or is `xsd:anyURI` only; the XSD datatype for date-time, integer, float and
duration ranges; none otherwise. -/
def expectedCoerce (t : Term) : Option String :=
  let r := (termInfo t).range
  if r.any (fun i => match i with | .cls _ | .orderedList _ => true | _ => false) then some "@id"
  else if r.all (· == .anyURI) then some "@id"
  else if r.contains .dateTime then some "xsd:dateTime"
  else if r.contains .nonNegInt then some "xsd:nonNegativeInteger"
  else if r.any (fun i => match i with | .float _ _ => true | _ => false) then some "xsd:float"
  else if r.contains .duration then some "xsd:duration"
  else none

/-- The coercion of the context term. -/
def ctxCoerce (t : Term) : Option String := (normative.lookup t.key).bind (·.coerce)

/-- The context's coercions agree with the ranges for every property except `closed`, whose range
is "Object | Link | xsd:dateTime | xsd:boolean" while the context coerces it to `xsd:dateTime`
(so a string value is never read as a reference); `id` and `type` are keyword aliases. -/
theorem coercion_vs_range :
    allTerms.filter (fun t => t != .id && t != .type && expectedCoerce t != ctxCoerce t) = [.closed] ∧
      ctxCoerce .closed = some "xsd:dateTime" := by decide +kernel

/-- Core 4.6 / 4.7: `orderedItems` maps to `as:items` as a list; the `...Map` terms map to the
same IRIs as `name`, `summary`, `content` with a language container. -/
theorem ctx_special_terms :
    normative.lookup "orderedItems" = some { iri := "as:items", coerce := some "@id", container := some "@list" } ∧
    normative.lookup "nameMap" = some { iri := "as:name", container := some "@language" } ∧
    normative.lookup "summaryMap" = some { iri := "as:summary", container := some "@language" } ∧
    normative.lookup "contentMap" = some { iri := "as:content", container := some "@language" } ∧
    normative.lookup "items" = some { iri := "as:items", coerce := some "@id" } := by decide +kernel

/-- The context terms that are neither vocabulary types nor vocabulary properties: the four
prefixes, the three map forms and `orderedItems`, the four relationship values the Vocabulary
changelog says were removed ("Removed the four normative relationship values"), and terms of
other specifications (`inbox` maps to `ldp:inbox`, the others into the AS namespace). -/
theorem ctx_extra_terms :
    (normativeTerms.map (·.1)).filter (fun k => (Cls.ofName k).isNone && (Term.ofName k).isNone) =
      ["xsd", "as", "ldp", "vcard", "IsFollowing", "IsFollowedBy", "IsContact", "IsMember",
       "orderedItems", "contentMap", "nameMap", "summaryMap", "inbox", "outbox", "following",
       "followers", "streams", "preferredUsername", "endpoints", "uploadMedia", "proxyUrl", "liked",
       "oauthAuthorizationEndpoint", "oauthTokenEndpoint", "provideClientKey", "signClientKey",
       "sharedInbox", "Public", "source", "likes", "shares", "alsoKnownAs"] := by decide +kernel

/-! ## Core 2.1 and 5: context examples -/

/-- Core Example 2 (`@context` object with `@vocab` and a prefix). -/
def ctxEx2 : Json :=
  .obj [("@context", .obj [("@vocab", .str "https://www.w3.org/ns/activitystreams"),
      ("ext", .str "https://canine-extension.example/terms/"), ("@language", .str "en")]),
    ("summary", .str "A note"), ("type", .str "Note"), ("content", .str "My dog has fleas."),
    ("ext:nose", .num ⟨0, 0⟩), ("ext:smell", .str "terrible")]

/-- The errata's Example 2: `"@vocab": "https://www.w3.org/ns/activitystreams#"`. -/
def ctxEx2Errata : Json :=
  .obj [("@context", .obj [("@vocab", .str "https://www.w3.org/ns/activitystreams#"),
      ("ext", .str "https://canine-extension.example/terms/"), ("@language", .str "en")]),
    ("summary", .str "A note"), ("type", .str "Note")]

/-- Example 2: the normative terms still apply (Core 2.1), `ext:` keys expand with the prefix,
the default language is `en`; an undefined term expands with the published `@vocab` to an IRI
without `#` (the errata's correction adds it). -/
theorem ex2_context :
    let c := activeContext noRemote ctxEx2
    expandIri c true "summary" = "https://www.w3.org/ns/activitystreams#summary" ∧
    expandIri c true "ext:nose" = "https://canine-extension.example/terms/nose" ∧
    c.lang = some "en" ∧
    expandIri c true "foo" = "https://www.w3.org/ns/activitystreamsfoo" ∧
    expandIri (activeContext noRemote ctxEx2Errata) true "foo" =
      "https://www.w3.org/ns/activitystreams#foo" ∧
    includesNormative ctxEx2 = false ∧ overridesNormative false ctxEx2 = false ∧
    overridesNormative true ctxEx2 = true := by decide +kernel

/-- Core Example 3: an array with the normative reference and an alias `css`. -/
def ctxEx3 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams",
      .obj [("css", .str "http://www.w3.org/ns/oa#styledBy")]]),
    ("summary", .str "A note"), ("type", .str "Note")]

theorem ex3_context :
    expandIri (activeContext noRemote ctxEx3) true "css" = "http://www.w3.org/ns/oa#styledBy" ∧
      includesNormative ctxEx3 = true ∧ overridesNormative false ctxEx3 = false := by decide +kernel

/-- Core Example 29 as published (`"@type": "id"`) and as corrected by the errata (`"@type": "@id"`). -/
def ctxEx29 (ty : String) : Json :=
  .obj [("@context", .obj [("ex", .str "http://example.org/"),
      ("term", .obj [("@type", .str ty), ("@id", .str "ex:term")])]), ("term", .str "ex:Foo")]

/-- Core 5.1: "The property name term expands to http://example.org/term and the value ex:Foo
expands to http://example.org/Foo". The value is expanded as an IRI only when the term is coerced
to `@id`, which the published example does not do (it writes `id`). -/
theorem ex29_expansion :
    let c := activeContext noRemote (ctxEx29 "@id")
    expandIri c true "term" = "http://example.org/term" ∧
    expandIri c false "ex:Foo" = "http://example.org/Foo" ∧
    ((c.lookup "term").bind (·.coerce)) = some "@id" ∧
    (((activeContext noRemote (ctxEx29 "id")).lookup "term").bind (·.coerce)) = some "id" := by
  decide +kernel

/-- Core 5.2: with the normative context, the undefined `bar` "will be mapped to the "blank node"
_:bar", while `foo` defined in the local context maps to `http://example.org/foo`. -/
theorem ex30_expansion :
    let c := activeContext noRemote (.obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams",
      .obj [("foo", .str "http://example.org/foo")]])])
    expandIri c true "bar" = "_:bar" ∧ expandIri c true "foo" = "http://example.org/foo" ∧
      expandIri normative true "foo" = "_:foo" := by decide +kernel

/-- A document that redefines a normative term overrides the normative context (Core 2.1 MUST
NOT); restating the same definition does not. -/
theorem override_detection :
    overridesNormative false (.obj [("@context", .arr [.str nsHttps, .obj [("name", .str "http://schema.org/name")]])]) = true ∧
    overridesNormative false (.obj [("@context", .arr [.str nsHttps, .obj [("name", .str "as:name")]])]) = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ActivityStreams
