import Owl2Verify.SemWeb.Full.RoCrate.Model
/-!
  Owl2Verify.SemWeb.Full.RoCrate.RulesCore

  The requirements of the sections "RO-Crate Structure", "RO-Crate Metadata" and "Root Data
  Entity", one Boolean check per requirement, in document order. Each check is `Env → Doc →
  Bool` (or reads only the document); the requirement level is recorded in the table
  `Conformance.lean` builds from these checks.

  Requirements about things outside the JSON document (valid HTML 5, "useful to users", HTTP
  behaviour of identifiers) are parameters or omitted; see the coverage file.
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## Generic helpers -/

/-- Every element satisfies `p` (Boolean, structural, for kernel evaluation). -/
def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allB p xs

/-- Some element satisfies `p`. -/
def anyB {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || anyB p xs

/-- Breadth-first closure of a set of identifiers under `step` (fuel bounds the number of
rounds; with fuel = number of entities + 1 every reachable entity is found, modelling note). -/
def closure (step : Str → List Str) : Nat → List Str → List Str → List Str
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, frontier =>
    let next := dedupL ((frontier.flatMap step).filter fun i => !memL i seen)
    closure step n (seen ++ next) next

/-- Identifiers reachable from `start` along the references of the properties `keys` (all
properties when `keys = none`). -/
def reachableIds (d : Doc) (keys : Option (List Str)) (start : List Str) : List Str :=
  let step : Str → List Str := fun i =>
    match d.byId i with
    | some e => match keys with
      | some ks => ks.flatMap e.refs
      | none => e.allRefs
    | none => []
  closure step (d.graph.length + 1) start start

/-- The Root Data Entity's `@id` as a list (empty when there is none). -/
def rootIds (d : Doc) : List Str := (rootId d).toList

/-- Data entities of the document. -/
def dataEntities (env : Env) (d : Doc) : List Entity := d.graph.filter (isDataEntity env)

/-- Contextual entities: entities that are not Data Entities (the Metadata Descriptor is one:
"the RO-Crate Metadata Descriptor ... is considered a Contextual Entity"). -/
def contextualEntities (env : Env) (d : Doc) : List Entity :=
  d.graph.filter fun e => !isDataEntity env e

/-- A JSON value is a value object (`@value` with optional `@language`/`@type`). -/
def isValueObject (j : Json) : Bool :=
  match j with
  | .obj kvs => (lookupL (cs! "@value") kvs).isSome &&
      allB (fun (k, _) => memL k [cs! "@value", cs! "@language", cs! "@type"]) kvs
  | _ => false

/-- A property value element allowed in flattened compacted RO-Crate JSON-LD: a scalar, an
entity reference, or a value object. -/
def flatValueOk (j : Json) : Bool :=
  match j with
  | .obj _ => j.refId?.isSome || isValueObject j
  | .arr _ => false
  | _ => true

/-! ## RO-Crate Structure -/

/-- "The RO-Crate Metadata Document MUST be a document which is valid JSON-LD 1.0 in flattened
and compacted form." JSON-LD validity is another specification; this is the shape the
appendix "RO-Crate JSON-LD" describes (simplified): only `@context` and `@graph` at the top,
every element of `@graph` an object with a string `@id`, and every property value a scalar,
an `{"@id"}` reference or a value object (no nested entities, no nested arrays). -/
def flatCompactShape (d : Doc) : Bool :=
  d.extra.isEmpty && d.graphOnlyObjects &&
    allB (fun (e : Entity) => e.id?.isSome &&
      allB (fun (k, j) => k == cs! "@id" || k == cs! "@type" || allB flatValueOk j.asList) e)
      d.graph

/-- "The RO-Crate JSON-LD MUST use the RO-Crate JSON-LD Context
https://w3id.org/ro/crate/1.2/context by reference" (the `@context: []` array form of
"Extending RO-Crate" is accepted when it contains the reference). -/
def contextByReference (d : Doc) : Bool :=
  match d.context with
  | .str u => u == roContextUri
  | .arr xs => anyB (fun j => j.getStr? == some roContextUri) xs
  | _ => false

/-- The weaker reading of the appendix: "The RO-Crate JSON-LD Context may either be set by
reference ... or by value (merging the two documents)" (an embedded object context is
accepted; whether it merges the RO-Crate context is not checked). -/
def contextByRefOrValue (d : Doc) : Bool :=
  contextByReference d || d.context.isObj ||
    (match d.context with | .arr xs => anyB Json.isObj xs | _ => false)

/-- "The graph MUST describe: 1. The RO-Crate Metadata Descriptor 2. The Root Data Entity". -/
def graphDescribesCore (d : Doc) : Bool := (findDescriptor d).isSome && (findRoot d).isSome

/-- "Any referenced contextual entities SHOULD also be described in the RO-Crate Metadata
Document with the same identifier." Read over every reference except the descriptor's
`conformsTo` ("an implicit contextual entity for the RO-Crate specification"). -/
def referencedDescribed (d : Doc) : Bool :=
  allB (fun e =>
    allB (fun (k, j) =>
      if isDescriptor e && k == cs! "conformsTo" then true
      else if k == cs! "@id" || k == cs! "@type" then true
      else allB (fun r => memL r d.ids) (j.asList.filterMap Json.refId?)) e) d.graph

/-- "any contextual entity in the RO-Crate Metadata Document SHOULD be linked to from at least
one of the other entities using the same identifier" (the descriptor excepted: nothing links
to it). -/
def contextualLinked (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => isDescriptor e ||
    anyB (fun (o : Entity) => o.id? != e.id? && memL e.idOr o.allRefs) d.graph) (contextualEntities env d)

/-- "When processing an Attached RO-Crate Package the RO-Crate Metadata Document MUST be present
in the RO-Crate Root and it MUST be named ro-crate-metadata.json." -/
def attachedMetadataFile (env : Env) (_ : Doc) : Bool :=
  match env.mode with
  | .attached t => memL metadataFileName t
  | _ => true

/-- "The @id of the Root Data Entity in an Attached RO-Crate Package MUST be either ./ or be a
URI". "a URI" is read as an absolute URI. -/
def attachedRootId (env : Env) (d : Doc) : Bool :=
  match env.mode with
  | .attached _ => match rootId d with
    | some i => i == dotSlash || env.uri.classify i == .absolute
    | none => false
  | _ => true

/-- "If present, the RO-Crate Website MUST be a file named ro-crate-preview.html in the root
directory" (the location part; the file tree cannot tell which other files belong to the
website, so "which MUST be in ro-crate-preview_files/" is not checked). -/
def websiteLocation (env : Env) (_ : Doc) : Bool :=
  match env.mode with
  | .attached t => !anyB (fun p => isSuffixL (cs! "/ro-crate-preview.html") p) t
  | _ => true

/-- A reference names a part of the RO-Crate Website. -/
def isWebsitePath (i : Str) : Bool := i == previewFileName || isPrefixL previewDirName i

/-- "The ro-crate-preview.html file and the ro-crate-preview_files/ directory and any contents
SHOULD NOT be included in the hasPart property of the Root Dataset or any other Dataset". -/
def previewNotInHasPart (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "Dataset") || !anyB isWebsitePath (e.refs (cs! "hasPart")))
    d.graph

/-- "Any data entities in a Detached RO-Crate Package Package MUST be Web-based Data Entities."
The Root Data Entity is excepted, since the same section allows its `@id` to be `./`
(Observation 3). -/
def detachedWebOnly (env : Env) (d : Doc) : Bool :=
  match env.mode with
  | .detached _ => allB (fun (e : Entity) => memL e.idOr (rootIds d) || isWebDataEntity env e)
      (dataEntities env d)
  | _ => true

/-- "In a Detached RO-Crate Package the root data entity SHOULD have an @id which is an
absolute URL if it is available online." (Availability online is not known; read as
"SHOULD be absolute".) -/
def detachedRootAbsolute (env : Env) (d : Doc) : Bool :=
  match env.mode with
  | .detached _ => match rootId d with
    | some i => env.uri.classify i == .absolute
    | none => false
  | _ => true

/-- "If stored in a file, known as a Detached RO-Crate Metadata File, the filename SHOULD be
${prefix}-ro-crate-metadata.json rather than ro-crate-metadata.json". -/
def detachedFileName (env : Env) (_ : Doc) : Bool :=
  match env.mode with
  | .detached (some n) => n != metadataFileName && isDetachedMetadataFileName env.fsSafe n
  | _ => true

/-- "Attached RO-Crates Packages SHOULD be self-describing and self-contained." Read as: every
reference resolves to an entity described in the document. -/
def selfContained (d : Doc) : Bool := referencedDescribed d

/-! ## RO-Crate Metadata: common principles for RO-Crate entities -/

/-- "1. The entity MUST have an @id". -/
def allHaveId (d : Doc) : Bool := allB (fun (e : Entity) => e.id?.isSome) d.graph

/-- "2. The entity MUST have a @type, which MAY be an array." (a string or a non-empty array of
strings) -/
def allHaveType (d : Doc) : Bool :=
  allB (fun (e : Entity) => match lookupL (cs! "@type") e with
    | some (.str _) => true
    | some (.arr xs) => !xs.isEmpty && allB Json.isStr xs
    | _ => false) d.graph

/-- "3. The @type SHOULD include at least one Schema.org type that accurately describes the
entity." (accuracy is not checkable; at least one Schema.org type) -/
def typeIncludesSchema (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => anyB env.isSchemaType e.types) d.graph

/-- "5. The properties used on the entity SHOULD be applicable to the @type (or superclass)
according to their definitions."  Every property of an entity is applicable to at least one of
its types; the domain relation (with superclasses) is the parameter `Env.propertyApplicable`. -/
def propertiesApplicable (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) =>
    allB (fun k => anyB (fun t => env.propertyApplicable k t) e.types) e.propKeys) d.graph

/-- "4. The entity SHOULD have a human-readable name, in particular if its @id does not go to a
human-readable Web page." (read strictly: every entity) -/
def allNamed (d : Doc) : Bool := allB (fun (e : Entity) => e.has (cs! "name")) d.graph

/-- Properties whose values are URL strings by Schema.org's range (`URL`, `Text`), excluded
from the heuristic of `refsUseIdForm`. -/
def urlValuedProps : List Str :=
  [cs! "url", cs! "identifier", cs! "sameAs", cs! "contentUrl", cs! "cite-as"]

/-- "6. Property references to other entities ... MUST use the { "@id": "..."} object form."
Whether a string is meant as a reference is not decidable; heuristic (simplified): a string
value equal to the `@id` of another entity of the graph, outside the URL-valued properties,
is a reference written as a string. -/
def refsUseIdForm (d : Doc) : Bool :=
  allB (fun (e : Entity) =>
    allB (fun (k, j) =>
      k == cs! "@id" || k == cs! "@type" || memL k urlValuedProps ||
        allB (fun v => match v with
          | .str s => s == e.idOr || !memL s d.ids
          | _ => true) j.asList) e) d.graph

/-- "7. The entity SHOULD be ultimately referenceable from the root data entity (possibly
through another reachable data entity or contextual entity)." (The descriptor references the
root and is excepted.) -/
def reachableFromRoot (d : Doc) : Bool :=
  let r := reachableIds d none (rootIds d)
  allB (fun (e : Entity) => isDescriptor e || memL e.idOr r) d.graph

/-- "any nested entities in RO-Crate JSON-LD MUST be described as separate contextual entities
in the flat @graph list." -/
def noNestedEntities (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun (k, j) =>
    k == cs! "@id" || k == cs! "@type" || allB flatValueOk j.asList) e) d.graph

/-! ## Recommended Identifiers -/

/-- The identifier starts with one of the prefixes. -/
def startsWithAny (i : Str) (ps : List Str) : Bool := anyB (fun p => isPrefixL p i) ps

/-- "For a Root Data Entity, an identifier which is RECOMMENDED to be a https://doi.org/ URI."
Read on the `@id` or an `identifier` value. -/
def rootDoi (d : Doc) : Bool :=
  match findRoot d with
  | some r => isPrefixL (cs! "https://doi.org/") r.idOr ||
      anyB (fun j => match j with
        | .str s => isPrefixL (cs! "https://doi.org/") s
        | _ => match j.refId? with
          | some s => isPrefixL (cs! "https://doi.org/") s | none => false) (r.vals (cs! "identifier"))
  | none => false

/-- "For a Person ...: ORCID identifiers"; "For Organizations including funders, Research
Organization Registry URIs"; "For entities of type Place, a geonames URL"; "For file formats,
a Pronom URL". -/
def recommendedIdentifiers (d : Doc) : Bool :=
  allB (fun e =>
    (!e.hasType (cs! "Person") || isPrefixL (cs! "https://orcid.org/") e.idOr) &&
    (!e.hasType (cs! "Organization") || isPrefixL (cs! "https://ror.org/") e.idOr) &&
    (!e.hasType (cs! "Place") ||
      startsWithAny e.idOr [cs! "http://sws.geonames.org/", cs! "https://sws.geonames.org/"]) &&
    allB (fun f => isPrefixL (cs! "https://www.nationalarchives.gov.uk/PRONOM/") f)
      (e.refs (cs! "encodingFormat"))) d.graph

/-- "In the absence of the above, RO-Crates SHOULD contain stable persistent URIs to identify
all entities wherever possible." Read as: every entity other than the descriptor and the
`./` root has an absolute URI. -/
def persistentUris (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => isDescriptor e || e.idOr == dotSlash ||
    env.uri.classify e.idOr == .absolute) d.graph

/-! ## Root Data Entity -/

/-- "The RO-Crate Metadata Document MUST contain a self-describing RO-Crate Metadata Descriptor
with the @id value ro-crate-metadata.json (or ro-crate-metadata.jsonld in legacy crates ...)
and @type CreativeWork." (`@type` read as: includes CreativeWork) -/
def descriptorPresent (d : Doc) : Bool :=
  match findDescriptor d with
  | some m => m.hasType (cs! "CreativeWork")
  | none => false

/-- "This descriptor MUST have an about property referencing the Root Data Entity's @id."
(the reference must name an entity of the graph) -/
def descriptorAbout (d : Doc) : Bool :=
  match findDescriptor d with
  | some m => match (m.refs (cs! "about")).head? with
    | some r => (d.byId r).isSome
    | none => false
  | none => false

/-- "Even in Detached RO-Crate Packages ... the identifier ro-crate-metadata.json MUST be used
within the RO-Crate JSON-LD" (changelog 1.2.0: "the RO-Crate Metadata Descriptor MUST have @id
of ro-crate-metadata.json"). -/
def descriptorIdExact (d : Doc) : Bool := (d.byId metadataFileName).isSome

/-- "The conformsTo of the RO-Crate Metadata Descriptor SHOULD have a single value which is a
versioned permalink URI of the RO-Crate specification ... The URI SHOULD start with
https://w3id.org/ro/crate/." -/
def descriptorConformsTo (d : Doc) : Bool :=
  match findDescriptor d with
  | some m => match lookupL (cs! "conformsTo") m with
    | some j => match j.refId? with
      | some u => isVersionedSpecUri u
      | none => false
    | none => false
  | none => false

/-- "@type: MUST be Dataset or an array that contains Dataset". -/
def rootTypeDataset (d : Doc) : Bool :=
  match findRoot d with
  | some r => r.hasType (cs! "Dataset")
  | none => false

/-- "The Root Data Entity MUST have all of the properties listed below": `@type`, `@id`,
`name`, `description`, `datePublished`, `license`. -/
def rootRequiredProps (d : Doc) : Bool :=
  match findRoot d with
  | some r => allB r.has [cs! "@type", cs! "@id", cs! "name", cs! "description",
      cs! "datePublished", cs! "license"]
  | none => false

/-- "datePublished: MUST be a single string value in ISO 8601 date format". -/
def rootDatePublished (d : Doc) : Bool :=
  match findRoot d with
  | some r => match r.str? (cs! "datePublished") with
    | some s => iso8601Date s
    | none => false
  | none => false

/-- "SHOULD be specified to at least the precision of a day". -/
def rootDateDay (d : Doc) : Bool :=
  match findRoot d with
  | some r => match r.str? (cs! "datePublished") with
    | some s => iso8601DayPrecision s
    | none => false
  | none => false

/-- "@id: SHOULD be the string ./ or an absolute URI" (also "Root Data Entity identifier"). -/
def rootIdShould (env : Env) (d : Doc) : Bool :=
  match rootId d with
  | some i => i == dotSlash || env.uri.classify i == .absolute
  | none => false

/-- "license: SHOULD link to a Contextual Entity or Data Entity in the RO-Crate Metadata
Document with a name and description ... MAY, if necessary, be a textual description". -/
def rootLicenseLinked (d : Doc) : Bool :=
  match findRoot d with
  | some r => !(r.vals (cs! "license")).isEmpty &&
      allB (fun j => match j.refId? with
        | some l => match d.byId l with
          | some le => le.has (cs! "name") && le.has (cs! "description")
          | none => false
        | none => false) (r.vals (cs! "license"))
  | none => false

/-- "Clients SHOULD be permissive of an RO-Crate identifier being a string ..., or a @id
reference, which SHOULD be represented as a PropertyValue entity which MUST have a human
readable value, and SHOULD have a url if the identifier is Web-resolvable." The MUST part:
every described entity an `identifier` of the root references, if typed `PropertyValue`, has a
`value`. -/
def rootIdentifierValue (d : Doc) : Bool :=
  match findRoot d with
  | some r => allB (fun i => match d.byId i with
      | some pv => !pv.hasType (cs! "PropertyValue") || pv.has (cs! "value")
      | none => true) (r.refs (cs! "identifier"))
  | none => true

/-- The SHOULD part: such a reference is a described `PropertyValue` with a `url`. -/
def rootIdentifierPropertyValue (d : Doc) : Bool :=
  match findRoot d with
  | some r => allB (fun i => match d.byId i with
      | some pv => pv.hasType (cs! "PropertyValue") && pv.has (cs! "url")
      | none => false) (r.refs (cs! "identifier"))
  | none => true

/-- "If the RO-Crate conforms to one or more profiles, this should be described following the
guidance in the section Declaring conformance": profiles are declared on the root, not on the
descriptor (the descriptor's `conformsTo` has one versioned specification URI). -/
def profilesNotOnDescriptor (d : Doc) : Bool :=
  match findDescriptor d with
  | some m => allB isVersionedSpecUri (m.refs (cs! "conformsTo"))
  | none => true

/-! ## Structural facts -/

/-- "MAY have an @id which is a local identifier beginning with a #, in which case it is not
considered to be a Data Entity": under any identifier operations, an entity whose identifier is
classified local or blank is not a Data Entity. -/
theorem not_data_of_local (env : Env) (e : Entity) (i : Str) (hi : e.id? = some i)
    (hk : env.uri.classify i = .local ∨ env.uri.classify i = .blank) :
    isDataEntity env e = false := by
  unfold isDataEntity
  rw [hi]
  rcases hk with hk | hk <;> simp [hk]

/-- A Data Entity has a File or Dataset type. -/
theorem data_has_type (env : Env) (e : Entity) (h : isDataEntity env e = true) :
    e.hasType (cs! "File") = true ∨ e.hasType (cs! "Dataset") = true := by
  unfold isDataEntity at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.1

/-- Duplicate-free graphs: `byId` returns the only entity with that identifier. -/
theorem byId_unique (d : Doc) (e : Entity) (i : Str) (h : d.byId i = some e) :
    e.id? = some i := by
  unfold Doc.byId at h
  have := List.find?_some h
  simpa using this

end Owl2Verify.SemWeb.Full.RoCrate
