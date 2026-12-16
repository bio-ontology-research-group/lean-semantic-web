import Owl2Verify.SemWeb.Full.RoCrate.Uri
/-!
  Owl2Verify.SemWeb.Full.RoCrate.Model

  The data model of RO-Crate 1.2 as the sections "Terminology", "RO-Crate Structure",
  "RO-Crate Metadata" and "APPENDIX: RO-Crate JSON-LD" define it:

  * reserved names and URIs (`metadataFileName`, `previewFileName`, `roContextUri`, ...);
  * the RO-Crate JSON-LD Context: the term mappings the section "RO-Crate Metadata" lists
    (`differencesFromSchema`, `pcdmTerms`, `profTerms`, `dctTerms`, `ianaTerms`,
    `bioschemasTerms`, `geosparqlTerms`, `codemetaTerms`, `customTerms`) and a reference term
    map `roContextTerms` holding every key of the published context file
    (https://w3id.org/ro/crate/1.2/context, version 1.2.0, 2,899 keys) that occurs in the
    specification text or in those lists (129 keys); the full context is a parameter
    (`Env.ctx`);
  * the RO-Crate Metadata Document as JSON (`Doc`, `Entity`), read from a JSON value by
    `docOfJson`;
  * the classification of entities (`isDataEntity`, `isContextualEntity`, the RO-Crate
    Metadata Descriptor);
  * the packaging context (`Mode`: Attached with its file tree, Detached), the parameters
    (`Env`), and the algorithm "Finding the Root Data Entity" (`findRoot`).
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## Reserved names and URIs -/

/-- "RO-Crate Metadata File: ... a file named ro-crate-metadata.json". -/
def metadataFileName : Str := cs! "ro-crate-metadata.json"
/-- "(or ro-crate-metadata.jsonld in legacy crates for RO-Crate 1.0 or older)". -/
def legacyMetadataFileName : Str := cs! "ro-crate-metadata.jsonld"
/-- "RO-Crate Website ... with a home-page at ro-crate-preview.html". -/
def previewFileName : Str := cs! "ro-crate-preview.html"
/-- "other web-resources, which MUST be in ro-crate-preview_files/". -/
def previewDirName : Str := cs! "ro-crate-preview_files/"
/-- "The RO-Crate JSON-LD MUST use the RO-Crate JSON-LD Context
https://w3id.org/ro/crate/1.2/context". -/
def roContextUri : Str := cs! "https://w3id.org/ro/crate/1.2/context"
/-- The versioned permalink of this specification ("This version"). -/
def roSpecUri : Str := cs! "https://w3id.org/ro/crate/1.2"
/-- "the generic RO-Crate profile using the fixed URI https://w3id.org/ro/crate". -/
def genericProfileUri : Str := cs! "https://w3id.org/ro/crate"
/-- "The URI SHOULD start with https://w3id.org/ro/crate/". -/
def specUriPrefix : Str := cs! "https://w3id.org/ro/crate/"
/-- The root identifier convention `./`. -/
def dotSlash : Str := cs! "./"

/-- A versioned permalink of the RO-Crate specification: `https://w3id.org/ro/crate/` followed
by a non-empty version without `/` ("a versioned permalink URI of the RO-Crate specification").
The context URI `.../1.2/context` is not one. -/
def isVersionedSpecUri (u : Str) : Bool :=
  match dropPrefixL specUriPrefix u with
  | some v => !v.isEmpty && !v.any (· == '/') && v.all (fun c => isDigit c || c == '.')
  | none => false

/-- "Detached RO-Crate Metadata File: ... a file named ${prefix}-ro-crate-metadata.json or
ro-crate-metadata.json where ${prefix}, if present, is a file-system safe version identifier
or name". The notion "file-system safe" is a parameter `fsSafe`. -/
def isDetachedMetadataFileName (fsSafe : Str → Bool) (name : Str) : Bool :=
  name == metadataFileName ||
    (match dropPrefixL (cs! "-ro-crate-metadata.json").reverse name.reverse with
     | some pre => !pre.isEmpty && fsSafe pre.reverse
     | none => false)

/-- A reference notion of "file-system safe": non-empty, no path separators, no characters
reserved on common file systems. -/
def refFsSafe (s : Str) : Bool :=
  !s.isEmpty && s.all fun c => !memL [c] [cs! "/", cs! "\\", cs! ":", cs! "*", cs! "?",
    cs! "\"", cs! "<", cs! ">", cs! "|"] && c.toNat ≥ 0x20

/-! ## The RO-Crate JSON-LD Context -/

/-- "Differences from Schema.org": `File` and `Journal`. -/
def differencesFromSchema : List (Str × Str) :=
  [(cs! "File", cs! "http://schema.org/MediaObject"),
   (cs! "Journal", cs! "http://schema.org/Periodical")]

/-- "Additional metadata standards": the PCDM terms. -/
def pcdmTerms : List (Str × Str) :=
  [(cs! "RepositoryObject", cs! "http://pcdm.org/models#Object"),
   (cs! "RepositoryCollection", cs! "http://pcdm.org/models#Collection"),
   (cs! "RepositoryFile", cs! "http://pcdm.org/models#File"),
   (cs! "hasMember", cs! "http://pcdm.org/models#hasMember"),
   (cs! "hasFile", cs! "http://pcdm.org/models#hasFile")]

/-- The Profiles Vocabulary terms. -/
def profTerms : List (Str × Str) :=
  [(cs! "ResourceDescriptor", cs! "http://www.w3.org/ns/dx/prof/ResourceDescriptor"),
   (cs! "ResourceRole", cs! "http://www.w3.org/ns/dx/prof/ResourceRole"),
   (cs! "Profile", cs! "http://www.w3.org/ns/dx/prof/Profile"),
   (cs! "hasArtifact", cs! "http://www.w3.org/ns/dx/prof/hasArtifact"),
   (cs! "hasResource", cs! "http://www.w3.org/ns/dx/prof/hasResource"),
   (cs! "hasRole", cs! "http://www.w3.org/ns/dx/prof/hasRole")]

/-- The Dublin Core Terms. -/
def dctTerms : List (Str × Str) :=
  [(cs! "conformsTo", cs! "http://purl.org/dc/terms/conformsTo"),
   (cs! "Standard", cs! "http://purl.org/dc/terms/Standard")]

/-- The IANA link relation. -/
def ianaTerms : List (Str × Str) :=
  [(cs! "cite-as", cs! "http://www.iana.org/assignments/relation/cite-as")]

/-- The Bioschemas terms. -/
def bioschemasTerms : List (Str × Str) :=
  [(cs! "ComputationalWorkflow", cs! "https://bioschemas.org/ComputationalWorkflow"),
   (cs! "FormalParameter", cs! "https://bioschemas.org/FormalParameter"),
   (cs! "input", cs! "https://bioschemas.org/properties/input"),
   (cs! "output", cs! "https://bioschemas.org/properties/output")]

/-- The GeoSPARQL terms. -/
def geosparqlTerms : List (Str × Str) :=
  [(cs! "Geometry", cs! "http://www.opengis.net/ont/geosparql#Geometry"),
   (cs! "asWKT", cs! "http://www.opengis.net/ont/geosparql#asWKT")]

/-- The CodeMeta 3.0 terms. -/
def codemetaTerms : List (Str × Str) :=
  [(cs! "buildInstructions", cs! "https://codemeta.github.io/terms/buildInstructions"),
   (cs! "developmentStatus", cs! "https://codemeta.github.io/terms/developmentStatus"),
   (cs! "continuousIntegration", cs! "https://codemeta.github.io/terms/continuousIntegration"),
   (cs! "embargoEndDate", cs! "https://codemeta.github.io/terms/embargoEndDate"),
   (cs! "hasSourceCode", cs! "https://codemeta.github.io/terms/hasSourceCode"),
   (cs! "isSourceCodeOf", cs! "https://codemeta.github.io/terms/isSourceCodeOf"),
   (cs! "issueTracker", cs! "https://codemeta.github.io/terms/issueTracker"),
   (cs! "readme", cs! "https://codemeta.github.io/terms/readme"),
   (cs! "referencePublication", cs! "https://codemeta.github.io/terms/referencePublication"),
   (cs! "softwareSuggestions", cs! "https://codemeta.github.io/terms/softwareSuggestions")]

/-- "Custom RO-Crate terms": `localPath`. -/
def customTerms : List (Str × Str) :=
  [(cs! "localPath", cs! "https://w3id.org/ro/terms#localPath")]

/-- Every mapping the section "RO-Crate Metadata" lists explicitly. -/
def listedMappings : List (Str × Str) :=
  differencesFromSchema ++ pcdmTerms ++ profTerms ++ dctTerms ++ ianaTerms ++ bioschemasTerms ++
    geosparqlTerms ++ codemetaTerms ++ customTerms

/-- The keys of the published RO-Crate 1.2 JSON-LD context that occur in the specification
(generated from the saved context file; every value is a plain IRI string: the context has no
`@type: @id` coercions, no `@vocab` and no `@base`). -/
def roContextTerms : List (Str × Str) := [
  (cs! "Class", cs! "http://schema.org/Class"),
  (cs! "ComputerLanguage", cs! "http://schema.org/ComputerLanguage"),
  (cs! "ContactPoint", cs! "http://schema.org/ContactPoint"),
  (cs! "CreateAction", cs! "http://schema.org/CreateAction"),
  (cs! "CreativeWork", cs! "http://schema.org/CreativeWork"),
  (cs! "DataDownload", cs! "http://schema.org/DataDownload"),
  (cs! "Dataset", cs! "http://schema.org/Dataset"),
  (cs! "DefinedTerm", cs! "http://schema.org/DefinedTerm"),
  (cs! "DefinedTermSet", cs! "http://schema.org/DefinedTermSet"),
  (cs! "ImageObject", cs! "http://schema.org/ImageObject"),
  (cs! "IndividualProduct", cs! "http://schema.org/IndividualProduct"),
  (cs! "MediaObject", cs! "http://schema.org/MediaObject"),
  (cs! "Organization", cs! "http://schema.org/Organization"),
  (cs! "Periodical", cs! "http://schema.org/Periodical"),
  (cs! "Person", cs! "http://schema.org/Person"),
  (cs! "Place", cs! "http://schema.org/Place"),
  (cs! "Property", cs! "http://schema.org/Property"),
  (cs! "PropertyValue", cs! "http://schema.org/PropertyValue"),
  (cs! "Recommendation", cs! "http://schema.org/Recommendation"),
  (cs! "ScholarlyArticle", cs! "http://schema.org/ScholarlyArticle"),
  (cs! "SoftwareApplication", cs! "http://schema.org/SoftwareApplication"),
  (cs! "SoftwareSourceCode", cs! "http://schema.org/SoftwareSourceCode"),
  (cs! "Thing", cs! "http://schema.org/Thing"),
  (cs! "UpdateAction", cs! "http://schema.org/UpdateAction"),
  (cs! "WebPage", cs! "http://schema.org/WebPage"),
  (cs! "WebPageElement", cs! "http://schema.org/WebPageElement"),
  (cs! "about", cs! "http://schema.org/about"),
  (cs! "actionStatus", cs! "http://schema.org/actionStatus"),
  (cs! "additionalType", cs! "http://schema.org/additionalType"),
  (cs! "address", cs! "http://schema.org/address"),
  (cs! "affiliation", cs! "http://schema.org/affiliation"),
  (cs! "agent", cs! "http://schema.org/agent"),
  (cs! "alternateName", cs! "http://schema.org/alternateName"),
  (cs! "author", cs! "http://schema.org/author"),
  (cs! "category", cs! "http://schema.org/category"),
  (cs! "citation", cs! "http://schema.org/citation"),
  (cs! "contactPoint", cs! "http://schema.org/contactPoint"),
  (cs! "contactType", cs! "http://schema.org/contactType"),
  (cs! "contentLocation", cs! "http://schema.org/contentLocation"),
  (cs! "contentSize", cs! "http://schema.org/contentSize"),
  (cs! "contentUrl", cs! "http://schema.org/contentUrl"),
  (cs! "copyrightHolder", cs! "http://schema.org/copyrightHolder"),
  (cs! "creator", cs! "http://schema.org/creator"),
  (cs! "creditText", cs! "http://schema.org/creditText"),
  (cs! "dateCreated", cs! "http://schema.org/dateCreated"),
  (cs! "datePublished", cs! "http://schema.org/datePublished"),
  (cs! "description", cs! "http://schema.org/description"),
  (cs! "distribution", cs! "http://schema.org/distribution"),
  (cs! "domainIncludes", cs! "http://schema.org/domainIncludes"),
  (cs! "email", cs! "http://schema.org/email"),
  (cs! "encodingFormat", cs! "http://schema.org/encodingFormat"),
  (cs! "endTime", cs! "http://schema.org/endTime"),
  (cs! "error", cs! "http://schema.org/error"),
  (cs! "exifData", cs! "http://schema.org/exifData"),
  (cs! "familyName", cs! "http://schema.org/familyName"),
  (cs! "funder", cs! "http://schema.org/funder"),
  (cs! "funding", cs! "http://schema.org/funding"),
  (cs! "geo", cs! "http://schema.org/geo"),
  (cs! "givenName", cs! "http://schema.org/givenName"),
  (cs! "hasDefinedTerm", cs! "http://schema.org/hasDefinedTerm"),
  (cs! "hasPart", cs! "http://schema.org/hasPart"),
  (cs! "identifier", cs! "http://schema.org/identifier"),
  (cs! "image", cs! "http://schema.org/image"),
  (cs! "instrument", cs! "http://schema.org/instrument"),
  (cs! "issn", cs! "http://schema.org/issn"),
  (cs! "item", cs! "http://schema.org/item"),
  (cs! "itemReviewed", cs! "http://schema.org/itemReviewed"),
  (cs! "keywords", cs! "http://schema.org/keywords"),
  (cs! "license", cs! "http://schema.org/license"),
  (cs! "mainEntity", cs! "http://schema.org/mainEntity"),
  (cs! "mentions", cs! "http://schema.org/mentions"),
  (cs! "name", cs! "http://schema.org/name"),
  (cs! "object", cs! "http://schema.org/object"),
  (cs! "participant", cs! "http://schema.org/participant"),
  (cs! "programmingLanguage", cs! "http://schema.org/programmingLanguage"),
  (cs! "propertyID", cs! "http://schema.org/propertyID"),
  (cs! "publisher", cs! "http://schema.org/publisher"),
  (cs! "rangeIncludes", cs! "http://schema.org/rangeIncludes"),
  (cs! "result", cs! "http://schema.org/result"),
  (cs! "sameAs", cs! "http://schema.org/sameAs"),
  (cs! "sdDatePublished", cs! "http://schema.org/sdDatePublished"),
  (cs! "sdPublisher", cs! "http://schema.org/sdPublisher"),
  (cs! "subjectOf", cs! "http://schema.org/subjectOf"),
  (cs! "temporalCoverage", cs! "http://schema.org/temporalCoverage"),
  (cs! "termCode", cs! "http://schema.org/termCode"),
  (cs! "thumbnail", cs! "http://schema.org/thumbnail"),
  (cs! "title", cs! "http://schema.org/title"),
  (cs! "url", cs! "http://schema.org/url"),
  (cs! "value", cs! "http://schema.org/value"),
  (cs! "valueRequired", cs! "http://schema.org/valueRequired"),
  (cs! "version", cs! "http://schema.org/version"),
  (cs! "File", cs! "http://schema.org/MediaObject"),
  (cs! "Journal", cs! "http://schema.org/Periodical"),
  (cs! "cite-as", cs! "http://www.iana.org/assignments/relation/cite-as"),
  (cs! "hasFile", cs! "http://pcdm.org/models#hasFile"),
  (cs! "hasMember", cs! "http://pcdm.org/models#hasMember"),
  (cs! "RepositoryCollection", cs! "http://pcdm.org/models#Collection"),
  (cs! "RepositoryObject", cs! "http://pcdm.org/models#Object"),
  (cs! "RepositoryFile", cs! "http://pcdm.org/models#File"),
  (cs! "ComputationalWorkflow", cs! "https://bioschemas.org/ComputationalWorkflow"),
  (cs! "input", cs! "https://bioschemas.org/properties/input"),
  (cs! "output", cs! "https://bioschemas.org/properties/output"),
  (cs! "FormalParameter", cs! "https://bioschemas.org/FormalParameter"),
  (cs! "conformsTo", cs! "http://purl.org/dc/terms/conformsTo"),
  (cs! "Standard", cs! "http://purl.org/dc/terms/Standard"),
  (cs! "hasArtifact", cs! "http://www.w3.org/ns/dx/prof/hasArtifact"),
  (cs! "hasResource", cs! "http://www.w3.org/ns/dx/prof/hasResource"),
  (cs! "hasRole", cs! "http://www.w3.org/ns/dx/prof/hasRole"),
  (cs! "isProfileOf", cs! "http://www.w3.org/ns/dx/prof/isProfileOf"),
  (cs! "ResourceDescriptor", cs! "http://www.w3.org/ns/dx/prof/ResourceDescriptor"),
  (cs! "ResourceRole", cs! "http://www.w3.org/ns/dx/prof/ResourceRole"),
  (cs! "Profile", cs! "http://www.w3.org/ns/dx/prof/Profile"),
  (cs! "softwareSuggestions", cs! "https://codemeta.github.io/terms/softwareSuggestions"),
  (cs! "continuousIntegration", cs! "https://codemeta.github.io/terms/continuousIntegration"),
  (cs! "buildInstructions", cs! "https://codemeta.github.io/terms/buildInstructions"),
  (cs! "developmentStatus", cs! "https://codemeta.github.io/terms/developmentStatus"),
  (cs! "embargoEndDate", cs! "https://codemeta.github.io/terms/embargoEndDate"),
  (cs! "readme", cs! "https://codemeta.github.io/terms/readme"),
  (cs! "issueTracker", cs! "https://codemeta.github.io/terms/issueTracker"),
  (cs! "referencePublication", cs! "https://codemeta.github.io/terms/referencePublication"),
  (cs! "hasSourceCode", cs! "https://codemeta.github.io/terms/hasSourceCode"),
  (cs! "isSourceCodeOf", cs! "https://codemeta.github.io/terms/isSourceCodeOf"),
  (cs! "Geometry", cs! "http://www.opengis.net/ont/geosparql#Geometry"),
  (cs! "asWKT", cs! "http://www.opengis.net/ont/geosparql#asWKT"),
  (cs! "localPath", cs! "https://w3id.org/ro/terms#localPath"),
  (cs! "dct", cs! "http://purl.org/dc/terms/"),
  (cs! "rdf", cs! "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  (cs! "rdfs", cs! "http://www.w3.org/2000/01/rdf-schema#"),
  (cs! "schema", cs! "http://schema.org/")
]

/-- The RO-Crate context as a term map (reference instance of the parameter `Env.ctx`). -/
def refCtx (k : Str) : Option Str := lookupL k roContextTerms

/-- The listed mappings agree with the published context file. -/
theorem listed_in_context :
    listedMappings.all (fun (k, v) => refCtx k == some v) = true := by decide +kernel

/-! ## Documents and entities -/

/-- An entity: a JSON object of the `@graph` array, with its members in order. -/
def Entity : Type := List (Str × Json)

instance : Inhabited Entity := ⟨([] : List (Str × Json))⟩

namespace Entity

/-- The members as a list. -/
def kvs (e : Entity) : List (Str × Json) := e

/-- The `@id`, if it is a string. -/
def id? (e : Entity) : Option Str := (lookupL (cs! "@id") e).bind Json.getStr?

/-- The `@id` or the empty string. -/
def idOr (e : Entity) : Str := (e.id?).getD []

/-- The `@type` values ("The entity MUST have a @type, which MAY be an array"). -/
def types (e : Entity) : List Str :=
  match lookupL (cs! "@type") e with
  | some j => j.asList.filterMap Json.getStr?
  | none => []

/-- The entity has a given type among its `@type` values. -/
def hasType (e : Entity) (t : Str) : Bool := memL t e.types

/-- All values of a property (a single value or the elements of an array). -/
def vals (e : Entity) (k : Str) : List Json :=
  match lookupL k e with
  | some j => j.asList
  | none => []

/-- The property is present. -/
def has (e : Entity) (k : Str) : Bool := (lookupL k e).isSome

/-- The `@id` references among the values of a property. -/
def refs (e : Entity) (k : Str) : List Str := (e.vals k).filterMap Json.refId?

/-- All `@id` references of the entity, over every property. -/
def allRefs (e : Entity) : List Str :=
  (e.filter fun (k, _) => k != cs! "@id" && k != cs! "@type").flatMap
    fun (_, j) => j.asList.filterMap Json.refId?

/-- The single string value of a property (present, a string, not an array). -/
def str? (e : Entity) (k : Str) : Option Str := (lookupL k e).bind Json.getStr?

/-- The property keys other than `@id` and `@type`. -/
def propKeys (e : Entity) : List Str :=
  (e.map Prod.fst).filter fun k => k != cs! "@id" && k != cs! "@type"

end Entity

/-- An RO-Crate Metadata Document: the `@context`, the `@graph` (flat list of entities), and
any other top-level members. -/
structure Doc where
  context : Json
  graph : List Entity
  extra : List (Str × Json) := []
  graphOnlyObjects : Bool := true
  deriving Inhabited

/-- Read a document from JSON: a top-level object with `@context` and an `@graph` array. Non-
object elements of `@graph` are recorded (`graphOnlyObjects = false`; "all described entities
must be JSON objects as direct children of the @graph element"). -/
def docOfJson : Json → Option Doc
  | .obj kvs =>
    match lookupL (cs! "@context") kvs, lookupL (cs! "@graph") kvs with
    | some c, some (.arr g) =>
      some { context := c, graph := g.map Json.members,
             extra := kvs.filter fun (k, _) => k != cs! "@context" && k != cs! "@graph",
             graphOnlyObjects := g.all Json.isObj }
    | _, _ => none
  | _ => none

/-- Parse a document from text. -/
def parseDoc (s : Str) : Option Doc := (parseJson s).bind docOfJson

/-- Look up an entity by `@id` (the "entity_map" of "Finding the Root Data Entity"; first
match). -/
def Doc.byId (d : Doc) (i : Str) : Option Entity := d.graph.find? fun e => e.id? == some i

/-- The `@id`s of the graph. -/
def Doc.ids (d : Doc) : List Str := d.graph.filterMap Entity.id?

/-! ## Parameters -/

/-- The operations on identifiers that the specification takes from RFC 3986/3987, with the
reference implementation of `Uri.lean` as default. -/
structure UriOps where
  classify : Str → IdKind := RoCrate.classify
  validRef : Str → Bool := validUriRef
  resolve : Str → Str → Str := RoCrate.resolve
  relativize : Str → Str → Str := RoCrate.relativize
  decode : Str → Option Str := percentDecode

/-- A file tree of an Attached RO-Crate Package: paths relative to the RO-Crate Root, files
without and directories with a trailing `/`. -/
abbrev FileTree := List Str

/-- The packaging context ("Types of RO-Crate"). -/
inductive Mode where
  | attached (tree : FileTree)
  /-- A Detached RO-Crate Package, with the name of the file it is stored in, if any. -/
  | detached (fileName : Option Str)
  | nonPackaging
  deriving Inhabited

/-- The properties of the RO-Crate Website (`ro-crate-preview.html`) that are about HTML, not
about the JSON-LD document: HTML 5 validity and what the page displays ("Structure /
Website").  They are answered by the caller (HTML is not modelled); each field is one bullet
of the section. -/
structure PreviewProps where
  /-- "Be a valid HTML 5 document" (MUST). -/
  validHtml5 : Bool := true
  /-- "Display at least the metadata relating to the Root Data Entity as static HTML without
  the need for scripting" (SHOULD). -/
  staticRootMetadata : Bool := true
  /-- "When a Data Entity or Contextual Entity is referenced by its ID: if it has a name
  property, provide a link to its HTML version; if it does not have a name ..., show it
  embedded in the HTML for the entity; for external URI values, provide a link" (SHOULD). -/
  referencedEntitiesShown : Bool := true
  /-- "For keys that resolve in the RO-Crate JSON-LD Context to a URI, indicate this" (SHOULD). -/
  keysLinkedToDefinition : Bool := true
  /-- "If there are additional resources necessary to render the preview ..., link to them in
  a subdirectory ro-crate-preview_files/" (SHOULD). -/
  extraResourcesInFilesDir : Bool := true

/-- Parameters of the conformance checks: the term map of the RO-Crate JSON-LD Context, the
identifier operations, the packaging mode, the notion of a curation action (prose: "A curation
Action"), and the notion of a Schema.org type. -/
structure Env where
  ctx : Str → Option Str := refCtx
  uri : UriOps := {}
  mode : Mode := .nonPackaging
  fsSafe : Str → Bool := refFsSafe
  /-- The document is a Profile Crate ("A Profile Crate is a type of RO-Crate that represents
  an RO-Crate profile"); not decidable from the document alone. -/
  isProfileCrate : Bool := false
  /-- Which actions are curation actions ("A curation Action MUST have at least one object");
  reference: every `UpdateAction`, and every `CreateAction` with a `result`. -/
  isCuration : Entity → Bool := fun e =>
    e.hasType (cs! "UpdateAction") || (e.hasType (cs! "CreateAction") && e.has (cs! "result"))
  /-- The RO-Crate Website, when there is one (HTML is delegated). -/
  preview : PreviewProps := {}
  /-- "The properties used on the entity SHOULD be applicable to the @type (or superclass)
  according to their definitions": `propertyApplicable property type` is the Schema.org (or
  vocabulary) domain relation with superclasses, a parameter. -/
  propertyApplicable : Str → Str → Bool := fun _ _ => true

/-- A Schema.org type: a key of the context mapped to `http://schema.org/` with an upper-case
initial ("Type names start with uppercase letters"). -/
def Env.isSchemaType (env : Env) (t : Str) : Bool :=
  match t, env.ctx t with
  | c :: _, some iri => isUpper c && isPrefixL (cs! "http://schema.org/") iri
  | _, _ => false

/-! ## Kinds of entity -/

/-- "An entity which has File or Dataset as one of its @type values: Is considered to be a
Data Entity if its @id is an absolute URI or a relative URI. MAY have an @id which is a local
identifier beginning with a #, in which case it is not considered to be a Data Entity."
Blank node identifiers are not URIs and are not Data Entities either. -/
def isDataEntity (env : Env) (e : Entity) : Bool :=
  (e.hasType (cs! "File") || e.hasType (cs! "Dataset")) &&
    (match e.id? with
     | some i => match env.uri.classify i with
       | .absolute | .relative => true
       | _ => false
     | none => false)

/-- "Web-based Data Entity": a Data Entity with an absolute URI. -/
def isWebDataEntity (env : Env) (e : Entity) : Bool :=
  isDataEntity env e && (match e.id? with
    | some i => env.uri.classify i == .absolute | none => false)

/-- The RO-Crate Metadata Descriptor ("@id value ro-crate-metadata.json (or
ro-crate-metadata.jsonld in legacy crates)"). -/
def isDescriptor (e : Entity) : Bool :=
  e.id? == some metadataFileName || e.id? == some legacyMetadataFileName

/-! ## Finding the Root Data Entity (section "Finding the Root Data Entity") -/

/-- Steps 1-5: for each entity of `@graph`, if its `@id` is `ro-crate-metadata.json` keep the
`@id` of its `about` object as `root`; if `ro-crate-metadata.jsonld`, as `legacyroot`. A later
match overwrites an earlier one; an entity without an `about` object leaves the variable as
it was. -/
def rootVars : List Entity → Option Str × Option Str → Option Str × Option Str
  | [], acc => acc
  | e :: es, (root, legacy) =>
    let about := (e.refs (cs! "about")).head?
    if e.id? == some metadataFileName then
      rootVars es (if about.isSome then about else root, legacy)
    else if e.id? == some legacyMetadataFileName then
      rootVars es (root, if about.isSome then about else legacy)
    else rootVars es (root, legacy)

/-- Steps 6-10: return the first entity whose `@id` matches a non-null `root`, else the first
whose `@id` matches a non-null `legacyroot`, else fail ("unknown root data entity"). -/
def findRoot (d : Doc) : Option Entity :=
  let (root, legacy) := rootVars d.graph (none, none)
  match root.bind d.byId with
  | some e => some e
  | none => legacy.bind d.byId

/-- The two-lookup shortcut of the same section ("Ignoring the legacy case"):
`entity_map[entity_map["ro-crate-metadata.json"]["about"]["@id"]]`. -/
def findRootShortcut (d : Doc) : Option Entity :=
  match d.byId metadataFileName with
  | some m => match (m.refs (cs! "about")).head? with
    | some r => d.byId r
    | none => none
  | none => none

/-- The descriptor entity (`ro-crate-metadata.json`, else the legacy name). -/
def findDescriptor (d : Doc) : Option Entity :=
  match d.byId metadataFileName with
  | some m => some m
  | none => d.byId legacyMetadataFileName

/-- The `@id` of the Root Data Entity, if found. -/
def rootId (d : Doc) : Option Str := (findRoot d).bind Entity.id?

/-- What `findRoot` returns is an entity of the graph. -/
theorem findRoot_mem (d : Doc) (e : Entity) (h : findRoot d = some e) : e ∈ d.graph := by
  unfold findRoot at h
  simp only at h
  split at h
  · rename_i e' h'
    cases h
    cases hr : (rootVars d.graph (none, none)).1 with
    | none => simp [hr] at h'
    | some r =>
      simp only [hr, Option.bind_some, Doc.byId] at h'
      exact List.mem_of_find?_eq_some h'
  · cases hl : (rootVars d.graph (none, none)).2 with
    | none => simp [hl] at h
    | some r =>
      simp only [hl, Option.bind_some, Doc.byId] at h
      exact List.mem_of_find?_eq_some h

end Owl2Verify.SemWeb.Full.RoCrate
