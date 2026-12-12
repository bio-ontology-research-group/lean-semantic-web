import Owl2Verify.SemWeb.Full.RoCrate.RulesCore
/-!
  Owl2Verify.SemWeb.Full.RoCrate.RulesEntities

  The requirements of the sections "Data Entities", "Representing Contextual Entities", "The
  focus of an RO-Crate" and "Detailing provenance of entities", in document order.
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## Data Entities -/

/-- "Where files and folders are represented as Data Entities in the RO-Crate JSON-LD, these
MUST be linked to, either directly or indirectly, from the Root Data Entity using the hasPart
property." -/
def dataEntitiesLinked (env : Env) (d : Doc) : Bool :=
  let r := reachableIds d (some [cs! "hasPart"]) (rootIds d)
  allB (fun (e : Entity) => memL e.idOr r) (dataEntities env d)

/-- "File Data Entity ... @id: MUST be a relative or absolute URI" (a `File` with a `#` local
identifier is allowed and is then not a Data Entity; a blank node identifier is neither). -/
def fileIdKind (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "File") ||
    (match e.id? with
     | some i => env.uri.classify i != .blank && env.uri.validRef i
     | none => false)) d.graph

/-- The file-tree path an `@id` relative to the RO-Crate Root denotes (percent-decoded; `./`
and a leading `./` removed). -/
def idToPath (env : Env) (i : Str) : Option Str :=
  let i := (dropPrefixL dotSlash i).getD i
  env.uri.decode i

/-- The directory `p` and all its parent directories are in the tree. -/
def dirWithParents (t : FileTree) (p : Str) : Bool :=
  let segs := (splitOn '/' p).filter (!·.isEmpty)
  let prefixes := (List.range segs.length).map fun n => joinWith '/' (segs.take (n + 1)) ++ ['/']
  allB (fun q => memL q t) prefixes

/-- "For an Attached RO-Crate Package: @id MUST be one of either: a. A relative URI, indicating
that a file MUST be present at the path @id relative to the RO-Crate Root. b. An absolute URI".
-/
def attachedFilesPresent (env : Env) (d : Doc) : Bool :=
  match env.mode with
  | .attached t => allB (fun (e : Entity) =>
      !(isDataEntity env e && e.hasType (cs! "File") && !e.hasType (cs! "Dataset")) ||
      env.uri.classify e.idOr == .absolute ||
      (match idToPath env e.idOr with
       | some p => memL p t
       | none => false)) d.graph
  | _ => true

/-- "For a Detached RO-Crate Package @id MUST be an Absolute URI; all File Data Entities are
Web-based Data Entities." -/
def detachedFilesAbsolute (env : Env) (d : Doc) : Bool :=
  match env.mode with
  | .detached _ => allB (fun (e : Entity) => !(isDataEntity env e && e.hasType (cs! "File")) ||
      env.uri.classify e.idOr == .absolute) d.graph
  | _ => true

/-- "A Dataset (directory) Data Entity MUST have ... @id MUST be either: In an Attached RO-Crate
Package ONLY – a URI Path ... This MUST resolve to a directory which is present in the RO-Crate
Root along with its parent directories. An absolute URI". The Root Data Entity (`./`) is the
RO-Crate Root itself. In a Detached package a relative Dataset `@id` other than the root's is
not allowed. -/
def datasetIds (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) =>
    !(isDataEntity env e && e.hasType (cs! "Dataset")) || memL e.idOr (rootIds d) ||
    env.uri.classify e.idOr == .absolute ||
    (match env.mode with
     | .attached t => match idToPath env e.idOr with
       | some p => dirWithParents t p
       | none => false
     | .detached _ => false
     | .nonPackaging => true)) d.graph

/-- "a URI Path that SHOULD end with /". -/
def datasetSlash (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isDataEntity env e && e.hasType (cs! "Dataset")) ||
    env.uri.classify e.idOr == .absolute || isSuffixL (cs! "/") e.idOr) d.graph

/-- "Additionally, File entities SHOULD have: name ... description ... encodingFormat ...
contentSize" (`conformsTo` "if applicable" is not checked). -/
def fileRecommended (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isDataEntity env e && e.hasType (cs! "File")) ||
    allB e.has [cs! "name", cs! "description", cs! "encodingFormat", cs! "contentSize"]) d.graph

/-- "Files on the web SHOULD also use identifier, url, subjectOf, and/or mainEntityOfPage." -/
def webFileLinks (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isWebDataEntity env e && e.hasType (cs! "File")) ||
    anyB e.has [cs! "identifier", cs! "url", cs! "subjectOf", cs! "mainEntityOfPage"]) d.graph

/-- "In this case, the localPath property SHOULD be used" (a `File` with a `#` identifier). -/
def localFileLocalPath (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(e.hasType (cs! "File") && env.uri.classify e.idOr == .local) ||
    e.has (cs! "localPath")) d.graph

/-- "Additionally, Dataset entities SHOULD have: name ... description ... hasPart". The root is
included. -/
def datasetRecommended (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isDataEntity env e && e.hasType (cs! "Dataset")) ||
    allB e.has [cs! "name", cs! "description", cs! "hasPart"]) d.graph

/-- "Directories on the web SHOULD also provide distribution." (web directories other than the
root and other than referenced RO-Crates). -/
def webDirDistribution (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) =>
    !(isWebDataEntity env e && e.hasType (cs! "Dataset")) || memL e.idOr (rootIds d) ||
    memL genericProfileUri (e.refs (cs! "conformsTo")) || e.has (cs! "distribution")) d.graph

/-- "It is RECOMMENDED that such directories have a complete listing of their content in
hasPart, enabling download traversal, or are themselves RO-Crates" (completeness is not
checkable; read as: `hasPart` present or `conformsTo` the generic profile). -/
def webDirListing (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) =>
    !(isWebDataEntity env e && e.hasType (cs! "Dataset")) || memL e.idOr (rootIds d) ||
    e.has (cs! "hasPart") || memL genericProfileUri (e.refs (cs! "conformsTo"))) d.graph

/-- "the timestamp property sdDatePublished SHOULD be included to indicate when the absolute
URL was accessed" (web-based File entities). -/
def webSdDatePublished (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isWebDataEntity env e && e.hasType (cs! "File")) ||
    e.has (cs! "sdDatePublished")) d.graph

/-- The PRONOM namespace. -/
def pronomPrefix : Str := cs! "https://www.nationalarchives.gov.uk/PRONOM/"

/-- "encodings SHOULD be linked using a PRONOM identifier to a Contextual Entity with @type
array containing WebPage and Standard." (for every described PRONOM reference) -/
def pronomEntities (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun f => !isPrefixL pronomPrefix f ||
    (match d.byId f with
     | some fe => fe.hasType (cs! "WebPage") && fe.hasType (cs! "Standard")
     | none => true)) (e.refs (cs! "encodingFormat"))) d.graph

/-- "The contextual entity SHOULD NOT include Standard in its @type if the page does not
sufficiently document the format. The @type SHOULD include WebPage, or MAY include
WebPageElement" (non-PRONOM format entities; sufficiency is not checkable). -/
def formatEntitiesWebPage (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun f => isPrefixL pronomPrefix f ||
    (match d.byId f with
     | some fe => fe.hasType (cs! "WebPage") || fe.hasType (cs! "WebPageElement") ||
         fe.hasType (cs! "File")
     | none => true)) (e.refs (cs! "encodingFormat"))) d.graph

/-- The non-root Dataset entities that reference another RO-Crate (`conformsTo` the generic
profile). -/
def referencedCrates (d : Doc) : List Entity :=
  d.graph.filter fun (e : Entity) => e.hasType (cs! "Dataset") && !memL e.idOr (rootIds d) &&
    anyB (fun u => u == genericProfileUri || isVersionedSpecUri u) (e.refs (cs! "conformsTo"))

/-- "An entity representing a referenced RO-Crate SHOULD have conformsTo pointing to the
generic RO-Crate profile" and "The conformsTo generic RO-Crate profile on the Dataset entity
that represents B MUST be version-less." The MUST part: no referenced crate declares a
versioned specification URI. -/
def referencedVersionless (d : Doc) : Bool :=
  allB (fun (e : Entity) => !anyB isVersionedSpecUri (e.refs (cs! "conformsTo")))
    (referencedCrates d)

/-- "It is NOT RECOMMENDED to declare the generic profile https://w3id.org/ro/crate on the
referencing RO-Crate A's own Root Data Entity". -/
def rootNotGeneric (d : Doc) : Bool :=
  match findRoot d with
  | some r => !memL genericProfileUri (r.refs (cs! "conformsTo"))
  | none => true

/-- "In this case [a non-resolvable identifier such as arcp], the referenced RO-Crate entity
MUST either declare a referenced metadata document or distribution." -/
def referencedArcp (d : Doc) : Bool :=
  allB (fun (e : Entity) => !isPrefixL (cs! "arcp://") e.idOr ||
    e.has (cs! "subjectOf") || e.has (cs! "distribution")) (referencedCrates d)

/-- "the referenced RO-Crate metadata descriptor SHOULD NOT include its own conformsTo
declarations to https://w3id.org/ro/crate or reference the dataset with about". -/
def referencedDescriptorPlain (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun s => match d.byId s with
    | some m => !memL genericProfileUri (m.refs (cs! "conformsTo")) && !m.has (cs! "about")
    | none => true) (e.refs (cs! "subjectOf"))) (referencedCrates d)

/-! ## Representing Contextual Entities -/

/-- "The RO-Crate Metadata JSON-LD @graph MUST NOT list multiple entities with the same @id"
(this is also how "the contextual data entity MUST be described as a single JSON-LD object" is
checked). -/
def noDuplicateIds (d : Doc) : Bool := nodupL d.ids

/-- "To associate a publication with a dataset the RO-Crate JSON-LD MUST include a URL (for
example a DOI URL) as the @id of a publication using the citation property." (every
`citation` value is an `{"@id"}` reference to an absolute URI) -/
def citationUrls (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun j => match j.refId? with
    | some u => env.uri.classify u == .absolute
    | none => false) (e.vals (cs! "citation"))) d.graph

/-- "The publication SHOULD be described further as an additional contextual entity of type
ScholarlyArticle or CreativeWork." -/
def citationsDescribed (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun c => match d.byId c with
    | some ce => ce.hasType (cs! "ScholarlyArticle") || ce.hasType (cs! "CreativeWork")
    | none => false) (e.refs (cs! "citation"))) d.graph

/-- "An Organization SHOULD also be used for a Person's affiliation property" (and "This
SHOULD be improved by also providing a Contextual Entity for the organization"). -/
def affiliationOrganizations (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "Person") ||
    allB (fun j => match j.refId? with
      | some o => match d.byId o with
        | some oe => oe.hasType (cs! "Organization")
        | none => false
      | none => false) (e.vals (cs! "affiliation"))) d.graph

/-- "The Root Data Entity SHOULD have a publisher property." -/
def rootPublisher (d : Doc) : Bool :=
  match findRoot d with
  | some r => r.has (cs! "publisher")
  | none => false

/-- "An Organization SHOULD be the value for the publisher property of a Dataset or
ScholarlyArticle"; "This SHOULD be an Organization though it MAY be a Person". -/
def publisherOrganization (d : Doc) : Bool :=
  allB (fun (e : Entity) =>
    !(e.hasType (cs! "Dataset") || e.hasType (cs! "ScholarlyArticle")) ||
    allB (fun j => match j.refId? with
      | some o => match d.byId o with
        | some oe => oe.hasType (cs! "Organization")
        | none => false
      | none => false) (e.vals (cs! "publisher"))) d.graph

/-- "An RO-Crate SHOULD have contact information, using a contextual entity of type
ContactPoint ... given through a Person or Organization contextual entity which are related to
the Dataset via a author or publisher property." -/
def rootContactPoint (d : Doc) : Bool :=
  match findRoot d with
  | some r =>
    let agents := r.refs (cs! "author") ++ r.refs (cs! "publisher")
    anyB (fun a => match d.byId a with
      | some ae => anyB (fun c => match d.byId c with
          | some ce => ce.hasType (cs! "ContactPoint")
          | none => false) (ae.refs (cs! "contactPoint"))
      | none => false) agents
  | none => false

/-- "To associate a research project with a Dataset, the RO-Crate JSON-LD SHOULD contain an
entity for the project using type Organization, referenced by a funder property." (every
described `funder` target is an Organization) -/
def funderOrganizations (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun f => match d.byId f with
    | some fe => fe.hasType (cs! "Organization")
    | none => true) (e.refs (cs! "funder"))) d.graph

/-- "If a Data Entity has a license that is different from the license on the Root Data
Entity, the entity SHOULD have a license property referencing a Contextual Entity with a type
CreativeWork to describe the license. The @id of the license SHOULD be its URL ... a summary
of the license included using the description property." -/
def dataLicenses (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !isDataEntity env e || allB (fun j => match j.refId? with
    | some l => env.uri.classify l == .absolute && (match d.byId l with
        | some le => le.hasType (cs! "CreativeWork") && le.has (cs! "description")
        | none => false)
    | none => false) (e.vals (cs! "license"))) d.graph

/-- "If no explicit license is expressed on the RO-Crate Metadata Descriptor, the license
expressed on the Root Data Entity applies also to the RO-Crate metadata." -/
def metadataLicense (d : Doc) : List Json :=
  match findDescriptor d with
  | some m => if m.has (cs! "license") then m.vals (cs! "license")
    else match findRoot d with
      | some r => r.vals (cs! "license")
      | none => []
  | none => []

/-- "To include EXIF, or other data which can be encoded as property/value pairs, add an array
of references to Anonymous Entities which encode each property." (each described target is a
`PropertyValue` with `name` and `value`) -/
def exifPropertyValues (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun x => match d.byId x with
    | some xe => xe.hasType (cs! "PropertyValue") && xe.has (cs! "name") && xe.has (cs! "value")
    | none => true) (e.refs (cs! "exifData"))) d.graph

/-- "the entity SHOULD have a property of contentLocation or spatialCoverage with a value of
type Place" (every described target is a Place). -/
def placesTyped (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun p => match d.byId p with
    | some pe => pe.hasType (cs! "Place")
    | none => true) (e.refs (cs! "contentLocation") ++ e.refs (cs! "spatialCoverage"))) d.graph

/-- "a geo property on a Place entity SHOULD link to a Geometry entity, with an asWKT
property". -/
def geoGeometry (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "Place") || allB (fun j => match j.refId? with
    | some g => match d.byId g with
      | some ge => ge.hasType (cs! "Geometry") && ge.has (cs! "asWKT")
      | none => false
    | none => false) (e.vals (cs! "geo"))) d.graph

/-- "Subject properties (equivalent to a Dublin Core Subject) on the root data entity or a data
entity MUST use the about property." Which properties are "subject properties" is not
enumerated; simplified: the Dublin Core subject property is not used under any spelling. -/
def subjectsUseAbout (d : Doc) : Bool :=
  allB (fun (e : Entity) => !anyB e.has [cs! "subject", cs! "dc:subject", cs! "dct:subject",
    cs! "http://purl.org/dc/terms/subject", cs! "http://purl.org/dc/elements/1.1/subject"])
    d.graph

/-- "Keyword properties MUST use keywords. Note that by Schema.org convention, keywords are
given as a single JSON string" (the MUST is a naming instruction; the convention part is
checked: `keywords` is a single string). -/
def keywordsSingleString (d : Doc) : Bool :=
  allB (fun (e : Entity) => match lookupL (cs! "keywords") e with
    | some (.str _) => true
    | some _ => false
    | none => true) d.graph

/-- "A File or any other entity MAY have a thumbnail property which references another file
... The thumbnail MUST be included in the RO-Crate." Read as: the thumbnail is described in
the graph and, in an Attached package with a relative `@id`, present in the file tree. -/
def thumbnailsIncluded (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun t =>
    (d.byId t).isSome &&
    (match env.mode with
     | .attached tree => env.uri.classify t == .absolute ||
        (match idToPath env t with | some p => memL p tree | none => false)
     | _ => true)) (e.refs (cs! "thumbnail"))) d.graph

/-! ## The focus of an RO-Crate -/

/-- "a “main” entry point or topic (referenced with a singleton mainEntity property)". -/
def mainEntitySingleton (d : Doc) : Bool :=
  allB (fun (e : Entity) => (e.vals (cs! "mainEntity")).length ≤ 1 &&
    allB (fun j => j.refId?.isSome) (e.vals (cs! "mainEntity"))) d.graph

/-! ## Detailing provenance of entities -/

/-- "the RO-Crate JSON-LD SHOULD have a Contextual Entity for each item of equipment which
SHOULD be of @type IndividualProduct. The entity SHOULD have a serial number and manufacturer"
(the last two checked on IndividualProduct entities; `serialNumber`, `manufacturer`). -/
def equipmentDescribed (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "IndividualProduct") ||
    (e.has (cs! "serialNumber") && e.has (cs! "manufacturer"))) d.graph

/-- "the software application SHOULD be represented with an entity of type SoftwareApplication,
with a version property". -/
def softwareVersioned (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "SoftwareApplication") || e.has (cs! "version"))
    d.graph

/-- An action: a type whose name ends in `Action` (Schema.org's action types). -/
def isAction (e : Entity) : Bool := anyB (fun t => isSuffixL (cs! "Action") t) e.types

/-- "A curation Action MUST have at least one object which associates it with either the root
data entity Dataset or one of its components." Components: entities reachable from the root
through `hasPart`. Which actions are curation actions is the parameter `Env.isCuration`. -/
def curationObjects (env : Env) (d : Doc) : Bool :=
  let comps := reachableIds d (some [cs! "hasPart"]) (rootIds d)
  allB (fun (e : Entity) => !(isAction e && env.isCuration e) ||
    anyB (fun o => memL o comps) (e.refs (cs! "object"))) d.graph

/-- "An Action SHOULD have an endTime, which MUST be in ISO 8601 date format ... An Action MAY
have a startTime meeting the same specifications." (the MUST part) -/
def actionTimes (d : Doc) : Bool :=
  allB (fun (e : Entity) => !isAction e ||
    allB (fun k => match lookupL k e with
      | some (.str s) => iso8601Date s
      | some _ => false
      | none => true) [cs! "endTime", cs! "startTime"]) d.graph

/-- "An Action SHOULD have a name"; "SHOULD have an endTime ... SHOULD be specified to at least
the precision of a day"; "SHOULD have a human agent". -/
def actionRecommended (d : Doc) : Bool :=
  allB (fun (e : Entity) => !isAction e ||
    (e.has (cs! "name") && e.has (cs! "agent") &&
      (match e.str? (cs! "endTime") with
       | some s => iso8601DayPrecision s
       | none => false))) d.graph

/-- "MAY have an instrument ... which SHOULD be of @type SoftwareApplication" (curation
actions; described instruments). -/
def curationInstruments (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isAction e && env.isCuration e) ||
    allB (fun i => match d.byId i with
      | some ie => ie.hasType (cs! "SoftwareApplication")
      | none => true) (e.refs (cs! "instrument"))) d.graph

/-- The values enumerated by `ActionStatusType`. -/
def actionStatusValues : List Str :=
  [cs! "ActiveActionStatus", cs! "CompletedActionStatus", cs! "FailedActionStatus",
   cs! "PotentialActionStatus"]

/-- "The status must be one of the values enumerated by ActionStatusType" (lower-case "must",
not an RFC 2119 keyword; the value is a reference to the Schema.org IRI or the bare term). -/
def actionStatusOk (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun j => match j.refId? with
    | some s => memL s actionStatusValues ||
        anyB (fun v => s == cs! "http://schema.org/" ++ v) actionStatusValues
    | none => false) (e.vals (cs! "actionStatus"))) d.graph

/-- "UpdateAction SHOULD only be used for actions which affect the Dataset as a whole". -/
def updateActionsWhole (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "UpdateAction") ||
    allB (fun o => memL o (rootIds d)) (e.refs (cs! "object"))) d.graph

/-- "Objects MAY be grouped together in RepositoryCollections with hasMember pointing to the
RepositoryObject." (described members of a RepositoryCollection are RepositoryObjects or
RepositoryCollections; read as a SHOULD-level consistency check) -/
def repositoryMembers (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "RepositoryCollection") ||
    allB (fun m => match d.byId m with
      | some me => me.hasType (cs! "RepositoryObject") || me.hasType (cs! "RepositoryCollection")
      | none => true) (e.refs (cs! "hasMember"))) d.graph

end Owl2Verify.SemWeb.Full.RoCrate
