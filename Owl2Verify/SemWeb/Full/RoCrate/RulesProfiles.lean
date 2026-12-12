import Owl2Verify.SemWeb.Full.RoCrate.RulesEntities
/-!
  Owl2Verify.SemWeb.Full.RoCrate.RulesProfiles

  The requirements of the sections "RO-Crate profiles", "Workflows and Scripts", "APPENDIX:
  RO-Crate JSON-LD" and "APPENDIX: Implementation notes" (BagIt, ELN), in document order, with
  the data tables of these sections (resource roles, schema languages).
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## RO-Crate profiles: publishing a profile -/

/-- "The profile URI SHOULD be a permalink (persistent identifier) e.g. starting with
https://w3id.org/ http://purl.org/ or https://doi.org/". -/
def profileUriPermalink (u : Str) : Bool :=
  startsWithAny u [cs! "https://w3id.org/", cs! "http://purl.org/", cs! "https://doi.org/"]

/-- `d+ . d+` somewhere in the text (a MAJOR.MINOR version). -/
def hasMajorMinor : Str → Bool
  | [] => false
  | c :: r =>
    (isDigit c && (match pDigits (c :: r) with
      | (_, '.' :: r') => match r' with
        | d :: _ => isDigit d
        | [] => false
      | _ => false)) || hasMajorMinor r

/-- "The profile URI SHOULD be versioned with MAJOR.MINOR, e.g.
http://example.com/image-profile-2.4". -/
def profileUriVersioned (u : Str) : Bool := hasMajorMinor u

/-! ## Declaring conformance -/

/-- The profiles a crate declares: `conformsTo` on the Root Data Entity. -/
def declaredProfiles (d : Doc) : List Str :=
  match findRoot d with
  | some r => r.refs (cs! "conformsTo")
  | none => []

/-- "Each profile listed in conformsTo on the Root Data Entity MUST link to a corresponding
contextual entity for the profile" (also "Each profile listed MUST have a corresponding
contextual entity", section "Multiple profiles"). -/
def profilesDescribed (d : Doc) : Bool := allB (fun p => (d.byId p).isSome) (declaredProfiles d)

/-- "In the contextual entity for a profile: ... The @type MUST include Profile." -/
def profileEntitiesTyped (d : Doc) : Bool :=
  allB (fun p => match d.byId p with
    | some pe => pe.hasType (cs! "Profile")
    | none => true) (declaredProfiles d)

/-- The SHOULDs of the profile entity: "@type SHOULD be an array", "SHOULD include CreativeWork
... or Dataset", "SHOULD have an absolute URI as @id", "SHOULD have a descriptive name". -/
def profileEntitiesRecommended (env : Env) (d : Doc) : Bool :=
  allB (fun p => match d.byId p with
    | some pe => (match lookupL (cs! "@type") pe with | some (.arr _) => true | _ => false) &&
        (pe.hasType (cs! "CreativeWork") || pe.hasType (cs! "Dataset")) &&
        env.uri.classify p == .absolute && pe.has (cs! "name")
    | none => true) (declaredProfiles d)

/-- "RO-Crates that are conforming to (or intending to conform to) such a profile SHOULD declare
this using conformsTo on the Root Data Entity": the descriptor does not carry profiles. -/
def profilesOnRoot (d : Doc) : Bool := profilesNotOnDescriptor d

/-! ## Profile Crate -/

/-- The predefined roles of the Profiles Vocabulary listed in "Declaring the role within the
crate": (IRI, name, description). -/
def predefinedRoles : List (Str × Str × Str) :=
  [(cs! "http://www.w3.org/ns/dx/prof/role/constraints", cs! "Constraints",
      cs! "Descriptions of obligations, limitations or extensions that the profile defines"),
   (cs! "http://www.w3.org/ns/dx/prof/role/example", cs! "Example",
      cs! "Sample instance data conforming to the profile"),
   (cs! "http://www.w3.org/ns/dx/prof/role/guidance", cs! "Guidance",
      cs! "Documents, in human-readable form, how to use the profile"),
   (cs! "http://www.w3.org/ns/dx/prof/role/mapping", cs! "Mapping",
      cs! "Describes conversions between two specifications"),
   (cs! "http://www.w3.org/ns/dx/prof/role/schema", cs! "Schema",
      cs! "Machine-readable structural descriptions of data defined by the profile"),
   (cs! "http://www.w3.org/ns/dx/prof/role/specification", cs! "Specification",
      cs! "Defining the profile in human-readable form"),
   (cs! "http://www.w3.org/ns/dx/prof/role/validation", cs! "Validation",
      cs! "Supplies instructions about how to verify conformance of data to the profile"),
   (cs! "http://www.w3.org/ns/dx/prof/role/vocabulary", cs! "Vocabulary",
      cs! "Defines terms used in the profile specification"),
   (cs! "http://purl.org/dc/terms/conformsTo", cs! "Conforms to",
      cs! "Suggestion of additional profile to conform to")]

/-- One row of the table "known schema types and their recommended media type": name,
encodingFormat media type, encodingFormat URI, conformsTo URI, role. -/
structure SchemaType where
  name : Str
  mediaType : Str
  formatUri : Str
  conformsToUri : Option Str
  role : Str
  deriving DecidableEq, Repr

/-- The table of "Profile Schema entity" (10 rows). -/
def schemaTypes : List SchemaType :=
  [⟨cs! "JSON Schema", cs! "application/schema+json",
     cs! "https://json-schema.org/draft/2020-12/schema", none, cs! "schema"⟩,
   ⟨cs! "Crate-O", cs! "application/json", cs! "https://www.nationalarchives.gov.uk/PRONOM/fmt/817",
     some (cs! "https://github.com/Language-Research-Technology/ro-crate-editor-profiles"),
     cs! "schema"⟩,
   ⟨cs! "Describo", cs! "application/json", cs! "https://www.nationalarchives.gov.uk/PRONOM/fmt/817",
     some (cs! "https://github.com/describo/profiles"), cs! "schema"⟩,
   ⟨cs! "CheckMyCrate", cs! "application/json",
     cs! "https://www.nationalarchives.gov.uk/PRONOM/fmt/817",
     some (cs! "https://github.com/KockataEPich/CheckMyCrate#profiles"), cs! "validation"⟩,
   ⟨cs! "SHACL", cs! "text/turtle", cs! "https://www.nationalarchives.gov.uk/PRONOM/fmt/874",
     some (cs! "https://www.w3.org/TR/shacl/"), cs! "validation"⟩,
   ⟨cs! "ShExC", cs! "text/shex", cs! "http://shex.io/shex-semantics/#shexc", none,
     cs! "validation"⟩,
   ⟨cs! "ShExJ", cs! "application/ld+json", cs! "https://www.nationalarchives.gov.uk/PRONOM/fmt/880",
     some (cs! "http://shex.io/shex-semantics/#shexj"), cs! "validation"⟩,
   ⟨cs! "BagIt Profile", cs! "application/json",
     cs! "https://www.nationalarchives.gov.uk/PRONOM/fmt/817",
     some (cs! "https://bagit-profiles.github.io/bagit-profiles-specification/"), cs! "schema"⟩,
   ⟨cs! "SKOS", cs! "text/turtle", cs! "https://www.nationalarchives.gov.uk/PRONOM/fmt/874",
     some (cs! "http://www.w3.org/TR/skos-reference"), cs! "vocabulary"⟩,
   ⟨cs! "OWL 2 (in RDF)", cs! "text/turtle", cs! "https://www.nationalarchives.gov.uk/PRONOM/fmt/874",
     some (cs! "http://www.w3.org/TR/owl2-mapping-to-rdf/"), cs! "vocabulary"⟩]

/-- Every role named in the table is one of the predefined roles. -/
theorem schemaType_roles_predefined :
    schemaTypes.all (fun s => predefinedRoles.any fun (iri, _, _) =>
      iri == cs! "http://www.w3.org/ns/dx/prof/role/" ++ s.role) = true := by decide +kernel

/-- The ResourceDescriptors of the document: (descriptor id, roles, artifacts). -/
def resourceDescriptors (d : Doc) : List (Str × List Str × List Str) :=
  (d.graph.filter fun (e : Entity) => e.hasType (cs! "ResourceDescriptor")).map
    fun (e : Entity) => (e.idOr, e.refs (cs! "hasRole"), e.refs (cs! "hasArtifact"))

/-- The `about` of an entity names `i`, as a reference or (as in the specification's own
examples) as a string. -/
def aboutNames (e : Entity) (i : Str) : Bool :=
  anyB (fun j => j.refId? == some i || j.getStr? == some i) (e.vals (cs! "about"))

/-- The role IRIs of a profile description. -/
def descriptionRoles : List Str :=
  [cs! "http://www.w3.org/ns/dx/prof/role/specification",
   cs! "http://www.w3.org/ns/dx/prof/role/guidance"]

/-- A data entity that the root lists in `hasPart` and that is the human-readable profile
description: `about` the root, or the artifact of a specification/guidance descriptor. -/
def profileDescriptions (env : Env) (d : Doc) : List Str :=
  match findRoot d with
  | some r => (r.refs (cs! "hasPart")).filter fun p =>
      (match d.byId p with
       | some pe => isDataEntity env pe || p == previewFileName
       | none => false) &&
      ((match d.byId p with | some pe => aboutNames pe r.idOr | none => false) ||
        anyB (fun (_, roles, arts) => memL p arts && anyB (memL · descriptionRoles) roles)
          (resourceDescriptors d))
  | none => []

/-- "Within the Profile Crate, its Root Data Entity MUST declare Profile as an additional
@type"; "MUST reference the human-readable profile description as a data entity using
hasPart"; "A Profile Crate MUST declare a human-readable profile description". -/
def profileCrateCore (env : Env) (d : Doc) : Bool :=
  !env.isProfileCrate ||
    (match findRoot d with
     | some r => r.hasType (cs! "Profile") && r.hasType (cs! "Dataset") &&
         !(profileDescriptions env d).isEmpty
     | none => false)

/-- The SHOULDs of the Profile Crate root: absolute `@id`, descriptive `name`, `isProfileOf`
the minimally expected RO-Crate specification; the description `SHOULD have encodingFormat
as text/html`. -/
def profileCrateRecommended (env : Env) (d : Doc) : Bool :=
  !env.isProfileCrate ||
    (match findRoot d with
     | some r => env.uri.classify r.idOr == .absolute && r.has (cs! "name") &&
         anyB isVersionedSpecUri (r.refs (cs! "isProfileOf")) &&
         allB (fun p => match d.byId p with
           | some pe => anyB (fun j => j.getStr? == some (cs! "text/html"))
               (pe.vals (cs! "encodingFormat"))
           | none => false) (profileDescriptions env d)
     | none => false)

/-- "the role of each entity SHOULD be declared by including them using hasResource to a
ResourceDescriptor contextual entity that references the subresource using hasArtifact";
"the data entity referenced with hasArtifact SHOULD always declare encodingFormat". -/
def artifactsHaveFormat (d : Doc) : Bool :=
  allB (fun (_, _, arts) => allB (fun a => match d.byId a with
    | some ae => ae.has (cs! "encodingFormat") || ae.hasType (cs! "DefinedTermSet") ||
        ae.hasType (cs! "Profile") || ae.hasType (cs! "Dataset")
    | none => true) arts) (resourceDescriptors d)

/-- "The termCode SHOULD be valid as a key in JSON-LD @context of conforming RO-Crates" (not a
keyword, no `:`, non-empty). -/
def termCodesValid (d : Doc) : Bool :=
  allB (fun (e : Entity) => match e.str? (cs! "termCode") with
    | some t => !t.isEmpty && !isPrefixL (cs! "@") t && !t.any (· == ':')
    | none => true) d.graph

/-- An entity representing a JSON-LD context: one that `conformsTo`
http://www.w3.org/ns/json-ld#Context. -/
def isContextEntity (e : Entity) : Bool :=
  memL (cs! "http://www.w3.org/ns/json-ld#Context") (e.refs (cs! "conformsTo"))

/-- "An entity representing a JSON-LD context: MUST have an encodingFormat of
application/ld+json; MUST have an absolute URI as @id" (retrievability is a parameter). -/
def contextEntitiesOk (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !isContextEntity e ||
    (anyB (fun j => j.getStr? == some (cs! "application/ld+json")) (e.vals (cs! "encodingFormat"))
      && env.uri.classify e.idOr == .absolute)) d.graph

/-- The SHOULDs of a context entity: permalink, https, MAJOR.MINOR in the `@id`, a name. -/
def contextEntitiesRecommended (d : Doc) : Bool :=
  allB (fun (e : Entity) => !isContextEntity e ||
    (startsWithAny e.idOr [cs! "https://w3id.org/", cs! "http://purl.org/"] &&
      isPrefixL (cs! "https://") e.idOr && hasMajorMinor e.idOr && e.has (cs! "name"))) d.graph

/-- "In the conforming crate, any terms defined in the profile using DefinedTerm, rdfs:Class
and rdf:Property MUST either be used as full URIs matching the @id, or mapped to these URIs
from the conforming crate's JSON-LD @context." Given the profile's terms as (termCode, IRI),
every key or type of the conforming crate equal to a term code is mapped to that IRI. -/
def profileTermsMapped (termMap : Str → Option Str) (profileTerms : List (Str × Str))
    (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun k => match lookupL k profileTerms with
    | some iri => termMap k == some iri
    | none => true) (e.propKeys ++ e.types)) d.graph

/-! ## Workflows and Scripts -/

/-- The `@type` is a JSON array. -/
def typeIsArray (e : Entity) : Bool :=
  match lookupL (cs! "@type") e with | some (.arr _) => true | _ => false

/-- "A script is a Data Entity which MUST have the following properties: @type is an array
with at least File and SoftwareSourceCode as values; @id is a File URI linking to the
executable script; name". Scripts are read as the Data Entities typed SoftwareSourceCode. -/
def scriptsOk (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isDataEntity env e && e.hasType (cs! "SoftwareSourceCode")) ||
    (typeIsArray e && e.hasType (cs! "File") && e.has (cs! "name"))) d.graph

/-- "A workflow is a Data Entity which MUST have ...: @type is an array with at least File,
SoftwareSourceCode and ComputationalWorkflow as values; @id ...; name". -/
def workflowsOk (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isDataEntity env e && e.hasType (cs! "ComputationalWorkflow")) ||
    (typeIsArray e && e.hasType (cs! "File") && e.hasType (cs! "SoftwareSourceCode") &&
      e.has (cs! "name"))) d.graph

/-- "A contextual entity representing a ComputerLanguage and/or SoftwareApplication MUST have a
name, url and version". -/
def languagesOk (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => isDataEntity env e ||
    !(e.hasType (cs! "ComputerLanguage") || e.hasType (cs! "SoftwareApplication")) ||
    allB e.has [cs! "name", cs! "url", cs! "version"]) d.graph

/-- The Bioschemas ComputationalWorkflow profile URI prefix. -/
def cwProfilePrefix : Str := cs! "https://bioschemas.org/profiles/ComputationalWorkflow/"
/-- The Bioschemas FormalParameter profile URI prefix. -/
def fpProfilePrefix : Str := cs! "https://bioschemas.org/profiles/FormalParameter/"

/-- "When complying with this profile, the workflow data entities MUST describe these
properties ...: name, programmingLanguage, creator, dateCreated, license, sdPublisher, url,
version." (complying = declaring `conformsTo` the profile) -/
def bioschemasWorkflows (d : Doc) : Bool :=
  allB (fun (e : Entity) => !anyB (isPrefixL cwProfilePrefix) (e.refs (cs! "conformsTo")) ||
    allB e.has [cs! "name", cs! "programmingLanguage", cs! "creator", cs! "dateCreated",
      cs! "license", cs! "sdPublisher", cs! "url", cs! "version"]) d.graph

/-- "If complying with the Bioschemas FormalParameter profile, the contextual entities for
FormalParameter, referenced by input or output, MUST describe name." -/
def formalParametersNamed (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun p => match d.byId p with
    | some pe => !anyB (isPrefixL fpProfilePrefix) (pe.refs (cs! "conformsTo")) ||
        pe.has (cs! "name")
    | none => true) (e.refs (cs! "input") ++ e.refs (cs! "output"))) d.graph

/-- "Data entities representing workflows ... SHOULD comply with the Bioschemas
ComputationalWorkflow profile" and "SHOULD declare the versioned profile URI using the
conformsTo property". -/
def workflowsDeclareProfile (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(isDataEntity env e && e.hasType (cs! "ComputationalWorkflow")) ||
    anyB (isPrefixL cwProfilePrefix) (e.refs (cs! "conformsTo"))) d.graph

/-- "The image file format SHOULD be indicated with encodingFormat using an IANA registered
media type ... Additionally a reference to a Pronom identifier SHOULD be provided" (images of
SoftwareSourceCode). -/
def diagramFormats (d : Doc) : Bool :=
  allB (fun (e : Entity) => !e.hasType (cs! "SoftwareSourceCode") ||
    allB (fun i => match d.byId i with
      | some ie => anyB Json.isStr (ie.vals (cs! "encodingFormat")) &&
          anyB (isPrefixL pronomPrefix) (ie.refs (cs! "encodingFormat"))
      | none => true) (e.refs (cs! "image"))) d.graph

/-! ## APPENDIX: RO-Crate JSON-LD -/

/-- "Identifiers in @id SHOULD be either a valid absolute URI like http://example.com/, or a
URI path relative to the RO-Crate root directory"; "@id paths in RO-Crate SHOULD NOT use ../
to climb out of the RO-Crate Root". -/
def idsNoClimb (env : Env) (d : Doc) : Bool :=
  allB (fun i => env.uri.validRef i && !isPrefixL (cs! "../") i && !containsL (cs! "/../") i)
    d.ids

/-- A `%` escape of a byte ≥ 0x80 (the start or continuation of a %-encoded non-ASCII
character). -/
def hasNonAsciiEscape : Str → Bool
  | '%' :: a :: b :: r => (hexVal a ≥ 8 && isHex a && isHex b) || hasNonAsciiEscape r
  | _ :: r => hasNonAsciiEscape r
  | [] => false

/-- "international characters in identifiers SHOULD be encoded in UTF-8 rather than
%-escaped." -/
def idsNativeUtf8 (d : Doc) : Bool := allB (fun i => !hasNonAsciiEscape i) d.ids

/-- "If the entity has a name such as a Person for instance an @id starting with # SHOULD be
used ... For un-named entities, such as a Geometry entity a blank node identifier ... SHOULD
be used." Read on entities with a local or blank identifier: named ones use `#`, unnamed ones
`_:`. -/
def localIdsConvention (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => match env.uri.classify e.idOr with
    | .local => e.has (cs! "name")
    | .blank => true
    | _ => true) d.graph

/-- "any single-element arrays like "author": [{"@id": "#alice"}] SHOULD be unpacked to a single
value". -/
def singleArraysUnpacked (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (fun (_, j) => j.arrLen? != some 1) e) d.graph

/-- The terms a context value defines locally (object members other than keywords), and
whether it references the RO-Crate context. -/
def localTerms : Json → List (Str × Str)
  | .obj kvs => kvs.filterMap fun (k, v) =>
      if isPrefixL (cs! "@") k then none
      else match v with
        | .str iri => some (k, iri)
        | .obj m => match lookupL (cs! "@id") m with
          | some (.str iri) => some (k, iri)
          | _ => none
        | _ => none
  | .arr xs => xs.flatMap fun x => match x with
      | .obj kvs => kvs.filterMap fun (k, v) =>
          if isPrefixL (cs! "@") k then none
          else match v with
            | .str iri => some (k, iri)
            | .obj m => match lookupL (cs! "@id") m with
              | some (.str iri) => some (k, iri)
              | _ => none
            | _ => none
      | _ => []
  | _ => []

/-- The effective term map of a document: its local definitions first, then the referenced
RO-Crate context (when referenced). -/
def termMapOf (env : Env) (d : Doc) (k : Str) : Option Str :=
  match lookupL k (localTerms d.context) with
  | some iri => some iri
  | none => if contextByReference d then env.ctx k else none

/-- A key is defined: a term of the effective context, an absolute IRI, or a compact IRI whose
prefix is a term. -/
def termDefined (env : Env) (d : Doc) (k : Str) : Bool :=
  (termMapOf env d k).isSome ||
    (match splitFirst ':' k with
     | some (pre, rest) => isPrefixL (cs! "//") rest || (termMapOf env d pre).isSome
     | none => false)

/-- "Any additional terms (properties and types) from outside schema.org MUST be added as keys
to the @context in the RO-Crate JSON-LD (if not present)" and "to use an ad-hoc term in an
RO-Crate, the URI MUST be included in the local context". Every property key and every
`@type` value is defined. -/
def termsDefined (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) => allB (termDefined env d) (e.propKeys ++ e.types)) d.graph

/-- "To avoid duplicating the RO-Crate JSON-LD Context the @context: [] array form SHOULD be
used". (A document with local definitions uses an array containing the RO-Crate context
reference.) -/
def contextArrayForm (d : Doc) : Bool :=
  (localTerms d.context).isEmpty ||
    (match d.context with
     | .arr xs => anyB (fun j => j.getStr? == some roContextUri) xs
     | _ => false)

/-- "ad-hoc terms SHOULD also include definitions in the RO-Crate with at minimum: @id is an
absolute URI; @type of DefinedTerm, rdf:Property or rdfs:Class; name ...; description". Read
on entities with one of those types; "name and description SHOULD be duplicated using ...
rdfs:label and rdfs:comment" for rdf:Property and rdfs:Class. -/
def adHocDefinitions (env : Env) (d : Doc) : Bool :=
  allB (fun (e : Entity) =>
    !(e.hasType (cs! "DefinedTerm") || e.hasType (cs! "rdf:Property") ||
      e.hasType (cs! "rdfs:Class")) ||
    (env.uri.classify e.idOr == .absolute && e.has (cs! "name") &&
      (e.hasType (cs! "DefinedTerm") || e.hasType (cs! "rdf:Property") ||
        e.has (cs! "description") || e.has (cs! "rdfs:comment")))) d.graph

/-- The RDFS duplicates for rdf:Property / rdfs:Class definitions. -/
def adHocRdfsDuplicates (d : Doc) : Bool :=
  allB (fun (e : Entity) => !(e.hasType (cs! "rdf:Property") || e.hasType (cs! "rdfs:Class")) ||
    (e.has (cs! "rdfs:label") && e.has (cs! "rdfs:comment"))) d.graph

/-- "The saved RO-Crate JSON-LD SHOULD NOT include {@base: null} in its @context." -/
def noBaseNull (d : Doc) : Bool :=
  let objs := match d.context with
    | .obj kvs => [kvs]
    | .arr xs => xs.map Json.members
    | _ => []
  !anyB (fun (kvs : List (Str × Json)) => match lookupL (cs! "@base") kvs with
    | some .null => true | _ => false) objs

/-- "To check which RO-Crate version is used ..., clients SHOULD check the property conformsTo
on the RO-Crate Metadata Descriptor rather than the value of @context": the version a client
reads. -/
def crateVersion (d : Doc) : Option Str :=
  match findDescriptor d with
  | some m => (m.refs (cs! "conformsTo")).find? isVersionedSpecUri |>.bind
      (dropPrefixL specUriPrefix)
  | none => none

/-! ## APPENDIX: Implementation notes (BagIt, ELN) -/

/-- A BagIt bag as seen by the implementation notes: the file tree under the bag base directory
(files without, directories with a trailing `/`), the paths listed in the payload manifest,
the paths listed in the tag manifest, and the text of `bagit.txt`. -/
structure Bag where
  tree : FileTree
  manifest : List Str
  tagManifest : List Str := []
  bagitTxt : Str := []

/-- "The Bag declaration bagit.txt MUST be present". -/
def bagDeclared (b : Bag) : Bool := memL (cs! "bagit.txt") b.tree

/-- "The BagIt manifest file MUST list the checksum of all payload files in data/ and its
subdirectories. Where data/ is also the RO-Crate Root the manifest therefore MUST include
ro-crate-metadata.json". -/
def bagManifestComplete (b : Bag) : Bool :=
  allB (fun p => !isPrefixL (cs! "data/") p || isSuffixL (cs! "/") p || memL p b.manifest) b.tree

/-- The RO-Crate inside the bag: `data/` is the RO-Crate Root, so `data/ro-crate-metadata.json`
must be present ("RO-Crate Metadata File MUST be present"). -/
def bagHasCrate (b : Bag) : Bool := memL (cs! "data/ro-crate-metadata.json") b.tree

/-- "The file SHOULD have this fixed content in UTF-8". -/
def bagitTxtContent : Str := cs! "BagIt-version: 1.0\nTag-File-Character-Encoding: UTF-8\n"

/-- The SHOULD/RECOMMENDED parts: fixed `bagit.txt` content, `manifest-sha512.txt` present,
the tag manifest lists `manifest-sha512.txt`. -/
def bagRecommended (b : Bag) : Bool :=
  (b.bagitTxt == bagitTxtContent || b.bagitTxt == cs! "BagIt-version: 1.0\nTag-File-Character-Encoding: UTF-8") &&
    memL (cs! "manifest-sha512.txt") b.tree && memL (cs! "manifest-sha512.txt") b.tagManifest

/-- The manifest of `find data -type f`: every file under `data/`. -/
def bagManifestOf (tree : FileTree) : List Str :=
  tree.filter fun p => isPrefixL (cs! "data/") p && !isSuffixL (cs! "/") p

/-- `memL` is list membership. -/
theorem memL_iff (x : Str) (l : List Str) : memL x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memL]
  | cons y ys ih => simp [memL, ih]

/-- `allB` is `List.all`. -/
theorem allB_eq_all {α : Type} (p : α → Bool) (l : List α) : allB p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [allB, List.all, ih]

/-- The generated manifest is complete ("Creating the manifest file without using BagIt
tools/libraries can be done using the equivalent of: find data -type f ..."). -/
theorem bagManifestOf_complete (tree : FileTree) :
    bagManifestComplete ⟨tree, bagManifestOf tree, [], []⟩ = true := by
  unfold bagManifestComplete
  rw [allB_eq_all, List.all_eq_true]
  intro x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true', memL_iff, bagManifestOf, List.mem_filter]
  by_cases h1 : isPrefixL (cs! "data/") x = true
  · by_cases h2 : isSuffixL (cs! "/") x = true
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨hx, by simp [h1, h2]⟩
  · exact Or.inl (Or.inl (by simpa using h1))

/-- "An “ELN” archive ... is a ZIP file that contains a folder, and this folder is the RO-Crate
Root containing the ro-crate-metadata.json file": the single top-level folder of the archive
when it contains the metadata file. -/
def elnRoot (zipTree : FileTree) : Option Str :=
  let tops := dedupL (zipTree.filterMap fun p => match splitFirst '/' p with
    | some (a, _) => some (a ++ ['/'])
    | none => some p)
  match tops with
  | [t] => if isSuffixL (cs! "/") t && memL (t ++ metadataFileName) zipTree then some t else none
  | _ => none

end Owl2Verify.SemWeb.Full.RoCrate
