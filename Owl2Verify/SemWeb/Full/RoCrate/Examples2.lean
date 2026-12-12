import Owl2Verify.SemWeb.Full.RoCrate.Examples1
/-!
  Owl2Verify.SemWeb.Full.RoCrate.Examples2

  The examples of the appendices "RO-Crate JSON-LD", "Handling relative URI references" and
  "Implementation notes", and of the procedures (retrieving a crate, identifiers of referenced
  crates, conversions, file paths), checked against the translation. Expected values are the
  outputs printed in the specification.
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## APPENDIX: RO-Crate JSON-LD -/

/-- The overall structure: descriptor, root, two Data Entities and two contextual entities;
the data entities are linked from the root; "The order of the @graph array is not
significant": reversing the graph finds the same root. -/
theorem jsonld_overview :
    ((parseDoc jsonldOverview).map fun d =>
      ((dataEntities {} d).map Entity.idOr, dataEntitiesLinked {} d, rootId d,
        rootId { d with graph := d.graph.reverse })) =
    some ([cs! "./", cs! "data1.txt", cs! "data2.txt"], true, some (cs! "./"), some (cs! "./")) := by
  decide +kernel

/-- "The above is equivalent to the following JSON-LD using an embedded context": both
documents expand to the same JSON-LD. -/
theorem jsonld_by_value_equivalent :
    (match parseDoc jsonldByRef, parseDoc jsonldByValue with
     | some a, some b => expandDoc {} none a == expandDoc {} none b
     | _, _ => false) = true := by decide +kernel

/-- The embedded form is not "by reference" (the strict reading of "RO-Crate Structure"), but is
accepted by the appendix's reading ("by reference ... or by value"); Observation 1. -/
theorem jsonld_by_value_context :
    ((parseDoc jsonldByValue).map fun d => [contextByReference d, contextByRefOrValue d]) =
    some [false, true] := by decide +kernel

/-- "Extending RO-Crate": the example is not JSON as printed (a trailing comma in the
`@context` array); repaired, the extension term is defined locally in the array form, and the
DefinedTerm has an absolute `@id` and a name. -/
theorem jsonld_extend :
    (parseJson jsonldExtend).isNone = true ∧
    ((parseDoc (repairCommas false jsonldExtend)).map fun d =>
      [termsDefined {} d, contextArrayForm d, adHocDefinitions {} d,
       termMapOf {} d (cs! "interviewee") == some (cs! "http://purl.org/ontology/bibo/interviewee")]) =
    some [true, true, true, true] := by decide +kernel

/-- An undefined term breaks "MUST be added as keys to the @context"; a compact IRI with a
defined prefix (`rdfs:label`) and an absolute IRI key are defined. -/
theorem jsonld_undefined_term :
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\", \"education\": \"primary\"}")).map
      fun d => termsDefined {} d) = some false ∧
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\", \"rdfs:label\": \"x\", \"http://example.com/p\": \"y\"}")).map
      fun d => termsDefined {} d) = some true := by decide +kernel

/-- The CPM example declares RO-Crate 1.1 on its descriptor ("clients SHOULD check the property
conformsTo on the RO-Crate Metadata Descriptor rather than the value of @context"). -/
theorem jsonld_cpm_version : ((parseDoc jsonldCpm).bind crateVersion) = some (cs! "1.1") := by
  decide +kernel

/-! ## APPENDIX: Handling relative URI references -/

/-- Converting from Attached to Detached: with base
`https://about.workflowhub.eu/Workflow-RO-Crate/1.0/ro-crate-metadata.json`, the identifiers
become those of the printed output ("Notice how identifiers like ro-crate-metadata.json, ./,
index.html and example/ have been translated to absolute URIs"; "will also expand any #-based
local identifiers"). -/
theorem rel_absolutize :
    let b := cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/ro-crate-metadata.json"
    [cs! "ro-crate-metadata.json", cs! "./", cs! "index.html", cs! "example/",
      cs! "#include-ComputationalWorkflow"].map (resolve b) =
    [cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/ro-crate-metadata.json",
     cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/",
     cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/index.html",
     cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/example/",
     cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/ro-crate-metadata.json#include-ComputationalWorkflow"] ∧
    ((parseJson relHashExpanded).bind fun j => (j.get? (cs! "@id")).bind Json.getStr?) =
      some (resolve b (cs! "#include-ComputationalWorkflow")) := by decide +kernel

/-- Observation 2: after the Attached-to-Detached conversion the descriptor's `@id` is absolute
(as in the printed output), so the algorithm of "Finding the Root Data Entity", which compares
`@id` with `ro-crate-metadata.json`, finds no root, and the rule "the identifier
ro-crate-metadata.json MUST be used within the RO-Crate JSON-LD" fails; the SPARQL query (a
substring filter) still finds the root. -/
theorem rel_absolutize_doc :
    ((parseDoc relFlattened).map fun d =>
      let d' := absolutize (cs! "http://example.com/c/ro-crate-metadata.json") d
      (rootId d, rootId d', descriptorIdExact d', sparqlRoots (toTriples {} none d'))) =
    some (some (cs! "./"), none, false,
      [(.iri (cs! "http://example.com/c/"), .iri (cs! "http://example.com/c/ro-crate-metadata.json"))]) := by
  decide +kernel

/-- "Flattening JSON-LD from nested JSON": the nested input is not JSON as printed (a trailing
comma after the `data1.txt` description; Observation 10); with it removed, flattening gives
the printed flat graph (up to order, "actual order in @graph may differ"). -/
theorem rel_flatten :
    (parseJson relNested).isNone = true ∧
    (match parseJson (repairCommas false relNested), parseDoc relFlattened with
     | some j, some out => sameGraph (flattenToDoc (.str roContextUri) j).graph out.graph
     | _, _ => false) = true := by decide +kernel

/-- "Expanding/parsing JSON-LD keeping relative referencing": with `{"@base": null}` the
expansion is exactly the printed expanded form, relative references kept. -/
theorem rel_expand_base_null :
    (match parseDoc relBaseNullIn, parseJson relBaseNullOut with
     | some d, some out => expandDoc {} none d == out
     | _, _ => false) = true := by decide +kernel

/-- The `@base` set in a document's context, if any. -/
def contextBase (d : Doc) : Option Str :=
  let objs := match d.context with
    | .obj kvs => [kvs]
    | .arr xs => xs.map Json.members
    | _ => []
  (objs.filterMap fun (kvs : List (Str × Json)) => (lookupL (cs! "@base") kvs).bind Json.getStr?).head?

/-- An IRI triple. -/
def tI (s p o : Str) : Triple := ⟨.iri s, p, .iri o⟩

/-- "Parsing as RDF with a different RO-Crate Root": with `@base` `http://example.com/crate255/`
the triples include all six printed ones. -/
theorem rel_triples_255 :
    ((parseDoc relBase255).map fun d =>
      let ts := toTriples {} (contextBase d) d
      [tI (cs! "http://example.com/crate255/ro-crate-metadata.json")
          (cs! "http://purl.org/dc/terms/conformsTo") (cs! "https://w3id.org/ro/crate/1.2"),
       tI (cs! "http://example.com/crate255/ro-crate-metadata.json")
          (cs! "http://schema.org/about") (cs! "http://example.com/crate255/"),
       ⟨.iri (cs! "http://example.com/crate255/"), cs! "http://schema.org/name",
          .lit (cs! "Example RO-Crate") (xsdNs ++ cs! "string")⟩,
       tI (cs! "http://example.com/crate255/") (cs! "http://schema.org/hasPart")
          (cs! "http://example.com/crate255/data1.txt"),
       tI (cs! "http://example.com/crate255/") (cs! "http://schema.org/hasPart")
          (cs! "http://example.com/crate255/subfolder/"),
       ⟨.iri (cs! "http://example.com/crate255/data1.txt"), cs! "http://schema.org/description",
          .lit (cs! "One of hopefully many Data Entities") (xsdNs ++ cs! "string")⟩].all
        fun t => ts.contains t) = some true := by decide +kernel

/-- The SPARQL query of "Finding RO-Crate Root in RDF triple stores" finds the root of that
graph, independent of the base. -/
theorem rel_sparql_255 :
    ((parseDoc relBase255).map fun d => sparqlRoots (toTriples {} (contextBase d) d)) =
    some [(.iri (cs! "http://example.com/crate255/"),
      .iri (cs! "http://example.com/crate255/ro-crate-metadata.json"))] := by decide +kernel

/-- "Establishing a base URI inside a ZIP file": with the arcp base the two printed triples are
generated. -/
theorem rel_triples_arcp :
    ((parseDoc relArcp).map fun d =>
      let ts := toTriples {} (contextBase d) d
      [tI (cs! "arcp://uuid,b7749d0b-0e47-5fc4-999d-f154abe68065/ro-crate-metadata.json")
          (cs! "http://schema.org/about") (cs! "arcp://uuid,b7749d0b-0e47-5fc4-999d-f154abe68065/"),
       tI (cs! "arcp://uuid,b7749d0b-0e47-5fc4-999d-f154abe68065/") (cs! "http://schema.org/hasPart")
          (cs! "arcp://uuid,b7749d0b-0e47-5fc4-999d-f154abe68065/data1.txt")].all
        fun t => ts.contains t) = some true := by decide +kernel

/-- "Relativizing absolute URIs within RO-Crate Root": the input is not JSON as printed (a
trailing comma after `about`); repaired, relativizing against `http://example.com/crate415/`
gives the printed graph (up to order). -/
theorem rel_relativize :
    (parseJson rel415In).isNone = true ∧
    (match parseDoc (repairCommas false rel415In), parseDoc rel415Out with
     | some d, some out => sameGraph (relativizeDoc (cs! "http://example.com/crate415/") d).graph
         out.graph
     | _, _ => false) = true := by decide +kernel

/-- The warning: "http://example.com/crate255/other.txt would become ../create255/other.txt".
The relativization gives `../crate255/other.txt` (the printed `create255` is a typo,
Observation 20). -/
theorem rel_relativize_warning :
    relativize (cs! "http://example.com/crate415/") (cs! "http://example.com/crate255/other.txt") =
    cs! "../crate255/other.txt" := by decide +kernel

/-- Observation 21: the relativizing example uses `"@context": "https://w3id.org/ro/crate/1.2"`
(the specification's permalink, not its context `.../1.2/context`), so it does not use the
RO-Crate JSON-LD Context by reference. -/
theorem rel_415_context : ((parseDoc rel415Out).map contextByReference) = some false := by
  decide +kernel

/-- "Establishing absolute URI for RO-Crate Root": after the redirect, `index.html` resolves
against the final location, "rather than https://w3id.org/ro/crate/1.0/index.html". -/
theorem rel_redirect_base :
    let r : Response :=
      { url := cs! "https://www.researchobject.org/ro-crate/1.0/ro-crate-metadata.jsonld",
        body := .other }
    resolve (baseAfterRedirects r) (cs! "index.html") =
      cs! "https://www.researchobject.org/ro-crate/1.0/index.html" ∧
    resolve (cs! "https://w3id.org/ro/crate/1.0/crate") (cs! "index.html") ≠
      resolve (baseAfterRedirects r) (cs! "index.html") := by decide +kernel

/-- Converting Detached to Attached (snapshot): with `./` as the new root `@id`, the old
absolute `@id` becomes the root's `identifier` and the descriptor follows. -/
theorem rel_snapshot :
    ((frag rootMinimalDoi).map fun d =>
      let d' := snapshotToAttached true d
      (rootId d', (findRoot d').bind fun r => r.str? (cs! "identifier"))) =
    some (some (cs! "./"), some (cs! "https://doi.org/10.4225/59/59672c09f4a4b")) := by
  decide +kernel

/-- The fork steps: `isBasedOn` the previous identifier, no `datePublished`, a new author. -/
theorem rel_fork :
    ((frag rootMinimalDoi).map fun d =>
      let d' := forkOf (cs! "https://orcid.org/0000-0002-1825-0097") (snapshotToAttached true d)
      ((findRoot d').map fun r => (r.refs (cs! "isBasedOn"), r.has (cs! "datePublished"),
        r.refs (cs! "author")))) =
    some (some ([cs! "https://doi.org/10.4225/59/59672c09f4a4b"], false,
      [cs! "https://orcid.org/0000-0002-1825-0097"])) := by decide +kernel

/-- Saving Web-based Data Entities: a web File listed by the root gets a local path from its
last segment, keeps its old `@id` as `contentUrl`; one with `localPath` uses it. -/
theorem rel_localize :
    ((crateOf (cs! "http://example.com/c/") (cs! "{\"@id\": \"http://example.com/c/\", \"@type\": \"Dataset\", \"hasPart\": [{\"@id\": \"https://zenodo.org/record/3541888/files/ro-crate-1.0.0.pdf\"}, {\"@id\": \"http://example.com/x/a%20b.csv\"}]}, " ++
        dataLocalPath ++ cs! ", {\"@id\": \"http://example.com/x/a%20b.csv\", \"@type\": \"File\"}")).map
      fun d => (localizePlan {} d,
        ((localize {} d).byId (cs! "docs/ro-crate-1.0.0.pdf")).bind fun e => e.str? (cs! "contentUrl"))) =
    some ([(cs! "https://zenodo.org/record/3541888/files/ro-crate-1.0.0.pdf", cs! "docs/ro-crate-1.0.0.pdf"),
           (cs! "http://example.com/x/a%20b.csv", cs! "a%20b.csv")],
      some (cs! "https://zenodo.org/record/3541888/files/ro-crate-1.0.0.pdf")) := by decide +kernel

/-! ## Encoding file paths in @ids -/

/-- "a File Data Entity from the Windows path Results and Diagrams\almost-50%.png becomes "@id":
"Results%20and%20Diagrams/almost-50%25.png"", and back. -/
theorem path_encoding :
    windowsPathToId (cs! "Results and Diagrams\\almost-50%.png") =
      cs! "Results%20and%20Diagrams/almost-50%25.png" ∧
    percentDecode (cs! "Results%20and%20Diagrams/almost-50%25.png") =
      some (cs! "Results and Diagrams/almost-50%.png") := by decide +kernel

/-- ""@id": "面试.mp4" is preferred over the equivalent "@id": "%E9%9D%A2%E8%AF%95.mp4"": the two
decode to the same path; only the escaped one is flagged by the SHOULD. -/
theorem path_iri :
    percentDecode (cs! "%E9%9D%A2%E8%AF%95.mp4") = percentDecode (cs! "面试.mp4") ∧
    hasNonAsciiEscape (cs! "%E9%9D%A2%E8%AF%95.mp4") = true ∧
    hasNonAsciiEscape (cs! "面试.mp4") = false ∧
    windowsPathToId (cs! "面试.mp4") = cs! "面试.mp4" := by decide +kernel

/-- Identifier classification: absolute, relative, `#` local, blank node. -/
theorem id_kinds :
    [cs! "https://orcid.org/0000-0002-1825-0097", cs! "data.csv", cs! "./", cs! "#alice",
      cs! "_:Geometry-1", cs! "arcp://uuid,b7749d0b-0e47-5fc4-999d-f154abe68065/"].map classify =
    [.absolute, .relative, .relative, .local, .blank, .absolute] ∧
    validUriRef (cs! "Results and Diagrams/x.png") = false ∧
    validUriRef (cs! " http://schema.org/CompletedActionStatus") = false := by decide +kernel

/-- Versioned permalinks: the specification URI is one, its context and the generic profile are
not. -/
theorem spec_uris :
    [roSpecUri, roContextUri, genericProfileUri, cs! "https://w3id.org/ro/crate/1.1"].map
      isVersionedSpecUri = [true, false, false, true] := by decide +kernel

/-! ## Referenced crates: identifiers and retrieval -/

/-- A minimal crate B with root `./`. -/
def crateBDot : Doc :=
  ⟨.str roContextUri, [[(cs! "@id", .str metadataFileName),
     (cs! "about", .obj [(cs! "@id", .str dotSlash)])],
    [(cs! "@id", .str dotSlash), (cs! "@type", .str (cs! "Dataset"))]], [], true⟩

/-- B with a declared persistent identifier. -/
def crateBPid : Doc :=
  ⟨.str roContextUri, [[(cs! "@id", .str metadataFileName),
     (cs! "about", .obj [(cs! "@id", .str dotSlash)])],
    [(cs! "@id", .str dotSlash), (cs! "@type", .str (cs! "Dataset")),
     (cs! "identifier", .obj [(cs! "@id", .str (cs! "https://pid.example.com/another-crate/"))])]],
    [], true⟩

/-- "Determining entity identifier for a referenced RO-Crate": the persistent identifier case;
step 1 (nested folder); step 3 (the printed example: root `./` in
`http://example.com/another-crate/ro-crate-metadata.json` gives
`http://example.com/another-crate/`, with `sdDatePublished` when there is no cite-as); step 3
refused for a metadata URL with another name; step 4 (arcp with the UUID, needing a metadata
document or distribution). -/
theorem ref_ids :
    let all : Str → Bool := fun _ => true
    let none' : Str → Bool := fun _ => false
    determineRefId all none' true crateBPid (.web (cs! "http://x/ro-crate-metadata.json")) =
      { id := cs! "https://pid.example.com/another-crate/" } ∧
    determineRefId all none' true crateBDot (.nested (cs! "another-crate/")) =
      { id := cs! "another-crate/" } ∧
    determineRefId all none' false crateBDot
        (.web (cs! "http://example.com/another-crate/ro-crate-metadata.json")) =
      { id := cs! "http://example.com/another-crate/", needsSdDatePublished := true } ∧
    (determineRefId all none' false crateBDot
        (.web (cs! "http://example.com/another-crate/index.json"))).needsDocOrDistribution = true ∧
    determineRefId none' none' false crateBDot (.offline (cs! "b7749d0b-0e47-5fc4-999d-f154abe68065")) =
      { id := cs! "arcp://uuid,b7749d0b-0e47-5fc4-999d-f154abe68065/",
        needsDocOrDistribution := true } := by decide +kernel

/-- The minimal document as a JSON text (for Web bodies). -/
def minimalCrateText : Str :=
  cs! "{\"@context\": \"https://w3id.org/ro/crate/1.2/context\", \"@graph\": [{\"@id\": \"ro-crate-metadata.json\", \"@type\": \"CreativeWork\", \"about\": {\"@id\": \"./\"}}, {\"@id\": \"./\", \"@type\": \"Dataset\"}]}"

/-- The Web of the Signposting example: the DOI redirects to an HTML landing page with
`Link: <https://workflowhub.eu/workflows/120/ro_crate?version=5>; rel="item";
type="application/zip"; profile="https://w3id.org/ro/crate"`; the archive holds the crate. -/
def webSignposting : Web where
  get u _ :=
    if u == cs! "https://doi.org/10.48546/workflowhub.workflow.120.5" then
      some { url := cs! "https://workflowhub.eu/workflows/120?version=5",
             links := [{ target := cs! "https://workflowhub.eu/workflows/120/ro_crate?version=5",
                         rel := cs! "item", type := some (cs! "application/zip"),
                         profile := some genericProfileUri }],
             body := .html }
    else if u == cs! "https://workflowhub.eu/workflows/120/ro_crate?version=5" then
      some { url := u, body := .zip [(metadataFileName, .json minimalCrateText)] }
    else none

/-- The Web of the content-negotiation and heuristic examples: the permalink negotiates to the
metadata file; without negotiation it redirects to an HTML page next to the metadata file. -/
def webConneg (negotiates : Bool) : Web where
  get u acc :=
    if u == cs! "https://w3id.org/workflowhub/workflow-ro-crate/1.0" then
      if acc == some roCrateAccept && negotiates then
        some { url := cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/ro-crate-metadata.json",
               body := .json minimalCrateText }
      else some { url := cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/index.html",
                  body := .html }
    else if u == cs! "https://about.workflowhub.eu/Workflow-RO-Crate/1.0/ro-crate-metadata.json" then
      some { url := u, body := .json minimalCrateText }
    else none

/-- The DataCite tip: content negotiation returns JSON-LD that does not describe an RO-Crate. -/
def webDataCite : Web where
  get u acc :=
    if u == cs! "https://doi.org/10.1234/x" && acc.isSome then
      some { url := u, body := .json (cs! "{\"@context\": \"http://schema.org\", \"@graph\": [{\"@id\": \"https://doi.org/10.1234/x\", \"@type\": \"Dataset\"}]}") }
    else if u == cs! "https://doi.org/10.1234/x" then some { url := u, body := .html }
    else none

/-- "Retrieving an RO-Crate": Signposting to a ZIP (steps 1, 5, 7); content negotiation (step
2); the heuristic fallback (step 4) when negotiation is not supported; a document without a
Root Data Entity is rejected (step 7, the DataCite tip). -/
theorem retrieve_examples :
    ((retrieveCrate webSignposting (cs! "https://doi.org/10.48546/workflowhub.workflow.120.5")).bind
      rootId) = some (cs! "./") ∧
    ((retrieveCrate (webConneg true) (cs! "https://w3id.org/workflowhub/workflow-ro-crate/1.0")).bind
      rootId) = some (cs! "./") ∧
    ((retrieveCrate (webConneg false) (cs! "https://w3id.org/workflowhub/workflow-ro-crate/1.0")).bind
      rootId) = some (cs! "./") ∧
    (retrieveCrate webDataCite (cs! "https://doi.org/10.1234/x")).isNone = true := by
  decide +kernel

/-- ZIP with a single folder, and a BagIt archive (single folder with `bagit.txt`, the crate in
`data/`). -/
theorem retrieve_archives :
    let w : Web := { get := fun _ _ => none }
    ((extractMetadata w (.zip [(cs! "folder1/ro-crate-metadata.json", .json minimalCrateText)])).bind
      acceptCandidate).isSome = true ∧
    ((extractMetadata w (.zip [(cs! "folder1/bagit.txt", .other),
        (cs! "folder1/data/ro-crate-metadata.json", .json minimalCrateText)])).bind
      acceptCandidate).isSome = true ∧
    (extractMetadata { w with bagChecksumsOk := fun _ => false }
      (.zip [(cs! "folder1/bagit.txt", .other),
        (cs! "folder1/data/ro-crate-metadata.json", .json minimalCrateText)])).isNone = true := by
  decide +kernel

/-- "It is NOT RECOMMENDED to resolve a relative root identifier if the metadata document was
retrieved from a URI that does not end with ...". -/
theorem metadata_url_names :
    [cs! "http://e.com/a/ro-crate-metadata.json", cs! "http://e.com/a/v1-ro-crate-metadata.json",
      cs! "http://e.com/a/ro-crate-metadata.jsonld", cs! "http://e.com/a/index.html",
      cs! "http://e.com/a/-ro-crate-metadata.json"].map metadataUrlOk =
    [true, true, true, false, false] := by decide +kernel

/-- The note of "Finding RO-Crate Root in RDF triple stores": in a crate that references
another crate's metadata document (with `about`), the query returns two results, while the
algorithm of "Finding the Root Data Entity" returns one root. -/
theorem sparql_multiple :
    let d : Doc := ⟨.str roContextUri,
      [[(cs! "@id", .str metadataFileName), (cs! "about", .obj [(cs! "@id", .str dotSlash)])],
       [(cs! "@id", .str dotSlash), (cs! "@type", .str (cs! "Dataset"))],
       [(cs! "@id", .str (cs! "http://example.com/b/ro-crate-metadata.json")),
        (cs! "about", .obj [(cs! "@id", .str (cs! "http://example.com/b/"))])],
       [(cs! "@id", .str (cs! "http://example.com/b/")), (cs! "@type", .str (cs! "Dataset"))]],
      [], true⟩
    ((sparqlRoots (toTriples {} (some (cs! "http://example.com/a/")) d)).length, rootId d) =
    (2, some (cs! "./")) := by decide +kernel

/-! ## APPENDIX: Implementation notes -/

/-- The BagIt example: `bagit.txt` present, the manifest lists the three payload files of the
printed manifest (including `data/ro-crate-metadata.json`), the tag manifest lists
`manifest-sha512.txt`, and `bagit.txt` has the fixed content. -/
theorem bagit_example :
    let b : Bag :=
      { tree := [cs! "bagit.txt", cs! "bag-info.txt", cs! "manifest-sha512.txt",
          cs! "tagmanifest-sha512.txt", cs! "data/", cs! "data/ro-crate-metadata.json",
          cs! "data/chipseq_20200910.json", cs! "data/results/", cs! "data/results/pipeline_info/",
          cs! "data/results/pipeline_info/design_reads.csv"],
        manifest := [cs! "data/ro-crate-metadata.json", cs! "data/chipseq_20200910.json",
          cs! "data/results/pipeline_info/design_reads.csv"],
        tagManifest := [cs! "bag-info.txt", cs! "manifest-sha512.txt"],
        bagitTxt := bagitTxtContent }
    [bagDeclared b, bagManifestComplete b, bagHasCrate b, bagRecommended b] =
      [true, true, true, true] ∧
    bagManifestComplete { b with manifest := b.manifest.tail } = false := by decide +kernel

/-- ELN: "look for the only folder present at root directory of the ZIP archive". -/
theorem eln_root :
    elnRoot [cs! "my-eln/", cs! "my-eln/ro-crate-metadata.json", cs! "my-eln/data.csv"] =
      some (cs! "my-eln/") ∧
    elnRoot [cs! "a/ro-crate-metadata.json", cs! "b/x"] = none := by decide +kernel

/-- Observation 22: the "Referencing external files" entity has an extra closing brace (not
JSON), and the data entity of "wrapping a BagIt bag" has no `@type` ("The entity MUST have a
@type"); the repository-specific identifiers are two objects without a comma. -/
theorem impl_examples :
    (parseJson implFetch).isNone = true ∧
    ((crateOf (cs! "./") (cs! "{\"@id\": \"./\", \"@type\": \"Dataset\", \"hasPart\": [{\"@id\": \"bag1/data/example.txt\"}]}, {\n  \"@id\": \"bag1/data/example.txt\",\n  \"name\": \"Example file\"\n}")).map
      allHaveType) = some false ∧
    (frag implRepoIds).isNone = true := by decide +kernel

/-! ## Web behaviour and website links -/

/-- The cite-as of the Signposting example leads to a downloadable crate; the landing page is
not directly downloadable as a File; the profile URI of the content-negotiation Web resolves
to HTML. -/
theorem web_checks :
    citeAsDownloadable webSignposting (cs! "https://doi.org/10.48546/workflowhub.workflow.120.5") = true ∧
    directlyDownloadable webSignposting
      [(cs! "@id", .str (cs! "https://doi.org/10.48546/workflowhub.workflow.120.5")),
       (cs! "@type", .str (cs! "File"))] = false ∧
    profileUriHumanReadable (webConneg true) (cs! "https://w3id.org/workflowhub/workflow-ro-crate/1.0") = true := by
  decide +kernel

/-- The website links the term `interviewee` to its `sameAs` page, not to the context IRI. -/
theorem website_sameAs :
    ((parseDoc (repairCommas false jsonldExtend)).bind fun d => termLinkTarget {} d (cs! "interviewee")) =
    some (cs! "http://neologism.ecs.soton.ac.uk/bibo.html#interviewee") := by decide +kernel

/-- Round trip: relativizing against the base after absolutizing gives the original graph back
(the two directions of "Converting from Attached to Detached" and "Relativizing absolute URIs
within RO-Crate Root"). -/
theorem rel_roundtrip :
    ((parseDoc relFlattened).map fun d =>
      sameGraph (relativizeDoc (cs! "http://example.com/c/")
        (absolutize (cs! "http://example.com/c/ro-crate-metadata.json") d)).graph d.graph) =
    some true := by decide +kernel

end Owl2Verify.SemWeb.Full.RoCrate
