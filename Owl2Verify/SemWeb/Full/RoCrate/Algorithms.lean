import Owl2Verify.SemWeb.Full.RoCrate.Rdf
/-!
  Owl2Verify.SemWeb.Full.RoCrate.Algorithms

  The procedures of RO-Crate 1.2 other than "Finding the Root Data Entity" (which is in
  `Model.lean`):

  * "Retrieving an RO-Crate" (seven steps), over an abstract Web (`Web`: HTTP GET after
    redirects, with or without content negotiation, Link headers, ZIP/BagIt bodies; BagIt
    checksum verification is a parameter);
  * "Determining entity identifier for a referenced RO-Crate" (four steps);
  * "Converting from Attached to Detached RO-Crate Package" (`absolutize`), "Converting from
    Detached to Attached" (`snapshotToAttached`, `forkOf`, the path plan of "a possible
    algorithm" to save Web-based Data Entities), "Relativizing absolute URIs within RO-Crate
    Root" (`relativizeDoc`);
  * "Flattening JSON-LD from nested JSON" (`flattenNode`, simplified JSON-LD flattening);
  * "Establishing absolute URI for RO-Crate Root" (`baseAfterRedirects`).
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## An abstract Web -/

/-- A response body. -/
inductive Body where
  | json (text : Str)
  | html
  | zip (entries : List (Str × Body))
  | other

/-- A Link header (RFC 8288): target, `rel`, `type`, `profile`. -/
structure Link where
  target : Str
  rel : Str
  type : Option Str := none
  profile : Option Str := none

/-- A response after following HTTP redirects: the final URL, the Link headers, the body. -/
structure Response where
  url : Str
  links : List Link := []
  body : Body

/-- The Web as an RO-Crate consumer sees it: `get uri accept` follows redirects (with the
`Accept` header when given) and returns the final response; `bagChecksumsOk` verifies the
checksums of a BagIt folder (a parameter; hash functions are not modelled). -/
structure Web where
  get : Str → Option Str → Option Response
  bagChecksumsOk : List (Str × Body) → Bool := fun _ => true

/-- The RO-Crate media type with profile ("application/ld+json;profile=https://w3id.org/ro/crate"). -/
def roCrateAccept : Str := cs! "application/ld+json;profile=https://w3id.org/ro/crate"

/-- Step 5 and 6 of "Retrieving an RO-Crate": the metadata document inside a body. A ZIP gives
its `ro-crate-metadata.json`, or that of its single folder; a BagIt archive (a single folder
with `bagit.txt`) gives `data/ro-crate-metadata.json` of that folder after the checksums are
verified. -/
def extractMetadata (w : Web) : Body → Option Str
  | .json t => some t
  | .zip entries =>
    match lookupL metadataFileName entries with
    | some (.json t) => some t
    | _ =>
      let folders := dedupL (entries.filterMap fun (p, _) =>
        (splitFirst '/' p).map fun (a, _) => a ++ ['/'])
      match folders with
      | [f] =>
        if (lookupL (f ++ cs! "bagit.txt") entries).isSome then
          if w.bagChecksumsOk entries then
            match lookupL (f ++ cs! "data/" ++ metadataFileName) entries with
            | some (.json t) => some t
            | _ => none
          else none
        else match lookupL (f ++ metadataFileName) entries with
          | some (.json t) => some t
          | _ => none
      | _ => none
  | _ => none

/-- Step 7: "If the returned/extracted document is valid JSON-LD and has a Root Data Entity,
this is the RO-Crate Metadata File." -/
def acceptCandidate (t : Str) : Option Doc :=
  match parseDoc t with
  | some d => if (findRoot d).isSome then some d else none
  | none => none

/-- The Link targets of step 1, in order of preference: links with the RO-Crate profile first;
`describedby` (a metadata document) and `item` (an archive). -/
def signpostTargets (r : Response) : List Str :=
  let good := r.links.filter fun l => l.rel == cs! "describedby" || l.rel == cs! "item"
  let pref := good.filter fun l => l.profile == some genericProfileUri
  let rest := good.filter fun l => l.profile != some genericProfileUri
  (pref ++ rest).map fun l => resolve r.url l.target

/-- Fetch a URI and accept the metadata document it yields. -/
def fetchCandidate (w : Web) (u : Str) (accept : Option Str) : Option Doc :=
  match w.get u accept with
  | some r => (extractMetadata w r.body).bind acceptCandidate
  | none => none

/-- First success of a list of attempts. -/
def firstSome {α : Type} : List (Option α) → Option α
  | [] => none
  | some x :: _ => some x
  | none :: rest => firstSome rest

/-- "Retrieving an RO-Crate": 1. after redirects without content negotiation, Signposting
(`describedby` / `item`, preferring the RO-Crate profile); the resolved resource itself if it
is already a crate; 2. content negotiation for the RO-Crate media type; 3. (those may fail or
return HTML); 4. the heuristic `./ro-crate-metadata.json` from the resolved URI; 5./6. ZIP and
BagIt extraction (in `extractMetadata`); 7. acceptance test (`acceptCandidate`). -/
def retrieveCrate (w : Web) (uri : Str) : Option Doc :=
  let plain := w.get uri none
  let step1 : List (Option Doc) := match plain with
    | some r => (signpostTargets r).map (fun t => fetchCandidate w t none) ++
        [(extractMetadata w r.body).bind acceptCandidate]
    | none => []
  let step2 : List (Option Doc) := [fetchCandidate w uri (some roCrateAccept)]
  let step4 : List (Option Doc) := match plain with
    | some r => [fetchCandidate w (resolve r.url (cs! "./ro-crate-metadata.json")) none]
    | none => []
  firstSome (step1 ++ step2 ++ step4)

/-- "How to retrieve a Profile Crate": "follow the approaches of retrieving an RO-Crate". -/
def retrieveProfileCrate (w : Web) (profileUri : Str) : Option Doc := retrieveCrate w profileUri

/-! ## Determining entity identifier for a referenced RO-Crate -/

/-- Where the referenced crate B is. -/
inductive BLocation where
  /-- B is a nested folder of an Attached crate A (relative path such as `another-crate/`). -/
  | nested (relPath : Str)
  /-- B's metadata document was retrieved from this URL. -/
  | web (metadataUrl : Str)
  /-- B is not on the Web (in a ZIP or a local file system); a fresh UUID is available. -/
  | offline (uuid : Str)

/-- The identifier chosen for B in A, and what A must or should add. -/
structure RefId where
  id : Str
  /-- "the timestamp property sdDatePublished SHOULD be included". -/
  needsSdDatePublished : Bool := false
  /-- "the referenced RO-Crate entity MUST either declare a referenced metadata document or
  distribution". -/
  needsDocOrDistribution : Bool := false
  deriving DecidableEq, Repr

/-- B's declared persistent identifier: the root's `identifier` when it is an absolute URI
string or reference ("If the referenced RO-Crate B has an identifier declared as B's Root Data
Entity identifier"). -/
def declaredIdentifier (b : Doc) : Option Str :=
  match findRoot b with
  | some r => ((r.vals (cs! "identifier")).filterMap fun j =>
      match j.refId? with
      | some u => if isAbsoluteUri u then some u else none
      | none => match j.getStr? with
        | some u => if isAbsoluteUri u then some u else none
        | none => none).head?
  | none => none

/-- "It is NOT RECOMMENDED to resolve a relative root identifier if the metadata document was
retrieved from a URI that does not end with /ro-crate-metadata.json, /*-ro-crate-metadata.json
or /ro-crate-metadata.jsonld". -/
def metadataUrlOk (u : Str) : Bool :=
  isSuffixL (cs! "/ro-crate-metadata.json") u || isSuffixL (cs! "/ro-crate-metadata.jsonld") u ||
    (isSuffixL (cs! "-ro-crate-metadata.json") u &&
      (match splitFirst '/' (u.reverse.drop (cs! "-ro-crate-metadata.json").length) with
       | some (seg, _) => !seg.isEmpty
       | none => false))

/-- The persistent-identifier case and the four steps of "Determining entity identifier for a
referenced RO-Crate". `resolvable u` says whether `u` resolves according to "Retrieving an
RO-Crate"; `citeAs u` whether it has Signposting `rel=cite-as`. `aAttached` says whether A is
an Attached package. -/
def determineRefId (resolvable citeAs : Str → Bool) (aAttached : Bool) (b : Doc)
    (loc : BLocation) : RefId :=
  match declaredIdentifier b with
  | some pid => { id := pid }
  | none =>
    match loc, aAttached with
    | .nested p, true => { id := p }
    | _, _ =>
      let rid := (rootId b).getD []
      if isAbsoluteUri rid && resolvable rid then
        { id := rid, needsSdDatePublished := !citeAs rid }
      else
        let step3 : Option RefId := match loc with
          | .web mu =>
            if !isAbsoluteUri rid && metadataUrlOk mu then
              let abs := resolve mu rid
              if resolvable abs then some { id := abs, needsSdDatePublished := !citeAs abs }
              else none
            else none
          | _ => none
        match step3 with
        | some r => r
        | none =>
          let uuid := match loc with
            | .offline u => u
            | _ => cs! "00000000-0000-0000-0000-000000000000"
          { id := cs! "arcp://uuid," ++ uuid ++ cs! "/", needsDocOrDistribution := true }

/-! ## Rewriting identifiers -/

/-- Rewrite every `@id` (of entities and of references) with `f`. -/
def mapIdsJson (f : Str → Str) : Json → Json
  | .obj [(k, .str v)] => if k == cs! "@id" then .obj [(k, .str (f v))] else .obj [(k, .str v)]
  | .arr xs => .arr (xs.map fun x => match x.refId? with
      | some v => .obj [(cs! "@id", .str (f v))]
      | none => x)
  | j => j

/-- Rewrite the identifiers of one entity. -/
def mapIdsEntity (f : Str → Str) (e : Entity) : Entity :=
  e.kvs.map fun (k, j) =>
    if k == cs! "@id" then (k, match j with | .str v => .str (f v) | j => j)
    else if k == cs! "@type" then (k, j)
    else (k, mapIdsJson f j)

/-- Rewrite the identifiers of a document. -/
def mapIds (f : Str → Str) (d : Doc) : Doc := { d with graph := d.graph.map (mapIdsEntity f) }

/-- "Converting from Attached to Detached RO-Crate Package", steps 1 and 4 when the crate is
already on the Web: JSON-LD flattening against a fresh base makes every identifier absolute
relative to the published metadata file. -/
def absolutize (base : Str) (d : Doc) : Doc :=
  mapIds (fun i => if classify i == .blank then i else resolve base i) d

/-- "Relativizing absolute URIs within RO-Crate Root": flattening with `{"@base": root}`
relativizes the identifiers against the root. -/
def relativizeDoc (root : Str) (d : Doc) : Doc := mapIds (relativize root) d

/-- Add `identifier` (the old `@id`) to the entity with `@id` `rid`, unless it has one. -/
def addIdentifier (rid : Str) (e : Entity) : Entity :=
  if e.id? == some rid && !e.has (cs! "identifier") then
    (e.kvs ++ [(cs! "identifier", Json.str rid)] : List (Str × Json))
  else e

/-- The fork rewrite of the root entity `rid` for agent `me`. -/
def forkEntity (me rid : Str) (e : Entity) : Entity :=
  if e.id? == some rid then
    let kept := e.kvs.filter fun (k, _) =>
      !memL k [cs! "identifier", cs! "datePublished", cs! "publisher", cs! "isBasedOn"]
    let prev : Str := match lookupL (cs! "identifier") e with
      | some (.str s) => s
      | _ => rid
    (kept ++ [(cs! "isBasedOn", Json.obj [(cs! "@id", .str prev)]),
      (cs! "author", Json.obj [(cs! "@id", .str me)])] : List (Str × Json))
  else e

/-- "Converting from Detached to Attached RO-Crate Package", snapshot: "Copy the absolute @id to
become an identifier"; "Optional: Change the @id of the Root Data Entity to ./ and update all
references to it, including from the Metadata Descriptor". -/
def snapshotToAttached (useDot : Bool) (d : Doc) : Doc :=
  match rootId d with
  | some rid =>
    let d1 : Doc := { d with graph := d.graph.map (addIdentifier rid) }
    if useDot then mapIds (fun i => if i == rid then dotSlash else i) d1 else d1
  | none => d

/-- The fork steps: "Delete the identifier, add the previous @id as isBasedOn"; "Delete/update
datePublished and publisher"; "Add yourself as author or contributor to the Root Data Entity"
(recording changes is left to the caller). -/
def forkOf (me : Str) (d : Doc) : Doc :=
  match rootId d with
  | some rid => { d with graph := d.graph.map (forkEntity me rid) }
  | none => d

/-- The last non-empty path segment of a URI. -/
def lastSegment (u : Str) : Str :=
  ((splitOn '/' (parseParts u).path).filter (!·.isEmpty)).getLast?.getD []

/-- The new local path of a Web-based data entity, per "a possible algorithm": a Dataset gets a
folder named after its last path segment (or its `localPath`); a File uses its `localPath`, or
the path of the first Dataset that lists it in `hasPart` plus its last segment (URI segments
are already percent-encoded and are kept; a `localPath` is a file path and is encoded). `folderOf`
gives the already-chosen folder of a dataset. -/
def localPathFor (d : Doc) (folderOf : Str → Option Str) (e : Entity) : Str :=
  match e.str? (cs! "localPath") with
  | some p => windowsPathToId p
  | none =>
    if e.hasType (cs! "Dataset") then lastSegment e.idOr ++ ['/']
    else
      let parent := d.graph.find? fun (p : Entity) =>
        p.hasType (cs! "Dataset") && memL e.idOr (p.refs (cs! "hasPart"))
      let dir := match parent with
        | some p => (folderOf p.idOr).getD []
        | none => []
      dir ++ lastSegment e.idOr

/-- The rename plan: (old absolute `@id`, new relative path) for the Web-based Data Entities
other than the root, datasets first. -/
def localizePlan (env : Env) (d : Doc) : List (Str × Str) :=
  let web := (dataEntities env d).filter fun e =>
    env.uri.classify e.idOr == .absolute && !memL e.idOr (rootIds d)
  let dsPlan := (web.filter fun e => e.hasType (cs! "Dataset")).map fun e =>
    (e.idOr, localPathFor d (fun _ => none) e)
  let filePlan := (web.filter fun e => !e.hasType (cs! "Dataset")).map fun e =>
    (e.idOr, localPathFor d (fun i => lookupL i dsPlan) e)
  dsPlan ++ filePlan

/-- Add `contentUrl` (the old `@id`) to a File that the plan renames. -/
def addContentUrl (plan : List (Str × Str)) (e : Entity) : Entity :=
  if e.hasType (cs! "File") && (lookupL e.idOr plan).isSome && !e.has (cs! "contentUrl") then
    (e.kvs ++ [(cs! "contentUrl", Json.str e.idOr)] : List (Str × Json))
  else e

/-- Apply the plan: "Replace the @id ... and all its references with the relative URI", and
"Add the previous @id downloaded from as contentUrl" for Files. (Downloading, checking
`contentSize` and deciding whether a file is acceptable to archive are outside the document.) -/
def localize (env : Env) (d : Doc) : Doc :=
  let plan := localizePlan env d
  let d1 : Doc := { d with graph := d.graph.map (addContentUrl plan) }
  mapIds (fun i => (lookupL i plan).getD i) d1

/-! ## Flattening JSON-LD from nested JSON -/

/-- One step of flattening: replace nested node objects by references and collect them. Nodes
without `@id` get blank node identifiers `_:b<n>`. Returns the flattened node, the collected
nodes and the next counter. Fuel bounds the nesting depth (modelling note: the JSON depth). -/
def flattenNode : Nat → Nat → List (Str × Json) → (List (Str × Json) × List Entity × Nat)
  | 0, n, kvs => (kvs, [], n)
  | fuel + 1, n, kvs =>
    let (n1, myId) := match lookupL (cs! "@id") kvs with
      | some (.str i) => (n, i)
      | _ => (n + 1, cs! "_:b" ++ (toString n).toList)
    let step : (List (Str × Json) × List Entity × Nat) → (Str × Json) →
        (List (Str × Json) × List Entity × Nat) := fun (acc, coll, c) (k, v) =>
      if k == cs! "@id" || k == cs! "@type" || k == cs! "@context" then (acc ++ [(k, v)], coll, c)
      else
        let flatOne : (List Json × List Entity × Nat) → Json → (List Json × List Entity × Nat) :=
          fun (vs, cl, c') x => match x with
            | .obj m =>
              if x.refId?.isSome || (lookupL (cs! "@value") m).isSome then (vs ++ [x], cl, c')
              else
                let (node, sub, c'') := flattenNode fuel c' m
                let nid := match lookupL (cs! "@id") node with
                  | some (.str i) => i
                  | _ => []
                (vs ++ [.obj [(cs! "@id", .str nid)]], cl ++ ((node : Entity) :: sub : List Entity), c'')
            | _ => (vs ++ [x], cl, c')
        let (vs, cl, c2) := v.asList.foldl flatOne ([], coll, c)
        let v' := match v with
          | .arr _ => Json.arr vs
          | _ => match vs with | [x] => x | _ => Json.arr vs
        (acc ++ [(k, v')], cl, c2)
    let base : List (Str × Json) :=
      if (lookupL (cs! "@id") kvs).isSome then [] else [(cs! "@id", .str myId)]
    let (out, coll, c) := kvs.foldl step (base, [], n1)
    (out, coll, c)

/-- "If performing JSON-LD flattening to generate a valid RO-Crate Metadata File ... add @base:
null": flattening a nested JSON-LD object (relative identifiers kept as they are) with the
given `@context`, giving a flat `@graph` (top node first, then nested nodes in document
order; "actual order in @graph may differ"). -/
def flattenToDoc (ctx : Json) (j : Json) : Doc :=
  let kvs := j.members.filter fun (k, _) => k != cs! "@context"
  let (top, rest, _) := flattenNode (2 * kvs.length + 64) 0 kvs
  { context := ctx, graph := (top : Entity) :: rest }

/-- Entities equal up to member order. -/
def entityEq (a b : Entity) : Bool :=
  Json.beqMembers (sortByKey a.kvs) (sortByKey b.kvs)

/-- Two graphs have the same entities up to order of entities and of members. -/
def sameGraph (a b : List Entity) : Bool :=
  a.length == b.length && allB (fun x => anyB (entityEq x) b) a &&
    allB (fun y => anyB (entityEq y) a) b

/-! ## Establishing absolute URI for RO-Crate Root -/

/-- "It is RECOMMENDED to follow section Establishing a Base URI of RFC3986": after
redirection the base URI is the URL the document was finally retrieved from. -/
def baseAfterRedirects (r : Response) : Str := r.url

/-! ## Requirements about Web behaviour (checked against a `Web`) -/

/-- The body is an HTML page. -/
def Body.isHtml : Body → Bool
  | .html => true
  | _ => false

/-- "The profile URI MUST resolve to a human-readable profile description (e.g. a HTML web
page)". -/
def profileUriHumanReadable (w : Web) (u : Str) : Bool :=
  match w.get u none with
  | some r => r.body.isHtml
  | none => false

/-- A JSON-LD context entity's `@id` "MUST be retrievable as JSON-LD directly or with
content-negotiation and/or HTTP redirects". -/
def contextRetrievable (w : Web) (u : Str) : Bool :=
  let isJson : Option Response → Bool := fun r => match r with
    | some r => match r.body with | .json _ => true | _ => false
    | none => false
  isJson (w.get u none) || isJson (w.get u (some (cs! "application/ld+json")))

/-- "The above cite-as MAY go to a repository landing page ... but MUST ultimately have the
RO-Crate as a downloadable item" (read as: retrieving the crate from it succeeds). -/
def citeAsDownloadable (w : Web) (u : Str) : Bool := (retrieveCrate w u).isSome

/-- "File Data Entities with an @id URI outside the RO-Crate Root SHOULD at the time of RO-Crate
creation be directly downloadable by a simple non-interactive retrieval ... of a single data
stream"; "Web-based Data Entities SHOULD NOT reference intermediate resources such as
splash-pages" (read as: the retrieved body is not an HTML page, unless the file is HTML). -/
def directlyDownloadable (w : Web) (e : Entity) : Bool :=
  match w.get e.idOr none with
  | some r => !r.body.isHtml ||
      anyB (fun j => j.getStr? == some (cs! "text/html")) (e.vals (cs! "encodingFormat"))
  | none => false

/-- "If contentUrl has more than one value, then a checker service SHOULD try each provided value
until one resolves and returns a correct contentSize": the first `contentUrl` that `sizeOf`
reports with the declared size. -/
def checkContentUrls (sizeOf : Str → Option Str) (e : Entity) : Option Str :=
  ((e.vals (cs! "contentUrl")).filterMap Json.getStr?).find? fun u =>
    match sizeOf u, e.str? (cs! "contentSize") with
    | some s, some declared => s == declared
    | some _, none => true
    | none, _ => false

/-- "When generating the RO-Crate Website from RO-Crate JSON-LD, the code MUST use a sameAs URI
(if present) as a target for an explanatory link for the term instead of the Linked Data URI
supplied in the @context." -/
def termLinkTarget (env : Env) (d : Doc) (term : Str) : Option Str :=
  match termMapOf env d term with
  | some iri => match d.byId iri with
    | some e => match (e.vals (cs! "sameAs")).filterMap Json.getStr? with
      | s :: _ => some s
      | [] => some iri
    | none => some iri
  | none => none

/-- "It is RECOMMENDED that the url is provided in the data entity and consistent with the line
in fetch.txt": for each fetch line (URL, path under `data/`), the entity for the path has that
`url`. -/
def fetchConsistent (fetch : List (Str × Str)) (d : Doc) : Bool :=
  allB (fun (u, p) => match dropPrefixL (cs! "data/") p with
    | some rel => match d.byId rel with
      | some e => e.str? (cs! "url") == some u
      | none => true
    | none => true) fetch

end Owl2Verify.SemWeb.Full.RoCrate
