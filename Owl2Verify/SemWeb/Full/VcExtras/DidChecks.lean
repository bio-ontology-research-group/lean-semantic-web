import Owl2Verify.SemWeb.Full.VcExtras.DidDeref
import Owl2Verify.SemWeb.Full.VcExtras.DidHttp
/-!
  Owl2Verify.SemWeb.Full.VcExtras.DidChecks

  DID Resolution: checks against the document's examples (Examples 1-5, 8-9, 12, 13-20), the
  error table of 9.1, and the observations recorded in the coverage file.
-/

namespace Owl2Verify.SemWeb.Full.VcExtras.DidRes

open Owl2Verify.SemWeb.Full.VcExtras

/-! ## 3: DID URLs and parameters (Examples 1-3) -/

example : splitDidUrl "did:example:123?versionTime=2021-05-10T17:00:00Z" =
    { did := "did:example:123", path := "", query := [("versionTime", "2021-05-10T17:00:00Z")],
      fragment := none } := by decide

example : splitDidUrl "did:example:123/resume.pdf?service=files" =
    { did := "did:example:123", path := "/resume.pdf", query := [("service", "files")],
      fragment := none } := by decide

/-- 5.1.1 step 3: "the DID URL did:ex:abc#key-1 contains the DID did:ex:abc". -/
example : (splitDidUrl "did:ex:abc#key-1").did = "did:ex:abc" ∧
    (splitDidUrl "did:ex:abc#key-1").fragment = some "key-1" := by decide

example : methodOf "did:example:123" = "example" := by decide

/-- 3.2.2: a duplicated `service` parameter. -/
example : hasDuplicateDidParam (splitDidUrl "did:example:123?service=files&service=agent") = true := by
  decide

/-- 3.1: "For example: 2020-12-20T19:17:47Z" (with the XML Schema test accepting all). -/
example : isDidDatetime (fun _ => true) "2020-12-20T19:17:47Z" = true := by decide
/-- Sub-second precision and non-UTC offsets are excluded. -/
example : isDidDatetime (fun _ => true) "2020-12-20T19:17:47.5Z" = false := by decide
example : isDidDatetime (fun _ => true) "2020-12-20T19:17:47+01:00" = false := by decide

/-- 10.4: versionId and versionTime together are invalid options. -/
example : optionsWF (fun _ => true) (fun _ => true)
    (.obj [("versionId", .str "1"), ("versionTime", .str "2021-05-10T17:00:00Z")]) = false := by
  decide
/-- Example 6/7: the options «[ "accept" → "application/did" ]» are well formed. -/
example : optionsWF (fun _ => true) (fun _ => true) (.obj [("accept", .str "application/did")]) = true := by
  decide

/-! ## 4.4 the resolution algorithm on a small resolver -/

/-- The DID document of Example 12 (verification and service entries abbreviated). -/
def ex12Doc : Json := .obj
  [("@context", .str "https://www.w3.org/ns/did/v1"),
   ("id", .str "did:example:123456789abcdefghi"),
   ("service", .arr [.obj [("id", .str "did:example:123456789abcdefghi#vcs"),
      ("type", .str "VerifiableCredentialService"),
      ("serviceEndpoint", .str "https://example.com/vc/")]])]

/-- A resolver for the method `example` knowing two DIDs: one live (Example 12) and one
deactivated. -/
def exResolver : Resolver where
  isDid := fun s => startsWithS s "did:" && (methodOf s).length > 0
  supportsMethod := fun m => m = "example"
  supportsOptions := fun o => !(o.getStr? "noCache" == some "true")
  optionsValid := fun _ => true
  isAccept := fun _ => true
  xsdDateTime := fun _ => true
  resolveOp := fun did _ =>
    if did = "did:example:123456789abcdefghi" then
      .found ex12Doc "application/did" (.obj [("retrieved", .str "2024-06-01T20:13:24Z")])
        (.obj [("created", .str "2019-03-23T06:35:22Z"), ("updated", .str "2023-08-10T13:40:06Z")])
    else if did = "did:example:gone" then .deactivated (.obj []) (.obj [])
    else .notFound

/-- Example 12: the resolution metadata has `contentType` "application/did". -/
example : ((resolve exResolver "did:example:123456789abcdefghi" (.obj [])).didResolutionMetadata.getStr?
    "contentType") = some "application/did" := by decide
example : ((resolve exResolver "did:example:123456789abcdefghi" (.obj [])).didDocument.bind
    (·.getStr? "id")) = some "did:example:123456789abcdefghi" := by decide

/-- Examples 8/9: a DID that is not found gives the error type
"https://www.w3.org/ns/did#NOT_FOUND" with a null document and empty document metadata. -/
example : (resolve exResolver "did:example:nobody" (.obj [])).errorUrl =
    some "https://www.w3.org/ns/did#NOT_FOUND" := by decide
example : (resolve exResolver "did:example:nobody" (.obj [])).didDocument.isNone = true ∧
    isEmptyMeta (resolve exResolver "did:example:nobody" (.obj [])).didDocumentMetadata = true := by
  decide

example : (resolve exResolver "not-a-did" (.obj [])).errorUrl = some ErrorType.INVALID_DID.url := by
  decide
example : (resolve exResolver "did:other:1" (.obj [])).errorUrl =
    some ErrorType.METHOD_NOT_SUPPORTED.url := by decide
/-- 10.2: refusing `noCache` gives FEATURE_NOT_SUPPORTED. -/
example : (resolve exResolver "did:example:1" (.obj [("noCache", .str "true")])).errorUrl =
    some ErrorType.FEATURE_NOT_SUPPORTED.url := by decide
example : (resolve exResolver "did:example:1"
    (.obj [("versionId", .str "1"), ("versionTime", .str "2021-05-10T17:00:00Z")])).errorUrl =
    some ErrorType.INVALID_OPTIONS.url := by decide
/-- 4.4 step 5.2: a deactivated DID: null document, `deactivated` true, no error. -/
example : (resolve exResolver "did:example:gone" (.obj [])).deactivated = true ∧
    (resolve exResolver "did:example:gone" (.obj [])).hasError = false ∧
    (resolve exResolver "did:example:gone" (.obj [])).didDocument.isNone = true := by decide

/-- Observation 3 on the example resolver. -/
example : ¬ OutputContract successA "did:example:gone" (resolve exResolver "did:example:gone" (.obj [])) ∧
    ¬ OutputContract successB "did:example:gone" (resolve exResolver "did:example:gone" (.obj [])) :=
  deactivated_breaks_contract exResolver _ _ (.obj []) (.obj []) (by rfl) (by decide) (by decide)

/-! ## 9.1 / 9.2 the HTTP(S) binding (Examples 13-20) -/

/-- Example 13: the endpoint. -/
def exEndpoint : String := "https://resolver.example/1.0/identifiers/"

/-- Example 14 / 9.2: without options other than `accept`, the DID is appended as it is. -/
example : (getRequest exEndpoint "did:example:1234" (.obj []) true).url =
    "https://resolver.example/1.0/identifiers/did:example:1234" := by decide
example : (getRequest exEndpoint "did:example:123" (.obj []) true).url =
    "https://resolver.example/1.0/identifiers/did:example:123" := by decide

/-- Example 15: with other options the DID is URL-encoded and the options become the query. -/
example : (getRequest exEndpoint "did:example:1234"
    (.obj [("option1", .str "value1"), ("option2", .str "value2")]) true).url =
    "https://resolver.example/1.0/identifiers/did%3Aexample%3A1234?option1=value1&option2=value2" := by
  decide
example : (getRequest exEndpoint "did:example:1234" (.obj []) true).accept =
    "application/did-resolution" := by decide

/-- Example 16: the POST form keeps the DID and sends the options as JSON. -/
example : (postRequest exEndpoint "did:example:1234"
    (.obj [("option1", .str "value1"), ("option2", .str "value2")]) true).url =
    "https://resolver.example/1.0/identifiers/did:example:1234" := by decide
example : ((postRequest exEndpoint "did:example:1234"
    (.obj [("accept", .str "application/did"), ("option1", .str "value1"),
           ("option2", .str "value2")]) true).body.map
      (Json.beq · (.obj [("option1", .str "value1"), ("option2", .str "value2")]))) = some true := by
  decide

/-- Examples 17 and 19: the Accept header selects a resolution result or the document. -/
example : (getRequest exEndpoint "did:example:123" (.obj [("accept", .str "application/did")])
    false).accept = "application/did" := by decide
example : (getRequest exEndpoint "did:example:123" (.obj [("accept", .str "application/did")])
    false).url = "https://resolver.example/1.0/identifiers/did:example:123" := by decide
example : usesTls (getRequest exEndpoint "did:example:123" (.obj []) true) = true := by decide

/-- The status table of step 5. -/
example : statusFor ErrorType.NOT_FOUND.url = some 404 ∧ statusFor ErrorType.INVALID_DID.url = some 400 ∧
    statusFor ErrorType.REPRESENTATION_NOT_SUPPORTED.url = some 406 ∧
    statusFor ErrorType.METHOD_NOT_SUPPORTED.url = some 501 ∧
    statusFor ErrorType.INTERNAL_ERROR.url = some 500 ∧
    statusFor "https://example.org/errors#OTHER" = none := by decide

/-- Examples 18 and 20: 200 with application/did-resolution, and 200 with application/did. -/
example : (respond (resolve exResolver "did:example:123456789abcdefghi" (.obj []))
    "application/did-resolution").status = 200 := by decide
example : (respond (resolve exResolver "did:example:123456789abcdefghi" (.obj []))
    "application/did").contentType = some "application/did" := by decide
example : (respond (resolve exResolver "did:example:nobody" (.obj [])) "application/did").status
    = 404 := by decide
/-- Step 6: 410 for a deactivated DID. -/
example : (respond (resolve exResolver "did:example:gone" (.obj [])) "application/did").status
    = 410 := by decide

/-- The responses of the reference responder to the example resolver conform. -/
example : ResponseConforms (resolve exResolver "did:example:123456789abcdefghi" (.obj []))
    (respond (resolve exResolver "did:example:123456789abcdefghi" (.obj [])) "application/did") :=
  respond_conforms _ _ (fun _ => ⟨"application/did", by decide, by decide⟩)

/-! ## 5 Dereferencing (Examples 3-5) -/

/-- Example 4's DID document (service section as shown). -/
def ex4Doc : Json := .obj
  [("id", .str "did:example:abc"),
   ("service", .arr [.obj [("id", .str "#FileServer"), ("type", .str "PathHandler"),
      ("path", .str "/"),
      ("serviceEndpoint", .arr [.str "https://example.com/didimages/",
        .str "https://example.com/otherImages/", .str "https://example.com/lastImages/"])]])]

/-- A resolver returning `ex4Doc` for any `example` DID. -/
def ex4Resolver : Resolver :=
  { exResolver with resolveOp := fun _ _ => .found ex4Doc "application/did+ld+json" (.obj []) (.obj []) }

/-- An environment with no extra strategies; all handlers available; endpoints tried in the
given order; `fetch` succeeds for URLs on example.com outside `/otherImages/` and returns the
URL itself. -/
def exEnv (fetchOk : String → Bool := fun u => startsWithS u "https://example.com/didimages/") :
    DerefEnv where
  isDidUrl := fun s => startsWithS s "did:"
  resolverFor := fun m => if m = "example" then some ex4Resolver else none
  prepareOptions := fun _ => .obj []
  retries := 0
  adjust := fun _ _ => none
  typeStrategy := fun _ => none
  otherPropertyStrategy := fun p => if p = "linkedResource" then some (.named "linkedResource") else none
  documentPropertyStrategies := fun _ _ => []
  methodStrategy := fun _ _ => none
  queryParamStrategy := fun _ => none
  metadataStrategies := fun _ _ _ => []
  hasHandler := fun _ => true
  namedHandler := fun n _ => .ok (.str n)
  endpointOrder := id
  applyStrategyIndependent := fun _ u => u
  fetch := fun u => if fetchOk u then some (.str u) else none

/-- A summary of an outcome that can be compared. -/
def DerefOutcome.summary : DerefOutcome → String × Option String × List DerefError
  | .document _ es => ("document", none, es)
  | .resource r _ => ("resource", r.asStr?, [])
  | .failure e _ => ("failure", none, [e])

/-- Example 4: "resource URL = https://example.com/didimages/image.png". -/
example : (dereference (exEnv) "did:example:abc/image.png?service=FileServer").summary =
    ("resource", some "https://example.com/didimages/image.png", []) := by decide
/-- Example 4, step 2: "pathExtension = "image.png"". -/
example : pathExtension (splitDidUrl "did:example:abc/image.png?service=FileServer")
    (.obj [("path", .str "/")]) = .ok "image.png" := by decide
/-- Step 1: the endpoints are tried in turn; the third succeeds when the first two fail. -/
example : (dereference (exEnv (fun u => startsWithS u "https://example.com/lastImages/"))
    "did:example:abc/image.png?service=FileServer").summary =
    ("resource", some "https://example.com/lastImages/image.png", []) := by decide
/-- "raise a failure error DEREFERENCING_ERROR_NO_SERVICE_ENDPOINTS_SUCCEED only after all of
the endpoints fail". -/
example : (dereference (exEnv (fun _ => false)) "did:example:abc/image.png?service=FileServer").summary =
    ("failure", none, [.NO_SERVICE_ENDPOINTS_SUCCEED]) := by decide
/-- 10.7 / 5.3 step 3: path traversal is caught by the Normalize Path step. -/
example : (dereference (exEnv) "did:example:abc/../secret?service=FileServer").summary =
    ("failure", none, [.PATH_NORMALIZATION_ERROR]) := by decide
/-- 5.2 step 2: an unknown service: SERVICE_NOT_FOUND is reported with the DID document. -/
example : (dereference (exEnv) "did:example:abc?service=Nope").summary =
    ("document", none, [.SERVICE_NOT_FOUND]) := by decide
/-- 5.1.3 step 1: two service parameters. -/
example : (dereference (exEnv) "did:example:abc?service=FileServer&service=X").summary =
    ("document", none, [.MULTIPLE_SERVICE_PARAMETERS]) := by decide
/-- A fragment-only DID URL returns the DID document (5.5) without errors. -/
example : (dereference (exEnv) "did:example:abc#key-1").summary = ("document", none, []) := by decide
/-- 5.1.1 step 1 and the resolver choice. -/
example : (dereference (exEnv) "urn:x").summary = ("failure", none, [.INVALID_DID_URL]) := by decide
example : (dereference (exEnv) "did:other:abc").summary = ("failure", none, [.RESOLUTION_ERROR]) := by
  decide

/-- Example 3: `?service=files` selects the service whose id has fragment `files`, whether the
id is absolute or a bare fragment. -/
example : ((selectService (.obj [("service", .arr [.obj [("id", .str "did:example:1234#files"),
    ("type", .str "X")]])]) "files").toOption.bind (·.getStr? "id")) =
    some "did:example:1234#files" := by decide
example : (selectService (.obj [("service", .arr [.obj [("id", .str "#files")],
    .obj [("id", .str "did:example:1234#files")]])]) "files" |>.toOption.isNone) = true := by decide

/-- Example 5's DID document. -/
def ex5Doc : Json := .obj
  [("id", .str "did:example:1234"),
   ("service", .arr [.obj [("id", .str "#PathServiceRoot"), ("type", .str "PathHandler"),
                           ("path", .str "/")],
                     .obj [("id", .str "#PathServiceImage"), ("type", .str "PathHandler"),
                           ("path", .str "/image")]]),
   ("linkedResource", .arr [.obj [("id", .str "#SecuredImage"), ("type", .str "PathHandler"),
                                  ("path", .str "/image.png")]])]

/-- Example 5: "the linkedResource object with id #SecuredImage would be selected". -/
example : ((matchPath ex5Doc "/image.png").toOption.bind id).map
    (fun p => (p.1, p.2.getStr? "id")) = some ("linkedResource", some "#SecuredImage") := by decide
/-- "If two or more objects have the same length match, raise an error". -/
example : (match matchPath (.obj [("a", .obj [("type", .str "PathHandler"), ("path", .str "/x")]),
    ("b", .obj [("type", .str "PathHandler"), ("path", .str "/x")])]) "/x/y" with
    | .error e => some e | .ok _ => none) = some .MULTIPLE_MATCHING_PATH_HANDLERS := by decide

/-! ## RFC 3986 5.2.4 examples (the delegated dot-segment removal) -/

example : removeDotSegments "/a/b/c/./../../g" = "/a/g" := by decide
example : removeDotSegments "mid/content=5/../6" = "mid/6" := by decide

/-! ## Observation 6: no separator between endpoint path and pathExtension -/

/-- With an endpoint whose path does not end in "/", 5.3 step 2's literal append glues the
extension onto the last segment, and the prefix check of step 3 still passes:
`/files` + `a.png` = `/filesa.png`. -/
example : resourceUrl (exEnv) (splitDidUrl "did:example:abc/a.png?service=S")
    "https://example.com/files" "a.png" = .ok "https://example.com/filesa.png" := by decide

end Owl2Verify.SemWeb.Full.VcExtras.DidRes
