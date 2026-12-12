import Owl2Verify.SemWeb.Full.WebRfcs.Linking
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.Patch

  RFC 5789 "PATCH Method for HTTP" (IETF Standards Track, March 2010), with its verified errata
  3169 (PATCH semantics come from the patch media type; 415 for media types that define none;
  servers SHOULD NOT assume PATCH semantics for generic types), 5521 (the 2.1 response has no
  Content-Location) and 7513 (editorial link fix, no formal content).

  HTTP is an explicit model: a server state maps request URIs to resources (content, media type,
  language, entity tag); a patch format is a parameter (`PatchFormat`: does the media type define
  PATCH semantics, is the document well-formed, its application to a resource or to "a null
  resource").  The reference server `serve` is proved atomic (2: "If the entire patch document
  cannot be successfully applied, then the server MUST NOT apply any of the changes") and to
  leave the resource's media type and language untouched by request headers.
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.Patch

open Owl2Verify.SemWeb.Full.WebRfcs
open Owl2Verify.SemWeb.Full.WebRfcs.Linking

/-! ## 2 The method -/

/-- HTTP methods relevant here, with RFC 2616 9.1 safety and idempotence. -/
inductive Method where | GET | HEAD | PUT | POST | DELETE | OPTIONS | PATCH
  deriving DecidableEq, Repr

/-- RFC 2616 9.1.1 safe methods. -/
def Method.safe : Method → Bool | .GET | .HEAD | .OPTIONS => true | _ => false
/-- RFC 2616 9.1.2 idempotent methods. -/
def Method.idempotent : Method → Bool | .POST | .PATCH => false | _ => true

/-- 2: "PATCH is neither safe nor idempotent as defined by [RFC2616], Section 9.1." -/
theorem patch_not_safe_not_idempotent : Method.PATCH.safe = false ∧ Method.PATCH.idempotent = false :=
  ⟨rfl, rfl⟩

/-- A stored resource. -/
structure Resource where
  content : List Char
  mediaType : List Char
  language : Option (List Char)
  etag : List Char
  deriving DecidableEq, Repr

/-- Server state: request URI ↦ resource. -/
abbrev State := List (List Char × Resource)

/-- Lookup. -/
def State.get (s : State) (u : List Char) : Option Resource := (s.find? fun e => e.1 == u).map (·.2)

/-- Update (replace or add). -/
def State.set (s : State) (u : List Char) (r : Resource) : State :=
  (u, r) :: s.filter fun e => e.1 != u

/-- Why applying a patch document fails (2.2). -/
inductive PatchError where
  | malformed | unprocessable | notFound | conflict
  deriving DecidableEq, Repr

/-- A patch document format, by media type (a parameter: "there is no single default patch
document format").  Erratum 3169: "The means of applying a PATCH request to a resource's state
is determined by the request's media type". -/
structure PatchFormat where
  /-- Does the media type's specification "define semantics specific to PATCH"? -/
  definesPatch : List Char → Bool
  /-- Is the media type supported for this resource (2: "Servers MUST ensure that a received
  patch document is appropriate for the type of resource")? -/
  appropriateFor : List Char → Option Resource → Bool
  /-- Application of a document (media type, document, current resource or none = "a null
  resource") to the new content and media type, or an error. -/
  apply : List Char → List Char → Option Resource → Except PatchError (List Char × List Char)
  /-- A fresh entity tag for new content. -/
  newEtag : List Char → List Char

/-- A PATCH request: target, patch media type, document, request headers. -/
structure Request where
  uri : List Char
  contentType : List Char
  body : List Char
  ifMatch : Option (List Char)
  contentLanguage : Option (List Char)
  deriving DecidableEq, Repr

/-- A response: status, headers, body. -/
structure Response where
  status : Nat
  headers : List (List Char × List Char)
  body : List Char
  deriving DecidableEq, Repr

/-- 2.2 status codes: malformed 400 ("SHOULD return a 400 (Bad Request)"), unsupported 415 with
Accept-Patch ("SHOULD include an Accept-Patch response header"), unprocessable 422, not found
404, conflicting state 409, failed precondition 412. -/
def errorStatus : PatchError → Nat
  | .malformed => 400 | .unprocessable => 422 | .notFound => 404 | .conflict => 409

/-- 2.2 "When a client uses either the If-Match ... header to define a precondition, and that
precondition failed": the If-Match tag differs from the current one, or there is no resource. -/
def preconditionFails (req : Request) (cur : Option Resource) : Bool :=
  match req.ifMatch, cur with
  | some t, some r => t != r.etag
  | some _, none => true
  | none, _ => false

/-- The reference server: one PATCH request against a state.
* erratum 3169: media type without PATCH semantics, or not appropriate for the resource → 415
  with `Accept-Patch`;
* 2.2 a failed `If-Match` precondition → 412;
* 2 "If the Request-URI does not point to an existing resource, the server MAY create a new
  resource, depending on the patch document type": the format's `apply` on `none` decides;
* 2 atomicity: on any error the state is unchanged;
* 2 "entity-headers contained in the request apply only to the contained patch document and MUST
  NOT be applied to the resource being modified": the resource's language is kept and its media
  type comes from the patch application, never from the request's headers;
* success: 204 with the new ETag (2.1 as corrected by erratum 5521: no Content-Location). -/
def serve (fmt : PatchFormat) (acceptPatch : List Char) (s : State) (req : Request) :
    Response × State :=
  let cur := s.get req.uri
  if !fmt.definesPatch req.contentType || !fmt.appropriateFor req.contentType cur then
    ({ status := 415, headers := [("Accept-Patch".toList, acceptPatch)], body := "unsupported patch document".toList }, s)
  else if preconditionFails req cur then
    ({ status := 412, headers := [], body := "precondition failed".toList }, s)
  else
    match fmt.apply req.contentType req.body cur with
    | .error e => ({ status := errorStatus e, headers := [], body := "patch not applied".toList }, s)
    | .ok (c, mt) =>
      let tag := fmt.newEtag c
      let r : Resource :=
        { content := c, mediaType := mt, language := cur.bind (·.language), etag := tag }
      ({ status := 204, headers := [("ETag".toList, tag)], body := [] }, s.set req.uri r)

/-- 2 atomicity: "If the entire patch document cannot be successfully applied, then the server
MUST NOT apply any of the changes" — every non-2xx outcome leaves the state unchanged. -/
theorem serve_atomic (fmt : PatchFormat) (ap : List Char) (s : State) (req : Request) :
    (serve fmt ap s req).1.status ≠ 204 → (serve fmt ap s req).2 = s := by
  intro h
  unfold serve at h ⊢
  by_cases h1 : (!fmt.definesPatch req.contentType ||
      !fmt.appropriateFor req.contentType (s.get req.uri)) = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : preconditionFails req (s.get req.uri) = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2] at h ⊢
      cases ha : fmt.apply req.contentType req.body (s.get req.uri) with
      | error e => rfl
      | ok p =>
        rw [ha] at h
        exact absurd rfl h

/-- 2: "Note that entity-headers contained in the request apply only to the contained patch
document and MUST NOT be applied to the resource being modified": the stored language never
comes from the request's Content-Language. -/
theorem serve_ignores_entity_headers (fmt : PatchFormat) (ap : List Char) (s : State) (req : Request)
    (lang : Option (List Char)) :
    (serve fmt ap s { req with contentLanguage := lang }) = serve fmt ap s req := by
  rfl

/-- 2.2 erratum 3169: a media type without PATCH semantics gets 415 and an Accept-Patch
header. -/
theorem serve_415 (fmt : PatchFormat) (ap : List Char) (s : State) (req : Request)
    (h : fmt.definesPatch req.contentType = false) :
    (serve fmt ap s req).1.status = 415 ∧ ("Accept-Patch".toList, ap) ∈ (serve fmt ap s req).1.headers := by
  unfold serve; simp [h]

/-- A client "using this kind of patch application SHOULD use a conditional request such that the
request will fail if the resource has been updated since the client last accessed the resource"
(2): the reference server rejects a stale `If-Match`. -/
theorem serve_stale_412 (fmt : PatchFormat) (ap : List Char) (s : State) (req : Request) (r : Resource)
    (t : List Char) (hok : fmt.definesPatch req.contentType = true)
    (hap : fmt.appropriateFor req.contentType (s.get req.uri) = true)
    (hr : s.get req.uri = some r) (hm : req.ifMatch = some t) (hne : t ≠ r.etag) :
    (serve fmt ap s req).1.status = 412 := by
  rw [hr] at hap
  unfold serve preconditionFails; simp [hok, hap, hr, hm, hne]

/-! ## 2 Caching -/

/-- 2: "A response to this method is only cacheable if it contains explicit freshness
information (such as an Expires header or "Cache-Control: max-age" directive) as well as the
Content-Location header matching the Request-URI". -/
def patchResponseCacheable (requestUri : List Char) (resp : Response) : Bool :=
  let has (n : String) := resp.headers.any fun h => ciEq h.1 n.toList
  let fresh := has "expires" ||
    resp.headers.any (fun h => ciEq h.1 "cache-control".toList &&
      ((lowerL h.2).splitOn ',').any fun d => (skipOWS d).take 8 == "max-age=".toList)
  fresh && resp.headers.any (fun h => ciEq h.1 "content-location".toList && h.2 == requestUri)

/-- 2: "A cached PATCH response can only be used to respond to subsequent GET and HEAD requests;
it MUST NOT be used to respond to other methods (in particular, PATCH)." -/
def mayServeFromPatchCache (m : Method) : Bool := m == .GET || m == .HEAD

/-- 2: "If the request passes through a cache and the Request-URI identifies one or more
currently cached entities, those entries SHOULD be treated as stale": after a PATCH, cache
entries for the URI are marked stale. -/
def invalidate (cache : List (List Char × Bool)) (uri : List Char) : List (List Char × Bool) :=
  cache.map fun e => if e.1 == uri then (e.1, false) else e

/-! ## 3 Accept-Patch -/

/-- A parsed media type: type, subtype (lower-cased), parameters. -/
structure MediaType where
  type : List Char
  subtype : List Char
  params : List (List Char × List Char)
  deriving DecidableEq, Repr

/-- RFC 2616 3.7 `media-type = type "/" subtype *( ";" parameter )` with
`parameter = attribute "=" value` (token or quoted-string), allowing OWS around ";". -/
def parseMediaType (l : List Char) : Option (MediaType × List Char) :=
  let (ty, r) := spanToken l
  match r with
  | '/' :: r1 =>
    let (sub, r2) := spanToken r1
    if ty.isEmpty || sub.isEmpty then none else
    let rec params : Nat → List Char → Option (List (List Char × List Char) × List Char)
      | 0, x => some ([], x)
      | f + 1, x =>
        match skipOWS x with
        | ';' :: y =>
          let (a, y1) := spanToken (skipOWS y)
          match y1 with
          | '=' :: y2 =>
            let v : Option (List Char × List Char) := match y2 with
              | '"' :: y3 => parseQuotedBody y3
              | _ => let (t, y3) := spanToken y2; if t.isEmpty then none else some (t, y3)
            match v with
            | some (vv, y4) => if a.isEmpty then none else (params f y4).map fun p => ((a, vv) :: p.1, p.2)
            | none => none
          | _ => none
        | _ => some ([], x)
    (params r2.length r2).map fun p => (⟨lowerL ty, lowerL sub, p.1⟩, p.2)
  | _ => none

/-- 3.1 `Accept-Patch = "Accept-Patch" ":" 1#media-type` (recipient list form). -/
def parseAcceptPatch : Nat → List Char → Option (List MediaType)
  | 0, l => if (skipOWS l).isEmpty then some [] else none
  | f + 1, l =>
    match skipOWS l with
    | [] => some []
    | ',' :: r => parseAcceptPatch f r
    | l' =>
      match parseMediaType l' with
      | some (m, r) =>
        match skipOWS r with
        | [] => some [m]
        | ',' :: r2 => (parseAcceptPatch f r2).map (m :: ·)
        | _ => none
      | none => none

/-- 3.1: "The presence of the Accept-Patch header in response to any method is an implicit
indication that PATCH is allowed on the resource identified by the Request-URI"; 3: "The PATCH
method MAY appear in the "Allow" header even if the Accept-Patch header is absent". -/
def patchAllowed (respHeaders : List (List Char × List Char)) : Bool :=
  respHeaders.any (fun h => ciEq h.1 "accept-patch".toList) ||
  respHeaders.any (fun h => ciEq h.1 "allow".toList &&
    (h.2.splitOn ',').any fun m => (skipOWS m).filter (· != ' ') == "PATCH".toList)

/-- 3.1: "Accept-Patch SHOULD appear in the OPTIONS response for any resource that supports the
use of the PATCH method." -/
def optionsResponseOk (supportsPatch : Bool) (resp : Response) : Bool :=
  !supportsPatch || resp.headers.any fun h => ciEq h.1 "accept-patch".toList

/-! ## Examples -/

/-- A toy patch format for the examples: `application/example` documents of the form
`old=>new` replace the content `old` by `new`; anything else is malformed. -/
def toyFormat : PatchFormat where
  definesPatch := fun mt => mt == "application/example".toList
  appropriateFor := fun _ _ => true
  apply := fun _ doc cur =>
    match doc.splitOn '>' with
    | [lhs, new] =>
      match lhs.getLast? with
      | some '=' =>
        let old := lhs.dropLast
        match cur with
        | some r => if r.content == old then .ok (new, r.mediaType) else .error .conflict
        | none => .error .notFound
      | _ => .error .malformed
    | _ => .error .malformed
  newEtag := fun c => '"' :: 'e' :: c.take 4 ++ ['"']

/-- The state of the 2.1 example: `/file.txt` with ETag "e0023aa4e". -/
def st0 : State :=
  [("/file.txt".toList,
    { content := "abc".toList, mediaType := "text/plain".toList, language := none,
      etag := "\"e0023aa4e\"".toList })]

/-- 2.1 (with erratum 5521): a PATCH with a matching If-Match succeeds with 204 and an ETag and no
Content-Location; with a stale If-Match it fails with 412 and nothing changes; a generic media
type gets 415 (erratum 3169); a conflicting document gets 409. -/
theorem ex_2_1 :
    let req : Request :=
      { uri := "/file.txt".toList, contentType := "application/example".toList,
        body := "abc=>xyz".toList, ifMatch := some "\"e0023aa4e\"".toList, contentLanguage := none }
    let (resp, s1) := serve toyFormat "application/example".toList st0 req
    resp.status = 204 ∧ (resp.headers.any fun h => h.1 == "ETag".toList) = true ∧
    (resp.headers.any fun h => h.1 == "Content-Location".toList) = false ∧
    (s1.get "/file.txt".toList).map (·.content) = some "xyz".toList ∧
    (serve toyFormat [] st0 { req with ifMatch := some "\"old\"".toList }).1.status = 412 ∧
    (serve toyFormat [] st0 { req with contentType := "application/json".toList }).1.status = 415 ∧
    (serve toyFormat [] st0 { req with body := "zzz=>xyz".toList, ifMatch := none }).1.status = 409 ∧
    (serve toyFormat [] st0 { req with body := "garbage".toList, ifMatch := none }).1.status = 400 := by
  decide +kernel

/-- 3.1 and 3.2 examples: "Accept-Patch: text/example;charset=utf-8" and the OPTIONS response
"Allow: GET, PUT, POST, OPTIONS, HEAD, DELETE, PATCH / Accept-Patch: application/example,
text/example". -/
theorem ex_3 :
    parseAcceptPatch 40 "text/example;charset=utf-8".toList =
      some [⟨"text".toList, "example".toList, [("charset".toList, "utf-8".toList)]⟩] ∧
    parseAcceptPatch 40 "application/example, text/example".toList =
      some [⟨"application".toList, "example".toList, []⟩, ⟨"text".toList, "example".toList, []⟩] ∧
    patchAllowed [("Allow".toList, "GET, PUT, POST, OPTIONS, HEAD, DELETE, PATCH".toList)] = true ∧
    patchAllowed [("Accept-Patch".toList, "application/example, text/example".toList)] = true ∧
    patchAllowed [("Allow".toList, "GET, HEAD".toList)] = false := by decide +kernel

/-- 2 caching: a PATCH response is cacheable only with freshness information and a matching
Content-Location; cached PATCH responses only serve GET and HEAD. -/
theorem ex_caching :
    patchResponseCacheable "/file.txt".toList
      { status := 200, headers := [("Cache-Control".toList, "max-age=60".toList),
        ("Content-Location".toList, "/file.txt".toList)], body := [] } = true ∧
    patchResponseCacheable "/file.txt".toList
      { status := 204, headers := [("ETag".toList, "\"e0023aa4f\"".toList)], body := [] } = false ∧
    mayServeFromPatchCache .PATCH = false ∧ mayServeFromPatchCache .HEAD = true := by decide +kernel

end Owl2Verify.SemWeb.Full.WebRfcs.Patch
