import Owl2Verify.SemWeb.Full.VcExtras.DidResolution
/-!
  Owl2Verify.SemWeb.Full.VcExtras.DidHttp

  DID Resolution, section 9.1: the HTTP(S) binding, as data.  A request and a response are
  records; the request a client builds (steps 1-4) is a function, the status-code table of step 5
  is data, and the response rules of steps 5-7 are a predicate on (resolution result, response),
  met by a reference responder (`respond`, theorem `respond_conforms`).
-/

namespace Owl2Verify.SemWeb.Full.VcExtras.DidRes

open Owl2Verify.SemWeb.Full.VcExtras

/-! ## Percent-encoding (RFC 3986 section 2.1, ASCII input) -/

/-- RFC 3986 2.3 unreserved characters. -/
def isUnreserved (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') ||
  c = '-' || c = '.' || c = '_' || c = '~'

/-- Upper-case hex digit. -/
def hexUpper (n : Nat) : Char := "0123456789ABCDEF".toList.getD n '0'

/-- Percent-encode every character that is not unreserved (code points below 256; DIDs are
ASCII). -/
def pctEncodeL : List Char → List Char
  | [] => []
  | c :: cs =>
      if isUnreserved c then c :: pctEncodeL cs
      else '%' :: hexUpper (c.toNat / 16 % 16) :: hexUpper (c.toNat % 16) :: pctEncodeL cs

/-- "URL-encoded (as specified in RFC3986 Section 2.1)". -/
def pctEncode (s : String) : String := String.ofList (pctEncodeL s.toList)

/-! ## Requests -/

/-- HTTP request methods used by the binding. -/
inductive HttpMethod where
  | GET | POST
  deriving DecidableEq, Repr

/-- An HTTP request as data. -/
structure HttpRequest where
  method : HttpMethod
  url : String
  accept : String
  body : Option Json

/-- An option value as a query-string value (strings as they are, booleans and integers in
their JSON spelling; other values are not representable and are left out). -/
def optionText : Json → Option String
  | .str s => some s
  | .bool b => some (if b then "true" else "false")
  | .num n => some (toString n)
  | _ => none

/-- The options other than `accept`. -/
def otherOptions (opts : Json) : List (String × Json) :=
  match opts with
  | .obj kvs => kvs.filter (fun kv => kv.1 != "accept")
  | _ => []

/-- 9.1 steps 2.2 / 2.3: "Set the Accept HTTP request header to application/did-resolution to
request a complete DID Resolution Result, OR set the Accept HTTP request header to the value of
the accept resolution option to request only the didDocument value of the result."  Without an
`accept` option only the first is possible. -/
def acceptHeader (wantResult : Bool) (opts : Json) : String :=
  if wantResult then didResolutionMediaType
  else (opts.getStr? "accept").getD didResolutionMediaType

/-- 9.1 steps 1-3: the GET request.  1: start from the endpoint; 2.1: append the DID; 3.1: "If any
other resolution options than accept are provided: The input DID MUST be URL-encoded ... Encode
all resolution options except accept as query parameters" (names and values percent-encoded,
joined with `&`). -/
def getRequest (endpoint did : String) (opts : Json) (wantResult : Bool) : HttpRequest :=
  let others := (otherOptions opts).filterMap fun kv =>
    (optionText kv.2).map fun v => pctEncode kv.1 ++ "=" ++ pctEncode v
  let url := match others with
    | [] => endpoint ++ did
    | q :: qs => endpoint ++ pctEncode did ++ "?" ++ String.intercalate "&" (q :: qs)
  { method := .GET, url := url, accept := acceptHeader wantResult opts, body := none }

/-- 9.1 steps 1, 2 and 4: the POST request ("Encode all resolution options except accept as a
JSON structure in the HTTP request's POST body"). -/
def postRequest (endpoint did : String) (opts : Json) (wantResult : Bool) : HttpRequest :=
  { method := .POST, url := endpoint ++ did, accept := acceptHeader wantResult opts,
    body := match otherOptions opts with
      | [] => none
      | kvs => some (.obj kvs) }

/-- 9.1: "All HTTPS bindings MUST use TLS": the request URL is an `https` URL. -/
def usesTls (req : HttpRequest) : Bool := startsWithS req.url "https://"

/-! ## Responses -/

/-- An HTTP response as data. -/
structure HttpResponse where
  status : Nat
  contentType : Option String
  body : Option Json

/-- 9.1 step 5 table: error type URI ↦ HTTP status code. -/
def statusTable : List (String × Nat) :=
  [(ErrorType.INVALID_DID.url, 400), (ErrorType.INVALID_DID_URL.url, 400),
   (ErrorType.INVALID_OPTIONS.url, 400), (ErrorType.NOT_FOUND.url, 404),
   (ErrorType.REPRESENTATION_NOT_SUPPORTED.url, 406),
   (ErrorType.INVALID_DID_DOCUMENT.url, 500), (ErrorType.METHOD_NOT_SUPPORTED.url, 501),
   (ErrorType.FEATURE_NOT_SUPPORTED.url, 501), (ErrorType.INTERNAL_ERROR.url, 500)]

/-- The status code for an error type URI ("If the type property of the error object does not
appear in the table above, then the HTTP response status code is determined by the
implementation": `none`). -/
def statusFor (url : String) : Option Nat := (statusTable.find? (fun p => p.1 == url)).map (·.2)

/-- Is the DID deactivated according to the document metadata? -/
def ResolutionResult.deactivated (res : ResolutionResult) : Bool :=
  match res.didDocumentMetadata.get? "deactivated" with
  | some (.bool true) => true
  | _ => false

/-- "the function is successful": no error and a DID document (the reading of section 4). -/
def ResolutionResult.successful (res : ResolutionResult) : Bool :=
  !res.hasError && res.didDocument.isSome

/-- 9.1 steps 5-7 as a predicate on the result of the resolution function and the response.
* 5: an error whose type is in the table gives that status code;
* 6: "If the DID resolution function returns a deactivated metadata property with the value true
  ... The HTTP response status code MUST be 410, even if a step below requires a different
  status code";
* 7.1: with Content-Type application/did-resolution: "If the function is successful, the HTTP
  response status code MUST be 200" and "The HTTP body MUST contain a DID resolution result";
* 7.2: "Otherwise, if the function is successful and returns a didDocument: The HTTP response
  status code MUST be 200 ... MUST contain a Content-Type HTTP response header. Its value MUST be
  the value of the contentType metadata property ... The HTTP response body MUST contain the
  didDocument".
Step 5 is read as subject to step 6 ("even if a step below" covers step 7 only; Observation). -/
def ResponseConforms (res : ResolutionResult) (resp : HttpResponse) : Prop :=
  (res.deactivated = true → resp.status = 410) ∧
  (res.deactivated = false → ∀ u c, res.errorUrl = some u → statusFor u = some c →
    resp.status = c) ∧
  (resp.contentType = some didResolutionMediaType →
    (res.successful = true → res.deactivated = false → resp.status = 200) ∧
    ∃ b, resp.body = some b ∧ b.beq res.toJson = true) ∧
  (resp.contentType ≠ some didResolutionMediaType → res.successful = true →
    (res.deactivated = false → resp.status = 200) ∧
    resp.contentType = res.didResolutionMetadata.getStr? "contentType" ∧
    resp.contentType.isSome ∧
    ∃ d, res.didDocument = some d ∧ ∃ b, resp.body = some b ∧ b.beq d = true)

/-- A reference responder.  It answers with a DID resolution result when that was asked for
(or when there is no DID document to send), and with the DID document otherwise; unknown error
types get 500. -/
def respond (res : ResolutionResult) (accept : String) : HttpResponse :=
  let status :=
    if res.deactivated then 410
    else match res.errorUrl with
      | some u => (statusFor u).getD 500
      | none => 200
  if accept = didResolutionMediaType || !res.successful then
    { status := status, contentType := some didResolutionMediaType, body := some res.toJson }
  else
    match res.didDocument with
    | some d => { status := status,
                  contentType := res.didResolutionMetadata.getStr? "contentType",
                  body := some d }
    | none => { status := status, contentType := some didResolutionMediaType,
                body := some res.toJson }

mutual
theorem beq_refl : ∀ j : Json, j.beq j = true
  | .null => rfl
  | .bool b => by simp [Json.beq]
  | .num n => by simp [Json.beq]
  | .str s => by simp [Json.beq]
  | .arr xs => by simp only [Json.beq]; exact beqL_refl xs
  | .obj kvs => by simp only [Json.beq]; exact beqO_refl kvs
theorem beqL_refl : ∀ xs : List Json, Json.beqL xs xs = true
  | [] => rfl
  | x :: xs => by simp only [Json.beqL, beq_refl x, beqL_refl xs, Bool.and_self]
theorem beqO_refl : ∀ kvs : List (String × Json), Json.beqO kvs kvs = true
  | [] => rfl
  | (k, x) :: kvs => by simp only [Json.beqO, beq_self_eq_true, beq_refl x, beqO_refl kvs,
      Bool.and_self]
end

theorem errorUrl_none (res : ResolutionResult) (h : res.hasError = false) :
    res.errorUrl = none := by
  unfold ResolutionResult.hasError Json.has at h
  unfold ResolutionResult.errorUrl
  cases hg : res.didResolutionMetadata.get? "error" with
  | none => rfl
  | some v => rw [hg] at h; simp at h

theorem successful_noError (res : ResolutionResult) (h : res.successful = true) :
    res.hasError = false := by
  unfold ResolutionResult.successful at h
  cases hh : res.hasError <;> simp_all

/-- The reference responder meets 9.1 steps 5-7 whenever a successful result carries a
`contentType` other than application/did-resolution (as the 4.4 algorithm provides, step 6.1,
for a DID document representation). -/
theorem respond_conforms (res : ResolutionResult) (accept : String)
    (hct : res.successful = true → ∃ ct, res.didResolutionMetadata.getStr? "contentType" = some ct ∧
      ct ≠ didResolutionMediaType) :
    ResponseConforms res (respond res accept) := by
  unfold respond
  generalize hst : (if res.deactivated = true then 410 else
      match res.errorUrl with
      | some u => (statusFor u).getD 500
      | none => 200) = st
  have h410 : res.deactivated = true → st = 410 := by intro hd; rw [← hst, if_pos hd]
  have herr : res.deactivated = false → ∀ u c, res.errorUrl = some u → statusFor u = some c →
      st = c := by
    intro hd u c hu hc; rw [← hst, if_neg (by simp [hd]), hu]; simp [hc]
  have h200 : res.successful = true → res.deactivated = false → st = 200 := by
    intro hs hd; rw [← hst, if_neg (by simp [hd]), errorUrl_none _ (successful_noError _ hs)]
  split
  · exact ⟨h410, herr, fun _ => ⟨h200, _, rfl, beq_refl _⟩, fun h => absurd rfl h⟩
  · rename_i h1
    have hs : res.successful = true := by simp at h1; exact h1.2
    obtain ⟨ct, hct1, hct2⟩ := hct hs
    split
    · rename_i d hdd
      refine ⟨h410, herr, fun h => ?_, fun _ _ =>
        ⟨h200 hs, rfl, by simp [hct1], d, hdd, d, rfl, beq_refl _⟩⟩
      simp only [hct1, Option.some.injEq] at h
      exact absurd h hct2
    · rename_i hdd
      simp [ResolutionResult.successful, hdd] at hs

end Owl2Verify.SemWeb.Full.VcExtras.DidRes
