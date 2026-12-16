import Owl2Verify.SemWeb.Full.SparqlProtocol.GraphStoreAllowed

/-!
# `multipart/form-data` bodies (completion pass, December 2026)

Graph Store HTTP Protocol 5 and 5.5 accept "multipart/form-data" [HTML4 17.13.4] submissions of
several RDF documents.  The first version received the parts already parsed (`Body.multipart`).
Here the syntax is transcribed from RFC 2046 5.1.1 (common multipart syntax) and RFC 2388 3
(`Content-Disposition: form-data` with its `filename` parameter), so that a raw request body can
be decoded into parts:

    multipart-body := [preamble CRLF] dash-boundary transport-padding CRLF
                      body-part *encapsulation close-delimiter transport-padding [CRLF epilogue]
    encapsulation  := delimiter transport-padding CRLF body-part
    delimiter      := CRLF dash-boundary        dash-boundary := "--" boundary
    close-delimiter := delimiter "--"
    body-part      := MIME-part-headers [CRLF *OCTET]

Modelling notes: header lines are not unfolded (RFC 822 folding), `content-transfer-encoding` is
not applied, nested `multipart/mixed` parts are kept as one part, and an absent `Content-Type`
stays absent (RFC 2388: "defaults to text/plain"; the Graph Store HTTP Protocol's rule "if the
Content-Type is not provided, implementations MAY attempt to determine it from the file's
extension" needs the absence).
-/

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

def crlf : List Char := ['\r', '\n']

/-- Split a character list at every occurrence of a non-empty separator `d` (fuel = length + 1). -/
def splitOnSeqF (d : List Char) : Nat → List Char → List (List Char)
  | 0, l => [l]
  | _ + 1, [] => [[]]
  | n + 1, c :: cs =>
    if d ≠ [] ∧ d.isPrefixOf (c :: cs) = true then [] :: splitOnSeqF d n ((c :: cs).drop d.length)
    else match splitOnSeqF d n cs with
      | [] => [[c]]
      | h :: t => (c :: h) :: t

def splitOnSeq (d l : List Char) : List (List Char) := splitOnSeqF d (l.length + 1) l

/-- `transport-padding := *LWSP-char` (space or tab). -/
def dropPadding (l : List Char) : List Char := l.dropWhile (fun c => c == ' ' || c == '\t')

/-- The boundary of a `Content-Type` value (`boundary=...`, quotes removed). -/
def boundaryOf? (ct : String) : Option String :=
  ((splitOnChar ';' ct.toList).drop 1).findSome? fun p =>
    let kv := parseParam p
    if kv.1 == "boundary" then some kv.2 else none

/-- RFC 2046 `boundary := 0*69<bchars> bcharsnospace`. -/
def isBchar (c : Char) : Bool :=
  (c.toNat < 128 && c.isAlphanum) || c == '\'' || c == '(' || c == ')' || c == '+' || c == '_' ||
  c == ',' || c == '-' || c == '.' || c == '/' || c == ':' || c == '=' || c == '?' || c == ' '

def boundaryOk (b : String) : Bool :=
  let l := b.toList
  1 ≤ l.length && l.length ≤ 70 && l.all isBchar && l.getLast? != some ' '

/-- `MIME-part-headers`: lines `Name: value` up to the empty line (here: the header area, already
cut off at the first CRLF CRLF). -/
def parseHeaders (area : List Char) : List (String × String) :=
  (splitOnSeq crlf area).filterMap fun line =>
    if line.isEmpty then none
    else some (lowTrim (line.takeWhile (· ≠ ':')), trim (String.ofList ((line.dropWhile (· ≠ ':')).drop 1)))

/-- The `filename` parameter of a `Content-Disposition: form-data; ...` header (RFC 2388). -/
def filenameOf? (cd : String) : Option String :=
  ((splitOnChar ';' cd.toList).drop 1).findSome? fun p =>
    let kv := parseParam p
    if kv.1 == "filename" then some kv.2 else none

/-- One body part: after the delimiter line's CRLF, either CRLF at once (no headers) or headers up
to CRLF CRLF; the rest is the part's content. -/
def parseBodyPart (l : List Char) : Part :=
  if crlf.isPrefixOf l then { body := String.ofList (l.drop 2) }
  else
    match splitOnSeq (crlf ++ crlf) l with
    | [] => {}
    | area :: rest =>
      let hs := parseHeaders area
      let content := (rest.intersperse (crlf ++ crlf)).flatten
      { contentType := hdr hs "Content-Type",
        filename := (hdr hs "Content-Disposition").bind filenameOf?,
        body := String.ofList content }

/-- Decode the encapsulations after the first `dash-boundary`.  Each piece starts right after a
`delimiter`; a piece starting with `--` is the close-delimiter (what follows is the epilogue,
ignored).  `none` when the close-delimiter is missing or a delimiter line is not ended by CRLF. -/
def decodePieces : List (List Char) → Option (List Part)
  | [] => none
  | p :: ps =>
    match p with
    | '-' :: '-' :: _ => some []
    | _ =>
      let q := dropPadding p
      if crlf.isPrefixOf q then (decodePieces ps).map (parseBodyPart (q.drop 2) :: ·) else none

/-- RFC 2046 5.1.1: decode a multipart body with the given boundary.  The body is read with a CRLF
in front, so that a `dash-boundary` at the very start is a `delimiter` too ("the initial CRLF is
considered to be attached to the boundary delimiter line"); the preamble is ignored. -/
def decodeMultipart (boundary body : String) : Option (List Part) :=
  match splitOnSeq (crlf ++ ['-', '-'] ++ boundary.toList) (crlf ++ body.toList) with
  | [] => none
  | _preamble :: pieces => decodePieces pieces

/-- A request whose `Content-Type` is `multipart/form-data` with a raw body, decoded into parts
(5, 5.5); other requests are left as they are; `none` for a malformed multipart body. -/
def Request.decodeForm (r : Request) : Option Request :=
  match r.mediaType, r.body with
  | some "multipart/form-data", .raw s =>
    match (hdr r.headers "Content-Type").bind boundaryOf? with
    | some b => if boundaryOk b then (decodeMultipart b s).map (fun ps => { r with body := .multipart ps }) else none
    | none => none
  | _, _ => some r

/-- The relation on raw requests: a malformed `multipart/form-data` body is a payload that cannot
be parsed, so 5.1 "MUST respond with a 400 Bad Request" applies; otherwise the relation of
`GraphStoreAllowed` on the decoded request. -/
def gsAllowedRaw (cfg : GSConfig) (st : GraphStore) (r : Request) (resp : GSResponse) (st' : GraphStore) : Bool :=
  match r.decodeForm with
  | some r' => gsAllowed cfg st r' resp st'
  | none => resp.status == 400 && st'.sameb st

/-- 5 "conditional requests that make use of headers such as If-Modified-Since ... should be
handled appropriately by implementations of this protocol per [RFC2616]", and "Developers ...
should refer to [RFC2616] for additional details of appropriate behavior": the behaviour RFC 2616
prescribes for the exchange (conditional requests, caching headers, the rest of HTTP) is the
explicit argument `rfc2616`; the rest is `gsAllowedRaw`. -/
def gsAllowedRfc2616 (rfc2616 : Request → GSResponse → Bool) (cfg : GSConfig) (st : GraphStore)
    (r : Request) (resp : GSResponse) (st' : GraphStore) : Bool :=
  gsAllowedRaw cfg st r resp st' && rfc2616 r resp

theorem gsAllowedRfc2616_raw (rfc2616 : Request → GSResponse → Bool) (cfg : GSConfig)
    (st : GraphStore) (r : Request) (resp : GSResponse) (st' : GraphStore)
    (h : gsAllowedRfc2616 rfc2616 cfg st r resp st' = true) :
    gsAllowedRaw cfg st r resp st' = true := by
  simp only [gsAllowedRfc2616, Bool.and_eq_true] at h
  exact h.1

/-- The reference handler on raw requests. -/
def gsHandleRaw (cfg : GSConfig) (st : GraphStore) (r : Request) : GSResponse × GraphStore :=
  match r.decodeForm with
  | some r' => gsHandle cfg st r'
  | none => ({ status := 400 }, st)

theorem gsHandleRaw_allowed (cfg : GSConfig) (st : GraphStore) (r : Request) :
    gsAllowedRaw cfg st r (gsHandleRaw cfg st r).1 (gsHandleRaw cfg st r).2 = true := by
  unfold gsAllowedRaw gsHandleRaw
  cases r.decodeForm with
  | some r' => exact gsHandle_allowed cfg st r'
  | none => simp [sameb_self]

end Owl2Verify.SemWeb.Full.SparqlProtocol
