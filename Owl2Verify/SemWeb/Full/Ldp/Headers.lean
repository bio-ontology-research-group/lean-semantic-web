import Owl2Verify.SemWeb.Full.Ldp.Core
/-!
  Owl2Verify.SemWeb.Full.Ldp.Headers

  Completion pass (December 2026). 7.1.1: the syntax of the `Accept-Post` response header,
  "Accept-Post = "Accept-Post" ":" # media-range", with `media-range` of RFC 7231 5.3.2
  (without `accept-params`, as 7.1.1 says) and the `#` list rule of RFC 7230 7, transcribed from
  those RFCs:

      media-range   = ( "*/*" / ( type "/" "*" ) / ( type "/" subtype ) )
                      *( OWS ";" OWS parameter )
      type = token ; subtype = token
      parameter     = token "=" ( token / quoted-string )
      token         = 1*tchar
      tchar         = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." /
                      "^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA
      quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE
      qdtext        = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text
      quoted-pair   = "\" ( HTAB / SP / VCHAR / obs-text )
      OWS           = *( SP / HTAB )
      #element      = [ ( "," / element ) *( OWS "," [ OWS element ] ) ]

  The recogniser accepts the empty list elements RFC 7230 7 tells recipients to accept.  The
  header field name is matched case-insensitively (RFC 7230 3.2).
-/

namespace Owl2Verify.SemWeb.Full.Ldp

/-- A parsed media range with its parameters (name, unescaped value). -/
structure MediaRange where
  type : String
  sub : String
  params : List (String × String) := []
  deriving DecidableEq, Repr

/-- RFC 7230 3.2.6 `tchar`. -/
def isTchar (c : Char) : Bool :=
  c.isAlphanum || "!#$%&'*+-.^_`|~".toList.contains c

/-- RFC 7230 3.2.6 `token = 1*tchar`. -/
def isToken (cs : List Char) : Bool := !cs.isEmpty && cs.all isTchar

/-- `qdtext` (with `obs-text` = %x80-FF read as every non-ASCII character). -/
def isQdtext (c : Char) : Bool :=
  c == '\t' || c == ' ' || c == '!' || ('#' ≤ c && c ≤ '[') || (']' ≤ c && c ≤ '~') ||
  c.toNat ≥ 0x80

/-- The character after the backslash of a `quoted-pair`. -/
def isQpChar (c : Char) : Bool :=
  c == '\t' || c == ' ' || ('!' ≤ c && c ≤ '~') || c.toNat ≥ 0x80

/-- The rest of a `quoted-string` after its opening DQUOTE: the unescaped content, if the
input ends exactly at the closing DQUOTE. -/
def qsBody : List Char → Option (List Char)
  | [] => none
  | ['"'] => some []
  | '"' :: _ :: _ => none
  | '\\' :: c :: rest => if isQpChar c then (qsBody rest).map (c :: ·) else none
  | c :: rest => if isQdtext c then (qsBody rest).map (c :: ·) else none

/-- Split at the separator outside quoted strings (backslash escapes inside quotes kept). -/
def splitOut (sep : Char) (cs : List Char) : List (List Char) :=
  let r := cs.foldl (fun (st : Bool × Bool × List Char × List (List Char)) c =>
    let q := st.1
    let esc := st.2.1
    let cur := st.2.2.1
    let acc := st.2.2.2
    if esc then (q, false, cur ++ [c], acc)
    else if q && c == '\\' then (q, true, cur ++ [c], acc)
    else if c == '"' then (!q, false, cur ++ [c], acc)
    else if c == sep && !q then (q, false, [], acc ++ [cur])
    else (q, false, cur ++ [c], acc)) (false, false, [], [])
  r.2.2.2 ++ [r.2.2.1]

/-- RFC 7231 3.1.1.1 `parameter = token "=" ( token / quoted-string )`. -/
def parseMParam (cs : List Char) : Option (String × String) :=
  match cs.splitAt (cs.findIdx (· == '=')) with
  | (n, '=' :: v) =>
    if !isToken n then none
    else if isToken v then some (String.ofList n, String.ofList v)
    else
      match v with
      | '"' :: rest => (qsBody rest).map (fun x => (String.ofList n, String.ofList x))
      | _ => none
  | _ => none

/-- RFC 7231 5.3.2 `media-range` without `accept-params` (7.1.1). -/
def parseMediaRange (cs : List Char) : Option MediaRange :=
  match (splitOut ';' cs).map trimWsp with
  | [] => none
  | ts :: ps =>
    match ts.splitAt (ts.findIdx (· == '/')) with
    | (t, '/' :: s) =>
      if isToken t && isToken s && (t != ['*'] || s == ['*']) then
        (ps.mapM parseMParam).map (fun prm => ⟨String.ofList t, String.ofList s, prm⟩)
      else none
    | _ => none

/-- 7.1.1: the field value of `Accept-Post`, `# media-range` (empty elements skipped). -/
def parseAcceptPost (cs : List Char) : Option (List MediaRange) :=
  (((splitOut ',' cs).map trimWsp).filter (fun e => !e.isEmpty)).mapM parseMediaRange

/-- A whole header line `Accept-Post: <value>` (field name case-insensitive, OWS around the
value, RFC 7230 3.2). -/
def parseAcceptPostLine (s : String) : Option (List MediaRange) :=
  let cs := s.toList
  match cs.splitAt (cs.findIdx (· == ':')) with
  | (n, ':' :: v) =>
    if n.map Char.toLower == "accept-post".toList then parseAcceptPost (trimWsp v) else none
  | _ => none

/-- The value a server writes for a list of media types: `type/subtype` joined by ", ". -/
def renderAcceptPost (l : List MediaType) : String :=
  ", ".intercalate (l.map (fun m => m.type ++ "/" ++ m.sub))

/-- A media type as a media range without parameters. -/
def MediaType.toRange (m : MediaType) : MediaRange := ⟨m.type, m.sub, []⟩

/-! ### Checks -/

/-- The header of Examples 2, 8, 10, 12, 18 ("Accept-Post: text/turtle, application/ld+json"). -/
theorem acceptPost_example :
    parseAcceptPostLine "Accept-Post: text/turtle, application/ld+json" =
      some [turtle.toRange, jsonld.toRange] := by
  decide +kernel

/-- Grammar cases: wildcards, a parameter with a quoted string and an escape, empty list
elements, case of the field name; rejected: `*/turtle`, a space inside a range, a `;` without
parameter, a parameter without value, an unterminated quoted string. -/
theorem acceptPost_grammar :
    parseAcceptPost "*/*, text/*".toList = some [⟨"*", "*", []⟩, ⟨"text", "*", []⟩] ∧
    parseAcceptPost "text/plain ; charset=\"utf\\\"8\"".toList =
      some [⟨"text", "plain", [("charset", "utf\"8")]⟩] ∧
    parseAcceptPost "image/png,, ,image/bmp".toList =
      some [⟨"image", "png", []⟩, ⟨"image", "bmp", []⟩] ∧
    parseAcceptPost "".toList = some [] ∧
    (parseAcceptPostLine "accept-post:text/turtle").isSome = true ∧
    parseAcceptPost "*/turtle".toList = none ∧
    parseAcceptPost "text/ turtle".toList = none ∧
    parseAcceptPost "text/turtle;".toList = none ∧
    parseAcceptPost "text/turtle;charset".toList = none ∧
    parseAcceptPost "text/turtle;a=\"b".toList = none := by
  decide +kernel

/-- What the server writes is read back as the same media types. -/
theorem acceptPost_roundtrip :
    parseAcceptPost (renderAcceptPost [turtle, jsonld, ⟨"image", "bmp"⟩, ⟨"image", "jpeg"⟩]).toList =
      some ([turtle, jsonld, ⟨"image", "bmp"⟩, ⟨"image", "jpeg"⟩].map MediaType.toRange) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Ldp
