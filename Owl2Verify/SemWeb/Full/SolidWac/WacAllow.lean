import Owl2Verify.SemWeb.Full.SolidWac.Wac
/-!
  Owl2Verify.SemWeb.Full.SolidWac.WacAllow

  WAC 6.1 "wac-allow HTTP Header": the ABNF grammar

      wac-allow        = "WAC-Allow" ":" OWS #access-param OWS
      access-param     = permission-group OWS "=" OWS access-modes
      permission-group = 1*ALPHA
      access-modes     = DQUOTE OWS *1(access-mode *(RWS access-mode)) OWS DQUOTE
      access-mode      = "read" / "write" / "append" / "control"

  as a recogniser / parser of the field value, the server-side rendering, and the client
  processing rules ("When the received message fails to match an allowed pattern, clients MUST
  ignore the received WAC-Allow header-field. When unrecognised access parameters ... are
  found, clients MUST continue processing the access parameters as if those properties were
  not present").  WAC 6.2 (the `acl` link relation) as data.

  Modelling notes.  The field value is a `List Char` after the header name and colon (the
  header framing is HTTP's).  The `#` list rule is RFC 9110 5.6.1 in its recipient form
  (empty list elements are accepted and ignored).  ABNF string literals are case-insensitive
  (RFC 5234 2.3), so `"read"` also matches `READ`.
-/

namespace Owl2Verify.SemWeb.Full.SolidWac

/-- RFC 5234 `ALPHA`. -/
def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- RFC 9110 whitespace (`SP` / `HTAB`). -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t'

/-- ASCII lower-casing (for case-insensitive ABNF literals). -/
def lowerC (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Drop leading `OWS`. -/
def dropWs : List Char → List Char
  | c :: cs => if isWs c then dropWs cs else c :: cs
  | [] => []

/-- Drop leading and trailing `OWS`. -/
def trimWs (cs : List Char) : List Char := (dropWs (dropWs cs).reverse).reverse

/-- Split on a separator character. -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then [] :: splitOn sep cs
    else match splitOn sep cs with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- Split into maximal non-whitespace tokens. -/
def tokens (cs : List Char) : List (List Char) :=
  ((splitOn ' ' (cs.map (fun c => if c == '\t' then ' ' else c))).filter (fun w => !w.isEmpty))

/-- 6.1 `access-mode = "read" / "write" / "append" / "control"` (case-insensitive). -/
def accessModeOf (w : List Char) : Option Mode :=
  match w.map lowerC with
  | ['r','e','a','d'] => some .read
  | ['w','r','i','t','e'] => some .write
  | ['a','p','p','e','n','d'] => some .append
  | ['c','o','n','t','r','o','l'] => some .control
  | _ => none

/-- The keyword of a mode as the server writes it. -/
def Mode.keyword : Mode → String
  | .read => "read"
  | .write => "write"
  | .append => "append"
  | .control => "control"

/-- 6.1 `access-modes`, the text between the two `DQUOTE`s: `OWS *1(access-mode *(RWS
access-mode)) OWS`.  With `strict`, every token must be an `access-mode`; otherwise every
token must be `1*ALPHA` (the relaxed pattern that lets unrecognised access modes through, as
6.1's last sentence requires).  Returns the tokens. -/
def accessModesP (strict : Bool) (cs : List Char) : Option (List (List Char)) :=
  let ts := tokens cs
  if ts.all (fun w => w.all isAlpha && !w.isEmpty && (!strict || (accessModeOf w).isSome))
  then some ts else none

/-- 6.1 `access-param = permission-group OWS "=" OWS access-modes`, on an element with outer
`OWS` removed.  Returns the permission group and the mode tokens. -/
def accessParamP (strict : Bool) (cs : List Char) : Option (List Char × List (List Char)) :=
  let grp := cs.takeWhile isAlpha
  let rest := dropWs (cs.dropWhile isAlpha)
  if grp.isEmpty then none else
  match rest with
  | '=' :: r =>
    match dropWs r with
    | '"' :: r2 =>
      let inner := r2.takeWhile (· != '"')
      match r2.dropWhile (· != '"') with
      | ['"'] => (accessModesP strict inner).map (fun ms => (grp, ms))
      | _ => none
    | _ => none
  | _ => none

/-- 6.1 field value `OWS #access-param OWS` (RFC 9110 5.6.1 recipient form: empty elements
are ignored).  `none` when the value does not match. -/
def wacAllowP (strict : Bool) (v : List Char) : Option (List (List Char × List (List Char))) :=
  let elems := (splitOn ',' v).map trimWs
  let nonEmpty := elems.filter (fun e => !e.isEmpty)
  nonEmpty.mapM (accessParamP strict)

/-- The value matches the ABNF of 6.1 exactly. -/
def wacAllowValid (v : String) : Bool := (wacAllowP true v.toList).isSome

/-- 6.1 permission groups: "user: Permissions granted to the agent requesting the resource",
"public: Permissions granted to the public". -/
inductive PermGroup where
  | usr
  | pub
  deriving DecidableEq, Repr

/-- Recognise a permission group (group names are not ABNF literals; exact match). -/
def PermGroup.ofChars (w : List Char) : Option PermGroup :=
  if w = "user".toList then some .usr else if w = "public".toList then some .pub else none

/-- Client processing of a received WAC-Allow field value (6.1): `none` if the value fails to
match the (relaxed) pattern, so the header is ignored; otherwise the recognised modes of the
`user` and `public` groups, with unrecognised groups and modes skipped "as if those
properties were not present".  Repeated groups are merged. -/
def clientWacAllow (v : String) : Option (List Mode × List Mode) :=
  match wacAllowP false v.toList with
  | none => none
  | some ps =>
    let modesOf (g : PermGroup) : List Mode :=
      dedup ((ps.filter (fun p => PermGroup.ofChars p.1 = some g)).flatMap
        (fun p => p.2.filterMap accessModeOf))
    some (modesOf .usr, modesOf .pub)

/-- Server rendering of the field value: `user="m1 m2",public="m3"`. -/
def renderWacAllow (user pub : List Mode) : String :=
  "user=\"" ++ String.intercalate " " (user.map Mode.keyword) ++ "\",public=\"" ++
  String.intercalate " " (pub.map Mode.keyword) ++ "\""

/-! ## 6.2 acl Link Relation -/

/-- 6.2 "acl Link Relation": relation name, description, reference. -/
structure LinkRelation where
  name : String
  description : String
  reference : String
  deriving DecidableEq, Repr

/-- The `acl` link relation submitted to IANA. -/
def aclLinkRelation : LinkRelation :=
  ⟨"acl", "Asserts that the link target provides an access control resource for the link context.",
   "https://solidproject.org/TR/wac#acl-link-relation"⟩

/-! ## Checks -/

/-- A value with both permission groups is valid and is read back. -/
theorem wacAllow_ex1 :
    wacAllowValid "user=\"read write\",public=\"read\"" = true ∧
    clientWacAllow "user=\"read write\",public=\"read\"" = some ([.read, .write], [.read]) := by
  decide +kernel

/-- OWS around `=`, inside the quotes and around commas, and an empty list element. -/
theorem wacAllow_ows :
    clientWacAllow " user = \" read  append \" , , public=\"\" " = some ([.read, .append], []) := by
  decide +kernel

/-- The server rendering parses back (for the modes of a typical owner and the public). -/
theorem wacAllow_roundtrip :
    clientWacAllow (renderWacAllow [.read, .write, .append, .control] [.read]) =
      some ([.read, .write, .append, .control], [.read]) := by
  decide +kernel

/-- A value that fails to match (missing quotes) is ignored by the client. -/
theorem wacAllow_bad : clientWacAllow "user=read" = none := by decide +kernel

/-- Unrecognised permission groups and access modes are skipped.  Under the strict ABNF the
same value does not match, because `access-mode` lists only four keywords (Observation 5). -/
theorem wacAllow_unrecognised :
    clientWacAllow "user=\"read delete\",friends=\"write\"" = some ([.read], []) ∧
    wacAllowValid "user=\"read delete\",friends=\"write\"" = false := by
  decide +kernel

/-- ABNF literals are case-insensitive: `READ` is the mode `read`. -/
theorem wacAllow_case : clientWacAllow "user=\"READ\"" = some ([.read], []) := by decide +kernel

end Owl2Verify.SemWeb.Full.SolidWac
