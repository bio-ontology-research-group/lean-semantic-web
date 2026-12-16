import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Negotiation

/-!
# Section 2, content negotiation: the whole `Accept` header of RFC 2616 14.1

`Negotiation` reads one media range at a time and ignores media-type parameters.  This file reads
the `Accept` field values as RFC 2616 writes them:

* `#( media-range [ accept-params ] )` (RFC 2616 2.1 `#rule`): elements separated by commas,
  null elements allowed and not counted; commas inside quoted strings (3.6, `quoted-string`) do
  not separate; several `Accept` fields are one comma-separated list (4.2);
* `media-range = ( "*/*" | ( type "/" "*" ) | ( type "/" subtype ) ) *( ";" parameter )`,
  `accept-params = ";" "q" "=" qvalue *( accept-extension )`: "The first "q" parameter (if any)
  separates the media-range parameter(s) from the accept-params";
* type, subtype and parameter names are case-insensitive (3.7), and so is the literal `q`
  (2.1: "Unless stated otherwise, the text is case-insensitive");
* "Media ranges can be overridden by more specific media ranges or specific media types. If more
  than one media range applies to a given type, the most specific reference has precedence":
  a range with media-type parameters applies only to types carrying those parameters and is more
  specific than the range without them.

Checked on the RFC's precedence example, all six values.
-/

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

/-- Split at `sep` outside quoted strings (`"..."` with `\` escapes). -/
def splitQ (sep : Char) : Bool → List Char → List Char → List (List Char)
  | _, cur, [] => [cur.reverse]
  | false, cur, c :: cs =>
    if c == sep then cur.reverse :: splitQ sep false [] cs
    else if c == '"' then splitQ sep true (c :: cur) cs
    else splitQ sep false (c :: cur) cs
  | true, cur, '\\' :: c :: cs => splitQ sep true (c :: '\\' :: cur) cs
  | true, cur, c :: cs =>
    if c == '"' then splitQ sep false (c :: cur) cs else splitQ sep true (c :: cur) cs

/-- Linear white space (after unfolding: space, tab, CR, LF). -/
def isLws (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Drop leading and trailing white space. -/
def trimLws (l : List Char) : List Char :=
  ((l.dropWhile isLws).reverse.dropWhile isLws).reverse

/-- ASCII lower case. -/
def lowerChars (l : List Char) : List Char := l.map Char.toLower

/-- The value of a parameter: a token, or a quoted string with its quotes and escapes removed. -/
def paramValue : List Char → List Char
  | '"' :: rest =>
    let body := (rest.reverse.dropWhile (· == '"')).reverse
    let rec unq : List Char → List Char
      | '\\' :: c :: cs => c :: unq cs
      | c :: cs => c :: unq cs
      | [] => []
    unq body
  | l => l

/-- A parameter `attribute=value` (attribute in lower case). -/
def parseParam (p : List Char) : List Char × List Char :=
  match splitFirstC '=' (trimLws p) with
  | some (a, v) => (lowerChars (trimLws a), paramValue (trimLws v))
  | none => (lowerChars (trimLws p), [])
where
  splitFirstC (c : Char) : List Char → Option (List Char × List Char)
    | [] => none
    | x :: xs => if x == c then some ([], xs) else (splitFirstC c xs).map fun (a, b) => (x :: a, b)

/-- A media range with its media-type parameters and its quality value (thousandths). -/
structure MediaRangeP where
  type : List Char
  subtype : List Char
  params : List (List Char × List Char)
  q : Nat
  deriving DecidableEq, Repr

/-- Type and subtype of `type/subtype` (lower case). -/
def typeSub (mt : List Char) : List Char × List Char :=
  match splitChars '/' (trimLws mt) with
  | [a, b] => (lowerChars (trimLws a), lowerChars (trimLws b))
  | _ => (lowerChars (trimLws mt), [])

/-- The media-range parameters: those before the first `q`. -/
def paramsBeforeQ : List (List Char × List Char) → List (List Char × List Char)
  | [] => []
  | p :: ps => if p.1 == ['q'] then [] else p :: paramsBeforeQ ps

/-- The `q` value: the first `q` parameter (default 1000). -/
def firstQ : List (List Char × List Char) → Nat
  | [] => 1000
  | p :: ps => if p.1 == ['q'] then parseQ (trimLws p.2) else firstQ ps

/-- Parse one element `media-range [ accept-params ]`. -/
def parseRangeP (e : List Char) : MediaRangeP :=
  match splitQ ';' false [] e with
  | [] => ⟨[], [], [], 1000⟩
  | mt :: ps =>
    let params := ps.map parseParam
    let (t, s) := typeSub mt
    ⟨t, s, paramsBeforeQ params, firstQ params⟩

/-- The media ranges of the `Accept` field values (null elements dropped). -/
def acceptRanges (fields : List String) : List MediaRangeP :=
  (fields.flatMap fun f => (splitQ ',' false [] f.toList).filter fun e => !(trimLws e).isEmpty).map parseRangeP

/-- A media type with its parameters. -/
def parseMediaTypeP (m : String) : List Char × List Char × List (List Char × List Char) :=
  match splitQ ';' false [] m.toList with
  | [] => ([], [], [])
  | mt :: ps => let (t, s) := typeSub mt; (t, s, ps.map parseParam)

/-- Precedence of a range that applies to a media type: `*/*` 0, `type/*` 1, `type/subtype` 2,
plus one per media-type parameter; `none` if it does not apply. -/
def applyLevel (r : MediaRangeP) (m : String) : Option Nat :=
  let (t, s, ps) := parseMediaTypeP m
  if r.type == ['*'] && r.subtype == ['*'] && r.params.isEmpty then some 0
  else if r.type == t && r.subtype == ['*'] && r.params.isEmpty then some 1
  else if r.type == t && r.subtype == s && r.params.all (ps.contains ·) then some (2 + r.params.length)
  else none

/-- RFC 2616 14.1: "The media type quality factor associated with a given type is determined by
finding the media range with the highest precedence which matches that type"; with no `Accept`
field every type has quality 1000; a type no range matches has 0. -/
def qualityP (rs : List MediaRangeP) (m : String) : Nat :=
  if rs.isEmpty then 1000 else
  (rs.foldl (fun (best : Option (Nat × Nat)) r =>
      match applyLevel r m, best with
      | some l, none => some (l, r.q)
      | some l, some (bl, bq) => if l > bl then some (l, r.q) else some (bl, bq)
      | none, b => b) none).elim 0 (·.2)

/-- RFC 2616 14.1 precedence example, all six values:
`Accept: text/*;q=0.3, text/html;q=0.7, text/html;level=1, text/html;level=2;q=0.4, */*;q=0.5`
gives `text/html;level=1` 1, `text/html` 0.7, `text/plain` 0.3, `image/jpeg` 0.5,
`text/html;level=2` 0.4, `text/html;level=3` 0.7. -/
theorem rfc2616_precedence_full :
    let a := acceptRanges ["text/*;q=0.3, text/html;q=0.7, text/html;level=1,\r\n        text/html;level=2;q=0.4, */*;q=0.5"]
    qualityP a "text/html;level=1" = 1000 ∧ qualityP a "text/html" = 700 ∧
    qualityP a "text/plain" = 300 ∧ qualityP a "image/jpeg" = 500 ∧
    qualityP a "text/html;level=2" = 400 ∧ qualityP a "text/html;level=3" = 700 := by
  decide +kernel

/-- The other two examples of 14.1 as header values, a null element, a quoted comma, and case
insensitivity. -/
theorem rfc2616_examples_full :
    qualityP (acceptRanges ["audio/*; q=0.2, audio/basic"]) "audio/basic" = 1000 ∧
    qualityP (acceptRanges ["audio/*; q=0.2, audio/basic"]) "audio/x-wav" = 200 ∧
    qualityP (acceptRanges ["text/plain; q=0.5, text/html,\r\n text/x-dvi; q=0.8, text/x-c"]) "text/x-dvi" = 800 ∧
    qualityP (acceptRanges ["text/plain; q=0.5, text/html,\r\n text/x-dvi; q=0.8, text/x-c"]) "text/plain" = 500 ∧
    qualityP (acceptRanges ["text/turtle;q=0.9, , application/rdf+xml;q=0.5"]) "application/rdf+xml" = 500 ∧
    qualityP (acceptRanges ["text/x;a=\"1,2\";q=0.4"]) "text/x;a=\"1,2\"" = 400 ∧
    qualityP (acceptRanges ["Text/Turtle;Q=0.9"]) "text/turtle" = 900 ∧
    qualityP (acceptRanges ["Text/Turtle;q=0.9"]) "text/turtle" = 900 := by
  decide +kernel

/-- Section 2 "SHOULD use content negotiation", with the full RFC 2616 14.1 reading of the
`Accept` field values. -/
def NegotiatesContentFull (svc : SparqlService) (offered : List String) : Prop :=
  ∀ r, IsDescriptionRequest svc.endpoint r →
    (∃ m ∈ offered, qualityP (acceptRanges r.accept) m > 0) →
    (svc.serve r).mediaType ∈ offered ∧
    ∀ m ∈ offered, qualityP (acceptRanges r.accept) m ≤ qualityP (acceptRanges r.accept) (svc.serve r).mediaType

/-- A service that negotiates with the full reading. -/
def negotiatingServiceFull (ep : String) (offered : List String) (dflt : String)
    (body : String → String) : SparqlService where
  endpoint := ep
  serve r :=
    match bestOf (qualityP (acceptRanges r.accept)) offered with
    | some m => ⟨200, m, body m⟩
    | none => ⟨200, dflt, body dflt⟩

theorem negotiatingServiceFull_negotiates (ep : String) (offered : List String) (dflt : String)
    (body : String → String) :
    NegotiatesContentFull (negotiatingServiceFull ep offered dflt body) offered := by
  intro r _ hex
  have hs := bestOf_isSome (qualityP (acceptRanges r.accept)) offered hex
  simp only [negotiatingServiceFull]
  cases hb : bestOf (qualityP (acceptRanges r.accept)) offered with
  | none => rw [hb] at hs; cases hs
  | some m =>
    obtain ⟨hm, _, hall⟩ := bestOf_spec _ offered m hb
    exact ⟨hm, hall⟩

end Owl2Verify.SemWeb.Full.SparqlServiceDescription
