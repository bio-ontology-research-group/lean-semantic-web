/-!
  LeanSemanticWeb.Specs.Ldn.Http

  Linked Data Notifications (W3C Recommendation, 2 May 2017) and WebSub (W3C Recommendation,
  edition of 2 June 2026): the shared basis.

  * A local RDF model (terms, triples, graphs read as sets).
  * HTTP as an explicit parameter model: requests and responses are records whose headers are
    data (a list of name/value pairs, names compared case-insensitively), and every grammar or
    algorithm the two documents delegate to another specification is a field of `Env`:
    media-type parsing (RFC 7231 3.1.1.1), `Link` header parsing (RFC 5988 / RFC 8288), URI
    resolution and fragment handling (RFC 3986), RDF parsing and serialisation (JSON-LD,
    Turtle, RDFa in HTML, ...), content negotiation (RFC 7231 3.4 and 5.3), and the host tests
    "is this URL localhost / loopback" and "is this URL https".  The properties the documents
    assume of these pieces are the fields of `Env.WF`.
  * Reference implementations of the header grammars (`refParseMediaType`, `refParseLinks`) on
    character lists, used by the examples.  They are simplified (no quoted commas or
    semicolons, no percent-decoding) and are not used by any general theorem.

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.Ldn

/-! ## Character-list helpers (structural recursion, so `decide +kernel` can evaluate them) -/

/-- ASCII lower case of a character list. -/
def lowerL (l : List Char) : List Char := l.map Char.toLower

/-- ASCII lower case of a string (header names, media types and `rel` values are
case-insensitive). -/
def lower (s : String) : String := String.ofList (lowerL s.toList)

/-- Drop leading spaces and tabs (HTTP `OWS`). -/
def dropWs : List Char → List Char
  | ' ' :: xs => dropWs xs
  | '\t' :: xs => dropWs xs
  | xs => xs

/-- Remove optional white space on both ends. -/
def trimL (l : List Char) : List Char := (dropWs (dropWs l).reverse).reverse

/-- Split a character list at every occurrence of `c`. -/
def splitL (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    if x = c then [] :: splitL c xs
    else match splitL c xs with
      | [] => [[x]]
      | y :: ys => (x :: y) :: ys

/-- Split at the first occurrence of `c`: the part before and (if `c` occurs) the part after. -/
def splitFirst (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | x :: xs =>
    if x = c then ([], some xs)
    else let r := splitFirst c xs; (x :: r.1, r.2)

/-- Remove one pair of enclosing double quotes (HTTP `quoted-string`, no escapes). -/
def unquote (l : List Char) : List Char :=
  match l with
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: r => r.reverse
    | _ => l
  | _ => l

/-- Remove one pair of enclosing angle brackets (`<URI-Reference>` of RFC 5988). -/
def unangle (l : List Char) : Option (List Char) :=
  match l with
  | '<' :: rest =>
    match rest.reverse with
    | '>' :: r => some r.reverse
    | _ => none
  | _ => none

/-- `l` starts with `p`. -/
def startsWithL : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && startsWithL xs ys

/-- `s` starts with `p` (strings). -/
def startsWith (s p : String) : Bool := startsWithL s.toList p.toList

/-- Join strings with a separator. -/
def joinWith (sep : String) : List String → String
  | [] => ""
  | [a] => a
  | a :: rest => a ++ sep ++ joinWith sep rest

/-! ## RDF terms and graphs (local model; RDF 1.1 Concepts is a normative reference) -/

/-- An RDF term.  Literals carry their lexical form, datatype IRI and optional language tag. -/
inductive Term where
  | iri (s : String)
  | bnode (s : String)
  | lit (lex : String) (dt : String) (lang : Option String)
  deriving DecidableEq, Repr

/-- An RDF triple (predicate is an IRI). -/
structure Triple where
  s : Term
  p : String
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph: a list of triples read as a set. -/
abbrev Graph := List Triple

/-- Triple of three IRIs. -/
def tri (a p b : String) : Triple := ⟨.iri a, p, .iri b⟩

/-- Set inclusion of graphs (Boolean). -/
def Graph.subB (g h : Graph) : Bool := g.all (fun t => decide (t ∈ h))

/-- Equality of graphs as sets (Boolean). -/
def Graph.eqvB (g h : Graph) : Bool := g.subB h && h.subB g

/-- Equality of graphs as sets. -/
def Graph.Eqv (g h : Graph) : Prop := ∀ t, t ∈ g ↔ t ∈ h

theorem Graph.eqvB_iff (g h : Graph) : g.eqvB h = true ↔ g.Eqv h := by
  unfold Graph.eqvB Graph.subB Graph.Eqv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro H t; exact ⟨H.1 t, H.2 t⟩
  · intro H; exact ⟨fun t ht => (H t).1 ht, fun t ht => (H t).2 ht⟩

theorem Graph.Eqv.refl (g : Graph) : g.Eqv g := fun _ => Iff.rfl

/-- The IRI objects of the triples with subject IRI `s` and predicate `p`. -/
def objIris (g : Graph) (s p : String) : List String :=
  g.filterMap (fun t =>
    if t.s = .iri s ∧ t.p = p then (match t.o with | .iri o => some o | _ => none) else none)

theorem mem_objIris {g : Graph} {s p o : String} :
    o ∈ objIris g s p ↔ tri s p o ∈ g := by
  unfold objIris tri
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    split at h
    · rename_i c
      cases t with
      | mk ts tp to =>
        cases to with
        | iri x =>
          simp only [Option.some.injEq] at h
          simp only at c; rw [c.1, c.2, h] at ht; exact ht
        | bnode _ => simp at h
        | lit _ _ _ => simp at h
    · cases h
  · intro h
    exact ⟨_, h, by simp⟩

/-! ## Vocabulary used by the two documents -/

/-- `http://www.w3.org/ns/ldp#inbox` (LDN 3.1). -/
def ldpInbox : String := "http://www.w3.org/ns/ldp#inbox"
/-- `http://www.w3.org/ns/ldp#contains` (LDN 3.3.2, 3.4). -/
def ldpContains : String := "http://www.w3.org/ns/ldp#contains"
/-- `http://www.w3.org/ns/ldp#constrainedBy` (LDN 5.1). -/
def ldpConstrainedBy : String := "http://www.w3.org/ns/ldp#constrainedBy"
/-- `rdf:type`. -/
def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
/-- `ldp:Container` (LDN 3.3: "In LDP terms, an Inbox is a Container"). -/
def ldpContainer : String := "http://www.w3.org/ns/ldp#Container"
/-- `ldp:BasicContainer` (LDN 1.4: "comparable to an LDP BasicContainer"). -/
def ldpBasicContainer : String := "http://www.w3.org/ns/ldp#BasicContainer"

/-- Media type `application/ld+json` (JSON-LD). -/
def jsonLd : String := "application/ld+json"
/-- Media type `text/turtle`. -/
def turtle : String := "text/turtle"
/-- Media type `text/html`. -/
def textHtml : String := "text/html"
/-- Media type `application/x-www-form-urlencoded` (WebSub 5.1). -/
def formUrlencoded : String := "application/x-www-form-urlencoded"

/-! ## HTTP: methods, status codes, headers, messages -/

/-- HTTP request methods (RFC 7231 4); `other` keeps any extension method by name. -/
inductive Method where
  | GET | HEAD | POST | PUT | DELETE | OPTIONS | PATCH
  | other (name : String)
  deriving DecidableEq, Repr

/-- A status code (RFC 7231 6), as a number. -/
abbrev Status := Nat

/-- 2xx (Successful). -/
def is2xx (s : Status) : Bool := 200 ≤ s && s < 300
/-- 3xx (Redirection). -/
def is3xx (s : Status) : Bool := 300 ≤ s && s < 400
/-- 4xx (Client Error). -/
def is4xx (s : Status) : Bool := 400 ≤ s && s < 500
/-- 5xx (Server Error). -/
def is5xx (s : Status) : Bool := 500 ≤ s && s < 600

/-- A header field: name and (unparsed) value, as data. -/
abbrev Header := String × String

/-- The header section of a message: header fields in order (repeated names allowed). -/
abbrev Headers := List Header

/-- All values of the header fields named `n` (names compared case-insensitively,
RFC 7230 3.2). -/
def Headers.getAll (hs : Headers) (n : String) : List String :=
  hs.filterMap (fun h => if lower h.1 = lower n then some h.2 else none)

/-- The first value of header `n`, if any. -/
def Headers.get? (hs : Headers) (n : String) : Option String := (hs.getAll n).head?

/-- Header `n` is present. -/
def Headers.has (hs : Headers) (n : String) : Bool := !(hs.getAll n).isEmpty

/-- An HTTP request: method, absolute request URL (the effective request URI of RFC 7230 5.5;
the fragment is never part of it), header fields and optional body. -/
structure Request where
  method : Method
  url : String
  headers : Headers := []
  body : Option String := none
  deriving DecidableEq, Repr

/-- An HTTP response: status code, header fields, optional body. -/
structure Response where
  status : Status
  headers : Headers := []
  body : Option String := none
  deriving DecidableEq, Repr

/-! ## Parsed header values -/

/-- A media type (RFC 7231 3.1.1.1): `type/subtype` (the essence, lower case) and parameters,
e.g. `profile` (RFC 6906) or `charset`. -/
structure MediaType where
  essence : String
  params : List (String × String) := []
  deriving DecidableEq, Repr

/-- A media type without parameters. -/
def MediaType.plain (e : String) : MediaType := ⟨e, []⟩

/-- The value of parameter `n` (names case-insensitive). -/
def MediaType.param? (m : MediaType) (n : String) : Option String :=
  (m.params.find? (fun p => lower p.1 = lower n)).map (·.2)

/-- A `Link` header link-value (RFC 5988 5): target URI-Reference (unresolved), the
relation types of `rel` (space-separated in the header), and other parameters. -/
structure LinkValue where
  target : String
  rels : List String
  params : List (String × String) := []
  deriving DecidableEq, Repr

/-- The parameters of the HTTP machinery that the two documents delegate to other
specifications.  Every field is a parameter of the model; `Env.WF` states what the documents
assume of them. -/
structure Env where
  /-- RFC 7231 3.1.1.1: parse a `Content-Type` (or one element of `Accept-Post`) value. -/
  parseMediaType : String → Option MediaType
  /-- RFC 5988 / 8288: parse one `Link` header field value into link-values. -/
  parseLinks : String → List LinkValue
  /-- RFC 3986 5: resolve reference `r` against absolute base `b`. -/
  resolve : String → String → String
  /-- RFC 3986: the URL without its fragment identifier. -/
  stripFragment : String → String
  /-- RFC 3986: the URL has a fragment identifier. -/
  hasFragment : String → Bool
  /-- An RDF parser for every RDF syntax the party supports (JSON-LD, Turtle, RDFa in
  HTML, ...): media type, base URL, body; `none` if the media type is not an RDF syntax it
  knows or the body does not parse. -/
  parseRdf : MediaType → String → String → Option Graph
  /-- The matching serialiser: media type, base URL, graph. -/
  serialize : MediaType → String → Graph → Option String
  /-- RFC 7231 3.4.1 / 5.3.2 proactive negotiation: the `Accept` value (if any) and the
  media types the server can produce; the chosen media type, `none` meaning 406. -/
  negotiate : Option String → List String → Option String
  /-- The URL's host is `localhost` or a loopback IP address (LDN 3.2). -/
  isLoopback : String → Bool
  /-- The URL uses the `https` scheme (RFC 2818). -/
  isHttps : String → Bool

/-- What the documents assume of the delegated pieces. -/
structure Env.WF (E : Env) : Prop where
  /-- Removing the fragment leaves no fragment. -/
  strip_noFrag : ∀ u, E.hasFragment (E.stripFragment u) = false
  /-- A URL without fragment is its own fragment-free form. -/
  strip_id : ∀ u, E.hasFragment u = false → E.stripFragment u = u
  /-- Writing and reading back gives the same graph (LDN 3.3.2 "faithfully conveys the same
  information"). -/
  roundTrip : ∀ m b g s, E.serialize m b g = some s → E.parseRdf m b s = some g
  /-- A JSON-LD serialiser is available for every graph (needed by LDN 3.3.2). -/
  jsonLd_total : ∀ b g, (E.serialize (.plain jsonLd) b g).isSome
  /-- Negotiation picks one of the offered media types. -/
  negotiate_mem : ∀ a av m, E.negotiate a av = some m → m ∈ av
  /-- A client that asks only for JSON-LD gets JSON-LD if it is offered. -/
  negotiate_jsonLd : ∀ av, jsonLd ∈ av → E.negotiate (some jsonLd) av = some jsonLd
  /-- With no `Accept` header any offered type is acceptable (RFC 7231 5.3.2), so
  negotiation never fails on a non-empty offer. -/
  negotiate_none : ∀ av, av ≠ [] → (E.negotiate none av).isSome

/-- The media type of a message's `Content-Type` header. -/
def Env.contentType (E : Env) (hs : Headers) : Option MediaType :=
  (hs.get? "Content-Type").bind E.parseMediaType

/-- All link-values of all `Link` header fields. -/
def Env.links (E : Env) (hs : Headers) : List LinkValue :=
  (hs.getAll "Link").flatMap E.parseLinks

/-- The resolved targets of the link-values with relation type `rel` (compared
case-insensitively, RFC 5988 4.2), resolved against `base`. -/
def Env.linkTargets (E : Env) (base : String) (hs : Headers) (rel : String) : List String :=
  ((E.links hs).filter (fun lv => lv.rels.any (fun r => lower r = lower rel))).map
    (fun lv => E.resolve base lv.target)

/-- The RDF graph carried by a message body, parsed with its `Content-Type` and base URL. -/
def Env.bodyGraph (E : Env) (base : String) (hs : Headers) (body : Option String) :
    Option Graph :=
  match E.contentType hs, body with
  | some m, some b => E.parseRdf m base b
  | _, _ => none

/-! ## Reference implementations of the header grammars (simplified; examples only) -/

/-- Reference `Content-Type` parser: `type/subtype *( ";" name "=" value )`, lower-cased
essence, quotes removed.  Simplification: a quoted value may not contain `;`. -/
def refParseMediaType (s : String) : Option MediaType :=
  match splitL ';' s.toList with
  | [] => none
  | e :: ps =>
    let ess := trimL (lowerL e)
    if ess.isEmpty then none else
    some ⟨String.ofList ess, ps.map (fun p =>
      let (n, v) := splitFirst '=' (trimL p)
      (String.ofList (lowerL (trimL n)), String.ofList (unquote (trimL (v.getD [])))))⟩

/-- Reference parser of one link-value `<target> *( ";" param )`. -/
def refParseLinkValue (l : List Char) : Option LinkValue :=
  match splitL ';' l with
  | [] => none
  | t :: ps =>
    match unangle (trimL t) with
    | none => none
    | some tgt =>
      let prs := ps.map (fun p =>
        let (n, v) := splitFirst '=' (trimL p)
        (String.ofList (lowerL (trimL n)), String.ofList (unquote (trimL (v.getD [])))))
      let rel := ((prs.find? (fun p => p.1 = "rel")).map (·.2)).getD ""
      some ⟨String.ofList tgt,
        ((splitL ' ' rel.toList).filter (fun r => !r.isEmpty)).map String.ofList,
        prs.filter (fun p => p.1 ≠ "rel")⟩

/-- Reference `Link` header parser: comma-separated link-values.  Simplification: no comma
inside a URI or a quoted parameter. -/
def refParseLinks (s : String) : List LinkValue :=
  (splitL ',' s.toList).filterMap refParseLinkValue

/-- Reference `Accept-Post` / `Allow` list parser: comma-separated tokens. -/
def parseCommaList (s : String) : List String :=
  ((splitL ',' s.toList).map trimL).filter (fun l => !l.isEmpty) |>.map String.ofList

example : refParseMediaType "application/ld+json;profile=\"https://www.w3.org/ns/activitystreams\""
    = some ⟨"application/ld+json", [("profile", "https://www.w3.org/ns/activitystreams")]⟩ := by
  decide +kernel

example : refParseLinks "<http://example.org/inbox/>; rel=\"http://www.w3.org/ns/ldp#inbox\""
    = [⟨"http://example.org/inbox/", ["http://www.w3.org/ns/ldp#inbox"], []⟩] := by
  decide +kernel

example : parseCommaList "application/ld+json, text/turtle" = ["application/ld+json", "text/turtle"] := by
  decide +kernel

end LeanSemanticWeb.Specs.Ldn
