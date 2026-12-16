import Owl2Verify.SemWeb.Full.ConnegProfile.Qsa
/-!
  Owl2Verify.SemWeb.Full.ConnegProfile.Examples

  The document's examples (Content Negotiation by Profile, W3C Working Draft 20 November 2026),
  checked with `decide +kernel` against the translation.  `Link` headers are transcribed by hand
  into `LinkValue` lists (the RFC 8288 grammar is a parameter); `Accept-Profile` values and QSA
  URIs are parsed from the document's text by the reference parsers.  Expected values come from
  the document's text (its comments and the Turtle renderings), not from running the code.
-/

namespace Owl2Verify.SemWeb.Full.ConnegProfile.Examples

open Owl2Verify.SemWeb.Full.ConnegProfile

def resA : URI := "http://example.org/resource/a"
def urnX : URI := "urn:example:profile:x"
def urnY : URI := "urn:example:profile:y"
def profX : URI := "http://example.org/profile/x"
def profY : URI := "http://example.org/profile/y"
def profZ : URI := "http://example.org/profile/z"
def oX : URI := "http://otherexample.org/profile/x"
def oY : URI := "http://otherexample.org/profile/y"
def oZ : URI := "http://otherexample.org/profile/z"

/-- A link value with `rel`, `type` and `formats` (the shape used throughout the document). -/
def lk (target rel : URI) (type_ : Option String) (formats : Option URI) : LinkValue :=
  { target := target, rel := rel,
    params := (type_.toList.map ("type", ·)) ++ (formats.toList.map ("formats", ·)) }

/-! ## 7.2 Profile identification -/

/-- 7.2: an HTTP URI meets the SHOULD; a URN is allowed ("MAY") but does not. -/
example : isHttpUri profX = true ∧ isHttpUri urnX = false := by decide +kernel

/-- 7.2: a mapping giving one token two URIs is ambiguous. -/
example : TokenMap.unambiguous [("x", profX), ("y", profY)] = true ∧
    TokenMap.unambiguous [("x", profX), ("x", profY)] = false := by decide +kernel

/-! ## 1 Introduction / 7.3.2: choosing among profiles of a hierarchy -/

def dcat : URI := "http://www.w3.org/ns/dcat#"
def dcatAp : URI := "urn:ex:dcat-ap"
def geoDcatAp : URI := "https://joinup.ec.europa.eu/release/geodcat-ap-v10"
def statDcatAp : URI := "https://joinup.ec.europa.eu/release/statdcat-ap/101"
def myOrg : URI := "urn:ex:MyOrgDCATProfile"

/-- 1: DCAT-AP profiles DCAT; GeoDCAT-AP and StatDCAT-AP profile DCAT-AP (7.3.2, [DX-PROF]);
MyOrgDCATProfile profiles DCAT-AP. -/
def dcatRegistry : Registry :=
  [ ⟨dcat, .data, []⟩, ⟨dcatAp, .data, [dcat]⟩, ⟨geoDcatAp, .data, [dcatAp]⟩,
    ⟨statDcatAp, .data, [dcatAp]⟩, ⟨myOrg, .data, [dcatAp]⟩ ]

theorem dcat_registry_ok :
    dcatRegistry.kindsCoherent = true ∧
    (dcatRegistry.lookup geoDcatAp).map dcatRegistry.isDataProfile = some true ∧
    dist dcatRegistry geoDcatAp dcat = some 2 ∧ dist dcatRegistry dcat geoDcatAp = none := by
  decide +kernel

def repDcat : Representation := { format := some "text/turtle", conformsTo := [dcat] }
def repGeo : Representation := { format := some "text/turtle", conformsTo := [geoDcatAp] }
def repMyOrg : Representation := { format := some "text/turtle", conformsTo := [myOrg] }

/-- 1: "ask specifically for a representation conforming to one specific profile, for example
[GeoDCAT-AP]": the GeoDCAT-AP representation is chosen. -/
example : select dcatRegistry [repDcat, repGeo, repMyOrg] (some repDcat) [geoDcatAp] =
    some repGeo := by decide +kernel

/-- 1: "When no profile or an unsupported profile is requested, a server returns default content
conforming to the default profile supported by the server." -/
example : select dcatRegistry [repDcat, repGeo] (some repDcat) [] = some repDcat ∧
    select dcatRegistry [repDcat, repGeo] (some repDcat) ["urn:ex:unknown"] = some repDcat := by
  decide +kernel

/-- 7.3.2 "an exact match, followed the next most specific profile": asking for DCAT-AP, with no
exact DCAT-AP representation, the narrower GeoDCAT-AP one (distance 1) wins over plain DCAT,
which does not conform to DCAT-AP. -/
example : select dcatRegistry [repDcat, repGeo] none [dcatAp] = some repGeo ∧
    rank dcatRegistry [dcatAp] repGeo = some (0, 1) ∧ rank dcatRegistry [dcatAp] repDcat = none := by
  decide +kernel

/-- 7.3.2 GeoDCAT-AP / StatDCAT-AP: "a response using profile URIs for [GeoDCAT-AP] and
[STATDCAT-AP]" indicates each independent profile; DCAT-AP alone, or GeoDCAT-AP alone, does not. -/
example :
    let rep : Representation := { conformsTo := [geoDcatAp, statDcatAp, dcatAp] }
    indicatesIndependent dcatRegistry rep [geoDcatAp, statDcatAp] = true ∧
    indicatesIndependent dcatRegistry rep [geoDcatAp] = false ∧
    indicatesIndependent dcatRegistry rep [dcatAp] = false := by
  decide +kernel

/-! ## 7.3.1 Example 4 (QSA list profiles) -/

def ex4Req : QsaRequest := QsaRequest.ofUri "http://example.org/resource/a?_profile=alt"

/-- Example 4: `GET /resource/a?_profile=alt` is a list profiles request. -/
example : qsaToAbstract stdKeys id ex4Req = some (.listProfiles resA) := by decide +kernel

def ex4Links : List LinkValue :=
  [ ⟨cnprQsa, "profile", []⟩,
    lk "http://example.org/resource/a?_profile=profile-x&_mediatype=text/html" "canonical"
      (some "text/html") (some oX),
    lk "http://example.org/resource/a?_profile=profile-x&_mediatype=application/xml" "alternate"
      (some "application/xml") (some oX),
    lk "http://example.org/resource/a?_profile=profile-y&_mediatype=application/xml" "alternate"
      (some "application/xml") (some oY) ]

/-- Example 4: "representations are available that conform to Profile X & Y and ... the Profile
X-conformant representations are available in HTML & XML"; the response conforms to `cnpr:qsa`. -/
example :
    let d := linksToAltr resA ex4Links
    d.profiles = [oX, oY] ∧ d.allReps.length = 3 ∧
    (d.defaultRep.bind (·.format)) = some "text/html" ∧ profileLinks ex4Links = [cnprQsa] := by
  decide +kernel

/-! ## 7.3.2 Examples 5, 6, 7 (HTTP get resource by profile) -/

/-- Example 5: `Accept-Profile: <http://example.org/profile/x>` and the response's
`Link: <http://example.org/profile/x>; rel="profile"`. -/
example : parseAcceptProfile "<http://example.org/profile/x>" = some [(.uri profX, 1000)] ∧
    profileLinks [⟨profX, "profile", []⟩] = [profX] := by decide +kernel

/-- Example 6: a server answering a request for profile x with a 303 to the information resource
`/info-resource/b`, indicating x. -/
def ex6Server : Server :=
  { registry := [], tokens := fun _ => [], reps := fun _ => [], default := fun _ => none,
    respond := fun
      | .listProfiles _ => .profiles [.uri profX] []
      | .getByProfile _ prefs =>
        if prefs = [.uri profX] then .redirect "http://example.org/info-resource/b" [profX]
        else .representation {} [] }

/-- Example 6 meets 7.3.2 "If a server redirects to another resource it MUST indicate the selected
choice of profile from the list requested by the client". -/
theorem ex6_redirect_ok : ex6Server.RedirectIndicatesChoice := by
  intro res prefs loc ind h _
  simp only [ex6Server] at h
  split at h
  · rename_i hp
    simp only [Response.redirect.injEq] at h
    obtain ⟨-, rfl⟩ := h
    subst hp
    exact ⟨.uri profX, List.mem_singleton_self _, profX, rfl, List.mem_singleton_self _⟩
  · cases h

/-- Example 7: Profile Y is a profile of Profile X; Profile Z is unrelated. -/
def ex7Registry : Registry := [⟨profX, .data, []⟩, ⟨profY, .data, [profX]⟩, ⟨profZ, .data, []⟩]

/-- Example 7: "The server is able to respond with a representation of Resource a according to
Profile Y which it knows is a profile of Profile X" and lists X, Y and Z. -/
example :
    let rep : Representation := { conformsTo := [profY, profZ] }
    select ex7Registry [rep] none [profX] = some rep ∧
    rep.conformsTrans ex7Registry profX = true ∧
    indicatesIndependent ex7Registry rep [profX, profY, profZ] = true := by
  decide +kernel

/-! ## 8.2.1 Examples 8, 9, 10 (HTTP list profiles, Figure 3 mapping) -/

def ex8Links : List LinkValue :=
  [ lk resA "canonical" (some "text/turtle") (some urnX),
    lk resA "alternate" (some "text/turtle") (some urnY),
    lk resA "alternate" (some "application/xml") (some urnX),
    lk resA "alternate" (some "application/xml") (some urnY),
    lk resA "alternate" (some "text/html") none ]

/-- Example 8: "the resource http://example.org/resource/a available in the Media Types
application/xml, text/html and text/turtle. The text/html representation has no profile, whereas
the application/xml and text/turtle representations are both available in the profiles
urn:example:profile:x and urn:example:profile:y", default x in Turtle; "the URI of the resource
remains unchanged" (all representations are blank nodes). -/
example :
    let d := linksToAltr resA ex8Links
    d.profiles = [urnX, urnY] ∧ d.allReps.length = 5 ∧
    d.defaultRep = some { format := some "text/turtle", conformsTo := [urnX] } ∧
    d.allReps.all (·.id.isNone) = true ∧
    (d.allReps.filter (·.conformsTo.isEmpty)).map (·.format) = [some "text/html"] := by
  decide +kernel

def ex9Links : List LinkValue :=
  [ lk "http://example.org/resource/a.prof1.ttl" "canonical" (some "text/turtle") (some urnX),
    lk resA "alternate" (some "text/turtle") (some urnY),
    lk "http://example.org/resource/a.prof1.xml" "alternate" (some "application/xml") (some urnX),
    lk resA "alternate" (some "application/xml") (some urnY),
    lk resA "alternate" (some "text/html") none ]

/-- Example 9: "Content-Location URIs are only used as context URIs for resources conforming to
profile urn:example:profile:x". -/
example :
    ((linksToAltr resA ex9Links).allReps.filter (·.id.isSome)).all
      (·.conformsTo == [urnX]) = true ∧
    ((linksToAltr resA ex9Links).allReps.filter (·.id.isSome)).length = 2 := by
  decide +kernel

def resDiff : URI := "http://example.org/resource/different"

def ex10Links : List LinkValue :=
  [ lk resA "canonical" (some "text/turtle") (some urnX),
    lk resA "alternate" (some "text/turtle") (some urnY),
    lk resA "alternate" (some "application/xml") (some urnX),
    lk resDiff "alternate" (some "application/xml") (some urnY),
    lk resA "alternate" (some "text/html") none ]

/-- Example 10, the Turtle rendering, transcribed (blank nodes numbered in order, the default
first; the fourth representation is `<http://example.org/resource/different>`). -/
def ex10Graph : Graph :=
  let a : Term := .iri resA
  [ ⟨a, altrHasDefaultRepresentation, .bnode 0⟩,
    ⟨.bnode 0, dctFormat, .lit "text/turtle"⟩, ⟨.bnode 0, dctConformsTo, .iri urnX⟩,
    ⟨a, altrHasRepresentation, .bnode 1⟩,
    ⟨.bnode 1, dctFormat, .lit "text/turtle"⟩, ⟨.bnode 1, dctConformsTo, .iri urnY⟩,
    ⟨a, altrHasRepresentation, .bnode 2⟩,
    ⟨.bnode 2, dctFormat, .lit "application/xml"⟩, ⟨.bnode 2, dctConformsTo, .iri urnX⟩,
    ⟨a, altrHasRepresentation, .iri resDiff⟩,
    ⟨.bnode 4, dctFormat, .lit "text/html"⟩,
    ⟨a, altrHasRepresentation, .bnode 4⟩,
    ⟨.iri resDiff, dctFormat, .lit "application/xml"⟩, ⟨.iri resDiff, dctConformsTo, .iri urnY⟩ ]

/-- Example 10: the Figure 3 mapping of the `Link` header gives exactly the document's Turtle. -/
theorem ex10_mapping : ((linksToAltr resA ex10Links).toGraph false).eqvB ex10Graph = true := by
  decide +kernel

/-- Example 17: the HTML table of Example 10's information (profile, Media Type, default?), one
row per representation, in table order. -/
def ex17Rows : List (Option URI × Option String × Bool) :=
  [ (some urnX, some "text/turtle", true), (some urnY, some "text/turtle", false),
    (some urnX, some "application/xml", false), (some urnY, some "application/xml", false),
    (none, some "text/html", false) ]

/-- Example 17 carries the same information as Example 10's `Link` header. -/
example :
    let d := linksToAltr resA ex10Links
    (d.defaultRep.toList.map (fun r => (r.conformsTo.head?, r.format, true)) ++
      d.otherReps.map (fun r => (r.conformsTo.head?, r.format, false))) = ex17Rows := by
  decide +kernel

/-! ## 8.2.1.2 and 9.1: Examples 11, 12, 21 (token mappings) -/

def ex11Link : LinkValue :=
  { target := profProfile, rel := "type",
    params := [("token", "igsn-r1"), ("anchor", "http://schema.igsn.org/description/1.0")] }

/-- Examples 11 and 21: the profile URI in `anchor` is linked to the token `igsn-r1`; the token
value is a valid `token` and its quoted form a valid `quoted-string` (9.1). -/
example : tokenOfLink ex11Link = some ("igsn-r1", "http://schema.igsn.org/description/1.0") ∧
    ex11Link = tokenLink "igsn-r1" "http://schema.igsn.org/description/1.0" ∧
    tokenAttrValueOk "igsn-r1" = true ∧ tokenAttrValueOk "\"igsn-r1\"" = true ∧
    tokenAttrValueOk "igsn r1" = false := by
  decide +kernel

def marcDnb : URI := "urn:example:profile:marc21-dnb"
def marcLoc : URI := "http://example.org/profiles/marc21-loc"

def ex12Links : List LinkValue :=
  [ tokenLink "dnb" marcDnb, tokenLink "loc" marcLoc,
    lk "http://example.org/resource/a.profdnb.ttl" "canonical" (some "text/turtle") (some marcDnb),
    lk "http://example.org/resource/a.profloc.ttl" "alternate" (some "text/turtle") (some marcLoc),
    lk "http://example.org/resource/a.profdnb.xml" "alternate" (some "application/xml") (some marcDnb),
    lk "http://example.org/resource/a.profloc.xml" "alternate" (some "application/xml") (some marcLoc),
    lk "http://example.org/resource/a.html" "alternate" (some "text/html") none ]

/-- Example 12: "The Profile with URI urn:example:profile:marc21-dnb is mapped to the token "dnb"
and the Profile with URI http://example.org/profiles/marc21-loc is mapped to the token "loc"";
the token links do not disturb the Alternate Representations reading. -/
example :
    tokenMapOfLinks ex12Links = [("dnb", marcDnb), ("loc", marcLoc)] ∧
    (tokenMapOfLinks ex12Links).unambiguous = true ∧
    (ProfileId.token "loc").resolve (tokenMapOfLinks ex12Links) = some marcLoc ∧
    (linksToAltr resA ex12Links).profiles = [marcDnb, marcLoc] := by
  decide +kernel

/-! ## 8.2.2 Example 13 and A.1.1 -/

/-- Example 13 and R.1.2.d: `Accept-Profile: <urn:example:profile:x>;q=1.0,<urn:example:profile:y>;q=0.6`
"with 'q' values indicating a higher preference for the first". -/
example :
    parseAcceptProfile "<urn:example:profile:x>;q=1.0,<urn:example:profile:y>;q=0.6" =
      some [(.uri urnX, 1000), (.uri urnY, 600)] ∧
    profilePrefs [(.uri urnY, 600), (.uri urnX, 1000)] = [.uri urnX, .uri urnY] := by
  decide +kernel

/-- R.1.2.b: URIs MUST be in angle brackets (an unbracketed URN is rejected); R.1.2.c: commas or
separate fields; a token is allowed unbracketed (8.2.1.2). -/
example :
    acceptProfileOk ["urn:example:profile:x"] = false ∧
    acceptProfileOk ["<urn:example:profile:x"] = false ∧
    parseAcceptProfileFields ["<urn:example:profile:x>", "<urn:example:profile:y>;q=0.5"] =
      some [(.uri urnX, 1000), (.uri urnY, 500)] ∧
    parseAcceptProfile "dnb, <urn:example:profile:y>;q=0.6" =
      some [(.token "dnb", 1000), (.uri urnY, 600)] := by
  decide +kernel

def ex13Reps : List Representation :=
  [ { format := some "application/xml", conformsTo := [urnY] },
    { format := some "text/turtle", conformsTo := [urnY] },
    { format := some "application/xml", conformsTo := [urnX] },
    { format := some "text/turtle", conformsTo := [urnX] } ]

/-- Example 13: with `Accept: text/turtle;q=0.8, application/xml;q=0.5`, the server returns Turtle
conforming to `urn:example:profile:x` ("Content-Type: text/turtle", "Link:
<urn:example:profile:x>; rel="profile""). -/
example :
    negotiate [] [(urnX, 1000), (urnY, 600)] [("text/turtle", 800), ("application/xml", 500)]
      ex13Reps none = some { format := some "text/turtle", conformsTo := [urnX] } := by
  decide +kernel

/-- 8.2 profile dominance: a listed-profile representation in a disliked Media Type beats an
unlisted-profile one in the preferred Media Type. -/
example :
    negotiate [] [(urnX, 1000)] [("text/turtle", 1000), ("application/xml", 100)]
      [{ format := some "text/turtle", conformsTo := [urnY] },
       { format := some "application/xml", conformsTo := [urnX] }] none =
      some { format := some "application/xml", conformsTo := [urnX] } := by
  decide +kernel

/-- 7.1 says profile negotiation and negotiation on other aspects "will not affect each other";
under the 8.2 rule the Media Type chosen does depend on the profile preferences (Observation 2):
the negotiation function of 8.2 is not independent in the sense of 7.1. -/
theorem dims_not_independent :
    ¬ IndependentDimensions
      (fun (pp : List (URI × Nat)) (acc : List (String × Nat)) =>
        negotiate [] pp acc
          [{ format := some "text/turtle", conformsTo := [urnY] },
           { format := some "application/xml", conformsTo := [urnX] }] none)
      (fun o => o.map (·.conformsTo)) (fun o => o.bind (·.format)) := by
  intro h
  have := h.2 [(urnX, 1000)] [(urnY, 1000)] [("text/turtle", 1000), ("application/xml", 100)]
  revert this
  decide +kernel

/-! ## 7.5 Order of precedence -/

/-- 7.5 "the common case of client sending default headers but asking for a specific
representation": the QSA choice wins over `Accept-Profile`. -/
example :
    let q := qsaToAbstract stdKeys id (QsaRequest.ofUri "http://example.org/resource/a?_profile=x")
    let qsaPrefs := match q with | some (.getByProfile _ p) => some p | _ => none
    precedence qsaPrefs (profilePrefs [(.uri profY, 1000)]) = [.token "x"] := by
  decide +kernel

/-! ## 8.3 Examples 14, 15, 16, 18, 19, 20 and the 8.3.3 list -/

def ex15Req : QsaRequest :=
  QsaRequest.ofUri "http://example.com/path/to/resource/a?_profile=prof-01&_mediatype=text/turtle"

/-- Examples 14 and 15: the token `prof-01` "appended to the resource's URI as a Query String
Argument", and a Media Type preference that does not change the profile request (R.2.1.d). -/
example :
    qsaToAbstract stdKeys id (QsaRequest.ofUri "http://example.com/path/to/resource/a?_profile=prof-01") =
      some (.getByProfile "http://example.com/path/to/resource/a" [.token "prof-01"]) ∧
    qsaToAbstract stdKeys id ex15Req =
      some (.getByProfile "http://example.com/path/to/resource/a" [.token "prof-01"]) ∧
    qsaMediaPrefs stdKeys id ex15Req = ["text/turtle"] := by
  decide +kernel

/-- 8.3.3: `GET /resource/a?_profile=profile-z,<http://example.org/profile/y>,profile-x`, "in that
preference order". -/
example :
    parseProfileList "profile-z,<http://example.org/profile/y>,profile-x" =
      some [.token "profile-z", .uri profY, .token "profile-x"] ∧
    parseProfileList "http://example.org/profile/y" = none := by
  decide +kernel

/-- Example 16: `_profile=alt&_mediatype=application/json` is a list profiles request answered in
JSON; the `Link` header lists X (JSON, XML) and Y (XML) and the body's token mapping. -/
example :
    qsaToAbstract stdKeys id (QsaRequest.ofUri
      "http://example.org/resource/a?_profile=alt&_mediatype=application/json") =
      some (.listProfiles resA) ∧
    (linksToAltr resA
      [ ⟨cnprQsa, "profile", []⟩,
        lk "http://example.org/resource/a?_profile=profile-x&_mediatype=application/json"
          "canonical" (some "application/json") (some oX),
        lk "http://example.org/resource/a?_profile=profile-x&_mediatype=application/xml"
          "alternate" (some "application/xml") (some oX),
        lk "http://example.org/resource/a?_profile=profile-y&_mediatype=application/xml"
          "alternate" (some "application/xml") (some oY) ]).profiles = [oX, oY] := by
  decide +kernel

/-- Example 18: "Rather than: GET /single/endpoint?resource=http://example.org/resource/X&..." —
the first form breaks the R.2.1.b SHOULD NOT, the second ("Use:") meets it. -/
example :
    ¬ fixedKeySystem.R_x_1_b (QsaRequest.ofUri
      "http://example.org/single/endpoint?resource=http://example.org/resource/X&_profile=Y&_mediatype=Z") ∧
    fixedKeySystem.R_x_1_b (QsaRequest.ofUri
      "http://example.org/resource/X?_profile=Y&_mediatype=Z") := by
  unfold QsaSystem.R_x_1_b
  decide +kernel

/-- Examples 19 and 20: a QSA Alternate Keywords server using `view` and `format`. -/
def viewKeys : QsaKeys := ⟨"view", some "format", "altrep"⟩

def ex20Links : List LinkValue :=
  [ lk "http://example.org/resource/a?view=profile-x&format=text/html" "canonical"
      (some "application/html") (some oX),
    lk "http://example.org/resource/a?view=profile-x&format=text/turtle" "alternate"
      (some "text/turtle") (some oX),
    lk "http://example.org/resource/a?view=profile-y&format=application/xml" "alternate"
      (some "application/xml") (some oY),
    lk "http://example.org/resource/a?view=altrep&format=application/ld+json" "alternate"
      (some "application/ld+json") (some altrModelUri) ]

/-- Example 20: "for resource /resource/a there is a representation of it that conforms to the
specification/profile http://www.w3.org/ns/dx/connegp/altr", and "the QSA view=altrep can be used
to formulate a request for a Alternate Profiles Data Model-conformant response". -/
example :
    ex20Links.any (fun l => isRepLink l && l.param "formats" == some altrModelUri) = true ∧
    (linksToAltr resA ex20Links).profiles = [oX, oY, altrModelUri] ∧
    qsaToAbstract viewKeys id (QsaRequest.ofUri "http://example.org/resource/a?view=altrep") =
      some (.listProfiles resA) ∧
    qsaToAbstract stdKeys id (QsaRequest.ofUri "http://example.org/resource/a?view=profile-x") =
      some (.getByProfile resA []) := by
  decide +kernel

/-! ## A.4: Examples 22, 23, 24 and the OWL ontology -/

def rep1 : URI := ":rep-1"
def rep2 : URI := ":rep-2"
def rep3 : URI := ":rep-3"
def rep4 : URI := ":rep-4"
def rep5 : URI := ":rep-5"

/-- Example 23: "This Resource A has 3 Representations, the 3rd of which is the default". -/
def ex23 : AltrDescription :=
  { resource := resA,
    defaultRep := some { id := some rep3, conformsTo := [oZ] },
    otherReps := [{ id := some rep1, conformsTo := [oX] }, { id := some rep2, conformsTo := [oY] }] }

/-- Example 23's Turtle, transcribed (label omitted). -/
def ex23Graph : Graph :=
  let a : Term := .iri resA
  [ ⟨a, rdfType, .iri rdfsResource⟩,
    ⟨a, altrHasRepresentation, .iri rep1⟩, ⟨a, altrHasRepresentation, .iri rep2⟩,
    ⟨a, altrHasRepresentation, .iri rep3⟩, ⟨a, altrHasDefaultRepresentation, .iri rep3⟩,
    ⟨.iri rep1, rdfType, .iri altrRepresentation⟩, ⟨.iri rep1, dctConformsTo, .iri oX⟩,
    ⟨.iri rep2, rdfType, .iri altrRepresentation⟩, ⟨.iri rep2, dctConformsTo, .iri oY⟩,
    ⟨.iri rep3, rdfType, .iri altrRepresentation⟩, ⟨.iri rep3, dctConformsTo, .iri oZ⟩ ]

/-- Example 23: the description renders into the document's triples, and with the RDFS reading of
the A.4.1 ontology (sub-property and domain) every triple of the document is entailed. -/
theorem ex23_render :
    (ex23.toGraph true).all (fun t => ex23Graph.contains t) = true ∧
    ex23Graph.all (fun t => (rdfsClose altrOntology 2 (ex23.toGraph true)).contains t) = true := by
  decide +kernel

/-- A.4.1 as written: `altr:hasDefaultRepresentation rdfs:domain altr:Representation`, so the
resource of Example 23 is entailed to be an `altr:Representation` (Observation 7). -/
theorem ex23_resource_is_representation :
    (rdfsClose altrOntology 2 ex23Graph).contains ⟨.iri resA, rdfType, .iri altrRepresentation⟩ =
      true := by
  decide +kernel

/-- Example 22: five representations, the third the default; per profile z, `rep-3` is flagged as
the profile's default (the extension of A.4.2). -/
def ex22 : AltrDescription :=
  { resource := resA,
    defaultRep := some { id := some rep3, format := some "text/html", conformsTo := [oZ],
                         isProfilesDefault := true },
    otherReps := [{ id := some rep1, format := some "application/xml", conformsTo := [oX] },
                  { id := some rep2, conformsTo := [oY] },
                  { id := some rep4, format := some "text/turtle", conformsTo := [oZ] },
                  { id := some rep5, format := some "application/ld+json", conformsTo := [oZ] }] }

/-- Example 22: "Some of the Representations conform to the same Standard but are formatted
according to different Media Types. Some Representations contain no Media Type information";
one profile default per profile. -/
example :
    ex22.allReps.length = 5 ∧ ex22.profilesDefaultUnique = true ∧
    (ex22.allReps.filter (·.conformsTo == [oZ])).length = 3 ∧
    (ex22.allReps.filter (·.format.isNone)).length = 1 := by
  decide +kernel

/-- Example 24: the `Link` header form of Example 23, "identified only by the combination of the
Resource URI, the URI of the Standard to which they conform and the rel attribute". -/
example :
    let d := linksToAltr resA
      [ lk resA "alternate" none (some oX), lk resA "alternate" none (some oY),
        lk resA "canonical" none (some oZ) ]
    d.defaultRep.map (·.conformsTo) = some [oZ] ∧ d.profiles = [oZ, oX, oY] ∧
    d.allReps.all (·.id.isNone) = true := by
  decide +kernel

/-- A.4.1 / A.4.2: the ontology's declarations as RDF (6 + 3 declarations). -/
example : (altrOntology.flatMap OntDecl.triples).length = 10 ∧
    (altrExtension.flatMap OntDecl.triples).length = 5 := by decide +kernel

/-- 4: the `altr` prefix expands to the namespace used by `altrHasRepresentation`. -/
example : expand "altr" "hasRepresentation" = altrHasRepresentation := by decide +kernel

/-! ## A.3 / A.5: conformance claims with `dcterms:conformsTo` -/

/-- A.3 "in the best case, would be one of the profile URIs": a system claiming `cnpr:qsa`
thereby (through the A.2 hierarchy) claims `cnpr:qsa-alt` and the specification. -/
example :
    let sys : Representation := { conformsTo := [cnprQsa] }
    sys.conformsTrans cnprRegistry cnprQsaAlt = true ∧
    sys.conformsTrans cnprRegistry connegSpecUri = true ∧
    sys.conformsTrans cnprRegistry cnprHttp = false := by
  decide +kernel

/-- 9.1 / RFC 9110 5.6.4: a `quoted-string` may contain `quoted-pair` escapes, and an unescaped
inner quote or a dangling backslash is rejected. -/
example : tokenAttrValueOk "\"a\\\"b\"" = true ∧ tokenAttrValueOk "\"a\"b\"" = false ∧
    tokenAttrValueOk "\"a\\\"" = false := by
  decide +kernel

/-- A.2 Code Listing 1: the five annotated resources carry the labels of Figure 2. -/
example : (cnprAnnotations.map (·.label)).length = 5 ∧
    (cnprAnnotations.find? (·.uri == cnprQsa)).map (·.label) = some "QSA Functional Profile" := by
  decide +kernel

/-- A.3 Code Listing 2: the imaginary web service claims conformance to the QSA Alternate
Keywords Functional Profile (`dcterms:conformsTo`), one of the register's four URIs. -/
example :
    let svc : Representation := { conformsTo := ["http://www.w3.org/ns/dx/connegp/profile/qsa-alt"] }
    svc.conformsTrans cnprRegistry connegSpecUri = true ∧
    cnprRegister.contains "http://www.w3.org/ns/dx/connegp/profile/qsa-alt" = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ConnegProfile.Examples
