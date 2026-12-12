import Owl2Verify.SemWeb.Full.Powder.Regex

/-!
# POWDER: Grouping of Resources (W3C Recommendation, 1 September 2009)

Translation of <https://www.w3.org/TR/powder-grouping/> ("GROUP" below): white-space separated
lists, the IRI components and their extraction (2.1, Table 2), the IRI constraints (Table 3,
2.1.1-2.1.3, 2.2, 2.3, 2.5), canonicalisation (2.1.4) and data encoding (2.1.5), the
operational meaning of each constraint and of an IRI set (1.2, 2.6), and the conformance
criteria (4, Appendix A).

Parameters (things the document delegates): Unicode Normalization Form C, the IDNA ToASCII
operation (RFC 3490), the default port of a scheme, and the regular-expression engine
(`RegexEngine`).  They are fields of `CanonParams` or explicit arguments.
-/

namespace Owl2Verify.SemWeb.Full.Powder

/-! ## Small list helpers (kernel-reducible) -/

/-- `xs` occurs as a contiguous part of `ys`. -/
def isInfixB (xs : List Char) : List Char → Bool
  | [] => xs.isEmpty
  | y :: ys => xs.isPrefixOf (y :: ys) || isInfixB xs ys

/-- Split a list at every occurrence of `d`, dropping `d`. -/
def splitAt (d : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == d then [] :: splitAt d cs
    else match splitAt d cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

/-- Index-free "take up to the first character satisfying `p`". -/
def spanUntil (p : Char → Bool) (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (fun c => !p c), cs.dropWhile (fun c => !p c))

/-- ASCII lower case (GROUP 2.1.4.2 "Change the scheme and host strings to ASCII lowercase"). -/
def asciiLower (cs : List Char) : List Char :=
  cs.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Are all characters ASCII? -/
def allAscii (cs : List Char) : Bool := cs.all fun c => c.toNat < 128

/-! ## White-space separated lists (GROUP 1, DR 1.2, FORMAL 4.1) -/

/-- FORMAL 4.1 "White space is any of U+0009, U+000A, U+000D and U+0020." -/
def isPowderWs (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r' || c == ' '

/-- GROUP 1 / DR 1.2 step 1: "replace any sequence of space characters with a single #x20
character, dropping any leading or trailing #x20 character". -/
def collapseWs (cs : List Char) : List Char :=
  let rec go : List Char → Bool → List Char
    | [], _ => []
    | c :: rest, pendingSpace =>
      if isPowderWs c then go rest true
      else (if pendingSpace then [' ', c] else [c]) ++ go rest false
  match go cs false with
  | ' ' :: rest => rest
  | r => r

/-- GROUP 1 / DR 1.2 step 2: "chopping the resulting string at each occurrence of a #x20
character, dropping that character in the process".  The empty string yields no item. -/
def tokens (s : String) : List String :=
  let c := collapseWs s.toList
  if c.isEmpty then [] else (splitAt ' ' c).map String.ofList

/-! ## IRI components (GROUP 2.1, Table 2) -/

/-- GROUP 2.1 "scheme://iuser@ihost:port/ipath?iquery#ifragment": the components of Table 2. -/
structure IriParts where
  scheme : Option String
  userinfo : Option String
  host : Option String
  port : Option String
  path : String
  query : Option String
  fragment : Option String
  deriving Repr, DecidableEq

/-- Whether an authority (`//...`) was present. -/
def IriParts.hasAuthority (p : IriParts) : Bool := p.host.isSome

/-- GROUP 2.1 splitting regular expression
`^(([^:/?#]+):)?(//((([^/?#]*)@)?([^/?#:]*)(:([^/?#]*))?))?([^?#]*)(\?([^#]*))?(#(.*))?`
with the variables of Table 2 ($2 scheme, $6 iuserinfo, $7 ihost, $9 port, $10 ipath,
$12 iquery, $14 ifragment).  Written directly as a function: the scheme is a non-empty prefix
free of `:/?#` followed by `:`; the user info extends to the LAST `@` of the authority (the
regex group is greedy); the host extends to the first `:`. -/
def splitIri (s : String) : IriParts :=
  let cs := s.toList
  let (pre, rest0) := spanUntil (fun c => c == ':' || c == '/' || c == '?' || c == '#') cs
  let (scheme, rest1) :=
    match rest0 with
    | ':' :: r => if pre.isEmpty then (none, cs) else (some pre, r)
    | _ => (none, cs)
  let (auth, rest2) :=
    match rest1 with
    | '/' :: '/' :: r =>
      let (a, r') := spanUntil (fun c => c == '/' || c == '?' || c == '#') r
      (some a, r')
    | _ => (none, rest1)
  let (userinfo, host, port) :=
    match auth with
    | none => (none, none, none)
    | some a =>
      let rev := a.reverse
      let (hpRev, uiRev) := spanUntil (· == '@') rev
      let (ui, hp) :=
        match uiRev with
        | '@' :: u => (some u.reverse, hpRev.reverse)
        | _ => (none, a)
      let (h, pr) := spanUntil (· == ':') hp
      let port := match pr with
        | ':' :: p => some p
        | _ => none
      (ui.map String.ofList, some (String.ofList h), port.map String.ofList)
  let (path, rest3) := spanUntil (fun c => c == '?' || c == '#') rest2
  let (query, rest4) :=
    match rest3 with
    | '?' :: r =>
      let (q, r') := spanUntil (· == '#') r
      (some (String.ofList q), r')
    | _ => (none, rest3)
  let fragment :=
    match rest4 with
    | '#' :: f => some (String.ofList f)
    | _ => none
  { scheme := scheme.map String.ofList, userinfo, host, port,
    path := String.ofList path, query, fragment }

/-- Recompose an IRI from its components (RFC 3986 5.3). -/
def IriParts.toString (p : IriParts) : String :=
  let s := match p.scheme with | some s => s ++ ":" | none => ""
  let a := match p.host with
    | some h =>
      "//" ++ (match p.userinfo with | some u => u ++ "@" | none => "") ++ h ++
        (match p.port with | some pt => ":" ++ pt | none => "")
    | none => ""
  let q := match p.query with | some q => "?" ++ q | none => ""
  let f := match p.fragment with | some f => "#" ++ f | none => ""
  s ++ a ++ p.path ++ q ++ f

/-! ## Parameters of canonicalisation -/

/-- Things GROUP 2.1.3-2.1.5 delegate to other specifications. -/
structure CanonParams where
  /-- "Normalize to Form C, as defined in Character Model for the World Wide Web 1.0". -/
  nfc : String → String
  /-- RFC 3490 ToASCII "with the UseSTD3ASCIIRules flag unset and the AllowUnassigned flag
  set"; `none` is failure ("Behavior if the ToASCII operation fails is undefined"). -/
  toAscii : String → Option String
  /-- "the default port for the scheme". -/
  defaultPort : String → Option String

/-- A simple instance: NFC and ToASCII are the identity on ASCII input (ToASCII fails on
non-ASCII input), default ports for http (80), https (443) and ftp (21). -/
def asciiParams : CanonParams where
  nfc s := s
  toAscii s := if allAscii s.toList then some s else none
  defaultPort sch :=
    if sch == "http" then some "80"
    else if sch == "https" then some "443"
    else if sch == "ftp" then some "21"
    else none

/-! ## Percent decoding (GROUP 2.1.4.1, 2.1.5) -/

/-- Value of a hexadecimal digit ("the hexadecimal digits are case-insensitive"). -/
def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- RFC 3986 2.2 reserved characters (gen-delims and sub-delims). -/
def isReserved (c : Char) : Bool := ":/?#[]@!$&'()*+,;=".toList.contains c

/-- Read one `%HH` triple. -/
def readPct : List Char → Option (Nat × List Char)
  | '%' :: h1 :: h2 :: rest =>
    match hexVal h1, hexVal h2 with
    | some a, some b => some (a * 16 + b, rest)
    | _, _ => none
  | _ => none

/-- Read `k` UTF-8 continuation bytes as `%HH` triples, accumulating the code point. -/
def readCont : Nat → Nat → List Char → Option (Nat × List Char)
  | 0, acc, rest => some (acc, rest)
  | k + 1, acc, rest =>
    match readPct rest with
    | some (b, rest') =>
      if 0x80 ≤ b && b < 0xC0 then readCont k (acc * 64 + (b - 0x80)) rest' else none
    | none => none

/-- GROUP 2.1.4.1 "Percent encoded triples are converted into the characters they represent
(e.g. %c3%a7 becomes ç etc.) ... However space characters (%20) and reserved characters as per
Section 2.2 of RFC 3986 must not be converted".  A triple that does not start a valid UTF-8
sequence is left unchanged.  Fuel: the input length. -/
def pctDecode : Nat → List Char → List Char
  | 0, cs => cs
  | _ + 1, [] => []
  | f + 1, c :: rest =>
    match readPct (c :: rest) with
    | none => c :: pctDecode f rest
    | some (b, rest') =>
      let keep := c :: pctDecode f rest
      if b < 0x80 then
        let ch := Char.ofNat b
        if ch == ' ' || isReserved ch then
          -- keep the three characters of the triple verbatim
          (rest.take 2 |> fun t => c :: t) ++ pctDecode f (rest.drop 2)
        else ch :: pctDecode f rest'
      else
        let (k, lead) :=
          if 0xC0 ≤ b && b < 0xE0 then (1, b - 0xC0)
          else if 0xE0 ≤ b && b < 0xF0 then (2, b - 0xE0)
          else if 0xF0 ≤ b && b < 0xF8 then (3, b - 0xF0)
          else (0, 0)
        if k == 0 then keep
        else match readCont k lead rest' with
          | some (cp, rest'') =>
            if cp.isValidChar then Char.ofNat cp :: pctDecode f rest'' else keep
          | none => keep

/-- Percent decoding of a string. -/
def percentDecode (s : String) : String :=
  String.ofList (pctDecode (s.length + 1) s.toList)

/-! ## Canonicalisation (GROUP 2.1.4) -/

/-- Remove trailing `.` characters ("Trailing . characters in the host are removed"). -/
def dropTrailingDots (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '.')).reverse

/-- GROUP 2.1.4.2 "Default Values and Case Folding", applied to the components.  `none` when
ToASCII fails (undefined behaviour). -/
def canonParts (cp : CanonParams) (p : IriParts) : Option IriParts :=
  -- "Where the authority is present, but the scheme is absent, the scheme should default to http."
  let scheme := match p.scheme with
    | none => if p.hasAuthority then some "http" else none
    | s => s
  -- "If the path is absent, a path of / is appended."
  let path := if p.path.isEmpty then "/" else p.path
  -- "Trailing . characters in the host are removed"; ToASCII on non-ASCII hosts.
  let host? : Option (Option String) :=
    match p.host with
    | none => some none
    | some h =>
      let h1 := String.ofList (dropTrailingDots h.toList)
      if allAscii h1.toList then some (some h1)
      else (cp.toAscii h1).map some
  match host? with
  | none => none
  | some host =>
    -- "Change the scheme and host strings to ASCII lowercase."
    let scheme := scheme.map (fun s => String.ofList (asciiLower s.toList))
    let host := host.map (fun s => String.ofList (asciiLower s.toList))
    -- "If the port is specified, but it is the default port for the scheme, it is removed."
    let port := match p.port, scheme with
      | some pt, some sch => if cp.defaultPort sch == some pt then none else some pt
      | pt, _ => pt
    some { p with scheme, host, port, path }

/-- GROUP 2.1.4: character encoding (the input is already a Lean `String`, i.e. Unicode),
percent decoding, Normalization Form C, then defaults and case folding. -/
def canonicalize (cp : CanonParams) (iri : String) : Option String :=
  let s1 := percentDecode iri
  let s2 := cp.nfc s1
  (canonParts cp (splitIri s2)).map IriParts.toString

/-! ## Data encoding (GROUP 2.1.5) -/

/-- What a piece of set-defining data relates to. -/
inductive DataKind where
  | scheme
  | host
  | pathPrefix   -- values of include/excludepathstartswith, include/excludeexactpaths
  | other
  deriving Repr, DecidableEq

/-- GROUP 2.1.5, applied to one list item.  `none` when ToASCII fails. -/
def encodeData (cp : CanonParams) (k : DataKind) (item : String) : Option String :=
  let s1 := cp.nfc (percentDecode item)
  let s2 := if k == .host then String.ofList (dropTrailingDots s1.toList) else s1
  let s3? : Option String :=
    if k == .host && !allAscii s2.toList then cp.toAscii s2 else some s2
  s3?.map fun s3 =>
    let s4 := if k == .scheme || k == .host then String.ofList (asciiLower s3.toList) else s3
    -- "must begin with the / character which is pre-pended if absent"
    if k == .pathPrefix && s4.toList.head? != some '/' then "/" ++ s4 else s4

/-! ## IRI constraints (GROUP 2, Table 3, Appendix A) -/

/-- Positive or negative constraint ("for each constraint there is a 'negative' constraint"). -/
inductive Polarity where
  | include
  | exclude
  deriving Repr, DecidableEq

/-- The constraints whose value is a white-space separated list (Table 3, 2.5). -/
inductive ListKind where
  | schemes
  | hosts
  | exactpaths
  | pathcontains
  | pathstartswith
  | pathendswith
  | ports
  | resources
  deriving Repr, DecidableEq

/-- One child element of `iriset` (GROUP Appendix A). -/
inductive IriConstraint where
  /-- `includeschemes` ... `excluderesources`: a token list. -/
  | list (pol : Polarity) (k : ListKind) (value : String)
  /-- `include/excludequerycontains`, with the optional `delimiter` attribute. -/
  | querycontains (pol : Polarity) (value : String) (delimiter : Option Char)
  /-- `include/excludeiripattern`. -/
  | iripattern (pol : Polarity) (value : String)
  /-- `include/excluderegex`. -/
  | regex (pol : Polarity) (value : String)
  /-- An element from another namespace (an extension, GROUP 3); not valid in a POWDER
  document's `iriset`. -/
  | foreign (name : String)
  deriving Repr, DecidableEq

/-- GROUP 1.3 "an XML element iriset ... its child elements denote the set of IRI constraints". -/
abbrev IriSet := List IriConstraint

/-- XML element name of a constraint (Appendix A). -/
def IriConstraint.elementName : IriConstraint → String
  | .list pol k _ =>
    (match pol with | .include => "include" | .exclude => "exclude") ++
    (match k with
      | .schemes => "schemes" | .hosts => "hosts" | .exactpaths => "exactpaths"
      | .pathcontains => "pathcontains" | .pathstartswith => "pathstartswith"
      | .pathendswith => "pathendswith" | .ports => "ports" | .resources => "resources")
  | .querycontains pol _ _ =>
    (match pol with | .include => "include" | .exclude => "exclude") ++ "querycontains"
  | .iripattern pol _ =>
    (match pol with | .include => "include" | .exclude => "exclude") ++ "iripattern"
  | .regex pol _ =>
    (match pol with | .include => "include" | .exclude => "exclude") ++ "regex"
  | .foreign n => n

/-- GROUP 2.1 "Strings are matched according to one of four rules". -/
inductive MatchRule where
  | startsWith
  | endsWith
  | exact
  | contains
  deriving Repr, DecidableEq

/-- GROUP 2.1 the four matching rules on strings. -/
def MatchRule.test : MatchRule → List Char → List Char → Bool
  | .startsWith, comp, v => v.isPrefixOf comp
  | .endsWith, comp, v => v.isSuffixOf comp
  | .exact, comp, v => comp == v
  | .contains, comp, v => isInfixB v comp

/-- GROUP Table 3: the IRI component of each list constraint. -/
inductive Component where
  | scheme
  | host
  | path
  | port
  | whole
  deriving Repr, DecidableEq

/-- GROUP Table 3 (and 2.5 for resources): component and matching rule. -/
def ListKind.rule : ListKind → Component × MatchRule
  | .schemes => (.scheme, .exact)
  | .hosts => (.host, .endsWith)
  | .exactpaths => (.path, .exact)
  | .pathcontains => (.path, .contains)
  | .pathstartswith => (.path, .startsWith)
  | .pathendswith => (.path, .endsWith)
  | .ports => (.port, .exact)
  | .resources => (.whole, .exact)

/-- GROUP 2.1.5: data kind of each list constraint's items. -/
def ListKind.dataKind : ListKind → DataKind
  | .schemes => .scheme
  | .hosts => .host
  | .exactpaths => .pathPrefix
  | .pathstartswith => .pathPrefix
  | _ => .other

/-- The component of a (canonical) IRI. -/
def IriParts.component (iri : String) (p : IriParts) : Component → Option String
  | .scheme => p.scheme
  | .host => p.host
  | .path => some p.path
  | .port => p.port
  | .whole => some iri

/-- GROUP 2.1.5 port rule: the port to compare is the explicit port, or else the scheme's
default port ("if the default port for the candidate resource's IRI is present in the list of
supplied values, but the candidate resource's IRI does not specify the port, the candidate
resource IS an element of the set" / "is NOT an element"). -/
def effectivePort (cp : CanonParams) (p : IriParts) : Option String :=
  match p.port with
  | some pt => some pt
  | none => p.scheme.bind cp.defaultPort

/-- The value list of a list constraint after data encoding; items whose encoding fails are
dropped (behaviour is undefined for them). -/
def encodedItems (cp : CanonParams) (k : ListKind) (value : String) : List String :=
  (tokens value).filterMap (encodeData cp k.dataKind)

/-- Does some item match the component (the "positive" reading of a list constraint)? -/
def listHit (cp : CanonParams) (k : ListKind) (value : String) (iri : String) : Bool :=
  let p := splitIri iri
  let comp := match k with
    | .ports => effectivePort cp p
    | _ => p.component iri k.rule.1
  match comp with
  | none => false
  | some c => (encodedItems cp k value).any fun v => k.rule.2.test c.toList v.toList

/-! ### Query constraints (GROUP 2.1.2) -/

/-- GROUP 2.1.2 "By default ... the delimiting character in a query string is the ampersand". -/
def delimOf (d : Option Char) : Char := d.getD '&'

/-- GROUP 2.1.2 "complete query conjuncts": the pieces of the query between `?`/`d` and `d`/end. -/
def queryConjuncts (d : Char) (query : String) : List (List Char) := splitAt d query.toList

/-- The name/value pairs of an include/excludequerycontains value. -/
def queryPairs (d : Char) (value : String) : List (List Char) := splitAt d value.toList

/-- GROUP 2.1.2 "Including two or more name/value pairs ... means that all those pairs must be
present in the query string". -/
def queryHit (value : String) (d : Option Char) (iri : String) : Bool :=
  match (splitIri iri).query with
  | none => false
  | some q =>
    (queryPairs (delimOf d) value).all fun pr => (queryConjuncts (delimOf d) q).contains pr

/-! ### IRI patterns (GROUP 2.2) -/

/-- GROUP 2.2 EBNF: `iri-pattern ::= (scheme "://")? domain-pattern (":" port)? | "*"`,
`domain-pattern ::= domain | "*." domain`. -/
structure IriPattern where
  scheme : Option String
  /-- `none` for the bare `*`; otherwise `(subdomainsOnly, domain)`. -/
  domain : Option (Bool × String)
  port : Option String
  deriving Repr, DecidableEq

/-- Parse an IRI pattern; `none` if it is not of the EBNF form (e.g. it has a path, which
"MUST NOT be included in the pattern"). -/
def parseIriPattern (v : String) : Option IriPattern :=
  let cs := v.toList
  if cs == ['*'] then some ⟨none, none, none⟩
  else
    let (scheme, rest) :=
      match spanUntil (· == ':') cs with
      | (s, ':' :: '/' :: '/' :: r) => (some s, r)
      | _ => (none, cs)
    let (dom, prt) := spanUntil (· == ':') rest
    let port := match prt with
      | ':' :: p => some p
      | _ => none
    let bad := dom.any (fun c => c == '/' || c == '?' || c == '#' || c == '@' || c == '*')
    match dom with
    | '*' :: '.' :: d =>
      if d.isEmpty || d.any (fun c => c == '/' || c == '?' || c == '#' || c == '@' || c == '*')
        || (port.map (fun p => p.isEmpty || !p.all isDigitChar)).getD false
        || (scheme.map List.isEmpty).getD false then none
      else some ⟨scheme.map String.ofList, some (true, String.ofList d), port.map String.ofList⟩
    | _ =>
      if dom.isEmpty || bad || (port.map (fun p => p.isEmpty || !p.all isDigitChar)).getD false
        || (scheme.map List.isEmpty).getD false then none
      else some ⟨scheme.map String.ofList, some (false, String.ofList dom), port.map String.ofList⟩

/-- Does a host lie in a domain pattern?  `domain` covers the domain and its sub-domains
("includehosts example.com and includeiripattern example.com are equivalent"); `*.domain`
"resources on sub-domains of example.com but not on example.com itself". -/
def hostInDomain (host : List Char) : Bool × String → Bool
  | (false, d) => host == asciiLower d.toList || ('.' :: asciiLower d.toList).isSuffixOf host
  | (true, d) => ('.' :: asciiLower d.toList).isSuffixOf host

/-- Operational meaning of an IRI pattern (GROUP 2.2). -/
def patternHit (cp : CanonParams) (v : String) (iri : String) : Bool :=
  match parseIriPattern v with
  | none => false
  | some pat =>
    let p := splitIri iri
    let schemeOk := match pat.scheme with
      | none => true
      | some s => p.scheme == some (String.ofList (asciiLower s.toList))
    let hostOk := match pat.domain, p.host with
      | none, _ => true
      | some dp, some h => hostInDomain h.toList dp
      | some _, none => false
    let portOk := match pat.port with
      | none => true
      | some pt => effectivePort cp p == some pt
    schemeOk && hostOk && portOk

/-! ### Operational meaning of a constraint and of an IRI set (GROUP 1.2, 2.6) -/

/-- Positive reading of a constraint (the include form). -/
def constraintHit (cp : CanonParams) (eng : RegexEngine) (iri : String) : IriConstraint → Bool
  | .list _ k v => listHit cp k v iri
  | .querycontains _ v d => queryHit v d iri
  | .iripattern _ v => patternHit cp v iri
  | .regex _ v => eng.matchesRe v iri
  | .foreign _ => false

/-- Polarity of a constraint. -/
def IriConstraint.polarity : IriConstraint → Option Polarity
  | .list p _ _ => some p
  | .querycontains p _ _ => some p
  | .iripattern p _ => some p
  | .regex p _ => some p
  | .foreign _ => none

/-- GROUP 2.6 "Atomic negation is achieved by complementing each IRI constraint that includes
certain IRI components by one that excludes them": an exclude constraint holds exactly when
its include counterpart does not.  An unknown (foreign) element is not satisfied. -/
def constraintSat (cp : CanonParams) (eng : RegexEngine) (iri : String) (c : IriConstraint) :
    Bool :=
  match c.polarity with
  | some .include => constraintHit cp eng iri c
  | some .exclude => !constraintHit cp eng iri c
  | none => false

/-- GROUP 1.2 "IS = D1^I ∩ D2^I ∩ … ∩ Dn^I" and "if D_IS = ∅, then IS = ∅", for a candidate
IRI that is already canonical. -/
def memberCanonical (cp : CanonParams) (eng : RegexEngine) (s : IriSet) (iri : String) : Bool :=
  !s.isEmpty && s.all (constraintSat cp eng iri)

/-- Membership of a candidate IRI: canonicalise (GROUP 2.1.4), then test.  If canonicalisation
fails (ToASCII failure, undefined behaviour) the IRI is treated as not a member. -/
def member (cp : CanonParams) (eng : RegexEngine) (s : IriSet) (iri : String) : Bool :=
  match canonicalize cp iri with
  | some c => memberCanonical cp eng s c
  | none => false

/-- DR 2.1 / GROUP 2.6: "If more than one iriset element is included then the scope of the DR
is the union of the resources identified by the IRIs in all sets." -/
def memberAny (cp : CanonParams) (eng : RegexEngine) (sets : List IriSet) (iri : String) : Bool :=
  sets.any fun s => member cp eng s iri

/-! ### Two readings of "endsWith" for hosts -/

/-- DR 2.1 explanation of Example 2-1: "any resource identified by an IRI with a host having
'example.com' as its last two components" — label-wise suffix (the reading of the regular
expression templates).  Contrast with `MatchRule.endsWith` (string suffix, Table 3). -/
def hostEndsWithLabels (host value : List Char) : Bool :=
  host == value || ('.' :: value).isSuffixOf host

/-! ## Conformance (GROUP 4, Appendix A) -/

/-- Appendix A cardinality: "includepathcontains / excludepathcontains: any number",
"includeregex / excluderegex: Any number", every other constraint "0 or 1". -/
def IriConstraint.repeatable : IriConstraint → Bool
  | .list _ .pathcontains _ => true
  | .regex _ _ => true
  | _ => false

/-- Count of elements with the same name. -/
def countName (s : IriSet) (n : String) : Nat := (s.filter (·.elementName == n)).length

/-- GROUP 4 "An IRI set definition is an XML Conformant IRI Set Definition if it contains at
least one of the child elements set out in Section 2 and adheres to the cardinality rules
stated" (Appendix A); DR 2.1 "MUST NOT contain any elements from any other namespace". -/
def xmlConformant (s : IriSet) : Bool :=
  !s.isEmpty &&
  s.all (fun c => match c with | .foreign _ => false | _ => true) &&
  s.all (fun c => c.repeatable || countName s c.elementName ≤ 1)

/-- GROUP 2.1.2 / Appendix A: `delimiter` is "any single character" (guaranteed by the type);
the value is a single value, not a list: it must not contain white space. -/
def singleValueOk : IriConstraint → Bool
  | .querycontains _ v _ => !v.toList.any isPowderWs
  | .iripattern _ v => (parseIriPattern v).isSome
  | _ => true

/-- GROUP 2.1.3 SHOULD: a host value is "the output of a successful ToASCII operation, or ...
a string of Unicode characters that is mapped to itself when the ToASCII and ToUnicode
operations are successfully applied".  `toUnicode` is a further parameter. -/
def hostValueShould (cp : CanonParams) (toUnicode : String → Option String) (h : String) : Bool :=
  match cp.toAscii h with
  | none => false
  | some a => a == h || (toUnicode a == some h)

/-- GROUP 4 bullet 2 and 3: the space separated lists and the host strings follow sections 1
and 2.1.3 (host strings checked with the SHOULD above). -/
def listsConformant (cp : CanonParams) (toUnicode : String → Option String) (s : IriSet) : Bool :=
  s.all fun c => singleValueOk c && match c with
    | .list _ .hosts v => (tokens v).all (hostValueShould cp toUnicode)
    | _ => true

end Owl2Verify.SemWeb.Full.Powder
