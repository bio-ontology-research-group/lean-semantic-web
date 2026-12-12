import Owl2Verify.SemWeb.Full.ConnegProfile.Http
/-!
  Owl2Verify.SemWeb.Full.ConnegProfile.Qsa

  Content Negotiation by Profile (W3C Working Draft 20 November 2026), section 8.3 (URL Query
  String Arguments) and Appendix A.1.2 / A.1.3:

  * 8.3.1.1: QSA URIs (a reference splitter for `?`, `&`, `=`; percent-decoding is a parameter);
  * 8.3.1.2: key naming, the fixed keys of the QSA Functional Profile and free keys of the QSA
    Alternate Keywords Functional Profile;
  * 8.3.2 / 8.3.3: list profiles (`_profile=alt`) and get resource by profile with an ordered
    list of tokens and `<URI>`s; the reading of a QSA request as an abstract request, with a
    round-trip theorem (every abstract request with well-formed identifiers is expressible);
  * 8.3.2.1 to 8.3.2.3 and 8.3.4: the Alternate Representations duty, token mappings, the resource
    URL rule, key discovery;
  * A.1.2 / A.1.3: requirements R.2.x and R.3.x as named propositions, the conformance of the two
    QSA profiles, and the relation between them claimed in 8.3.1.2 and A.2.
-/

namespace Owl2Verify.SemWeb.Full.ConnegProfile

/-! ## 8.3.1.1 QSA URI description -/

/-- Split a character list at every `c` (no bracket handling: used for `&`). -/
def splitAll (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs => if x = c then [] :: splitAll c xs else consChar x (splitAll c xs)

/-- 8.3.1.1 "Query string key/value pairs are separated from the scheme, authority and path of a
URI by a question mark symbol, ?, and consist of key/value pairs connected by an equals symbol, =,
and separated from each other key/value pair by an ampersand symbol, &, as per [RFC3986]".
A pair without `=` has the empty value; empty pairs are skipped.  No percent-decoding here. -/
def parsePairs (q : List Char) : List (String × String) :=
  ((splitAll '&' q).filter (fun p => !p.isEmpty)).map (fun p =>
    let kv := splitFirst '=' p
    (String.ofList kv.1, String.ofList (kv.2.getD [])))

/-- A QSA request: the resource URI (scheme, authority and path) and the query's key/value pairs
in order. -/
structure QsaRequest where
  resource : URI
  query : List (String × String) := []
  deriving DecidableEq, Repr

/-- Read a requesting URI (the fragment, if any, is not separated: RFC 3986 is delegated). -/
def QsaRequest.ofUri (u : URI) : QsaRequest :=
  let r := splitFirst '?' u.toList
  { resource := String.ofList r.1, query := (r.2.map parsePairs).getD [] }

/-- The value of the first pair with key `k`. -/
def lookupKey (k : String) (q : List (String × String)) : Option String :=
  (q.find? (·.1 == k)).map (·.2)

/-! ## 8.3.1.2 Key naming -/

/-- The keys a QSA server uses: for the profile, for the Media Type (optional), and the value
that asks for a list of profiles. -/
structure QsaKeys where
  profileKey : String
  mediatypeKey : Option String
  altValue : String
  deriving DecidableEq, Repr

/-- 8.3.1.2 "To conform to the "QSA Functional Profile", the QSA key _profile MUST be used to
indicate a profile token or URI and the key _mediatype SHOULD be used"; 8.3.2 "the reserved token
alt SHOULD be used, e.g. _profile=alt". -/
def stdKeys : QsaKeys := ⟨"_profile", some "_mediatype", "alt"⟩

/-! ## 8.3.3 the profile list in a QSA value -/

/-- One element of a profile list: `<URI>` or a token.  8.3.3 "URIs MUST be enclosed in angled
brackets"; tokens are read as RFC 9110 tokens (Observation 13), so an unbracketed URI (which
contains `:`) is rejected. -/
def parseQsaElem (l : List Char) : Option ProfileId :=
  let e := trimL l
  match e with
  | '<' :: _ => (unangle e).map (fun u => .uri (String.ofList u))
  | _ => if isTokenL e then some (.token (String.ofList e)) else none

/-- 8.3.3 "Such a request MUST indicate profile preference in by inclusion of an ordered list of
profile identifiers (URIs or tokens) within the value of the QSA key/value pair used to identify
profiles", comma-separated as in `_profile=profile-z,<http://example.org/profile/y>,profile-x`. -/
def parseProfileList (v : String) : Option (List ProfileId) :=
  ((splitOutside ',' false v.toList).filter (fun e => !(trimL e).isEmpty)).mapM parseQsaElem

/-- 8.3.2 and 8.3.3: the abstract request a QSA request expresses.  `decode` is the server's
treatment of percent-encoding (8.3.3 "Servers MAY accept both encoded and un-encoded URIs but MAY
also only accept one or the other"; RFC 3986 is delegated).  No profile key: a plain request
(default representation).  The list value (`alt`): list profiles.  Otherwise get resource by
profile. -/
def qsaToAbstract (keys : QsaKeys) (decode : String → String) (r : QsaRequest) :
    Option Request :=
  match lookupKey keys.profileKey r.query with
  | none => some (.getByProfile r.resource [])
  | some v =>
    if decode v = keys.altValue then some (.listProfiles r.resource)
    else (parseProfileList (decode v)).map (.getByProfile r.resource)

/-- 8.3.3 "A server implementing multiple Media Type formats for its resource representations
SHOULD allow a client to specify a preference order for them in a similar way": the Media Types
asked for, in order. -/
def qsaMediaPrefs (keys : QsaKeys) (decode : String → String) (r : QsaRequest) : List String :=
  match keys.mediatypeKey with
  | none => []
  | some k => match lookupKey k r.query with
    | none => []
    | some v => ((splitAll ',' (decode v).toList).map (fun e => String.ofList (trimL e))).filter
        (fun s => !s.isEmpty)

/-- R.2.1.d / R.3.1.d (8.3.1.1) "Additional aspects of content negotiation MAY be included in such
URIs by the use of additional QSA ... but, if they are, they MUST NOT change the actions of the
request for content negotiation by profile": inserting pairs with other keys anywhere does not
change the value read for a key. -/
theorem lookupKey_extra (k : String) (l1 e l2 : List (String × String))
    (he : ∀ p ∈ e, p.1 ≠ k) : lookupKey k (l1 ++ e ++ l2) = lookupKey k (l1 ++ l2) := by
  unfold lookupKey
  have hn : e.find? (·.1 == k) = none := by
    rw [List.find?_eq_none]; intro p hp; simpa using he p hp
  rw [List.find?_append, List.find?_append, List.find?_append, hn]
  simp

/-- R.2.1.d for the abstract reading: extra pairs with other keys leave the abstract request
unchanged. -/
theorem qsaToAbstract_extra (keys : QsaKeys) (decode : String → String) (r : QsaRequest)
    (l1 e l2 : List (String × String)) (he : ∀ p ∈ e, p.1 ≠ keys.profileKey)
    (hq : r.query = l1 ++ l2) :
    qsaToAbstract keys decode { r with query := l1 ++ e ++ l2 } = qsaToAbstract keys decode r := by
  unfold qsaToAbstract
  simp only
  rw [lookupKey_extra _ _ _ _ he, hq]

/-! ### Encoding abstract requests as QSA requests, and the round trip -/

/-- One identifier written into a QSA value: `<URI>` or the token. -/
def encElem : ProfileId → List Char
  | .uri u => '<' :: (u.toList ++ ['>'])
  | .token t => t.toList

/-- A preference list written as a comma-separated QSA value. -/
def encList : List ProfileId → List Char
  | [] => []
  | [i] => encElem i
  | i :: is => encElem i ++ ',' :: encList is

/-- Identifiers a QSA value can carry unambiguously: URIs without `<` and `>` (RFC 3986 URIs never
contain them) and RFC 9110 tokens. -/
def ProfileId.qsaWF : ProfileId → Bool
  | .uri u => u.toList.all (fun x => x != '<' && x != '>')
  | .token t => isTokenL t.toList

theorem tchar_facts (x : Char) (h : isTchar x = true) :
    x ≠ '<' ∧ x ≠ '>' ∧ x ≠ ',' ∧ (x ≠ ' ' ∧ x ≠ '\t' ∧ x ≠ '\n') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

theorem dropWs_cons (c : Char) (xs : List Char) (h : c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\n') :
    dropWs (c :: xs) = c :: xs := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold dropWs
  split <;> simp_all

theorem trimL_of_ends (l : List Char) (c d : Char) (xs ys : List Char) (h1 : l = c :: xs)
    (h2 : l.reverse = d :: ys) (hc : c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\n')
    (hd : d ≠ ' ' ∧ d ≠ '\t' ∧ d ≠ '\n') : trimL l = l := by
  unfold trimL
  rw [h1, dropWs_cons c xs hc, ← h1, h2, dropWs_cons d ys hd, ← h2, List.reverse_reverse]

theorem splitOutside_ne_nil (c : Char) (b : Bool) (l : List Char) : splitOutside c b l ≠ [] := by
  cases l with
  | nil => simp [splitOutside]
  | cons x xs =>
    simp only [splitOutside]
    split
    · simp
    · cases splitOutside c _ xs <;> simp [consChar]

theorem consFirst_nil (l : List (List Char)) (h : l ≠ []) : consFirst [] l = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons y ys => rfl

theorem consFirst_single (x : Char) (l : List (List Char)) : consFirst [x] l = consChar x l := by
  cases l <;> rfl

theorem split_uriBody (rest : List Char) : ∀ u : List Char,
    u.all (fun x => x != '<' && x != '>') = true →
    splitOutside ',' true (u ++ '>' :: rest) = consFirst (u ++ ['>']) (splitOutside ',' false rest) := by
  intro u
  induction u with
  | nil =>
    intro _
    simp only [List.nil_append, splitOutside]
    rw [consFirst_single]; simp
  | cons x u ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hx1, hx2⟩, hu⟩ := h
    simp only [List.cons_append, splitOutside, hx1, hx2, if_false]
    rw [ih hu, consFirst_cons]; simp

theorem split_token (rest : List Char) : ∀ t : List Char, t.all isTchar = true →
    splitOutside ',' false (t ++ rest) = consFirst t (splitOutside ',' false rest) := by
  intro t
  induction t with
  | nil => intro _; simp only [List.nil_append]; rw [consFirst_nil _ (splitOutside_ne_nil ',' false rest)]
  | cons x t ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hx, ht⟩ := h
    obtain ⟨h1, h2, h3, -⟩ := tchar_facts x hx
    simp only [List.cons_append, splitOutside, h1, h2, h3, if_false, false_and]
    rw [ih ht, consFirst_cons]

theorem split_encElem (i : ProfileId) (hwf : i.qsaWF = true) (rest : List Char) :
    splitOutside ',' false (encElem i ++ rest) = consFirst (encElem i) (splitOutside ',' false rest) := by
  cases i with
  | uri u =>
    simp only [ProfileId.qsaWF] at hwf
    rw [show encElem (.uri u) ++ rest = '<' :: (u.toList ++ '>' :: rest) by simp [encElem]]
    simp only [splitOutside]
    rw [if_neg (by decide)]
    simp only [ite_true]
    rw [split_uriBody rest u.toList hwf]
    exact (consFirst_cons '<' _ _).symm
  | token t =>
    simp only [encElem, ProfileId.qsaWF, isTokenL, Bool.and_eq_true] at hwf ⊢
    exact split_token rest t.toList hwf.2

theorem split_encList : ∀ prefs : List ProfileId, prefs ≠ [] →
    prefs.all (·.qsaWF) = true → splitOutside ',' false (encList prefs) = prefs.map encElem := by
  intro prefs
  induction prefs with
  | nil => intro h; exact absurd rfl h
  | cons i is ih =>
    intro _ hwf
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    cases is with
    | nil =>
      have := split_encElem i hwf.1 []
      simp only [List.append_nil] at this
      rw [encList, this]; simp [splitOutside, consFirst]
    | cons j js =>
      have hrest := ih (by simp) hwf.2
      show splitOutside ',' false (encElem i ++ ',' :: encList (j :: js)) = _
      rw [split_encElem i hwf.1]
      simp only [splitOutside, true_and, if_true]
      have : (if (',' : Char) = '<' then true else if (',' : Char) = '>' then false else false)
          = false := by decide
      rw [this, hrest]
      simp [consFirst]

theorem encElem_trim (i : ProfileId) (hwf : i.qsaWF = true) : trimL (encElem i) = encElem i := by
  cases i with
  | uri u =>
    refine trimL_of_ends _ '<' '>' (u.toList ++ ['>']) (u.toList.reverse ++ ['<']) rfl ?_
      (by decide) (by decide)
    simp [encElem]
  | token t =>
    simp only [encElem, ProfileId.qsaWF, isTokenL, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hwf ⊢
    obtain ⟨hne, hall⟩ := hwf
    cases hl : t.toList with
    | nil => exact absurd hl hne
    | cons c xs =>
      cases hr : (c :: xs).reverse with
      | nil => simp at hr
      | cons d ys =>
        have hd : d ∈ t.toList := by
          rw [hl, ← List.mem_reverse, hr]; exact List.mem_cons_self
        have hc : c ∈ t.toList := by rw [hl]; exact List.mem_cons_self
        rw [List.all_eq_true] at hall
        exact trimL_of_ends _ c d xs ys rfl hr (tchar_facts c (hall c hc)).2.2.2
          (tchar_facts d (hall d hd)).2.2.2

theorem parseQsaElem_enc (i : ProfileId) (hwf : i.qsaWF = true) :
    parseQsaElem (encElem i) = some i := by
  unfold parseQsaElem
  rw [encElem_trim i hwf]
  cases i with
  | uri u =>
    simp only [encElem, unangle, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.reverse_reverse, Option.map_some,
      String.ofList_toList]
  | token t =>
    simp only [encElem, ProfileId.qsaWF] at hwf ⊢
    have hall : t.toList.all isTchar = true := by
      simp only [isTokenL, Bool.and_eq_true] at hwf; exact hwf.2
    split
    · rename_i rest heq
      rw [List.all_eq_true] at hall
      have := (tchar_facts '<' (hall '<' (by rw [heq]; exact List.mem_cons_self))).1
      exact absurd rfl this
    · simp [hwf, String.ofList_toList]

theorem mapM_parse_enc : ∀ prefs : List ProfileId, prefs.all (·.qsaWF) = true →
    (prefs.map encElem).mapM parseQsaElem = some prefs := by
  intro prefs
  induction prefs with
  | nil => intro _; rfl
  | cons i is ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.mapM_cons, parseQsaElem_enc i h.1, ih h.2]

/-- Round trip: a non-empty list of well-formed identifiers, written as a QSA value, is read back
as the same ordered list (8.3.3 "servers MUST accept either" tokens or URIs). -/
theorem parseProfileList_enc (prefs : List ProfileId) (hne : prefs ≠ [])
    (hwf : prefs.all (·.qsaWF) = true) :
    parseProfileList (String.ofList (encList prefs)) = some prefs := by
  unfold parseProfileList
  rw [String.toList_ofList, split_encList prefs hne hwf]
  have : (prefs.map encElem).filter (fun e => !(trimL e).isEmpty) = prefs.map encElem := by
    rw [List.filter_eq_self]
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hw : i.qsaWF = true := List.all_eq_true.mp hwf i hi
    rw [encElem_trim i hw]
    cases i with
    | uri u => simp [encElem]
    | token t =>
      simp only [ProfileId.qsaWF, isTokenL, Bool.and_eq_true, Bool.not_eq_true'] at hw
      simp [encElem, hw.1]
  rw [this, mapM_parse_enc prefs hwf]

/-- The abstract requests a QSA request can express (well-formed identifiers; a single-token list
equal to the list value `alt` cannot be expressed, since it reads as list profiles). -/
def qsaExpressible (keys : QsaKeys) : Request → Prop
  | .listProfiles _ => True
  | .getByProfile _ prefs =>
    prefs.all (·.qsaWF) = true ∧ String.ofList (encList prefs) ≠ keys.altValue

/-- The concrete QSA request for an abstract request. -/
def qsaEncode (keys : QsaKeys) : Request → QsaRequest
  | .listProfiles res => { resource := res, query := [(keys.profileKey, keys.altValue)] }
  | .getByProfile res [] => { resource := res }
  | .getByProfile res prefs => { resource := res, query := [(keys.profileKey, String.ofList (encList prefs))] }

/-- The QSA functional profiles (8.3) as instances of the Abstract Model, for keys `keys` and
decoding `decode`. -/
def qsaFP (keys : QsaKeys) (decode : String → String) : FunctionalProfile QsaRequest HttpResponse :=
  { implements := fun c r => qsaToAbstract keys decode c = some r,
    indicated := fun r => profileLinks r.links,
    alternates := fun res r =>
      if r.links.any isRepLink then some (linksToAltr res r.links) else none }

/-- 7 / 8.3.1 "This functional profile is functionally equivalent to the HTTP Hedaers functional
profile in that all required functions of the Abstract Model are supported": every expressible
abstract request is implemented by its encoding (no decoding needed). -/
theorem qsaFP_implements (keys : QsaKeys) (r : Request) (hx : qsaExpressible keys r) :
    (qsaFP keys id).implements (qsaEncode keys r) r := by
  show qsaToAbstract keys id (qsaEncode keys r) = some r
  cases r with
  | listProfiles res => simp [qsaEncode, qsaToAbstract, lookupKey]
  | getByProfile res prefs =>
    cases prefs with
    | nil => simp [qsaEncode, qsaToAbstract, lookupKey]
    | cons i is =>
      obtain ⟨hwf, halt⟩ := hx
      simp only [qsaEncode, qsaToAbstract, lookupKey, List.find?_cons, beq_self_eq_true,
        Option.map_some, id]
      rw [if_neg halt, parseProfileList_enc _ (by simp) hwf]
      rfl

/-! ## QSA systems and the requirements of A.1.2 / A.1.3 -/

/-- A server offering a QSA functional profile: its keys, the abstract server it realises, its
decoding of values, its HTTP answers, the representation each answer carries, the key mechanism it
announces to clients (8.3.4; `none`: no discovery mechanism), and the parameters for body content
(the document does not fix body formats: Alternate Representations and token mappings read from a
body). -/
structure QsaSystem where
  keys : QsaKeys
  abs : Server
  decode : String → String
  respond : QsaRequest → HttpResponse
  served : QsaRequest → Option Representation
  discovery : Option QsaKeys
  bodyAltr : HttpResponse → Option AltrDescription
  bodyTokens : HttpResponse → TokenMap

/-- The Alternate Representations information a response carries (Link header or body). -/
def QsaSystem.altrOf (s : QsaSystem) (res : URI) (resp : HttpResponse) : Option AltrDescription :=
  if resp.links.any isRepLink then some (linksToAltr res resp.links) else s.bodyAltr resp

/-- R.2.1.a / R.3.1.a (8.3.1.1) "the profile requested ... is indicated by the token prof-01 which
MUST be appended to the resource's URI as a Query String Argument": the server answers a QSA get
request with what its abstract server answers for the request the QSA expresses. -/
def QsaSystem.R_x_1_a (s : QsaSystem) : Prop :=
  ∀ req res prefs, qsaToAbstract s.keys s.decode req = some (.getByProfile res prefs) →
    ∀ rep ind, s.abs.respond (.getByProfile res prefs) = .representation rep ind →
      s.served req = some rep

/-- R.2.1.b / R.3.1.b (8.3.2.3) "Resource URLs for which QSA-based profile negotiation is taking
place SHOULD NOT themselves be QSA values of other resource URIs": a request the server reads has
no other pair whose value is an absolute HTTP(S) URI (simplified test, Example 18). -/
def QsaSystem.R_x_1_b (s : QsaSystem) (req : QsaRequest) : Prop :=
  ∀ kv ∈ req.query, kv.1 ≠ s.keys.profileKey → isHttpUri (s.decode kv.2) = false

/-- R.2.1.c / R.3.1.c (8.3.1.1) "[the] token MUST be mappable to a URI within one particular
client/server session" with 8.3.2.2 "if they do, they MUST provide a way for clients to discover
profile token/URI mappings": every token pair of the resource is in the response's `Link` header
or body. -/
def QsaSystem.R_x_1_c (s : QsaSystem) : Prop :=
  (∀ res, (s.abs.tokens res).unambiguous = true) ∧
  ∀ req, ∀ p ∈ s.abs.tokens req.resource,
    p ∈ tokenMapOfLinks (s.respond req).links ∨ p ∈ s.bodyTokens (s.respond req)

/-- R.2.1.d / R.3.1.d (8.3.1.1) MUST NOT, for the server: extra pairs with other keys do not change
the profiles of the representation served. -/
def QsaSystem.R_x_1_d (s : QsaSystem) : Prop :=
  ∀ req extra, (∀ p ∈ extra, p.1 ≠ s.keys.profileKey) →
    (s.served { req with query := req.query ++ extra }).map (·.conformsTo) =
      (s.served req).map (·.conformsTo)

/-- R.2.2.a (8.3.1.2) "the QSA key _profile MUST be used to indicate a profile token". -/
def QsaSystem.R_2_2_a (s : QsaSystem) : Prop := s.keys.profileKey = "_profile"
/-- R.2.2.b (8.3.1.2) "the key _mediatype SHOULD be used to indicate a resource representation's
Media Type". -/
def QsaSystem.R_2_2_b (s : QsaSystem) : Prop := s.keys.mediatypeKey = some "_mediatype"
/-- R.2.2.c / R.3.2.e (8.3.2.2) "tokens registered at IANA's Media Types list SHOULD be used as
tokens for Media Type identifiers"; the IANA registry is a parameter. -/
def QsaSystem.R_x_2_iana (s : QsaSystem) (iana : List String) : Prop :=
  ∀ res, ∀ rep ∈ s.abs.reps res, ∀ f, rep.format = some f → f ∈ iana

/-- The QSA request for list profiles on `res`, with the system's keys. -/
def QsaSystem.listReq (s : QsaSystem) (res : URI) : QsaRequest :=
  { resource := res, query := [(s.keys.profileKey, s.keys.altValue)] }

/-- R.2.3.a (8.3.2) "the QSA key/value pair _profile=alt SHOULD be supported by the server to allow
a client to make a list profiles request"; R.3.3.a the same with the server's equivalents. -/
def QsaSystem.R_2_3_a (s : QsaSystem) : Prop :=
  s.keys.profileKey = "_profile" ∧ s.keys.altValue = "alt" ∧
  ∀ res, (s.altrOf res (s.respond (s.listReq res))).isSome

/-- R.3.3.a: the list request with the server's own key and value is supported. -/
def QsaSystem.R_3_3_a (s : QsaSystem) : Prop :=
  ∀ res, (s.altrOf res (s.respond (s.listReq res))).isSome

/-- R.2.3.b / R.3.3.c (8.3.2) "The server's response to a list profiles request SHOULD be to
present a list of all profiles that it supports representations of the resource for". -/
def QsaSystem.R_x_3_b (s : QsaSystem) : Prop :=
  ∀ res d, s.altrOf res (s.respond (s.listReq res)) = some d →
    ∀ rep ∈ s.abs.reps res, ∀ p ∈ rep.conformsTo, p ∈ d.profiles

/-- R.2.3.c / R.3.3.d (8.3.2) "The server SHOULD represent the alternate profiles information in
the HTTP header of the response, as per the HTTP Headers functional profile (using a Link
header)". -/
def QsaSystem.R_x_3_c (s : QsaSystem) : Prop :=
  ∀ res, (s.respond (s.listReq res)).links.any isRepLink = true

/-- R.2.4.a / R.3.4.a (8.3.2.1) "Implementations of this specification according to the QSA
Functional Profiles MUST communicate their alternate representations information as per the
Alternate Representations Data Model"; R.2.4.b/c and R.3.4.b/c: by Link headers or other
approaches such as body content (the disjunction in `altrOf`). -/
def QsaSystem.R_x_4_a (s : QsaSystem) : Prop :=
  ∀ res, (s.altrOf res (s.respond (s.listReq res))).isSome

/-- 8.3.3 "Servers MUST indicate the profile actually returned by including a Link HTTP header with
rel="profile" in the response". -/
def QsaSystem.IndicatesProfile (s : QsaSystem) : Prop :=
  ∀ req res prefs, qsaToAbstract s.keys s.decode req = some (.getByProfile res prefs) →
    prefs ≠ [] → (s.served req).isSome →
    profileLinks (s.respond req).links ≠ [] ∧
    ∀ rep, s.served req = some rep → ∀ p ∈ profileLinks (s.respond req).links,
      rep.conformsTrans s.abs.registry p = true

/-- 8.3.3 "Since either tokens or URIs may be used to identify a profile, servers MUST accept
either": every expressible get request is read as intended (needs `decode` to leave encodings
unchanged; `qsaFP_implements` is the case `decode = id`). -/
def QsaSystem.AcceptsEither (s : QsaSystem) : Prop :=
  ∀ r, qsaExpressible s.keys r → qsaToAbstract s.keys s.decode (qsaEncode s.keys r) = some r

/-- 8.3.3 "A QSA server implementing get resource by profile SHOULD allow a client to indicate a
preference for representations of the resource according to any one of a number of profiles":
the order of 7.3.2 is followed for the list read from the QSA. -/
def QsaSystem.HonoursOrder (s : QsaSystem) : Prop := s.abs.FollowsPreferenceOrder

/-- R.3.2.a (8.3.1.2) "a QSA key MUST be used to indicate a profile token": some non-empty key
("any key values acceptable within the specification of [RFC3986] MAY be used"). -/
def QsaSystem.R_3_2_a (s : QsaSystem) : Prop := s.keys.profileKey ≠ ""

/-- R.3.2.b (8.3.4) "[the server] MUST implement methods to allow clients to discover the QSA key
used in place of the "QSA Functional Profile"'s _profile" and the second R.3.2.b "the QSA key/value
pair used in place of ... _profile=alt" and R.3.2.d (Media Type key, if implemented). -/
def QsaSystem.KeysDiscoverable (s : QsaSystem) : Prop :=
  ∃ k, s.discovery = some k ∧ k.profileKey = s.keys.profileKey ∧ k.altValue = s.keys.altValue ∧
    (s.keys.mediatypeKey.isSome → k.mediatypeKey = s.keys.mediatypeKey)

/-- R.3.2.c (8.3.1.2) "a QSA key SHOULD be used to indicate a resource representation's Media
Type". -/
def QsaSystem.R_3_2_c (s : QsaSystem) : Prop := s.keys.mediatypeKey.isSome

/-- 8.3.4 "A server responding to any request for a resource for which "QSA Alternate Keywords
Functional Profile" is supported SHOULD include HTTP headers that indicate alternate profiles and
Media Types ... They MAY instead, or in addition, provide HTTP body content ... If they do, such
information SHOULD be present in the default response to a URI request, i.e. in response to a
request without any QSAs." -/
def QsaSystem.AltAnnounces (s : QsaSystem) : Prop :=
  (∀ req, (s.respond req).links.any isRepLink = true) ∧
  (∀ res, (s.altrOf res (s.respond { resource := res })).isSome)

/-- 8.3.4 "a server SHOULD ... indicate that a representation of the resource is available that
conforms to the Alternate Profiles Data Model identified by the URI
http://www.w3.org/ns/dx/conneg/altr" (Example 20 uses `.../connegp/altr`, Observation 11; the
`connegp` form is used). -/
def QsaSystem.AnnouncesAltrRep (s : QsaSystem) : Prop :=
  ∀ res, ∃ l ∈ (s.respond { resource := res }).links, isRepLink l = true ∧
    l.param "formats" = some altrModelUri

/-- Conformance to the QSA Functional Profile (`cnpr:qsa`), its MUST clauses: R.2.1.a, R.2.1.c,
R.2.1.d, R.2.2.a, R.2.4.a and 8.3.3 (accept either, indicate the profile returned). -/
def QsaSystem.QsaMust (s : QsaSystem) : Prop :=
  s.R_x_1_a ∧ s.R_x_1_c ∧ s.R_x_1_d ∧ s.R_2_2_a ∧ s.R_x_4_a ∧ s.AcceptsEither ∧ s.IndicatesProfile

/-- Conformance to the QSA Alternate Keywords Functional Profile (`cnpr:qsa-alt`), its MUST
clauses: R.3.1.a, R.3.1.c, R.3.1.d, R.3.2.a, R.3.2.b (both), R.3.2.d, R.3.4.a and 8.3.3. -/
def QsaSystem.QsaAltMust (s : QsaSystem) : Prop :=
  s.R_x_1_a ∧ s.R_x_1_c ∧ s.R_x_1_d ∧ s.R_3_2_a ∧ s.KeysDiscoverable ∧ s.R_x_4_a ∧
  s.AcceptsEither ∧ s.IndicatesProfile

/-- 8.3.1.2 / A.2 ("anything conformant with the QSA Functional Profile profile would necessarily
by conformant with the QSA Alternate Keywords Functional Profile"): true when the server also
announces its (fixed) keys. -/
theorem qsa_to_qsaAlt (s : QsaSystem) (h : s.QsaMust) (hd : s.KeysDiscoverable) :
    s.QsaAltMust := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, ?_, hd, h5, h6, h7⟩
  unfold QsaSystem.R_3_2_a; rw [h4]; decide

/-- A system with fixed keys and no discovery mechanism (used by `qsa_not_qsaAlt`). -/
def fixedKeySystem : QsaSystem :=
  { keys := stdKeys,
    abs := { registry := [], tokens := fun _ => [], reps := fun _ => [],
             default := fun _ => none, respond := fun _ => .profiles [] [] },
    decode := id,
    respond := fun req =>
      { status := 200,
        links := [⟨req.resource, "canonical", [("formats", "http://example.org/p")]⟩,
                  ⟨"http://example.org/p", "profile", []⟩] },
    served := fun _ => none,
    discovery := none,
    bodyAltr := fun _ => none,
    bodyTokens := fun _ => [] }

/-- Without key announcement the claimed inclusion fails: a system can meet every MUST of the QSA
Functional Profile and still not conform to the QSA Alternate Keywords Functional Profile, whose
8.3.4 discovery duty the QSA Functional Profile does not have (Observation 3). -/
theorem qsa_not_qsaAlt (hAE : fixedKeySystem.AcceptsEither) :
    fixedKeySystem.QsaMust ∧ ¬ fixedKeySystem.QsaAltMust := by
  refine ⟨⟨?_, ?_, ?_, rfl, ?_, hAE, ?_⟩, ?_⟩
  · intro req res prefs _ rep ind h; cases h
  · exact ⟨fun _ => rfl, fun req p hp => by cases hp⟩
  · intro req extra _; rfl
  · intro res; simp [QsaSystem.altrOf, fixedKeySystem, isRepLink, linksToAltr]
  · intro req res prefs _ _ h; simp [fixedKeySystem] at h
  · intro h; obtain ⟨_, _, _, _, ⟨k, hk, _⟩, _⟩ := h; cases hk

/-- `fixedKeySystem` does accept either form (so `qsa_not_qsaAlt` has no hypothesis left). -/
theorem fixedKeySystem_acceptsEither : fixedKeySystem.AcceptsEither :=
  fun r hx => qsaFP_implements stdKeys r hx

theorem qsa_not_qsaAlt' : fixedKeySystem.QsaMust ∧ ¬ fixedKeySystem.QsaAltMust :=
  qsa_not_qsaAlt fixedKeySystem_acceptsEither

end Owl2Verify.SemWeb.Full.ConnegProfile
