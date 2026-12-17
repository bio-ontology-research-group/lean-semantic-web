/-!
  LeanSemanticWeb.Specs.ConnegProfile.Model

  Content Negotiation by Profile (W3C Working Draft 20 November 2026,
  https://www.w3.org/TR/2026/WD-dx-prof-conneg-20261120/): the shared basis and the Abstract
  Model.

  * Small character-list helpers (structural recursion, so `decide +kernel` evaluates them).
    The pattern is copied from `LeanSemanticWeb.Specs.Ldn.Http`, which is not imported.
  * 3 Definitions: specifications, data / functional specifications and profiles, the profile
    hierarchy; representations; tokens.
  * 4 Namespaces (the prefix table, as data).
  * 7 Abstract Model: profile identification (7.2), the two request types and their responses
    (7.3), list profiles (7.3.1), get resource by profile with the "best match" order (7.3.2),
    independent profiles, redirects, the Alternate Representations Data Model (7.4, with its OWL
    realisation of A.4), the order of precedence of functional profiles (7.5), and what makes a
    functional profile valid (7).

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.ConnegProfile

/-! ## Character-list helpers -/

/-- `l` starts with `p`. -/
def startsWithL : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && startsWithL xs ys

/-- `s` starts with `p` (strings). -/
def startsWith (s p : String) : Bool := startsWithL s.toList p.toList

/-- Drop leading spaces and tabs. -/
def dropWs : List Char → List Char
  | ' ' :: xs => dropWs xs
  | '\t' :: xs => dropWs xs
  | '\n' :: xs => dropWs xs
  | xs => xs

/-- Remove white space on both ends. -/
def trimL (l : List Char) : List Char := (dropWs (dropWs l).reverse).reverse

/-- Add a character to the front of the first chunk of a split. -/
def consChar (x : Char) : List (List Char) → List (List Char)
  | [] => [[x]]
  | y :: ys => (x :: y) :: ys

/-- Add a prefix to the front of the first chunk of a split. -/
def consFirst (pre : List Char) : List (List Char) → List (List Char)
  | [] => [pre]
  | y :: ys => (pre ++ y) :: ys

theorem consFirst_cons (x : Char) (pre : List Char) (l : List (List Char)) :
    consFirst (x :: pre) l = consChar x (consFirst pre l) := by
  cases l <;> rfl

/-- Split at every `c` that is not inside `<...>` (URIs in angle brackets may contain `c`).
`inside` is `true` while inside angle brackets. -/
def splitOutside (c : Char) : Bool → List Char → List (List Char)
  | _, [] => [[]]
  | inside, x :: xs =>
    let inside' := if x = '<' then true else if x = '>' then false else inside
    if x = c ∧ inside = false then [] :: splitOutside c inside' xs
    else consChar x (splitOutside c inside' xs)

/-- Split at the first occurrence of `c`. -/
def splitFirst (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | x :: xs =>
    if x = c then ([], some xs)
    else let r := splitFirst c xs; (x :: r.1, r.2)

/-- Remove one pair of enclosing angle brackets. -/
def unangle (l : List Char) : Option (List Char) :=
  match l with
  | '<' :: rest =>
    match rest.reverse with
    | '>' :: r => some r.reverse
    | _ => none
  | _ => none

/-- Remove one pair of enclosing double quotes (no escapes). -/
def unquote (l : List Char) : List Char :=
  match l with
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: r => r.reverse
    | _ => l
  | _ => l

/-- `c` occurs in `l`. -/
def memC (c : Char) : List Char → Bool
  | [] => false
  | x :: xs => x == c || memC c xs

/-- Minimum of two optional numbers (`none` = no value). -/
def minOpt : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (Nat.min a b)

theorem minOpt_le_left {a : Nat} {b : Option Nat} {m : Nat} :
    minOpt (some a) b = some m → m ≤ a := by
  cases b with
  | none => intro h; cases h; exact Nat.le_refl _
  | some b => intro h; cases h; exact Nat.min_le_left _ _

/-! ## 3 Definitions -/

/-- 3: URIs (RFC 3986) are strings; their syntax is not checked (delegated to RFC 3986). -/
abbrev URI := String

/-- 3 "token: A short name identifying something. In the context of this document, tokens are
sometimes used to identify profiles." -/
abbrev Token := String

/-- 3: the sorts of specification the document distinguishes.  `data`: "defines the content and
structure of data"; `functional`: "defines the behaviour of an application"; `general`: any other
"basis for comparison". -/
inductive SpecKind where
  | general | data | functional
  deriving DecidableEq, Repr

/-- 3 "specification: A basis for comparison; a reference point against which other things can be
evaluated."  A specification is named by a URI, has a sort, and lists the specifications it
"constrains, extends, combines, or provides guidance or explanation about" (empty: it is not a
profile).  These `profileOf` links are the `prof:isProfileOf` links of A.2 / [DX-PROF]. -/
structure Specification where
  id : URI
  kind : SpecKind
  profileOf : List URI
  deriving DecidableEq, Repr

/-- The specifications known to a server or a client (the "hierarchy" of 7.3.2). -/
abbrev Registry := List Specification

/-- Look up a specification by URI. -/
def Registry.lookup (r : Registry) (u : URI) : Option Specification := r.find? (·.id == u)

/-- The specifications that `u` is directly a profile of. -/
def Registry.parents (r : Registry) (u : URI) : List URI :=
  match r.lookup u with
  | some s => s.profileOf
  | none => []

/-- 3 "profile: A specification that constrains, extends, combines, or provides guidance or
explanation about the usage of other specifications." -/
def Specification.isProfile (s : Specification) : Bool := !s.profileOf.isEmpty

/-- 3 "data profile: A data specification that constrains ... other data specifications." -/
def Registry.isDataProfile (r : Registry) (s : Specification) : Bool :=
  s.kind == .data && s.isProfile &&
    s.profileOf.all (fun u => match r.lookup u with | some t => t.kind == .data | none => false)

/-- 3 "functional profile: A functional specification that constrains ... other functional
specifications." -/
def Registry.isFunctionalProfile (r : Registry) (s : Specification) : Bool :=
  s.kind == .functional && s.isProfile &&
    s.profileOf.all (fun u => match r.lookup u with
      | some t => t.kind == .functional | none => false)

/-- 3 (profile, second paragraph) "If the specification profiled is a specialized type of
specification, for example a data or a functional specification, the profile will be of the same
sort".  A check over the known specifications. -/
def Registry.kindsCoherent (r : Registry) : Bool :=
  r.all (fun s => s.profileOf.all (fun u => match r.lookup u with
    | some t => t.kind == .general || t.kind == s.kind
    | none => true))

/-- Distance in the profile hierarchy: `distF r n q p = some d` when `q` is (transitively) a
profile of `p` in `d` steps (`d = 0`: `q = p`), shortest path found within fuel `n`. -/
def distF (r : Registry) : Nat → URI → URI → Option Nat
  | 0, q, p => if q = p then some 0 else none
  | n + 1, q, p =>
    if q = p then some 0
    else (r.parents q).foldr (fun q' acc => minOpt ((distF r n q' p).map (· + 1)) acc) none

/-- 7.3.2 "resource representations might conform to more general specifications or other
profiles via a hierarchy (i.e. transitively)".  Modelling note: the fuel is the number of known
specifications, enough for every acyclic chain. -/
def dist (r : Registry) (q p : URI) : Option Nat := distF r r.length q p

theorem distF_self (r : Registry) (n : Nat) (p : URI) : distF r n p p = some 0 := by
  cases n <;> simp [distF]

theorem dist_self (r : Registry) (p : URI) : dist r p p = some 0 := distF_self r _ p

/-- 3 "representation: An abstraction of the current or desired state of a thing in HTTP
communications.  In this specification, representations are of resources."  The fields are those
of the Alternate Representations Data Model (7.4, A.4.1): an optional own URI (`none`: a blank
node, Example 10), the A.4.2 extension `dcterms:format` (a Media Type token), the
`dcterms:conformsTo` targets, and the A.4.2 / Example 22 per-profile default flag. -/
structure Representation where
  id : Option URI := none
  format : Option String := none
  conformsTo : List URI := []
  isProfilesDefault : Bool := false
  deriving DecidableEq, Repr

/-- 7.3.2: a representation conforms to `p` directly or "via a hierarchy (i.e. transitively)". -/
def Representation.conformsTrans (r : Registry) (rep : Representation) (p : URI) : Bool :=
  rep.conformsTo.any (fun q => (dist r q p).isSome)

/-- The smallest hierarchy distance from one of the representation's profiles to `p`. -/
def Representation.distTo (r : Registry) (rep : Representation) (p : URI) : Option Nat :=
  rep.conformsTo.foldr (fun q acc => minOpt (dist r q p) acc) none

theorem foldr_minOpt_zero (f : URI → Option Nat) (p : URI) (hf : f p = some 0) :
    ∀ l : List URI, p ∈ l → l.foldr (fun q acc => minOpt (f q) acc) none = some 0 := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; rw [hf]
      cases (xs.foldr (fun q acc => minOpt (f q) acc) none) <;> simp [minOpt]
    · rw [ih h]
      cases f x <;> simp [minOpt]

theorem Representation.distTo_zero_of_mem (r : Registry) (rep : Representation) (p : URI)
    (h : p ∈ rep.conformsTo) : rep.distTo r p = some 0 :=
  foldr_minOpt_zero (fun q => dist r q p) p (dist_self r p) _ h

/-! ## 4 Namespaces -/

/-- 4: "A full set of namespaces and prefixes used in this specification", in table order. -/
def namespaces : List (String × URI) :=
  [ ("altr", "http://www.w3.org/ns/dx/connegp/altr#"),
    ("dcat", "http://www.w3.org/ns/dcat#"),
    ("dcterms", "http://purl.org/dc/terms/"),
    ("ex", "http://example.com/"),
    ("owl", "http://www.w3.org/2002/07/owl#"),
    ("prof", "http://www.w3.org/ns/dx/prof/"),
    ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
    ("sdo", "https://schema.org/"),
    ("skos", "http://www.w3.org/2004/02/skos/core#"),
    ("xsd", "http://www.w3.org/2001/XMLSchema#") ]

/-- Expand a prefixed name with the table of 4 (plus `rdf`, used in A.4.1 and A.4.3). -/
def expand (pfx local_ : String) : URI :=
  if pfx = "rdf" then "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ local_
  else match namespaces.find? (·.1 == pfx) with
    | some (_, ns) => ns ++ local_
    | none => pfx ++ ":" ++ local_

/-- The prefixes of the table are distinct. -/
theorem namespaces_prefixes_distinct : (namespaces.map (·.1)).Nodup := by decide

/-! ## 7.2 Profile Identification -/

/-- 7.2 "MUST identify the profile either by a URI or a token." -/
inductive ProfileId where
  | uri (u : URI)
  | token (t : Token)
  deriving DecidableEq, Repr

/-- 7.2 "The server MUST declare the context within which the token may be mapped to a URI": a
declared token/URI mapping.  9.1: its scope is "per default limited to the current resource", so
a server has one mapping per resource (`Server.tokens`). -/
abbrev TokenMap := List (Token × URI)

/-- Map a token to a profile URI with a declared mapping. -/
def TokenMap.resolve (m : TokenMap) (t : Token) : Option URI := (m.find? (·.1 == t)).map (·.2)

/-- 7.2 "If a token is used, it MUST unambiguously identify the data profile within a
request/response pair of messages": no token is mapped to two different URIs. -/
def TokenMap.unambiguous (m : TokenMap) : Bool :=
  m.all (fun a => m.all (fun b => a.1 != b.1 || a.2 == b.2))

/-- The profile URI a profile identifier denotes under a token mapping. -/
def ProfileId.resolve (m : TokenMap) : ProfileId → Option URI
  | .uri u => some u
  | .token t => m.resolve t

/-- 7.2 (MUST): a profile identifier is a URI, or a token that the declared mapping maps to a
URI. -/
def ProfileId.identified (m : TokenMap) (i : ProfileId) : Bool := (i.resolve m).isSome

/-- 7.2 "If a URI is used for profile identification, it SHOULD be an HTTP URI that dereferences
to a description of the profile.  Other kinds or URIs, e. g. URNs, MAY also be used".
Dereferencing is not modelled; the check is on the scheme. -/
def isHttpUri (u : URI) : Bool := startsWith u "http://" || startsWith u "https://"

/-- 7.2 SHOULD, per identifier (tokens are not concerned). -/
def ProfileId.httpShould : ProfileId → Bool
  | .uri u => isHttpUri u
  | .token _ => true

/-- 7.2 "If a URI is used for profile identification, it SHOULD be an HTTP URI that dereferences to
a description of the profile": the HTTP URI test together with the delegated dereferencing
behaviour `derefs` (what an HTTP GET of the URI returns is RFC 9110's business; the argument says
which URIs dereference to a profile description). -/
def ProfileId.derefShould (derefs : URI → Prop) : ProfileId → Prop
  | .uri u => isHttpUri u = true ∧ derefs u
  | .token _ => True

theorem TokenMap.unambiguous_resolve {m : TokenMap} (h : m.unambiguous = true) {t : Token}
    {u : URI} (hm : (t, u) ∈ m) : m.resolve t = some u := by
  unfold TokenMap.resolve
  cases hfe : m.find? (·.1 == t) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hfe (t, u) hm
    simp at this
  | some b =>
    have hb := List.mem_of_find?_eq_some hfe
    have hbt : b.1 = t := by have := List.find?_some hfe; simpa using this
    unfold TokenMap.unambiguous at h
    have := (List.all_eq_true.mp ((List.all_eq_true.mp h) b hb)) (t, u) hm
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    simp only [Option.map_some, Option.some.injEq]
    rcases this with h1 | h1
    · exact absurd hbt h1
    · exact h1

/-! ## 7.3 Requests and Responses -/

/-- 7.3 "There are two main types of request ... 1. list profiles ... 2. get resource by profile".
A resource is identified by a URI (7.2 "MUST identify the resource by a Uniform Resource
Identifier").  A get request carries the client's profiles "in order of preference" (7.3.2: "MAY
request a resource representation conforming to one of any number of data profiles"); the empty
list is a request without profile preference. -/
inductive Request where
  | listProfiles (resource : URI)
  | getByProfile (resource : URI) (prefs : List ProfileId)
  deriving DecidableEq, Repr

/-- 7.3 responses: 1. "the list of URIs of the data profiles for which it is able to deliver
conformant resource representations" (with the token mapping of 7.3.1); 2. a representation, with
the profiles the server indicates for it, or (7.3.2) a redirect to another resource with the
profiles indicated. -/
inductive Response where
  | profiles (ids : List ProfileId) (tokens : TokenMap)
  | representation (rep : Representation) (indicated : List URI)
  | redirect (location : URI) (indicated : List URI)
  deriving DecidableEq, Repr

/-- An abstract server: the known profile hierarchy, the token mapping per resource (9.1), the
alternate representations of each resource, its default representation ("default content
conforming to the default profile supported by the server", 1), and its behaviour. -/
structure Server where
  registry : Registry
  tokens : URI → TokenMap
  reps : URI → List Representation
  default : URI → Option Representation
  respond : Request → Response

/-- 7.3 "A server adhering to this specification MUST respond to each request with the following
respective responses": a list request gets a list, a get request a representation or (7.3.2) a
redirect. -/
def Server.RespondsInKind (s : Server) : Prop :=
  (∀ res, ∃ ids tm, s.respond (.listProfiles res) = .profiles ids tm) ∧
  (∀ res prefs, (∃ rep ind, s.respond (.getByProfile res prefs) = .representation rep ind) ∨
    (∃ loc ind, s.respond (.getByProfile res prefs) = .redirect loc ind))

/-- 7.3.1: the server "is able to deliver" profile `p` for `res` "when presented with a get
resource by profile request specifying that data profile": the answer to a get request for `p`
alone is a representation conforming (transitively) to `p`, or a redirect indicating `p` or a
narrower profile of `p`. -/
def Server.Deliverable (s : Server) (res p : URI) : Prop :=
  (∃ rep ind, s.respond (.getByProfile res [.uri p]) = .representation rep ind ∧
    rep.conformsTrans s.registry p = true) ∨
  (∃ loc ind, s.respond (.getByProfile res [.uri p]) = .redirect loc ind ∧
    ind.any (fun q => (dist s.registry q p).isSome) = true)

/-- 7.3.1 "A server MUST NOT list data profiles it is unable to deliver when presented with a get
resource by profile request specifying that data profile." -/
def Server.ListsOnlyDeliverable (s : Server) : Prop :=
  ∀ res ids tm, s.respond (.listProfiles res) = .profiles ids tm →
    ∀ i ∈ ids, ∀ p, i.resolve tm = some p → s.Deliverable res p

/-- 7.3.1 "provided that the data profiles ... are unambiguously identified either by either a URI
or a token.  If the latter, it MUST be mappable to a URI within one particular client/server
message pair." -/
def Server.ListIdentified (s : Server) : Prop :=
  ∀ res ids tm, s.respond (.listProfiles res) = .profiles ids tm →
    tm.unambiguous = true ∧ ids.all (·.identified tm) = true

/-- 7.3.1 "The list profiles request MUST be either an independent request or part of another
functional profile's request."  In the abstract model a list request is always an independent
request; whether a functional profile folds it into another request is recorded by its
`implements` relation (`FunctionalProfile`). -/
def listIsRequest (r : Request) : Bool :=
  match r with | .listProfiles _ => true | _ => false

/-- 7.2 and 7.3.2 (client side): "MUST identify the resource by a ... URI and MUST identify the
profile either by a URI or a token"; "MUST identify the data profile with either a URI or with a
token mapping unambiguously to a URI within the session".  `tm` is the mapping the server
declared. -/
def ClientRequestOk (tm : TokenMap) : Request → Bool
  | .listProfiles _ => true
  | .getByProfile _ prefs => tm.unambiguous && prefs.all (·.identified tm)

/-! ### 7.3.2 Get Resource by Profile: the order of preference -/

/-- Lexicographic order on (position in the client's list, hierarchy distance). -/
def LexLe (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

instance (a b : Nat × Nat) : Decidable (LexLe a b) := by unfold LexLe; infer_instance

/-- The rank of a representation for a list of preferred profile URIs: the first position `i`
whose profile the representation conforms to (exactly or transitively) and the distance there.
7.3.2 "The order of preference a server MUST follow to determine a best matching profile is: an
exact match, followed the next most specific profile that the resource representation conforms
to."  Reading chosen (Observation 4): client order first, then exact (distance 0) before the
nearest narrower profile. -/
def rankFrom (r : Registry) (rep : Representation) : Nat → List URI → Option (Nat × Nat)
  | _, [] => none
  | i, p :: ps =>
    match rep.distTo r p with
    | some d => some (i, d)
    | none => rankFrom r rep (i + 1) ps

/-- Rank from position 0. -/
def rank (r : Registry) (prefs : List URI) (rep : Representation) : Option (Nat × Nat) :=
  rankFrom r rep 0 prefs

/-- One step of `bestOf`: keep `x` if it is ranked and not worse than the best of the rest. -/
def pickBest {α : Type} (x : α) : Option (Nat × Nat) → Option (α × (Nat × Nat)) →
    Option (α × (Nat × Nat))
  | none, r => r
  | some k, none => some (x, k)
  | some k, some (y, m) => if LexLe k m then some (x, k) else some (y, m)

/-- The first element of minimal rank in a list (`none` when no element is ranked). -/
def bestOf {α : Type} (f : α → Option (Nat × Nat)) : List α → Option (α × (Nat × Nat))
  | [] => none
  | x :: xs => pickBest x (f x) (bestOf f xs)

theorem bestOf_none {α : Type} (f : α → Option (Nat × Nat)) :
    ∀ (l : List α), bestOf f l = none → ∀ y ∈ l, f y = none := by
  intro l
  induction l with
  | nil => intro _ y hy; cases hy
  | cons b bs ihb =>
    intro hb y hy
    change pickBest b (f b) (bestOf f bs) = none at hb
    cases hfb : f b with
    | none =>
      rw [hfb] at hb
      rcases List.mem_cons.mp hy with hy | hy
      · subst hy; exact hfb
      · exact ihb hb y hy
    | some kb =>
      rw [hfb] at hb
      cases hbs : bestOf f bs with
      | none => rw [hbs] at hb; cases hb
      | some p =>
        obtain ⟨y', m⟩ := p
        rw [hbs] at hb; simp only [pickBest] at hb; split at hb <;> cases hb

theorem bestOf_spec {α : Type} (f : α → Option (Nat × Nat)) :
    ∀ (l : List α) (x : α) (k : Nat × Nat), bestOf f l = some (x, k) →
      x ∈ l ∧ f x = some k ∧ ∀ y ∈ l, ∀ m, f y = some m → LexLe k m := by
  intro l
  induction l with
  | nil => intro x k h; cases h
  | cons a as ih =>
    intro x k h
    change pickBest a (f a) (bestOf f as) = some (x, k) at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨h1, h2, h3⟩ := ih x k h
      refine ⟨List.mem_cons_of_mem _ h1, h2, ?_⟩
      intro y hy m hm
      rcases List.mem_cons.mp hy with hy | hy
      · subst hy; rw [hfa] at hm; cases hm
      · exact h3 y hy m hm
    | some ka =>
      rw [hfa] at h
      cases hb : bestOf f as with
      | none =>
        rw [hb] at h
        simp only [pickBest, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨List.mem_cons_self, hfa, ?_⟩
        intro y hy m hm
        rcases List.mem_cons.mp hy with hy | hy
        · subst hy; rw [hfa] at hm; cases hm; right; exact ⟨rfl, Nat.le_refl _⟩
        · rw [bestOf_none f as hb y hy] at hm; cases hm
      | some ym =>
        obtain ⟨y0, m0⟩ := ym
        obtain ⟨hy1, hy2, hy3⟩ := ih y0 m0 hb
        rw [hb] at h
        simp only [pickBest] at h
        by_cases hle : LexLe ka m0
        · simp only [hle, ↓reduceIte] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨List.mem_cons_self, hfa, ?_⟩
          intro y hy m hm
          rcases List.mem_cons.mp hy with hy | hy
          · subst hy; rw [hfa] at hm; cases hm; right; exact ⟨rfl, Nat.le_refl _⟩
          · have := hy3 y hy m hm
            unfold LexLe at hle this ⊢; omega
        · simp only [hle, ↓reduceIte] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨List.mem_cons_of_mem _ hy1, hy2, ?_⟩
          intro y hy m hm
          rcases List.mem_cons.mp hy with hy | hy
          · subst hy; rw [hfa] at hm; cases hm; unfold LexLe at hle ⊢; omega
          · exact hy3 y hy m hm

/-- 7.3.2 MUST (best match order), as a property of a returned representation: if some alternate
representation conforms to one of the requested profiles, the returned one is of minimal rank;
otherwise it is the default ("it responds with a default data profile", 7.3). -/
def FollowsOrder (r : Registry) (reps : List Representation) (_dflt : Option Representation)
    (prefs : List URI) (out : Option Representation) : Prop :=
  (∃ rep ∈ reps, (rank r prefs rep).isSome) →
    ∃ rep k, out = some rep ∧ rep ∈ reps ∧ rank r prefs rep = some k ∧
      ∀ rep' ∈ reps, ∀ k', rank r prefs rep' = some k' → LexLe k k'

/-- 7.3 "or it responds with a default data profile": when nothing matches, the default. -/
def UsesDefault (r : Registry) (reps : List Representation) (dflt : Option Representation)
    (prefs : List URI) (out : Option Representation) : Prop :=
  (∀ rep ∈ reps, rank r prefs rep = none) → out = dflt

/-- The reference selection: the first representation of minimal rank, else the default. -/
def select (r : Registry) (reps : List Representation) (dflt : Option Representation)
    (prefs : List URI) : Option Representation :=
  match bestOf (rank r prefs) reps with
  | some (rep, _) => some rep
  | none => dflt

theorem select_followsOrder (r : Registry) (reps : List Representation)
    (dflt : Option Representation) (prefs : List URI) :
    FollowsOrder r reps dflt prefs (select r reps dflt prefs) := by
  intro ⟨rep0, hr0, hk0⟩
  unfold select
  cases hb : bestOf (rank r prefs) reps with
  | none =>
    have := bestOf_none (rank r prefs) reps hb rep0 hr0
    rw [this] at hk0; cases hk0
  | some yk =>
    obtain ⟨y, k⟩ := yk
    obtain ⟨h1, h2, h3⟩ := bestOf_spec (rank r prefs) reps y k hb
    exact ⟨y, k, rfl, h1, h2, h3⟩

theorem select_usesDefault (r : Registry) (reps : List Representation)
    (dflt : Option Representation) (prefs : List URI) :
    UsesDefault r reps dflt prefs (select r reps dflt prefs) := by
  intro hnone
  unfold select
  cases hb : bestOf (rank r prefs) reps with
  | none => rfl
  | some yk =>
    obtain ⟨y, k⟩ := yk
    obtain ⟨h1, h2, _⟩ := bestOf_spec (rank r prefs) reps y k hb
    rw [hnone y h1] at h2; cases h2

theorem rankFrom_first (r : Registry) (rep : Representation) (i : Nat) (p : URI)
    (ps : List URI) (h : p ∈ rep.conformsTo) : rankFrom r rep i (p :: ps) = some (i, 0) := by
  simp [rankFrom, Representation.distTo_zero_of_mem r rep p h]

/-- An exact match for the client's first choice is always selected when available (7.3.2 "an
exact match" first). -/
theorem select_exact_first (r : Registry) (reps : List Representation)
    (dflt : Option Representation) (p : URI) (ps : List URI) (rep : Representation)
    (hr : rep ∈ reps) (hp : p ∈ rep.conformsTo) :
    ∃ out, select r reps dflt (p :: ps) = some out ∧ rank r (p :: ps) out = some (0, 0) := by
  have hk : rank r (p :: ps) rep = some (0, 0) := rankFrom_first r rep 0 p ps hp
  obtain ⟨out, k, ho, hmem, hko, hmin⟩ :=
    select_followsOrder r reps dflt (p :: ps) ⟨rep, hr, by rw [hk]; rfl⟩
  refine ⟨out, ho, ?_⟩
  have hle := hmin rep hr (0, 0) hk
  obtain ⟨k1, k2⟩ := k
  simp only [LexLe] at hle
  have h0 : k1 = 0 ∧ k2 = 0 := by omega
  rw [hko, h0.1, h0.2]

/-- 7.3 "get resource by profile: a server responds with either a specific data profile for a
resource conforming to a requested profile identified by the client or it responds with a default
data profile" together with the 7.3.2 order, for a server: every representation response to a get
request follows the order and falls back to the default. -/
def Server.FollowsPreferenceOrder (s : Server) : Prop :=
  ∀ res prefs rep ind, s.respond (.getByProfile res prefs) = .representation rep ind →
    let ps := prefs.filterMap (·.resolve (s.tokens res))
    FollowsOrder s.registry (s.reps res) (s.default res) ps (some rep) ∧
    UsesDefault s.registry (s.reps res) (s.default res) ps (some rep)

/-- 7.3.2 "If a server redirects to another resource it MUST indicate the selected choice of
profile from the list requested by the client". -/
def Server.RedirectIndicatesChoice (s : Server) : Prop :=
  ∀ res prefs loc ind, s.respond (.getByProfile res prefs) = .redirect loc ind →
    prefs ≠ [] → ∃ i ∈ prefs, ∃ p, i.resolve (s.tokens res) = some p ∧ p ∈ ind

/-- 7.3.2 "... and SHOULD indicate a specific narrower profile expected to be returned (if known)
in the redirection request (303 response)".  `expected` is what the server knows of the
representation the redirect leads to (parameter: the document does not say how it is known). -/
def Server.RedirectIndicatesNarrower (s : Server)
    (expected : URI → List ProfileId → Option Representation) : Prop :=
  ∀ res prefs loc ind rep, s.respond (.getByProfile res prefs) = .redirect loc ind →
    expected res prefs = some rep → ∀ q ∈ rep.conformsTo, q ∈ ind

/-- 7.3.2 "When a resource is returned that conforms to two or more profiles that are not within
the same profile hierarchy ... the server SHOULD indicate indicate conformance to each independent
profile": every profile the representation conforms to is covered by an indicated profile equal
to it or narrower than it. -/
def indicatesIndependent (r : Registry) (rep : Representation) (ind : List URI) : Bool :=
  rep.conformsTo.all (fun p => ind.any (fun q => (dist r q p).isSome))

/-- The 7.3.2 SHOULD for a server. -/
def Server.IndicatesIndependent (s : Server) : Prop :=
  ∀ res prefs rep ind, s.respond (.getByProfile res prefs) = .representation rep ind →
    indicatesIndependent s.registry rep ind = true

/-- Indicating everything a representation conforms to always meets the 7.3.2 SHOULD. -/
theorem indicatesIndependent_self (r : Registry) (rep : Representation) :
    indicatesIndependent r rep rep.conformsTo = true := by
  unfold indicatesIndependent
  rw [List.all_eq_true]; intro p hp
  rw [List.any_eq_true]; exact ⟨p, hp, by rw [dist_self]; rfl⟩

/-- 7.3.2 "The server SHOULD attempt to reply with a profile that best matches the client
request": for servers, the reference server built from `select` (`refServer`) is the witness. -/
def refServer (r : Registry) (tokens : URI → TokenMap) (reps : URI → List Representation)
    (dflt : URI → Option Representation) : Server :=
  { registry := r, tokens := tokens, reps := reps, default := dflt,
    respond := fun
      | .listProfiles res =>
        .profiles (((reps res).flatMap (·.conformsTo)).eraseDups.map .uri) (tokens res)
      | .getByProfile res prefs =>
        match select r (reps res) (dflt res) (prefs.filterMap (·.resolve (tokens res))) with
        | some rep => .representation rep rep.conformsTo
        | none => .representation {} [] }

theorem refServer_followsOrder (r : Registry) (tokens : URI → TokenMap)
    (reps : URI → List Representation) (dflt : URI → Option Representation)
    (hd : ∀ res, (dflt res).isSome) :
    (refServer r tokens reps dflt).FollowsPreferenceOrder := by
  intro res prefs rep ind h
  simp only [refServer] at h ⊢
  generalize hs : select r (reps res) (dflt res) (prefs.filterMap (·.resolve (tokens res))) = o
    at h
  cases o with
  | some rep' =>
    simp only [Response.representation.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [← hs]
    exact ⟨select_followsOrder r (reps res) (dflt res) _,
      select_usesDefault r (reps res) (dflt res) _⟩
  | none =>
    exfalso
    have hu := select_usesDefault r (reps res) (dflt res)
      (prefs.filterMap (·.resolve (tokens res)))
    unfold select at hs
    cases hb : bestOf (rank r (prefs.filterMap (·.resolve (tokens res)))) (reps res) with
    | some yk => simp only [hb] at hs; cases hs
    | none =>
      simp only [hb] at hs
      have := hd res; rw [hs] at this; cases this

theorem refServer_indicates (r : Registry) (tokens : URI → TokenMap)
    (reps : URI → List Representation) (dflt : URI → Option Representation) :
    (refServer r tokens reps dflt).IndicatesIndependent := by
  intro res prefs rep ind h
  simp only [refServer] at h
  split at h
  · simp only [Response.representation.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact indicatesIndependent_self ..
  · simp only [Response.representation.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl

/-! ## 7.4 Alternate Representations Data Model (with its OWL realisation, A.4.1) -/

/-- 7.4: a description of "the representations of a resource that conform to different
profiles": the resource (`rdfs:Resource`), its default representation
(`altr:hasDefaultRepresentation`) and its other representations (`altr:hasRepresentation`). -/
structure AltrDescription where
  resource : URI
  defaultRep : Option Representation
  otherReps : List Representation
  deriving DecidableEq, Repr

/-- All representations (A.4.1: `altr:hasDefaultRepresentation rdfs:subPropertyOf
altr:hasRepresentation`, so the default is one of them). -/
def AltrDescription.allReps (d : AltrDescription) : List Representation :=
  d.defaultRep.toList ++ d.otherReps

/-- The profiles of a description: what a list profiles response lists (7.3.1). -/
def AltrDescription.profiles (d : AltrDescription) : List URI :=
  (d.allReps.flatMap (·.conformsTo)).eraseDups

/-- A.4.2 extension (Example 22): per profile, at most one representation is flagged as the
profile's default. -/
def AltrDescription.profilesDefaultUnique (d : AltrDescription) : Bool :=
  d.profiles.all (fun p =>
    (d.allReps.filter (fun r => r.isProfilesDefault && r.conformsTo.contains p)).length ≤ 1)

theorem AltrDescription.default_mem (d : AltrDescription) (r : Representation)
    (h : d.defaultRep = some r) : r ∈ d.allReps := by
  simp [AltrDescription.allReps, h]

/-! ### RDF rendering and the OWL ontology of A.4.1 / A.4.2 -/

/-- RDF terms (a local model: IRIs, blank nodes numbered, plain literals). -/
inductive Term where
  | iri (s : URI)
  | bnode (n : Nat)
  | lit (s : String)
  deriving DecidableEq, Repr

/-- An RDF triple. -/
structure Triple where
  s : Term
  p : URI
  o : Term
  deriving DecidableEq, Repr

/-- A graph: a list of triples read as a set. -/
abbrev Graph := List Triple

/-- Set equality of graphs (Boolean). -/
def Graph.eqvB (g h : Graph) : Bool := g.all (fun t => h.contains t) && h.all (fun t => g.contains t)

def rdfType : URI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def rdfsResource : URI := "http://www.w3.org/2000/01/rdf-schema#Resource"
def rdfsDomain : URI := "http://www.w3.org/2000/01/rdf-schema#domain"
def rdfsRange : URI := "http://www.w3.org/2000/01/rdf-schema#range"
def rdfsSubPropertyOf : URI := "http://www.w3.org/2000/01/rdf-schema#subPropertyOf"
def owlClass : URI := "http://www.w3.org/2002/07/owl#Class"
def owlObjectProperty : URI := "http://www.w3.org/2002/07/owl#ObjectProperty"
def owlDatatypeProperty : URI := "http://www.w3.org/2002/07/owl#DatatypeProperty"
def altrNs : URI := "http://www.w3.org/ns/dx/connegp/altr#"
/-- A.4.1 `altr:Representation`. -/
def altrRepresentation : URI := altrNs ++ "Representation"
/-- A.4.1 `altr:hasRepresentation`. -/
def altrHasRepresentation : URI := altrNs ++ "hasRepresentation"
/-- A.4.1 `altr:hasDefaultRepresentation`. -/
def altrHasDefaultRepresentation : URI := altrNs ++ "hasDefaultRepresentation"
/-- A.4.1 `dcterms:conformsTo`. -/
def dctConformsTo : URI := "http://purl.org/dc/terms/conformsTo"
/-- A.4.1 `dcterms:Standard`. -/
def dctStandard : URI := "http://purl.org/dc/terms/Standard"
/-- A.4.2 `dcterms:format`. -/
def dctFormat : URI := "http://purl.org/dc/terms/format"
/-- A.4.2 `dcterms:MediaType`. -/
def dctMediaType : URI := "http://purl.org/dc/terms/MediaType"
/-- A.4.2 `ex:defaultFormat` (Code Listing 4, prefix `ex: <http://example.org/>`). -/
def exDefaultFormat : URI := "http://example.org/defaultFormat"
/-- Example 22 `ex:isProfilesDefault` (prefix `ex` not declared in the example; taken as in
Code Listing 4). -/
def exIsProfilesDefault : URI := "http://example.org/isProfilesDefault"
/-- 7.4 / 8.3.4: the URI identifying the Alternate Profiles Data Model (the ontology IRI of
Code Listing 3). -/
def altrModelUri : URI := "http://www.w3.org/ns/dx/connegp/altr"

/-- An OWL declaration of Code Listings 3 and 4, restricted to what the listings state: classes,
and properties with their sort, `rdfs:domain`, `rdfs:range`, `rdfs:subPropertyOf`.
Labels, definitions, scope notes and provenance annotations are not modelled. -/
inductive OntDecl where
  | cls (c : URI)
  | objProp (p : URI) (domain range sub : Option URI)
  | dataProp (p : URI) (domain range : Option URI)
  deriving DecidableEq, Repr

/-- A.4.1 Code Listing 3 "Alternate Profiles Data Model as an OWL ontology", as written: note
`altr:hasDefaultRepresentation rdfs:domain altr:Representation` (Observation 7). -/
def altrOntology : List OntDecl :=
  [ .objProp dctConformsTo none none none,
    .objProp altrHasRepresentation (some rdfsResource) (some altrRepresentation) none,
    .objProp altrHasDefaultRepresentation (some altrRepresentation) none
      (some altrHasRepresentation),
    .cls rdfsResource,
    .cls altrRepresentation,
    .cls dctStandard ]

/-- A.4.2 Code Listing 4: the suggested Media Type extension.  `ex:defaultFormat` is written
"rdfs:domain rdfs:range xsd:boolean" (a domain with no object); it is read as range
`xsd:boolean`, domain unstated (Observation 8). -/
def altrExtension : List OntDecl :=
  [ .objProp dctFormat none (some dctMediaType) none,
    .dataProp exDefaultFormat none (some "http://www.w3.org/2001/XMLSchema#boolean"),
    .cls dctMediaType ]

/-- The ontology as RDF triples (declarations, domains, ranges, sub-properties). -/
def OntDecl.triples : OntDecl → Graph
  | .cls c => [⟨.iri c, rdfType, .iri owlClass⟩]
  | .objProp p d r s =>
    [⟨.iri p, rdfType, .iri owlObjectProperty⟩] ++
    (d.toList.map fun x => ⟨.iri p, rdfsDomain, .iri x⟩) ++
    (r.toList.map fun x => ⟨.iri p, rdfsRange, .iri x⟩) ++
    (s.toList.map fun x => ⟨.iri p, rdfsSubPropertyOf, .iri x⟩)
  | .dataProp p d r =>
    [⟨.iri p, rdfType, .iri owlDatatypeProperty⟩] ++
    (d.toList.map fun x => ⟨.iri p, rdfsDomain, .iri x⟩) ++
    (r.toList.map fun x => ⟨.iri p, rdfsRange, .iri x⟩)

/-- One round of the RDFS rules the ontology relies on (rdfs7 sub-property, rdfs2 domain, rdfs3
range), over the ontology's declarations. -/
def rdfsStep (ont : List OntDecl) (g : Graph) : Graph :=
  g ++ g.flatMap (fun t => ont.flatMap (fun d => match d with
    | .objProp p dom rng sub =>
      if t.p = p then
        (sub.toList.map fun q => ⟨t.s, q, t.o⟩) ++
        (dom.toList.map fun c => ⟨t.s, rdfType, .iri c⟩) ++
        (rng.toList.map fun c => ⟨t.o, rdfType, .iri c⟩)
      else []
    | .dataProp p dom _ =>
      if t.p = p then dom.toList.map fun c => ⟨t.s, rdfType, .iri c⟩ else []
    | .cls _ => []))

/-- RDFS closure with fuel (modelling note: two rounds suffice for these ontologies, whose
sub-property chains have length one). -/
def rdfsClose (ont : List OntDecl) : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g => rdfsClose ont n (rdfsStep ont g)

/-- Render a representation: a fresh blank node `n` or its URI. -/
def Representation.node (rep : Representation) (n : Nat) : Term :=
  match rep.id with
  | some u => .iri u
  | none => .bnode n

/-- The triples about one representation node (Example 10 / 22 / 23 shape). -/
def Representation.triples (rep : Representation) (node : Term) (withType : Bool) : Graph :=
  (if withType then [⟨node, rdfType, .iri altrRepresentation⟩] else []) ++
  (rep.format.toList.map fun f => ⟨node, dctFormat, .lit f⟩) ++
  (rep.conformsTo.map fun p => ⟨node, dctConformsTo, .iri p⟩) ++
  (if rep.isProfilesDefault then [⟨node, exIsProfilesDefault, .lit "true"⟩] else [])

/-- Render the other representations, numbering blank nodes from `n`. -/
def renderOthers (res : Term) (withType : Bool) : Nat → List Representation → Graph
  | _, [] => []
  | n, r :: rs =>
    let node := r.node n
    ⟨res, altrHasRepresentation, node⟩ :: r.triples node withType ++ renderOthers res withType (n + 1) rs

/-- 7.4 / A.4.1: a description as RDF in the Alternate Profiles Data Model (blank nodes numbered
in order: the default first). `withType` adds `a altr:Representation` as Examples 22 and 23 do. -/
def AltrDescription.toGraph (d : AltrDescription) (withType : Bool) : Graph :=
  let res : Term := .iri d.resource
  match d.defaultRep with
  | some r =>
    let node := r.node 0
    ⟨res, altrHasDefaultRepresentation, node⟩ :: r.triples node withType ++
      renderOthers res withType 1 d.otherReps
  | none => renderOthers res withType 0 d.otherReps

/-! ## 7.5 Order of Precedence for Implementation Profiles -/

/-- 7.5 "The order of precedence is QSA over HTTP": the profile preferences that count when a
request carries them by QSA (`some`) and by HTTP headers. -/
def precedence (qsa : Option (List ProfileId)) (http : List ProfileId) : List ProfileId :=
  match qsa with
  | some l => l
  | none => http

theorem precedence_qsa (l http : List ProfileId) : precedence (some l) http = l := rfl
theorem precedence_http (http : List ProfileId) : precedence none http = http := rfl

/-! ## 7 Functional profiles of the Abstract Model -/

/-- 7 "Implementations of this Abstract Model for different environments are called Functional
Profiles."  A functional profile has its own request and response forms, says which abstract
request(s) a concrete request implements (a concrete request may implement more than one: in the
HTTP profile a plain GET is both a list profiles and a default get), and reads abstract
information back from a concrete response. -/
structure FunctionalProfile (Req Resp : Type) where
  implements : Req → Request → Prop
  /-- the profiles a concrete response indicates for the returned representation -/
  indicated : Resp → List URI
  /-- the alternate representations a concrete response communicates (7.4: "this model MUST be
  used by all Functional Profiles"), if any, for the resource requested -/
  alternates : URI → Resp → Option AltrDescription

/-- 7 "To be a valid functional profile they MUST implement these Abstract Model functions": every
abstract request (both types, any resource, any preference list) is implemented by some concrete
request. -/
def FunctionalProfile.ImplementsAll {Req Resp : Type} (fp : FunctionalProfile Req Resp) : Prop :=
  ∀ r : Request, ∃ c : Req, fp.implements c r

/-- 7 "Functional Profiles MAY extend upon this Abstract Model with additional features of their
own as but these additions MUST NOT invalidate the functions defined here": an extension adds
concrete requests but keeps every implementation link of the base. -/
def FunctionalProfile.Extends {Req Resp Req' Resp' : Type} (fp' : FunctionalProfile Req' Resp')
    (fp : FunctionalProfile Req Resp) (emb : Req → Req') : Prop :=
  ∀ c r, fp.implements c r → fp'.implements (emb c) r

theorem FunctionalProfile.Extends.implementsAll {Req Resp Req' Resp' : Type}
    {fp' : FunctionalProfile Req' Resp'} {fp : FunctionalProfile Req Resp} {emb : Req → Req'}
    (he : fp'.Extends fp emb) (h : fp.ImplementsAll) : fp'.ImplementsAll := by
  intro r; obtain ⟨c, hc⟩ := h r; exact ⟨emb c, he c r hc⟩

/-- 7.1 "These aspects are to be treated independently so content negotiation for a resource
involving negotiation by profile and negotiation by any other aspects will not affect each other."
For a negotiation function from (profile preferences, other preferences) to an outcome, read as:
the outcome's profile part does not depend on the other preferences, and its other part does not
depend on the profile preferences. -/
def IndependentDimensions {P O R A B : Type} (neg : P → O → R) (profPart : R → A)
    (otherPart : R → B) : Prop :=
  (∀ p o o', profPart (neg p o) = profPart (neg p o')) ∧
  (∀ p p' o, otherPart (neg p o) = otherPart (neg p' o))

end LeanSemanticWeb.Specs.ConnegProfile
