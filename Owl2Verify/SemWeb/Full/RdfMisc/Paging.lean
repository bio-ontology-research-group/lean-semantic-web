/-!
  Owl2Verify.SemWeb.Full.RdfMisc.Paging

  Linked Data Platform Paging 1.0 (W3C Working Group Note, 30 June 2015): the terms of
  Section 2.2, the client preference parameters of 5.2, the client clauses of 5.1, the server
  clauses of 6.2 and 7.1-7.3 as decidable checks on (paged resource, request, response), an
  executable reference server and client, and general theorems about the reference server's
  page split (completeness, page size, order across pages).

  Modelling notes.
  * HTTP is a record model: a response is a status code, an optional `Location`, a list of
    `Link` header values (target, rel, extension parameters; the context URI is the
    Request-URI), an optional ETag and a body.  The body is a list of state items (triples for
    an LDP-RS).  HTTP itself, URI resolution and Turtle are not modelled.
  * A paged resource at one instant is its URI, its ETag and its page sequence
    P1 .. Pn (URI and content of each page).  Changes over time are lists of such snapshots.
  * SPARQL `ORDER BY` (7.3.3) is a parameter: a comparison of page-ordering values per
    collation.  Byte sizes of representations (max-kbyte-count) are a parameter.
-/

namespace Owl2Verify.SemWeb.Full.RdfMisc.Paging

abbrev Uri := String

/-- 2.3: "The namespace for LDP Paging is http://www.w3.org/ns/ldp#." -/
def ldp (n : String) : String := "http://www.w3.org/ns/ldp#" ++ n

def rdfFirst : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#first"
def rdfRest : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest"
def rdfNil : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"

/-- A triple of IRIs / literal strings (state items of an LDP-RS). -/
abbrev PTriple := String × String × String

/-! ## HTTP record model -/

/-- A `Link` header value [RFC5988]: target URI, relation type, extension parameters. -/
structure Link where
  target : Uri
  rel : String
  params : List (String × String) := []
  deriving DecidableEq, Repr

/-- An HTTP response. -/
structure Response (α : Type) where
  status : Nat
  location : Option Uri := none
  links : List Link := []
  etag : Option String := none
  body : List α := []
  deriving Repr

/-- 5.2: the `return=representation` preference of the `Prefer` header with its parameters. -/
structure Prefer where
  returnRepresentation : Bool := true
  params : List (String × String) := []
  deriving DecidableEq, Repr

/-- A GET request: Request-URI and optional `Prefer` header. -/
structure Request where
  uri : Uri
  prefer : Option Prefer := none
  deriving DecidableEq, Repr

def isSuccess (s : Nat) : Bool := 200 ≤ s && s < 300
def is4xx (s : Nat) : Bool := 400 ≤ s && s < 500

/-! ## 5.2 Client preferences -/

/-- 5.2.1: "LDP Paging defines max-triple-count, max-member-count, and max-kbyte-count as new
    parameters on the existing HTTP Prefer request header's return=representation
    preference". -/
def hintNames : List String := ["max-triple-count", "max-member-count", "max-kbyte-count"]

/-- 5.2.1: "the presence of any of these parameters on the preference, not the preference
    alone, is what indicates to a server that the client supports LDP Paging". -/
def Prefer.signalsPaging (p : Prefer) : Bool :=
  p.returnRepresentation && p.params.any (fun kv => hintNames.contains kv.1)

def Request.signalsPaging (r : Request) : Bool :=
  match r.prefer with
  | some p => p.signalsPaging
  | none => false

/-- 5.2.1: "The generic preference BNF [RFC7240] allows either a quoted string or a token as
    the value of a preference parameter": remove surrounding double quotes. -/
def unquote (s : String) : List Char :=
  match s.toList with
  | '"' :: cs => if cs.getLast? = some '"' then cs.dropLast else '"' :: cs
  | cs => cs

/-- A decimal number ("The maximum decimal number of ..."). -/
def parseDec : List Char → Option Nat
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind (fun n =>
      if '0' ≤ c && c ≤ '9' then some (n * 10 + (c.toNat - 48)) else none)) (some 0)

/-- The numeric value of a hint parameter, if present and well formed. -/
def Prefer.hint (p : Prefer) (name : String) : Option Nat :=
  (p.params.lookup name).bind (fun v => parseDec (unquote v))

/-! ## 2.2 Terms: page sequence and paging links -/

/-- A paged resource at one instant: its URI, its ETag, and its page sequence
    P1 (first) .. Pn (last), each page with its URI and content. -/
structure PagedResource (α : Type) where
  uri : Uri
  etag : String
  pages : List (Uri × List α)
  deriving Repr

def PagedResource.uris {α} (R : PagedResource α) : List Uri := R.pages.map Prod.fst

/-- "In-sequence page resource": one LDPR in the page sequence. -/
def PagedResource.inSeq {α} (R : PagedResource α) (u : Uri) : Bool := R.uris.contains u

def PagedResource.first? {α} (R : PagedResource α) : Option Uri := R.uris.head?
def PagedResource.last? {α} (R : PagedResource α) : Option Uri := R.uris.getLast?

/-- The successor of `u` in a list of URIs. -/
def nextIn : List Uri → Uri → Option Uri
  | a :: b :: l, u => if a = u then some b else nextIn (b :: l) u
  | _, _ => none

/-- "first page link": "A link to the first in-sequence page resource P1 ... Syntactically,
    a HTTP Link <P1>; rel="first" header". -/
def PagedResource.isFirstLink {α} (R : PagedResource α) (l : Link) : Bool :=
  l.rel == "first" && R.first? == some l.target

/-- "next page link": "HTTP Link <Pi>; rel="next" header where the context URI identifies
    some Pi=1 (first)...n-1 (next to last) and the target URI identifies Pi+1". -/
def PagedResource.isNextLink {α} (R : PagedResource α) (ctx : Uri) (l : Link) : Bool :=
  l.rel == "next" && nextIn R.uris ctx == some l.target

/-- "last page link": "Link <Pn>; rel="last"". -/
def PagedResource.isLastLink {α} (R : PagedResource α) (l : Link) : Bool :=
  l.rel == "last" && R.last? == some l.target

/-- "previous page link": "Link <Pi>; rel="prev" header where the context URI identifies some
    Pi=2...n (last) and the target URI identifies Pi-1". -/
def PagedResource.isPrevLink {α} (R : PagedResource α) (ctx : Uri) (l : Link) : Bool :=
  l.rel == "prev" && nextIn R.uris.reverse ctx == some l.target

/-- "paging link": "Any of the links defined by LDP Paging". -/
def PagedResource.isPagingLink {α} (R : PagedResource α) (ctx : Uri) (l : Link) : Bool :=
  R.isFirstLink l || R.isNextLink ctx l || R.isLastLink l || R.isPrevLink ctx l

/-- "forward traversal": "The process of following next page links from some starting
    point" (fuel bounds the number of steps). -/
def forwardTraversal (uris : List Uri) : Nat → Uri → List Uri
  | 0, _ => []
  | fuel + 1, u => u :: (match nextIn uris u with
      | some v => forwardTraversal uris fuel v
      | none => [])

/-- "backward traversal": "The process of following previous page links". -/
def backwardTraversal (uris : List Uri) (fuel : Nat) (u : Uri) : List Uri :=
  forwardTraversal uris.reverse fuel u

/-- "Page sequence": "When the representations of the sequence's resources are combined by a
    client, the client has a copy of the paged resource's state" (for an LDP-RS: "a client
    can merge those graphs"). -/
def PagedResource.combined {α} (R : PagedResource α) : List α := R.pages.flatMap Prod.snd

/-! ## 6.2 Server clauses (on one GET exchange: paged resource R, request, response) -/

section Clauses
variable {α : Type} [DecidableEq α]

/-- 6.2.8: "LDP Paging servers MUST enable a client to detect any change to the paged resource
    ... by including a HTTP Link header on all successful HTTP GET responses ... context URI
    identifies the in-sequence page resource being retrieved, target URI identifies the paged
    resource, link relation type is canonical, and link extension parameters include the
    parameter name etag and a corresponding parameter value identical to the ETag of the paged
    resource." -/
def hasCanonical (R : PagedResource α) (r : Response α) : Bool :=
  r.links.any (fun l => l.rel == "canonical" && l.target == R.uri &&
    l.params.contains ("etag", R.etag))

def c628 (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  !(R.inSeq req.uri && isSuccess r.status) || hasCanonical R r

/-- 6.2.8, second part: "and SHOULD include the same header on all 4xx status code
    responses". -/
def c628should (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  !(R.inSeq req.uri && is4xx r.status) || hasCanonical R r

/-- 6.2.12: "MUST provide a next page link in responses to GET requests with any in-sequence
    page resource other than the final page as the Request-URI." -/
def c6212 (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  !(R.inSeq req.uri && R.last? != some req.uri) || r.links.any (R.isNextLink req.uri)

/-- 6.2.13: "MUST NOT provide a next page link in responses to GET requests with the final
    in-sequence page resource as the Request-URI" (read: no `rel="next"` link at all). -/
def c6213 (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  !(R.last? == some req.uri) || !(r.links.any (·.rel == "next"))

/-- 6.2.15: "MUST NOT provide a previous page link in responses to GET requests with the first
    in-sequence page resource as the Request-URI." -/
def c6215 (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  !(R.first? == some req.uri) || !(r.links.any (·.rel == "prev"))

/-- 6.2.16: "MUST provide an HTTP Link header whose target URI is
    http://www.w3.org/ns/ldp#Page, and whose link relation type is type in responses to GET
    requests with any in-sequence page resource as the Request-URI." -/
def c6216 (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  !(R.inSeq req.uri) || r.links.any (fun l => l.rel == "type" && l.target == ldp "Page")

/-- 6.2.10, 6.2.11, 6.2.14 (MAY provide first / last / previous page links): any `first`,
    `last` or `prev` link that is provided is a correct paging link (a well-formedness reading
    of the definitions in 2.2). -/
def optionalLinksCorrect (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  r.links.all (fun l =>
    (l.rel != "first" || R.isFirstLink l) && (l.rel != "last" || R.isLastLink l) &&
    (l.rel != "prev" || R.isPrevLink req.uri l))

/-- 6.2.20: "LDP Paging servers MUST, if provided with multiple client preference parameters
    limiting page size, honor all hints that it recognizes."  `recognized` lists the hints the
    server recognizes; `measure h body` is the page size in the unit of hint `h` (triples,
    members, bytes); a zero hint may be ignored (6.2.5). -/
def hintLimit (h : String) (v : Nat) : Nat := if h = "max-kbyte-count" then v * 1024 else v

def c6220 (recognized : List String) (measure : String → List α → Nat) (req : Request)
    (r : Response α) : Bool :=
  match req.prefer with
  | none => true
  | some p => recognized.all (fun h =>
      match p.hint h with
      | some v => v == 0 || measure h r.body ≤ hintLimit h v
      | none => true)

/-- 6.2.4 (SHOULD): "LDP Paging servers SHOULD respect all of a client's LDP Paging defined
    hints, for example the largest page size the client is interested in processing, to
    influence the amount of data returned in representations": every hint LDP Paging defines
    (`hintNames`) is honoured (`measure` gives the page size in the unit of the hint). -/
def c624 (measure : String → List α → Nat) (req : Request) (r : Response α) : Bool :=
  c6220 hintNames measure req r

/-- 6.2.6 (SHOULD): "LDP Paging servers SHOULD NOT initiate paging unless the client has
    indicated it understands LDP Paging.  LDP Paging servers initiating paging SHOULD respond
    ... with status code 303 See Other and a Location response header that identifies the
    first in-sequence page resource." -/
def c626should (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  req.uri != R.uri || r.status != 303 || (req.signalsPaging && r.location == R.first?)

/-- 6.2.17 (SHOULD): "indicate that they have abandoned a sequence by responding with at 410
    Gone to HTTP requests to any of the in-sequence page resources with appropriate paging
    link response headers". -/
def c6217should (abandoned : Bool) (R : PagedResource α) (req : Request) (r : Response α) : Bool :=
  !(abandoned && R.inSeq req.uri) || (r.status == 410 && r.links.any (R.isPagingLink req.uri))

/-- 6.2.7: "LDP Paging servers MUST ensure that all state present in the paged resource
    throughout a client's entire traversal operation is represented in at least one in-sequence
    page resource."  A traversal is the list of (state of the paged resource, content of the
    page retrieved) at each retrieval. -/
def c627 (traversal : List (List α × List α)) : Prop :=
  ∀ x, (∀ st ∈ traversal, x ∈ st.1) → traversal ≠ [] → ∃ st ∈ traversal, x ∈ st.2

/-- Decidable form of 6.2.7 (an item present throughout is in the first state). -/
def c627b (traversal : List (List α × List α)) : Bool :=
  match traversal with
  | [] => true
  | (s0, _) :: _ => s0.all (fun x => !(traversal.all (fun st => st.1.contains x)) ||
      traversal.any (fun st => st.2.contains x))

theorem c627b_iff (traversal : List (List α × List α)) : c627b traversal = true ↔ c627 traversal := by
  unfold c627b c627
  cases traversal with
  | nil => simp
  | cons hd tl =>
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.contains_iff_mem, List.all_eq_false]
    constructor
    · intro h x hx _
      have hx0 := hx hd (List.mem_cons_self ..)
      rcases h x hx0 with ⟨st, hst, hn⟩ | h'
      · exact absurd (hx st hst) (by simpa using hn)
      · exact h'
    · intro h x _
      by_cases hall : ∀ st ∈ hd :: tl, x ∈ st.1
      · exact Or.inr (h x hall (List.cons_ne_nil _ _))
      · left
        simp only [Classical.not_forall] at hall
        obtain ⟨st, hst, hn⟩ := hall
        exact ⟨st, hst, by simpa using hn⟩

/-- 6.2.9: "If the page sequence is ordered, then the ordering communicated by the server MUST
    be maintained" with 7.2.1: "all the members on any single page have the proper sort order
    with relation to all members on any next and previous pages" (`le` is the communicated
    order, already oriented: ascending or descending). -/
def orderedAcross (le : α → α → Bool) : List (List α) → Bool
  | [] => true
  | p :: ps => ps.all (fun q => p.all (fun x => q.all (fun y => le x y))) && orderedAcross le ps

def c629 (le : α → α → Bool) (snapshots : List (PagedResource α)) : Bool :=
  snapshots.all (fun R => orderedAcross le (R.pages.map Prod.snd))

/-- 6.2.9 (SHOULD): "the server SHOULD only add pages to the end of an unordered sequence":
    the earlier page URIs are a prefix of the later ones. -/
def c629should (before after : PagedResource α) : Bool := before.uris.isPrefixOf after.uris

/-- 7.1.1: "LDP Paging servers MUST ensure that the membership triple and containment triple
    for each member are part of the same in-sequence page resource, whenever both triples are
    present in the page sequence for a paged LDPC." -/
def c711 (memT contT : Uri → α) (members : List Uri) (R : PagedResource α) : Bool :=
  members.all (fun m =>
    !(R.pages.any (fun pg => pg.2.contains (memT m)) && R.pages.any (fun pg => pg.2.contains (contT m))) ||
    R.pages.any (fun pg => pg.2.contains (memT m) && pg.2.contains (contT m)))

end Clauses

/-! ## 5.1 Client clauses -/

/-- 5.1.1: "LDP Paging clients MUST advertise their ability to support LDP Paging on all
    retrieval requests that normally result in a response containing a representation." -/
def c511 (reqs : List Request) : Bool := reqs.all (·.signalsPaging)

/-- What a client concludes from a retrieval. -/
inductive ClientResult (α : Type) where
  /-- a complete representation of the requested resource -/
  | full (body : List α)
  /-- a page sequence: pages retrieved, combined content, and whether the canonical ETag was
      the same on every page (5.1.5) -/
  | paged (pages : List Uri) (body : List α) (unchanged : Bool)
  /-- a failed retrieval (status code) -/
  | failed (status : Nat)
  deriving Repr

/-- 5.1.5: "LDP Paging clients SHOULD NOT treat a page sequence as equivalent to the paged
    resource when the paged resource changed during retrieval of the page sequence." -/
def ClientResult.treatedAsResource {α} : ClientResult α → Bool
  | .full _ => true
  | .paged _ _ unchanged => unchanged
  | .failed _ => false

/-- The canonical ETag parameters announced by a response. -/
def canonicalEtags {α} (r : Response α) : List String :=
  r.links.filterMap (fun l => if l.rel == "canonical" then l.params.lookup "etag" else none)

/-- The next page link target of a response. -/
def nextTarget {α} (r : Response α) : Option Uri := (r.links.find? (·.rel == "next")).map (·.target)

/-- The reference client's forward traversal (5.1.2: "capable of at least one of forward
    traversal and/or backward traversal"): it follows the next link of each response as
    retrieved (5.1.3: links are re-read from every response, never assumed unchanged) and
    stops with `failed` on a non-success status (5.1.4: links are not assumed accessible). -/
def traverse {α} (fetch : Request → Response α) (p : Prefer) :
    Nat → Uri → List Uri → List α → List String → ClientResult α
  | 0, _, us, body, tags => .paged us.reverse body (tags.all (· == tags.headD ""))
  | fuel + 1, u, us, body, tags =>
    let r := fetch ⟨u, some p⟩
    if isSuccess r.status then
      match nextTarget r with
      | some v => traverse fetch p fuel v (u :: us) (body ++ r.body) (tags ++ canonicalEtags r)
      | none =>
        let tags' := tags ++ canonicalEtags r
        .paged (u :: us).reverse (body ++ r.body) (tags'.all (· == tags'.headD ""))
    else .failed r.status

/-- The reference client: retrieve `u` with paging hints.  5.1.6: "MUST NOT treat the target
    of a 303 See Other redirection as a replacement for the original resource": after a 303 the
    result is a page sequence, never `full`.  5.2.1 (SHOULD): a 200 response carrying the
    `ldp:Page` type link (server-initiated paging) is also treated as a first page. -/
def clientGet {α} (fetch : Request → Response α) (p : Prefer) (fuel : Nat) (u : Uri) :
    ClientResult α :=
  let r := fetch ⟨u, some p⟩
  if r.status = 303 then
    match r.location with
    | some loc => traverse fetch p fuel loc [] [] []
    | none => .failed 303
  else if isSuccess r.status then
    if r.links.any (fun l => l.rel == "type" && l.target == ldp "Page") then
      traverse fetch p fuel u [] [] []
    else .full r.body
  else .failed r.status

theorem traverse_not_full {α} (fetch : Request → Response α) (p : Prefer) (b : List α) :
    ∀ (fuel : Nat) (u : Uri) (us : List Uri) (body : List α) (tags : List String),
      traverse fetch p fuel u us body tags ≠ .full b := by
  intro fuel
  induction fuel with
  | zero => intro u us body tags; simp [traverse]
  | succ n ih =>
    intro u us body tags
    unfold traverse
    dsimp only
    split
    · split
      · exact ih _ _ _ _
      · simp
    · simp

/-- 5.1.6 for the reference client: a 303 never yields a `full` result. -/
theorem clientGet_303_not_full {α} (fetch : Request → Response α) (p : Prefer) (fuel : Nat)
    (u : Uri) (h : (fetch ⟨u, some p⟩).status = 303) (b : List α) :
    clientGet fetch p fuel u ≠ .full b := by
  unfold clientGet
  dsimp only
  simp only [h, ↓reduceIte]
  cases (fetch ⟨u, some p⟩).location with
  | none => simp
  | some loc => exact traverse_not_full fetch p b _ _ _ _ _

/-! ## 7.3 Page sort criteria -/

/-- A page sort criterion (7.3.4-7.3.6): identifier, `ldp:pageSortPredicate`,
    `ldp:pageSortOrder`, optional `ldp:pageSortCollation`. -/
structure Criterion where
  id : Uri
  predicate : Uri
  order : Uri
  collation : Option Uri := none
  deriving DecidableEq, Repr

/-- The objects of `(s, p, ?)` in a graph. -/
def objs (g : List PTriple) (s p : String) : List String :=
  g.filterMap (fun t => if t.1 = s ∧ t.2.1 = p then some t.2.2 else none)

/-- Read an `rdf:List` from node `n` (fuel bounds its length); `none` if malformed. -/
def readList (g : List PTriple) : Nat → String → Option (List String)
  | 0, _ => none
  | fuel + 1, n =>
    if n = rdfNil then some []
    else match objs g n rdfFirst, objs g n rdfRest with
      | [x], [r] => (readList g fuel r).map (x :: ·)
      | _, _ => none

/-- Read one criterion: exactly one `ldp:pageSortPredicate` (7.3.4) and one
    `ldp:pageSortOrder` (7.3.5), at most one `ldp:pageSortCollation` (7.3.6). -/
def readCriterion (g : List PTriple) (c : String) : Option Criterion :=
  match objs g c (ldp "pageSortPredicate"), objs g c (ldp "pageSortOrder"),
      objs g c (ldp "pageSortCollation") with
  | [p], [o], [] => some ⟨c, p, o, none⟩
  | [p], [o], [k] => some ⟨c, p, o, some k⟩
  | _, _, _ => none

/-- 7.3.2: "The resource identified by the Link header's target IRI MUST contain a triple whose
    subject is the Link header's target IRI, whose predicate is ldp:pageSortCriteria and whose
    object is a page sort criteria resource"; 7.3.3: "each resource consists of a rdf:List of
    ldp:pageSortCriterion resources".  The criteria, in priority order. -/
def readCriteria (g : List PTriple) (target : Uri) (fuel : Nat := 64) : Option (List Criterion) :=
  match objs g target (ldp "pageSortCriteria") with
  | [l] => (readList g fuel l).bind (fun ids => ids.mapM (readCriterion g))
  | _ => none

/-- 7.3.2: the response of a page carries the `ldp:pageSequence` link. -/
def pageSequenceLinks {α} (r : Response α) : List Uri :=
  (r.links.filter (·.rel == ldp "pageSequence")).map (·.target)

/-- 7.3.2 and 7.3.3-7.3.5 together: the response has a pageSequence link whose target resource
    `g` holds well-formed sort criteria. -/
def c732 {α} (r : Response α) (g : List PTriple) : Bool :=
  match pageSequenceLinks r with
  | [t] => (readCriteria g t).isSome
  | _ => false

/-- 7.3.1: "they MUST respond consistently to retrieval requests for each page in the same
    sequence.  That is, they must communicate the same criteria (or absence of it) for all
    pages in the same sequence." -/
def c731 {α} (pageResponses : List (Response α)) : Bool :=
  match pageResponses with
  | [] => true
  | r :: rs => rs.all (fun r' => pageSequenceLinks r' == pageSequenceLinks r)

/-- 7.3.5: "LDP defines two values, ldp:Ascending and ldp:Descending". -/
def isAscending (c : Criterion) : Bool := c.order == ldp "Ascending"

/-- 7.3.6: "The ldp:pageSortCollation triple MUST be omitted for comparisons involving
    page-ordering values for which [sparql11-query] does not use collations" (`usesCollation`
    tells, per predicate, whether its values are strings / simple literals). -/
def c736 (usesCollation : Uri → Bool) (cs : List Criterion) : Bool :=
  cs.all (fun c => c.collation.isNone || usesCollation c.predicate)

/-- 7.3.3: "The resulting page sort order MUST be as defined by SPARQL SELECT's ORDER BY
    clause": `cmp coll a b` is ORDER BY's comparison of two page-ordering values under the
    collation (`none` = codepoint, 7.3.6); `val x p` is the value of predicate `p` for member
    `x`.  Lexicographic over the criteria, each oriented by its order.  Returns `true` when `x`
    may precede `y`. -/
def sortLe {β V} (cmp : Option Uri → V → V → Ordering) (val : β → Uri → V) :
    List Criterion → β → β → Bool
  | [], _, _ => true
  | c :: cs, x, y =>
    let o := cmp c.collation (val x c.predicate) (val y c.predicate)
    let o := if isAscending c then o else o.swap
    match o with
    | .lt => true
    | .gt => false
    | .eq => sortLe cmp val cs x y

/-! ## A reference paging server -/

/-- Split a list into pages of `n` items (fuel = number of pages at most). -/
def chunksF {α} : Nat → Nat → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | fuel + 1, n, l => l.take n :: chunksF fuel n (l.drop n)

/-- The pages of a state: one empty page for an empty state. -/
def chunks {α} (n : Nat) (l : List α) : List (List α) :=
  if l = [] then [[]] else chunksF l.length n l

/-- Server configuration: the paged resource, its ETag and state, the page URIs, a default
    page size. -/
structure ServerConfig (α : Type) where
  uri : Uri
  etag : String
  state : List α
  pageUri : Nat → Uri
  defaultSize : Nat

/-- 6.2.18 / 6.2.20: the page size honours `max-triple-count` (the only hint this server
    recognises; a zero hint is ignored, 6.2.5); never below 1. -/
def pageSize {α} (cfg : ServerConfig α) (p : Option Prefer) : Nat :=
  let base := max 1 cfg.defaultSize
  match p.bind (·.hint "max-triple-count") with
  | some v => if v = 0 then base else min base v
  | none => base

/-- Pair each element with its index, from `i`. -/
def withIdx {β} : Nat → List β → List (Nat × β)
  | _, [] => []
  | i, b :: l => (i, b) :: withIdx (i + 1) l

/-- The paged resource the server exposes for preferences `p`. -/
def ServerConfig.paged {α} (cfg : ServerConfig α) (p : Option Prefer) : PagedResource α :=
  ⟨cfg.uri, cfg.etag,
    (withIdx 0 (chunks (pageSize cfg p) cfg.state)).map (fun ib => (cfg.pageUri ib.1, ib.2))⟩

/-- The reference server's answer to a GET.  On the paged resource: 303 to the first page
    when the client signals paging, else 200 with the whole state.  On a page: 200 with its
    content and type, canonical, next, prev, first and last links. -/
def serve {α} (cfg : ServerConfig α) (req : Request) : Response α :=
  let R := cfg.paged req.prefer
  if req.uri = cfg.uri then
    if req.signalsPaging then
      { status := 303, location := R.first? }
    else
      { status := 200, etag := some cfg.etag, body := cfg.state,
        links := [⟨ldp "Resource", "type", []⟩] }
  else
    match R.pages.find? (·.1 == req.uri) with
    | some (u, content) =>
      { status := 200, body := content,
        links := [⟨ldp "Resource", "type", []⟩, ⟨ldp "Page", "type", []⟩,
                  ⟨cfg.uri, "canonical", [("etag", cfg.etag)]⟩] ++
          ((nextIn R.uris u).map (fun v => [⟨v, "next", []⟩])).getD [] ++
          ((nextIn R.uris.reverse u).map (fun v => [⟨v, "prev", []⟩])).getD [] ++
          (R.first?.map (fun v => [⟨v, "first", []⟩])).getD [] ++
          (R.last?.map (fun v => [⟨v, "last", []⟩])).getD [] }
    | none => { status := 404 }

/-! ## General properties of the reference server's page split -/

theorem flatten_chunksF {α} (n : Nat) (hn : 0 < n) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel → (chunksF fuel n l).flatten = l := by
  intro fuel
  induction fuel with
  | zero => intro l h; cases l with
    | nil => rfl
    | cons _ _ => simp at h
  | succ k ih =>
    intro l h
    cases l with
    | nil => rfl
    | cons a l' =>
      simp only [chunksF, List.flatten_cons]
      rw [ih]
      · exact List.take_append_drop _ _
      · simp only [List.length_drop, List.length_cons] at h ⊢
        omega

/-- 6.2.7 for an unchanged resource: the pages together hold exactly the state. -/
theorem chunks_flatten {α} (n : Nat) (hn : 0 < n) (l : List α) : (chunks n l).flatten = l := by
  unfold chunks
  split
  · rename_i h; subst h; rfl
  · exact flatten_chunksF n hn _ l (Nat.le_refl _)

theorem chunksF_size {α} (n : Nat) :
    ∀ (fuel : Nat) (l : List α), ∀ c ∈ chunksF fuel n l, c.length ≤ n := by
  intro fuel
  induction fuel with
  | zero => intro l c h; simp [chunksF] at h
  | succ k ih =>
    intro l c h
    cases l with
    | nil => simp [chunksF] at h
    | cons a l' =>
      simp only [chunksF, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.length_take_le _ _
      · exact ih _ c h

/-- 6.2.20 for the reference split: no page has more than `n` items. -/
theorem chunks_size {α} (n : Nat) (l : List α) : ∀ c ∈ chunks n l, c.length ≤ n := by
  unfold chunks
  split
  · intro c h; simp at h; subst h; exact Nat.zero_le _
  · exact chunksF_size n _ l

theorem orderedAcross_of_sorted {α} (le : α → α → Bool) (n : Nat) :
    ∀ (fuel : Nat) (l : List α), l.Pairwise (fun x y => le x y = true) →
      orderedAcross le (chunksF fuel n l) = true := by
  intro fuel
  induction fuel with
  | zero => intro l _; rfl
  | succ k ih =>
    intro l hl
    cases l with
    | nil => rfl
    | cons a l' =>
      simp only [chunksF, orderedAcross, Bool.and_eq_true, List.all_eq_true]
      have hs : (a :: l').take n ++ (a :: l').drop n = a :: l' := List.take_append_drop _ _
      have hp : ((a :: l').take n ++ (a :: l').drop n).Pairwise (fun x y => le x y = true) := by
        rw [hs]; exact hl
      rw [List.pairwise_append] at hp
      refine ⟨?_, ih _ hp.2.1⟩
      intro q hq x hx y hy
      have hy' : y ∈ (a :: l').drop n := by
        have := flatten_chunksF_mem n k ((a :: l').drop n) q hq y hy
        exact this
      exact hp.2.2 x hx y hy'
where
  flatten_chunksF_mem (n : Nat) : ∀ (fuel : Nat) (l : List α) (q : List α),
      q ∈ chunksF fuel n l → ∀ y ∈ q, y ∈ l := by
    intro fuel
    induction fuel with
    | zero => intro l q h; simp [chunksF] at h
    | succ k ih =>
      intro l q h y hy
      cases l with
      | nil => simp [chunksF] at h
      | cons a l' =>
        simp only [chunksF, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_of_mem_take hy
        · exact List.mem_of_mem_drop (ih _ q h y hy)

/-- 6.2.9 / 7.2.1 for the reference split: if the state is sorted, every member of a page
    precedes every member of every later page. -/
theorem chunks_ordered {α} (le : α → α → Bool) (n : Nat) (l : List α)
    (hl : l.Pairwise (fun x y => le x y = true)) : orderedAcross le (chunks n l) = true := by
  unfold chunks
  split
  · rfl
  · exact orderedAcross_of_sorted le n _ l hl

theorem pageSize_pos {α} (cfg : ServerConfig α) (p : Option Prefer) : 0 < pageSize cfg p := by
  have hb : 0 < max 1 cfg.defaultSize := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  unfold pageSize
  cases p.bind (·.hint "max-triple-count") with
  | none => exact hb
  | some v =>
    dsimp only
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]; exact hb
    · simp only [hv, ↓reduceIte]; exact Nat.lt_min.2 ⟨hb, Nat.pos_of_ne_zero hv⟩

/-- 6.2.20 for the reference server, `max-triple-count`: every page holds at most the number
    of triples the client asked for (a non-zero hint). -/
theorem serve_page_size {α} (cfg : ServerConfig α) (p : Prefer) (v : Nat)
    (hv : p.hint "max-triple-count" = some v) (hv0 : v ≠ 0) :
    ∀ pg ∈ (cfg.paged (some p)).pages, pg.2.length ≤ v := by
  intro pg hpg
  simp only [ServerConfig.paged, List.mem_map] at hpg
  obtain ⟨ib, hib, rfl⟩ := hpg
  have hmem : ib.2 ∈ chunks (pageSize cfg (some p)) cfg.state := by
    have key : ∀ (i : Nat) (l : List (List α)) (x : Nat × List α), x ∈ withIdx i l → x.2 ∈ l := by
      intro i l
      induction l generalizing i with
      | nil => intro x h; simp [withIdx] at h
      | cons b l ih =>
        intro x h
        simp only [withIdx, List.mem_cons] at h
        rcases h with rfl | h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih _ x h)
    exact key 0 _ ib hib
  have h1 := chunks_size _ _ _ hmem
  have h2 : pageSize cfg (some p) ≤ v := by
    unfold pageSize
    simp only [Option.bind_some, hv, hv0, ↓reduceIte]
    exact Nat.min_le_right _ _
  exact Nat.le_trans h1 h2

/-- 6.2.7 for the reference server with an unchanged state: the pages combine to the state. -/
theorem serve_combined {α} (cfg : ServerConfig α) (p : Option Prefer) :
    (cfg.paged p).combined = cfg.state := by
  have key : ∀ (i : Nat) (l : List (List α)),
      ((withIdx i l).map (fun ib => (cfg.pageUri ib.1, ib.2))).flatMap Prod.snd = l.flatten := by
    intro i l
    induction l generalizing i with
    | nil => rfl
    | cons b l ih => simp only [withIdx, List.map_cons, List.flatMap_cons, ih, List.flatten_cons]
  simp only [PagedResource.combined, ServerConfig.paged, key]
  exact chunks_flatten _ (pageSize_pos cfg p) _

/-- 6.2.7, static traversal: if the state does not change during a traversal that retrieves
    every page, every item is on some page. -/
theorem serve_c627_static {α} [DecidableEq α] (cfg : ServerConfig α) (p : Option Prefer) :
    c627 ((cfg.paged p).pages.map (fun pg => (cfg.state, pg.2))) := by
  intro x hx hne
  have hx' : x ∈ cfg.state := by
    obtain ⟨st, hst⟩ := List.exists_mem_of_ne_nil _ hne
    have h1 := hx st hst
    obtain ⟨pg, _, rfl⟩ := List.mem_map.1 hst
    exact h1
  rw [← serve_combined cfg p] at hx'
  obtain ⟨pg, hpg, hxp⟩ := List.mem_flatMap.1 hx'
  exact ⟨(cfg.state, pg.2), List.mem_map.2 ⟨pg, hpg, rfl⟩, hxp⟩

end Owl2Verify.SemWeb.Full.RdfMisc.Paging
