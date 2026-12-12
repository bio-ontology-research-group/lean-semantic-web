import Owl2Verify.SemWeb.Full.TreeLdes.Core
/-!
  Owl2Verify.SemWeb.Full.TreeLdes.Tree

  The TREE hypermedia specification (W3C TREE Community Group, Draft Community Group Report,
  20 June 2025), sections 1 to 6: definitions, initialization, member extraction, traversal,
  relation semantics and pruning.  Search forms and the vocabulary are in `TreeLdes.Search`.
-/

namespace Owl2Verify.SemWeb.Full.TreeLdes.Tree
open Owl2Verify.SemWeb.Full.TreeLdes

/-! ## 2 Definitions -/

/-- 2: "A tree:Member is a set of (at least one) quad(s) defined by the member extraction
algorithm". -/
def IsMember (qs : List Quad) : Prop := qs ≠ []

/-- 2: "A tree:Collection is a set of zero or more tree:Members." Members are named by their
focus nodes (the objects of `tree:member`). -/
structure Collection where
  iri : Term
  members : List Term
  deriving Repr

/-- 6, 8.1.3: the relation types (subclasses of `tree:Relation`) named in the document. -/
inductive RelKind where
  | prefix | substring | suffix
  | gt | gte | lt | lte | eq | ne
  | geoContains
  deriving DecidableEq, Repr

/-- 8.1.3: IRI of each relation type. -/
def RelKind.iri : RelKind → Term
  | .prefix => tree "PrefixRelation"
  | .substring => tree "SubstringRelation"
  | .suffix => tree "SuffixRelation"
  | .gt => tree "GreaterThanRelation"
  | .gte => tree "GreaterThanOrEqualToRelation"
  | .lt => tree "LessThanRelation"
  | .lte => tree "LessThanOrEqualToRelation"
  | .eq => tree "EqualToRelation"
  | .ne => tree "NotEqualToRelation"
  | .geoContains => tree "GeospatiallyContainsRelation"

def RelKind.all : List RelKind :=
  [.prefix, .substring, .suffix, .gt, .gte, .lt, .lte, .eq, .ne, .geoContains]

/-- Recognise a relation type IRI (6: "Operator: The type of relation, identified by its
rdf:type"). -/
def RelKind.ofTerm (t : Term) : Option RelKind := RelKind.all.find? (·.iri = t)

/-- 1, 2, 5, 8.2.1–8.2.5: a `tree:Relation` as read from a page: its node, its types, its
`tree:node` targets, `tree:path` (the RDF node and, if readable, the parsed SHACL path),
`tree:value` objects and `tree:remainingItems`. -/
structure Rel where
  id : Term
  types : List Term
  nodes : List String
  pathNode : Option Term
  path : Option Path
  values : List Term
  remaining : Option Int
  deriving Repr

/-- The single recognised kind of a relation, if exactly one of its types is a known kind. -/
def Rel.kind (r : Rel) : Option RelKind :=
  match r.types.filterMap RelKind.ofTerm with
  | [k] => some k
  | _ => none

/-- Integer value of an `xsd:integer` literal. -/
def intOf : Term → Option Int
  | .lit s dt _ => if dt = xsd "integer" then parseInt s else none
  | _ => none

/-- Read the description of relation `R` from a page dataset (5, 8.2). -/
def readRel (d : Dataset) (R : Term) : Rel :=
  let pn := (objs d R (tree "path")).head?
  { id := R
    types := objs d R rdfType
    nodes := dedup ((objs d R (tree "node")).filterMap Term.iriStr?)
    pathNode := pn
    path := pn.bind (readPath d (d.length + 1))
    values := objs d R (tree "value")
    remaining := ((objs d R (tree "remainingItems")).filterMap intOf).head? }

/-- 5: "a client MUST extract all (zero or more) tree:Relation descriptions from the page. This
can be done by searching for `<> tree:relation ?R` triples." -/
def relationsOf (r : Response) : List Rel :=
  (dedup (objs r.data (.iri r.finalIri) (tree "relation"))).map (readRel r.data)

/-- 2: an abstract search tree: node IRIs, a root, the members materialized at each node and
the relations on each node's page.  ("A search tree is the–in this document–implicit concept of
a set of interlinked tree:Nodes publishing a tree:Collection.") -/
structure SearchTree where
  root : String
  nodes : List String
  membersAt : String → List Term
  relsAt : String → List Rel

/-- Nodes linked from `a` by at least one relation. -/
def SearchTree.children (T : SearchTree) (a : String) : List String :=
  dedup ((T.relsAt a).flatMap (·.nodes))

/-- Nodes reachable from `a` (including `a`); fuel `nodes.length + 1` (modelling note in
`closureN`). -/
def SearchTree.reach (T : SearchTree) (a : String) : List String :=
  closureN T.children (T.nodes.length + 1) [a]

/-- The other nodes of the tree that link into `n`. -/
def SearchTree.parents (T : SearchTree) (n : String) : List String :=
  dedup (T.nodes.filter fun a => a ≠ n ∧ n ∈ T.children a)

/-- 2: "A tree:Node is part of a search tree, and apart from the root node, it has exactly one
other tree:Node of the search tree linking into it through one or more relations." -/
def SearchTree.OneParent (T : SearchTree) : Prop :=
  ∀ n ∈ T.nodes, n ≠ T.root → (T.parents n).length = 1

/-- 2: "In a tree:Node, both the set of tree:Relations as the subset of members MAY be empty.
The same member MAY be contained in multiple nodes."  (No constraint; recorded as `True`.) -/
def SearchTree.NodeContentPermissions (_T : SearchTree) : Prop := True

/-- Members reachable from node `a`. -/
def SearchTree.subtreeMembers (T : SearchTree) (a : String) : List Term :=
  (T.reach a).flatMap T.membersAt

/-- 2: "A tree:Node is a dereferenceable resource containing tree:Relations and a subset of (⊆)
members of the collection." -/
def SearchTree.NodesSubset (T : SearchTree) (C : Collection) : Prop :=
  ∀ n ∈ T.nodes, ∀ m ∈ T.membersAt n, m ∈ C.members

/-- 2: "In one tree, completeness MUST be guaranteed, unless indicated otherwise (as is possible
in LDES using a retention policy)." Completeness: every member is reachable from the root. -/
def SearchTree.Complete (T : SearchTree) (C : Collection) : Prop :=
  ∀ m ∈ C.members, m ∈ T.subtreeMembers T.root

/-- 2: a well-formed search tree for a collection (`exempt` = completeness indicated as not
guaranteed, e.g. an LDES retention policy). -/
def SearchTree.WF (T : SearchTree) (C : Collection) (exempt : Bool) : Prop :=
  T.root ∈ T.nodes ∧ T.OneParent ∧ T.NodesSubset C ∧ (exempt = false → T.Complete C)

/-! ## 1 Overview: collection-level properties -/

/-- 1: "tree:shape indicates the [SHACL] shape (exactly one) to which each member in the
collection adheres". -/
def shapeExactlyOne (d : Dataset) (c : Term) : Bool := (dedup (objs d c (tree "shape"))).length = 1

/-- 1: "tree:viewDescription points to an entity with a reusable piece of information relevant
to the full search tree. Multiple descriptions MUST be combined." Combination read as the union
of the descriptions' triples (subject replaced by nothing: the triples are kept as they are). -/
def combinedViewDescription (d : Dataset) (node : Term) : List Quad :=
  let ds := dedup (objs d node (tree "viewDescription"))
  d.filter fun q => q.s ∈ ds

/-! ## 3 Initialization -/

/-- Outcome of initialization: the collection IRI, the root node IRI and the root page. -/
structure InitResult where
  collection : Term
  root : String
  page : Response

inductive InitError where
  | noEntryPoint
  | rootNotIri
  | outOfFuel
  deriving DecidableEq, Repr

/-- 3: "A TREE-based client MUST be initiated either by using the IRI of the tree:Collection, or
by using a URL that is the IRI of the root tree:Node or will redirect to it. The client MUST
start by dereferencing the IRI":
1. "If exactly one `<collectionIRI> tree:view ?o` triple pattern can be matched, its object
   identifies the root tree:Node. If the current page IRI is not equal to that node's IRI, the
   client MUST dereference the IRI of the root node and restart the initialization process from
   there."
2. "the final IRI after all HTTP redirects MUST correspond to the object of a tree:view triple
   linking it to a tree:Collection."
Choices (Observation 2): `<collectionIRI>` is the start IRI; in step 2 the first collection is
taken when several link to the page.  Fuel bounds restarts (one suffices on a consistent
server). -/
def initTree (deref : Deref) : Nat → String → Except InitError InitResult
  | 0, _ => .error .outOfFuel
  | n + 1, start =>
    let r := deref start
    match dedup (objs r.data (.iri start) (tree "view")) with
    | [o] =>
      match o with
      | .iri oi => if oi = r.finalIri then .ok ⟨.iri start, oi, r⟩ else initTree deref n oi
      | _ => .error .rootNotIri
    | _ =>
      match dedup (subjs r.data (tree "view") (.iri r.finalIri)) with
      | c :: _ => .ok ⟨c, r.finalIri, r⟩
      | [] => .error .noEntryPoint

/-- 3: a successful initialization ends on a page whose final IRI is the object of a
`tree:view` triple of the returned collection (step 2's requirement, or step 1's equality). -/
theorem initTree_view (deref : Deref) :
    ∀ (n : Nat) (s : String) (res : InitResult), initTree deref n s = .ok res →
      res.root = res.page.finalIri := by
  intro n
  induction n with
  | zero => intro s res h; simp [initTree] at h
  | succ n ih =>
    intro s res h
    simp only [initTree] at h
    split at h
    · split at h
      · split at h
        · cases h; simp_all
        · exact ih _ _ h
      · cases h
    · split at h
      · cases h; rfl
      · cases h

/-! ## 4 The member extraction algorithm -/

/-- Parameters of member extraction that TREE delegates: the shape topology part ("The full
algorithm is specified in the shape topologies report") and the exclusion by a closed shape
(case 3). -/
structure ExtractEnv where
  /-- Extra quads a `tree:shape` makes part of the member (4 item 3, item 2 second bullet). -/
  shapeExtra : Dataset → Term → List Quad
  /-- Quads a closed shape excludes from the default CBD part (4 item 1, "except ..."). -/
  shapeExcludes : Quad → Bool

/-- 4 items 1 and 4, one round: the quads with subject in `f` in the default graph ([CBD]) and
all quads in a named graph named by an element of `f`. -/
def roundQuads (d : Dataset) (f : List Term) : List Quad :=
  d.filter fun q => (q.g = none ∧ q.s ∈ f) ∨ (∃ x ∈ f, q.g = some x)

/-- Repeat on blank-node objects not yet visited ("and recursively the quads of their blank
nodes").  Fuel: `d.length + 1` rounds suffice (each productive round visits a new blank node
that occurs in `d`). -/
def cbdFuel (d : Dataset) : Nat → List Term → List Term → List Quad
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, vis, f =>
    let qs := roundQuads d f
    let vis' := vis ++ f
    let nb := dedup (qs.filterMap fun q => if q.o.isBnode ∧ q.o ∉ vis' then some q.o else none)
    qs ++ cbdFuel d n vis' nb

/-- 4 items 1 and 4: the in-band quads of the member with focus node `m`. -/
def inBandQuads (E : ExtractEnv) (d : Dataset) (m : Term) : List Quad :=
  dedup ((cbdFuel d (d.length + 1) [] [m]).filter (fun q => !E.shapeExcludes q) ++ E.shapeExtra d m)

/-- 4 item 2: "when no quads of a member have been found, the member will be dereferenced.
This allows to publish the member on a separate page." -/
def extractMember (E : ExtractEnv) (deref : Deref) (d : Dataset) (m : Term) : List Quad :=
  match inBandQuads E d m with
  | [] =>
    match m with
    | .iri u => inBandQuads E (deref u).data m
    | _ => []
  | qs => qs

/-- `tree:member` focus nodes of collection `c` on a page. -/
def memberFocus (d : Dataset) (c : Term) : List Term := dedup (objs d c (tree "member"))

/-- Every quad returned by in-band extraction comes from the page or from the shape part. -/
theorem roundQuads_sub (d : Dataset) (f : List Term) : ∀ q ∈ roundQuads d f, q ∈ d := by
  intro q h; simp only [roundQuads, List.mem_filter] at h; exact h.1

theorem cbdFuel_sub (d : Dataset) : ∀ n vis f, ∀ q ∈ cbdFuel d n vis f, q ∈ d := by
  intro n
  induction n with
  | zero => intro _ _ q h; simp [cbdFuel] at h
  | succ n ih =>
    intro vis f q h
    cases f with
    | nil => simp [cbdFuel] at h
    | cons x xs =>
      simp only [cbdFuel, List.mem_append] at h
      cases h with
      | inl h => exact roundQuads_sub d _ q h
      | inr h => exact ih _ _ q h

/-! ## 5 Traversing the search tree -/

/-- 5: the traversal.  For each page: extract the relations; group them by target node (6:
"The client MUST combine all relations to the same tree:Node using a logical AND", so `prune`
sees all relations to that node); follow every target not pruned ("A client MUST follow the
object of the relation's ?R tree:node ?object triple, unless the client is able to prune the
branch"); keep a list of visited pages ("a client SHOULD detect faulty search trees by keeping
a list of already visited pages").  Redirect following is inside `deref` ("the client MUST
follow redirects").  Returns the requested IRIs with their responses.  Fuel bounds the number
of pages. -/
def traverse (deref : Deref) (prune : String → List Rel → Bool) :
    Nat → List String → List String → List (String × Response)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, vis, u :: q =>
    if u ∈ vis then traverse deref prune n vis q
    else
      let r := deref u
      let rels := relationsOf r
      let targets := dedup (rels.flatMap (·.nodes))
      let follow := targets.filter fun t => !prune t (rels.filter fun x => t ∈ x.nodes)
      (u, r) :: traverse deref prune n (u :: vis) (q ++ follow)

/-- Requested IRIs of a traversal are never in the visited list given at the start. -/
theorem traverse_fresh (deref : Deref) (prune : String → List Rel → Bool) :
    ∀ n vis q, ∀ p ∈ traverse deref prune n vis q, p.1 ∉ vis := by
  intro n
  induction n with
  | zero => intro _ _ p h; simp [traverse] at h
  | succ n ih =>
    intro vis q p h
    cases q with
    | nil => simp [traverse] at h
    | cons u q =>
      simp only [traverse] at h
      split at h
      · exact ih _ _ p h
      · rename_i hu
        cases h with
        | head => exact hu
        | tail _ h =>
          have := ih _ _ p h
          intro hv; exact this (List.mem_cons_of_mem _ hv)

/-- 5 (SHOULD keep a list of visited pages): no page IRI is requested twice. -/
theorem traverse_nodup (deref : Deref) (prune : String → List Rel → Bool) :
    ∀ n vis q, ((traverse deref prune n vis q).map Prod.fst).Nodup := by
  intro n
  induction n with
  | zero => intro _ _; simp [traverse]
  | succ n ih =>
    intro vis q
    cases q with
    | nil => simp [traverse]
    | cons u q =>
      simp only [traverse]
      split
      · exact ih _ _
      · simp only [List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, ih _ _⟩
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨p, hp, he⟩ := hm
        have := traverse_fresh deref prune n (u :: vis) _ p hp
        exact this (he ▸ List.mem_cons_self)

/-- 5: "A client MAY also extract the tree:Relation's tree:remainingItems if it exists. If it
does, it will be an integer indicating the remaining items to be found after dereferencing the
node." -/
def remainingItems (r : Rel) : Option Int := r.remaining

/-- 5, 8.2.2: the integer reading: as a condition on a search tree, the value of
`tree:remainingItems` equals the number of members reachable from the node ("Remaining number of
items of this node, the items in its children included").  Counted with duplicates removed. -/
def RemainingItemsCorrect (T : SearchTree) : Prop :=
  ∀ a ∈ T.nodes, ∀ r ∈ T.relsAt a, ∀ k, r.remaining = some k →
    ∀ n ∈ r.nodes, k = ((dedup (T.subtreeMembers n)).length : Int)

/-! ## 6 Pruning branches: relation semantics -/

/-- 6.1, 6.2, 8.1.3: the comparison machinery TREE delegates to SPARQL, Unicode, XSD and
GeoSPARQL, as parameters.  `order` is "the SPARQL Operator Mapping" with TREE's stricter rules
(`refOrder` below is a reference implementation for integers, strings, IRIs and date-times);
`norm` is Unicode canonical normalisation; `geoContains a b` is `geof:sfContains(a, b)` on WKT
strings; `geoOverlaps` is region overlap (6.2). -/
structure Cmp where
  norm : String → String
  order : Term → Term → Option Ordering
  geoContains : String → String → Bool
  geoOverlaps : String → String → Bool

/-- `STR()` of a literal or IRI (SPARQL 17.4.2.5). -/
def strOf : Term → Option String
  | .lit s _ _ => some s
  | .iri s => some s
  | .bnode _ => none

/-- Prefix test on character lists (code points). -/
def isPrefixL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a = b && isPrefixL as bs

/-- Substring test on character lists. -/
def isInfixL (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | b :: bs => isPrefixL p (b :: bs) || isInfixL p bs

/-- 8.1.3, 6.1: the comparator of each relation type, `sat C k v ref` = the member value `v`
satisfies the relation of kind `k` with reference value `ref` (the `tree:value`).
* `PrefixRelation`: STRSTARTS(v, ref); `SubstringRelation`: the text says SUBSTR, read as
  CONTAINS(v, ref) (Observation 5); `SuffixRelation`: STRENDS(v, ref); all on Unicode
  canonically normalised strings ("String comparisons MUST be performed using Unicode canonical
  equivalence").
* Ordering kinds: "MUST conform to the SPARQL Operator Mapping", via `C.order v ref`.  An
  indeterminate comparison (`none`) satisfies none of them.
* `GeospatiallyContainsRelation`: geof:sfContains(ref, v): the reference region contains the
  member's geometry (Observation 7). -/
def sat (C : Cmp) : RelKind → Term → Term → Bool
  | .prefix, v, ref => match strOf v, strOf ref with
    | some a, some b => isPrefixL (C.norm b).toList (C.norm a).toList | _, _ => false
  | .substring, v, ref => match strOf v, strOf ref with
    | some a, some b => isInfixL (C.norm b).toList (C.norm a).toList | _, _ => false
  | .suffix, v, ref => match strOf v, strOf ref with
    | some a, some b => isPrefixL (C.norm b).toList.reverse (C.norm a).toList.reverse
    | _, _ => false
  | .gt, v, ref => C.order v ref == some .gt
  | .gte, v, ref => C.order v ref == some .gt || C.order v ref == some .eq
  | .lt, v, ref => C.order v ref == some .lt
  | .lte, v, ref => C.order v ref == some .lt || C.order v ref == some .eq
  | .eq, v, ref => C.order v ref == some .eq
  | .ne, v, ref => C.order v ref == some .lt || C.order v ref == some .gt
  | .geoContains, v, ref => match strOf v, strOf ref with
    | some a, some b => C.geoContains b a | _, _ => false

/-- A date-time value for comparison: an interval `[lo, hi)` of UTC seconds. -/
structure Period where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- 6.1: "xsd:dateTime literals without a timezone comparisons MUST be performed by interpreting
the xsd:dateTime literal as a period of time, with a min inclusive bound of -14:00 and max
exclusive bound of +14:00."  Input: seconds of the literal read as UTC, and whether it has a
timezone (then the seconds are already UTC and the period is that one second).  The bounds
are read as the earliest and latest UTC instants the local time can denote, i.e. 14 hours
either side (Observation 6). -/
def toPeriod (secs : Int) (hasTz : Bool) : Period :=
  if hasTz then ⟨secs, secs + 1⟩ else ⟨secs - 50400, secs + 50400⟩

/-- Order of two periods: `gt` / `lt` only when every instant of one lies after / before every
instant of the other; `eq` only for equal one-second periods; otherwise indeterminate. -/
def comparePeriod (a b : Period) : Option Ordering :=
  if b.hi ≤ a.lo then some .gt
  else if a.hi ≤ b.lo then some .lt
  else if a = b ∧ a.hi = a.lo + 1 then some .eq
  else none

/-- Code point order on character lists ("Ordering MUST follow case-sensitive Unicode code point
order"). -/
def cmpChars : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a.val < b.val then .lt else if b.val < a.val then .gt else cmpChars as bs

/-- A reference `order` for 6.1: integers (`xsd:integer`) numerically; simple literals and
`xsd:string` by code point order after normalisation; IRIs "treated as simple literal
comparisons" (their text, code point order); `xsd:dateTime` through `dt` (a parameter reading
the lexical form as UTC seconds and a has-timezone flag) and `comparePeriod`.  Other pairs:
indeterminate. -/
def refOrder (norm : String → String) (dt : String → Option (Int × Bool)) (a b : Term) :
    Option Ordering :=
  match a, b with
  | .iri x, .iri y => some (cmpChars (norm x).toList (norm y).toList)
  | .lit x tx none, .lit y ty none =>
    if tx = xsd "integer" ∧ ty = xsd "integer" then
      match parseInt x, parseInt y with
      | some i, some j => some (compare i j)
      | _, _ => none
    else if tx = xsd "string" ∧ ty = xsd "string" then
      some (cmpChars (norm x).toList (norm y).toList)
    else if tx = xsd "dateTime" ∧ ty = xsd "dateTime" then
      match dt x, dt y with
      | some (i, zi), some (j, zj) => comparePeriod (toPeriod i zi) (toPeriod j zj)
      | _, _ => none
    else none
  | _, _ => none

/-- 6: values of a member for a relation: "The set of terms identified by the predicate
tree:path from members", evaluated on the member's quads.  `vals` abstracts this. -/
abbrev Vals := Term → Rel → List Term

/-- Path values computed from member quads with the relation's parsed SHACL path. -/
def pathVals (memberQuads : Term → List Quad) : Vals := fun m r =>
  match r.path with
  | some p => evalPathD (memberQuads m) p m
  | none => []

/-- 6, first reading: "each term of the member specified by tree:path (point 1) MUST satisfy the
comparison". -/
def HoldsEach (C : Cmp) (vals : Vals) (r : Rel) (m : Term) : Prop :=
  ∃ k, r.kind = some k ∧ ∀ v ∈ vals m r, ∀ ref ∈ r.values, sat C k v ref = true

/-- 6, second reading: "When multiple results from the path are found, they need to be
interpreted as a logical OR: at least one of these values will fulfill the comparator." -/
def HoldsSome (C : Cmp) (vals : Vals) (r : Rel) (m : Term) : Prop :=
  ∃ k, r.kind = some k ∧ ∃ v ∈ vals m r, ∀ ref ∈ r.values, sat C k v ref = true

/-- Which of the two readings of section 6 is used. -/
inductive Reading where | each | some
  deriving DecidableEq

def Holds (rd : Reading) (C : Cmp) (vals : Vals) (r : Rel) (m : Term) : Prop :=
  match rd with
  | .each => HoldsEach C vals r m
  | .some => HoldsSome C vals r m

/-- 6, as written: "for every member materialized at the resource identified by the IRI of a
tree:Node, each term ... MUST satisfy the comparison" — members on the target page only. -/
def RelationsSoundPage (rd : Reading) (C : Cmp) (vals : Vals) (T : SearchTree) : Prop :=
  ∀ a ∈ T.nodes, ∀ r ∈ T.relsAt a, ∀ n ∈ r.nodes, ∀ m ∈ T.membersAt n, Holds rd C vals r m

/-- 6, as the pruning use and the example need it ("the subtree reachable from ex:Node2 will
contain all remaining members that are both ..."): every member reachable from the target. -/
def RelationsSound (rd : Reading) (C : Cmp) (vals : Vals) (T : SearchTree) : Prop :=
  ∀ a ∈ T.nodes, ∀ r ∈ T.relsAt a, ∀ n ∈ r.nodes, ∀ m ∈ T.subtreeMembers n, Holds rd C vals r m

/-- The subtree reading implies the page reading (a node is reachable from itself). -/
theorem sound_page (rd : Reading) (C : Cmp) (vals : Vals) (T : SearchTree) :
    RelationsSound rd C vals T → RelationsSoundPage rd C vals T := by
  intro h a ha r hr n hn m hm
  apply h a ha r hr n hn m
  simp only [SearchTree.subtreeMembers, List.mem_flatMap]
  exact ⟨n, mem_closureN _ _ _ _ List.mem_cons_self, hm⟩

/-- 6: "The client MUST combine all relations to the same tree:Node using a logical AND": the
members reachable through node `n` from page `a` satisfy the conjunction. -/
def AndCombined (rd : Reading) (C : Cmp) (vals : Vals) (rels : List Rel) (m : Term) : Prop :=
  ∀ r ∈ rels, Holds rd C vals r m

theorem sound_and (rd : Reading) (C : Cmp) (vals : Vals) (T : SearchTree)
    (h : RelationsSound rd C vals T) (a : String) (ha : a ∈ T.nodes) (n : String) :
    ∀ m ∈ T.subtreeMembers n,
      AndCombined rd C vals ((T.relsAt a).filter fun r => n ∈ r.nodes) m := by
  intro m hm r hr
  rw [List.mem_filter] at hr
  exact h a ha r hr.1 n (by simpa using hr.2) m hm

/-- A relation excludes a value test `q` when no value satisfying the comparator passes `q`. -/
def Excludes (C : Cmp) (r : Rel) (q : Term → Prop) : Prop :=
  ∃ k, r.kind = some k ∧ ∃ ref ∈ r.values, ∀ v, sat C k v ref = true → ¬ q v

/-- 6, pruning under the "each term" reading: a client looking for members with SOME value
passing `q` may prune node `n` if one relation to `n` excludes `q` (logical AND). -/
theorem prune_sound_each (C : Cmp) (vals : Vals) (T : SearchTree)
    (h : RelationsSound .each C vals T) (a : String) (ha : a ∈ T.nodes) (n : String)
    (q : Term → Prop) (r : Rel) (hr : r ∈ T.relsAt a) (hn : n ∈ r.nodes)
    (hx : Excludes C r q) :
    ∀ m ∈ T.subtreeMembers n, ¬ ∃ v ∈ vals m r, q v := by
  intro m hm ⟨v, hv, hq⟩
  obtain ⟨k, hk, ref, href, hex⟩ := hx
  obtain ⟨k', hk', hall⟩ := h a ha r hr n hn m hm
  have : k' = k := by rw [hk] at hk'; exact (Option.some.inj hk').symm
  subst this
  exact hex v (hall v hv ref href) hq

/-- 6, pruning under the "logical OR" reading: only a client looking for members ALL of whose
values pass `q` may prune; for "some value" queries this reading gives no pruning guarantee
(`readings_differ` in `TreeLdes.Examples`). -/
theorem prune_sound_some (C : Cmp) (vals : Vals) (T : SearchTree)
    (h : RelationsSound .some C vals T) (a : String) (ha : a ∈ T.nodes) (n : String)
    (q : Term → Prop) (r : Rel) (hr : r ∈ T.relsAt a) (hn : n ∈ r.nodes)
    (hx : Excludes C r q) :
    ∀ m ∈ T.subtreeMembers n, ¬ ∀ v ∈ vals m r, q v := by
  intro m hm hq
  obtain ⟨k, hk, ref, href, hex⟩ := hx
  obtain ⟨k', hk', v, hv, hall⟩ := h a ha r hr n hn m hm
  have : k' = k := by rw [hk] at hk'; exact (Option.some.inj hk').symm
  subst this
  exact hex v (hall ref href) (hq v hv)

/-- 6: "A client, in case it wants to process relations that use the tree:path property, MUST
implement a matching algorithm to check whether the relation is relevant."  Reference matching:
the relation is relevant to a filter on predicate `p` when `p` occurs as a predicate path inside
the relation's path (so `(rdfs:label [sh:alternativePath rdfs:comment])` is relevant to
`rdfs:comment`, the document's example). -/
def pathMentions (p : Term) : Path → Bool
  | .pred q => q = p
  | .inv x => pathMentions p x
  | .seq a b => pathMentions p a || pathMentions p b
  | .alt a b => pathMentions p a || pathMentions p b
  | .zeroOrMore x => pathMentions p x
  | .oneOrMore x => pathMentions p x
  | .zeroOrOne x => pathMentions p x

def relevantTo (p : Term) (r : Rel) : Bool :=
  match r.path with
  | some x => pathMentions p x
  | none => false

/-- 6.2: "The client MUST consider the relation when it overlaps with the region of interest
defined by the tree:value clause": a geospatial relation whose value overlaps the region of
interest `roi` must not be pruned. -/
def MustConsiderGeo (C : Cmp) (roi : String) (r : Rel) : Bool :=
  r.kind == some .geoContains &&
    r.values.any fun v => match strOf v with | some w => C.geoOverlaps w roi | none => false

/-- A pruning decision respects 6.2. -/
def PruneRespectsGeo (C : Cmp) (roi : String) (prune : String → List Rel → Bool) : Prop :=
  ∀ n rels, (rels.any (MustConsiderGeo C roi)) = true → prune n rels = false

/-- 6.2: "When using tree:GeospatiallyContainsRelation, the tree:path MUST refer to a literal
containing a WKT string, such as geosparql:asWKT." Path values are `geo:wktLiteral` literals. -/
def wktLiteral : String := "http://www.opengis.net/ont/geosparql#wktLiteral"

def GeoPathWkt (vals : Vals) (r : Rel) (m : Term) : Prop :=
  r.kind = some .geoContains →
    ∀ v ∈ vals m r, ∃ s l, v = .lit s wktLiteral l

end Owl2Verify.SemWeb.Full.TreeLdes.Tree
