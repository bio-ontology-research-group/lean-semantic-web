import Owl2Verify.SemWeb.Full.TreeLdes.Search
import Owl2Verify.SemWeb.Full.TreeLdes.Tree
/-!
  Owl2Verify.SemWeb.Full.TreeLdes.Tpf

  Triple Pattern Fragments (Hydra W3C Community Group, unofficial draft, served at
  https://linkeddatafragments.org/specification/triple-pattern-fragments/, last modified
  6 March 2026): the document type (selector, data, metadata, hypermedia controls, paging,
  graphs of a multi-graph serialization), servers, and the HTTP example; a reference server
  proved to satisfy the fragment conditions; the document's examples.
-/

namespace Owl2Verify.SemWeb.Full.TreeLdes.Tpf
open Owl2Verify.SemWeb.Full.TreeLdes
open Owl2Verify.SemWeb.Full.TreeLdes.Search

abbrev Triple := Term × Term × Term

/-! ## Definition: triple pattern selectors -/

/-- A selector component: a variable or a constant term. -/
inductive PTerm where
  | var (name : String)
  | const (t : Term)
  deriving DecidableEq, Repr

/-- "a triple pattern selector consists of three components subject, predicate, and object". -/
structure Selector where
  s : PTerm
  p : PTerm
  o : PTerm
  deriving DecidableEq, Repr

/-- "The subject MUST either be a variable or an IRI; the predicate MUST either be a variable or
an IRI; the object MUST either be a variable, an IRI, or a literal. These components MUST NOT be
blank nodes." -/
def Selector.wf (x : Selector) : Bool :=
  let varOrIri : PTerm → Bool | .var _ => true | .const t => t.isIri
  varOrIri x.s && varOrIri x.p &&
    (match x.o with | .var _ => true | .const t => !t.isBnode)

/-- Component match.  Variables match anything; a repeated variable is not required to bind the
same term (the document leaves `{ ?s ?p ?s }` open, Observation 16). -/
def PTerm.matches : PTerm → Term → Bool
  | .var _, _ => true
  | .const c, t => c == t

def Selector.matches (x : Selector) (t : Triple) : Bool :=
  x.s.matches t.1 && x.p.matches t.2.1 && x.o.matches t.2.2

/-- "all triples of the dataset that match a given triple pattern". -/
def matching (D : List Triple) (x : Selector) : List Triple := D.filter x.matches

/-! ## Definition: the fragment document type -/

/-- A Triple Pattern Fragment (or a page of one): its IRI, the dataset IRI, the selector, and
its data, metadata and control triples. -/
structure Fragment where
  iri : String
  dataset : String
  sel : Selector
  data : List Triple
  metadata : List Triple
  controls : List Triple
  deriving Repr

/-- data: "A Triple Pattern Fragment MUST contain all triples of the dataset that match a given
triple pattern" and "MAY additionally contain other triples of the dataset" (so every data
triple is from the dataset). -/
def DataOk (D : List Triple) (f : Fragment) : Prop :=
  (∀ t ∈ matching D f.sel, t ∈ f.data) ∧ (∀ t ∈ f.data, t ∈ D)

/-- Data: "Data triples MUST NOT contain blank nodes". -/
def noBnode (t : Triple) : Bool := !t.1.isBnode && !t.2.1.isBnode && !t.2.2.isBnode

def DataNoBnodes (f : Fragment) : Prop := ∀ t ∈ f.data, noBnode t = true

/-- "A Triple Pattern Fragment is considered empty if it does not contain any data triples". -/
def Fragment.empty (f : Fragment) : Bool := f.data.isEmpty

/-- Metadata: the estimate, the integer object of `<fragment> void:triples ?n`. -/
def estimate (f : Fragment) : Option Int :=
  (f.metadata.filterMap fun (s, p, o) =>
    if s = .iri f.iri ∧ p = voidT "triples" then Tree.intOf o else none).head?

/-- Metadata: "MUST contain a triple with a void:triples predicate that expresses the estimated
total number"; "The estimate MUST be a non-negative, finite, integer number"; "If no triples
match the selector, the estimate MUST be zero"; "If one or more triples match the selector, the
estimate MUST NOT be zero." -/
def EstimateOk (D : List Triple) (f : Fragment) : Prop :=
  ∃ n, estimate f = some n ∧ 0 ≤ n ∧ (matching D f.sel = [] → n = 0) ∧
    (matching D f.sel ≠ [] → n ≠ 0)

/-- Metadata SHOULDs: "If the number of matching triples is smaller than the number of items per
page, the estimate SHOULD be exactly the number of matching triples." ("as close as possible" is
not formalised.) -/
def EstimateExactSmall (D : List Triple) (pageSize : Nat) (f : Fragment) : Prop :=
  (matching D f.sel).length < pageSize → estimate f = some (matching D f.sel).length

/-- Data: "These triples SHOULD be ordered in some consistent way, such that Triple Pattern
Fragments can be paged consistently."  `lt` is the ordering the server fixes for all fragments of
the dataset (a strict total order on triples); the data of a fragment is listed in that order, so
every fragment and every page of it follows the same sequence. -/
def StrictTotalOn (lt : Triple → Triple → Prop) : Prop :=
  (∀ a, ¬ lt a a) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧ (∀ a b, a ≠ b → lt a b ∨ lt b a)

def DataConsistentOrder (lt : Triple → Triple → Prop) (f : Fragment) : Prop :=
  List.Pairwise lt f.data

/-- Metadata: "it is RECOMMENDED to add a triple with the same subject and object and the
hydra:totalItems predicate". -/
def HasTotalItems (f : Fragment) : Prop :=
  ∀ n, estimate f = some n → (.iri f.iri, hydra "totalItems", intLit n) ∈ f.metadata

/-! ## Hypermedia controls -/

/-- A control read from the triples: the template and the variable names mapped to
`rdf:subject`, `rdf:predicate`, `rdf:object`. -/
structure Control where
  template : String
  sVar : String
  pVar : String
  oVar : String
  deriving DecidableEq, Repr

def objsT (ts : List Triple) (s p : Term) : List Term :=
  ts.filterMap fun (a, b, c) => if a = s ∧ b = p then some c else none

/-- Read the control "expressed as a form in the Hydra Core Vocabulary" with the structure of
the document's snippet: the dataset has `hydra:search` to a node with a `hydra:template` and
three `hydra:mapping`s.  "the form MUST be attached to the dataset". -/
def readControl (ts : List Triple) (dataset : String) : Option Control :=
  match objsT ts (.iri dataset) (hydra "search") with
  | [f] =>
    match (objsT ts f (hydra "template")).filterMap litStr? with
    | [t] =>
      let ms := objsT ts f (hydra "mapping")
      let varFor (prop : Term) : Option String :=
        (ms.filterMap fun m =>
          if objsT ts m (hydra "property") = [prop] then
            ((objsT ts m (hydra "variable")).filterMap litStr?).head?
          else none).head?
      match varFor (rdf "subject"), varFor (rdf "predicate"), varFor (rdf "object") with
      | some a, some b, some c => some ⟨t, a, b, c⟩
      | _, _, _ => none
    | _ => none
  | _ => none

/-- Controls: the form is present and "the fragment MUST explicitly be listed as a subset of the
dataset". -/
def ControlsOk (f : Fragment) : Prop :=
  (readControl f.controls f.dataset).isSome ∧
    (.iri f.dataset, voidT "subset", .iri f.iri) ∈ f.controls

/-- "how to convert IRIs, literals, and variables to strings for use as subject, predicate, and
object parameter values. The interface MUST at least support the following options": constant
IRI (its text), text literal (`"text"`), literal with language (`"text"@lang`, lower case),
literal with type (`"text"^^IRI`), variable (the empty string or `?` and word characters; a
variable is written `?name`). -/
def encodeParam : PTerm → String
  | .var n => if n = "" then "" else "?" ++ n
  | .const (.iri i) => i
  | .const (.lit lex dt lang) =>
    match lang with
    | some l => "\"" ++ lex ++ "\"@" ++ String.ofList (l.toList.map Char.toLower)
    | none => if dt = xsd "string" then "\"" ++ lex ++ "\"" else "\"" ++ lex ++ "\"^^" ++ dt
  | .const (.bnode b) => "_:" ++ b

/-- Word characters (`\w`: letters, digits, underscore; ASCII reading). -/
def isWord (c : Char) : Bool := c.isAlphanum || c = '_'

/-- Split `"text"rest` at the LAST double quote. -/
def splitLastQuote (l : List Char) : Option (List Char × List Char) :=
  let r := l.reverse
  let rec go : List Char → List Char → Option (List Char × List Char)
    | [], _ => none
    | '"' :: before, after => some (before.reverse, after)
    | c :: cs, after => go cs (c :: after)
  go r []

/-- Decode a parameter string (the inverse of `encodeParam` on well-formed inputs). -/
def decodeParam (s : String) : Option PTerm :=
  match s.toList with
  | [] => some (.var "")
  | '?' :: w => if w ≠ [] ∧ w.all isWord then some (.var (String.ofList w)) else none
  | '"' :: rest =>
    match splitLastQuote rest with
    | some (lex, []) => some (.const (strLit (String.ofList lex)))
    | some (lex, '@' :: lang) => some (.const (.lit (String.ofList lex) (rdfNs ++ "langString")
        (some (String.ofList lang))))
    | some (lex, '^' :: '^' :: dt) => some (.const (.lit (String.ofList lex) (String.ofList dt) none))
    | _ => none
  | _ => some (.const (.iri s))

/-- The IRI the control generates for a selector: fill the template with the encoded components
(variables are left out of the expansion). -/
def controlIri (enc : String → String) (c : Control) (x : Selector) : String :=
  let val (v : String) (t : PTerm) : List (String × String) :=
    match t with | .var _ => [] | .const _ => [(v, encodeParam t)]
  expand enc (val c.sVar x.s ++ val c.pVar x.p ++ val c.oVar x.o) c.template

/-- "This control MUST act as a function that accepts three parameters subject, predicate, and
object ... It MUST then map these parameters to the IRI of the dataset's Triple Pattern Fragment
whose selector has the given parameter values."  `iriOf` is the server's IRI assignment. -/
def ControlCorrect (enc : String → String) (iriOf : Selector → String) (f : Fragment) : Prop :=
  ∃ c, readControl f.controls f.dataset = some c ∧ ∀ x, x.wf = true → controlIri enc c x = iriOf x

/-- Clients: "clients MUST interpret the hypermedia control in each Triple Pattern Fragment in
order to retrieve another fragment. Clients MUST NOT attempt to deconstruct IRIs of fragments".
A client is a function choosing the next IRI from the fragment it holds and the selector it
wants; it conforms when that IRI is the one the fragment's control generates. -/
def ClientUsesControls (enc : String → String) (next : Fragment → Selector → Option String) : Prop :=
  ∀ f x, next f x = (readControl f.controls f.dataset).map fun c => controlIri enc c x

/-! ## Serialization to graphs -/

/-- "For RDF syntaxes without multiple graph support ..., the data, metadata, and controls MUST
necessarily be serialized to the same graph. For RDF syntaxes with multiple graph support ...,
the data MUST be serialized to the default graph and the metadata and controls MUST be
serialized to one or multiple non-default graphs."  `graphOf` says where each part went. -/
structure Serialization where
  multiGraph : Bool
  dataG : List (Option Term)
  metaG : List (Option Term)
  controlG : List (Option Term)

def SerializationOk (z : Serialization) : Prop :=
  if z.multiGraph then
    (∀ g ∈ z.dataG, g = none) ∧ (∀ g ∈ z.metaG, g ≠ none) ∧ (∀ g ∈ z.controlG, g ≠ none)
  else ∀ g ∈ z.dataG ++ z.metaG ++ z.controlG, g = none

/-- "This non-default graph SHOULD be explicitly related to the Triple Pattern Fragment (for
instance, using the foaf:primaryTopic predicate)". -/
def primaryTopic : Term := .iri "http://xmlns.com/foaf/0.1/primaryTopic"

def GraphRelated (d : Dataset) (fragIri : String) (g : Term) : Prop :=
  ⟨g, primaryTopic, .iri fragIri, some g⟩ ∈ d ∨ ⟨g, primaryTopic, .iri fragIri, none⟩ ∈ d

/-- The whole document type for a fragment (the MUST clauses of Definition, Data, Metadata and
Hypermedia controls). -/
def IsTPF (D : List Triple) (enc : String → String) (iriOf : Selector → String) (f : Fragment) :
    Prop :=
  f.sel.wf = true ∧ DataOk D f ∧ DataNoBnodes f ∧ EstimateOk D f ∧ ControlsOk f ∧
    ControlCorrect enc iriOf f

/-! ## Paging -/

/-- A page: a fragment record for the page (its IRI, data, metadata, controls) plus the IRI of
the fragment it belongs to. -/
structure Page where
  frag : String
  body : Fragment
  deriving Repr

/-- Paging, per page: "The page MUST contain a subset of data of the corresponding Triple Pattern
Fragment" (and MAY other dataset triples); "The page MUST be linked to its corresponding Triple
Pattern Fragment using hydra:view"; "it MUST contain a triple with a void:triples predicate"
(subject: the fragment, Observation 17); "it MUST contain those controls that allow retrieval of
any Triple Pattern Fragment of the dataset". -/
def PageOk (D : List Triple) (enc : String → String) (iriOf : Selector → String) (p : Page) : Prop :=
  (∀ t ∈ p.body.data, t ∈ D) ∧
  (.iri p.frag, hydra "view", .iri p.body.iri) ∈ p.body.metadata ∧
  (∃ n, (p.body.metadata.filterMap fun (s, pr, o) =>
      if s = .iri p.frag ∧ pr = voidT "triples" then Tree.intOf o else none).head? = some n ∧
    0 ≤ n ∧ (matching D p.body.sel = [] → n = 0) ∧ (matching D p.body.sel ≠ [] → n ≠ 0)) ∧
  ControlCorrect enc iriOf p.body

/-- Paging, between consecutive pages: "If a previous page directly precedes the page, this page
MUST link to it using hydra:previous" and "If a next page directly follows the page, this page
MUST link to it using hydra:next". -/
def LinksOk : List Page → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
    (.iri a.body.iri, hydra "next", .iri b.body.iri) ∈ a.body.controls ∧
    (.iri b.body.iri, hydra "previous", .iri a.body.iri) ∈ b.body.controls ∧ LinksOk (b :: rest)

/-- "The previous page SHOULD NOT be empty"; "The next page SHOULD NOT be empty". -/
def NoEmptyNeighbours (ps : List Page) : Prop :=
  ps.length ≥ 2 → ∀ p ∈ ps, p.body.data ≠ []

/-- "The data of a fragment SHOULD be distributed over pages of a given page size n by dividing an
ordered list of matching triples in chunks of size n." -/
def chunk {α} (n : Nat) (l : List α) : List (List α) :=
  go (l.length + 1) l
where
  go : Nat → List α → List (List α)
    | 0, _ => []
    | _ + 1, [] => []
    | k + 1, xs => xs.take n :: go k (xs.drop n)

theorem chunk_go_flatten {α} (n : Nat) (hn : 0 < n) :
    ∀ k (xs : List α), xs.length < k → (chunk.go n k xs).flatten = xs
  | 0, _, h => by simp at h
  | k + 1, [], _ => by simp [chunk.go]
  | k + 1, x :: xs, h => by
    simp only [chunk.go, List.flatten_cons]
    rw [chunk_go_flatten n hn k _ (by simp at h ⊢; omega)]
    exact List.take_append_drop n (x :: xs)

/-- Chunking loses and duplicates nothing ("Each data triple SHOULD only occur on one page"). -/
theorem chunk_flatten {α} (n : Nat) (hn : 0 < n) (l : List α) : (chunk n l).flatten = l :=
  chunk_go_flatten n hn _ l (Nat.lt_succ_self _)

/-! ## Triple Pattern Fragments servers -/

/-- A server for one dataset: its IRI assignment, the fragment it serves for each selector, the
representations (media types) available at each IRI, and which media types are RDF-based. -/
structure Server where
  dataset : String
  iriOf : Selector → String
  serve : Selector → Fragment
  reps : String → List String
  isRdf : String → Bool

/-- Servers: "it MUST offer access to all possible Triple Pattern Fragments of that dataset";
"at least one of which MUST be RDF-based"; "MUST be accessible through a canonical IRI"
(`iriOf`, and the served fragment carries it); "if a Triple Pattern Fragment is available in a
certain representation, then all of the Triple Pattern Fragments MUST be available in that
representation".  "A Triple Pattern Fragment of a dataset is fully determined by its triple
pattern selector" is built in (`serve` is a function of the selector). -/
def ServerOk (D : List Triple) (enc : String → String) (S : Server) : Prop :=
  (∀ x, x.wf = true → IsTPF D enc S.iriOf (S.serve x) ∧ (S.serve x).iri = S.iriOf x ∧
    (S.serve x).sel = x ∧ (S.reps (S.iriOf x)).any S.isRdf = true) ∧
  (∀ x y r, x.wf = true → y.wf = true → r ∈ S.reps (S.iriOf x) → r ∈ S.reps (S.iriOf y))

/-- HTTP-based implementation (an example in the document): "Triple Pattern Fragments servers
should emit the following header and value on all HTTP responses ...: Access-Control-Allow-
Origin: *". -/
def CorsOk (headers : List (String × String)) : Prop :=
  ("access-control-allow-origin", "*") ∈ headers

/-! ## A reference server -/

/-- The reference fragment: all matches as data (blank nodes must already be skolemized in
`D`), the exact count as estimate (plus `hydra:totalItems`), and the control of the document's
snippet with variables `s`, `p`, `o`. -/
def refFragment (enc : String → String) (D : List Triple) (dataset tmpl : String)
    (x : Selector) : Fragment :=
  let c : Control := ⟨tmpl, "s", "p", "o"⟩
  let iri := controlIri enc c x
  let n : Int := (matching D x).length
  { iri, dataset, sel := x, data := matching D x
    metadata := [(.iri iri, voidT "triples", intLit n), (.iri iri, hydra "totalItems", intLit n)]
    controls :=
      [ (.iri dataset, voidT "subset", .iri iri),
        (.iri dataset, hydra "search", .bnode "form"),
        (.bnode "form", hydra "template", strLit tmpl),
        (.bnode "form", hydra "mapping", .bnode "ms"),
        (.bnode "form", hydra "mapping", .bnode "mp"),
        (.bnode "form", hydra "mapping", .bnode "mo"),
        (.bnode "ms", hydra "variable", strLit "s"), (.bnode "ms", hydra "property", rdf "subject"),
        (.bnode "mp", hydra "variable", strLit "p"), (.bnode "mp", hydra "property", rdf "predicate"),
        (.bnode "mo", hydra "variable", strLit "o"), (.bnode "mo", hydra "property", rdf "object") ] }

theorem refFragment_data (enc : String → String) (D : List Triple) (ds t : String) (x : Selector) :
    DataOk D (refFragment enc D ds t x) := by
  refine ⟨fun t h => h, fun t h => ?_⟩
  simp only [refFragment, matching, List.mem_filter] at h
  exact h.1

theorem refFragment_noBnodes (enc : String → String) (D : List Triple) (ds t : String) (x : Selector)
    (hD : ∀ t ∈ D, noBnode t = true) : DataNoBnodes (refFragment enc D ds t x) := by
  intro t h
  simp only [refFragment, matching, List.mem_filter] at h
  exact hD t h.1

/-- The reference estimate meets the metadata MUSTs.  The hypothesis says that reading back the
integer literal written for the count gives the count (checked by evaluation in the examples;
a general proof about decimal printing and parsing is not attempted). -/
theorem refFragment_estimate (enc : String → String) (D : List Triple) (ds t : String) (x : Selector)
    (hround : Tree.intOf (intLit ((matching D x).length : Int)) = some ((matching D x).length : Int)) :
    EstimateOk D (refFragment enc D ds t x) := by
  refine ⟨(matching D x).length, ?_, by omega, ?_, ?_⟩
  · simp only [estimate, refFragment, List.filterMap_cons, ite_true, and_self, hround]
    rfl
  · intro h
    have hs : (refFragment enc D ds t x).sel = x := rfl
    rw [hs] at h; rw [h]; rfl
  · intro h hz
    have hs : (refFragment enc D ds t x).sel = x := rfl
    rw [hs] at h
    exact h (List.eq_nil_of_length_eq_zero (by omega))

/-- If the reference controls are read back as the control of the snippet (checked by
evaluation in the examples), the control is correct for the IRI assignment it defines. -/
theorem refFragment_control (enc : String → String) (D : List Triple) (ds t : String) (x : Selector)
    (h : readControl (refFragment enc D ds t x).controls ds = some ⟨t, "s", "p", "o"⟩) :
    ControlCorrect enc (controlIri enc ⟨t, "s", "p", "o"⟩) (refFragment enc D ds t x) :=
  ⟨_, h, fun _ _ => rfl⟩

end Owl2Verify.SemWeb.Full.TreeLdes.Tpf
