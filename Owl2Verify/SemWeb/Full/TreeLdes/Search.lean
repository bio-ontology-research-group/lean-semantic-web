import Owl2Verify.SemWeb.Full.TreeLdes.Core
/-!
  Owl2Verify.SemWeb.Full.TreeLdes.Search

  TREE hypermedia specification (Draft CG Report, 20 June 2025), section 7 (search forms, with
  the small part of RFC 6570 URI templates that the TREE and TPF examples use) and section 8
  (the vocabulary as data, together with the separately published vocabulary file, and the
  domain/range conditions as checks).
-/

namespace Owl2Verify.SemWeb.Full.TreeLdes.Search
open Owl2Verify.SemWeb.Full.TreeLdes

/-! ## RFC 6570 URI templates (subset), delegated by TREE 7 (Hydra) and TPF -/

/-- A template part: a literal string, or an expression `{op v1,...,vn}` with operator
`none` (simple string expansion, level 1) or `?` (form-style query expansion, level 3). -/
inductive TPart where
  | lit (s : List Char)
  | simple (vars : List (List Char))
  | query (vars : List (List Char))
  deriving DecidableEq, Repr

/-- Split a character list at commas. -/
def splitComma : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = ',' then [] :: splitComma cs
    else match splitComma cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

/-- Read up to the closing brace. -/
def untilClose : List Char → List Char × List Char
  | [] => ([], [])
  | '}' :: cs => ([], cs)
  | c :: cs => let r := untilClose cs; (c :: r.1, r.2)

/-- Parse a template into parts (fuel = length suffices). -/
def parseTemplateF : Nat → List Char → List Char → List TPart
  | 0, acc, _ => if acc = [] then [] else [.lit acc.reverse]
  | _ + 1, acc, [] => if acc = [] then [] else [.lit acc.reverse]
  | n + 1, acc, '{' :: cs =>
    let (body, rest) := untilClose cs
    let part := match body with
      | '?' :: vs => TPart.query (splitComma vs)
      | vs => TPart.simple (splitComma vs)
    (if acc = [] then [] else [TPart.lit acc.reverse]) ++ part :: parseTemplateF n [] rest
  | n + 1, acc, c :: cs => parseTemplateF n (c :: acc) cs

def parseTemplate (s : String) : List TPart := parseTemplateF (s.length + 1) [] s.toList

/-- Expand a template given variable values (a variable without value is omitted, RFC 6570
3.2.1) and a percent-encoding function `enc` (RFC 6570 3.2.1 "unreserved" set; a
parameter). -/
def expand (enc : String → String) (vals : List (String × String)) (t : String) : String :=
  let get (v : List Char) : Option String := vals.lookup (String.ofList v)
  let partStr : TPart → String
    | .lit s => String.ofList s
    | .simple vs => String.intercalate "," (vs.filterMap fun v => (get v).map enc)
    | .query vs =>
      let kv := vs.filterMap fun v => (get v).map fun x => String.ofList v ++ "=" ++ enc x
      if kv = [] then "" else "?" ++ String.intercalate "&" kv
  String.join ((parseTemplate t).map partStr)

/-! ## 7 Search forms (Hydra IRI templates) -/

/-- A `hydra:IriTemplateMapping`: variable name, `hydra:property`, `hydra:required`, and the
optional `tree:path` (7.2). -/
structure Mapping where
  var : String
  property : Term
  required : Bool
  path : Option Term
  deriving Repr, DecidableEq

/-- A `hydra:IriTemplate` search form linked with `tree:search` (7, 8.2.7). -/
structure SearchForm where
  template : String
  representation : Option Term
  mappings : List Mapping
  deriving Repr

def litStr? : Term → Option String | .lit s _ _ => some s | _ => none

/-- Read a mapping node. -/
def readMapping (d : Dataset) (m : Term) : Option Mapping :=
  match (objs d m (hydra "variable")).filterMap litStr?, objs d m (hydra "property") with
  | [v], [p] => some
      { var := v, property := p
        required := (objs d m (hydra "required")).any (· = boolLit true)
        path := (objs d m (tree "path")).head? }
  | _, _ => none

/-- 7: read the search forms of node `n` ("searches starting from a specific tree:Node, to which
the search form is linked with tree:search"). -/
def searchForms (d : Dataset) (n : Term) : List SearchForm :=
  (objs d n (tree "search")).filterMap fun f =>
    match (objs d f (hydra "template")).filterMap litStr? with
    | [t] => some { template := t
                    representation := (objs d f (hydra "variableRepresentation")).head?
                    mappings := (objs d f (hydra "mapping")).filterMap (readMapping d) }
    | _ => none

/-- 2: "A tree:search form is an IRI template, that when filled out with the right parameters
becomes a tree:Node IRI".  Filling: each mapping's value is looked up by its `hydra:property`;
the fill fails if a required mapping has no value (Hydra `hydra:required`). -/
def fillForm (enc : String → String) (f : SearchForm) (byProp : Term → Option String) :
    Option String :=
  if f.mappings.all (fun m => !m.required || (byProp m.property).isSome) then
    some (expand enc (f.mappings.filterMap fun m => (byProp m.property).map (m.var, ·))
      f.template)
  else none

/-- RFC 6570 URI template expansion as an argument: from variable values and a template string
to the expanded string.  RFC 6570 is a separate standard that TREE 7 (through Hydra) and TPF
delegate to; `expand enc` above is the subset instance used by the document examples. -/
abbrev Expander := List (String × String) → String → String

/-- `fillForm` with the RFC 6570 expansion as an argument. -/
def fillFormWith (ex : Expander) (f : SearchForm) (byProp : Term → Option String) :
    Option String :=
  if f.mappings.all (fun m => !m.required || (byProp m.property).isSome) then
    some (ex (f.mappings.filterMap fun m => (byProp m.property).map (m.var, ·)) f.template)
  else none

/-- The subset instance is a special case of the general filling. -/
theorem fillForm_eq_with (enc : String → String) (f : SearchForm) (byProp : Term → Option String) :
    fillForm enc f byProp = fillFormWith (fun vals t => expand enc vals t) f byProp := rfl

/-- `FormSound` for any RFC 6570 expansion function. -/
def FormSoundWith (deref : Deref) (ex : Expander) (f : SearchForm)
    (members : List Term) (adheres : (Term → Option String) → Term → Prop)
    (reachableMembers : String → List Term) : Prop :=
  ∀ byProp iri, fillFormWith ex f byProp = some iri →
    ∀ m ∈ members, adheres byProp m → m ∈ reachableMembers (deref iri).finalIri

/-- 2 (search form semantics): filling then dereferencing reaches a node "from which all members
in the collection that adhere to the described comparator can be found".  `adheres` is the
comparator of the form's properties, `reachableMembers` the members reachable from a page. -/
def FormSound (deref : Deref) (enc : String → String) (f : SearchForm)
    (members : List Term) (adheres : (Term → Option String) → Term → Prop)
    (reachableMembers : String → List Term) : Prop :=
  ∀ byProp iri, fillForm enc f byProp = some iri →
    ∀ m ∈ members, adheres byProp m → m ∈ reachableMembers (deref iri).finalIri

theorem FormSound_iff_with (deref : Deref) (enc : String → String) (f : SearchForm)
    (members : List Term) (adheres : (Term → Option String) → Term → Prop)
    (reachableMembers : String → List Term) :
    FormSound deref enc f members adheres reachableMembers ↔
      FormSoundWith deref (fun vals t => expand enc vals t) f members adheres reachableMembers :=
  Iff.rfl

/-! ### 7.1 Geospatial XYZ tiles -/

/-- 7.1: tile parameters `tree:longitudeTile` (X), `tree:latitudeTile` (Y), `tree:zoom`. -/
def longitudeTile : Term := tree "longitudeTile"
def latitudeTile : Term := tree "latitudeTile"
def zoom : Term := tree "zoom"

/-- 7.1: "on zoom level 0, there's 1 tile, on zoom level 1, there are 4 tiles, etc." -/
def tilesAtZoom (z : Nat) : Nat := 4 ^ z

/-- 7.1: valid tile indices at zoom `z` (quad tree: `2^z` columns and rows, indices from 0). -/
def ValidTile (z x y : Nat) : Prop := x < 2 ^ z ∧ y < 2 ^ z

instance (z x y : Nat) : Decidable (ValidTile z x y) := by unfold ValidTile; infer_instance

/-- 7.1: "All properties expect positive integers." (Observation 8: zoom 0 and index 0 are used.) -/
def PositiveParams (z x y : Int) : Prop := 0 < z ∧ 0 < x ∧ 0 < y

/-- 8.2.12–8.2.14: Slippy Map Tilenames of OpenStreetMap (floating-point conversion from
longitude/latitude), a parameter. -/
structure Slippy where
  toTile : (lon lat : String) → (z : Nat) → Nat × Nat

/-- Children of a tile in the quad tree ("The zoom level describes the depth"). -/
def tileChildren (z x y : Nat) : List (Nat × Nat × Nat) :=
  [(z+1, 2*x, 2*y), (z+1, 2*x+1, 2*y), (z+1, 2*x, 2*y+1), (z+1, 2*x+1, 2*y+1)]

theorem tileChildren_valid (z x y : Nat) (h : ValidTile z x y) :
    ∀ c ∈ tileChildren z x y, ValidTile c.1 c.2.1 c.2.2 := by
  intro c hc
  simp only [tileChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
  unfold ValidTile at *
  have hp : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [Nat.pow_succ]; omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [hp] <;> omega

/-! ### 7.2 Time search -/

/-- 7.2: `tree:timeQuery` "expecting an xsd:dateTime ... when the page itself does not exist, a
redirect is doing to happen to the page containing the timestamp".  `covers page t`: the page
holds the members with time `t` on the form's `tree:path`. -/
def timeQuery : Term := tree "timeQuery"

def TimeSearchSound (deref : Deref) (enc : String → String) (f : SearchForm)
    (covers : String → String → Prop) : Prop :=
  ∀ t iri, fillForm enc f (fun p => if p = timeQuery then some t else none) = some iri →
    covers (deref iri).finalIri t

/-! ## 8 Vocabulary -/

/-- 8.1: classes named in the document (8.1.1–8.1.4 and the relation subclasses of 8.1.3). -/
def specClasses : List String :=
  ["Collection", "Node", "Relation", "ConditionalImport",
   "PrefixRelation", "SubstringRelation", "SuffixRelation", "GreaterThanRelation",
   "GreaterThanOrEqualToRelation", "LessThanRelation", "LessThanOrEqualToRelation",
   "EqualToRelation", "NotEqualToRelation", "GeospatiallyContainsRelation"]

/-- 8.1.3: "all classes are rdf:subClassOf tree:Relation" (the relation types). -/
def relationSubclasses : List String := specClasses.drop 4

/-- A property entry: local name, domain, range (local names; `tree:` unless prefixed). -/
structure PropDecl where
  name : String
  domain : Option String
  range : Option String
  deriving DecidableEq, Repr

/-- 8.2.1–8.2.16 as stated in the document. -/
def specProps : List PropDecl :=
  [ ⟨"relation", some "Node", some "Relation"⟩,
    ⟨"remainingItems", some "Relation", some "xsd:integer"⟩,
    ⟨"node", some "Relation", some "Node"⟩,
    ⟨"value", some "Relation", none⟩,
    ⟨"path", some "Relation", none⟩,
    ⟨"view", some "Collection", some "Node"⟩,
    ⟨"search", some "Node", some "hydra:IriTemplate"⟩,
    ⟨"shape", some "Collection", some "sh:NodeShape"⟩,
    ⟨"member", some "Collection", none⟩,
    ⟨"import", none, none⟩,
    ⟨"conditionalImport", none, none⟩,
    ⟨"zoom", none, none⟩,
    ⟨"longitudeTile", none, none⟩,
    ⟨"latitudeTile", none, none⟩,
    ⟨"timeQuery", none, none⟩,
    ⟨"viewDescription", some "Node", none⟩ ]

/-- The vocabulary file served at https://w3id.org/tree (saved as `tree-vocab.ttl`), for the
same properties (local names; `tiles:` is the same namespace as `tree:`). -/
def vocabFileProps : List PropDecl :=
  [ ⟨"relation", some "Node", some "Relation"⟩,
    ⟨"remainingItems", some "Node", some "xsd:integer"⟩,
    ⟨"node", some "Relation", some "Node"⟩,
    ⟨"value", none, none⟩,
    ⟨"path", some "Relation", some "rdfs:Resource"⟩,
    ⟨"view", some "Collection", some "Node"⟩,
    ⟨"search", none, some "hydra:IriTemplate"⟩,
    ⟨"shape", some "Collection", some "sh:NodeShape"⟩,
    ⟨"member", some "Collection", none⟩,
    ⟨"import", none, none⟩,
    ⟨"conditionalImport", none, some "ConditionalImport"⟩,
    ⟨"zoom", some "Node", some "xsd:float"⟩,
    ⟨"longitudeTile", some "Node", some "xsd:float"⟩,
    ⟨"latitudeTile", some "Node", some "xsd:float"⟩,
    ⟨"timeQuery", some "Node", some "xsd:dateTime"⟩,
    ⟨"viewDescription", some "Node", none⟩ ]

/-- Properties whose declarations differ between the document and the vocabulary file. -/
def vocabDiffs : List String :=
  (specProps.zip vocabFileProps).filterMap fun (a, b) => if a = b then none else some a.name

/-- Resolve a local name to a term (`xsd:`, `sh:`, `hydra:`, `rdfs:` prefixes, else `tree:`). -/
def resolve (n : String) : Term :=
  if n.startsWith "xsd:" then .iri (xsdNs ++ (n.drop 4).toString)
  else if n.startsWith "sh:" then .iri (shNs ++ (n.drop 3).toString)
  else if n.startsWith "hydra:" then .iri (hydraNs ++ (n.drop 6).toString)
  else if n.startsWith "rdfs:" then .iri ("http://www.w3.org/2000/01/rdf-schema#" ++ (n.drop 5).toString)
  else tree n

/-- 8.2: domain and range conditions as an integrity check on a page: the subject of each
property with a declared domain is typed with the domain (explicitly, or for `tree:Relation` by a
relation subclass), and the object of each property with a class range is typed with it.
Datatype ranges are checked on the literal's datatype.  This reads RDFS domain/range as
constraints, not as inference rules (Observation 9). -/
def typedAs (d : Dataset) (x : Term) (c : String) : Bool :=
  let ts := objs d x rdfType
  ts.contains (resolve c) ||
    (c = "Relation" && relationSubclasses.any fun s => ts.contains (tree s))

def rangeOk (d : Dataset) (o : Term) (r : String) : Bool :=
  if r.startsWith "xsd:" then
    match o with | .lit _ dt _ => dt = (resolve r).iriStr?.getD "" | _ => false
  else if r = "rdfs:Resource" then true
  else typedAs d o r

def domainRangeViolations (decls : List PropDecl) (d : Dataset) : List Quad :=
  d.filter fun q =>
    decls.any fun pd => q.p = tree pd.name &&
      ((match pd.domain with | some c => !typedAs d q.s c | none => false) ||
       (match pd.range with | some r => !rangeOk d q.o r | none => false))

end Owl2Verify.SemWeb.Full.TreeLdes.Search
