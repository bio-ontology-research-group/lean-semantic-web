/-!
# SPARQL 1.1 Protocol and Graph Store HTTP Protocol: shared basics

Local definitions only (no import of other `LeanSemanticWeb` modules): RDF terms, graphs, datasets,
graph stores, a mini SPARQL Update language for graph management, percent-encoding, and a model
of HTTP requests and responses.

Delegated pieces (RFC 3986/3987 parsing, RFC 2616 header grammar, SPARQL grammar and evaluation,
RDF document parsers) are parameters of the structures in `Protocol.lean` and `GraphStore.lean`.
-/

namespace LeanSemanticWeb.Specs.SparqlProtocol

/-! ## RDF basics (local) -/

/-- An IRI, kept as a string (IRI syntax is delegated to RFC 3987). -/
abbrev IRI := String

/-- RDF term (RDF Concepts). -/
inductive Term where
  | iri (i : IRI)
  | bnode (label : String)
  | lit (lexical : String) (datatype : IRI) (lang : Option String)
  deriving DecidableEq, Repr

/-- RDF triple. -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph, represented by a list of triples read as a set. -/
abbrev Graph := List Triple

/-- Two graphs are equal as sets of triples. -/
def Graph.eqv (g h : Graph) : Prop := ∀ t, t ∈ g ↔ t ∈ h

/-- Boolean test for `Graph.eqv`. -/
def Graph.eqvb (g h : Graph) : Bool := g.all (fun t => decide (t ∈ h)) && h.all (fun t => decide (t ∈ g))

theorem Graph.eqvb_iff (g h : Graph) : Graph.eqvb g h = true ↔ Graph.eqv g h := by
  unfold Graph.eqvb Graph.eqv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ t
    exact ⟨h1 t, h2 t⟩
  · intro H
    exact ⟨fun t ht => (H t).1 ht, fun t ht => (H t).2 ht⟩

theorem Graph.eqv_refl (g : Graph) : Graph.eqv g g := fun _ => Iff.rfl
theorem Graph.eqv_symm {g h : Graph} (e : Graph.eqv g h) : Graph.eqv h g := fun t => (e t).symm
theorem Graph.eqv_trans {g h k : Graph} (e : Graph.eqv g h) (f : Graph.eqv h k) : Graph.eqv g k :=
  fun t => (e t).trans (f t)

/-- RDF merge of two graphs.  Modelling note: blank-node standardising-apart is assumed to have
been done by whoever produced the two graphs (the document parser), so merge is union. -/
def Graph.merge (g h : Graph) : Graph := g ++ h

/-- A description of an RDF Dataset by IRIs: default graph IRIs and named graph IRIs
(`default-graph-uri` / `named-graph-uri`, `FROM` / `FROM NAMED`, `USING` / `USING NAMED`). -/
structure DatasetDesc where
  default : List IRI := []
  named : List IRI := []
  deriving DecidableEq, Repr

/-- No default graph and no named graph is described. -/
def DatasetDesc.isEmpty (d : DatasetDesc) : Bool := d.default.isEmpty && d.named.isEmpty

/-- An RDF Dataset: a default graph and zero or more named graphs. -/
structure Dataset where
  default : Graph := []
  named : List (IRI × Graph) := []
  deriving DecidableEq, Repr

/-- Association-list lookup of a named graph. -/
def assocGet (g : IRI) : List (IRI × Graph) → Option Graph
  | [] => none
  | (k, v) :: t => if k = g then some v else assocGet g t

/-- Replace the first graph named `g`, or append a new one. -/
def assocSet (g : IRI) (G : Graph) : List (IRI × Graph) → List (IRI × Graph)
  | [] => [(g, G)]
  | (k, v) :: t => if k = g then (k, G) :: t else (k, v) :: assocSet g G t

/-- Remove every graph named `g`. -/
def assocDel (g : IRI) (l : List (IRI × Graph)) : List (IRI × Graph) := l.filter (fun p => p.1 ≠ g)

theorem assocGet_assocSet (h g : IRI) (G : Graph) (l : List (IRI × Graph)) :
    assocGet h (assocSet g G l) = if h = g then some G else assocGet h l := by
  induction l with
  | nil =>
    by_cases e : h = g
    · subst e; simp [assocSet, assocGet]
    · have e' : ¬ g = h := fun x => e x.symm
      simp [assocSet, assocGet, e, e']
  | cons p t ih =>
    obtain ⟨k, v⟩ := p
    by_cases e1 : k = g <;> by_cases e2 : h = g <;> by_cases e3 : k = h <;>
      simp_all [assocSet, assocGet]

theorem assocGet_assocDel (h g : IRI) (l : List (IRI × Graph)) :
    assocGet h (assocDel g l) = if h = g then none else assocGet h l := by
  unfold assocDel
  induction l with
  | nil => by_cases e : h = g <;> simp [assocGet, e]
  | cons p t ih =>
    obtain ⟨k, v⟩ := p
    by_cases e1 : k = g <;> by_cases e2 : h = g <;> by_cases e3 : k = h <;>
      simp_all [List.filter, assocGet]

/-- Update the graph named `g`, if present, by `f`. -/
def assocMap (g : IRI) (f : Graph → Graph) : List (IRI × Graph) → List (IRI × Graph)
  | [] => []
  | (k, v) :: t => if k = g then (k, f v) :: t else (k, v) :: assocMap g f t

theorem assocGet_assocMap (h g : IRI) (f : Graph → Graph) (l : List (IRI × Graph)) :
    assocGet h (assocMap g f l) = if h = g then (assocGet h l).map f else assocGet h l := by
  induction l with
  | nil => by_cases e : h = g <;> simp [assocMap, assocGet, e]
  | cons p t ih =>
    obtain ⟨k, v⟩ := p
    by_cases e1 : k = g <;> by_cases e2 : h = g <;> by_cases e3 : k = h <;>
      simp_all [assocMap, assocGet]

/-- A Graph Store: "a mutable container of RDF graphs managed by a SPARQL service" (Protocol
2.2.3; Graph Store HTTP Protocol §2): a default graph plus a collection of named graphs. An RDF
Dataset is the same shape; `GraphStore.toDataset` forgets mutability.  Empty named graphs are
representable. -/
structure GraphStore where
  default : Graph := []
  named : List (IRI × Graph) := []
  deriving DecidableEq, Repr

namespace GraphStore

def toDataset (st : GraphStore) : Dataset := ⟨st.default, st.named⟩

/-- The graph named `g`, if the store has one. -/
def get (st : GraphStore) (g : IRI) : Option Graph := assocGet g st.named

/-- The store has a graph named `g`. -/
def has (st : GraphStore) (g : IRI) : Bool := (st.get g).isSome

/-- Set the content of the graph named `g` (creating it if needed). -/
def setNamed (st : GraphStore) (g : IRI) (G : Graph) : GraphStore :=
  { st with named := assocSet g G st.named }

/-- Remove the graph named `g`. -/
def removeNamed (st : GraphStore) (g : IRI) : GraphStore :=
  { st with named := assocDel g st.named }

/-- Names of all named graphs. -/
def names (st : GraphStore) : List IRI := st.named.map (·.1)

/-- Well-formed: each graph name occurs once. -/
def wf (st : GraphStore) : Prop := st.names.Nodup

/-- Equality of stores up to set-equality of each graph. -/
def eqv (a b : GraphStore) : Prop :=
  Graph.eqv a.default b.default ∧
  ∀ g, match a.get g, b.get g with
       | none, none => True
       | some G, some H => Graph.eqv G H
       | _, _ => False

theorem eqv_refl (a : GraphStore) : eqv a a := by
  refine ⟨Graph.eqv_refl _, fun g => ?_⟩
  cases a.get g <;> simp [Graph.eqv_refl]

theorem get_setNamed (st : GraphStore) (g h : IRI) (G : Graph) :
    (st.setNamed g G).get h = if h = g then some G else st.get h := by
  simp [setNamed, get, assocGet_assocSet]

theorem get_removeNamed (st : GraphStore) (g h : IRI) :
    (st.removeNamed g).get h = if h = g then none else st.get h := by
  simp [removeNamed, get, assocGet_assocDel]

end GraphStore

/-! ## Mini SPARQL Update for graph management

SPARQL 1.1 Update is another specification (delegated).  The Graph Store HTTP Protocol states its
operations as equivalent to the update operations below; they are given the semantics of
SPARQL Update 3.1 and 3.2 for exactly this fragment. -/

/-- Target of an update operation: the default graph or a named graph. -/
inductive GraphRef where
  | default
  | named (g : IRI)
  deriving DecidableEq, Repr

/-- The update operations that Graph Store HTTP Protocol 5.2 to 5.7 use. -/
inductive GSOp where
  /-- `CREATE [SILENT] GRAPH <g>` -/
  | createGraph (silent : Bool) (g : IRI)
  /-- `DROP [SILENT] GRAPH <g>` -/
  | dropGraph (silent : Bool) (g : IRI)
  /-- `DROP [SILENT] DEFAULT` -/
  | dropDefault (silent : Bool)
  /-- `CLEAR [SILENT] GRAPH <g>` or `CLEAR [SILENT] DEFAULT` -/
  | clearGraph (silent : Bool) (r : GraphRef)
  /-- `INSERT DATA { [GRAPH <g>] { triples } }` -/
  | insertData (r : GraphRef) (G : Graph)
  /-- `DELETE DATA { [GRAPH <g>] { triples } }` -/
  | deleteData (r : GraphRef) (G : Graph)
  deriving DecidableEq, Repr

namespace GSOp

/-- Execute one operation; `none` is an update error. -/
def exec : GSOp → GraphStore → Option GraphStore
  | createGraph silent g, st =>
      if st.has g then (if silent then some st else none) else some (st.setNamed g [])
  | dropGraph silent g, st =>
      if st.has g then some (st.removeNamed g) else (if silent then some st else none)
  | dropDefault _, st => some { st with default := [] }
  | clearGraph _ .default, st => some { st with default := [] }
  | clearGraph silent (.named g), st =>
      if st.has g then some (st.setNamed g []) else (if silent then some st else none)
  | insertData .default G, st => some { st with default := st.default ++ G }
  | insertData (.named g) G, st =>
      match st.get g with
      | some H => some (st.setNamed g (H ++ G))
      | none => some (st.setNamed g G)
  | deleteData .default G, st => some { st with default := st.default.filter (fun t => t ∉ G) }
  | deleteData (.named g) G, st =>
      match st.get g with
      | some H => some (st.setNamed g (H.filter (fun t => t ∉ G)))
      | none => some st

/-- Execute a sequence of operations (the `;` of a SPARQL Update request). -/
def execSeq : List GSOp → GraphStore → Option GraphStore
  | [], st => some st
  | op :: ops, st => match op.exec st with
      | some st' => execSeq ops st'
      | none => none

/-- The graph reference an operation changes. -/
def touches : GSOp → GraphRef
  | createGraph _ g => .named g
  | dropGraph _ g => .named g
  | dropDefault _ => .default
  | clearGraph _ r => r
  | insertData r _ => r
  | deleteData r _ => r

end GSOp

/-! ## Percent-encoding (RFC 3986 2.1) and UTF-8 -/

/-- UTF-8 encoding of one character as a list of bytes. -/
def utf8Encode (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- Number of bytes of the UTF-8 encoding of a string. -/
def byteLength (s : String) : Nat := (s.toList.map (fun c => (utf8Encode c).length)).foldl (· + ·) 0

/-- Decode a UTF-8 byte list (no overlong forms and no surrogates accepted). -/
def utf8Decode : List Nat → Option (List Char)
  | [] => some []
  | b1 :: rest =>
    if b1 < 0x80 then (utf8Decode rest).map (Char.ofNat b1 :: ·)
    else if 0xC2 ≤ b1 ∧ b1 < 0xE0 then
      match rest with
      | b2 :: r2 =>
        if 0x80 ≤ b2 ∧ b2 < 0xC0 then
          (utf8Decode r2).map (Char.ofNat ((b1 - 0xC0) * 64 + (b2 - 0x80)) :: ·)
        else none
      | _ => none
    else if 0xE0 ≤ b1 ∧ b1 < 0xF0 then
      match rest with
      | b2 :: b3 :: r3 =>
        if 0x80 ≤ b2 ∧ b2 < 0xC0 ∧ 0x80 ≤ b3 ∧ b3 < 0xC0 then
          let n := (b1 - 0xE0) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
          if n < 0x800 ∨ (0xD800 ≤ n ∧ n < 0xE000) then none
          else (utf8Decode r3).map (Char.ofNat n :: ·)
        else none
      | _ => none
    else if 0xF0 ≤ b1 ∧ b1 < 0xF5 then
      match rest with
      | b2 :: b3 :: b4 :: r4 =>
        if 0x80 ≤ b2 ∧ b2 < 0xC0 ∧ 0x80 ≤ b3 ∧ b3 < 0xC0 ∧ 0x80 ≤ b4 ∧ b4 < 0xC0 then
          let n := (b1 - 0xF0) * 262144 + (b2 - 0x80) * 4096 + (b3 - 0x80) * 64 + (b4 - 0x80)
          if n < 0x10000 ∨ n > 0x10FFFF then none
          else (utf8Decode r4).map (Char.ofNat n :: ·)
        else none
      | _ => none
    else none

/-- Unreserved characters of RFC 3986 2.3. -/
def isUnreserved (c : Char) : Bool :=
  (c.toNat < 128 && c.isAlphanum) || c == '-' || c == '.' || c == '_' || c == '~'

/-- Upper-case hexadecimal digit. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Value of a hexadecimal digit (either case). -/
def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- Percent-encode one character: unreserved characters stay, all others become `%HH` per UTF-8
byte. -/
def pctEncodeChar (c : Char) : List Char :=
  if isUnreserved c then [c]
  else (utf8Encode c).flatMap (fun b => ['%', hexDigit (b / 16), hexDigit (b % 16)])

/-- Percent-encode a string (what the document's examples call "URL-encoded"). -/
def pctEncode (s : String) : String := String.ofList (s.toList.flatMap pctEncodeChar)

/-- Percent-decode to bytes.  With `plusSpace`, `+` stands for a space (the
`application/x-www-form-urlencoded` convention). -/
def pctDecodeBytes (plusSpace : Bool) : List Char → Option (List Nat)
  | [] => some []
  | '%' :: h :: l :: rest =>
    match hexVal? h, hexVal? l with
    | some a, some b => (pctDecodeBytes plusSpace rest).map ((16 * a + b) :: ·)
    | _, _ => none
  | '%' :: _ => none
  | c :: rest =>
    (pctDecodeBytes plusSpace rest).map ((if plusSpace && c == '+' then [32] else utf8Encode c) ++ ·)

/-- Percent-decode a string (fails on malformed escapes or invalid UTF-8). -/
def pctDecode (plusSpace : Bool) (s : String) : Option String :=
  ((pctDecodeBytes plusSpace s.toList).bind utf8Decode).map String.ofList

/-- Split a list of characters at every occurrence of `d`. -/
def splitOnChar (d : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    match splitOnChar d xs with
    | [] => [[x]]
    | h :: t => if x = d then [] :: h :: t else (x :: h) :: t

/-- Parse `k1=v1&k2=v2` into decoded pairs (empty segments are skipped; a segment without `=`
has the empty value). -/
def parseParams (plusSpace : Bool) (s : String) : Option (List (String × String)) :=
  ((splitOnChar '&' s.toList).filter (· ≠ [])).mapM fun seg =>
    let k := seg.takeWhile (· ≠ '=')
    let v := (seg.dropWhile (· ≠ '=')).drop 1
    match pctDecode plusSpace (String.ofList k), pctDecode plusSpace (String.ofList v) with
    | some k', some v' => some (k', v')
    | _, _ => none

/-- All values of the parameter `name`, in order. -/
def paramValues (name : String) (ps : List (String × String)) : List String :=
  (ps.filter (fun p => p.1 == name)).map (·.2)

/-- Absolute IRI test: `scheme ":" rest`, no fragment (RFC 3987 `absolute-IRI`).  The rest of the
IRI grammar is delegated. -/
def isAbsoluteIri (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
    c.toNat < 128 && c.isAlpha &&
    (match rest.dropWhile (fun x => (x.toNat < 128 && x.isAlphanum) || x == '+' || x == '-' || x == '.') with
     | ':' :: _ => !(s.toList.contains '#')
     | _ => false)

/-! ## HTTP messages (RFC 2616, as far as the two specifications use them) -/

/-- HTTP method. -/
inductive Method where
  | get | post | put | delete | head | patch | options
  | other (name : String)
  deriving DecidableEq, Repr

/-- One part of a `multipart/form-data` body, after the multipart syntax has been parsed (that
syntax, RFC 2388/7578, is delegated). -/
structure Part where
  contentType : Option String := none
  filename : Option String := none
  body : String := ""
  deriving DecidableEq, Repr

/-- Request message body. -/
inductive Body where
  | none
  | raw (text : String)
  | multipart (parts : List Part)
  deriving DecidableEq, Repr

/-- An HTTP request.  `path` and `query` are the request-target's path and raw (still
percent-encoded) query component; the scheme is taken to be `http`.  Modelling note: the URI is
split in these two fields instead of parsing a request-target string. -/
structure Request where
  method : Method
  host : String := ""
  path : String := "/"
  query : Option String := none
  headers : List (String × String) := []
  body : Body := .none
  deriving DecidableEq, Repr

/-- Lower-case a string (ASCII-case-insensitive header names and media types). -/
def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- Remove leading and trailing spaces. -/
def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile (· = ' ')).reverse.dropWhile (· = ' ')).reverse

/-- First header named `name` (case-insensitive). -/
def hdr (hs : List (String × String)) (name : String) : Option String :=
  ((hs.find? (fun p => lower p.1 == lower name)).map (·.2))

/-- Media type of a `Content-Type` value: lower-cased, without parameters. -/
def mediaTypeOf (ct : String) : String := lower (trim (String.ofList (ct.toList.takeWhile (· ≠ ';'))))

/-- The `charset` parameter of a `Content-Type` value, if any. -/
def charsetOf? (ct : String) : Option String :=
  let params := (splitOnChar ';' ct.toList).drop 1
  (params.findSome? fun p =>
    let k := lower (trim (String.ofList (p.takeWhile (· ≠ '='))))
    let v := lower (trim (String.ofList ((p.dropWhile (· ≠ '=')).drop 1)))
    if k == "charset" then some (String.ofList (v.toList.filter (· ≠ '"'))) else none)

/-- Media type of the request's `Content-Type` header. -/
def Request.mediaType (r : Request) : Option String := (hdr r.headers "Content-Type").map mediaTypeOf

/-- The request's body as text, if it has a plain body. -/
def Request.bodyText (r : Request) : Option String :=
  match r.body with
  | .raw s => some s
  | _ => none

/-- Parsed URL query parameters (percent-decoding without the `+` convention, as RFC 3986). -/
def Request.urlParams (r : Request) : Option (List (String × String)) :=
  match r.query with
  | none => some []
  | some q => parseParams false q

/-- The request IRI of the Graph Store HTTP Protocol: scheme, host, path and query. -/
def Request.requestIri (r : Request) : IRI :=
  "http://" ++ r.host ++ r.path ++ (match r.query with | none => "" | some q => "?" ++ q)

/-- Request IRI without its query component. -/
def Request.requestIriNoQuery (r : Request) : IRI := "http://" ++ r.host ++ r.path

/-- Decimal natural number: a non-empty string of digits (kernel-reducible, unlike `String.toNat?`). -/
def parseNat? (s : String) : Option Nat :=
  if s.toList.isEmpty || !(s.toList.all (fun c => '0' ≤ c && c ≤ '9')) then none
  else some (s.toList.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)

/-- Value of a `Content-Length` header, if numeric. -/
def Request.contentLength? (r : Request) : Option Nat :=
  (hdr r.headers "Content-Length").bind fun s => parseNat? (trim s)

/-- HTTP requirement: a `Content-Length` header, if present, equals the body's length in bytes. -/
def Request.contentLengthOk (r : Request) : Bool :=
  match r.contentLength?, r.body with
  | none, _ => true
  | some n, .raw s => n == byteLength s
  | some n, .none => n == 0
  | some _, .multipart _ => true

/-- Media ranges of an `Accept` header (parameters such as `q` and `charset` are dropped;
`q`-values are ignored: modelling note). -/
def acceptRanges (a : String) : List String :=
  (splitOnChar ',' a.toList).map (fun r => mediaTypeOf (String.ofList r))

/-- A media range accepts a media type. -/
def rangeAccepts (range mt : String) : Bool :=
  range == "*/*" || range == mt ||
  (range.endsWith "/*" && mt.startsWith (range.dropEnd 1).toString)

/-- The `Accept` header, if any, accepts the media type; no `Accept` header accepts everything. -/
def Request.accepts (r : Request) (mt : String) : Bool :=
  match hdr r.headers "Accept" with
  | none => true
  | some a => (acceptRanges a).any (fun rg => rangeAccepts rg mt)

/-- HTTP response status classes. -/
def Status.is2xx (s : Nat) : Bool := 200 ≤ s && s < 300
def Status.is3xx (s : Nat) : Bool := 300 ≤ s && s < 400
def Status.is4xx (s : Nat) : Bool := 400 ≤ s && s < 500
def Status.is5xx (s : Nat) : Bool := 500 ≤ s && s < 600
/-- A 4XX or 5XX status. -/
def Status.isFailure (s : Nat) : Bool := Status.is4xx s || Status.is5xx s

end LeanSemanticWeb.Specs.SparqlProtocol
