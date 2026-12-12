import Owl2Verify.SemWeb.Full.RoCrate.RulesProfiles
/-!
  Owl2Verify.SemWeb.Full.RoCrate.Rdf

  The Linked Data reading of an RO-Crate Metadata Document ("RO-Crate uses Linked Data
  principles"; "APPENDIX: RO-Crate JSON-LD"; "APPENDIX: Handling relative URI references"):

  * `expandDoc`: JSON-LD expansion of a flattened, compacted RO-Crate document against its
    effective term map, with an optional base IRI (`none` is `{"@base": null}`, which keeps
    relative references, section "Expanding/parsing JSON-LD keeping relative referencing").
    Keys are processed in lexicographic order, as the JSON-LD expansion algorithm does.
  * `toTriples`: the RDF triples of the document (section "Parsing as RDF with a different
    RO-Crate Root").
  * `sparqlRoots`: the SPARQL query of "Finding RO-Crate Root in RDF triple stores".

  JSON-LD 1.0 expansion and RDF conversion are other specifications; this is the fragment an
  RO-Crate document in the required shape needs (simplified: no `@reverse`, `@list`, `@set`,
  `@language` defaults or type coercion, which the RO-Crate context does not use; numbers keep
  their lexical form; terms that are not defined are dropped, as in JSON-LD).
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## Expansion -/

/-- Strict lexicographic order by code point. -/
def ltL : Str → Str → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.toNat < b.toNat then true else if b.toNat < a.toNat then false
    else ltL as bs

/-- Insert into a list sorted by key. -/
def insertByKey {α : Type} (x : Str × α) : List (Str × α) → List (Str × α)
  | [] => [x]
  | y :: ys => if ltL y.1 x.1 then y :: insertByKey x ys else x :: y :: ys

/-- Sort members by key (insertion sort, stable). -/
def sortByKey {α : Type} : List (Str × α) → List (Str × α)
  | [] => []
  | x :: xs => insertByKey x (sortByKey xs)

/-- Expand a key or type with the term map (`vocab` mode): a term, a compact IRI `prefix:suffix`
with a defined prefix, or an absolute IRI. Undefined terms give `none`. -/
def expandVocab (tm : Str → Option Str) (k : Str) : Option Str :=
  match tm k with
  | some iri => some iri
  | none =>
    match splitFirst ':' k with
    | some (pre, rest) =>
      if isPrefixL (cs! "//") rest then some k
      else match tm pre with
        | some ns => some (ns ++ rest)
        | none => if (schemeOf k).isSome then some k else none
    | none => none

/-- Expand an `@id` value: compact IRIs with a defined prefix are expanded; blank node
identifiers are kept; other references are resolved against the base when there is one, and
kept relative otherwise. -/
def expandId (uri : UriOps) (tm : Str → Option Str) (base : Option Str) (i : Str) : Str :=
  if uri.classify i == .blank then i
  else
    match splitFirst ':' i with
    | some (pre, rest) =>
      if !isPrefixL (cs! "//") rest && (tm pre).isSome then (tm pre).getD [] ++ rest
      else match base with
        | some b => uri.resolve b i
        | none => i
    | none => match base with
      | some b => uri.resolve b i
      | none => i

/-- Expand a `@type` value: vocabulary expansion, falling back to the document-relative
resolution JSON-LD applies to `@type` when no `@vocab` is set. -/
def expandType (uri : UriOps) (tm : Str → Option Str) (base : Option Str) (t : Str) : Str :=
  match expandVocab tm t with
  | some iri => iri
  | none => expandId uri tm base t

/-- Expand one property value. -/
def expandValue (uri : UriOps) (tm : Str → Option Str) (base : Option Str) (j : Json) :
    Option Json :=
  match j.refId? with
  | some i => some (.obj [(cs! "@id", .str (expandId uri tm base i))])
  | none => match j with
    | .null => none
    | .obj kvs => some (.obj kvs)
    | v => some (.obj [(cs! "@value", v)])

/-- Expand one entity: `@id`, `@type` as an array of IRIs, then the defined properties in
lexicographic order of their compact keys, each as an array. -/
def expandEntity (uri : UriOps) (tm : Str → Option Str) (base : Option Str) (e : Entity) :
    Json :=
  let idPart : List (Str × Json) := match e.id? with
    | some i => [(cs! "@id", .str (expandId uri tm base i))]
    | none => []
  let typePart : List (Str × Json) :=
    if e.types.isEmpty then []
    else [(cs! "@type", .arr (e.types.map fun t => .str (expandType uri tm base t)))]
  let props : List (Str × Json) := (sortByKey (e.filter fun (k, _) =>
      k != cs! "@id" && k != cs! "@type")).filterMap fun (k, j) =>
    match expandVocab tm k with
    | some iri =>
      let vs := j.asList.filterMap (expandValue uri tm base)
      if vs.isEmpty then none else some (iri, .arr vs)
    | none => none
  .obj (idPart ++ typePart ++ props)

/-- Expansion of a document against its effective context (`termMapOf`), with a base. -/
def expandDoc (env : Env) (base : Option Str) (d : Doc) : Json :=
  .arr (d.graph.map (expandEntity env.uri (termMapOf env d) base))

/-! ## RDF -/

/-- An RDF term. -/
inductive Node where
  | iri (s : Str)
  | blank (s : Str)
  | lit (lex : Str) (dt : Str)
  deriving DecidableEq, Repr

/-- A triple. -/
structure Triple where
  s : Node
  p : Str
  o : Node
  deriving DecidableEq, Repr

/-- The node of an expanded identifier. -/
def nodeOf (i : Str) : Node := if isPrefixL (cs! "_:") i then .blank i else .iri i

/-- `rdf:type`. -/
def rdfType : Str := cs! "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
/-- `xsd:` namespace. -/
def xsdNs : Str := cs! "http://www.w3.org/2001/XMLSchema#"

/-- The object node of an expanded value (`{"@id"}` or `{"@value"}`). -/
def valueNode : Json → Option Node
  | .obj [(k, .str i)] => if k == cs! "@id" then some (nodeOf i)
      else if k == cs! "@value" then some (.lit i (xsdNs ++ cs! "string")) else none
  | .obj [(k, .num n)] => if k == cs! "@value" then
      some (.lit n (xsdNs ++ (if n.any (fun c => c == '.' || c == 'e' || c == 'E')
        then cs! "double" else cs! "integer"))) else none
  | .obj [(k, .bool b)] => if k == cs! "@value" then
      some (.lit (if b then cs! "true" else cs! "false") (xsdNs ++ cs! "boolean")) else none
  | _ => none

/-- Triples of one expanded entity. -/
def entityTriples (j : Json) : List Triple :=
  match j.get? (cs! "@id") with
  | some (.str sid) =>
    let s := nodeOf sid
    let tys := (match j.get? (cs! "@type") with
      | some t => t.asList.filterMap Json.getStr?
      | none => []).map fun t => ⟨s, rdfType, nodeOf t⟩
    let props := (j.members.filter fun (k, _) => !isPrefixL (cs! "@") k).flatMap fun (p, vs) =>
      vs.asList.filterMap fun v => (valueNode v).map fun o => ⟨s, p, o⟩
    tys ++ props
  | _ => []

/-- The RDF triples of a document parsed with a base IRI (`none`: relative IRIs kept). -/
def toTriples (env : Env) (base : Option Str) (d : Doc) : List Triple :=
  (expandDoc env base d).asList.flatMap entityTriples

/-- The SPARQL query of "Finding RO-Crate Root in RDF triple stores":
`SELECT ?crate ?metadatafile WHERE { ?crate a schema:Dataset . ?metadatafile schema:about
?crate . filter(contains(str(?metadatafile), "ro-crate-metadata.json")) }`. `str()` of a blank
node is an error, which makes the filter false. -/
def sparqlRoots (ts : List Triple) : List (Node × Node) :=
  ts.filterMap fun t =>
    if t.p == cs! "http://schema.org/about" then
      match t.s with
      | .iri m =>
        if containsL metadataFileName m &&
            ts.any (fun u => u.s == t.o && u.p == rdfType &&
              u.o == .iri (cs! "http://schema.org/Dataset"))
        then some (t.o, t.s) else none
      | _ => none
    else none

end Owl2Verify.SemWeb.Full.RoCrate
