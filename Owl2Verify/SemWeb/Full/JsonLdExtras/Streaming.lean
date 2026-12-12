import Owl2Verify.SemWeb.Full.JsonLdExtras.Base
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.Streaming

  Streaming JSON-LD, W3C Working Group Note 7 May 2020
  (https://www.w3.org/TR/json-ld11-streaming/).

  * §3 Streaming Document Form: entry order inside JSON objects, on the ordered `Json` type of
    `Base` (maps keep their entry order, as §3.2's note requires of the JSON parser).
    `RequiredOrder` (§3.2, MUST), `RecommendedOrder` (§3.3, SHOULD), `warnings` (§3.3 MAY).
    `@type` aliases (§3.2 note) are computed from embedded contexts, with remote contexts a
    PARAMETER.
  * §3.5 the profile IRI.
  * §4 Streaming RDF Form: the five triple-ordering recommendations as decidable checks on a
    list of quads; "streaming RDF dataset form" = at least one holds.
  * §5.1 a streaming deserializer as an entry-by-entry machine: error
    "invalid streaming key order", buffering of entries met before `@id`, fresh blank node at
    node close.  IRI expansion (the JSON-LD context machinery) is a PARAMETER.
  * §5.2 a streaming serializer: the base case (one node object per quad) and the grouping
    optimisations for consecutive quads.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.Streaming

open Owl2Verify.SemWeb.Full.JsonLdExtras

/-! ## §3.2 Required key ordering -/

/-- The three positions of §3.2: "1. @context 2. @type 3. Other properties". -/
inductive KeyClass where
  | context
  | type
  | other
  deriving DecidableEq, Repr

/-- Position of a class in the §3.2 order. -/
def KeyClass.rank : KeyClass → Nat
  | .context => 0
  | .type => 1
  | .other => 2

/-- Classify a key: `@context`; `@type` or an alias of it ("@type can be aliased to other
keys, for which the order also applies"); anything else (including `@id`). -/
def classify (typeAliases : List String) (k : String) : KeyClass :=
  if k = "@context" then .context
  else if k = "@type" ∨ typeAliases.contains k then .type
  else .other

/-- §3.2 for one JSON object: the classes of its keys appear in non-decreasing rank ("Each of
these keys is optional ... Only those that are present must occur in the following order"). -/
def keysOrdered (typeAliases : List String) : List String → Bool
  | [] => true
  | [_] => true
  | k1 :: k2 :: ks =>
    (classify typeAliases k1).rank ≤ (classify typeAliases k2).rank &&
      keysOrdered typeAliases (k2 :: ks)

/-- PARAMETER: the `@type` aliases a remote context (given by IRI) defines.  Fetching and
processing remote contexts is delegated to JSON-LD 1.1 API (Context Processing). -/
abbrev RemoteAliases := String → List String

/-- Aliases of `@type` defined by one context value (JSON-LD 1.1 §4.1.4 keyword aliasing: a
term whose definition is the string `@type` or a map with `"@id": "@type"`); a null context
clears inherited aliases (choice: modelled as resetting the list). -/
def contextAliases (R : RemoteAliases) (inherited : List String) : Json → List String
  | .null => []
  | .str iri => inherited ++ R iri
  | .obj kvs => inherited ++ kvs.filterMap (fun p => match p.2 with
      | .str "@type" => some p.1
      | .obj d => if (Json.obj d).get? "@id" |>.any (fun v => match v with | .str "@type" => true | _ => false)
                  then some p.1 else none
      | _ => none)
  | .arr cs => cs.foldl (fun acc c => match c with
      | .null => []
      | .str iri => acc ++ R iri
      | .obj kvs => acc ++ kvs.filterMap (fun p => match p.2 with
          | .str "@type" => some p.1
          | _ => none)
      | _ => acc) inherited
  | _ => inherited

/-- The aliases in force inside an object: the inherited ones updated by its `@context`. -/
def nodeAliases (R : RemoteAliases) (inherited : List String) (kvs : List (String × Json)) :
    List String :=
  match (kvs.find? (fun p => p.1 == "@context")) with
  | some (_, c) => contextAliases R inherited c
  | none => inherited

mutual
/-- §3.2 "the keys in each JSON node MUST be ordered according to the following order", over a
whole document.  Reading of "JSON node" (Observation 3): every JSON object of the document,
except context definitions (values of `@context`) and JSON literals (values of `@value`), which
are data rather than nodes. -/
def requiredOk (R : RemoteAliases) (aliases : List String) : Json → Bool
  | .obj kvs =>
    let al := nodeAliases R aliases kvs
    keysOrdered al (kvs.map (·.1)) && requiredOkE R al kvs
  | .arr xs => requiredOkL R aliases xs
  | _ => true
/-- Lists. -/
def requiredOkL (R : RemoteAliases) (aliases : List String) : List Json → Bool
  | [] => true
  | x :: xs => requiredOk R aliases x && requiredOkL R aliases xs
/-- Entries (skipping `@context` and `@value` values). -/
def requiredOkE (R : RemoteAliases) (aliases : List String) : List (String × Json) → Bool
  | [] => true
  | (k, v) :: kvs =>
    (k = "@context" || k = "@value" || requiredOk R aliases v) && requiredOkE R aliases kvs
end

/-- §3.2: a document is in streaming document form. -/
def RequiredOrder (R : RemoteAliases) (doc : Json) : Prop := requiredOk R [] doc = true

instance (R : RemoteAliases) (doc : Json) : Decidable (RequiredOrder R doc) := by
  unfold RequiredOrder; infer_instance

/-! ## §3.3 Recommended key ordering -/

/-- Is the object a node object (not a value, list or set object)? -/
def isNodeObject (kvs : List (String × Json)) : Bool :=
  !(kvs.any (fun p => p.1 = "@value" ∨ p.1 = "@list" ∨ p.1 = "@set"))

/-- §3.3 for one node object: "an @id key SHOULD be present as the first entry of the other
properties, right after @context and @type." -/
def idFirst (aliases : List String) (kvs : List (String × Json)) : Bool :=
  match (kvs.map (·.1)).filter (fun k => classify aliases k = .other) with
  | k :: _ => k = "@id"
  | [] => false

mutual
/-- §3.3 over the whole document (node objects only, same exclusions as `requiredOk`). -/
def recommendedOk (R : RemoteAliases) (aliases : List String) : Json → Bool
  | .obj kvs =>
    let al := nodeAliases R aliases kvs
    (!isNodeObject kvs || idFirst al kvs) && recommendedOkE R al kvs
  | .arr xs => recommendedOkL R aliases xs
  | _ => true
/-- Lists. -/
def recommendedOkL (R : RemoteAliases) (aliases : List String) : List Json → Bool
  | [] => true
  | x :: xs => recommendedOk R aliases x && recommendedOkL R aliases xs
/-- Entries. -/
def recommendedOkE (R : RemoteAliases) (aliases : List String) : List (String × Json) → Bool
  | [] => true
  | (k, v) :: kvs =>
    (k = "@context" || k = "@value" || recommendedOk R aliases v) && recommendedOkE R aliases kvs
end

/-- §3.3 SHOULD: required and recommended order both hold. -/
def RecommendedOrder (R : RemoteAliases) (doc : Json) : Prop :=
  requiredOk R [] doc = true ∧ recommendedOk R [] doc = true

instance (R : RemoteAliases) (doc : Json) : Decidable (RecommendedOrder R doc) := by
  unfold RecommendedOrder; infer_instance

/-- §3.3 note "If a processor sees that a document does not adhere to this recommendation, then
it MAY produce a warning": the warnings a processor may produce. -/
def warnings (R : RemoteAliases) (doc : Json) : List String :=
  if recommendedOk R [] doc then [] else ["@id is not the first of the other properties"]

/-! ## §3.5 Streaming document profile -/

/-- §3.5 "The profile URI identifying the streaming document form". -/
def streamingProfile : String := "http://www.w3.org/ns/json-ld#streaming"

/-- §3.5 example: `Accept: application/ld+json;profile=http://www.w3.org/ns/json-ld#streaming`
requests a streaming document. -/
def requestsStreaming (accept : String) : Bool :=
  isInfixL ("profile=" ++ streamingProfile).toList accept.toList ||
  isInfixL ("profile=\"" ++ streamingProfile).toList accept.toList

/-! ## RDF terms and quads (§4, §5) -/

/-- RDF terms. -/
inductive Term where
  | iri (s : String)
  | bnode (n : Nat)
  | lit (s : String)
  deriving DecidableEq, Repr

/-- An RDF quad; `g = none` for the default graph. -/
structure Quad where
  s : Term
  p : String
  o : Term
  g : Option Term
  deriving DecidableEq, Repr

/-! ## §4.2 Recommended triple ordering -/

/-- The quads whose `key` is equal form one contiguous block of the list (for every key). -/
def groupedBy {α : Type} [DecidableEq α] (key : Quad → α) (qs : List Quad) : Bool :=
  let rec go : List Quad → Option α → List α → Bool
    | [], _, _ => true
    | q :: rest, cur, done =>
      let k := key q
      if cur = some k then go rest cur done
      else if done.contains k then false
      else go rest (some k) (match cur with | some c => c :: done | none => done)
  go qs none []

/-- The members of a list satisfying `P` are contiguous. -/
def contiguous (P : Quad → Bool) (qs : List Quad) : Bool :=
  let rec go : List Quad → Nat → Bool
    -- state 0: before the block, 1: inside, 2: after
    | [], _ => true
    | q :: rest, st =>
      if P q then (if st = 2 then false else go rest 1)
      else go rest (if st = 1 then 2 else st)
  go qs 0

/-- §4.2 "1. Group triples with the same named graph." -/
def rec1 (qs : List Quad) : Bool := groupedBy (fun q => q.g) qs
/-- §4.2 "2. Group triples with the same subject." (within a graph: Observation 6) -/
def rec2 (qs : List Quad) : Bool := groupedBy (fun q => (q.g, q.s)) qs
/-- §4.2 "3. Group triples with the same predicate." (for the same graph and subject) -/
def rec3 (qs : List Quad) : Bool := groupedBy (fun q => (q.g, q.s, q.p)) qs
/-- §4.2 "4. Group triples with a given term as named graph together with triples having this
term as subject": for every term that is both, the quads in that graph or with that subject
are contiguous. -/
def rec4 (qs : List Quad) : Bool :=
  let gs := qs.filterMap (·.g)
  gs.all (fun t => !(qs.any (fun q => q.s = t)) ||
    contiguous (fun q => q.g = some t || q.s = t) qs)
/-- §4.2 "5. Group triples with a given term as object with triples having this term as
subject": for every term that is both an object and a subject, the quads with that object or
subject are contiguous. -/
def rec5 (qs : List Quad) : Bool :=
  qs.all (fun q0 => !(qs.any (fun q => q.s = q0.o)) ||
    contiguous (fun q => q.o = q0.o || q.s = q0.o) qs)

/-- §4.2 "An RDF dataset that adheres to at least one of these recommendations is considered
to have a streaming RDF dataset form." -/
def StreamingRdfForm (qs : List Quad) : Prop :=
  rec1 qs = true ∨ rec2 qs = true ∨ rec3 qs = true ∨ rec4 qs = true ∨ rec5 qs = true

instance (qs : List Quad) : Decidable (StreamingRdfForm qs) := by
  unfold StreamingRdfForm; infer_instance

/-- A quad list in which every quad is in the default graph satisfies recommendation 1, so
every RDF graph is "in streaming RDF dataset form" (Observation 5). -/
theorem defaultGraph_rec1 (qs : List Quad) (h : ∀ q ∈ qs, q.g = none) : rec1 qs = true := by
  unfold rec1 groupedBy
  suffices ∀ (l : List Quad), (∀ q ∈ l, q.g = none) →
      groupedBy.go (fun q => q.g) l (some none) [] = true by
    cases qs with
    | nil => rfl
    | cons q rest =>
      simp only [groupedBy.go]
      rw [h q (List.mem_cons_self ..)]
      simp only [reduceCtorEq, if_false, List.contains_nil, Bool.false_eq_true]
      exact this rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
  intro l hl
  induction l with
  | nil => rfl
  | cons q rest ih =>
    simp only [groupedBy.go]
    rw [hl q (List.mem_cons_self ..)]
    simp only [if_true]
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem defaultGraph_streamingForm (qs : List Quad) (h : ∀ q ∈ qs, q.g = none) :
    StreamingRdfForm qs := Or.inl (defaultGraph_rec1 qs h)

/-- Order on terms for the sort of §4.2's note. -/
def Term.key : Term → List Char
  | .iri s => '0' :: s.toList
  | .bnode n => '1' :: showNatL n
  | .lit s => '2' :: s.toList

/-- Lexicographic order on character lists. -/
def lexLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLt as bs else decide (a < b)

/-- Sort key "graph, subject, predicate, object". -/
def Quad.key (q : Quad) : List (List Char) :=
  [match q.g with | none => [] | some t => t.key, q.s.key, q.p.toList, q.o.key]

/-- Lexicographic order on key lists. -/
def lexLtL : List (List Char) → List (List Char) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then lexLtL as bs else lexLt a b

/-- Insertion. -/
def insertQ (q : Quad) : List Quad → List Quad
  | [] => [q]
  | r :: rs => if lexLtL r.key q.key then r :: insertQ q rs else q :: r :: rs

/-- §4.2 note: "sorting all triples (or quads) in the order graph, subject, predicate, object". -/
def sortQuads (qs : List Quad) : List Quad := qs.foldr insertQ []

/-! ## §5.1 Streaming deserialization -/

/-- PARAMETER: JSON-LD IRI expansion of keys and of `@type` / `@id` values (JSON-LD 1.1 API
IRI Expansion, with the active context).  Context processing itself is not modelled here; the
streaming algorithm's point (when each entry can be emitted) does not depend on it. -/
structure Expander where
  key : String → Option String
  typeIri : String → String
  idIri : String → Term

/-- `rdf:type`. -/
def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

/-- Errors of a streaming deserializer. -/
inductive StreamErr where
  /-- §5.1 "an error MUST be thrown with error code "invalid streaming key order"". -/
  | invalidStreamingKeyOrder
  /-- Fuel exhausted (nesting deeper than the fuel). -/
  | tooDeep
  deriving DecidableEq, Repr

/-- Deserializer state: triples emitted so far, next blank node, the largest buffer met. -/
structure DState where
  out : List Quad
  nextB : Nat
  maxBuf : Nat
  deriving Repr

/-- The literal of a scalar value. -/
def scalarLit : Json → Option Term
  | .str s => some (.lit s)
  | .num n => some (.lit (String.ofList (showNumL n)))
  | .bool b => some (.lit (if b then "true" else "false"))
  | _ => none

/-- The values of an entry (arrays flattened one level). -/
def values : Json → List Json
  | .arr xs => xs
  | v => [v]

/-- One node's per-entry processing (§5.1), with fuel for nesting.  Phases: the highest
§3.2 rank seen so far.  `@context` after any other entry, or `@type` after another property,
is "invalid streaming key order".  Entries before `@id` are buffered "until @id is found, or
the node closes (which sets the subject to a fresh blank node)".  Returns the node's subject. -/
def streamNode (E : Expander) (aliases : List String) :
    Nat → Json → DState → Except StreamErr (Option Term × DState)
  | 0, _, _ => .error .tooDeep
  | f + 1, .obj kvs, st =>
    -- emit the triples of one (non-@id) entry for a known subject
    let emit : Term → (String × Json) → DState → Except StreamErr DState := fun subj e st =>
      if classify aliases e.1 = .type then
        .ok { st with out := st.out ++ (values e.2).filterMap (fun v => match v with
          | .str t => some ⟨subj, rdfType, .iri (E.typeIri t), none⟩
          | _ => none) }
      else if e.1 = "@context" then .ok st
      else match E.key e.1 with
        | none => .ok st
        | some pIri =>
          (values e.2).foldl (fun acc v => match acc with
            | .error err => .error err
            | .ok st => match scalarLit v with
              | some l => .ok { st with out := st.out ++ [⟨subj, pIri, l, none⟩] }
              | none => match v with
                | .obj _ => match streamNode E aliases f v st with
                  | .ok (some o, st') => .ok { st' with out := st'.out ++ [⟨subj, pIri, o, none⟩] }
                  | .ok (none, st') => .ok st'
                  | .error err => .error err
                | _ => .ok st) (.ok st)
    let flush : Term → List (String × Json) → DState → Except StreamErr DState :=
      fun s buf st => buf.foldl (fun (acc : Except StreamErr DState) b => match acc with
        | .ok st => emit s b st
        | .error err => .error err) (.ok st)
    -- walk the entries in order
    let rec walk : List (String × Json) → Nat → Option Term → List (String × Json) → DState →
        Except StreamErr (Option Term × List (String × Json) × DState)
      | [], _, subj, buf, st => .ok (subj, buf, st)
      | e :: es, phase, subj, buf, st =>
        let c := classify aliases e.1
        if c.rank < phase then .error .invalidStreamingKeyOrder else
        let phase' := c.rank
        -- the context entry changes the active context (delegated to the expander)
        if e.1 = "@context" then walk es phase' subj buf st else
        if e.1 = "@id" then
          match e.2 with
          | .str i =>
            let s := E.idIri i
            -- flush the buffer now that the subject is known
            match flush s buf st with
            | .ok st' => walk es phase' (some s) [] st'
            | .error err => .error err
          | _ => walk es phase' subj buf st
        else match subj with
          | some s => match emit s e st with
            | .ok st' => walk es phase' subj buf st'
            | .error err => .error err
          | none =>
            let buf' := buf ++ [e]
            walk es phase' subj buf' { st with maxBuf := max st.maxBuf buf'.length }
    match walk kvs 0 none [] st with
    | .ok (some s, _, st') => .ok (some s, st')
    | .ok (none, buf, st') =>
      let b := Term.bnode st'.nextB
      let st'' := { st' with nextB := st'.nextB + 1 }
      match flush b buf st'' with
      | .ok st3 => .ok (some b, st3)
      | .error err => .error err
    | .error err => .error err
  | f + 1, .arr xs, st =>
    xs.foldl (fun (acc : Except StreamErr (Option Term × DState)) x => match acc with
      | .ok (_, st) => streamNode E aliases f x st
      | .error err => .error err) (.ok (none, st))
  | _ + 1, _, st => .ok (none, st)

/-- Deserialize a document in a streaming manner (top-level node object or array of them). -/
def streamDeserialize (E : Expander) (aliases : List String) (fuel : Nat) (doc : Json) :
    Except StreamErr DState :=
  match streamNode E aliases fuel doc ⟨[], 0, 0⟩ with
  | .ok (_, st) => .ok st
  | .error e => .error e

/-- §5.1 "A streaming deserializer MUST assume that the required key ordering ... is present.
If a different order is detected, an error MUST be thrown": the clause, as a property of a
deserializer (any function from documents to results). -/
def ThrowsOnBadOrder (R : RemoteAliases)
    (deser : Json → Except StreamErr DState) : Prop :=
  ∀ doc, requiredOk R [] doc = false → deser doc = .error .invalidStreamingKeyOrder

/-! ## §5.2 Streaming serialization -/

/-- The JSON-LD form of an object term. -/
def termJson : Term → Json
  | .iri s => .obj [("@id", .str s)]
  | .bnode n => .obj [("@id", .str ("_:b" ++ String.ofList (showNatL n)))]
  | .lit s => .str s

/-- The `@id` string of a subject or graph term. -/
def termId : Term → String
  | .iri s => s
  | .bnode n => "_:b" ++ String.ofList (showNatL n)
  | .lit s => s

/-- The node object for one triple; an `rdf:type` triple with an IRI object is written with
`@type`, placed before `@id` as §3.2 requires. -/
def tripleNode (q : Quad) : Json :=
  match q.o with
  | .iri t => if q.p = rdfType then .obj [("@type", .str t), ("@id", .str (termId q.s))]
              else .obj [("@id", .str (termId q.s)), (q.p, termJson q.o)]
  | _ => .obj [("@id", .str (termId q.s)), (q.p, termJson q.o)]

/-- §5.2 "As a basis, a streaming serializer can produce an array of node objects or graph
objects, each one representing a single RDF triple/quad." -/
def serializeBase (qs : List Quad) : Json :=
  .arr (qs.map (fun q => match q.g with
    | none => tripleNode q
    | some g => .obj [("@id", .str (termId g)), ("@graph", .arr [tripleNode q])]))

/-- Group consecutive elements with the same key. -/
def runs {α β : Type} [DecidableEq β] (key : α → β) : List α → List (β × List α)
  | [] => []
  | x :: xs =>
    match runs key xs with
    | (k, ys) :: rest => if key x = k then (k, x :: ys) :: rest else (key x, [x]) :: (k, ys) :: rest
    | [] => [(key x, [x])]

/-- One subject's node object from a run of its quads (non-type predicates; consecutive equal
predicates become an array, §4.3.3). -/
def subjectNode (s : Term) (qs : List Quad) : Json :=
  let props := (runs (fun q => q.p) qs).map (fun r => match r.2 with
    | [q] => (r.1, termJson q.o)
    | qs => (r.1, .arr (qs.map (fun q => termJson q.o))))
  .obj (("@id", .str (termId s)) :: props)

/-- §5.2 optimisations "dependent on the surrounding triples": consecutive quads of the same
graph share one `@graph` block (§4.3.1), consecutive quads of the same subject share one node
object (§4.3.2), consecutive values of the same predicate one array (§4.3.3).  The
graph-subject merge (§4.3.4) and nesting (§4.3.5) are not implemented. -/
def serializeGrouped (qs : List Quad) : Json :=
  .arr ((runs (fun q => q.g) qs).flatMap (fun gr =>
    let nodes := (runs (fun q => q.s) gr.2).map (fun sr => subjectNode sr.1 sr.2)
    match gr.1 with
    | none => nodes
    | some g => [.obj [("@id", .str (termId g)), ("@graph", .arr nodes)]]))

end Owl2Verify.SemWeb.Full.JsonLdExtras.Streaming
