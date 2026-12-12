import Owl2Verify.SemWeb.Full.ActivityStreams.Model
/-!
# Activity Streams 2.0: processing rules for consumers and intermediaries

* Core 5 and 9.2.2: consumers ignore extensions and inapplicable properties (`consumerView`).
* Core 4.7 and 4.7.1: the natural language values of a property, with the default language of
  the context (`nlValues`).
* Core 4.1.1: a text representation with fallbacks (`textRepresentation`; the document asks for
  "fallback strategies" without fixing one, so the order used here is a stated choice).
* Core 4.7.2: the base direction of a natural language value (`baseDirection`), with the Unicode
  bidirectional character classes as a parameter.
* Core 4.6.1: reconstructing the items of a paged collection by following `next` from `first`
  or `prev` from `last` (`collectForward`, `collectBackward`).
* Vocab 5.1: audience targeting; intermediaries remove `bto` and `bcc` (`redistribute`).
* Core 5.2: re-serialization of extensions after JSON-LD expansion (`reserializeKeys`).
* Core Appendix B: processing Activity Streams 1.0 documents (`as1ToAs2`).
* Vocab 5.5: the inverse activity pairs (data).
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-! ## Core 5 / 9.2.2: the consumer's view -/

/-- Core 5: "Consuming implementations that encounter unfamiliar extensions MUST NOT stop
processing or signal an error and MUST continue processing the items as if those properties were
not present." The view keeps `@context` and the keys read as vocabulary properties, recursively
(fuel = nesting depth). It is a total function: processing never stops. -/
def consumerView (c : Ctx) : Nat → Json → Json
  | 0, j => j
  | n + 1, j =>
    match j with
    | .obj kvs =>
      .obj ((kvs.filter (fun kv => kv.1 == "@context" ||
          (match resolveKey c kv.1 with
           | some (iri, _) => (termOfIri iri).isSome
           | none => false))).map (fun kv => (kv.1, consumerView c n kv.2)))
    | .arr xs => .arr (xs.map (consumerView c n))
    | v => v

/-- Every top-level key of the consumer's view is `@context` or a vocabulary property. -/
theorem consumerView_keys (c : Ctx) (n : Nat) (kvs : List (String × Json)) :
    (consumerView c (n + 1) (.obj kvs)).keys.all (fun k => k == "@context" ||
      (match resolveKey c k with
       | some (iri, _) => (termOfIri iri).isSome
       | none => false)) = true := by
  simp only [consumerView, Json.keys, List.map_map, List.all_map]
  rw [List.all_eq_true]
  intro x hx
  have := (List.mem_filter.mp hx).2
  simpa using this

/-! ## Core 4.7: natural language values -/

/-- The values of a natural language property `t` (`name`, `summary`, `content`) of a node, with
their language: the string form takes the default language of the context (Core 4.7.1, "the
@language property MAY be used within a @context to identify the default language"), the map form
its keys. -/
def nlValues (c : Ctx) (j : Json) (t : Term) : List (Option String × String) :=
  match j with
  | .obj kvs => (readKeys c kvs).flatMap (fun r =>
      if r.2.2.2.2 != some t then []
      else if isLangContainer r.2.2.2.1 then
        match r.2.1 with
        | .obj m => m.filterMap (fun kv => match kv.2 with
            | .str s => some (some kv.1, s)
            | _ => none)
        | _ => []
      else (Json.flat r.2.1).filterMap (fun v => match v with
        | .str s => some (c.lang, s)
        | _ => none))
  | _ => []

/-- Core 4.7: "The special language tag "und" can be used within the object form to explicitly
identify a value whose language is unknown or undetermined." -/
def undetermined (l : Option String) : Bool := l.isNone || l == some "und"

/-! ## Core 4.1.1: text representation -/

/-- Core 4.1.1: "The name property SHOULD be derived from input by the creator or another user. The
summary property SHOULD be used as a fallback text representation". The strategy here: a `name`
in the wanted language, else any `name`, else a `summary` in the wanted language, else any
`summary`, else none ("Consumer implementations SHOULD have fallback strategies"). -/
def textRepresentation (c : Ctx) (lang : String) (j : Json) : Option String :=
  let pick (t : Term) : Option String :=
    match (nlValues c j t).find? (fun p => p.1 == some lang) with
    | some p => some p.2
    | none => (nlValues c j t).head?.map (·.2)
  match pick .name with
  | some s => some s
  | none => pick .summary

/-! ## Core 4.7.2: bidirectional text -/

/-- Unicode bidirectional character types that matter for the base direction (UAX #9 rule P2). -/
inductive BidiCls where
  | L
  | R
  | AL
  | other
deriving DecidableEq, Repr

/-- A small instance of the Bidi_Class table: Hebrew block R, Arabic blocks AL, ASCII letters and
Latin-1/Latin Extended letters L. The full table is [BIDI]'s and is a parameter of
`baseDirection`. -/
def bidiDefault (ch : Char) : BidiCls :=
  let n := ch.toNat
  if 0x0590 ≤ n && n ≤ 0x05FF then .R
  else if (0x0600 ≤ n && n ≤ 0x06FF) || (0x0750 ≤ n && n ≤ 0x077F) then .AL
  else if isAlpha ch || (0x00C0 ≤ n && n ≤ 0x024F && n != 0x00D7 && n != 0x00F7) then .L
  else .other

/-- Base direction. -/
inductive Dir where
  | ltr
  | rtl
deriving DecidableEq, Repr

/-- UAX #9 P2/P3: the first strong character, skipping characters between an isolate initiator
(U+2066, U+2067, U+2068) and its matching PDI (U+2069), and (Core 4.7.2) "not contained within a
markup tag". `depth` counts open isolates, `inTag` is inside `<...>`. -/
def firstStrong (bc : Char → BidiCls) : Nat → Bool → List Char → Option Dir
  | _, _, [] => none
  | depth, inTag, ch :: rest =>
    let n := ch.toNat
    if inTag then firstStrong bc depth (ch != '>') rest
    else if ch == '<' then firstStrong bc depth true rest
    else if n == 0x2066 || n == 0x2067 || n == 0x2068 then firstStrong bc (depth + 1) false rest
    else if n == 0x2069 then firstStrong bc (depth - 1) false rest
    else if depth > 0 then firstStrong bc depth false rest
    else match bc ch with
      | .L => some .ltr
      | .R | .AL => some .rtl
      | .other => firstStrong bc depth false rest

/-- Does `p` occur in `s`? -/
def infixOf (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || infixOf p cs

/-- HTML directional markup: the first tag carries `dir="rtl"` or `dir="ltr"`. -/
def markupDir (s : String) : Option Dir :=
  match s.toList with
  | '<' :: rest =>
    let tag := rest.takeWhile (· != '>')
    if infixOf "dir=\"rtl\"".toList tag then some .rtl
    else if infixOf "dir=\"ltr\"".toList tag then some .ltr
    else none
  | _ => none

/-- Core 4.7.2: consumers "SHOULD identify the base direction of any given natural language value
by either scanning the text for the first strong directional character not contained within a
markup tag; or by utilizing directional markup where provided"; publishers may prefix "an
appropriate Unicode bidirectional control character" (U+200E LRM, U+200F RLM, U+061C ALM). "The
default base direction of an Activity Streams 2.0 document is Left-to-Right." -/
def baseDirection (bc : Char → BidiCls) (s : String) : Dir :=
  match s.toList with
  | ch :: _ =>
    if ch.toNat == 0x200F || ch.toNat == 0x061C then .rtl
    else if ch.toNat == 0x200E then .ltr
    else match markupDir s with
      | some d => d
      | none => (firstStrong bc 0 false s.toList).getD .ltr
  | [] => .ltr

/-- The seven rows of the table of Core 4.7.2 (values as JSON-decoded strings; the fifth row's
closing tag is written `>/p>` in the table and is kept). -/
theorem bidi_table :
    baseDirection bidiDefault "פעילות הבינאום, W3C" = .rtl ∧
    baseDirection bidiDefault "The document was titled, '⁧פעילות הבינאום, W3C⁩'" = .ltr ∧
    baseDirection bidiDefault "‏HTML היא שפת סימון" = .rtl ∧
    baseDirection bidiDefault "‎'سلام' is hello in Persian." = .ltr ∧
    baseDirection bidiDefault "<p dir=\"rtl\">HTML היא שפת סימון>/p>" = .rtl ∧
    baseDirection bidiDefault "<p>פעילות הבינאום, W3C</p>" = .rtl ∧
    baseDirection bidiDefault "<p title=\"سلام\">Hello</p>" = .ltr := by decide +kernel

/-! ## Core 4.6.1: collection paging -/

/-- The member items of a page or collection: values of `items` or `orderedItems`. -/
def pageItems (c : Ctx) (j : Json) : List Json :=
  match j with
  | .obj kvs => (readKeys c kvs).flatMap (fun r => if r.2.2.2.2 == some .items then Json.flat r.2.1 else [])
  | _ => []

/-- The reference held by a paging property (`first`, `next`, ...): its `id`, whether the value
is an IRI string, an embedded page or a Link (whose `href` is used). -/
def pageRef (c : Ctx) (j : Json) (t : Term) : Option String :=
  match j with
  | .obj kvs =>
    match (readKeys c kvs).find? (fun r => r.2.2.2.2 == some t) with
    | some r =>
      match Json.flat r.2.1 with
      | v :: _ =>
        if isLinkNode Config.std c v then
          match v.get? "href" with | some (.str s) => some s | _ => none
        else v.idOf
      | [] => none
    | none => none
  | _ => none

/-- A store of dereferenceable pages (id ↦ page); dereferencing is HTTP and is modelled by the
store. -/
abbrev PageStore := List (String × Json)

/-- Core 4.6.1: "navigate to the first (or last) page in the sequence then recursively follow the
next (or prev) link until all pages have been processed". Fuel bounds the number of pages (a
cycle of pages would otherwise not terminate). -/
def followPages (c : Ctx) (st : PageStore) (dir : Term) : Nat → Option String → List (List Json)
  | 0, _ => []
  | _, none => []
  | n + 1, some id =>
    match (st.find? (fun p => p.1 == id)).map (·.2) with
    | some page => pageItems c page :: followPages c st dir n (pageRef c page dir)
    | none => []

/-- Items in page order, starting from `first` and following `next`. -/
def collectForward (c : Ctx) (st : PageStore) (fuel : Nat) (coll : Json) : List Json :=
  (followPages c st .next fuel (pageRef c coll .first)).flatten

/-- Pages from `last` following `prev`; the page sequence is reversed to give document order. -/
def collectBackward (c : Ctx) (st : PageStore) (fuel : Nat) (coll : Json) : List Json :=
  (followPages c st .prev fuel (pageRef c coll .last)).reverse.flatten

/-! ## Vocab 5.1: audience targeting -/

/-- Vocab 5.1: "every Object has both a Primary and Secondary audience"; the notes of `to`, `bto`,
`cc`, `bcc` (as corrected by the errata): public primary, private primary, public secondary,
private secondary. -/
def audienceOf : Term → Option (Bool × Bool)   -- (primary?, public?)
  | .to => some (true, true)
  | .bto => some (true, false)
  | .cc => some (false, true)
  | .bcc => some (false, false)
  | _ => none

/-- The members of an audience of a node (references or embedded nodes' ids). -/
def audience (c : Ctx) (j : Json) (primary : Bool) : List String :=
  match j with
  | .obj kvs => (readKeys c kvs).flatMap (fun r => match r.2.2.2.2 with
      | some t => match audienceOf t with
        | some (p, _) => if p == primary then (Json.flat r.2.1).filterMap Json.idOf else []
        | none => []
      | none => [])
  | _ => []

/-- Vocab 5.1: "When an intermediary receives an object containing these properties, it MUST remove
those values prior to redistributing the object", while "the intermediary SHOULD redistribute that
object with the values of those fields [to, cc] intact". Keys read as `bto` or `bcc` are removed at
every level (fuel = nesting depth); everything else is kept. -/
def redistribute (c : Ctx) : Nat → Json → Json
  | 0, j => j
  | n + 1, j =>
    match j with
    | .obj kvs =>
      .obj ((kvs.filter (fun kv => match resolveKey c kv.1 with
          | some (iri, _) => !(termOfIri iri == some .bto || termOfIri iri == some .bcc)
          | none => true)).map (fun kv => (kv.1, redistribute c n kv.2)))
    | .arr xs => .arr (xs.map (redistribute c n))
    | v => v

/-- After `redistribute` no top-level key reads as `bto` or `bcc`. -/
theorem redistribute_removes (c : Ctx) (n : Nat) (kvs : List (String × Json)) :
    (redistribute c (n + 1) (.obj kvs)).keys.all (fun k => match resolveKey c k with
      | some (iri, _) => !(termOfIri iri == some .bto || termOfIri iri == some .bcc)
      | none => true) = true := by
  simp only [redistribute, Json.keys, List.map_map, List.all_map]
  rw [List.all_eq_true]
  intro x hx
  have := (List.mem_filter.mp hx).2
  simpa using this

/-! ## Core 5.2: re-serialization of extensions -/

/-- Compaction of an expanded IRI to a key (JSON-LD-API 6.5 IRI Compaction, the cases of Core
5.2): a term of the context with that IRI and no container, else the `@vocab`-relative suffix,
else the IRI itself. Keywords compact to their alias. -/
def compactKey (c : Ctx) (iri : String) : String :=
  match c.terms.find? (fun p => !p.2.isNull && p.2.container.isNone && expandIri c true p.1 == iri) with
  | some p => p.1
  | none =>
    match c.vocab.bind (fun v => dropPrefix? v iri) with
    | some s => if s.isEmpty then iri else s
    | none => iri

/-- Core 5.2: the keys of a node after JSON-LD expansion with the document's context and
compaction with context `out`: undefined keys become `_:` blank nodes on expansion (`@vocab` is
`_:` in the normative context) and come back unchanged; keys defined only in the document's local
context come back as full IRIs unless `out` defines them. The order of keys is kept. -/
def reserializeKeys (out : Ctx) (doc : Json) : List String :=
  let c := activeContext noRemote doc
  doc.keys.filter (· != "@context") |>.map (fun k => compactKey out (expandIri c true k))

/-- Core Example 30. -/
def ex30 : Json :=
  .obj [("@context", .arr [.str "https://www.w3.org/ns/activitystreams", .obj [("foo", .str "http://example.org/foo")]]),
    ("type", .str "Note"), ("content", .str "This is a simple note"), ("foo", .num ⟨123, 0⟩), ("bar", .num ⟨321, 0⟩)]

/-- Core 5.2: reserializing Example 30 with the normative context gives the keys of Example 31
(`type`, `content`, `http://example.org/foo`, `bar`); preserving the original context ("SHOULD
preserve the original @context used when performing the JSON-LD expansion, then reuse that when
reserializing") gives back the original keys. -/
theorem reserialize_example30 :
    reserializeKeys normative ex30 = ["type", "content", "http://example.org/foo", "bar"] ∧
    reserializeKeys (activeContext noRemote ex30) ex30 = ["type", "content", "foo", "bar"] := by
  decide +kernel

/-! ## Core Appendix B: Activity Streams 1.0 -/

/-- Core Appendix B: converting AS1 to AS2: `objectType` and `verb` are aliases for `@type`
(written `type`), `displayName` is an alias for `name`, `title` is kept as an extension, and the
verb `post` becomes `Create` without a `target` and `Add` with one. Applied recursively (fuel). -/
def as1ToAs2 : Nat → Json → Json
  | 0, j => j
  | n + 1, j =>
    match j with
    | .obj kvs =>
      let hasTarget := j.has "target"
      .obj (kvs.map (fun kv =>
        if kv.1 == "objectType" then ("type", as1ToAs2 n kv.2)
        else if kv.1 == "verb" then
          ("type", match kv.2 with
            | .str "post" => .str (if hasTarget then "Add" else "Create")
            | v => v)
        else if kv.1 == "displayName" then ("name", as1ToAs2 n kv.2)
        else (kv.1, as1ToAs2 n kv.2)))
    | .arr xs => .arr (xs.map (as1ToAs2 n))
    | v => v

/-- The string held by an optional JSON value. -/
def strVal : Option Json → Option String
  | some (.str s) => some s
  | _ => none

/-- Appendix B: "post" with a target is Add, without one Create; `displayName` becomes `name`. -/
theorem as1_post :
    ((as1ToAs2 3 (.obj [("verb", .str "post"), ("target", .str "http://example.org/blog/"),
      ("object", .obj [("objectType", .str "article"), ("displayName", .str "Hi")])])).get? "type" |> strVal) =
      some "Add" ∧
    ((as1ToAs2 3 (.obj [("verb", .str "post"), ("object", .str "http://example.org/x")])).get? "type" |> strVal) =
      some "Create" ∧
    strVal (((as1ToAs2 3 (.obj [("object", .obj [("displayName", .str "Hi")])])).get? "object").bind
      (·.get? "name")) = some "Hi" := by decide +kernel

/-- An AS1 document converted is free of the reserved AS1 terms `displayName`, `verb`,
`objectType` (`title` stays, as an extension). -/
theorem as1_converted_no_reserved :
    mustOf (as1ToAs2 3 (.obj [("@context", .str nsHttps), ("verb", .str "post"),
      ("actor", .obj [("objectType", .str "person"), ("displayName", .str "Martin")]),
      ("object", .str "http://example.org/foo.jpg")])) = [] := by decide +kernel

/-! ## Vocab mediaType and units: defaults -/

/-- Vocab `mediaType`: "When used on an Object, identifies the MIME media type of the value of the
content property. If not specified, the content property is assumed to contain text/html
content." (Vocab `content`: "By default, the value of content is HTML.") -/
def contentMediaType (c : Ctx) (j : Json) : String :=
  match j with
  | .obj kvs =>
    match (readKeys c kvs).find? (fun r => r.2.2.2.2 == some .mediaType) with
    | some r => match r.2.1 with | .str s => s | _ => "text/html"
    | none => "text/html"
  | _ => "text/html"

/-- Vocab `units`, `altitude`, `radius`: "If not specified, the default is assumed to be "m"
indicating meters." -/
def effectiveUnits (c : Ctx) (j : Json) : String :=
  match j with
  | .obj kvs =>
    match (readKeys c kvs).find? (fun r => r.2.2.2.2 == some .units) with
    | some r => match r.2.1 with | .str s => s | _ => "m"
    | none => "m"
  | _ => "m"

theorem defaults :
    contentMediaType normative (.obj [("type", .str "Note"), ("content", .str "<p>x</p>")]) = "text/html" ∧
    contentMediaType normative (.obj [("mediaType", .str "text/markdown")]) = "text/markdown" ∧
    effectiveUnits normative (.obj [("type", .str "Place"), ("radius", .num ⟨15, 0⟩)]) = "m" ∧
    effectiveUnits normative (.obj [("units", .str "miles")]) = "miles" := by decide +kernel

/-! ## Vocab 5.5: inverse activities -/

/-- Vocab 5.5: "Several of the core Activity types are defined as natural inversions of one
another" (Accept/Reject, Arrive/Leave, Join/Leave, Create/Delete, Like/Dislike); "these types of
activities are semantically distinct from one another and have no direct relationship on the
other". -/
def inversePairs : List (Cls × Cls) :=
  [(.Accept, .Reject), (.Arrive, .Leave), (.Join, .Leave), (.Create, .Delete), (.Like, .Dislike)]

/-- None of the pairs is related by "Extends" (they are semantically distinct). -/
theorem inverse_pairs_distinct :
    inversePairs.all (fun p => !subClassOf p.1 p.2 && !subClassOf p.2 p.1) = true := by decide

end Owl2Verify.SemWeb.Full.ActivityStreams
