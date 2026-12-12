import Owl2Verify.SemWeb.Full.SparqlResults.Core

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.Json

  SPARQL 1.1 Query Results JSON Format, W3C Recommendation 21 March 2013.

  Modelling: a JSON value tree (`Json`, RFC 4627) is the "abstract document"; objects are
  ORDERED association lists (so duplicate keys and key order survive).  JSON text parsing and
  printing is a PARAMETER (`JsonCodec`).  `toJson` and `fromJson` are executable.
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-- RFC 4627 number grammar: `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?`. -/
def jsonExp : List Char → Bool
  | [] => true
  | e :: r =>
    if e = 'e' ∨ e = 'E' then
      let r' := match r with | '+' :: x => x | '-' :: x => x | _ => r
      !(r'.takeWhile Char.isDigit).isEmpty && (r'.dropWhile Char.isDigit).isEmpty
    else false

def jsonFrac : List Char → Bool
  | '.' :: r => !(r.takeWhile Char.isDigit).isEmpty && jsonExp (r.dropWhile Char.isDigit)
  | r => jsonExp r

def jsonNumberChars (cs : List Char) : Bool :=
  match (match cs with | '-' :: r => r | _ => cs) with
  | '0' :: r => jsonFrac r
  | c :: r => if c.isDigit then jsonFrac (r.dropWhile Char.isDigit) else false
  | [] => false

/-- Lexemes of RFC 4627 numbers. -/
def isJsonNumber (s : String) : Bool := jsonNumberChars s.toList

/-- JSON values (RFC 4627).  Numbers carry a proof that the lexeme is a JSON number. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (lex : String) (h : isJsonNumber lex = true)
  | str (s : String)
  | arr (l : List Json)
  | obj (kv : List (String × Json))

/-- First member with the given key. -/
def Json.get : List (String × Json) → String → Option Json
  | [], _ => none
  | (k, j) :: r, key => if k = key then some j else Json.get r key

/-! ## Serialiser: 3.2.2 (RDF terms), 3.1, 3.2.1, 4 -/

/-- 3.2.2 "Encoding RDF terms": IRI, blank node, literal (plain / language / datatype). -/
def termToJson : Term → Json
  | .iri i => .obj [("type", .str "uri"), ("value", .str i)]
  | .bnode b => .obj [("type", .str "bnode"), ("value", .str b)]
  | .lit s .plain => .obj [("type", .str "literal"), ("value", .str s)]
  | .lit s (.lang l) => .obj [("type", .str "literal"), ("value", .str s), ("xml:lang", .str l)]
  | .lit s (.typed d) => .obj [("type", .str "literal"), ("value", .str s), ("datatype", .str d)]

/-- 3.2.1: a solution is an object whose keys are the bound variables. -/
def solutionToJson (μ : Solution) : Json := .obj (μ.map (fun p => (p.1, termToJson p.2)))

/-- 3.1.2 and 4.1.1: the optional `link` member (omitted when there is no link). -/
def linkMember (links : List String) : List (String × Json) :=
  if links = [] then [] else [("link", .arr (links.map Json.str))]

/-- 3.1 head of a SELECT result (`vars` and `link`). -/
def selectHeadToJson (h : Header) : Json :=
  .obj (("vars", .arr (h.vars.map Json.str)) :: linkMember h.links)

/-- 4.1 head of an ASK result (only `link`). -/
def askHeadToJson (h : Header) : Json := .obj (linkMember h.links)

/-- 2: the top-level object. -/
def toJson (d : SrDoc) : Json :=
  match d.body with
  | .bindings sols =>
    .obj [("head", selectHeadToJson d.head),
          ("results", .obj [("bindings", .arr (sols.map solutionToJson))])]
  | .boolean b => .obj [("head", askHeadToJson d.head), ("boolean", .bool b)]

/-! ## Reader -/

def Json.asStr : Json → Option String
  | .str s => some s
  | _ => none

/-- 3.2.2 decoding.  A literal with both `xml:lang` and `datatype` is rejected. -/
def termFromJson : Json → Option Term
  | .obj kv =>
    match Json.get kv "type", Json.get kv "value" with
    | some (.str "uri"), some (.str v) => some (.iri v)
    | some (.str "bnode"), some (.str v) => some (.bnode v)
    | some (.str "literal"), some (.str v) =>
      match Json.get kv "xml:lang", Json.get kv "datatype" with
      | none, none => some (.lit v .plain)
      | some (.str l), none => some (.lit v (.lang l))
      | none, some (.str d) => some (.lit v (.typed d))
      | _, _ => none
    | _, _ => none
  | _ => none

def pairFromJson (p : String × Json) : Option (String × Term) :=
  match termFromJson p.2 with
  | none => none
  | some t => some (p.1, t)

def solutionFromJson : Json → Option Solution
  | .obj kv => mapOpt pairFromJson kv
  | _ => none

/-- Reads `link` (absent = no links). -/
def linksFromJson (kv : List (String × Json)) : Option (List String) :=
  match Json.get kv "link" with
  | none => some []
  | some (.arr l) => mapOpt Json.asStr l
  | some _ => none

/-- Reads `vars` (absent = `none`). -/
def varsFromJson (kv : List (String × Json)) : Option (Option (List String)) :=
  match Json.get kv "vars" with
  | none => some none
  | some (.arr l) => match mapOpt Json.asStr l with
    | none => none
    | some vs => some (some vs)
  | some _ => none

/-- Reader.  Required: `head` (object) and exactly one of `results` (object with `bindings`
array; then `vars` required) or `boolean` (a JSON boolean).  Other members of the top-level
object ("Other keys ... may be present in the JSON Results Object but are not defined by this
specification") are ignored; so are other members of `results` (3.2 says it has "a single key",
`JsonConforms` checks that; the reader is lenient).  An ASK head may carry `vars`: section 4.1
names only `link` but forbids nothing, so the reader keeps the names it finds (review NSPF-39;
the first version rejected a nonempty `vars`, a choice the text does not support). -/
def fromJson : Json → Option SrDoc
  | .obj kv =>
    match Json.get kv "head" with
    | some (.obj hkv) =>
      match linksFromJson hkv, varsFromJson hkv with
      | some ls, some vs =>
        match Json.get kv "results", Json.get kv "boolean" with
        | some (.obj rkv), none =>
          match vs, Json.get rkv "bindings" with
          | some vars, some (.arr bs) =>
            match mapOpt solutionFromJson bs with
            | none => none
            | some sols => some ⟨⟨vars, ls⟩, .bindings sols⟩
          | _, _ => none
        | none, some (.bool b) =>
          some ⟨⟨vs.getD [], ls⟩, .boolean b⟩
        | _, _ => none
      | _, _ => none
    | _ => none
  | _ => none

/-- 3.2: "The value of the "results" member is an object with a single key, "bindings"." -/
def resultsSingleKey : Json → Bool
  | .obj kv => match Json.get kv "results" with
    | some (.obj [("bindings", _)]) => true
    | some _ => false
    | none => true
  | _ => true

/-- The JSON well-formedness conditions on the abstract document: 3.2.1 "Each variable name
that appears as a key within the "bindings" array will have appeared in the "vars" array" and
each key once per object.  (Unlike `SrDoc.WF`, nothing is required of an ASK head: the XML rule
"variable must not be present" has no JSON counterpart.) -/
def SrDoc.JsonWF (d : SrDoc) : Prop :=
  match d.body with
  | .bindings sols => ∀ μ ∈ sols, Solution.WF d.head.vars μ
  | .boolean _ => True

theorem SrDoc.WF.jsonWF {d : SrDoc} (h : d.WF) : d.JsonWF := by
  obtain ⟨_, h2⟩ := h
  unfold SrDoc.JsonWF
  exact h2

/-- The JSON value conforms to the format of sections 2-4: it is read by `fromJson` as a
well-formed document, and its `results` object has the single key `bindings`. -/
def JsonConforms (j : Json) : Prop :=
  ∃ d, fromJson j = some d ∧ d.JsonWF ∧ resultsSingleKey j = true

/-! ## JSON text: a parameter -/

/-- Parameter (RFC 4627 syntax; section 6 "identical to application/json"). -/
structure JsonCodec where
  print : Json → String
  parse : String → Option Json
  parse_print : ∀ j, parse (print j) = some j

/-! ## Round trip -/

theorem get_cons_ne {k key : String} {j : Json} {r : List (String × Json)} (h : k ≠ key) :
    Json.get ((k, j) :: r) key = Json.get r key := by
  simp [Json.get, h]

theorem termFromJson_termToJson (t : Term) : termFromJson (termToJson t) = some t := by
  cases t with
  | iri i => simp [termToJson, termFromJson, Json.get]
  | bnode b => simp [termToJson, termFromJson, Json.get]
  | lit s k =>
    cases k with
    | plain => simp [termToJson, termFromJson, Json.get]
    | lang l => simp [termToJson, termFromJson, Json.get]
    | typed d => simp [termToJson, termFromJson, Json.get]

theorem solutionFromJson_solutionToJson (μ : Solution) :
    solutionFromJson (solutionToJson μ) = some μ := by
  have := mapOpt_map_id' pairFromJson (fun p : String × Term => (p.1, termToJson p.2)) μ
    (fun p _ => by simp [pairFromJson, termFromJson_termToJson])
  simpa [solutionFromJson, solutionToJson] using this
where
  mapOpt_map_id' {α β : Type} (f : β → Option α) (g : α → β) (l : List α)
      (hf : ∀ a ∈ l, f (g a) = some a) : mapOpt f (l.map g) = some l := by
    have := mapOpt_map f g l id hf
    simpa using this

theorem mapOpt_str (l : List String) : mapOpt Json.asStr (l.map Json.str) = some l := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [mapOpt, Json.asStr, ih]

theorem linksFromJson_linkMember (ls : List String) :
    linksFromJson (linkMember ls) = some ls := by
  by_cases h : ls = []
  · subst h; simp [linkMember, linksFromJson, Json.get]
  · simp [linkMember, h, linksFromJson, Json.get, mapOpt_str]

theorem linksFromJson_vars (x : Json) (ls : List String) :
    linksFromJson (("vars", x) :: linkMember ls) = some ls := by
  have : Json.get (("vars", x) :: linkMember ls) "link" = Json.get (linkMember ls) "link" :=
    get_cons_ne (by decide)
  have h2 := linksFromJson_linkMember ls
  unfold linksFromJson at h2 ⊢
  rw [this]; exact h2

theorem fromJson_toJson (d : SrDoc) (hd : d.BooleanHeadOk) : fromJson (toJson d) = some d := by
  obtain ⟨⟨vars, links⟩, b⟩ := d
  cases b with
  | bindings sols =>
    have hs : mapOpt solutionFromJson (sols.map solutionToJson) = some sols := by
      have := mapOpt_map solutionFromJson solutionToJson sols id
        (fun μ _ => solutionFromJson_solutionToJson μ)
      simpa using this
    have hv : varsFromJson (("vars", Json.arr (vars.map Json.str)) :: linkMember links)
        = some (some vars) := by
      simp [varsFromJson, Json.get, mapOpt_str]
    simp [toJson, fromJson, selectHeadToJson, linksFromJson_vars, hv, Json.get, hs]
  | boolean v =>
    have hv : vars = [] := hd
    subst hv
    have hv : varsFromJson (linkMember links) = some none := by
      by_cases h : links = []
      · subst h; simp [varsFromJson, linkMember, Json.get]
      · simp [varsFromJson, linkMember, h, Json.get]
    simp [toJson, fromJson, askHeadToJson, linksFromJson_linkMember, hv, Json.get]

/-- Text-level round trip for any JSON codec. -/
theorem json_text_roundtrip (C : JsonCodec) (d : SrDoc) (hd : d.BooleanHeadOk) :
    (C.parse (C.print (toJson d))).bind fromJson = some d := by
  rw [C.parse_print]
  exact fromJson_toJson d hd

/-- The serialiser's output conforms to the format whenever the document is well-formed. -/
theorem toJson_conforms (d : SrDoc) (hd : d.WF) : JsonConforms (toJson d) := by
  refine ⟨d, fromJson_toJson d hd.1, hd.jsonWF, ?_⟩
  obtain ⟨h, b⟩ := d
  cases b <;> simp [toJson, resultsSingleKey, Json.get]

end Owl2Verify.SemWeb.Full.SparqlResults
