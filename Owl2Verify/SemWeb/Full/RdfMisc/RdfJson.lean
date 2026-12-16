/-!
  Owl2Verify.SemWeb.Full.RdfMisc.RdfJson

  RDF 1.1 JSON Alternate Serialization (RDF/JSON), W3C Working Group Note, 7 November 2013:
  JSON values as a Lean datatype, the structure of an RDF/JSON document (Section 3) as a
  decidable well-formedness check, a total parser from JSON values to RDF graphs, the
  serialization algorithm of Section 4, and the round-trip theorem: for every well-formed
  RDF graph, parsing the serialization gives back the same set of triples.

  Modelling notes.
  * JSON (RFC 4627) is a datatype `JVal`; JSON text (characters, escapes, whitespace) is not
    parsed.  Numbers are `m × 10^e`; they never occur in RDF/JSON.  Objects are lists of
    members, so duplicate keys can be represented and rejected.
  * RDF terms are local (`JTerm`): IRIs, blank nodes with their string labels (RDF/JSON keeps
    labels), literals with lexical form, datatype IRI and optional language tag
    (RDF 1.1: a language-tagged literal has datatype `rdf:langString`).
  * IRI syntax (RFC 3987) is a parameter `IriCheck`; its only assumed property is that no
    IRI begins with `_:` (an IRI starts with a scheme, which starts with a letter).
  * Section 3 is marked non-normative but is the only place that states the document
    structure; it is translated as the well-formedness check `wfDoc` (MUST-level statements)
    plus `wfShould` (the SHOULD about `lang`/`datatype`).
-/

namespace Owl2Verify.SemWeb.Full.RdfMisc.RdfJson

/-! ## JSON values (RFC 4627, as a datatype) -/

/-- A JSON value. -/
inductive JVal where
  | null
  | bool (b : Bool)
  | num (m e : Int)
  | str (s : String)
  | arr (l : List JVal)
  | obj (kvs : List (String × JVal))
  deriving Repr, Inhabited

mutual
/-- Structural equality test of JSON values (member order significant). -/
def JVal.beq : JVal → JVal → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a b, .num c d => a == c && b == d
  | .str a, .str b => a == b
  | .arr a, .arr b => JVal.beqL a b
  | .obj a, .obj b => JVal.beqO a b
  | _, _ => false
def JVal.beqL : List JVal → List JVal → Bool
  | [], [] => true
  | a :: l, b :: m => JVal.beq a b && JVal.beqL l m
  | _, _ => false
def JVal.beqO : List (String × JVal) → List (String × JVal) → Bool
  | [], [] => true
  | (k, a) :: l, (k', b) :: m => k == k' && JVal.beq a b && JVal.beqO l m
  | _, _ => false
end

/-- The member names of a JSON object have no duplicates. -/
def keysNodup (kvs : List (String × JVal)) : Bool := decide ((kvs.map Prod.fst).Nodup)

/-! ## RDF terms and graphs -/

/-- An RDF term with blank node labels. -/
inductive JTerm where
  | iri (u : String)
  | bnode (label : String)
  | lit (lex : String) (dt : String) (lang : Option String)
  deriving DecidableEq, Repr

/-- An RDF triple. -/
structure JTriple where
  s : JTerm
  p : String
  o : JTerm
  deriving DecidableEq, Repr

/-- An RDF graph (a set of triples, as a list). -/
abbrev JGraph := List JTriple

def xsdString : String := "http://www.w3.org/2001/XMLSchema#string"
def rdfLangString : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"

/-! ## Blank node labels: "a string conforming to the nodeID production in Turtle" -/

/-- Turtle 1.1 [163s] PN_CHARS_BASE. -/
def pnCharsBase (c : Char) : Bool :=
  let n := c.toNat
  (0x41 ≤ n && n ≤ 0x5A) || (0x61 ≤ n && n ≤ 0x7A) || (0xC0 ≤ n && n ≤ 0xD6) ||
  (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) || (0x370 ≤ n && n ≤ 0x37D) ||
  (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) || (0x2070 ≤ n && n ≤ 0x218F) ||
  (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) ||
  (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- Turtle 1.1 [164s] PN_CHARS_U ::= PN_CHARS_BASE | '_'. -/
def pnCharsU (c : Char) : Bool := pnCharsBase c || c == '_'

/-- Turtle 1.1 [166s] PN_CHARS. -/
def pnChars (c : Char) : Bool :=
  let n := c.toNat
  pnCharsU c || c == '-' || (0x30 ≤ n && n ≤ 0x39) || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

/-- Turtle 1.1 [141s] BLANK_NODE_LABEL after `_:`:
    `(PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?`. -/
def isBNLabel : List Char → Bool
  | [] => false
  | c :: rest => (pnCharsU c || (0x30 ≤ c.toNat && c.toNat ≤ 0x39)) &&
      rest.all (fun d => pnChars d || d == '.') &&
      (match rest.getLast? with
       | none => true
       | some d => pnChars d)

/-- The string starts with `_:`. -/
def startsBN (s : String) : Bool :=
  match s.toList with
  | '_' :: ':' :: _ => true
  | _ => false

/-- IRI syntax (RFC 3987) and the Turtle `nodeID` production, both parameters.  Assumed: no IRI
    starts with `_:`.  `nodeID` is "the nodeID production in Turtle" (Section 3; Turtle 1.1 has
    BLANK_NODE_LABEL, see Observations), applied to the label after `_:`; the default is
    `isBNLabel`, the BLANK_NODE_LABEL grammar. -/
structure IriCheck where
  ok : String → Bool
  noBN : ∀ u, ok u = true → startsBN u = false
  nodeID : List Char → Bool := isBNLabel

/-- Section 3: "Blank node subjects are named using a string conforming to the nodeID
    production in Turtle. For example: _:A1". -/
def nodeIDOk (ic : IriCheck) (s : String) : Bool :=
  match s.toList with
  | '_' :: ':' :: cs => ic.nodeID cs
  | _ => false

/-! ## Section 3: structure of an RDF/JSON document -/

/-- The value object keys: "type", "value", "lang", "datatype" (all lowercase: "All keywords
    defined in this document are case sensitive, and must be lowercase"). -/
def valueKeys : List String := ["type", "value", "lang", "datatype"]

/-- Section 3, `lang`: "optional but if supplied it must not be empty". -/
def langOk (kvs : List (String × JVal)) : Bool :=
  match kvs.lookup "lang" with
  | none => true
  | some (.str L) => !L.isEmpty
  | some _ => false

/-- Section 3, `datatype`: "the datatype URI of the literal value (optional)".  With a
    `lang` key present, only `rdf:langString` is accepted (RDF 1.1; see Observations). -/
def datatypeOk (ic : IriCheck) (kvs : List (String × JVal)) : Bool :=
  match kvs.lookup "datatype" with
  | none => true
  | some (.str D) => ic.ok D && ((kvs.lookup "lang").isNone || D == rdfLangString)
  | some _ => false

/-- Section 3, a value object: "a further JSON object with the following keys: type (one of
    'uri', 'literal' or 'bnode' (required)), value (the URI of the object, its lexical value or
    a blank node label ...), lang, datatype".  Read strictly: no other keys, no duplicate key,
    `value` required (see Observations); a bnode value is `_:` + label (Section 4). -/
def validValueObj (ic : IriCheck) : JVal → Bool
  | .obj kvs =>
    keysNodup kvs && kvs.all (fun kv => valueKeys.contains kv.1) &&
    (match kvs.lookup "type", kvs.lookup "value" with
     | some (.str "uri"), some (.str v) => ic.ok v
     | some (.str "bnode"), some (.str v) => nodeIDOk ic v
     | some (.str "literal"), some (.str _) => langOk kvs && datatypeOk ic kvs
     | _, _ => false)
  | _ => false

/-- Section 3: "The value of each root object key is a further JSON object whose keys are the
    URIs of the predicates ... No predicate key may appear more than once within a single
    object.  The value of each predicate key is an array of JSON objects". -/
def validSubjectObj (ic : IriCheck) : JVal → Bool
  | .obj pkvs => keysNodup pkvs && pkvs.all (fun kv => ic.ok kv.1 &&
      (match kv.2 with
       | .arr vs => vs.all (validValueObj ic)
       | _ => false))
  | _ => false

/-- A root key: a subject IRI, or `_:` followed by a blank node label. -/
def subjKeyOk (ic : IriCheck) (k : String) : Bool :=
  if startsBN k then nodeIDOk ic k else ic.ok k

/-- Section 3: "A conforming RDF/JSON document consists of a single JSON object called the
    root object.  Each unique subject in the set of triples is represented as a key in the
    root object.  No key may appear more than once in the root object." -/
def wfDoc (ic : IriCheck) : JVal → Bool
  | .obj kvs => keysNodup kvs && kvs.all (fun kv => subjKeyOk ic kv.1 && validSubjectObj ic kv.2)
  | _ => false

/-- Section 3: "The 'lang' and 'datatype' keys should only be used if the value of the 'type'
    key is "literal"" (SHOULD-level, checked separately). -/
def valueShould : JVal → Bool
  | .obj kvs =>
    match kvs.lookup "type" with
    | some (.str "literal") => true
    | _ => (kvs.lookup "lang").isNone && (kvs.lookup "datatype").isNone
  | _ => true

def wfShould : JVal → Bool
  | .obj kvs => kvs.all (fun kv => match kv.2 with
      | .obj pkvs => pkvs.all (fun pv => match pv.2 with
          | .arr vs => vs.all valueShould
          | _ => true)
      | _ => true)
  | _ => true

/-! ## The parser: JSON value to RDF graph (total) -/

/-- A root key back to a subject term. -/
def keyToSubj (k : String) : JTerm :=
  match k.toList with
  | '_' :: ':' :: cs => .bnode (String.ofList cs)
  | _ => .iri k

/-- A value object (its members) to the object term. -/
def termOf (kvs : List (String × JVal)) : JTerm :=
  match kvs.lookup "type", kvs.lookup "value" with
  | some (.str "uri"), some (.str v) => .iri v
  | some (.str "bnode"), some (.str v) => .bnode (String.ofList (v.toList.drop 2))
  | some (.str "literal"), some (.str v) =>
    match kvs.lookup "lang" with
    | some (.str L) => .lit v rdfLangString (some L)
    | _ =>
      match kvs.lookup "datatype" with
      | some (.str D) => .lit v D none
      | _ => .lit v xsdString none
  | _, _ => .iri ""

/-- One value object under subject key `k` and predicate `p`. -/
def convValue (k p : String) : JVal → JTriple
  | .obj kvs => ⟨keyToSubj k, p, termOf kvs⟩
  | _ => ⟨keyToSubj k, p, .iri ""⟩

/-- One predicate member. -/
def convPred (k : String) : String × JVal → JGraph
  | (p, .arr vs) => vs.map (convValue k p)
  | _ => []

/-- One subject member. -/
def convSubj : String × JVal → JGraph
  | (k, .obj pkvs) => pkvs.flatMap (convPred k)
  | _ => []

/-- The triples a JSON value encodes (meaningful when `wfDoc`). -/
def convert : JVal → JGraph
  | .obj kvs => kvs.flatMap convSubj
  | _ => []

/-- The parser: a total function from JSON values; `none` exactly on values that are not
    RDF/JSON documents. -/
def parse (ic : IriCheck) (j : JVal) : Option JGraph :=
  if wfDoc ic j then some (convert j) else none

theorem parse_isSome (ic : IriCheck) (j : JVal) : (parse ic j).isSome = wfDoc ic j := by
  unfold parse; split <;> simp_all

/-! ## Section 4: the serialization algorithm -/

/-- Duplicate removal (keeps the last occurrence). -/
def dedup {α} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

theorem mem_dedup {α} [DecidableEq α] (x : α) (l : List α) : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    unfold dedup
    split
    · rw [ih]; constructor
      · exact List.mem_cons_of_mem _
      · intro h; rcases List.mem_cons.1 h with rfl | h <;> assumption
    · rw [List.mem_cons, List.mem_cons, ih]

theorem nodup_dedup {α} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    unfold dedup
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.2 ⟨fun h' => h ((mem_dedup a l).1 h'), ih⟩

theorem nodup_map_of_inj {α β} (f : α → β) (l : List α) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy))⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 h
    exact hl.1 (hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) he ▸ hb)

/-- Section 4, root object key: "If the subject of the triple is an RDF URI Reference U the
    key is U.  If the subject of the triple is a Blank Node with label I the key is the string
    formed by concatenting an underscore (U+005F) followed by a colon (U+003A) followed by I."
    (A literal subject is not RDF; it is excluded by `WFGraph`.) -/
def subjKey : JTerm → String
  | .iri u => u
  | .bnode l => "_:" ++ l
  | .lit lex _ _ => lex

/-- Section 4, the value object of a triple's object: "type" then "value", then "lang" for a
    literal with language L, "datatype" for a typed literal (read as: datatype other than
    `xsd:string` and `rdf:langString`; see Observations); a blank node value is
    `_:` + label. -/
def valueKvs : JTerm → List (String × JVal)
  | .iri u => [("type", .str "uri"), ("value", .str u)]
  | .bnode l => [("type", .str "bnode"), ("value", .str ("_:" ++ l))]
  | .lit lex dt lang =>
    [("type", .str "literal"), ("value", .str lex)] ++
    (match lang with
     | some L => [("lang", .str L)]
     | none => if dt = xsdString then [] else [("datatype", .str dt)])

def valueObj (o : JTerm) : JVal := .obj (valueKvs o)

/-- Section 4: "Group all the triples by subject": the unique subjects. -/
def subjects (g : JGraph) : List JTerm := dedup (g.map (·.s))

/-- Section 4: "Group all triples having the current subject by predicate". -/
def predsOf (g : JGraph) (s : JTerm) : List String :=
  dedup ((g.filter (fun t => t.s = s)).map (·.p))

/-- Section 4: "Select all triples having the current subject and current predicate". -/
def objsOf (g : JGraph) (s : JTerm) (p : String) : List JTerm :=
  (g.filter (fun t => t.s = s ∧ t.p = p)).map (·.o)

/-- Section 4, the whole algorithm: root object, one subject object per unique subject, one
    value array per unique predicate, one value object per triple. -/
def serialize (g : JGraph) : JVal :=
  .obj ((subjects g).map (fun s =>
    (subjKey s, .obj ((predsOf g s).map (fun p =>
      (p, .arr ((objsOf g s p).map valueObj)))))))

/-! ## Graphs that RDF/JSON can write -/

/-- A subject is an IRI or a blank node with a Turtle label. -/
def validSubj (ic : IriCheck) : JTerm → Prop
  | .iri u => ic.ok u = true
  | .bnode l => ic.nodeID l.toList = true
  | .lit _ _ _ => False

/-- An object term: IRI, labelled blank node, or literal (non-empty language tag with
    datatype `rdf:langString`, or a datatype IRI). -/
def validObj (ic : IriCheck) : JTerm → Prop
  | .iri u => ic.ok u = true
  | .bnode l => ic.nodeID l.toList = true
  | .lit _ dt lang =>
    match lang with
    | some L => L ≠ "" ∧ dt = rdfLangString
    | none => ic.ok dt = true

/-- An RDF graph in the abstract syntax (with labels that Turtle can write). -/
def WFGraph (ic : IriCheck) (g : JGraph) : Prop :=
  ∀ t ∈ g, validSubj ic t.s ∧ ic.ok t.p = true ∧ validObj ic t.o

/-! ## Round trip -/

theorem toList_bn (l : String) : ("_:" ++ l).toList = '_' :: ':' :: l.toList := by
  rw [String.toList_append]; rfl

theorem keyToSubj_subjKey (ic : IriCheck) (s : JTerm) (h : validSubj ic s) :
    keyToSubj (subjKey s) = s := by
  cases s with
  | iri u =>
    have hb := ic.noBN u h
    unfold keyToSubj subjKey
    unfold startsBN at hb
    split
    · rename_i cs heq; rw [heq] at hb; simp at hb
    · rfl
  | bnode l =>
    unfold keyToSubj subjKey
    rw [toList_bn]
    simp [String.ofList_toList]
  | lit _ _ _ => exact h.elim

theorem lookup_cons {β} (k k' : String) (v : β) (l : List (String × β)) :
    ((k', v) :: l).lookup k = if k == k' then some v else l.lookup k := by
  simp only [List.lookup]
  split <;> simp_all

theorem termOf_valueKvs (ic : IriCheck) (o : JTerm) (h : validObj ic o) :
    termOf (valueKvs o) = o := by
  cases o with
  | iri u => rfl
  | bnode l =>
    simp [termOf, valueKvs, List.lookup, String.ofList_toList]
  | lit lex dt lang =>
    cases lang with
    | some L =>
      obtain ⟨_, hdt⟩ := h
      subst hdt
      rfl
    | none =>
      by_cases hd : dt = xsdString
      · subst hd; rfl
      · simp only [valueKvs, hd, ↓reduceIte]
        rfl

theorem convert_serialize (g : JGraph) :
    convert (serialize g) = (subjects g).flatMap (fun s => (predsOf g s).flatMap (fun p =>
      (objsOf g s p).map (fun o => ⟨keyToSubj (subjKey s), p, termOf (valueKvs o)⟩))) := by
  simp only [convert, serialize, List.flatMap_map]
  congr 1
  funext s
  simp only [convSubj, List.flatMap_map]
  congr 1
  funext p
  simp only [convPred, List.map_map]
  rfl

/-- Round trip, triple level: the parsed serialization has exactly the triples of `g`. -/
theorem convert_serialize_mem (ic : IriCheck) (g : JGraph) (hg : WFGraph ic g) (t : JTriple) :
    t ∈ convert (serialize g) ↔ t ∈ g := by
  rw [convert_serialize]
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨s, hs, p, hp, o, ho, rfl⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ho
    have hf := List.mem_filter.1 ht'
    have hsp : t'.s = s ∧ t'.p = p := by simpa using hf.2
    obtain ⟨hv1, _, hv3⟩ := hg t' hf.1
    rw [keyToSubj_subjKey ic s (hsp.1 ▸ hv1), termOf_valueKvs ic _ hv3, ← hsp.1, ← hsp.2]
    exact hf.1
  · intro ht
    obtain ⟨hv1, _, hv3⟩ := hg t ht
    refine ⟨t.s, (mem_dedup _ _).2 (List.mem_map.2 ⟨t, ht, rfl⟩), t.p,
      (mem_dedup _ _).2 (List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp⟩, rfl⟩), ?_⟩
    refine ⟨t.o, List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simp⟩, rfl⟩, ?_⟩
    rw [keyToSubj_subjKey ic _ hv1, termOf_valueKvs ic _ hv3]

/-! ## The serialization is a well-formed RDF/JSON document -/

theorem startsBN_bn (l : String) : startsBN ("_:" ++ l) = true := by
  unfold startsBN; rw [toList_bn]; rfl

theorem nodeIDOk_bn (ic : IriCheck) (l : String) : nodeIDOk ic ("_:" ++ l) = ic.nodeID l.toList := by
  unfold nodeIDOk; rw [toList_bn]; rfl

theorem subjKey_inj (ic : IriCheck) (s s' : JTerm) (h : validSubj ic s) (h' : validSubj ic s')
    (he : subjKey s = subjKey s') : s = s' := by
  have e1 := keyToSubj_subjKey ic s h
  have e2 := keyToSubj_subjKey ic s' h'
  rw [← e1, ← e2, he]

theorem subjKeyOk_subjKey (ic : IriCheck) (s : JTerm) (h : validSubj ic s) :
    subjKeyOk ic (subjKey s) = true := by
  cases s with
  | iri u =>
    simp only [subjKeyOk, subjKey, ic.noBN u h]
    exact h
  | bnode l =>
    simp only [subjKeyOk, subjKey, startsBN_bn, nodeIDOk_bn ic, ↓reduceIte]
    exact h
  | lit _ _ _ => exact h.elim

theorem validValueObj_valueObj (ic : IriCheck) (o : JTerm) (h : validObj ic o) :
    validValueObj ic (valueObj o) = true := by
  cases o with
  | iri u =>
    simp only [validValueObj, valueObj, valueKvs]
    simp only [validObj] at h
    simp [keysNodup, valueKeys, List.lookup, h]
  | bnode l =>
    simp only [validValueObj, valueObj, valueKvs]
    simp only [validObj] at h
    simp [keysNodup, valueKeys, List.lookup, nodeIDOk_bn ic, h]
  | lit lex dt lang =>
    cases lang with
    | some L =>
      obtain ⟨hL, hdt⟩ := h
      simp only [validValueObj, valueObj, valueKvs]
      simp [keysNodup, valueKeys, List.lookup, langOk, datatypeOk, hL]
    | none =>
      have h' : ic.ok dt = true := h
      by_cases hd : dt = xsdString
      · subst hd
        simp only [validValueObj, valueObj, valueKvs]
        simp [keysNodup, valueKeys, List.lookup, langOk, datatypeOk]
      · simp only [validValueObj, valueObj, valueKvs, hd, ↓reduceIte]
        simp [keysNodup, valueKeys, List.lookup, langOk, datatypeOk, h']

/-- Section 4 produces conforming documents: the serialization of a well-formed graph passes
    every MUST-level check of Section 3. -/
theorem wfDoc_serialize (ic : IriCheck) (g : JGraph) (hg : WFGraph ic g) :
    wfDoc ic (serialize g) = true := by
  have hsubj : ∀ s ∈ subjects g, validSubj ic s := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((mem_dedup _ _).1 hs)
    exact (hg t ht).1
  simp only [wfDoc, serialize, Bool.and_eq_true, List.all_eq_true, List.mem_map]
  refine ⟨?_, ?_⟩
  · simp only [keysNodup, List.map_map, decide_eq_true_eq]
    exact nodup_map_of_inj _ _ (nodup_dedup _)
      (fun x hx y hy he => subjKey_inj ic x y (hsubj x hx) (hsubj y hy) he)
  · rintro kv ⟨s, hs, rfl⟩
    refine ⟨subjKeyOk_subjKey ic s (hsubj s hs), ?_⟩
    simp only [validSubjectObj, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨?_, ?_⟩
    · simp only [keysNodup, List.map_map, decide_eq_true_eq]
      have : ((fun x : String × JVal => x.1) ∘ fun p =>
          (p, JVal.arr ((objsOf g s p).map valueObj))) = id := rfl
      rw [this, List.map_id]
      exact nodup_dedup _
    · rintro pv ⟨p, hp, rfl⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ((mem_dedup _ _).1 hp)
      have ht' := List.mem_filter.1 ht
      refine ⟨(hg t ht'.1).2.1, ?_⟩
      simp only [List.all_eq_true, List.mem_map]
      rintro v ⟨o, ho, rfl⟩
      obtain ⟨t2, ht2, rfl⟩ := List.mem_map.1 ho
      exact validValueObj_valueObj ic _ (hg t2 (List.mem_filter.1 ht2).1).2.2

/-- Round trip: parsing the serialization of a well-formed graph succeeds and yields a graph
    with exactly the same triples (Abstract: RDF/JSON "allows an RDF graph to be completely
    written"). -/
theorem parse_serialize (ic : IriCheck) (g : JGraph) (hg : WFGraph ic g) :
    ∃ g', parse ic (serialize g) = some g' ∧ ∀ t, t ∈ g' ↔ t ∈ g :=
  ⟨convert (serialize g), by simp [parse, wfDoc_serialize ic g hg],
    convert_serialize_mem ic g hg⟩

/-- An RDF/JSON document is a JSON text (RFC 4627): reading it first needs the JSON text
    grammar, the explicit argument `jsonParse` (delegated to RFC 4627; `none` on a text that is
    not JSON). -/
def parseText (ic : IriCheck) (jsonParse : String → Option JVal) (text : String) : Option JGraph :=
  (jsonParse text).bind (parse ic)

/-- Writing: the JSON text printer `jsonPrint` (RFC 4627, delegated) applied to the serialization. -/
def serializeText (jsonPrint : JVal → String) (g : JGraph) : String := jsonPrint (serialize g)

/-- The text round trip, for a JSON parser that inverts the printer. -/
theorem parseText_serializeText (ic : IriCheck) (jsonParse : String → Option JVal)
    (jsonPrint : JVal → String) (hrt : ∀ j, jsonParse (jsonPrint j) = some j)
    (g : JGraph) (hg : WFGraph ic g) :
    ∃ g', parseText ic jsonParse (serializeText jsonPrint g) = some g' ∧ ∀ t, t ∈ g' ↔ t ∈ g := by
  obtain ⟨g', h1, h2⟩ := parse_serialize ic g hg
  exact ⟨g', by simp [parseText, serializeText, hrt, h1], h2⟩

/-! ## Appendix A -/

/-- Appendix A: "The suggested media type for RDF/JSON is "application/rdf+json"." -/
def mediaType : String := "application/rdf+json"

/-- Appendix A: "It is suggested that RDF/JSON files have the extension ".rj" (all lowercase)
    on all platforms." -/
def fileExtension : String := ".rj"

/-- Appendix A: "JSON is encoded in Unicode, with a default encoding of UTF-8." -/
def defaultEncoding : String := "UTF-8"

end Owl2Verify.SemWeb.Full.RdfMisc.RdfJson
