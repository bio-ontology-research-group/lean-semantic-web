import Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMap

/-!
  Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMapGrammar

  ShapeMap Structure and Language (Draft CG Report 13 July 2017), Sec. 5 (query and fixed
  ShapeMap syntax) and Sec. 6 (ShapeMap grammar: productions [1]-[7], the imported
  productions [13t], [16t], [65x], [134s], [135s], [66x], [136s], and the terminals), and the
  JSON form of ShapeMaps used in Example 1 of Sec. 3.

  Two grammars are provided, selected by `Dialect`:
  * `cg2017` — the grammar as printed in the saved 13 July 2017 report: [4] subjectTerm ::=
    iri | 'a', [6] with `iri` in the predicate position;
  * `editorsDraft` — the grammar of the current editor's draft (saved for comparison):
    [4] subjectTerm ::= iri | BLANK_NODE_LABEL, [6] with `predicate ::= iri | RDF_TYPE`.
  Only `cg2017` is the translated text; `editorsDraft` is there because Example 3 of the 2017
  text needs it (Observation 2).

  Modelling notes
  * Tokenizing follows "Text is matched against the longest matching terminal" and "The
    <AT_START> terminal has precendence over LANGTAG" (equal length only).  Keywords in the
    grammar (`FOCUS`, `START`, `a`, `true`, `false`) are matched case-sensitively; the
    document does not say (Observation 8).
  * "a" denotes the IRI rdf:type ("The keyword "a" is a shortcut for the rdf:type ...
    property").
  * Literals get Turtle's datatypes: a string without tag or datatype is `xsd:string`, a
    language-tagged string `rdf:langString`, INTEGER / DECIMAL / DOUBLE `xsd:integer` /
    `xsd:decimal` / `xsd:double`, `true`/`false` `xsd:boolean`.
  * IRIs are IRIREFs only ([136s] iri ::= IRIREF); there is no base IRI and no prefix
    declaration in the 2017 grammar, so IRIREFs are taken as written.
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
namespace ShapeMap

/-- Which printed grammar to use. -/
inductive Dialect where
  | cg2017
  | editorsDraft
  deriving DecidableEq, Repr

/-! ## Terminals (Sec. 6 "Terminals") -/

inductive Tok where
  /-- [18t] IRIREF (characters between `<` and `>`, UCHAR unescaped). -/
  | iriref (s : String)
  /-- [142s] BLANK_NODE_LABEL (characters after `_:`). -/
  | blank (s : String)
  /-- [17] AT_START. -/
  | atStart
  /-- [145s] LANGTAG (characters after `@`). -/
  | langtag (s : String)
  /-- [19t] INTEGER, [20t] DECIMAL, [21t] DOUBLE. -/
  | num (k : NumKind) (lex : String)
  /-- [156s]-[159s] the four string literals (unescaped lexical form). -/
  | str (lex : String)
  /-- [73x]-[76x] the four language-tagged string literals. -/
  | langStr (lex tag : String)
  | lbrace | rbrace | comma | at | underscore | dtMark
  /-- Words: `FOCUS`, `START`, `a`, `true`, `false`. -/
  | word (w : String)
  deriving DecidableEq, Repr

def keywords : List String := ["FOCUS", "START", "a", "true", "false"]

/-- One terminal at the start of the (whitespace-free) input, longest match. -/
def lexOne (astral : Bool) (cs : Cs) : Option (Tok × Cs) :=
  match cs with
  | [] => none
  | '<' :: r => do
    let (b, r') ← scanIriBody false (r.length + 1) r
    some (.iriref (String.ofList b), r')
  | '_' :: ':' :: r => do
    let (b, r') ← scanBlankLabel astral r
    some (.blank (String.ofList b), r')
  | '_' :: r => some (.underscore, r)
  | '@' :: r =>
    match scanLangtag r with
    | some (t, r') => if t == "START".toList then some (.atStart, r')
                      else some (.langtag (String.ofList t), r')
    | none => some (.at, r)
  | '{' :: r => some (.lbrace, r)
  | '}' :: r => some (.rbrace, r)
  | ',' :: r => some (.comma, r)
  | '^' :: '^' :: r => some (.dtMark, r)
  | c :: r =>
    if c == '"' || c == '\'' then do
      let (lex, r') ← scanString (c :: r)
      -- longest match: a LANG_STRING_LITERAL if a LANGTAG follows immediately
      match r' with
      | '@' :: r'' => match scanLangtag r'' with
        | some (t, r3) => some (.langStr (String.ofList lex) (String.ofList t), r3)
        | none => some (.str (String.ofList lex), r')
      | _ => some (.str (String.ofList lex), r')
    else if isDigit c || c == '+' || c == '-' || c == '.' then do
      let (k, lex, r') ← scanNumber (c :: r)
      some (.num k (String.ofList lex), r')
    else if isAlpha c then
      let (w, r') := spanAlpha (c :: r)
      let ws := String.ofList w
      if keywords.contains ws then some (.word ws, r') else none
    else none

def lexAux (astral : Bool) : Nat → Cs → Option (List Tok)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs (cs.length + 1) cs with
    | [] => some []
    | cs' => do
      let (t, r) ← lexOne astral cs'
      let ts ← lexAux astral n r
      some (t :: ts)

/-- The token sequence of a ShapeMap text (PASSED TOKENS skipped), or `none`. -/
def lex (s : String) : Option (List Tok) :=
  let cs := s.toList
  lexAux true (cs.length + 1) cs

/-! ## Productions [1]-[7] and the imported ones -/

abbrev P (α : Type) := List Tok → Option (α × List Tok)

def rdfType : Term := .iri (rdfNs "type")

/-- [136s] iri ::= IRIREF. -/
def pIri : P String
  | .iriref s :: r => some (s, r)
  | _ => none

/-- [13t] literal ::= rdfLiteral | numericLiteral | booleanLiteral, with [65x] rdfLiteral ::=
    langString | string ("^^" iri)?, [16t] numericLiteral, [134s] booleanLiteral. -/
def pLiteral : P Term
  | .langStr lex tag :: r => some (.lit lex (rdfNs "langString") (some tag), r)
  | .str lex :: .dtMark :: .iriref d :: r => some (.lit lex d none, r)
  | .str _ :: .dtMark :: _ => none
  | .str lex :: r => some (strLit lex, r)
  | .num k lex :: r => some (.lit lex k.dt none, r)
  | .word "true" :: r => some (.lit "true" (xsd "boolean") none, r)
  | .word "false" :: r => some (.lit "false" (xsd "boolean") none, r)
  | _ => none

/-- [4] subjectTerm.  2017: `iri | 'a'`; editor's draft: `iri | BLANK_NODE_LABEL`. -/
def pSubjectTerm (d : Dialect) : P Term
  | .iriref s :: r => some (.iri s, r)
  | .word "a" :: r => if d == .cg2017 then some (rdfType, r) else none
  | .blank b :: r => if d == .editorsDraft then some (.bnode b, r) else none
  | _ => none

/-- [5] objectTerm ::= subjectTerm | literal. -/
def pObjectTerm (d : Dialect) (ts : List Tok) : Option (Term × List Tok) :=
  match pSubjectTerm d ts with
  | some x => some x
  | none => pLiteral ts

/-- Predicate position of [6]: 2017 `iri`; editor's draft `predicate ::= iri | RDF_TYPE`. -/
def pPredicate (d : Dialect) : P String
  | .iriref s :: r => some (s, r)
  | .word "a" :: r => if d == .editorsDraft then some (rdfNs "type", r) else none
  | _ => none

/-- [6] triplePattern ::= '{' "FOCUS" iri (objectTerm | '_') '}'
                        | '{' (subjectTerm | '_') iri "FOCUS" '}'. -/
def pTriplePattern (d : Dialect) : P TriplePattern
  | .lbrace :: .word "FOCUS" :: r => do
    let (p, r1) ← pPredicate d r
    match r1 with
    | .underscore :: .rbrace :: r2 => some ({ subj := .focus, pred := p, obj := .wildcard }, r2)
    | _ => do
      let (o, r2) ← pObjectTerm d r1
      match r2 with
      | .rbrace :: r3 => some ({ subj := .focus, pred := p, obj := .term o }, r3)
      | _ => none
  | .lbrace :: .underscore :: r => do
    let (p, r1) ← pPredicate d r
    match r1 with
    | .word "FOCUS" :: .rbrace :: r2 => some ({ subj := .wildcard, pred := p, obj := .focus }, r2)
    | _ => none
  | .lbrace :: r => do
    let (s, r1) ← pSubjectTerm d r
    let (p, r2) ← pPredicate d r1
    match r2 with
    | .word "FOCUS" :: .rbrace :: r3 => some ({ subj := .term s, pred := p, obj := .focus }, r3)
    | _ => none
  | _ => none

/-- [3] nodeSelector ::= objectTerm | triplePattern. -/
def pNodeSelector (d : Dialect) (ts : List Tok) : Option (NodeSelector × List Tok) :=
  match pObjectTerm d ts with
  | some (t, r) => some (.node t, r)
  | none => do let (p, r) ← pTriplePattern d ts; some (.pattern p, r)

/-- [7] shapeLabel ::= '@' (iri | "START") | AT_START. -/
def pShapeLabel : P ShapeLabel
  | .atStart :: r => some (.start, r)
  | .at :: .word "START" :: r => some (.start, r)
  | .at :: .iriref s :: r => some (.iri s, r)
  | _ => none

/-- [2] shapeAssociation ::= nodeSelector shapeLabel. -/
def pShapeAssociation (d : Dialect) (ts : List Tok) : Option (ShapeAssociation × List Tok) := do
  let (n, r) ← pNodeSelector d ts
  let (l, r') ← pShapeLabel r
  some ({ nodeSelector := n, shapeLabel := l }, r')

def pMore (d : Dialect) : Nat → P (List ShapeAssociation)
  | 0, _ => none
  | n + 1, .comma :: r => do
    let (a, r1) ← pShapeAssociation d r
    let (as, r2) ← pMore d n r1
    some (a :: as, r2)
  | _ + 1, ts => some ([], ts)

/-- [1] shapeMap ::= shapeAssociation (',' shapeAssociation)*. -/
def pShapeMap (d : Dialect) (ts : List Tok) : Option (ShapeMapT × List Tok) := do
  let (a, r) ← pShapeAssociation d ts
  let (as, r') ← pMore d (r.length + 1) r
  some (a :: as, r')

/-- Parse a whole ShapeMap document: the grammar must consume every token. -/
def parse (d : Dialect) (s : String) : Option ShapeMapT := do
  let ts ← lex s
  let (m, r) ← pShapeMap d ts
  if r.isEmpty then some m else none

/-- Sec. 2: "A ShapeMap document complies with this specification if it conforms to the grammar
    described in section 6. ShapeMap grammar resulting in a valid ShapeMap structure." -/
def complies (d : Dialect) (s : String) : Bool :=
  match parse d s with
  | some m => valid (d == .editorsDraft) m
  | none => false

/-- A parsed shape association has only nodeSelector and shapeLabel. -/
theorem pShapeAssociation_query (d : Dialect) (ts : List Tok) (a : ShapeAssociation)
    (r : List Tok) (h : pShapeAssociation d ts = some (a, r)) :
    a.status = none ∧ a.reason = none ∧ a.appInfo = none := by
  unfold pShapeAssociation at h
  cases h1 : pNodeSelector d ts with
  | none => simp [h1] at h
  | some x =>
    cases h2 : pShapeLabel x.2 with
    | none => simp [h1, h2] at h
    | some y =>
      simp [h1, h2] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, rfl, rfl⟩

theorem pMore_query (d : Dialect) : ∀ (n : Nat) (ts : List Tok) (as : List ShapeAssociation)
    (r : List Tok), pMore d n ts = some (as, r) → isQuery as = true := by
  intro n
  induction n with
  | zero => intro ts as r h; simp [pMore] at h
  | succ n ih =>
    intro ts as r h
    cases ts with
    | nil => simp [pMore] at h; obtain ⟨rfl, -⟩ := h; rfl
    | cons t rest =>
      cases t
      case comma =>
        simp only [pMore] at h
        cases h1 : pShapeAssociation d rest with
        | none => simp [h1] at h
        | some x =>
          cases h2 : pMore d n x.2 with
          | none => simp [h1, h2] at h
          | some y =>
            simp [h1, h2] at h
            obtain ⟨rfl, -⟩ := h
            have q1 := pShapeAssociation_query d rest x.1 x.2 (by rw [h1])
            have q2 := ih x.2 y.1 y.2 (by rw [h2])
            unfold isQuery at q2 ⊢
            simp only [List.all_cons, q1.1, q1.2.1, q1.2.2, Option.isNone_none, Bool.true_and]
            exact q2
      all_goals (simp [pMore] at h; obtain ⟨rfl, -⟩ := h; rfl)

/-- Every parsed ShapeMap is a query ShapeMap. -/
theorem parse_query (d : Dialect) (s : String) (m : ShapeMapT) (h : parse d s = some m) :
    isQuery m = true := by
  unfold parse pShapeMap at h
  cases h0 : lex s with
  | none => simp [h0] at h
  | some ts =>
    cases h1 : pShapeAssociation d ts with
    | none => simp [h0, h1] at h
    | some x =>
      cases h2 : pMore d (x.2.length + 1) x.2 with
      | none => simp [h0, h1, h2] at h
      | some y =>
        simp [h0, h1, h2] at h
        obtain ⟨-, rfl⟩ := h
        have q1 := pShapeAssociation_query d ts x.1 x.2 (by rw [h1])
        have q2 := pMore_query d _ x.2 y.1 y.2 (by rw [h2])
        unfold isQuery at q2 ⊢
        simp only [List.all_cons, q1.1, q1.2.1, q1.2.2, Option.isNone_none, Bool.true_and]
        exact q2

/-! ## JSON form (Sec. 3, Example 1) -/

/-- JSON text (RFC 8259) tokens and values: a small reader for the JSON form of Example 1.
    Strings support the JSON escapes `\" \\ \/ \b \f \n \r \t \uXXXX` (no surrogate pairs). -/
def jsonEsc : Cs → Option (Char × Cs)
  | '"' :: r => some ('"', r)
  | '\\' :: r => some ('\\', r)
  | '/' :: r => some ('/', r)
  | 'b' :: r => some (Char.ofNat 8, r)
  | 'f' :: r => some (Char.ofNat 12, r)
  | 'n' :: r => some ('\n', r)
  | 'r' :: r => some ('\r', r)
  | 't' :: r => some ('\t', r)
  | 'u' :: a :: b :: c :: d :: r =>
    if [a, b, c, d].all isHex && validScalar (hexNum [a, b, c, d]) then
      some (Char.ofNat (hexNum [a, b, c, d]), r) else none
  | _ => none

/-- JSON string body after `"`; raw control characters (< U+0020) are not allowed. -/
def jsonStr : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c == '"' then some ([], r)
    else if c.toNat < 0x20 then none
    else if c == '\\' then do
      let (e, r') ← jsonEsc r
      let (a, b) ← jsonStr n r'
      some (e :: a, b)
    else do let (a, b) ← jsonStr n r; some (c :: a, b)

def jsonWs : Cs → Cs
  | c :: r => if isWs c then jsonWs r else c :: r
  | [] => []

def spanJsonNum : Cs → Cs × Cs
  | [] => ([], [])
  | c :: r =>
    if isDigit c || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E' then
      let (a, b) := spanJsonNum r; (c :: a, b)
    else ([], c :: r)

mutual
/-- A JSON value (after leading whitespace). -/
def jsonValue : Nat → Cs → Option (Json × Cs)
  | 0, _ => none
  | n + 1, cs =>
    match jsonWs cs with
    | '"' :: r => do let (s, r') ← jsonStr (r.length + 1) r; some (.str (String.ofList s), r')
    | '[' :: r =>
      match jsonWs r with
      | ']' :: r' => some (.arr [], r')
      | _ => do let (xs, r') ← jsonElems n r; some (.arr xs, r')
    | '{' :: r =>
      match jsonWs r with
      | '}' :: r' => some (.obj [], r')
      | _ => do let (kvs, r') ← jsonMembers n r; some (.obj kvs, r')
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | c :: r =>
      if isDigit c || c == '-' then
        let (a, b) := spanJsonNum (c :: r); some (.num (String.ofList a), b)
      else none
    | [] => none
/-- `value (, value)* ]`. -/
def jsonElems : Nat → Cs → Option (List Json × Cs)
  | 0, _ => none
  | n + 1, cs => do
    let (v, r) ← jsonValue n cs
    match jsonWs r with
    | ',' :: r' => do let (vs, r'') ← jsonElems n r'; some (v :: vs, r'')
    | ']' :: r' => some ([v], r')
    | _ => none
/-- `"key" : value (, "key" : value)* }`. -/
def jsonMembers : Nat → Cs → Option (List (String × Json) × Cs)
  | 0, _ => none
  | n + 1, cs =>
    match jsonWs cs with
    | '"' :: r => do
      let (k, r1) ← jsonStr (r.length + 1) r
      match jsonWs r1 with
      | ':' :: r2 => do
        let (v, r3) ← jsonValue n r2
        match jsonWs r3 with
        | ',' :: r4 => do
          let (kvs, r5) ← jsonMembers n r4
          some ((String.ofList k, v) :: kvs, r5)
        | '}' :: r4 => some ([(String.ofList k, v)], r4)
        | _ => none
      | _ => none
    | _ => none
end

/-- A complete JSON text. -/
def parseJson (s : String) : Option Json :=
  let cs := s.toList
  match jsonValue (cs.length + 1) cs with
  | some (v, r) => if (jsonWs r).isEmpty then some v else none
  | none => none

/-- The nodeSelector string of the JSON form, read with production [3] (2017 grammar). -/
def nodeSelectorOfString (d : Dialect) (s : String) : Option NodeSelector := do
  let ts ← lex s
  let (n, r) ← pNodeSelector d ts
  if r.isEmpty then some n else none

/-- The shapeLabel string of the JSON form: `<iri>` or `START`. -/
def shapeLabelOfString (s : String) : Option ShapeLabel :=
  if s == "START" then some .start
  else match lex s with
    | some [.iriref i] => some (.iri i)
    | _ => none

def statusOfString : String → Option Status
  | "conformant" => some .conformant
  | "nonconformant" => some .nonconformant
  | _ => none

def memberOK (k : String) : Bool :=
  ["nodeSelector", "shapeLabel", "status", "reason", "appInfo"].contains k

/-- One JSON object of the JSON form: members nodeSelector, shapeLabel (required), status,
    reason, appInfo (optional); any other member is rejected. -/
def assocOfJson (d : Dialect) : Json → Option ShapeAssociation
  | .obj kvs =>
    if !(kvs.all fun kv => memberOK kv.1) then none else
    match kvs.lookup "nodeSelector", kvs.lookup "shapeLabel" with
    | some (.str ns), some (.str sl) => do
      let n ← nodeSelectorOfString d ns
      let l ← shapeLabelOfString sl
      let st ← match kvs.lookup "status" with
        | none => some none
        | some (.str s) => (statusOfString s).map some
        | some _ => none
      let rs ← match kvs.lookup "reason" with
        | none => some none
        | some (.str s) => some (some s)
        | some _ => none
      some { nodeSelector := n, shapeLabel := l, status := st, reason := rs,
             appInfo := kvs.lookup "appInfo" }
    | _, _ => none
  | _ => none

/-- The JSON form of a ShapeMap, as in Example 1: an array of shape-association objects. -/
def ofJson (d : Dialect) : Json → Option ShapeMapT
  | .arr xs => xs.mapM (assocOfJson d)
  | _ => none

/-- Read a JSON ShapeMap text. -/
def parseJsonShapeMap (d : Dialect) (s : String) : Option ShapeMapT := do
  let j ← parseJson s
  ofJson d j

end ShapeMap
end Owl2Verify.SemWeb.Full.ShapeSyntax
