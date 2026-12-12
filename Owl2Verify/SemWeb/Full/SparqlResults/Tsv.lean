import Owl2Verify.SemWeb.Full.SparqlResults.Core

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.Tsv

  SPARQL 1.1 Query Results CSV and TSV Formats, W3C Recommendation 21 March 2013:
  section 4 (TSV), with the transmission rules of section 2 (end of line LF, readers cope with
  CRLF).

  RDF terms are written in SPARQL/Turtle syntax: `<iri>`, `"lexical"`, `"lexical"@lang`,
  `"lexical"^^<datatype>`, `_:label`, and the abbreviated numeric forms.  Modelling notes:
  * The normative reference [TURTLE] is the 2008 W3C Team Submission.  The writer produces its
    `string` form: double quotes, the escapes `\t \n \r \" \\`, and `\u00XX` for the other
    control characters (2008 `character` excludes code points below 0x20).  The reader also
    accepts single quotes (SPARQL syntax, 4.2) and the escapes of SPARQL/Turtle 1.1 (ECHAR, UCHAR),
    but not the triple-quoted forms (4: "must not be used").
  * IRIs are written between `<` and `>` WITHOUT escaping; the round-trip theorem assumes the
    IRIREF character restriction (`TsvSafeIri`), which every RFC 3987 IRI meets (review
    NSPF-47).
  * Language tags: the reader checks SPARQL's LANGTAG (`[a-zA-Z]+ ('-' [a-zA-Z0-9]+)*`); the
    2008 Turtle `language` production is lowercase-only (`isTurtle08Language`).
  * Prefixed names cannot occur: a TSV result has no prologue to declare prefixes.  `a` is a
    predicate keyword, not a term.  `true`/`false` are read as booleans; the writer does not
    abbreviate booleans (4.2 asks for abbreviated forms of numbers only).
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-! ## Characters, escapes (4, 4.2) -/

/-- Upper-case hexadecimal digit (2008 Turtle `hex ::= [#x30-#x39] | [#x41-#x46]`). -/
def hexDigitsU : List Char :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'A', 'B', 'C', 'D', 'E', 'F']
def hexDigitU (k : Nat) : Char := hexDigitsU.getD k '0'

/-- 4.2: "Tab, newline and carriage return characters (0x09, 0x0A, 0x0D) are encoded in strings
as \t, \n and \r"; backslash and the quote character must be escaped as well (ECHAR); the
other control characters (below 0x20) are written `\u00XX`, since the 2008 Turtle `character`
production does not admit them raw. -/
def escChar : Char → List Char
  | '\\' => ['\\', '\\']
  | '"' => ['\\', '"']
  | '\t' => ['\\', 't']
  | '\n' => ['\\', 'n']
  | '\r' => ['\\', 'r']
  | c => if c.toNat < 32 then
      ['\\', 'u', '0', '0', hexDigitU (c.toNat / 16), hexDigitU (c.toNat % 16)]
    else [c]

def tsvEscape (cs : List Char) : List Char := cs.flatMap escChar

/-- A quoted literal lexical form, double quotes (4.2: "The quotes around the lexical form is
required"). -/
def quotedLex (cs : List Char) : List Char := '"' :: (tsvEscape cs ++ ['"'])

/-! ## Abbreviated numbers (4.2: "The abbreviated forms for numbers (XSD integers, decimals and
doubles) should be used") -/

def numStart (c : Char) : Bool := c.isDigit || c == '+' || c == '-' || c == '.'

def digitsPlus (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit

def dropSign : List Char → List Char
  | '+' :: r => r
  | '-' :: r => r
  | r => r

/-- Turtle INTEGER: `[+-]? [0-9]+`. -/
def isIntegerC (cs : List Char) : Bool := digitsPlus (dropSign cs)

/-- Turtle DECIMAL: `[+-]? [0-9]* '.' [0-9]+`. -/
def isDecimalC (cs : List Char) : Bool :=
  match (dropSign cs).dropWhile Char.isDigit with
  | '.' :: d => digitsPlus d
  | _ => false

def expC : List Char → Bool
  | e :: r => (e == 'e' || e == 'E') && digitsPlus (dropSign r)
  | [] => false

/-- Turtle DOUBLE: `[+-]? ([0-9]+ '.' [0-9]* EXPONENT | '.' [0-9]+ EXPONENT | [0-9]+ EXPONENT)`. -/
def isDoubleC (cs : List Char) : Bool :=
  let r := dropSign cs
  let a := r.takeWhile Char.isDigit
  match r.dropWhile Char.isDigit with
  | '.' :: d => (!a.isEmpty || !(d.takeWhile Char.isDigit).isEmpty) && expC (d.dropWhile Char.isDigit)
  | b => !a.isEmpty && expC b

/-- The datatype an abbreviated numeric token stands for. -/
def classifyNumC (cs : List Char) : Option String :=
  match cs with
  | [] => none
  | c :: _ =>
    if !numStart c then none
    else if isIntegerC cs then some xsdInteger
    else if isDecimalC cs then some xsdDecimal
    else if isDoubleC cs then some xsdDouble
    else none

def notCtl (c : Char) : Bool := c != '\t' && c != '\n' && c != '\r'

/-! ## Writer: terms (4.2) -/

/-- 4.2: IRIs enclosed in `<...>`, literals in quotes with optional `@lang` or `^^`datatype,
blank nodes `_:label`, abbreviated numbers.  (The control-character guard on the abbreviated
number is redundant for genuine numeric lexical forms; it keeps field safety local.) -/
def termTsvC : Term → List Char
  | .iri i => '<' :: (i.toList ++ ['>'])
  | .bnode b => '_' :: ':' :: b.toList
  | .lit s .plain => quotedLex s.toList
  | .lit s (.lang l) => quotedLex s.toList ++ '@' :: l.toList
  | .lit s (.typed d) =>
    if classifyNumC s.toList = some d ∧ s.toList.all notCtl = true then s.toList
    else quotedLex s.toList ++ ['^', '^', '<'] ++ d.toList ++ ['>']

def joinTab : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: r => x ++ '\t' :: joinTab r

/-- 4.1: variables "in SPARQL syntax, using question mark ? character followed by the variable
name". -/
def varTsvC (v : String) : List Char := '?' :: v.toList

/-- 4.1: "If a variable is not bound in a row, an empty field is used." -/
def cellTsvC (t : Option Term) : List Char :=
  match t with
  | none => []
  | some t => termTsvC t

/-- A line of the table: tab-separated fields, ended by LF (section 2). -/
def tsvLineC (cells : List (List Char)) : List Char := joinTab cells ++ ['\n']

/-- The row of a solution, by header position. -/
def tsvRowC (vars : List String) (μ : Solution) : List (List Char) :=
  vars.map (fun v => cellTsvC (μ.get v))

def tsvWriteC (vars : List String) (sols : SolutionSeq) : List Char :=
  tsvLineC (vars.map varTsvC) ++ sols.flatMap (fun μ => tsvLineC (tsvRowC vars μ))

/-- TSV text of a SELECT result over the projected variables `vars`. -/
def tsvWrite (vars : List String) (sols : SolutionSeq) : String :=
  String.ofList (tsvWriteC vars sols)

/-! ## Reader -/

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

def hexChars (cs : List Char) : Option Char :=
  match mapOpt hexVal cs with
  | none => none
  | some ds =>
    let n := ds.foldl (fun a d => a * 16 + d) 0
    if n.isValidChar then some (Char.ofNat n) else none

def consOpt (ch : Char) (o : Option (List Char × List Char)) : Option (List Char × List Char) :=
  match o with
  | none => none
  | some p => some (ch :: p.1, p.2)

/-- Decode a string or IRI body up to the closing delimiter `close`: Turtle ECHAR
(`\t \b \n \r \f \" \' \\`) and UCHAR (`\uXXXX`, `\UXXXXXXXX`).  Returns the decoded characters
and the rest after the delimiter. -/
def decodeUntil (close : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '\\' :: 't' :: r => consOpt '\t' (decodeUntil close r)
  | '\\' :: 'b' :: r => consOpt (Char.ofNat 8) (decodeUntil close r)
  | '\\' :: 'n' :: r => consOpt '\n' (decodeUntil close r)
  | '\\' :: 'r' :: r => consOpt '\r' (decodeUntil close r)
  | '\\' :: 'f' :: r => consOpt (Char.ofNat 12) (decodeUntil close r)
  | '\\' :: '"' :: r => consOpt '"' (decodeUntil close r)
  | '\\' :: '\'' :: r => consOpt '\'' (decodeUntil close r)
  | '\\' :: '\\' :: r => consOpt '\\' (decodeUntil close r)
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    match hexChars [a, b, c, d] with
    | none => none
    | some ch => consOpt ch (decodeUntil close r)
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
    match hexChars [a, b, c, d, e, f, g, h] with
    | none => none
    | some ch => consOpt ch (decodeUntil close r)
  | '\\' :: _ => none
  | c :: r => if c = close then some ([], r) else consOpt c (decodeUntil close r)

def isAlphaC (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAlnumC (c : Char) : Bool := isAlphaC c || ('0' ≤ c && c ≤ '9')

/-- State machine for language tags: `first` = still in the first subtag, `n` = characters of
the current subtag read so far. -/
def ltag : Bool → Nat → List Char → Bool
  | _, n, [] => 0 < n
  | _, n, '-' :: r => 0 < n && ltag false 0 r
  | first, n, c :: r => (if first then isAlphaC c else isAlnumC c) && ltag first (n + 1) r

/-- SPARQL 1.1 `LANGTAG ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)*` (after the `@`). -/
def isLangtag (cs : List Char) : Bool := ltag true 0 cs

def isLowerC (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isLowerDigitC (c : Char) : Bool := isLowerC c || ('0' ≤ c && c ≤ '9')

def ltag08 : Bool → Nat → List Char → Bool
  | _, n, [] => 0 < n
  | _, n, '-' :: r => 0 < n && ltag08 false 0 r
  | first, n, c :: r => (if first then isLowerC c else isLowerDigitC c) && ltag08 first (n + 1) r

/-- 2008 Turtle Team Submission `[29] language ::= [a-z]+ ('-' [a-z0-9]+ )*`. -/
def isTurtle08Language (cs : List Char) : Bool := ltag08 true 0 cs

/-- 2008 Turtle `[30] nameStartChar` (numeric ranges, no Unicode tables needed). -/
def nameStartChar08 (c : Char) : Bool :=
  let n := c.toNat
  ('A' ≤ c && c ≤ 'Z') || c == '_' || ('a' ≤ c && c ≤ 'z') ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- 2008 Turtle `[31] nameChar`. -/
def nameChar08 (c : Char) : Bool :=
  let n := c.toNat
  nameStartChar08 c || c == '-' || ('0' ≤ c && c ≤ '9') || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

/-- 2008 Turtle `[32] name ::= nameStartChar nameChar*`, the label of `[26] nodeID ::= '_:' name`.
(The reader does not enforce it: it accepts any label without tab or line end.) -/
def isTurtle08Name : List Char → Bool
  | [] => false
  | c :: r => nameStartChar08 c && r.all nameChar08

/-- A bare token: `true`, `false`, or an abbreviated number. -/
def parseBare (cs : List Char) : Option Term :=
  if cs = "true".toList then some (.lit "true" (.typed xsdBoolean))
  else if cs = "false".toList then some (.lit "false" (.typed xsdBoolean))
  else match classifyNumC cs with
    | none => none
    | some d => some (.lit (String.ofList cs) (.typed d))

/-- Reader for one TSV field holding a term. -/
def parseTermC : List Char → Option Term
  | '<' :: r =>
    match decodeUntil '>' r with
    | some (i, []) => some (.iri (String.ofList i))
    | _ => none
  | '_' :: ':' :: r => some (.bnode (String.ofList r))
  | '"' :: r => parseQuoted '"' r
  | '\'' :: r => parseQuoted '\'' r
  | cs => parseBare cs
where
  /-- after the opening quote: lexical form, then nothing, `@lang`, or `^^<datatype>`. -/
  parseQuoted (q : Char) (r : List Char) : Option Term :=
    match decodeUntil q r with
    | none => none
    | some (lex, rest) =>
      match rest with
      | [] => some (.lit (String.ofList lex) .plain)
      | '@' :: l =>
        if isLangtag l then some (.lit (String.ofList lex) (.lang (String.ofList l))) else none
      | '^' :: '^' :: '<' :: dt =>
        match decodeUntil '>' dt with
        | some (d, []) => some (.lit (String.ofList lex) (.typed (String.ofList d)))
        | _ => none
      | _ => none

/-- Split at every occurrence of a separator (always returns at least one piece). -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: r =>
    if x = sep then [] :: splitOn sep r
    else match splitOn sep r with
      | h :: t => (x :: h) :: t
      | [] => [[x]]

/-- Drop the empty piece after the final line end. -/
def dropLastEmpty : List (List Char) → List (List Char)
  | [] => []
  | [x] => if x = [] then [] else [x]
  | x :: y :: r => x :: dropLastEmpty (y :: r)

/-- Section 2: "Applications reading these formats are advised to cope with both CRLF and LF". -/
def stripCR (l : List Char) : List Char :=
  match l.reverse with
  | '\r' :: r => r.reverse
  | _ => l

/-- Header: `?name` fields (an empty line is the empty variable list). -/
def parseHeader (h : List Char) : Option (List String) :=
  if h = [] then some []
  else mapOpt (fun f => match f with
    | '?' :: n => some (String.ofList n)
    | _ => none) (splitOn '\t' h)

/-- Zip header variables with fields: empty field = unbound; "Each row must have the same number
of fields". -/
def rowFromCells : List String → List (List Char) → Option Solution
  | [], [] => some []
  | v :: vs, c :: cs =>
    if c = [] then rowFromCells vs cs
    else match parseTermC c with
      | none => none
      | some t => match rowFromCells vs cs with
        | none => none
        | some r => some ((v, t) :: r)
  | _, _ => none

def parseRow (vars : List String) (l : List Char) : Option Solution :=
  match vars with
  | [] => if l = [] then some [] else none
  | _ => rowFromCells vars (splitOn '\t' l)

def tsvReadC (cs : List Char) : Option (List String × SolutionSeq) :=
  match (dropLastEmpty (splitOn '\n' cs)).map stripCR with
  | [] => none
  | h :: rows =>
    match parseHeader h with
    | none => none
    | some vars => match mapOpt (parseRow vars) rows with
      | none => none
      | some sols => some (vars, sols)

/-- Reader of the SPARQL TSV format: the variables and the solutions (bindings in header order). -/
def tsvRead (s : String) : Option (List String × SolutionSeq) := tsvReadC s.toList

/-- The solution as the reader sees it: bindings in header order, unbound variables absent. -/
def Solution.canon (vars : List String) (μ : Solution) : Solution :=
  vars.filterMap (fun v => (μ.get v).map (fun t => (v, t)))

/-! ## Safety conditions for the round trip -/

/-- Turtle IRIREF: `[^#x00-#x20<>"{}|^`\]`. -/
def iriChar (c : Char) : Bool :=
  decide (32 < c.toNat) && c != '<' && c != '>' && c != '"' && c != '{' && c != '}' &&
    c != '|' && c != '^' && c != '`' && c != '\\'

def TsvSafeIri (i : String) : Prop := ∀ c ∈ i.toList, iriChar c = true

/-- No tab, LF or CR (the field and line separators). -/
def TsvSafeText (s : String) : Prop := ∀ c ∈ s.toList, notCtl c = true

def TsvSafeTerm : Term → Prop
  | .iri i => TsvSafeIri i
  | .bnode b => TsvSafeText b
  | .lit _ .plain => True
  | .lit _ (.lang l) => isLangtag l.toList = true
  | .lit _ (.typed d) => TsvSafeIri d

instance (i : String) : Decidable (TsvSafeIri i) :=
  inferInstanceAs (Decidable (∀ c ∈ i.toList, iriChar c = true))
instance (s : String) : Decidable (TsvSafeText s) :=
  inferInstanceAs (Decidable (∀ c ∈ s.toList, notCtl c = true))
instance (t : Term) : Decidable (TsvSafeTerm t) := by
  cases t with
  | iri i => exact inferInstanceAs (Decidable (TsvSafeIri i))
  | bnode b => exact inferInstanceAs (Decidable (TsvSafeText b))
  | lit s k =>
    cases k with
    | plain => exact isTrue trivial
    | lang l => exact inferInstanceAs (Decidable (isLangtag l.toList = true))
    | typed d => exact inferInstanceAs (Decidable (TsvSafeIri d))

def Solution.TsvSafe (vars : List String) (μ : Solution) : Prop :=
  ∀ v ∈ vars, ∀ t, μ.get v = some t → TsvSafeTerm t

theorem Solution.get_mem {μ : Solution} {v : String} {t : Term} (h : μ.get v = some t) :
    (v, t) ∈ μ := by
  induction μ with
  | nil => simp [Solution.get] at h
  | cons p r ih =>
    obtain ⟨k, u⟩ := p
    by_cases hk : k = v
    · subst hk; simp [Solution.get] at h; simp [h]
    · simp [Solution.get, hk] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Safety of a solution from safety of its bound terms. -/
theorem Solution.tsvSafe_of_pairs {μ : Solution} (h : ∀ p ∈ μ, TsvSafeTerm p.2)
    (vars : List String) : ∀ v ∈ vars, ∀ t, μ.get v = some t → TsvSafeTerm t :=
  fun _ _ t hg => h _ (Solution.get_mem hg)

/-! ### Decoding the writer's escapes -/

theorem decodeUntil_plain (close c : Char) (r : List Char) (hc : c ≠ '\\') :
    decodeUntil close (c :: r)
      = if c = close then some ([], r) else consOpt c (decodeUntil close r) := by
  simp [decodeUntil, hc]

theorem hexChars_ctl : ∀ n, n < 32 →
    hexChars ['0', '0', hexDigitU (n / 16), hexDigitU (n % 16)] = some (Char.ofNat n) := by
  decide

theorem decode_lex (cs rest : List Char) :
    decodeUntil '"' (tsvEscape cs ++ '"' :: rest) = some (cs, rest) := by
  induction cs with
  | nil => simp [tsvEscape, decodeUntil_plain]
  | cons c r ih =>
    have e : tsvEscape (c :: r) = escChar c ++ tsvEscape r := by simp [tsvEscape]
    rw [e, List.append_assoc]
    by_cases h1 : c = '\\'
    · subst h1; simp [escChar, decodeUntil, consOpt, ih]
    by_cases h2 : c = '"'
    · subst h2; simp [escChar, decodeUntil, consOpt, ih]
    by_cases h3 : c = '\t'
    · subst h3; simp [escChar, decodeUntil, consOpt, ih]
    by_cases h4 : c = '\n'
    · subst h4; simp [escChar, decodeUntil, consOpt, ih]
    by_cases h5 : c = '\r'
    · subst h5; simp [escChar, decodeUntil, consOpt, ih]
    by_cases h6 : c.toNat < 32
    · have e2 : escChar c
          = ['\\', 'u', '0', '0', hexDigitU (c.toNat / 16), hexDigitU (c.toNat % 16)] := by
        unfold escChar; split <;> simp_all
      rw [e2]
      have hx := hexChars_ctl c.toNat h6
      simp [decodeUntil, hx, consOpt, ih, Char.ofNat_toNat]
    · have e2 : escChar c = [c] := by
        unfold escChar; split <;> simp_all
      rw [e2]
      simp [decodeUntil_plain _ _ _ h1, h2, consOpt, ih]

theorem decode_iri (cs rest : List Char) (h : ∀ c ∈ cs, c ≠ '>' ∧ c ≠ '\\') :
    decodeUntil '>' (cs ++ '>' :: rest) = some (cs, rest) := by
  induction cs with
  | nil => simp [decodeUntil_plain]
  | cons c r ih =>
    have hc := h c (by simp)
    rw [List.cons_append, decodeUntil_plain _ _ _ hc.2]
    simp [hc.1, consOpt, ih (fun x hx => h x (by simp [hx]))]


/-! ### Terms round-trip -/

theorem iriChar_facts {c : Char} (h : iriChar c = true) :
    c ≠ '>' ∧ c ≠ '\\' ∧ notCtl c = true := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; revert h; decide
  · rintro rfl; revert h; decide
  · have h1 : c ≠ '\t' := by rintro rfl; revert h; decide
    have h2 : c ≠ '\n' := by rintro rfl; revert h; decide
    have h3 : c ≠ '\r' := by rintro rfl; revert h; decide
    simp [notCtl, h1, h2, h3]

theorem numStart_ne {c : Char} (h : numStart c = true) :
    c ≠ '<' ∧ c ≠ '_' ∧ c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ 't' ∧ c ≠ 'f' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

theorem classify_head {cs : List Char} {d : String} (h : classifyNumC cs = some d) :
    ∃ c r, cs = c :: r ∧ numStart c = true := by
  cases cs with
  | nil => simp [classifyNumC] at h
  | cons c r =>
    refine ⟨c, r, rfl, ?_⟩
    refine Classical.byContradiction (fun hn => ?_)
    simp [classifyNumC, hn] at h

theorem parseTermC_bare (cs : List Char) (d : String) (h : classifyNumC cs = some d) :
    parseTermC cs = some (.lit (String.ofList cs) (.typed d)) := by
  obtain ⟨c, r, rfl, hc⟩ := classify_head h
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := numStart_ne hc
  have e1 : (c :: r) ≠ "true".toList := by
    intro e; apply n5; have := congrArg List.head? e; simpa using this
  have e2 : (c :: r) ≠ "false".toList := by
    intro e; apply n6; have := congrArg List.head? e; simpa using this
  have key : parseTermC (c :: r) = parseBare (c :: r) := by
    unfold parseTermC
    split
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · rfl
  rw [key]
  unfold parseBare
  rw [if_neg e1, if_neg e2, h]

theorem termTsv_roundtrip (t : Term) (h : TsvSafeTerm t) : parseTermC (termTsvC t) = some t := by
  cases t with
  | iri i =>
    have := decode_iri i.toList [] (fun c hc => by
      have := iriChar_facts (h c hc); exact ⟨this.1, this.2.1⟩)
    simp [termTsvC, parseTermC, this]
  | bnode b => simp [termTsvC, parseTermC]
  | lit s k =>
    cases k with
    | plain =>
      simp [termTsvC, quotedLex, parseTermC, parseTermC.parseQuoted, decode_lex]
    | lang l =>
      have hl : isLangtag l.toList = true := h
      simp [termTsvC, quotedLex, parseTermC, parseTermC.parseQuoted, decode_lex, hl]
    | typed d =>
      simp only [termTsvC]
      by_cases hc : classifyNumC s.toList = some d ∧ s.toList.all notCtl = true
      · rw [if_pos hc]
        simpa using parseTermC_bare s.toList d hc.1
      · rw [if_neg hc]
        have := decode_iri d.toList [] (fun c hc => by
          have := iriChar_facts (h c hc); exact ⟨this.1, this.2.1⟩)
        simp [quotedLex, parseTermC, parseTermC.parseQuoted, decode_lex, this]

/-! ### Field safety -/

theorem hexDigitU_notCtl (k : Nat) : notCtl (hexDigitU k) = true := by
  unfold hexDigitU
  by_cases hk : k < 16
  · exact (by decide : ∀ i, i < 16 → notCtl (hexDigitsU.getD i '0') = true) k hk
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hexDigitsU]; omega)]
    decide

theorem escChar_notCtl (x : Char) : ∀ c ∈ escChar x, notCtl c = true := by
  unfold escChar
  split
  · simp [notCtl]
  · simp [notCtl]
  · simp [notCtl]
  · simp [notCtl]
  · simp [notCtl]
  · rename_i ha hb hc hd he
    split
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · decide
      · decide
      · exact hexDigitU_notCtl _
      · exact hexDigitU_notCtl _
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp_all [notCtl]

theorem tsvEscape_notCtl (cs : List Char) : ∀ c ∈ tsvEscape cs, notCtl c = true := by
  intro c hc
  simp only [tsvEscape, List.mem_flatMap] at hc
  obtain ⟨x, _, hx⟩ := hc
  exact escChar_notCtl x c hx

theorem quotedLex_notCtl (cs : List Char) : ∀ c ∈ quotedLex cs, notCtl c = true := by
  intro c hc
  simp only [quotedLex, List.mem_cons, List.mem_append, List.mem_singleton,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | hc | rfl
  · decide
  · exact tsvEscape_notCtl cs c hc
  · decide

theorem alnum_notCtl (c : Char) (h : isAlnumC c = true) : notCtl c = true := by
  have h1 : c ≠ '\t' := by rintro rfl; revert h; decide
  have h2 : c ≠ '\n' := by rintro rfl; revert h; decide
  have h3 : c ≠ '\r' := by rintro rfl; revert h; decide
  simp [notCtl, h1, h2, h3]

theorem ltag_notCtl (cs : List Char) :
    ∀ (first : Bool) (n : Nat), ltag first n cs = true → ∀ c ∈ cs, notCtl c = true := by
  induction cs with
  | nil => intro _ _ _ c hc; simp at hc
  | cons c r ih =>
    intro first n h x hx
    by_cases hc : c = '-'
    · subst hc
      simp only [ltag, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · decide
      · exact ih _ _ h.2 x hx
    · have e : ltag first n (c :: r)
          = ((if first then isAlphaC c else isAlnumC c) && ltag first (n + 1) r) := by
        rw [ltag.eq_def]
        split <;> simp_all
      rw [e] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · apply alnum_notCtl
        cases first <;> simp_all [isAlnumC]
      · exact ih _ _ h2 x hx

theorem isLangtag_notCtl (cs : List Char) (h : isLangtag cs = true) :
    ∀ c ∈ cs, notCtl c = true := ltag_notCtl cs true 0 h

theorem termTsvC_notCtl (t : Term) (h : TsvSafeTerm t) : ∀ c ∈ termTsvC t, notCtl c = true := by
  intro c hc
  cases t with
  | iri i =>
    simp only [termTsvC, List.mem_cons, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc | rfl
    · decide
    · exact (iriChar_facts (h c hc)).2.2
    · decide
  | bnode b =>
    simp only [termTsvC, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · decide
    · decide
    · exact h c hc
  | lit s k =>
    cases k with
    | plain => exact quotedLex_notCtl _ c (by simpa [termTsvC] using hc)
    | lang l =>
      simp only [termTsvC, List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact quotedLex_notCtl _ c hc
      · decide
      · exact isLangtag_notCtl l.toList h c hc
    | typed d =>
      simp only [termTsvC] at hc
      by_cases hg : classifyNumC s.toList = some d ∧ s.toList.all notCtl = true
      · rw [if_pos hg] at hc
        have := hg.2
        simp only [List.all_eq_true] at this
        exact this c hc
      · rw [if_neg hg] at hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with ((hc | rfl | rfl | rfl) | hc) | rfl
        · exact quotedLex_notCtl _ c hc
        · decide
        · decide
        · decide
        · exact (iriChar_facts (h c hc)).2.2
        · decide

theorem termTsvC_ne_nil (t : Term) : termTsvC t ≠ [] := by
  cases t with
  | iri i => simp [termTsvC]
  | bnode b => simp [termTsvC]
  | lit s k =>
    cases k with
    | plain => simp [termTsvC, quotedLex]
    | lang l => simp [termTsvC, quotedLex]
    | typed d =>
      simp only [termTsvC]
      split
      · rename_i hg
        intro e
        have := hg.1
        rw [show s.toList = [] from e] at this
        simp [classifyNumC] at this
      · simp [quotedLex]

/-! ### Splitting -/

theorem splitOn_no_sep (c : Char) (x : List Char) (h : ∀ y ∈ x, y ≠ c) : splitOn c x = [x] := by
  induction x with
  | nil => rfl
  | cons a r ih =>
    have ha := h a (by simp)
    simp [splitOn, ha, ih (fun y hy => h y (by simp [hy]))]

theorem splitOn_append_sep (c : Char) (l rest : List Char) (h : ∀ y ∈ l, y ≠ c) :
    splitOn c (l ++ c :: rest) = l :: splitOn c rest := by
  induction l with
  | nil => simp [splitOn]
  | cons a r ih =>
    have ha := h a (by simp)
    simp [splitOn, ha, ih (fun y hy => h y (by simp [hy]))]

theorem joinTab_ne_nil (fs : List (List Char)) (hne : fs ≠ []) (h : ∀ f ∈ fs, f ≠ []) :
    joinTab fs ≠ [] := by
  cases fs with
  | nil => exact absurd rfl hne
  | cons x r =>
    cases r with
    | nil => simpa [joinTab] using h x (by simp)
    | cons y r' =>
      have := h x (by simp)
      simp [joinTab, this]

theorem splitOn_joinTab (fs : List (List Char)) (hne : fs ≠ [])
    (h : ∀ f ∈ fs, ∀ y ∈ f, y ≠ '\t') : splitOn '\t' (joinTab fs) = fs := by
  induction fs with
  | nil => exact absurd rfl hne
  | cons x r ih =>
    cases r with
    | nil => simpa [joinTab] using splitOn_no_sep '\t' x (h x (by simp))
    | cons y r' =>
      have e : joinTab (x :: y :: r') = x ++ '\t' :: joinTab (y :: r') := by simp [joinTab]
      rw [e, splitOn_append_sep _ _ _ (h x (by simp)),
        ih (by simp) (fun f hf => h f (by simp [hf]))]

theorem joinTab_mem (fs : List (List Char)) (c : Char) (hc : c ∈ joinTab fs) :
    c = '\t' ∨ ∃ f ∈ fs, c ∈ f := by
  induction fs with
  | nil => simp [joinTab] at hc
  | cons x r ih =>
    cases r with
    | nil => exact Or.inr ⟨x, by simp, by simpa [joinTab] using hc⟩
    | cons y r' =>
      have e : joinTab (x :: y :: r') = x ++ '\t' :: joinTab (y :: r') := by simp [joinTab]
      rw [e] at hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact Or.inr ⟨x, by simp, hc⟩
      · exact Or.inl rfl
      · rcases ih hc with h | ⟨f, hf, hcf⟩
        · exact Or.inl h
        · exact Or.inr ⟨f, by simp [hf], hcf⟩

theorem splitOn_lines (ls : List (List Char)) (h : ∀ l ∈ ls, ∀ y ∈ l, y ≠ '\n') :
    splitOn '\n' (ls.flatMap (fun l => l ++ ['\n'])) = ls ++ [[]] := by
  induction ls with
  | nil => simp [splitOn]
  | cons l r ih =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      splitOn_append_sep _ _ _ (h l (by simp)), ih (fun x hx => h x (by simp [hx]))]
    simp

theorem dropLastEmpty_append (ls : List (List Char)) : dropLastEmpty (ls ++ [[]]) = ls := by
  induction ls with
  | nil => simp [dropLastEmpty]
  | cons x r ih =>
    cases r with
    | nil => simp [dropLastEmpty]
    | cons y r' =>
      simp only [List.cons_append] at ih ⊢
      simp [dropLastEmpty, ih]

theorem stripCR_of_no_cr (l : List Char) (h : ∀ y ∈ l, y ≠ '\r') : stripCR l = l := by
  unfold stripCR
  split
  · rename_i r hr
    exfalso
    have : '\r' ∈ l.reverse := by rw [hr]; simp
    simp at this
    exact h _ this rfl
  · rfl

/-! ### Rows and headers -/

theorem parseHeader_vars (vars : List String) (hv : ∀ v ∈ vars, ∀ c ∈ v.toList, c ≠ '\t') :
    parseHeader (joinTab (vars.map varTsvC)) = some vars := by
  cases vars with
  | nil => simp [parseHeader, joinTab]
  | cons v r =>
    have hne : joinTab ((v :: r).map varTsvC) ≠ [] :=
      joinTab_ne_nil _ (by simp) (by
        intro f hf
        simp only [List.map_cons, List.mem_cons, List.mem_map] at hf
        rcases hf with rfl | ⟨a, _, rfl⟩ <;> simp [varTsvC])
    have hs := splitOn_joinTab ((v :: r).map varTsvC) (by simp) (by
      intro f hf y hy
      simp only [List.map_cons, List.mem_cons, List.mem_map] at hf
      rcases hf with rfl | ⟨a, ha, rfl⟩
      · simp only [varTsvC, List.mem_cons] at hy
        rcases hy with rfl | hy
        · decide
        · exact hv v (by simp) y hy
      · simp only [varTsvC, List.mem_cons] at hy
        rcases hy with rfl | hy
        · decide
        · exact hv a (by simp [ha]) y hy)
    unfold parseHeader
    rw [if_neg hne, hs]
    exact mapOpt_map_id _ _ _ (fun a _ => by simp [varTsvC])

theorem rowFromCells_row (vars : List String) (μ : Solution)
    (hs : ∀ v ∈ vars, ∀ t, μ.get v = some t → TsvSafeTerm t) :
    rowFromCells vars (tsvRowC vars μ) = some (Solution.canon vars μ) := by
  induction vars with
  | nil => rfl
  | cons v r ih =>
    have ih' : rowFromCells r (r.map (fun v => cellTsvC (μ.get v)))
        = some (r.filterMap (fun v => (μ.get v).map (fun t => (v, t)))) :=
      ih (fun w hw => hs w (by simp [hw]))
    simp only [cellTsvC] at ih'
    cases hg : μ.get v with
    | none =>
      simp [tsvRowC, Solution.canon, hg, cellTsvC, rowFromCells, List.filterMap_cons, ih']
    | some t =>
      have hsafe := hs v (by simp) t hg
      have hc := termTsvC_ne_nil t
      have hp := termTsv_roundtrip t hsafe
      simp [tsvRowC, Solution.canon, hg, cellTsvC, rowFromCells, List.filterMap_cons, hc, hp, ih']

theorem parseRow_row (vars : List String) (μ : Solution)
    (hv : ∀ v ∈ vars, ∀ c ∈ v.toList, c ≠ '\t')
    (hs : ∀ v ∈ vars, ∀ t, μ.get v = some t → TsvSafeTerm t) :
    parseRow vars (joinTab (tsvRowC vars μ)) = some (Solution.canon vars μ) := by
  cases vars with
  | nil => simp [parseRow, tsvRowC, joinTab, Solution.canon]
  | cons v r =>
    have hcell : ∀ f ∈ tsvRowC (v :: r) μ, ∀ y ∈ f, y ≠ '\t' := by
      intro f hf y hy
      simp only [tsvRowC, List.mem_map] at hf
      obtain ⟨w, hw, rfl⟩ := hf
      cases hg : μ.get w with
      | none => simp [cellTsvC, hg] at hy
      | some t =>
        simp only [cellTsvC, hg] at hy
        have := termTsvC_notCtl t (hs w hw t hg) y hy
        intro e; subst e; revert this; decide
    simp only [parseRow]
    rw [splitOn_joinTab _ (by simp [tsvRowC]) hcell]
    exact rowFromCells_row _ μ hs

/-! ### Document round trip -/

theorem tsvReadC_tsvWriteC (vars : List String) (sols : SolutionSeq)
    (hv : ∀ v ∈ vars, ∀ c ∈ v.toList, notCtl c = true)
    (hs : ∀ μ ∈ sols, ∀ v ∈ vars, ∀ t, μ.get v = some t → TsvSafeTerm t) :
    tsvReadC (tsvWriteC vars sols) = some (vars, sols.map (Solution.canon vars)) := by
  have hvt : ∀ v ∈ vars, ∀ c ∈ v.toList, c ≠ '\t' := by
    intro v hvv c hc e; have := hv v hvv c hc; subst e; revert this; decide
  -- the lines of the document
  let hl : List Char := joinTab (vars.map varTsvC)
  let rl : List (List Char) := sols.map (fun μ => joinTab (tsvRowC vars μ))
  have hdoc : tsvWriteC vars sols = (hl :: rl).flatMap (fun l => l ++ ['\n']) := by
    simp [tsvWriteC, tsvLineC, hl, rl, List.flatMap_cons, List.flatMap_map]
  -- no LF and no CR in lines
  have hno : ∀ l ∈ hl :: rl, ∀ y ∈ l, y ≠ '\n' ∧ y ≠ '\r' := by
    intro l hlm y hy
    have key : ∀ (fs : List (List Char)), (∀ f ∈ fs, ∀ c ∈ f, notCtl c = true) →
        ∀ y ∈ joinTab fs, y ≠ '\n' ∧ y ≠ '\r' := by
      intro fs hfs y hy
      rcases joinTab_mem fs y hy with rfl | ⟨f, hf, hyf⟩
      · exact ⟨by decide, by decide⟩
      · have := hfs f hf y hyf
        exact ⟨fun e => by subst e; revert this; decide, fun e => by subst e; revert this; decide⟩
    simp only [List.mem_cons, hl, rl, List.mem_map] at hlm
    rcases hlm with rfl | ⟨μ, hμ, rfl⟩
    · apply key _ _ y hy
      intro f hf c hc
      simp only [List.mem_map] at hf
      obtain ⟨a, ha, rfl⟩ := hf
      simp only [varTsvC, List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact hv a ha c hc
    · apply key _ _ y hy
      intro f hf c hc
      simp only [tsvRowC, List.mem_map] at hf
      obtain ⟨w, hw, rfl⟩ := hf
      cases hg : μ.get w with
      | none => simp [cellTsvC, hg] at hc
      | some t =>
        simp only [cellTsvC, hg] at hc
        exact termTsvC_notCtl t (hs μ hμ w hw t hg) c hc
  have hlines : (dropLastEmpty (splitOn '\n' (tsvWriteC vars sols))).map stripCR = hl :: rl := by
    rw [hdoc, splitOn_lines _ (fun l hl' y hy => (hno l hl' y hy).1), dropLastEmpty_append,
      List.map_congr_left (fun l hl' => stripCR_of_no_cr l (fun y hy => (hno l hl' y hy).2))]
    simp
  unfold tsvReadC
  rw [hlines]
  simp only
  rw [parseHeader_vars vars hvt]
  simp only
  have := mapOpt_map (parseRow vars) (fun μ => joinTab (tsvRowC vars μ)) sols (Solution.canon vars)
    (fun μ hμ => parseRow_row vars μ hvt (hs μ hμ))
  rw [show rl = sols.map (fun μ => joinTab (tsvRowC vars μ)) from rfl, this]

/-- The TSV text of a solution sequence parses back to the same solutions (bindings listed in
header order; unbound variables absent), provided variable names and terms are safe. -/
theorem tsvRead_tsvWrite (vars : List String) (sols : SolutionSeq)
    (hv : ∀ v ∈ vars, ∀ c ∈ v.toList, notCtl c = true)
    (hs : ∀ μ ∈ sols, ∀ v ∈ vars, ∀ t, μ.get v = some t → TsvSafeTerm t) :
    tsvRead (tsvWrite vars sols) = some (vars, sols.map (Solution.canon vars)) := by
  unfold tsvRead tsvWrite
  rw [String.toList_ofList]
  exact tsvReadC_tsvWriteC vars sols hv hs

theorem get_canon (vars : List String) (μ : Solution) (v : String) :
    (Solution.canon vars μ).get v = if v ∈ vars then μ.get v else none := by
  induction vars with
  | nil => simp [Solution.canon, Solution.get]
  | cons w ws ih =>
    unfold Solution.canon at ih ⊢
    cases hg : μ.get w with
    | none =>
      simp only [List.filterMap_cons, hg, Option.map_none]
      rw [ih]
      by_cases hw : w = v
      · subst hw; simp [hg]
      · simp [hw, Ne.symm hw]
    | some t =>
      simp only [List.filterMap_cons, hg, Option.map_some, Solution.get]
      by_cases hw : w = v
      · subst hw; simp [hg]
      · simp only [hw, if_false]
        rw [ih]
        simp [hw, Ne.symm hw]

theorem get_eq_none_of_not_key (μ : Solution) (v : String) (h : ∀ p ∈ μ, p.1 ≠ v) :
    μ.get v = none := by
  induction μ with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨k, t⟩ := p
    have hk := h (k, t) (by simp)
    simp [Solution.get, hk, ih (fun q hq => h q (by simp [hq]))]

/-- For a solution whose bound variables are among the header variables, the reader's solution
is the same partial function. -/
theorem canon_equiv (vars : List String) (μ : Solution) (h : ∀ p ∈ μ, p.1 ∈ vars) :
    Solution.Equiv (Solution.canon vars μ) μ := by
  intro v
  rw [get_canon]
  by_cases hv : v ∈ vars
  · simp [hv]
  · simp only [hv, if_false]
    exact (get_eq_none_of_not_key μ v (fun p hp e => hv (e ▸ h p hp))).symm

/-- Pointwise equivalence of two solution sequences (same length, equivalent solutions). -/
inductive SeqEquiv : SolutionSeq → SolutionSeq → Prop where
  | nil : SeqEquiv [] []
  | cons {μ ν r s} : Solution.Equiv μ ν → SeqEquiv r s → SeqEquiv (μ :: r) (ν :: s)

/-- Round trip up to the order of bindings inside each solution (the partial function is
preserved): the TSV text of a well-formed solution sequence is read back as a sequence of
equivalent solutions, with the same header. -/
theorem tsv_roundtrip_equiv (vars : List String) (sols : SolutionSeq)
    (hv : ∀ v ∈ vars, ∀ c ∈ v.toList, notCtl c = true)
    (hs : ∀ μ ∈ sols, ∀ v ∈ vars, ∀ t, μ.get v = some t → TsvSafeTerm t)
    (hd : ∀ μ ∈ sols, ∀ p ∈ μ, p.1 ∈ vars) :
    ∃ sols', tsvRead (tsvWrite vars sols) = some (vars, sols') ∧
      SeqEquiv sols sols' := by
  refine ⟨sols.map (Solution.canon vars), tsvRead_tsvWrite vars sols hv hs, ?_⟩
  induction sols with
  | nil => exact SeqEquiv.nil
  | cons μ r ih =>
    exact SeqEquiv.cons (fun v => (canon_equiv vars μ (hd μ (by simp))) v |>.symm)
      (ih (fun x hx y hy => hs x (by simp [hx]) y hy) (fun x hx p hp => hd x (by simp [hx]) p hp))

/-- A solution listing its bindings in header order is returned exactly. -/
theorem canon_of_ordered (vars : List String) (μ : Solution) (h : μ = Solution.canon vars μ) :
    Solution.canon vars μ = μ := h.symm

/-! ## IANA tab-separated-values (section 2: the format "confirm[s] to the formal specifications
of the relevant formats ... Tab Separated Value (TSV) [IANA-TSV]") -/

/-- The IANA registration's grammar: `field ::= [character]+`, `nameline ::= name [TAB name]+
EOL`, `record ::= field [TAB field]+ EOL`, `tsv ::= nameline record+`, with "Note that fields
that contain tabs are not allowable" and "Each record must have the same number of fields".
The BNF's `[TAB name]+` would demand two or more fields, but its own comment says "at least one
field, or more"; the comment is followed here.  Checked: the text ends in EOL, there are a
name line and at least one record, every field is nonempty, all lines have equally many
fields. -/
def ianaTsvCheck (cs : List Char) : Bool :=
  match (splitOn '\n' cs).reverse with
  | [] :: rev =>
    let ls := rev.reverse
    let counts := ls.map (fun l => (splitOn '\t' l).length)
    decide (2 ≤ ls.length) &&
      ls.all (fun l => (splitOn '\t' l).all (fun f => !f.isEmpty)) &&
      counts.all (fun k => k == counts.headD 0)
  | _ => false

end Owl2Verify.SemWeb.Full.SparqlResults
