import Owl2Verify.SemWeb.Full.SparqlResults.Core

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.Csv

  SPARQL 1.1 Query Results CSV and TSV Formats, W3C Recommendation 21 March 2013:
  sections 1 (introduction), 2 (transmission issues) and 3 (CSV).

  The CSV text is produced IN FULL (RFC 4180 quoting as required by 3.2, CRLF line ends as
  required by section 2).  The reader is a character-level state machine for RFC 4180 CSV
  (with the leniency of section 2: CRLF or LF).  Because the format is lossy, the reader returns
  the table of FIELD STRINGS, not solutions (section 1: "does not encode all the details of each
  RDF term").
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-! ## Terms to field strings (3.2) -/

/-- 3.2: "The entry in each field is the string corresponding to the RDF term value (c.f.
SPARQL STR()) without syntax to denote what kind of term it is.  ... Blank nodes use the
_:label form from Turtle and SPARQL." -/
def csvTermStr : Term → String
  | .iri i => i
  | .bnode b => "_:" ++ b
  | .lit s _ => s

/-- 3.1: "If a variable is not bound, an empty field is used." -/
def csvCell (t : Option Term) : String :=
  match t with
  | none => ""
  | some t => csvTermStr t

/-- The cells of one row, by position in the header (3.1: "each binding determined by the
position in the row"). -/
def csvRowCells (vars : List String) (μ : Solution) : List String :=
  vars.map (fun v => csvCell (μ.get v))

/-! ## RFC 4180 quoting (3.2) -/

/-- 3.2: fields containing `"` (0x22), `,` (0x2C), LF (0x0A) or CR (0x0D) must be quoted. -/
def csvSpecial (c : Char) : Bool := c == '"' || c == ',' || c == '\n' || c == '\r'

def csvNeedsQuote (cs : List Char) : Bool := cs.any csvSpecial

/-- 3.2: `"` is written as a pair of quotation marks `""` inside a quoted field. -/
def csvEscape : List Char → List Char
  | [] => []
  | '"' :: r => '"' :: '"' :: csvEscape r
  | c :: r => c :: csvEscape r

/-- A field: quoted by a pair of `"` if it contains a special character. -/
def csvFieldC (cs : List Char) : List Char :=
  if csvNeedsQuote cs then ['"'] ++ csvEscape cs ++ ['"'] else cs

def joinComma : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: r => x ++ ',' :: joinComma r

/-- A CSV record: fields separated by commas, ended by CRLF (section 2: "The end-of-line in
CSV is CRLF"). -/
def csvLineC (fs : List (List Char)) : List Char :=
  joinComma (fs.map csvFieldC) ++ ['\r', '\n']

/-! ## The abstract document: header and rows -/

/-- 3.1: the results table: a header line of variable names (without `?`), then rows of
equally many fields. -/
structure CsvTable where
  header : List String
  rows : List (List String)
  deriving DecidableEq, Repr

/-- The table of a SELECT result (3.1). -/
def csvTable (vars : List String) (sols : SolutionSeq) : CsvTable :=
  ⟨vars, sols.map (csvRowCells vars)⟩

/-- Printing a table as CSV text (header line first: "the SPARQL CSV Results Format must use a
header row"). -/
def CsvTable.print (t : CsvTable) : String :=
  String.ofList (csvLineC (t.header.map String.toList) ++
    (t.rows.flatMap (fun r => csvLineC (r.map String.toList))))

/-- The CSV serialisation of a solution sequence over the header variables `vars`. -/
def csvWrite (vars : List String) (sols : SolutionSeq) : String := (csvTable vars sols).print

/-! ## Reader: RFC 4180 as a state machine (with CRLF/LF leniency, section 2) -/

inductive CMode where
  | start | unq | quo | quoEnd | afterCR | err
  deriving DecidableEq

/-- Scanner state: current field (reversed), completed fields of the record (reversed),
completed records (reversed). -/
structure CSt where
  mode : CMode
  cur : List Char
  cfs : List (List Char)
  cdone : List (List (List Char))

def CSt.pushF (s : CSt) : CSt := { s with cfs := s.cur.reverse :: s.cfs, cur := [] }
def CSt.endRec (s : CSt) : CSt :=
  { s with cdone := s.cfs.reverse :: s.cdone, cfs := [], cur := [], mode := .start }

/-- A comma or line end after a field. -/
def csvSep (s : CSt) (c : Char) : CSt :=
  if c = ',' then { s.pushF with mode := .start }
  else if c = '\r' then { s.pushF with mode := .afterCR }
  else if c = '\n' then s.pushF.endRec
  else { s with mode := .err }

def csvStep (s : CSt) (c : Char) : CSt :=
  match s.mode with
  | .start =>
    if c = '"' then { s with mode := .quo, cur := [] }
    else if c = ',' ∨ c = '\r' ∨ c = '\n' then csvSep s c
    else { s with mode := .unq, cur := [c] }
  | .unq =>
    if c = ',' ∨ c = '\r' ∨ c = '\n' then csvSep s c else { s with cur := c :: s.cur }
  | .quo =>
    if c = '"' then { s with mode := .quoEnd } else { s with cur := c :: s.cur }
  | .quoEnd =>
    if c = '"' then { s with mode := .quo, cur := '"' :: s.cur } else csvSep s c
  | .afterCR => if c = '\n' then s.endRec else { s with mode := .err }
  | .err => s

def csvScan (s : CSt) (cs : List Char) : CSt := cs.foldl csvStep s

/-- End of input: a pending record is completed (the final line end is optional in RFC 4180);
an unterminated quote or a malformed record is an error. -/
def csvFinish (s : CSt) : Option (List (List (List Char))) :=
  match s.mode with
  | .start => if s.cfs = [] then some s.cdone.reverse else some (s.pushF.endRec.cdone.reverse)
  | .unq => some s.pushF.endRec.cdone.reverse
  | .quoEnd => some s.pushF.endRec.cdone.reverse
  | .afterCR => some s.endRec.cdone.reverse
  | .quo => none
  | .err => none

def csvParseC (cs : List Char) : Option (List (List (List Char))) :=
  csvFinish (csvScan ⟨.start, [], [], []⟩ cs)

/-- Records of a CSV text. -/
def csvParse (s : String) : Option (List (List String)) :=
  (csvParseC s.toList).map (fun rs => rs.map (fun r => r.map String.ofList))

/-- Reader of the SPARQL CSV format: header record, then rows; "Each row must have the same
number of fields". -/
def csvRead (s : String) : Option CsvTable :=
  match csvParse s with
  | some (h :: rows) => if rows.all (fun r => r.length = h.length) then some ⟨h, rows⟩ else none
  | _ => none

/-! ## Round trip of the text layer -/

theorem csvNeedsQuote_false {f : List Char} (h : csvNeedsQuote f = false) :
    ∀ c ∈ f, c ≠ '"' ∧ c ≠ ',' ∧ c ≠ '\n' ∧ c ≠ '\r' := by
  intro c hc
  simp only [csvNeedsQuote, List.any_eq_false] at h
  have := h c hc
  simp [csvSpecial] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem scan_unq (f : List Char) (hf : ∀ c ∈ f, c ≠ ',' ∧ c ≠ '\n' ∧ c ≠ '\r')
    (s : CSt) (hs : s.mode = .unq) (rest : List Char) :
    csvScan s (f ++ rest) = csvScan { s with cur := f.reverse ++ s.cur } rest := by
  induction f generalizing s with
  | nil => simp [csvScan]
  | cons c r ih =>
    have hc := hf c (by simp)
    have : csvStep s c = { s with cur := c :: s.cur } := by
      simp [csvStep, hs, hc.1, hc.2.1, hc.2.2]
    simp only [List.cons_append, csvScan, List.foldl_cons] at ih ⊢
    rw [this, ih (fun x hx => hf x (by simp [hx])) { s with cur := c :: s.cur } hs]
    simp

theorem scan_quo (f : List Char) (s : CSt) (hs : s.mode = .quo) (rest : List Char) :
    csvScan s (csvEscape f ++ '"' :: rest)
      = csvScan { s with mode := .quoEnd, cur := f.reverse ++ s.cur } rest := by
  induction f generalizing s with
  | nil => simp [csvScan, csvEscape, csvStep, hs]
  | cons c r ih =>
    by_cases hq : c = '"'
    · subst hq
      have h1 : csvStep s '"' = { s with mode := .quoEnd } := by simp [csvStep, hs]
      have h2 : csvStep { s with mode := .quoEnd } '"'
          = { s with mode := .quo, cur := '"' :: s.cur } := by simp [csvStep]
      have := ih { s with mode := .quo, cur := '"' :: s.cur } rfl
      simp only [csvEscape, List.cons_append, csvScan, List.foldl_cons] at this ⊢
      rw [h1, h2, this]
      simp
    · have h1 : csvStep s c = { s with cur := c :: s.cur } := by simp [csvStep, hs, hq]
      have := ih { s with cur := c :: s.cur } hs
      have e : csvEscape (c :: r) = c :: csvEscape r := by
        simp [csvEscape, hq]
      simp only [e, List.cons_append, csvScan, List.foldl_cons] at this ⊢
      rw [h1, this]
      simp

def startSt (cfs : List (List Char)) (cdone : List (List (List Char))) : CSt :=
  ⟨.start, [], cfs, cdone⟩

theorem scan_field_state (f rest : List Char) (cfs cdone) :
    ∃ m, (m = CMode.start ∨ m = CMode.unq ∨ m = CMode.quoEnd) ∧
      csvScan (startSt cfs cdone) (csvFieldC f ++ rest)
        = csvScan ⟨m, f.reverse, cfs, cdone⟩ rest := by
  unfold csvFieldC
  by_cases hq : csvNeedsQuote f = true
  · rw [if_pos hq]
    have e : ['"'] ++ csvEscape f ++ ['"'] ++ rest = '"' :: (csvEscape f ++ '"' :: rest) := by
      simp
    rw [e]
    have h1 : csvStep (startSt cfs cdone) '"' = ⟨.quo, [], cfs, cdone⟩ := by
      simp [csvStep, startSt]
    have := scan_quo f ⟨.quo, [], cfs, cdone⟩ rfl rest
    refine ⟨.quoEnd, by simp, ?_⟩
    simp only [csvScan, List.foldl_cons] at this ⊢
    rw [h1, this]
    simp
  · rw [if_neg hq]
    have hq' : csvNeedsQuote f = false := by simpa using hq
    have hf := csvNeedsQuote_false hq'
    cases f with
    | nil => exact ⟨.start, by simp, by simp [startSt]⟩
    | cons c r =>
      have hc := hf c (by simp)
      have h1 : csvStep (startSt cfs cdone) c = ⟨.unq, [c], cfs, cdone⟩ := by
        simp [csvStep, startSt, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
      have := scan_unq r
        (fun x hx => by have := hf x (by simp [hx]); exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩)
        ⟨.unq, [c], cfs, cdone⟩ rfl rest
      refine ⟨.unq, by simp, ?_⟩
      simp only [List.cons_append, csvScan, List.foldl_cons] at this ⊢
      rw [h1, this]
      simp

theorem scan_field_comma (f rest : List Char) (cfs cdone) :
    csvScan (startSt cfs cdone) (csvFieldC f ++ ',' :: rest)
      = csvScan (startSt (f :: cfs) cdone) rest := by
  obtain ⟨m, hm, e⟩ := scan_field_state f (',' :: rest) cfs cdone
  rw [e]
  rcases hm with rfl | rfl | rfl <;>
    simp [csvScan, csvStep, csvSep, CSt.pushF, startSt]

theorem scan_field_crlf (f rest : List Char) (cfs cdone) :
    csvScan (startSt cfs cdone) (csvFieldC f ++ '\r' :: '\n' :: rest)
      = csvScan (startSt [] ((f :: cfs).reverse :: cdone)) rest := by
  obtain ⟨m, hm, e⟩ := scan_field_state f ('\r' :: '\n' :: rest) cfs cdone
  rw [e]
  rcases hm with rfl | rfl | rfl <;>
    simp [csvScan, csvStep, csvSep, CSt.pushF, CSt.endRec, startSt]

theorem scan_line (fs : List (List Char)) (hne : fs ≠ []) (rest : List Char) (cfs cdone) :
    csvScan (startSt cfs cdone) (csvLineC fs ++ rest)
      = csvScan (startSt [] ((cfs.reverse ++ fs) :: cdone)) rest := by
  induction fs generalizing cfs with
  | nil => exact absurd rfl hne
  | cons x r ih =>
    cases r with
    | nil =>
      simp only [csvLineC, List.map_cons, List.map_nil, joinComma, List.append_assoc,
        List.cons_append, List.nil_append]
      rw [scan_field_crlf]
      simp
    | cons y r' =>
      have e : csvLineC (x :: y :: r') ++ rest
          = csvFieldC x ++ ',' :: (csvLineC (y :: r') ++ rest) := by
        simp [csvLineC, joinComma]
      rw [e, scan_field_comma, ih (by simp)]
      simp

theorem scan_lines (rs : List (List (List Char))) (h : ∀ r ∈ rs, r ≠ []) (cdone) :
    csvScan (startSt [] cdone) (rs.flatMap csvLineC) = startSt [] (rs.reverse ++ cdone) := by
  induction rs generalizing cdone with
  | nil => simp [csvScan, startSt]
  | cons r rs ih =>
    rw [List.flatMap_cons, scan_line r (h r (by simp)) _ [] cdone]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [startSt]

/-- The text layer round-trips: any list of nonempty records (fields arbitrary strings, including
quotes, commas and line breaks) is recovered from its CSV text. -/
theorem csvParseC_lines (rs : List (List (List Char))) (h : ∀ r ∈ rs, r ≠ []) :
    csvParseC (rs.flatMap csvLineC) = some rs := by
  unfold csvParseC
  have := scan_lines rs h []
  simp only [List.append_nil] at this
  show csvFinish (csvScan (startSt [] []) _) = _
  rw [this]
  simp [csvFinish, startSt]

theorem csvRead_print (t : CsvTable) (hh : t.header ≠ [])
    (hr : ∀ r ∈ t.rows, r.length = t.header.length) : csvRead t.print = some t := by
  obtain ⟨h, rows⟩ := t
  simp only at hh hr
  have hne : ∀ r ∈ (h.map String.toList) :: rows.map (fun r => r.map String.toList), r ≠ [] := by
    intro r hr'
    simp at hr'
    rcases hr' with rfl | ⟨a, ha, rfl⟩
    · simpa using hh
    · have := hr a ha
      intro e
      have : a = [] := by simpa using e
      subst this
      simp at *
      exact hh (List.length_eq_zero_iff.mp this.symm)
  have key := csvParseC_lines ((h.map String.toList) :: rows.map (fun r => r.map String.toList)) hne
  simp only [CsvTable.print]
  have e2 : (csvLineC (h.map String.toList) ++ rows.flatMap (fun r => csvLineC (r.map String.toList)))
      = ((h.map String.toList) :: rows.map (fun r => r.map String.toList)).flatMap csvLineC := by
    simp [List.flatMap_cons, List.flatMap_map]
  rw [e2]
  have hp : csvParse (String.ofList (((h.map String.toList) ::
      rows.map (fun r => r.map String.toList)).flatMap csvLineC)) = some (h :: rows) := by
    unfold csvParse
    rw [String.toList_ofList, key]
    simp [List.map_map, Function.comp_def]
  unfold csvRead
  rw [hp]
  simp only [List.all_eq_true, decide_eq_true_eq]
  rw [if_pos hr]

/-- The CSV text of a solution sequence parses back to its table of field strings. -/
theorem csvRead_csvWrite (vars : List String) (sols : SolutionSeq) (hv : vars ≠ []) :
    csvRead (csvWrite vars sols) = some (csvTable vars sols) := by
  apply csvRead_print
  · simpa [csvTable] using hv
  · intro r hr
    simp [csvTable] at hr
    obtain ⟨μ, _, rfl⟩ := hr
    simp [csvRowCells, csvTable]

/-! ## RFC 4180 section 2: the ABNF (section 2 of the SPARQL document: "The SPARQL results
formats described here confirm to the formal specifications of the relevant formats, Comma
Separated values (CSV) [RFC4180]") -/

/-- RFC 4180: `TEXTDATA = %x20-21 / %x23-2B / %x2D-7E` (printable US-ASCII without `"` and
`,`). -/
def rfcTextdata (c : Char) : Bool :=
  let n := c.toNat
  (0x20 ≤ n && n ≤ 0x21) || (0x23 ≤ n && n ≤ 0x2B) || (0x2D ≤ n && n ≤ 0x7E)

/-- TEXTDATA widened to every character except `"`, `,`, CR, LF: the reading RFC 4180 section 3
allows ("other character sets defined by IANA for the "text" tree may be used in conjunction
with the "charset" parameter") and the SPARQL document needs (section 2 recommends UTF-8). -/
def wideTextdata (c : Char) : Bool := !csvSpecial c

/-- Inner part of `escaped = DQUOTE *(TEXTDATA / COMMA / CR / LF / 2DQUOTE) DQUOTE`. -/
def escInner (td : Char → Bool) : List Char → Bool
  | [] => true
  | '"' :: '"' :: r => escInner td r
  | '"' :: _ => false
  | c :: r => (td c || c == ',' || c == '\r' || c == '\n') && escInner td r

/-- `field = (escaped / non-escaped)`, `non-escaped = *TEXTDATA`. -/
def fieldAbnf (td : Char → Bool) (f : List Char) : Bool :=
  f.all td ||
  (match f with
   | '"' :: r =>
     (match r.reverse with
      | '"' :: m => escInner td m.reverse
      | _ => false)
   | _ => false)

/-- Records joined by CRLF (no CRLF after the last). -/
def joinCRLF : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: r => x ++ '\r' :: '\n' :: joinCRLF r

/-- `file = [header CRLF] record *(CRLF record) [CRLF]`, `header = name *(COMMA name)`,
`record = field *(COMMA field)`, `name = field` (header and record have the same shape, so a
file is one or more comma-separated records joined by CRLF, with an optional final CRLF).  The
rule "Each line should contain the same number of fields" is a SHOULD and is not part of the
grammar. -/
def Rfc4180File (td : Char → Bool) (cs : List Char) : Prop :=
  ∃ recs : List (List (List Char)), recs ≠ [] ∧
    (∀ r ∈ recs, r ≠ [] ∧ ∀ f ∈ r, fieldAbnf td f = true) ∧
    (cs = joinCRLF (recs.map joinComma) ∨ cs = joinCRLF (recs.map joinComma) ++ ['\r', '\n'])

/-- The written records (fields after quoting) of a table. -/
def csvRecs (t : CsvTable) : List (List (List Char)) :=
  (t.header :: t.rows).map (fun r => r.map (fun s => csvFieldC s.toList))

theorem escInner_csvEscape (f : List Char) : escInner wideTextdata (csvEscape f) = true := by
  induction f with
  | nil => rfl
  | cons c r ih =>
    by_cases hq : c = '"'
    · subst hq; simp [csvEscape, escInner, ih]
    · have e : csvEscape (c :: r) = c :: csvEscape r := by simp [csvEscape, hq]
      rw [e]
      have : (wideTextdata c || c == ',' || c == '\r' || c == '\n') = true := by
        by_cases h1 : c = ',' <;> by_cases h2 : c = '\r' <;> by_cases h3 : c = '\n' <;>
          simp_all [wideTextdata, csvSpecial]
      unfold escInner
      split <;> simp_all

theorem fieldAbnf_csvFieldC (f : List Char) : fieldAbnf wideTextdata (csvFieldC f) = true := by
  unfold csvFieldC
  by_cases hq : csvNeedsQuote f = true
  · rw [if_pos hq]
    have e : ['"'] ++ csvEscape f ++ ['"'] = '"' :: (csvEscape f ++ ['"']) := by simp
    rw [e]
    unfold fieldAbnf
    simp [escInner_csvEscape]
  · rw [if_neg hq]
    have hq' : csvNeedsQuote f = false := by simpa using hq
    have h := csvNeedsQuote_false hq'
    unfold fieldAbnf
    have : f.all wideTextdata = true := by
      simp only [List.all_eq_true]
      intro c hc
      have := h c hc
      simp [wideTextdata, csvSpecial, this.1, this.2.1, this.2.2.1, this.2.2.2]
    simp [this]

theorem flatMap_crlf (xs : List (List Char)) (h : xs ≠ []) :
    xs.flatMap (fun x => x ++ ['\r', '\n']) = joinCRLF xs ++ ['\r', '\n'] := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x r ih =>
    cases r with
    | nil => simp [joinCRLF]
    | cons y r' =>
      rw [List.flatMap_cons, ih (by simp)]
      simp [joinCRLF]

/-- The printed table conforms to the RFC 4180 grammar (with TEXTDATA widened as RFC 4180
section 3 allows), whenever the header is nonempty and every row is nonempty. -/
theorem print_rfc4180 (t : CsvTable) (hh : t.header ≠ [])
    (hr : ∀ r ∈ t.rows, r ≠ []) : Rfc4180File wideTextdata (t.print.toList) := by
  refine ⟨csvRecs t, by simp [csvRecs], ?_, Or.inr ?_⟩
  · intro r hrm
    simp only [csvRecs, List.map_cons, List.mem_cons, List.mem_map] at hrm
    rcases hrm with rfl | ⟨a, ha, rfl⟩
    · refine ⟨by simpa using hh, ?_⟩
      intro f hf
      simp only [List.mem_map] at hf
      obtain ⟨s, _, rfl⟩ := hf
      exact fieldAbnf_csvFieldC _
    · refine ⟨by simpa using hr a ha, ?_⟩
      intro f hf
      simp only [List.mem_map] at hf
      obtain ⟨s, _, rfl⟩ := hf
      exact fieldAbnf_csvFieldC _
  · simp only [CsvTable.print, String.toList_ofList]
    have e : csvLineC (t.header.map String.toList) ++
        t.rows.flatMap (fun r => csvLineC (r.map String.toList))
        = ((csvRecs t).map joinComma).flatMap (fun x => x ++ ['\r', '\n']) := by
      simp [csvRecs, csvLineC, List.flatMap_cons, List.flatMap_map, Function.comp_def,
        List.map_map]
    rw [e, flatMap_crlf _ (by simp [csvRecs])]

/-- The CSV serialisation conforms to RFC 4180 (TEXTDATA widened) for a nonempty header. -/
theorem csvWrite_rfc4180 (vars : List String) (sols : SolutionSeq) (hv : vars ≠ []) :
    Rfc4180File wideTextdata (csvWrite vars sols).toList := by
  apply print_rfc4180
  · simpa [csvTable] using hv
  · intro r hr
    simp [csvTable] at hr
    obtain ⟨μ, _, rfl⟩ := hr
    simpa [csvRowCells] using hv

end Owl2Verify.SemWeb.Full.SparqlResults
