import Owl2Verify.SemWeb.Full.DirectMapping.Core

/-!
  Owl2Verify.SemWeb.Full.DirectMapping.Completion

  Completion pass (December 2026) of the translation of **A Direct Mapping of Relational
  Data to RDF** (W3C Recommendation 27 September 2012).  It adds:
  * the delegated functions that are small enough to transcribe from their own normative
    sources: the R2RML 7.3 "IRI-safe version" of a string (with UTF-8 from RFC 3629
    section 3 and `iunreserved` / `ucschar` from RFC 3987 section 2.2), and RFC 3986
    section 5.2 reference resolution (which RFC 3987 section 6.5 applies to IRIs);
  * the two readings of the base IRI (Section 2 "resolved against a base IRI [RFC3987]",
    Section 3 "appending to a base");
  * Section 3 items without a row before: views, escaping of the separators;
  * the Section 2.1 note "these reference row identifiers must coincide with the subject
    used for the triples generated from the referenced row", proved for every database;
  * the reference predicate of two foreign keys on the same columns (review NRDB-DM15);
  * a sample of the W3C RDB2RDF test suite (Direct Mapping cases D001, D005, D009, D017,
    D022, D024), transcribed by hand from `create.sql` and `directGraph.ttl`.
-/

namespace Owl2Verify.SemWeb.Full.DirectMapping

/-! ## R2RML 7.3: the IRI-safe version of a string

  R2RML 7.3: "The IRI-safe version of a string is obtained by applying the following
  transformation to any character that is not in the iunreserved production in [RFC3987]:
  Convert the character to a sequence of one or more octets using UTF-8 [RFC3629];
  Percent-encode each octet [RFC3986]". -/

/-- RFC 3987 section 2.2 `ucschar = %xA0-D7FF / %xF900-FDCF / %xFDF0-FFEF / %x10000-1FFFD /
    %x20000-2FFFD / ... / %xD0000-DFFFD / %xE1000-EFFFD`. -/
def ucschar (n : Nat) : Bool :=
  (0xA0 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
  (0x10000 ≤ n && n ≤ 0x1FFFD) || (0x20000 ≤ n && n ≤ 0x2FFFD) || (0x30000 ≤ n && n ≤ 0x3FFFD) ||
  (0x40000 ≤ n && n ≤ 0x4FFFD) || (0x50000 ≤ n && n ≤ 0x5FFFD) || (0x60000 ≤ n && n ≤ 0x6FFFD) ||
  (0x70000 ≤ n && n ≤ 0x7FFFD) || (0x80000 ≤ n && n ≤ 0x8FFFD) || (0x90000 ≤ n && n ≤ 0x9FFFD) ||
  (0xA0000 ≤ n && n ≤ 0xAFFFD) || (0xB0000 ≤ n && n ≤ 0xBFFFD) || (0xC0000 ≤ n && n ≤ 0xCFFFD) ||
  (0xD0000 ≤ n && n ≤ 0xDFFFD) || (0xE1000 ≤ n && n ≤ 0xEFFFD)

/-- RFC 3987 section 2.2 `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`
    (ALPHA and DIGIT are the ASCII letters and digits of RFC 5234). -/
def iunreserved (c : Char) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) ||
  c == '-' || c == '.' || c == '_' || c == '~' || ucschar n

/-- RFC 3629 section 3, the table "Char. number range | UTF-8 octet sequence":
    `0000 0000-0000 007F | 0xxxxxxx`, `0000 0080-0000 07FF | 110xxxxx 10xxxxxx`,
    `0000 0800-0000 FFFF | 1110xxxx 10xxxxxx 10xxxxxx`,
    `0001 0000-0010 FFFF | 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx`. -/
def utf8Octets (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- RFC 3986 section 2.1 "percent-encoded octet": '%' and two upper-case hexadecimal digits
    ("For consistency, URI producers and normalizers should use uppercase hexadecimal
    digits"). -/
def pctOctet (o : Nat) : List Char := ['%', hexDigit ((o / 16) % 16), hexDigit (o % 16)]

/-- R2RML 7.3 for one character. -/
def iriSafeChar (c : Char) : List Char :=
  if iunreserved c then [c] else (utf8Octets c.toNat).flatMap pctOctet

/-- R2RML 7.3 "IRI-safe version" of a string: the percent-encoding of Section 3
    ("Definition percent-encode: Replace the string with the IRI-safe form per section 7.3
    of [R2RML]"), transcribed in full.  This replaces the ASCII-only sample `ueR2RML`. -/
def ueIriSafe (s : String) : String := String.ofList (s.toList.flatMap iriSafeChar)

/-- The examples of R2RML 7.3 ("The following table shows examples of strings and their
    IRI-safe versions"), all five rows, plus two non-ASCII characters outside `ucschar`
    (U+0080, two UTF-8 octets; U+E000, private use, three octets). -/
theorem r2rml_7_3_examples :
    ueIriSafe "42" = "42" ∧
    ueIriSafe "Hello World!" = "Hello%20World%21" ∧
    ueIriSafe "2011-08-23T22:17:00Z" = "2011-08-23T22%3A17%3A00Z" ∧
    ueIriSafe "~A_17.1-2" = "~A_17.1-2" ∧
    ueIriSafe "葉篤正" = "葉篤正" ∧
    ueIriSafe "\u0080" = "%C2%80" ∧
    ueIriSafe "" = "%EE%80%80" := by decide

/-- The ASCII-only sample `ueR2RML` used by the examples of Section 2 agrees with the full
    transcription on the strings of those examples. -/
theorem ueR2RML_agrees_on_examples :
    ["People", "ID", "Addresses", "pencil survey", "a/b;c=d#e", "A_17.1-2~x", "TaskAssignments",
      "Department", "name=accounting"].all (fun s => ueR2RML s == ueIriSafe s) = true := by decide

theorem hexDigit_lt16_safe (n : Nat) : (hexDigit (n % 16)).isAlphanum = true :=
  hexDigit_safe _ (Nat.mod_lt _ (by decide))

theorem pctOctet_safe (o : Nat) : ∀ d ∈ pctOctet o, IriSafeChar d ∧ d ≠ '#' ∧ d ≠ ';' ∧ d ≠ '/' ∧ d ≠ '=' := by
  intro d hd
  simp only [pctOctet, List.mem_cons, List.not_mem_nil, or_false] at hd
  have hx : ∀ n, n < 16 → hexDigit n ≠ '#' ∧ hexDigit n ≠ ';' ∧ hexDigit n ≠ '/' ∧ hexDigit n ≠ '=' := by
    decide
  rcases hd with rfl | rfl | rfl
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by decide, by decide, by decide, by decide⟩
  · exact ⟨Or.inl (hexDigit_lt16_safe _), hx _ (Nat.mod_lt _ (by decide))⟩
  · exact ⟨Or.inl (hexDigit_lt16_safe _), hx _ (Nat.mod_lt _ (by decide))⟩

theorem iunreserved_safe (c : Char) (h : iunreserved c = true) :
    IriSafeChar c ∧ c ≠ '#' ∧ c ≠ ';' ∧ c ≠ '/' ∧ c ≠ '=' := by
  have hn : c ≠ '#' ∧ c ≠ ';' ∧ c ≠ '/' ∧ c ≠ '=' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)
  refine ⟨?_, hn⟩
  unfold iunreserved at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold IriSafeChar
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · left; simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; exact ⟨h.1, h.2⟩
  · left; simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; right; exact ⟨h.1, h.2⟩
  · left; simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right; exact ⟨h.1, h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right; right; right; right; right; right
    unfold ucschar at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem iriSafeChar_safe (c : Char) :
    ∀ d ∈ iriSafeChar c, IriSafeChar d ∧ d ≠ '#' ∧ d ≠ ';' ∧ d ≠ '/' ∧ d ≠ '=' := by
  intro d hd
  unfold iriSafeChar at hd
  by_cases hk : iunreserved c = true
  · simp only [hk, ite_true, List.mem_singleton] at hd
    subst hd
    exact iunreserved_safe _ hk
  · simp only [hk, Bool.false_eq_true, ite_false, List.mem_flatMap] at hd
    obtain ⟨o, _, ho⟩ := hd
    exact pctOctet_safe o d ho

/-- Section 3: "These identifiers are separated by the punctuation characters '#', ';', '/'
    and '='.  All SQL identifiers are escaped following R2RML's escaping rules": the
    IRI-safe version of any string contains none of the four separators, and only
    characters allowed by `IriSafeChar`. -/
theorem ueIriSafe_escapes_separators (s : String) :
    ∀ c ∈ (ueIriSafe s).toList, IriSafeChar c ∧ c ≠ '#' ∧ c ≠ ';' ∧ c ≠ '/' ∧ c ≠ '=' := by
  intro c hc
  simp only [ueIriSafe, String.toList_ofList, List.mem_flatMap] at hc
  obtain ⟨d, _, hd⟩ := hc
  exact iriSafeChar_safe d c hd

/-! ## RFC 3986 section 5.2: reference resolution

  Section 2: "The algorithms in this document compose a graph of relative IRIs which must be
  resolved against a base IRI [RFC3987]"; RFC 3987 section 6.5: "the algorithms of
  [RFC3986] can be applied directly".  Transcribed from RFC 3986: Appendix B (parsing),
  5.2.2 (transform references, strict parser), 5.2.3 (merge), 5.2.4 (remove_dot_segments),
  5.3 (recomposition). -/

/-- The five components of RFC 3986 section 3; `none` is "undefined" ("A component is
    undefined if its associated delimiter does not appear in the URI reference; the path
    component is never undefined"). -/
structure UriRef where
  scheme : Option (List Char)
  authority : Option (List Char)
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)
  deriving DecidableEq, Repr

/-- The longest prefix without a character of `stops`, and the rest (starting at the stop). -/
def spanUntil (stops : List Char) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: r => if stops.contains c then ([], c :: r) else
      let p := spanUntil stops r
      (c :: p.1, p.2)

/-- RFC 3986 Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`, with
    scheme = $2, authority = $4, path = $5, query = $7, fragment = $9. -/
def parseUriRef (s : String) : UriRef :=
  let l := s.toList
  let (scheme, l1) : Option (List Char) × List Char :=
    match spanUntil [':', '/', '?', '#'] l with
    | (a@(_ :: _), ':' :: r) => (some a, r)
    | _ => (none, l)
  let (authority, l2) : Option (List Char) × List Char :=
    match l1 with
    | '/' :: '/' :: r => let p := spanUntil ['/', '?', '#'] r; (some p.1, p.2)
    | _ => (none, l1)
  let (path, l3) := spanUntil ['?', '#'] l2
  let (query, l4) : Option (List Char) × List Char :=
    match l3 with
    | '?' :: r => let p := spanUntil ['#'] r; (some p.1, p.2)
    | _ => (none, l3)
  let fragment : Option (List Char) :=
    match l4 with
    | '#' :: r => some r
    | _ => none
  ⟨scheme, authority, path, query, fragment⟩

/-- 5.2.4 step 2C: "remove the last segment and its preceding "/" (if any) from the output
    buffer". -/
def dropLastSegment (out : List Char) : List Char :=
  match (out.reverse.dropWhile (· != '/')) with
  | [] => []
  | _ :: r => r.reverse

/-- RFC 3986 5.2.4 "Remove Dot Segments", the two-buffer method, steps 2A-2E in order.
    MODELLING NOTE: the loop runs on fuel; every step shortens the input buffer, so fuel
    `input.length + 1` (used by `removeDotSegments`) always suffices. -/
def removeDotSegmentsAux : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, '.' :: '.' :: '/' :: r, out => removeDotSegmentsAux n r out          -- 2A "../"
  | n + 1, '.' :: '/' :: r, out => removeDotSegmentsAux n r out                -- 2A "./"
  | n + 1, '/' :: '.' :: '/' :: r, out => removeDotSegmentsAux n ('/' :: r) out -- 2B "/./"
  | n + 1, ['/', '.'], out => removeDotSegmentsAux n ['/'] out                  -- 2B "/."
  | n + 1, '/' :: '.' :: '.' :: '/' :: r, out =>
      removeDotSegmentsAux n ('/' :: r) (dropLastSegment out)                   -- 2C "/../"
  | n + 1, ['/', '.', '.'], out => removeDotSegmentsAux n ['/'] (dropLastSegment out) -- 2C "/.."
  | n + 1, ['.'], out => removeDotSegmentsAux n [] out                          -- 2D
  | n + 1, ['.', '.'], out => removeDotSegmentsAux n [] out                     -- 2D
  | n + 1, c :: r, out =>                                                       -- 2E
      let p := spanUntil ['/'] r
      removeDotSegmentsAux n p.2 (out ++ c :: p.1)

def removeDotSegments (p : List Char) : List Char := removeDotSegmentsAux (p.length + 1) p []

/-- RFC 3986 5.2.3 "Merge Paths". -/
def mergePaths (base : UriRef) (rpath : List Char) : List Char :=
  if base.authority.isSome && base.path.isEmpty then '/' :: rpath
  else (base.path.reverse.dropWhile (· != '/')).reverse ++ rpath

/-- RFC 3986 5.2.2 "Transform References" (strict: a scheme in the reference is never
    ignored). -/
def transformRef (B R : UriRef) : UriRef :=
  if R.scheme.isSome then
    ⟨R.scheme, R.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else if R.authority.isSome then
    ⟨B.scheme, R.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else if R.path.isEmpty then
    ⟨B.scheme, B.authority, B.path, if R.query.isSome then R.query else B.query, R.fragment⟩
  else if R.path.head? == some '/' then
    ⟨B.scheme, B.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else
    ⟨B.scheme, B.authority, removeDotSegments (mergePaths B R.path), R.query, R.fragment⟩

/-- RFC 3986 5.3 "Component Recomposition". -/
def recompose (u : UriRef) : String :=
  String.ofList <|
    (match u.scheme with | some s => s ++ [':'] | none => []) ++
    (match u.authority with | some a => '/' :: '/' :: a | none => []) ++
    u.path ++
    (match u.query with | some q => '?' :: q | none => []) ++
    (match u.fragment with | some f => '#' :: f | none => [])

/-- RFC 3986 section 5.2: the target URI of reference `ref` against `base`. -/
def resolve3986 (base ref : String) : String :=
  recompose (transformRef (parseUriRef base) (parseUriRef ref))

/-- RFC 3986 Appendix B, the worked example `http://www.ics.uci.edu/pub/ietf/uri/#Related`. -/
theorem rfc3986_appendixB_example :
    parseUriRef "http://www.ics.uci.edu/pub/ietf/uri/#Related" =
      ⟨some "http".toList, some "www.ics.uci.edu".toList, "/pub/ietf/uri/".toList, none,
        some "Related".toList⟩ := by decide

/-- RFC 3986 5.2.4, the two traces printed there. -/
theorem rfc3986_5_2_4_examples :
    removeDotSegments "/a/b/c/./../../g".toList = "/a/g".toList ∧
    removeDotSegments "mid/content=5/../6".toList = "mid/6".toList := by decide

/-- RFC 3986 5.4.1 "Normal Examples", all 23, base `http://a/b/c/d;p?q`. -/
def rfc3986Normal : List (String × String) :=
  [("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"), ("g/", "http://a/b/c/g/"),
   ("/g", "http://a/g"), ("//g", "http://g"), ("?y", "http://a/b/c/d;p?y"),
   ("g?y", "http://a/b/c/g?y"), ("#s", "http://a/b/c/d;p?q#s"), ("g#s", "http://a/b/c/g#s"),
   ("g?y#s", "http://a/b/c/g?y#s"), (";x", "http://a/b/c/;x"), ("g;x", "http://a/b/c/g;x"),
   ("g;x?y#s", "http://a/b/c/g;x?y#s"), ("", "http://a/b/c/d;p?q"), (".", "http://a/b/c/"),
   ("./", "http://a/b/c/"), ("..", "http://a/b/"), ("../", "http://a/b/"),
   ("../g", "http://a/b/g"), ("../..", "http://a/"), ("../../", "http://a/"),
   ("../../g", "http://a/g")]

/-- RFC 3986 5.4.2 "Abnormal Examples", all 19 (strict parser for the last one,
    `"http:g" = "http:g" ; for strict parsers`). -/
def rfc3986Abnormal : List (String × String) :=
  [("../../../g", "http://a/g"), ("../../../../g", "http://a/g"), ("/./g", "http://a/g"),
   ("/../g", "http://a/g"), ("g.", "http://a/b/c/g."), (".g", "http://a/b/c/.g"),
   ("g..", "http://a/b/c/g.."), ("..g", "http://a/b/c/..g"), ("./../g", "http://a/b/g"),
   ("./g/.", "http://a/b/c/g/"), ("g/./h", "http://a/b/c/g/h"), ("g/../h", "http://a/b/c/h"),
   ("g;x=1/./y", "http://a/b/c/g;x=1/y"), ("g;x=1/../y", "http://a/b/c/y"),
   ("g?y/./x", "http://a/b/c/g?y/./x"), ("g?y/../x", "http://a/b/c/g?y/../x"),
   ("g#s/./x", "http://a/b/c/g#s/./x"), ("g#s/../x", "http://a/b/c/g#s/../x"),
   ("http:g", "http:g")]

theorem rfc3986_5_4_1_normal :
    rfc3986Normal.all (fun (r, t) => resolve3986 "http://a/b/c/d;p?q" r == t) = true := by decide

theorem rfc3986_5_4_2_abnormal :
    rfc3986Abnormal.all (fun (r, t) => resolve3986 "http://a/b/c/d;p?q" r == t) = true := by decide

/-! ## The base IRI: Section 2 against Section 3

  Section 2 (informative): relative IRIs "must be resolved against a base IRI [RFC3987]".
  Section 3 (normative): "A base IRI defines a web space for the IRIs in this graph; for the
  purposes of this specification, all IRIs are generated by appending to a base."  Both
  readings are now executable: `resolve3986` and `appendBase`.  See Observation 18. -/

/-- Section 3 "all IRIs are generated by appending to a base". -/
def appendBase (base rel : String) : String := base ++ rel

/-- R2RML 10.2 canonical lexical forms for the sample of the test suite: an INT given by
    digits loses its leading zeros (`xsd:integer`), a FLOAT given by digits (an integer value)
    is written in the canonical `xsd:double` form `d.dddEn` ("30" gives "3.0E1"); other
    values are kept as given.  A sample instance, enough for the test cases used here, not
    a transcription of XSD canonical mappings (still a parameter). -/
def digitsOnly (l : List Char) : Bool := !l.isEmpty && l.all Char.isDigit

def canonInteger (s : String) : String :=
  let l := s.toList
  if digitsOnly l then
    match l.dropWhile (· == '0') with
    | [] => "0"
    | ds => String.ofList ds
  else s

def canonDoubleOfDigits (s : String) : String :=
  let l := s.toList
  if digitsOnly l then
    match l.dropWhile (· == '0') with
    | [] => "0.0E0"
    | d :: rest =>
        let frac := (rest.reverse.dropWhile (· == '0')).reverse
        String.ofList (d :: '.' :: (if frac.isEmpty then ['0'] else frac)) ++ "E" ++ toString rest.length
  else s

def naturalTC : Datatype → Value → Literal
  | .INT, v => .typed (canonInteger v) (xsd "integer")
  | .FLOAT, v => .typed (canonDoubleOfDigits v) (xsd "double")
  | .DATE, v => .typed v (xsd "date")
  | .TIME, v => .typed v (xsd "time")
  | .TIMESTAMP, v => .typed v (xsd "dateTime")
  | _, v => .plain v none

/-- Parameters with the two delegated functions now transcribed in full (R2RML 7.3
    percent-encoding, RFC 3986 resolution) and the sample natural mapping `naturalTC`. -/
def pFull : Params where
  ue := ueIriSafe
  natural := naturalTC
  canonical := fun d x => (naturalTC d x).lexicalForm
  sqlEq := fun _ a b => a == b
  resolve := resolve3986

theorem pFull_assumptions : ParamsAssumptions pFull where
  ue_safe := fun s c hc => (ueIriSafe_escapes_separators s c hc).1
  eq_refl := by intro d v; simp [pFull]
  eq_symm := by intro d u v h; simp only [pFull, beq_iff_eq] at *; exact h.symm

theorem canon_samples :
    canonDoubleOfDigits "30" = "3.0E1" ∧ canonDoubleOfDigits "20" = "2.0E1" ∧
    canonDoubleOfDigits "0123" = "1.23E2" ∧ canonInteger "007" = "7" := by decide

/-- The Section 2.1 graph with base `http://foo.example/DB/` is the same under the two
    readings of the base, and under the full parameters. -/
theorem ex21_resolved_rfc :
    resolveGraph pFull "http://foo.example/DB/" (directGraph pFull db21) =
      resolveGraph { p0 with resolve := appendBase } "http://foo.example/DB/" (directGraph p0 db21) := by
  decide

/-- The readings differ for a base without a final '/', and for the dot segments a table
    named `.` or `..` produces (`.` and `.` are `iunreserved`, so they are not encoded): the
    table IRI of a table named `..` resolves to the parent of the base, and the row IRI of a
    row of it leaves the base's "web space". -/
theorem base_readings_differ :
    resolve3986 "http://foo.example/DB" "People/ID=7" = "http://foo.example/People/ID=7" ∧
    appendBase "http://foo.example/DB" "People/ID=7" = "http://foo.example/DBPeople/ID=7" ∧
    ueIriSafe ".." = ".." ∧
    resolve3986 "http://foo.example/DB/" (ueIriSafe ".." ++ "/ID=1") = "http://foo.example/ID=1" ∧
    resolve3986 "http://foo.example/DB/" (ueIriSafe "..") = "http://foo.example/" ∧
    resolve3986 "http://foo.example/DB/" (ueIriSafe ".") = "http://foo.example/DB/" := by
  decide

/-! ## Section 3: views -/

/-- Section 3: "The Direct Graph is a formula for creating an RDF graph from the rows of each
    table and view in a database schema".  A view enters the model as a `Table` with its
    columns and rows; SQL declares no primary, candidate or foreign keys on a view, so
    every row of a view gets a blank node. -/
def viewTable (name : TableName) (cols : List (ColumnName × Datatype)) (rows : Body) : Table :=
  { name := name, columns := cols, candKeys := [], pk := none, fks := [], rows := rows }

theorem view_rows_are_blank :
    tableGraph p0 [] (viewTable "V" [("x", .INT)] [[("x", v "1")]]) =
      [⟨.bnode (.pos "V" 0), rdfType, iriO "V"⟩, ⟨.bnode (.pos "V" 0), .rel "V#x", intO "1"⟩] := by
  decide

/-! ## Section 2.1 note: reference objects are row subjects -/

/-- Section 2.1: "Note that these reference row identifiers must coincide with the subject
    used for the triples generated from the referenced row."  For every database and every
    reference triple of any row, the object is the subject of a row type triple of the
    direct graph. -/
theorem reference_object_is_row_subject (P : Params) (db : Database) (t : Table) (k : Nat)
    (r : Row) (fk : ForeignKey) (x : Triple) (hx : x ∈ referenceTriples P db t k r fk) :
    ∃ y ∈ directGraph P db, y.p = rdfType ∧ y.s.toObject = x.o := by
  unfold referenceTriples at hx
  rw [List.mem_map] at hx
  obtain ⟨⟨t2, k2, r2⟩, hm, rfl⟩ := hx
  unfold dereference at hm
  cases hf : findTable db fk.refTable with
  | none => simp [hf] at hm
  | some t2' =>
    simp only [hf, List.mem_map] at hm
    obtain ⟨⟨k', r'⟩, hfil, heq⟩ := hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hmem : t2' ∈ db := List.mem_of_find?_eq_some hf
    have hidx : (k', r') ∈ idx t2'.rows := (List.mem_filter.mp hfil).1
    refine ⟨rowTypeTriple P t2' k' r', ?_, rfl, rfl⟩
    unfold directGraph tableGraph
    simp only [List.mem_flatMap]
    exact ⟨t2', hmem, (k', r'), hidx, rowTypeTriple_mem_rowGraph P db t2' k' r'⟩

/-! ## Review NRDB-DM15: two foreign keys on the same columns

  Section 2.1 (informative): "Each foreign key produces a triple with a predicate composed
  from the foreign key column names, the referenced table, and the referenced column names."
  Section 3 (normative), "Definition reference property IRI": table name, '#ref-', the
  foreign key's column names only.  The database of the review (`dm15.sql`): table C(K, A)
  with `FOREIGN KEY (A) REFERENCES T1(ID)` and `FOREIGN KEY (A) REFERENCES T2(ID)`. -/

def dm15T (n : String) : Table :=
  { name := n, columns := [("ID", .INT)], candKeys := [["ID"]], pk := some ["ID"], fks := [],
    rows := [[("ID", v "1")]] }

def dm15C : Table :=
  { name := "C", columns := [("K", .INT), ("A", .INT)], candKeys := [["K"]], pk := some ["K"],
    fks := [⟨["A"], "T1", ["ID"]⟩, ⟨["A"], "T2", ["ID"]⟩], rows := [[("K", v "7"), ("A", v "1")]] }

def dbDm15 : Database := [dm15T "T1", dm15T "T2", dm15C]

/-- Section 3 gives both foreign keys the predicate `C#ref-A` (the referenced table is not in
    it), so one predicate carries two objects; this is what r2rml-kit outputs (review
    NRDB-DM15).  The Section 2.1 prose would give two predicates. -/
theorem fk_same_columns_same_predicate :
    databaseWf p0 dbDm15 = true ∧
    referencePropertyIRI p0 dm15C (dm15C.fks[0]!) = referencePropertyIRI p0 dm15C (dm15C.fks[1]!) ∧
    tp (iriS "C/K=7") "C#ref-A" (iriO "T1/ID=1") ∈ directGraph p0 dbDm15 ∧
    tp (iriS "C/K=7") "C#ref-A" (iriO "T2/ID=1") ∈ directGraph p0 dbDm15 := by
  decide

/-! ## W3C RDB2RDF test suite, Direct Mapping cases (sample)

  Transcribed by hand from `create.sql` (input) and `directGraph.ttl` (expected graph) of
  https://dvcs.w3.org/hg/rdb2rdf-tests/ (fetched 11 Dec 2026).  The expected graphs are
  compared before resolution (the test files use `@base <http://example.com/base/>` and
  relative IRIs).  Blank nodes `_:a`, `_:b`, ... of a test are the blank nodes of the rows
  in insertion order (a bijection chosen by hand; graph equality is up to blank-node
  renaming).  SQL `integer`/`INT` is INT, `varchar(n)`/`VARCHAR(n)` is VARCHAR, `CHAR(n)` is
  CHAR, `FLOAT` is FLOAT; `UNIQUE (...)` is a candidate key.  Parameters `pFull`. -/

def dbl (s : String) : Object := .lit (.typed s (xsd "double"))
def bn (t : String) (k : Nat) : Subject := .bnode (.pos t k)
def bnO (t : String) (k : Nat) : Object := .bnode (.pos t k)

/-- D001-1table1column1row. -/
def dbD001 : Database :=
  [{ name := "Student", columns := [("Name", .VARCHAR)], candKeys := [], pk := none, fks := [],
     rows := [[("Name", v "Venus")]] }]

def expD001 : Graph := [tp (bn "Student" 0) "Student#Name" (strO "Venus"), ty (bn "Student" 0) "Student"]

theorem tc_D001 : sameGraph (directGraph pFull dbD001) expD001 = true := by decide

/-- D005-1table3columns3rows2duplicates: a FLOAT inserted as 30 is `"3.0E1"^^xsd:double`. -/
def dbD005 : Database :=
  [{ name := "IOUs", columns := [("fname", .VARCHAR), ("lname", .VARCHAR), ("amount", .FLOAT)],
     candKeys := [], pk := none, fks := [],
     rows := [[("fname", v "Bob"), ("lname", v "Smith"), ("amount", v "30")],
              [("fname", v "Sue"), ("lname", v "Jones"), ("amount", v "20")],
              [("fname", v "Bob"), ("lname", v "Smith"), ("amount", v "30")]] }]

def expD005 : Graph :=
  let row (k : Nat) (f l a : String) : Graph :=
    [ty (bn "IOUs" k) "IOUs", tp (bn "IOUs" k) "IOUs#fname" (strO f),
     tp (bn "IOUs" k) "IOUs#lname" (strO l), tp (bn "IOUs" k) "IOUs#amount" (dbl a)]
  row 0 "Bob" "Smith" "3.0E1" ++ row 1 "Sue" "Jones" "2.0E1" ++ row 2 "Bob" "Smith" "3.0E1"

theorem tc_D005 : sameGraph (directGraph pFull dbD005) expD005 = true ∧
    (directGraph pFull dbD005).length = 12 := by decide

/-- D009-2tables1primarykey1foreignkey. -/
def dbD009 : Database :=
  [{ name := "Sport", columns := [("ID", .INT), ("Name", .VARCHAR)], candKeys := [["ID"]],
     pk := some ["ID"], fks := [], rows := [[("ID", v "100"), ("Name", v "Tennis")]] },
   { name := "Student", columns := [("ID", .INT), ("Name", .VARCHAR), ("Sport", .INT)],
     candKeys := [["ID"]], pk := some ["ID"], fks := [⟨["Sport"], "Sport", ["ID"]⟩],
     rows := [[("ID", v "10"), ("Name", v "Venus Williams"), ("Sport", v "100")],
              [("ID", v "20"), ("Name", v "Demi Moore"), ("Sport", .null)]] }]

def expD009 : Graph :=
  let s10 := iriS "Student/ID=10"; let s20 := iriS "Student/ID=20"; let sp := iriS "Sport/ID=100"
  [ ty s10 "Student", tp s10 "Student#ID" (intO "10"), tp s10 "Student#Name" (strO "Venus Williams"),
    tp s10 "Student#Sport" (intO "100"), tp s10 "Student#ref-Sport" (iriO "Sport/ID=100"),
    ty s20 "Student", tp s20 "Student#ID" (intO "20"), tp s20 "Student#Name" (strO "Demi Moore"),
    tp sp "Sport#ID" (intO "100"), ty sp "Sport", tp sp "Sport#Name" (strO "Tennis") ]

theorem tc_D009 : databaseWf pFull dbD009 = true ∧ sameGraph (directGraph pFull dbD009) expD009 = true := by
  decide

/-- D017-I18NnoSpecialChars: non-ASCII identifiers are `ucschar`, so they are not
    percent-encoded. -/
def dbD017 : Database :=
  [{ name := "植物", columns := [("名", .VARCHAR), ("使用部", .VARCHAR), ("条件", .VARCHAR)],
     candKeys := [["名", "使用部"]], pk := some ["名", "使用部"], fks := [],
     rows := [[("名", v "しそ"), ("使用部", v "葉"), ("条件", v "新鮮な")]] },
   { name := "成分", columns := [("皿", .VARCHAR), ("植物名", .VARCHAR), ("使用部", .VARCHAR)],
     candKeys := [], pk := none, fks := [⟨["植物名", "使用部"], "植物", ["名", "使用部"]⟩],
     rows := [[("皿", v "しそのとまと"), ("植物名", v "しそ"), ("使用部", v "葉")]] }]

def expD017 : Graph :=
  let p := iriS "植物/名=しそ;使用部=葉"; let a := bn "成分" 0
  [ ty p "植物", tp p "植物#使用部" (strO "葉"), tp p "植物#名" (strO "しそ"), tp p "植物#条件" (strO "新鮮な"),
    ty a "成分", tp a "成分#使用部" (strO "葉"), tp a "成分#植物名" (strO "しそ"),
    tp a "成分#ref-植物名;使用部" (iriO "植物/名=しそ;使用部=葉"), tp a "成分#皿" (strO "しそのとまと") ]

theorem tc_D017 : sameGraph (directGraph pFull dbD017) expD017 = true := by decide

/-- D022-2tables1primarykey1foreignkeyReferencesNoPrimaryKey: the foreign key references a
    UNIQUE key of a table without primary key, columns in a different order. -/
def dbD022 : Database :=
  [{ name := "Target",
     columns := [("litattr1", .INT), ("key1attr1", .CHAR), ("key1attr2", .CHAR),
                 ("key2attr1", .CHAR), ("key2attr2", .CHAR)],
     candKeys := [["key1attr1", "key1attr2"], ["key2attr2", "key2attr1"]], pk := none, fks := [],
     rows := [[("litattr1", v "1010"), ("key1attr1", v "K1A1"), ("key1attr2", v "K1A2"),
               ("key2attr1", v "K2A1"), ("key2attr2", v "K2A2")]] },
   { name := "Source", columns := [("ID", .INT), ("attrA", .CHAR), ("attrB", .CHAR)],
     candKeys := [["ID"]], pk := some ["ID"],
     fks := [⟨["attrA", "attrB"], "Target", ["key2attr2", "key2attr1"]⟩],
     rows := [[("ID", v "1100"), ("attrA", v "K2A2"), ("attrB", v "K2A1")]] }]

def expD022 : Graph :=
  let a := bn "Target" 0; let s := iriS "Source/ID=1100"
  [ ty a "Target", tp a "Target#litattr1" (intO "1010"), tp a "Target#key1attr1" (strO "K1A1"),
    tp a "Target#key1attr2" (strO "K1A2"), tp a "Target#key2attr1" (strO "K2A1"),
    tp a "Target#key2attr2" (strO "K2A2"),
    ty s "Source", tp s "Source#ID" (intO "1100"), tp s "Source#attrA" (strO "K2A2"),
    tp s "Source#attrB" (strO "K2A1"), tp s "Source#ref-attrA;attrB" (bnO "Target" 0) ]

theorem tc_D022 : databaseWf pFull dbD022 = true ∧ sameGraph (directGraph pFull dbD022) expD022 = true := by
  decide

/-- D024-2tables2primarykeys1foreignkeyToARowWithSomeNulls. -/
def dbD024 : Database :=
  [{ name := "Target",
     columns := [("PK", .INT), ("key1attr1", .CHAR), ("key1attr2", .CHAR),
                 ("key2attr1", .CHAR), ("key2attr2", .CHAR)],
     candKeys := [["PK"], ["key1attr1", "key1attr2"], ["key2attr2", "key2attr1"]], pk := some ["PK"],
     fks := [],
     rows := [[("PK", v "1010"), ("key1attr1", v "K1A11"), ("key1attr2", v "K1A21"),
               ("key2attr1", v "K2A11"), ("key2attr2", v "K2A21")],
              [("PK", v "1011"), ("key1attr1", v "K1A12"), ("key1attr2", v "K1A22"),
               ("key2attr1", .null), ("key2attr2", v "K2A22")]] },
   { name := "Source", columns := [("ID", .INT), ("attrA", .CHAR), ("attrB", .CHAR)],
     candKeys := [["ID"]], pk := some ["ID"],
     fks := [⟨["attrA", "attrB"], "Target", ["key2attr2", "key2attr1"]⟩],
     rows := [[("ID", v "1100"), ("attrA", v "K2A21"), ("attrB", v "K2A11")],
              [("ID", v "1101"), ("attrA", v "K2A22"), ("attrB", .null)]] }]

def expD024 : Graph :=
  let t0 := iriS "Target/PK=1010"; let t1 := iriS "Target/PK=1011"
  let s0 := iriS "Source/ID=1100"; let s1 := iriS "Source/ID=1101"
  [ ty t0 "Target", tp t0 "Target#PK" (intO "1010"), tp t0 "Target#key1attr1" (strO "K1A11"),
    tp t0 "Target#key1attr2" (strO "K1A21"), tp t0 "Target#key2attr1" (strO "K2A11"),
    tp t0 "Target#key2attr2" (strO "K2A21"),
    ty t1 "Target", tp t1 "Target#PK" (intO "1011"), tp t1 "Target#key1attr1" (strO "K1A12"),
    tp t1 "Target#key1attr2" (strO "K1A22"), tp t1 "Target#key2attr2" (strO "K2A22"),
    ty s0 "Source", tp s0 "Source#ID" (intO "1100"), tp s0 "Source#attrA" (strO "K2A21"),
    tp s0 "Source#attrB" (strO "K2A11"), tp s0 "Source#ref-attrA;attrB" (iriO "Target/PK=1010"),
    ty s1 "Source", tp s1 "Source#ID" (intO "1101"), tp s1 "Source#attrA" (strO "K2A22") ]

theorem tc_D024 : databaseWf pFull dbD024 = true ∧ sameGraph (directGraph pFull dbD024) expD024 = true := by
  decide

/-- The rules of Appendix B agree with Section 3 on the test cases with duplicate rows and
    with a reference to a table without primary key. -/
theorem rules_agree_tc :
    sameGraph (renameGraph (bnodeToPos dbD005) (directGraphB pFull dbD005)) (directGraph pFull dbD005) = true ∧
    sameGraph (renameGraph (bnodeToPos dbD022) (directGraphB pFull dbD022)) (directGraph pFull dbD022) = true := by
  decide

/-! ## A.3 [33] IRI syntax -/

/-- The string of an IRI. -/
def Iri.text : Iri → String
  | .rel s => s
  | .abs s => s

/-- A.3 [33] "IRI ::= RDF URI-reference as restricted by SPARQL": the IRI syntax (RFC 3987 and
    the SPARQL restrictions, delegated) is the explicit argument `isIri`; every IRI of a triple
    (subject, predicate, object, datatype of a typed literal) satisfies it. -/
def TripleIrisOk (isIri : String → Bool) (t : Triple) : Prop :=
  (match t.s with
   | .iri i => isIri i.text = true
   | .bnode _ => True) ∧
  isIri t.p.text = true ∧
  (match t.o with
   | .iri i => isIri i.text = true
   | .bnode _ => True
   | .lit (.typed _ dt) => isIri dt.text = true
   | .lit (.plain _ _) => True)

/-- A graph all of whose IRIs satisfy the syntax `isIri`. -/
def GraphIrisOk (isIri : String → Bool) (g : Graph) : Prop := ∀ t ∈ g, TripleIrisOk isIri t

/-- A graph is well-formed for the syntax when it is iri-ok; the empty graph always is. -/
theorem graphIrisOk_nil (isIri : String → Bool) : GraphIrisOk isIri [] := by
  intro t ht; simp at ht

theorem graphIrisOk_cons (isIri : String → Bool) (t : Triple) (g : Graph) :
    GraphIrisOk isIri (t :: g) ↔ TripleIrisOk isIri t ∧ GraphIrisOk isIri g := by
  constructor
  · intro h; exact ⟨h t (by simp), fun u hu => h u (by simp [hu])⟩
  · rintro ⟨h1, h2⟩ u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h1
    · exact h2 u hu

end Owl2Verify.SemWeb.Full.DirectMapping
