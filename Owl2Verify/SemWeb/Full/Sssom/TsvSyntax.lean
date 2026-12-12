import Owl2Verify.SemWeb.Full.Sssom.Propagation
/-!
  Owl2Verify.SemWeb.Full.Sssom.TsvSyntax

  "The SSSOM/TSV serialisation format", the syntactic layer:

  * file structure: the metadata block (lines preceded by `#`, an equal number of spaces after
    `#` on every line), the mappings block, embedded and external metadata modes, encoding
    (no byte order mark), file name extension;
  * the quoting rules "adapted from RFC 4180" (`parseTsv`, `quoteCell`);
  * multi-valued slots: `|` separators, `\|` and `\\` escapes (`splitPipes`, `joinPipes`, with
    the round-trip theorem `splitPipes_joinPipes`);
  * the YAML 1.2 metadata block: YAML is a PARAMETER of the reader (`YamlParser`); this file
    gives the node type, the forbidden-feature check (simplified, token level) and a reference
    parser `refYaml` for the block-style subset that SSSOM files use (simplified: plain and
    double-quoted scalars, block mappings, block and flow sequences, nested by indentation).
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## Lines and the two blocks -/

/-- Split a text into lines at U+000A (a final empty line after a terminating line feed is
dropped). -/
def lines (t : List Char) : List (List Char) :=
  match (splitOn '\n' t).reverse with
  | [] :: rest => rest.reverse
  | l => l.reverse

/-- Line breaks: no U+000D (canonical writers "MUST use line breaks made of only the U+000A
character"). -/
def lfOnly (t : List Char) : Bool := !t.contains '\r'

/-- "They MUST NOT start with a byte order mark (U+FEFF)." -/
def noBom (t : List Char) : Bool := t.head? != some (Char.ofNat 0xFEFF)

/-- Split an embedded-mode file: "The metadata block ends with the first line that does not
begin with a # character, which marks the beginning of the mappings block." -/
def splitBlocks : List (List Char) → List (List Char) × List (List Char)
  | [] => ([], [])
  | l :: ls =>
    if l.head? == some '#' then
      let (m, r) := splitBlocks ls
      (l :: m, r)
    else ([], l :: ls)

/-- "the # character MAY be followed by one or several space characters (U+0020) before the
YAML content – if so, every line MUST have the same number of space characters." Reading (see
Observations): the number `k` of spaces is that of the first line (a top-level YAML key has no
indentation of its own); every line must begin with `#` and at least `k` spaces, further spaces
being YAML indentation. -/
def metaSpacingOk (mls : List (List Char)) : Bool :=
  match mls with
  | [] => true
  | l :: ls => let k := countSpaces (l.drop 1); ls.all fun x => countSpaces (x.drop 1) ≥ k

/-- Strip `#` and the common number of spaces. -/
def stripMeta (mls : List (List Char)) : List (List Char) :=
  match mls with
  | [] => []
  | l :: _ => let k := countSpaces (l.drop 1); mls.map fun x => (x.drop 1).drop k

/-- External mode: "lines MUST NOT start with a # character". -/
def externalMetaOk (mls : List (List Char)) : Bool := mls.all fun l => l.head? != some '#'

/-- "The RECOMMENDED filename extension for a SSSOM/TSV file is .sssom.tsv" (parsers "MUST
accept SSSOM/TSV files regardless of their extension": no reader below looks at names);
external metadata: "the same basename ... with a .sssom.yml extension". -/
def recommendedName (base : String) : String × String := (base ++ ".sssom.tsv", base ++ ".sssom.yml")

/-! ## Quoting (RFC 4180, adapted) -/

/-- Parser state machine over characters: fields separated by U+0009, records by U+000A; a
field that starts with `"` is quoted, `""` inside it is a `"`, and tabs and line breaks inside
it are data. Accumulators are reversed. -/
def tsvAux : List Char → Bool → List Char → List String → List (List String) → List (List String)
  | [], _, cur, row, rows =>
    if cur.isEmpty && row.isEmpty then rows.reverse
    else ((String.ofList cur.reverse :: row).reverse :: rows).reverse
  | '"' :: '"' :: r, true, cur, row, rows => tsvAux r true ('"' :: cur) row rows
  | '"' :: r, true, cur, row, rows => tsvAux r false cur row rows
  | c :: r, true, cur, row, rows => tsvAux r true (c :: cur) row rows
  | '\t' :: r, false, cur, row, rows => tsvAux r false [] (String.ofList cur.reverse :: row) rows
  | '\n' :: r, false, cur, row, rows =>
    tsvAux r false [] [] ((String.ofList cur.reverse :: row).reverse :: rows)
  | '"' :: r, false, [], row, rows => tsvAux r true [] row rows
  | c :: r, false, cur, row, rows => tsvAux r false (c :: cur) row rows

/-- "SSSOM/TSV parsers MUST strip any enclosing double quotes and escaping double quotes". -/
def parseTsv (t : List Char) : List (List String) := tsvAux t false [] [] []

/-- "Values containing line breaks, double quotes, or tabs (U+0009) MUST be enclosed in double
quotes." -/
def needsQuote (v : String) : Bool :=
  (toL v).any fun c => c == '\n' || c == '\r' || c == '"' || c == '\t'

/-- Escape `"` as `""`. -/
def dqEscape : List Char → List Char
  | [] => []
  | '"' :: r => '"' :: '"' :: dqEscape r
  | c :: r => c :: dqEscape r

/-- Write a cell, quoting "only when needed" (canonical rule). -/
def quoteCell (v : String) : String :=
  if needsQuote v then String.ofList ('"' :: dqEscape (toL v) ++ ['"']) else v

/-- Write rows (as characters; each row ends with U+000A). -/
def writeTsvL (rows : List (List String)) : List Char :=
  rows.flatMap fun r => joinWith '\t' (r.map fun c => toL (quoteCell c)) ++ ['\n']

/-- Write rows. -/
def writeTsv (rows : List (List String)) : String := String.ofList (writeTsvL rows)

/-! ## Multi-valued slots -/

/-- Escape one value: `|` as `\|`, `\` as `\\`. -/
def pipeEscape : List Char → List Char
  | [] => []
  | '|' :: r => '\\' :: '|' :: pipeEscape r
  | '\\' :: r => '\\' :: '\\' :: pipeEscape r
  | c :: r => c :: pipeEscape r

/-- "Multi-valued slots MUST be serialised as a list of values separated by | characters." -/
def joinPipes : List (List Char) → List Char
  | [] => []
  | [v] => pipeEscape v
  | v :: vs => pipeEscape v ++ '|' :: joinPipes vs

/-- Reader: "a \| sequence as a | character that is part of the current value"; "a \\ sequence
MUST be interpreted as a single \ character"; any other `\` is a normal character; sequences
are read in order. Accumulators reversed. -/
def splitAux : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | '\\' :: '|' :: r, cur, acc => splitAux r ('|' :: cur) acc
  | '\\' :: '\\' :: r, cur, acc => splitAux r ('\\' :: cur) acc
  | '|' :: r, cur, acc => splitAux r [] (cur.reverse :: acc)
  | c :: r, cur, acc => splitAux r (c :: cur) acc

theorem splitAux_nil (cur : List Char) (acc : List (List Char)) :
    splitAux [] cur acc = (cur.reverse :: acc).reverse := by
  rw [splitAux.eq_def]

theorem splitAux_escBar (r cur : List Char) (acc : List (List Char)) :
    splitAux ('\\' :: '|' :: r) cur acc = splitAux r ('|' :: cur) acc := by
  simp [splitAux]

theorem splitAux_escBs (r cur : List Char) (acc : List (List Char)) :
    splitAux ('\\' :: '\\' :: r) cur acc = splitAux r ('\\' :: cur) acc := by
  simp [splitAux]

theorem splitAux_bar (r cur : List Char) (acc : List (List Char)) :
    splitAux ('|' :: r) cur acc = splitAux r [] (cur.reverse :: acc) := by
  simp [splitAux]

theorem splitAux_plain (c : Char) (r cur : List Char) (acc : List (List Char))
    (h1 : c ≠ '|') (h2 : c ≠ '\\') : splitAux (c :: r) cur acc = splitAux r (c :: cur) acc := by
  rw [splitAux.eq_def]; split <;> simp_all

def splitPipes (l : List Char) : List (List Char) := splitAux l [] []

theorem splitAux_escape (v rest cur : List Char) (acc : List (List Char)) :
    splitAux (pipeEscape v ++ rest) cur acc = splitAux rest (v.reverse ++ cur) acc := by
  induction v generalizing cur with
  | nil => rfl
  | cons c r ih =>
    by_cases h1 : c = '|'
    · subst h1; simp only [pipeEscape, List.cons_append, splitAux_escBar, ih]; simp
    · by_cases h2 : c = '\\'
      · subst h2; simp only [pipeEscape, List.cons_append, splitAux_escBs, ih]; simp
      · have e : pipeEscape (c :: r) = c :: pipeEscape r := by
          simp [pipeEscape, h1, h2]
        rw [e, List.cons_append, splitAux_plain _ _ _ _ h1 h2, ih]; simp

theorem splitAux_join (vs : List (List Char)) (h : vs ≠ []) (acc : List (List Char)) :
    splitAux (joinPipes vs) [] acc = acc.reverse ++ vs := by
  induction vs generalizing acc with
  | nil => exact absurd rfl h
  | cons v vs ih =>
    cases vs with
    | nil =>
      have := splitAux_escape v [] [] acc
      simp only [List.append_nil] at this
      simp only [joinPipes]; rw [this, splitAux_nil]; simp
    | cons w ws =>
      simp only [joinPipes]
      rw [splitAux_escape]
      simp only [List.append_nil]
      rw [splitAux_bar, List.reverse_reverse, ih (by simp)]
      simp

/-- Reading back what was written gives the same values ("Multi-valued slots"). -/
theorem splitPipes_joinPipes (vs : List (List Char)) (h : vs ≠ []) :
    splitPipes (joinPipes vs) = vs := by
  simpa [splitPipes] using splitAux_join vs h []

/-- "a \\| MUST be read as an escaped \ character followed by a non-escaped | character". -/
example : splitPipes (toL "a\\\\|b") = [(toL "a\\"), (toL "b")] := by decide +kernel
/-- Any other `\` is a normal character. -/
example : splitPipes (toL "a\\b|c") = [(toL "a\\b"), (toL "c")] := by decide +kernel
example : splitPipes (toL "orcid:0000-0002-7356-1779|orcid:0000-0002-6601-2165") =
    [(toL "orcid:0000-0002-7356-1779"), (toL "orcid:0000-0002-6601-2165")] := by decide +kernel

/-! ## YAML -/

/-- A YAML node (the representation graph restricted to what SSSOM metadata needs). -/
inductive YNode
  | scalar (s : String)
  | seq (items : List YNode)
  | map (entries : List (String × YNode))
  deriving Repr, Inhabited

/-- A YAML 1.2 parser, a parameter of the reader: lines of the metadata block (after removal of
`#` and spaces) to a node, `none` on error. -/
abbrev YamlParser := List (List Char) → Option YNode

/-- Forbidden features (simplified, token level): YAML / TAG directives (a line starting with
`%`), node tags (`!`), node anchors (`&`) and alias nodes (`*`) at the start of a value. -/
def yamlForbidden (ls : List (List Char)) : Bool :=
  ls.any fun l =>
    l.head? == some '%' ||
    (let v := match splitFirst ':' l with
        | some (_, r) => dropSpaces r
        | none => dropSpaces (match dropSpaces l with | '-' :: r => r | r => r)
     match v.head? with
     | some '!' | some '&' | some '*' => true
     | _ => false)

/-- Read a double-quoted scalar body (`\"` and `\\` escapes), up to the closing quote. -/
def dqBody : List Char → List Char → Option (List Char)
  | [], _ => none
  | '\\' :: c :: r, acc => dqBody r (c :: acc)
  | '"' :: _, acc => some acc.reverse
  | c :: r, acc => dqBody r (c :: acc)

/-- A scalar: double-quoted, single-quoted (no escapes), or plain (trimmed). -/
def readScalar (v : List Char) : String :=
  match trim v with
  | '"' :: r => String.ofList ((dqBody r []).getD r)
  | '\'' :: r => String.ofList (r.take (r.length - 1))
  | w => String.ofList w

/-- A flow sequence `[a, b]` of scalars. -/
def readFlowSeq (v : List Char) : Option (List YNode) :=
  match trim v with
  | '[' :: r =>
    match r.reverse with
    | ']' :: body =>
      let b := trim body.reverse
      if b.isEmpty then some [] else some ((splitOn ',' b).map fun x => YNode.scalar (readScalar x))
    | _ => none
  | _ => none

/-- Indentation and content of a line. -/
def indentOf (l : List Char) : Nat × List Char := (countSpaces l, dropSpaces l)

mutual
/-- Block mapping at indentation `n`: entries `key: value`. Fuel bounds the recursion (the
number of lines suffices). Returns the entries and the remaining lines. -/
def yMap : Nat → Nat → List (List Char) → List (String × YNode) × List (List Char)
  | 0, _, ls => ([], ls)
  | _ + 1, _, [] => ([], [])
  | fuel + 1, n, l :: ls =>
    let (i, c) := indentOf l
    if i != n || c.head? == some '-' then ([], l :: ls)
    else match splitFirst ':' c with
      | none => ([], l :: ls)
      | some (k, v) =>
        let key := readScalar k
        let (node, rest) :=
          if (trim v).isEmpty then
            match ls with
            | l2 :: _ =>
              let (i2, c2) := indentOf l2
              if c2.head? == some '-' && i2 ≥ n then
                let (items, rest) := ySeq fuel i2 ls
                (YNode.seq items, rest)
              else if i2 > n then
                let (es, rest) := yMap fuel i2 ls
                (YNode.map es, rest)
              else (YNode.scalar "", ls)
            | [] => (YNode.scalar "", [])
          else match readFlowSeq v with
            | some items => (YNode.seq items, ls)
            | none => (YNode.scalar (readScalar v), ls)
        let (more, rest2) := yMap fuel n rest
        ((key, node) :: more, rest2)
/-- Block sequence at indentation `n`: items `- value`; an item `- key: value` starts a mapping
whose further keys are indented to the column after `- `. -/
def ySeq : Nat → Nat → List (List Char) → List YNode × List (List Char)
  | 0, _, ls => ([], ls)
  | _ + 1, _, [] => ([], [])
  | fuel + 1, n, l :: ls =>
    let (i, c) := indentOf l
    match c with
    | '-' :: r =>
      if i != n then ([], l :: ls)
      else
        let body := dropSpaces r
        let col := n + 1 + countSpaces r
        let (node, rest) :=
          match splitFirst ':' body with
          | some (k, v) =>
            if (body.head? == some '"') then (YNode.scalar (readScalar body), ls)
            else
              let (more, rest) := yMap fuel col ls
              (YNode.map ((readScalar k, YNode.scalar (readScalar v)) :: more), rest)
          | none => (YNode.scalar (readScalar body), ls)
        let (items, rest2) := ySeq fuel n rest
        (node :: items, rest2)
    | _ => ([], l :: ls)
end

/-- Reference parser for the block-style subset (simplified, see the module comment): a
top-level block mapping that must consume every line. -/
def refYaml : YamlParser := fun ls =>
  let ls' := ls.filter fun l => !(trim l).isEmpty
  let (es, rest) := yMap (ls'.length + 1) 0 ls'
  if rest.isEmpty then some (YNode.map es) else none

end Owl2Verify.SemWeb.Full.Sssom
