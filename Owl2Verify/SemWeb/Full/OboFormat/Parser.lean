import Owl2Verify.SemWeb.Full.OboFormat.Syntax

/-!
# OBO Flat File Format 1.4: a total deterministic parser to the abstract syntax (§2-§3)

The parser follows the repaired reading of the grammar (`Gram.oboDoc .repaired`) line by line.
Where the grammar is ambiguous it makes one choice, listed here (Observations 13-15):

* identifiers are read maximally (the longest run of `NonWsChar`);
* a qualifier name ends at its first `=` (the grammar also allows `=` inside a `Rel-ID`);
* the value of a `<T>-TVP` clause in a frame ends at the first position from which the rest of
  the line is an `EOL` (§2.4: "the entire line after the tag and before any qualifier block");
  so trailing white space is not part of the value and an unescaped `!` starts a comment;
* header clauses have no `EOL` in §3.2 (except `property_value`): the value of a header
  `<T>-TVP` is the whole rest of the line (trailing white space dropped), `!` included;
* `intersection_of` in a Term frame is read as `Class-ID` when the rest of the line is an
  `EOL`, else as `Relation-ID ws Class-ID`.

Every successful parse is of a text the repaired grammar accepts; this is checked on the
examples (`Examples.lean`), not proved in general (see "Stated claims not proved").
All functions are total: they recurse structurally on the input text or the list of lines.
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

open Gram (LexParams defaultLex)

/-! ## Tokens -/

/-- Read an identifier: the longest run of `NonWsChar` (§2.2.2), as source text. -/
def idTok : Text → Text × Text
  | [] => ([], [])
  | c :: r =>
    if c == cBackslash then
      match r with
      | d :: r' => if escapable d then let p := idTok r'; (c :: d :: p.1, p.2) else ([], c :: r)
      | [] => ([], [c])
    else if isWhiteSpaceChar c || isNewlineChar c then ([], c :: r)
    else let p := idTok r; (c :: p.1, p.2)

/-- Read an `ID` up to (not including) the first plain occurrence of one of `stops`. -/
def idTokUntil (stops : List Nat) : Text → Text × Text
  | [] => ([], [])
  | c :: r =>
    if c == cBackslash then
      match r with
      | d :: r' =>
        if escapable d then let p := idTokUntil stops r'; (c :: d :: p.1, p.2) else ([], c :: r)
      | [] => ([], [c])
    else if isWhiteSpaceChar c || isNewlineChar c || stops.contains c then ([], c :: r)
    else let p := idTokUntil stops r; (c :: p.1, p.2)

/-- `ws`: at least one white space character. -/
def wsReq (s : Text) : Option Text :=
  match s with
  | c :: _ => if isWhiteSpaceChar c then some (dropWs s) else none
  | [] => none

/-- The body of a `QuotedString` after its opening quote: `OBOChar`s up to the closing quote. -/
def qBody : Text → Option (List OC × Text)
  | [] => none
  | c :: r =>
    if c == cQuote then some ([], r)
    else if c == cBackslash then
      match r with
      | d :: r' => if escapable d then (qBody r').map fun p => (.esc d :: p.1, p.2) else none
      | [] => none
    else if isNewlineChar c then none
    else (qBody r).map fun p => (.plain c :: p.1, p.2)

/-- §2.4 `QuotedString`: returns the decoded content. -/
def qstr (s : Text) : Option (Text × Text) :=
  match s with
  | c :: r => if c == cQuote then (qBody r).map fun p => (ocsDecode p.1, p.2) else none
  | [] => none

/-! ## §2.3 Qualifier blocks and EOL -/

/-- Qualifiers after `{` (fuel: the length of the text). -/
def qualsAux : Nat → Text → Option (List Qualifier × Text)
  | 0, _ => none
  | n + 1, s =>
    let (name, r) := idTokUntil [cEq] s
    match r with
    | c :: r1 =>
      if c != cEq then none
      else match qstr r1 with
        | none => none
        | some (v, r2) =>
          match r2 with
          | d :: r3 =>
            if d == cRBrace then some ([⟨name, v⟩], r3)
            else if d == cComma then
              match wsReq r3 with
              | some r4 => (qualsAux n r4).map fun p => (⟨name, v⟩ :: p.1, p.2)
              | none => none
            else none
          | [] => none
    | [] => none

/-- §2.3 `QualifierBlock ::= '{' QualifierList '}'`. -/
def qualBlock (s : Text) : Option (List Qualifier × Text) :=
  match s with
  | c :: r => if c == cLBrace then qualsAux (r.length + 1) r else none
  | [] => none

/-- §2.3 `EOL` without its final `NewLineChar` (lines are split before parsing): white space,
an optional qualifier block, white space, an optional hidden comment, white space, end. -/
def eolP (s : Text) : Option (List Qualifier) :=
  let s1 := dropWs s
  let (qs, s2) :=
    match qualBlock s1 with
    | some (qs, r) => (qs, dropWs r)
    | none => ([], s1)
  match s2 with
  | [] => some qs
  | c :: _ => if c == cBang then some qs else none

/-- Split an `UnquotedString` value from its `EOL`: the value ends at the first `OBOChar`
boundary from which the rest of the line is an `EOL` (fuel: line length). -/
def splitUnquotedAux : Nat → List OC → Text → Option (List OC × List Qualifier)
  | 0, _, _ => none
  | n + 1, acc, s =>
    match eolP s with
    | some qs => some (acc.reverse, qs)
    | none =>
      match lexOC s with
      | some (o, r) => splitUnquotedAux n (o :: acc) r
      | none => none

/-- Value and qualifiers of a `<T>-TVP` clause in a frame. -/
def splitUnquoted (s : Text) : Option (Text × List Qualifier) :=
  (splitUnquotedAux (s.length + 1) [] s).map fun p => (ocsDecode p.1, p.2)

/-! ## §2.6 Xref lists -/

/-- `XrefChar { XrefChar }`: the identifier of an `XrefListItem`. -/
def xrefItemId (s : Text) : Text × Text := idTokUntil [cComma, cRBrack] s

/-- Items of an `XrefList` after `[` (fuel: text length). -/
def xrefItems : Nat → Text → Option (List Xref × Text)
  | 0, _ => none
  | n + 1, s =>
    let (i, r) := xrefItemId s
    if i.isEmpty then none
    else
      let (desc, r1) :=
        match wsReq r with
        | some r' => match qstr r' with
          | some (d, r'') => (some d, r'')
          | none => (none, r)
        | none => (none, r)
      match r1 with
      | c :: r2 =>
        if c == cComma then
          match wsReq r2 with
          | some r3 => (xrefItems n r3).map fun p => (⟨i, desc⟩ :: p.1, p.2)
          | none => none
        else
          match dropWs r1 with
          | d :: r3 => if d == cRBrack then some ([⟨i, desc⟩], r3) else none
          | [] => none
      | [] => none

/-- §2.6 `XrefList ::= '[' [ XrefListItem { ',' ws XrefListItem } ] [ ws ] ']'`. -/
def xrefList (s : Text) : Option (List Xref × Text) :=
  match s with
  | c :: r =>
    if c != cLBrack then none
    else match dropWs r with
      | d :: r' => if d == cRBrack then some ([], r') else xrefItems (r.length + 1) r
      | [] => none
  | [] => none

/-! ## Clause values (§3.3-§3.5) -/

/-- §3.5 `SynonymScope`. -/
def scopes : List Text := [obo! "EXACT", obo! "BROAD", obo! "NARROW", obo! "RELATED"]

/-- Read a synonym scope keyword. -/
def scopeP (s : Text) : Option (Text × Text) :=
  (scopes.find? fun k => isPrefix k s).map fun k => (k, s.drop k.length)

/-- Parse the value of a frame clause of the given shape, with its `EOL`. -/
def parseValue (P : LexParams) (sh : Shape) (s : Text) : Option (List Value × List Qualifier) :=
  match sh with
  | .tvp => (splitUnquoted s).map fun p => ([.str p.1], p.2)
  | .bt =>
    if isPrefix (obo! "true") s then (eolP (s.drop 4)).map fun q => ([.bool true], q)
    else if isPrefix (obo! "false") s then (eolP (s.drop 5)).map fun q => ([.bool false], q)
    else none
  | .id => let (i, r) := idTok s; (eolP r).map fun q => ([.id i], q)
  | .idOrIdId =>
    let (i, r) := idTok s
    match eolP r with
    | some q => some ([.id i], q)
    | none => (wsReq r).bind fun r1 =>
        let (j, r2) := idTok r1; (eolP r2).map fun q => ([.id i, .id j], q)
  | .idId =>
    let (i, r) := idTok s
    (wsReq r).bind fun r1 => let (j, r2) := idTok r1; (eolP r2).map fun q => ([.id i, .id j], q)
  | .strXrefs =>
    (qstr s).bind fun (t, r) => (wsReq r).bind fun r1 =>
      (xrefList r1).bind fun (xs, r2) => (eolP r2).map fun q => ([.str t, .xrefs xs], q)
  | .synonym =>
    (qstr s).bind fun (t, r) => (wsReq r).bind fun r1 =>
      (scopeP r1).bind fun (sc, r2) => (wsReq r2).bind fun r3 =>
        match r3 with
        | c :: _ =>
          if c == cLBrack then
            (xrefList r3).bind fun (xs, r4) =>
              (eolP r4).map fun q => ([.str t, .str sc, .xrefs xs], q)
          else
            let (ty, r4) := idTok r3
            (wsReq r4).bind fun r5 => (xrefList r5).bind fun (xs, r6) =>
              (eolP r6).map fun q => ([.str t, .str sc, .id ty, .xrefs xs], q)
        | [] => none
  | .xref =>
    let (i, r) := idTok s
    match (wsReq r).bind qstr with
    | some (d, r1) =>
      match eolP r1 with
      | some q => some ([.xrefs [⟨i, some d⟩]], q)
      | none => (eolP r).map fun q => ([.xrefs [⟨i, none⟩]], q)
    | none => (eolP r).map fun q => ([.xrefs [⟨i, none⟩]], q)
  | .propVal =>
    let (rel, r) := idTok s
    (wsReq r).bind fun r1 =>
      match qstr r1 with
      | some (v, r2) =>
        (wsReq r2).bind fun r3 => let (dt, r4) := idTok r3
          (eolP r4).map fun q => ([.id rel, .str v, .id dt], q)
      | none => let (v, r2) := idTok r1; (eolP r2).map fun q => ([.id rel, .id v], q)
  | .isoDate =>
    let (d, r) := idTok s
    if P.isoDateTime d then (eolP r).map fun q => ([.str d], q) else none

/-- Find the tag of a line among the tags of a table: the line starts with `tag ':'`. -/
def findTag (tbl : List (Text × Shape)) (line : Text) : Option (Text × Shape × Text) :=
  (tbl.find? fun p => isPrefix (p.1 ++ [cColon]) line).map fun p =>
    (p.1, p.2, dropWs (line.drop (p.1.length + 1)))

/-- Parse one clause line of a frame of the given type (`<tag>-Tag value EOL`). -/
def parseFrameClause (P : LexParams) (k : FrameKind) (line : Text) : Option Clause :=
  (findTag k.tags line).bind fun (tag, sh, rest) =>
    (parseValue P sh rest).map fun (vs, qs) => ⟨tag, vs, qs⟩

/-- Parse the `id-Tag ID EOL` line of a frame. -/
def parseIdLine (line : Text) : Option Text :=
  (dropPrefix? (obo! "id:") line).bind fun r =>
    let (i, r1) := idTok (dropWs r); (eolP r1).map fun _ => i

/-! ## §3.2 Header clauses -/

/-- `IDPrefix` (read as `Any-IDPrefix`). -/
def prefixTok (s : Text) : Text × Text := idTokUntil [cColon] s

/-- Only white space remains. -/
def endWs (s : Text) : Bool := allWs s

/-- `DD:MM:YYYY ws hh:mm`. -/
def isHeaderDate (t : Text) : Bool :=
  match splitAt1 32 t with
  | some (d, h) =>
    (match splitOn cColon d with
     | [a, b, c] => Gram.digitsN 2 a && Gram.digitsN 2 b && Gram.digitsN 4 c
     | _ => false) &&
    (match splitOn cColon (dropWs h) with
     | [a, b] => Gram.digitsN 2 a && Gram.digitsN 2 b
     | _ => false)
  | none => false

/-- Parse a header clause line (§3.2), repaired reading. -/
def parseHeaderClause (P : LexParams) (line : Text) : Option Clause :=
  let tvp (t : Text) : Option Clause :=
    (dropPrefix? (t ++ [cColon]) line).bind fun r =>
      let v := trimRight (dropWs r)
      (lexAll v).map fun ocs => ⟨t, [.str (ocsDecode ocs)], []⟩
  let after (t : Text) : Option Text := (dropPrefix? (t ++ [cColon]) line).map dropWs
  let tag := (splitAt1 cColon line).map (·.1)
  match tag with
  | none => none
  | some tg =>
    if tg == obo! "format-version" || tg == obo! "data-version" || tg == obo! "saved-by" ||
        tg == obo! "auto-generated-by" || tg == obo! "remark" || tg == obo! "ontology" ||
        tg == obo! "owl-axioms" then tvp tg
    else if tg == obo! "date" then
      (after tg).bind fun r => let v := trimRight r
        if isHeaderDate v then some ⟨tg, [.str v], []⟩ else none
    else if tg == obo! "import" then
      (after tg).bind fun r => let (v, r1) := idTok r
        if (P.iri v || P.filepath v) && endWs r1 then some ⟨tg, [.str v], []⟩ else none
    else if tg == obo! "subsetdef" then
      (after tg).bind fun r => let (i, r1) := idTok r
        (wsReq r1).bind fun r2 => (qstr r2).bind fun (d, r3) =>
          if endWs r3 then some ⟨tg, [.id i, .str d], []⟩ else none
    else if tg == obo! "synonymtypedef" then
      (after tg).bind fun r => let (i, r1) := idTok r
        if isPrefix [cLBrack] i then none else
        (wsReq r1).bind fun r2 => (qstr r2).bind fun (d, r3) =>
          if endWs r3 then some ⟨tg, [.id i, .str d], []⟩
          else (wsReq r3).bind fun r4 => (scopeP r4).bind fun (sc, r5) =>
            if endWs r5 then some ⟨tg, [.id i, .str d, .str sc], []⟩ else none
    else if tg == obo! "default-namespace" then
      (after tg).bind fun r => let (i, r1) := idTok r
        if endWs r1 then some ⟨tg, [.id i], []⟩ else none
    else if tg == obo! "idspace" then
      (after tg).bind fun r => let (p, r1) := prefixTok r
        (wsReq r1).bind fun r2 => let (u, r3) := idTok r2
          if !P.iri u then none
          else if endWs r3 then some ⟨tg, [.id p, .str u], []⟩
          else (wsReq r3).bind qstr |>.bind fun (d, r4) =>
            if endWs r4 then some ⟨tg, [.id p, .str u, .str d], []⟩ else none
    else if tg == obo! "treat-xrefs-as-equivalent" || tg == obo! "treat-xrefs-as-is_a" ||
        tg == obo! "treat-xrefs-as-has-subclass" then
      (after tg).bind fun r => let (p, r1) := prefixTok r
        if endWs r1 then some ⟨tg, [.id p], []⟩ else none
    else if tg == obo! "treat-xrefs-as-genus-differentia" ||
        tg == obo! "treat-xrefs-as-reverse-genus-differentia" then
      (after tg).bind fun r => let (p, r1) := prefixTok r
        (wsReq r1).bind fun r2 => let (rel, r3) := idTok r2
          (wsReq r3).bind fun r4 => let (c, r5) := idTok r4
            if endWs r5 then some ⟨tg, [.id p, .id rel, .id c], []⟩ else none
    else if tg == obo! "treat-xrefs-as-relationship" then
      (after tg).bind fun r => let (p, r1) := prefixTok r
        (wsReq r1).bind fun r2 => let (rel, r3) := idTok r2
          if endWs r3 then some ⟨tg, [.id p, .id rel], []⟩ else none
    else if tg == obo! "property_value" then
      (after tg).bind fun r => (parseValue P .propVal r).map fun (vs, qs) => ⟨tg, vs, qs⟩
    else
      -- `UnreservedToken ':' [ ws ] UnquotedString`
      if tg.isEmpty || !tg.all (fun c => !isWhiteSpaceChar c) || tg.contains cBackslash then none
      else tvp tg

/-! ## Documents (§3.1) -/

/-- Split a text into lines at every `NewlineChar` (a CR LF pair gives an empty line between,
as in the grammar, where each of CR and LF is a `NewlineChar`).  The last segment is the text
after the last new line (empty if the text ends with a new line). -/
def splitLines : Text → List Text
  | [] => [[]]
  | c :: r =>
    if isNewlineChar c then [] :: splitLines r
    else match splitLines r with
      | [] => [[c]]
      | l :: ls => (c :: l) :: ls

/-- Is the line a frame opener `'[Term]' nl` etc. (keyword, then optional white space)? -/
def openerKind (line : Text) : Option FrameKind :=
  [FrameKind.term, .typedef, .instance].find? fun k =>
    match dropPrefix? k.keyword line with
    | some r => allWs r
    | none => false

/-- A line together with whether a `NewlineChar` follows it. -/
abbrev Line := Text × Bool

/-- Lines with termination flags; a final empty segment (text ending in a new line) is dropped. -/
def toLines (t : Text) : List Line :=
  let segs := splitLines t
  let n := segs.length
  let ls := (segs.zip (List.range n)).map fun (s, i) => (s, i + 1 < n)
  match ls.getLast? with
  | some (s, false) => if s.isEmpty then ls.dropLast else ls
  | _ => ls

/-- The clauses of a frame body: terminated, non-blank lines up to the next blank line, opener
or end.  Returns the clauses and the remaining lines. -/
def frameBody (P : LexParams) (k : FrameKind) : List Line → Option (List Clause × List Line)
  | [] => some ([], [])
  | (l, term) :: rest =>
    if allWs l || (openerKind l).isSome then some ([], (l, term) :: rest)
    else if !term then none
    else (parseFrameClause P k l).bind fun c =>
      (frameBody P k rest).map fun p => (c :: p.1, p.2)

/-- Count and drop blank lines; `none` if a blank line is not terminated (`nl` needs a
`NewLineChar`). -/
def blankRun : List Line → Option (Nat × List Line)
  | [] => some (0, [])
  | (l, term) :: rest =>
    if allWs l then
      if !term then none else (blankRun rest).map fun p => (p.1 + 1, p.2)
    else some (0, (l, term) :: rest)

/-- Frames (§3.3-§3.5) and the trailing `nl*`.  `afterHeader` records whether the blank lines
before the next frame were absorbed by the header's `nl*` (fuel: number of lines). -/
def framesAux (P : LexParams) : Nat → Bool → List Line → Option (List Frame)
  | 0, _, _ => none
  | n + 1, afterHeader, ls =>
    match blankRun ls with
    | none => none
    | some (b, []) => let _ := b; some []
    | some (b, (l, term) :: rest) =>
      match openerKind l with
      | none => none
      | some k =>
        -- `term-frame ::= nl* '[Term]' ...`, `typedef-frame ::= [ nl ] '[Typedef]' ...`
        if !afterHeader && k != .term && b > 1 then none
        else if !term then none
        else match rest with
          | (idl, true) :: rest' =>
            (parseIdLine idl).bind fun i =>
              (frameBody P k rest').bind fun (cs, rest'') =>
                (framesAux P n false rest'').map fun fs => ⟨k, i, cs⟩ :: fs
          | _ => none

/-- The header frame `{ header-clause nl* }` and the rest of the lines.  `seen`: a header
clause has been read. -/
def headerAux (P : LexParams) : Bool → List Line → Option (List Clause × List Line × Bool)
  | seen, [] => some ([], [], seen)
  | seen, (l, term) :: rest =>
    if (openerKind l).isSome then some ([], (l, term) :: rest, seen)
    else if allWs l then
      if !seen then some ([], (l, term) :: rest, seen)
      else if !term then none
      else headerAux P seen rest
    else (parseHeaderClause P l).bind fun c =>
      if !term && !rest.isEmpty then none
      else (headerAux P true rest).map fun (cs, r, s) => (c :: cs, r, s)

/-- Parse an OBO document (§3.1 `OBO-Doc := header-frame { entity-frame } nl*`). -/
def parseDoc (P : LexParams) (t : Text) : Option Doc :=
  let ls := toLines t
  (headerAux P false ls).bind fun (hs, rest, seen) =>
    (framesAux P (rest.length + 1) seen rest).map fun fs => ⟨hs, fs⟩

/-- Parse with the default parameters. -/
def parse (t : Text) : Option Doc := parseDoc defaultLex t

/-! ## Checks on single clauses -/

/-- Values of single clauses: §5.2.2 example clause; a guide `def` with a two-item xref list
having descriptions; a guide synonym with a type; a typed `property_value`. -/
example :
    parseFrameClause defaultLex .term
        (obo! "relationship: has_part GO:0005634 {gci_relation=\"part_of\", gci_filler=\"NCBITaxon:7955\"} ! nucleus") =
      some ⟨obo! "relationship", [.id (obo! "has_part"), .id (obo! "GO:0005634")],
        [⟨obo! "gci_relation", obo! "part_of"⟩, ⟨obo! "gci_filler", obo! "NCBITaxon:7955"⟩]⟩ ∧
    parseFrameClause defaultLex .term
        (obo! "def: \"The breakdown.\" [UM-BBD:pathway \"\", http://umbbd.ahc.umn.edu/cam/cam_map.html \"\"]") =
      some ⟨obo! "def", [.str (obo! "The breakdown."),
        .xrefs [⟨obo! "UM-BBD:pathway", some []⟩, ⟨obo! "http://umbbd.ahc.umn.edu/cam/cam_map.html", some []⟩]], []⟩ ∧
    parseFrameClause defaultLex .term
        (obo! "synonym: \"The other white meat\" EXACT MARKETING_SLOGAN [MEAT:00324, BACONBASE:03021]") =
      some ⟨obo! "synonym", [.str (obo! "The other white meat"), .str (obo! "EXACT"),
        .id (obo! "MARKETING_SLOGAN"), .xrefs [⟨obo! "MEAT:00324", none⟩, ⟨obo! "BACONBASE:03021", none⟩]], []⟩ ∧
    parseFrameClause defaultLex .instance (obo! "property_value: shoe_size \"8\" xsd:positiveInteger") =
      some ⟨obo! "property_value", [.id (obo! "shoe_size"), .str (obo! "8"), .id (obo! "xsd:positiveInteger")], []⟩ ∧
    parseFrameClause defaultLex .term (obo! "name: G2 phase ! a comment") =
      some ⟨obo! "name", [.str (obo! "G2 phase")], []⟩ ∧
    parseFrameClause defaultLex .term (obo! "name: a \\! b\\nc") =
      some ⟨obo! "name", [.str (obo! "a ! b\nc")], []⟩ := by decide +kernel

end Owl2Verify.SemWeb.Full.OboFormat
