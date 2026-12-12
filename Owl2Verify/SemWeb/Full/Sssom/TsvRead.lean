import Owl2Verify.SemWeb.Full.Sssom.TsvSyntax
/-!
  Owl2Verify.SemWeb.Full.Sssom.TsvRead

  "The SSSOM/TSV serialisation format", from text to the model and back:

  * typed reading of YAML values and TSV cells (`atomOfText`, `cellAtoms`);
  * the metadata block as a `MappingSet` (`metaFromYaml`), including multi-valued slots with a
    single scalar value ("SSSOM/TSV parsers SHOULD accept it"), the `curie_map`, and the
    validation of extension definitions ("Support for defined extensions");
  * non-standard slots (discarded unless defined; undefined extensions as an option);
  * compatibility with pre-1.0 files (`match_type`, `match_term_type`,
    `semantic_similarity_*`);
  * the readers for the embedded and the external metadata modes, and the identifier rules;
  * the canonical SSSOM/TSV writer (`writeCanonical`).
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-- `mapM` for `Option`, written structurally. -/
def optMap {α β} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match f x, optMap f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-! ## Typed values -/

/-- Read one value of a range from its text. -/
def atomOfText (r : Range) (t : String) : Option Atom :=
  match r with
  | .string | .ncname => some (.str t)
  | .entityReference | .uriorcurie => some (.ref t)
  | .nonRelativeURI | .uri => some (.uri t)
  | .double => (parseDec (toL t)).map .num
  | .date => (parseDate (toL t)).map .date
  | .boolean => if t == "true" then some (.bool true) else if t == "false" then some (.bool false) else none
  | .enum _ => some (.enum t)
  | .cls _ => none

/-- A TSV cell of a slot: empty means no value; multi-valued slots are split at `|`. -/
def cellAtoms (s : Slot) (cell : String) : Option (List Atom) :=
  if cell.isEmpty then some []
  else if s.multivalued then optMap (fun v => atomOfText s.range (String.ofList v)) (splitPipes (toL cell))
  else (atomOfText s.range cell).map ([·])

/-- Read an extension value according to the (expanded) type hint; the default is a string. -/
def extAtom (hint : String) (t : String) : Atom :=
  if hint == "http://www.w3.org/2001/XMLSchema#integer" then
    match (toL t) with
    | '-' :: ds => ((parseNat ds).map (fun n => Atom.int (-(n : Int)))).getD (.str t)
    | ds => ((parseNat ds).map (fun n => Atom.int n)).getD (.str t)
  else if hint == "http://www.w3.org/2001/XMLSchema#double" || hint == "http://www.w3.org/2001/XMLSchema#float" then
    ((parseDec (toL t)).map Atom.num).getD (.str t)
  else if hint == "http://www.w3.org/2001/XMLSchema#boolean" then
    if t == "true" then .bool true else if t == "false" then .bool false else .str t
  else if hint == "http://www.w3.org/2001/XMLSchema#date" then
    ((parseDate (toL t)).map Atom.date).getD (.str t)
  else if hint == "http://www.w3.org/2001/XMLSchema#dateTime" then .dateTime t
  else if hint == "https://w3id.org/linkml/Uriorcurie" then .ref t
  else if hint == "http://www.w3.org/2001/XMLSchema#anyURI" then .uri t
  else .str t

/-! ## YAML to the metadata of a set -/

/-- Values of a multi-valued slot: a sequence of scalars, or a single scalar. -/
def yScalars : YNode → List String
  | .scalar s => [s]
  | .seq items => items.filterMap fun i => match i with | .scalar s => some s | _ => none
  | .map _ => []

/-- The scalar of a node. -/
def yScalar : YNode → Option String
  | .scalar s => some s
  | _ => none

/-- The `curie_map` dictionary. -/
def readCurieMap : YNode → PrefixMap
  | .map es => es.filterMap fun (k, v) => (yScalar v).map (k, ·)
  | _ => []

/-- One extension definition as read. -/
def readExtDef : YNode → ExtDef
  | .map es =>
    { slotName := (es.find? (·.1 == "slot_name")).bind (yScalar ·.2)
      property := (es.find? (·.1 == "property")).bind (yScalar ·.2)
      typeHint := (es.find? (·.1 == "type_hint")).bind (yScalar ·.2)
      extra := (es.map Prod.fst).filter fun k => !(k == "slot_name" || k == "property" || k == "type_hint") }
  | _ => { extra := ["(not a mapping)"] }

/-- "A SSSOM/TSV reader MUST check the validity of the extension definitions": definitions with
no `slot_name` or a non-NCName one, with unexpected keys, or whose `property` / `type_hint` is
not a CURIE resolvable with the `curie_map`, "MUST be ignored". -/
def validExtDefs (cm : PrefixMap) (ds : List ExtDef) : List ExtDef :=
  ds.filter fun d =>
    (match d.slotName with | some n => isNCName n | none => false) && d.extra.isEmpty &&
    (match d.property with | some p => curieResolvable cm p | none => true) &&
    (match d.typeHint with | some t => curieResolvable cm t | none => true)

/-- Reader options. -/
structure ReadOpts where
  /-- the implementation supports defined extension slots -/
  definedExt : Bool := true
  /-- the implementation supports undefined extension slots (MAY) -/
  undefinedExt : Bool := false
  /-- the implementation accepts pre-1.0 files (MAY) -/
  legacy : Bool := false

/-- What to do with a non-standard key: the definition that governs it, or none (discard). -/
def extDefOf (o : ReadOpts) (ds : List ExtDef) (k : String) : Option ExtDef :=
  if !o.definedExt then none
  else match ds.find? (fun d => d.slotName == some k) with
    | some d => some d
    | none => if o.undefinedExt then some (implicitDef k) else none

/-- The metadata block as a mapping set without mappings. Unknown top-level keys are extension
slots when defined, otherwise "MUST be discarded". -/
def metaFromYaml (o : ReadOpts) (y : YNode) : Option MappingSet :=
  match y with
  | .map es =>
    let cm := ((es.find? (·.1 == "curie_map")).map (readCurieMap ·.2)).getD []
    let dsRaw := ((es.find? (·.1 == "extension_definitions")).map
      (fun e => match e.2 with | .seq items => items.map readExtDef | _ => [])).getD []
    let ds := if o.definedExt then validExtDefs cm dsRaw else []
    let std := es.filterMap fun (k, v) => match Slot.ofName k with
      | some s => if mappingSetSlots.contains s && !(match s.range with | .cls _ => true | _ => false)
          then some (s, v) else none
      | none => none
    let ext := es.filterMap fun (k, v) =>
      if (Slot.ofName k).isSome then none
      else match extDefOf o ds k, yScalar v with
        | some d, some t => some (k, extAtom (extTypeHint cm d) t)
        | _, _ => none
    match optMap (fun (s, v) =>
        let texts := if s.multivalued then yScalars v else (yScalar v).toList
        (optMap (atomOfText s.range) texts).map (s, ·)) std with
    | none => none
    | some slots => some { info := { slots := slots, ext := ext }, curieMap := cm, extDefs := ds }
  | _ => none

/-! ## Compatibility with pre-1.0 versions -/

/-- `match_type` to `mapping_justification` (table of the specification); any other value "MUST
be treated as an error". -/
def matchTypeMap : String → Option String
  | "Lexical" => some "semapv:LexicalMatching"
  | "Logical" => some "semapv:LogicalMatching"
  | "HumanCurated" => some "semapv:ManualMappingCuration"
  | "Complex" => some "semapv:CompositeMatching"
  | "Unspecified" => some "semapv:UnspecifiedMatching"
  | "SemanticSimilarity" => some "semapv:SemanticSimilarityThresholdMatching"
  | _ => none

/-- `match_term_type` to `subject_type` and `object_type`. -/
def matchTermTypeMap : String → Option String
  | "ConceptMatch" => some "skos concept"
  | "ClassMatch" => some "owl class"
  | "ObjectPropertyMatch" => some "owl object property"
  | "IndividualMatch" => some "owl named individual"
  | "DataPropertyMatch" => some "owl data property"
  | "TermMatch" => some "rdfs literal"
  | _ => none

/-- Rewrite one row given as (column name, cell) pairs. `none` is an error. -/
def legacyRow (row : List (String × String)) : Option (List (String × String)) :=
  let has (k : String) := row.any (·.1 == k)
  optMap (fun (k, v) =>
    if k == "match_type" then
      if has "mapping_justification" then some [] -- "it is advised to simply ignore the former"
      else if v.isEmpty then some [] else (matchTypeMap v).map fun j => [("mapping_justification", j)]
    else if k == "match_term_type" then
      if has "subject_type" && has "object_type" then some []
      else if v.isEmpty then some []
      else (matchTermTypeMap v).map fun t => [("subject_type", t), ("object_type", t)]
    else if k == "semantic_similarity_score" then some [("similarity_score", v)]
    else if k == "semantic_similarity_measure" then some [("similarity_measure", v)]
    else some [(k, v)]) row |>.map List.flatten

/-! ## Rows to mappings -/

/-- One TSV row as a mapping record. Columns that are not `Mapping` slots are extension slots
when defined, otherwise discarded. The row must have one cell per header column (choice). -/
def readRow (o : ReadOpts) (cm : PrefixMap) (ds : List ExtDef) (hdr : List String)
    (cells : List String) : Option Rec :=
  if hdr.length != cells.length then none
  else
    let pairs0 := hdr.zip cells
    match (if o.legacy then legacyRow pairs0 else some pairs0) with
    | none => none
    | some pairs =>
      let std := pairs.filterMap fun (k, v) => match Slot.ofName k with
        | some s => if mappingSlots.contains s then some (s, v) else none
        | none => none
      let ext := pairs.filterMap fun (k, v) =>
        if (Slot.ofName k).isSome || v.isEmpty then none
        else (extDefOf o ds k).map fun d => (k, extAtom (extTypeHint cm d) v)
      match optMap (fun (s, v) => (cellAtoms s v).map (s, ·)) std with
      | none => none
      | some sl => some { slots := sl.filter (fun e => !e.2.isEmpty), ext := ext }

/-- The mappings block: a header line, then one record per row. -/
def readMappings (o : ReadOpts) (cm : PrefixMap) (ds : List ExtDef) (t : List Char) : Option (List Rec) :=
  match parseTsv t with
  | [] => none
  | hdr :: rows => if hdr.all (fun c => !c.isEmpty) then optMap (readRow o cm ds hdr) rows else none

/-- Embedded metadata mode: the metadata block (all leading `#` lines), then the mappings block.
Checks: no byte order mark, equal spacing after `#`, no forbidden YAML feature (the expected
behaviour on them "is unspecified": this reader rejects), YAML accepted by the parser. -/
def readEmbeddedL (yaml : YamlParser) (o : ReadOpts) (t : List Char) : Option MappingSet :=
  if !noBom t then none else
  let (m, rest) := splitBlocks (lines t)
  if !metaSpacingOk m then none else
  let ym := stripMeta m
  if yamlForbidden ym then none else
  match yaml ym with
  | none => none
  | some y =>
    match metaFromYaml o y with
    | none => none
    | some ms =>
      match readMappings o ms.curieMap ms.extDefs (joinWith '\n' rest) with
      | none => none
      | some recs => some { ms with mappings := recs }

/-- `readEmbeddedL` on a string. -/
def readEmbedded (yaml : YamlParser) (o : ReadOpts) (text : String) : Option MappingSet :=
  readEmbeddedL yaml o (toL text)

/-- External metadata mode: "lines MUST NOT start with a # character"; "the first line of that
file MUST be the header line". -/
def readExternal (yaml : YamlParser) (o : ReadOpts) (metaText tsvText : List Char) : Option MappingSet :=
  let ml := lines metaText
  if !noBom metaText || !noBom tsvText || !externalMetaOk ml then none else
  if (tsvText.head? == some '#') then none else
  if yamlForbidden ml then none else
  match yaml ml with
  | none => none
  | some y =>
    match metaFromYaml o y with
    | none => none
    | some ms =>
      match readMappings o ms.curieMap ms.extDefs tsvText with
      | none => none
      | some recs => some { ms with mappings := recs }

/-- "All identifiers in a SSSOM/TSV file ... MUST be serialised in CURIE syntax"; "SSSOM/TSV
parsers MUST reject a file with undeclared, non-built-in prefix names". Every entity reference
must be a CURIE whose prefix is declared or built in. -/
def tsvIdentifiersOk (ms : MappingSet) : Bool :=
  (refValues ms.info).all (fun (_, v) => curieResolvable ms.curieMap v) &&
  ms.mappings.all fun r => (refValues r).all (fun (_, v) => curieResolvable ms.curieMap v)

/-- A conforming reader: read, reject unresolvable identifiers, propagate ("propagation SHOULD
be performed by a SSSOM parser before passing the parsed objects to the application code"). -/
def readTsvL (yaml : YamlParser) (o : ReadOpts) (text : List Char) : Option MappingSet :=
  match readEmbeddedL yaml o text with
  | some ms => if tsvIdentifiersOk ms then some (propagate ms) else none
  | none => none

/-- `readTsvL` on a string. -/
def readTsv (yaml : YamlParser) (o : ReadOpts) (text : String) : Option MappingSet :=
  readTsvL yaml o (toL text)

/-! ## Canonical writer -/

/-- Text of one value (floating point: three digits, ties rounded up). -/
def atomText : Atom → String
  | .str s | .ref s | .uri s | .enum s | .dateTime s => s
  | .num d => formatFloat .halfUp d
  | .date d => d.iso
  | .bool b => if b then "true" else "false"
  | .int i => if i < 0 then "-" ++ natStr i.natAbs else natStr i.natAbs

/-- Cell text of a slot value (multi-valued: `|`-joined with escapes). -/
def cellText (s : Slot) (vs : List Atom) : String :=
  if s.multivalued then String.ofList (joinPipes (vs.map fun a => (toL (atomText a))))
  else match vs with
    | a :: _ => atomText a
    | [] => ""

/-- Lexicographic order on rows (lists of cells). -/
def ltRow : List String → List String → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if ltS a b then true else if ltS b a then false else ltRow as bs

/-- The mappings block, canonically: columns in the order of the `Mapping` slots table, empty
columns skipped, extension columns after them sorted by property, rows sorted lexicographically
on all their cells in column order, values quoted only when needed. -/
def writeMappingsBlockL (ms : MappingSet) : List Char :=
  let cols := mappingSlots.filter fun s => ms.mappings.any (·.has s)
  let extNames := sortBy (fun a b => ltS (extProperty ms.curieMap (defFor ms.extDefs a))
      (extProperty ms.curieMap (defFor ms.extDefs b)))
    ((ms.mappings.flatMap fun r => r.ext.map Prod.fst).foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) [])
  let hdr := cols.map Slot.name ++ extNames
  let row (r : Rec) : List String :=
    cols.map (fun s => cellText s (r.get s)) ++
    extNames.map fun k => ((r.ext.find? (·.1 == k)).map (atomText ·.2)).getD ""
  writeTsvL (hdr :: sortBy ltRow (ms.mappings.map row))

/-- YAML plain style is possible (simplified): no indicator at the start, no `: ` or ` #`, no
surrounding space, no control character, not empty, and not read back as another type (YAML
1.2 core schema null, booleans, numbers). -/
def plainOk (v : String) : Bool :=
  let l := (toL v)
  !l.isEmpty && !(l.head?.map (fun c => (toL "-?:,[]{}#&*!|>'\"%@`").contains c)).getD false &&
  l.head? != some ' ' && l.getLast? != some ' ' &&
  !l.any (fun c => c.toNat < 32) &&
  !(isPrefixL (toL ": ") l) && !((List.range l.length).any fun i => isPrefixL (toL ": ") (l.drop i)) &&
  !((List.range l.length).any fun i => isPrefixL (toL " #") (l.drop i)) &&
  !["null", "Null", "NULL", "~", "true", "True", "TRUE", "false", "False", "FALSE"].contains v &&
  (parseDec l).isNone

/-- Double-quoted style with `\"` and `\\` escapes. -/
def dqStyle (v : String) : String :=
  String.ofList ('"' :: ((toL v).flatMap fun c => if c == '"' || c == '\\' then ['\\', c] else [c]) ++ ['"'])

/-- "plain style whenever possible, otherwise in double-quoted style". -/
def yamlScalar (v : String) : String := if plainOk v then v else dqStyle v

/-- Prefix names used anywhere in the set (CURIEs of identifiers and extension definitions). -/
def usedPrefixes (ms : MappingSet) : List String :=
  let ids := (refValues ms.info).map Prod.snd ++ ms.mappings.flatMap (fun r => (refValues r).map Prod.snd) ++
    ms.mappings.flatMap (fun r => r.ext.filterMap fun (_, a) => match a with | .ref v => some v | _ => none) ++
    ms.extDefs.flatMap (fun d => d.property.toList ++ d.typeHint.toList)
  ids.filterMap fun v => (splitCurie v).map Prod.fst

/-- The metadata block lines (before `#` is added), canonically: slots in the order of the
`MappingSet` slots table, multi-valued slots as block sequences, the CURIE map without built-in
or unused prefixes and sorted, extension definitions sorted on their property, extension slots
after the standard slots sorted on their property. Indentation of nested lines: two spaces
(choice: the rules do not fix it). -/
def writeMetaLines (ms : MappingSet) : List String :=
  let used := usedPrefixes ms
  let cmLines :=
    let es := sortBy (fun a b => ltS a.1 b.1)
      (ms.curieMap.filter fun (p, _) => (lookupPrefix builtinPrefixes p).isNone && used.contains p)
    if es.isEmpty then [] else "curie_map:" :: es.map fun (p, i) => "  " ++ p ++ ": " ++ yamlScalar i
  let usedExt := ms.info.ext.map Prod.fst ++ ms.mappings.flatMap (fun r => r.ext.map Prod.fst)
  let defs := sortBy (fun a b => ltS (extProperty ms.curieMap a) (extProperty ms.curieMap b))
    (ms.extDefs.filter fun d => usedExt.contains (d.slotName.getD ""))
  let defLines := if defs.isEmpty then [] else "extension_definitions:" :: defs.flatMap fun d =>
    ("  - slot_name: " ++ yamlScalar (d.slotName.getD "")) ::
    (d.property.toList.map fun p => "    property: " ++ yamlScalar p) ++
    (d.typeHint.toList.map fun t => "    type_hint: " ++ yamlScalar t)
  let std := mappingSetSlots.flatMap fun s =>
    if s == .curie_map then cmLines
    else if s == .extension_definitions then defLines
    else if s == .mappings || !ms.info.has s then []
    else if s.multivalued then (s.name ++ ":") :: (ms.info.get s).map fun a => "  - " ++ yamlScalar (atomText a)
    else [s.name ++ ": " ++ yamlScalar (cellText s (ms.info.get s))]
  let exts := (sortBy (fun a b => ltS (extProperty ms.curieMap (defFor ms.extDefs a.1))
      (extProperty ms.curieMap (defFor ms.extDefs b.1))) ms.info.ext).map
    fun (k, a) => k ++ ": " ++ yamlScalar (atomText a)
  std ++ exts

/-- The canonical SSSOM/TSV file: condensed, metadata embedded, `#` with no space, LF line
breaks (as characters). -/
def writeCanonicalL (ms : MappingSet) : List Char :=
  let c := condense ms
  (writeMetaLines c).flatMap (fun l => '#' :: toL l ++ ['\n']) ++ writeMappingsBlockL c

/-- The canonical SSSOM/TSV file as a string. -/
def writeCanonical (ms : MappingSet) : String := String.ofList (writeCanonicalL ms)

end Owl2Verify.SemWeb.Full.Sssom
