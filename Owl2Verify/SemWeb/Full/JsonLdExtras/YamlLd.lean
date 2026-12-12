import Owl2Verify.SemWeb.Full.JsonLdExtras.Base
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd

  YAML-LD 1.0, W3C Working Draft 29 November 2026 (https://www.w3.org/TR/yaml-ld-10/),
  with the informative "YAML-LD Extended Profile" Draft Group Note
  (https://w3c.github.io/yaml-ld/extended-profile/) for the extended profile and the two
  conversion algorithms it spells out.

  The YAML processing model of [YAML] §3.1 (Figure 1 of YAML-LD §4) is followed stage by stage:

  * presentation (a character stream) — §4.1: UTF-8 (decoded here, `decodeUtf8`), comments
    (`PNode.comment`, removed by `PNode.strip`), streams; the character-level YAML grammar
    itself is a PARAMETER (`YamlSyntax.parse`);
  * serialization (an ordered tree with anchors and aliases) — §4.2: `SNode`;
  * representation (a graph, possibly with shared nodes and cycles) — §4.3: `RGraph`, built by
    `compose`; Core Schema tag resolution `resolvePlain`;
  * native data structure (the JSON-LD internal representation) — §4.4: `constructG` on the
    graph, and the equivalent one-pass loader `loadNode` on the serialization tree (alias
    nodes become copies; an alias to a node that is still being built is a cycle).

  The dump direction (internal representation → serialization tree) is `dumpNode`
  (basic profile) and `dumpX` (the note's "Converting From the Internal Representation").
  Theorem `roundTrip`: loading a dumped document gives back the value (numbers normalised).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd

open Owl2Verify.SemWeb.Full.JsonLdExtras

/-! ## §5 YamlLdErrorCode (and the JSON-LD error code the document uses) -/

/-- §5 `enum YamlLdErrorCode { "invalid-encoding", "mapping-key-error", "profile-error" }`,
extended with JSON-LD 1.1 API's `loading document failed`, which §4.1.3, §4.3, §4.3.1, §4.4
and §4.4.1 raise. -/
inductive LoadErr where
  /-- "A YAML-LD stream that does not satisfy Encoding." -/
  | invalidEncoding
  /-- "A YAML mapping key that does not satisfy Mapping Key Types." -/
  | mappingKeyError
  /-- "A YAML-LD document that does not satisfy Conformance." -/
  | profileError
  /-- JsonLdErrorCode `loading document failed` (imported from [JSON-LD11-API]). -/
  | loadingDocumentFailed
  deriving DecidableEq, Repr

/-- The string form of each error code. -/
def LoadErr.code : LoadErr → String
  | .invalidEncoding => "invalid-encoding"
  | .mappingKeyError => "mapping-key-error"
  | .profileError => "profile-error"
  | .loadingDocumentFailed => "loading document failed"

/-! ## §4.1.1 Encoding -/

/-- A UTF-8 continuation byte `80..BF`. -/
def cont (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF

/-- Decode well-formed UTF-8 (RFC 3629 §4 table of well-formed byte sequences); `none` when the
byte sequence is not well-formed UTF-8.  Fuel = number of bytes. -/
def decodeAux : Nat → List Nat → Option (List Char)
  | _, [] => some []
  | 0, _ :: _ => none
  | f + 1, b0 :: bs =>
    if b0 < 0x80 then (decodeAux f bs).map (Char.ofNat b0 :: ·)
    else if 0xC2 ≤ b0 ∧ b0 ≤ 0xDF then
      match bs with
      | b1 :: r => if cont b1 then
          (decodeAux f r).map (Char.ofNat ((b0 - 0xC0) * 64 + (b1 - 0x80)) :: ·) else none
      | _ => none
    else if 0xE0 ≤ b0 ∧ b0 ≤ 0xEF then
      match bs with
      | b1 :: b2 :: r =>
        let lo := if b0 = 0xE0 then 0xA0 else 0x80
        let hi := if b0 = 0xED then 0x9F else 0xBF
        if lo ≤ b1 ∧ b1 ≤ hi ∧ cont b2 then
          (decodeAux f r).map
            (Char.ofNat ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) :: ·)
        else none
      | _ => none
    else if 0xF0 ≤ b0 ∧ b0 ≤ 0xF4 then
      match bs with
      | b1 :: b2 :: b3 :: r =>
        let lo := if b0 = 0xF0 then 0x90 else 0x80
        let hi := if b0 = 0xF4 then 0x8F else 0xBF
        if lo ≤ b1 ∧ b1 ≤ hi ∧ cont b2 ∧ cont b3 then
          (decodeAux f r).map (Char.ofNat ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096
            + (b2 - 0x80) * 64 + (b3 - 0x80)) :: ·)
        else none
      | _ => none
    else none

/-- Decode a byte sequence as UTF-8. -/
def decodeUtf8 (bs : List Nat) : Option (List Char) := decodeAux bs.length bs

/-- §4.1.1 "A YAML-LD stream MUST be encoded in UTF-8". -/
def IsUtf8 (bs : List Nat) : Bool := (decodeUtf8 bs).isSome

/-! ## §4.2 Serialization tree, §4.1.2 comments (presentation) -/

/-- The serialization tree of [YAML] §3.2.2 (YAML-LD §4.2 "the ordered tree produced by
Parse"): scalars carry an optional anchor, an optional explicit (already resolved) tag IRI,
whether they are plain (non-specific tag `?`, subject to Core Schema resolution) or not
(quoted / block scalars, non-specific tag `!`, resolving to `str`), and their content;
collections carry an optional anchor and tag; alias nodes carry the anchor name. -/
inductive SNode where
  | scalar (anchor : Option String) (tag : Option String) (plain : Bool) (text : String)
  | seq (anchor : Option String) (tag : Option String) (items : List SNode)
  | map (anchor : Option String) (tag : Option String) (entries : List (SNode × SNode))
  | alias (name : String)
  deriving Repr, Inhabited

/-- Presentation-level nodes: as `SNode`, plus comments ([YAML] §3.2.3.3).  The
character-level grammar that produces these is the parameter `YamlSyntax.parse`. -/
inductive PNode where
  | scalar (anchor : Option String) (tag : Option String) (plain : Bool) (text : String)
  | seq (anchor : Option String) (tag : Option String) (items : List PNode)
  | map (anchor : Option String) (tag : Option String) (entries : List (PNode × PNode))
  | alias (name : String)
  | comment (text : String) (node : PNode)
  deriving Repr, Inhabited

mutual
/-- §4.1.2 "Comments in YAML-LD streams are treated as white space": Parse drops them. -/
def PNode.strip : PNode → SNode
  | .scalar a t p x => .scalar a t p x
  | .seq a t xs => .seq a t (PNode.stripL xs)
  | .map a t es => .map a t (PNode.stripE es)
  | .alias n => .alias n
  | .comment _ n => PNode.strip n
/-- Strip a list. -/
def PNode.stripL : List PNode → List SNode
  | [] => []
  | x :: xs => PNode.strip x :: PNode.stripL xs
/-- Strip an entry list. -/
def PNode.stripE : List (PNode × PNode) → List (SNode × SNode)
  | [] => []
  | (k, v) :: es => (PNode.strip k, PNode.strip v) :: PNode.stripE es
end

/-- §4.1.2: a comment has no effect on the serialization tree. -/
theorem comment_whitespace (c : String) (n : PNode) :
    (PNode.comment c n).strip = n.strip := rfl

/-- A presentation document: directives (`%YAML`, `%TAG`; their effect on tags is already
applied in the nodes' tags) and the bare document's node. -/
structure PDoc where
  directives : List String
  body : PNode
  deriving Repr, Inhabited

/-- PARAMETER: the character-level YAML 1.2 grammar ([YAML] §5-§9).  `parse cs = none` means
the character stream is not a well-formed YAML stream.  §2.1: "YAML-LD processors MUST use a
YAML 1.2 (or later, backward-compatible) implementation" — the parameter is assumed to be a
YAML 1.2 parser; the YAML 1.1 behaviour the document warns against lives in tag resolution,
which is translated below (`norway`). -/
structure YamlSyntax where
  parse : List Char → Option (List PDoc)

/-! ## §4.3 Representation graph and §4.3.1 Core Schema tag resolution -/

/-- `tag:yaml.org,2002:` tags of the Core Schema ([YAML] §10.3). -/
def tagNull : String := "tag:yaml.org,2002:null"
def tagBool : String := "tag:yaml.org,2002:bool"
def tagInt : String := "tag:yaml.org,2002:int"
def tagFloat : String := "tag:yaml.org,2002:float"
def tagStr : String := "tag:yaml.org,2002:str"
def tagSeq : String := "tag:yaml.org,2002:seq"
def tagMap : String := "tag:yaml.org,2002:map"

/-- Table row 1-2: `null | Null | NULL | ~` and the empty scalar. -/
def isNullPat : List Char → Bool
  | [] => true
  | ['~'] => true
  | ['n', 'u', 'l', 'l'] => true
  | ['N', 'u', 'l', 'l'] => true
  | ['N', 'U', 'L', 'L'] => true
  | _ => false

/-- Table row 3: `true | True | TRUE | false | False | FALSE`. -/
def boolPat : List Char → Option Bool
  | ['t', 'r', 'u', 'e'] => some true
  | ['T', 'r', 'u', 'e'] => some true
  | ['T', 'R', 'U', 'E'] => some true
  | ['f', 'a', 'l', 's', 'e'] => some false
  | ['F', 'a', 'l', 's', 'e'] => some false
  | ['F', 'A', 'L', 'S', 'E'] => some false
  | _ => none

/-- `[0-9]+` read as a natural number. -/
def parseDigits (cs : List Char) : Option Nat :=
  if cs ≠ [] ∧ cs.all isDigitC then some (readNatL cs) else none

/-- Table row 4: `[-+]?[0-9]+` (base 10). -/
def parseInt10 : List Char → Option Int
  | [] => none
  | c :: ds =>
    if c = '-' then (parseDigits ds).map (fun n => -(n : Int))
    else if c = '+' then (parseDigits ds).map (fun n => (n : Int))
    else (parseDigits (c :: ds)).map (fun n => (n : Int))

/-- Octal digit value. -/
def octVal? (c : Char) : Option Nat := if '0' ≤ c ∧ c ≤ '7' then some (c.toNat - 48) else none

/-- Hexadecimal digit value. -/
def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- Read a non-empty digit string in base `b`. -/
def readBase (b : Nat) (val : Char → Option Nat) (cs : List Char) : Option Nat :=
  if cs = [] then none else
  cs.foldl (fun acc c => match acc, val c with
    | some a, some d => some (a * b + d)
    | _, _ => none) (some 0)

/-- Table rows 5-6: `0o[0-7]+` (base 8) and `0x[0-9a-fA-F]+` (base 16). -/
def parseIntOH : List Char → Option Int
  | '0' :: 'o' :: ds => (readBase 8 octVal? ds).map (fun n => (n : Int))
  | '0' :: 'x' :: ds => (readBase 16 hexVal? ds).map (fun n => (n : Int))
  | _ => none

/-- The three `tag:yaml.org,2002:int` patterns. -/
def parseCoreInt (cs : List Char) : Option Int :=
  match parseInt10 cs with
  | some i => some i
  | none => parseIntOH cs

/-- Split off an optional sign. -/
def splitSign : List Char → Bool × List Char
  | [] => (false, [])
  | c :: r => if c = '-' then (true, r) else if c = '+' then (false, r) else (false, c :: r)

/-- Mantissa part of row 7: `\.[0-9]+ | [0-9]+(\.[0-9]*)?`; returns the digit string and the
number of fraction digits. -/
def parseMant (cs : List Char) : Option (List Char × Nat) :=
  match splitFirst '.' cs with
  | (ip, none) => if ip ≠ [] ∧ ip.all isDigitC then some (ip, 0) else none
  | (ip, some fp) =>
    if ip.all isDigitC ∧ fp.all isDigitC ∧ (ip ≠ [] ∨ fp ≠ []) ∧ ¬ (ip = [] ∧ fp = []) then
      some (ip ++ fp, fp.length) else none

/-- Table row 7: `[-+]?(\.[0-9]+|[0-9]+(\.[0-9]*)?)([eE][-+]?[0-9]+)?`, read exactly. -/
def parseFloat (cs : List Char) : Option Num :=
  let (neg, body) := splitSign cs
  let body := body.map (fun c => if c = 'E' then 'e' else c)
  let (mp, ep) := splitFirst 'e' body
  match parseMant mp with
  | none => none
  | some (ds, nfrac) =>
    let ex : Option Int := match ep with
      | none => some 0
      | some e => parseInt10 e
    match ex with
    | none => none
    | some ex =>
      let m : Int := readNatL ds
      some (Num.mk' (if neg then -m else m) (ex - nfrac))

/-- Table row 8: `[-+]?(\.inf|\.Inf|\.INF)`. -/
def isInfPat (cs : List Char) : Bool :=
  match (splitSign cs).2 with
  | c :: r => c = '.' ∧ (r = ['i', 'n', 'f'] ∨ r = ['I', 'n', 'f'] ∨ r = ['I', 'N', 'F'])
  | [] => false

/-- Table row 9: `\.nan|\.NaN|\.NAN`. -/
def isNanPat : List Char → Bool
  | c :: r => c = '.' ∧ (r = ['n', 'a', 'n'] ∨ r = ['N', 'a', 'N'] ∨ r = ['N', 'A', 'N'])
  | [] => false

/-- §4.3.1 "YAML-LD uses the YAML Core Schema for scalar type resolution": the resolved tag
of a plain scalar (non-specific tag `?`), table of the note "Core Schema type resolution",
rows in order. -/
def resolvePlain (cs : List Char) : String :=
  if isNullPat cs then tagNull
  else if (boolPat cs).isSome then tagBool
  else if (parseCoreInt cs).isSome then tagInt
  else if (parseFloat cs).isSome || isInfPat cs || isNanPat cs then tagFloat
  else tagStr

/-- The resolved tag of a scalar node: its explicit tag, else `str` for non-plain scalars
(non-specific tag `!`), else Core Schema resolution. -/
def resolveScalarTag (tag : Option String) (plain : Bool) (text : String) : String :=
  match tag with
  | some t => t
  | none => if plain then resolvePlain text.toList else tagStr

/-- §4.3.1 "The YAML Core Schema does not define a timestamp type; scalars such as 2018-04-01
resolve to plain strings." -/
theorem timestamp_is_str : resolvePlain "2018-04-01".toList = tagStr := by decide +kernel

/-- §8 the "Norway problem": YAML 1.2 Core Schema treats `no`, `No`, `NO`, `yes`, `on`, `off`
as plain strings. -/
theorem norway :
    resolvePlain "no".toList = tagStr ∧ resolvePlain "No".toList = tagStr ∧
    resolvePlain "NO".toList = tagStr ∧ resolvePlain "yes".toList = tagStr ∧
    resolvePlain "on".toList = tagStr ∧ resolvePlain "off".toList = tagStr := by
  decide +kernel

/-- The table, row by row, on one sample each. -/
theorem coreTable :
    resolvePlain "~".toList = tagNull ∧ resolvePlain [] = tagNull ∧
    resolvePlain "NULL".toList = tagNull ∧ resolvePlain "False".toList = tagBool ∧
    resolvePlain "-42".toList = tagInt ∧ resolvePlain "0o17".toList = tagInt ∧
    resolvePlain "0xBEEF".toList = tagInt ∧ resolvePlain "1.5e3".toList = tagFloat ∧
    resolvePlain ".5".toList = tagFloat ∧ resolvePlain "-.inf".toList = tagFloat ∧
    resolvePlain ".NaN".toList = tagFloat ∧ resolvePlain "Proxima".toList = tagStr := by
  decide +kernel

/-- A node of the representation graph ([YAML] §3.2.1): a scalar with its resolved tag and
content, or a collection whose children are node indices. -/
inductive RNode where
  | scalar (tag : String) (text : String)
  | seq (tag : String) (items : List Nat)
  | map (tag : String) (entries : List (Nat × Nat))
  deriving Repr, Inhabited, DecidableEq

/-- §4.3 "Representation is the YAML representation graph produced by Compose": a rooted
directed graph, nodes addressed by index (sharing and cycles are representable). -/
structure RGraph where
  nodes : List RNode
  root : Nat
  deriving Repr, Inhabited, DecidableEq

/-- The children of a node. -/
def RNode.children : RNode → List Nat
  | .scalar _ _ => []
  | .seq _ xs => xs
  | .map _ es => es.flatMap (fun p => [p.1, p.2])

/-- Paths of length `n` from `i` (as reachability in exactly `n` steps). -/
def RGraph.reachIn (g : RGraph) : Nat → Nat → Nat → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, k ∈ ((g.nodes[i]?).map RNode.children).getD [] ∧ g.reachIn n k j

/-- §4.3 "its representation graph MUST NOT contain cycles": no node reachable from the root
lies on a non-empty path back to itself. -/
def RGraph.Acyclic (g : RGraph) : Prop :=
  ∀ i, (∃ n, g.reachIn n g.root i) → ∀ n, ¬ g.reachIn (n + 1) i i

/-- Composer state: nodes built so far and the anchor table (in serialization order; an alias
refers to the most recent preceding anchor of its name, [YAML] §3.2.2.2). -/
structure CState where
  nodes : List RNode
  anchors : List (String × Nat)
  deriving Repr, Inhabited

/-- Most recent binding of a name in an association list kept in serialization order. -/
def lookupLast {α : Type} (k : String) (l : List (String × α)) : Option α :=
  (l.reverse.find? (fun p => p.1 == k)).map (·.2)

/-- Register an anchor. -/
def addAnchor (a : Option String) (i : Nat) (as : List (String × Nat)) : List (String × Nat) :=
  match a with
  | some n => as ++ [(n, i)]
  | none => as

mutual
/-- §4.3 Compose: build the representation graph.  "When composing the representation graph,
each alias node MUST resolve to the node identified by its target anchor"; an alias with no
preceding anchor is ill-formed (`loading document failed`, test `cr-well-formed-3`).  The
node's anchor is registered before its children are composed, so an alias inside the node to
its own anchor produces a cycle. -/
def compose : SNode → CState → Except LoadErr (Nat × CState)
  | .alias a, st => match lookupLast a st.anchors with
    | some i => .ok (i, st)
    | none => .error .loadingDocumentFailed
  | .scalar a t p x, st =>
    let i := st.nodes.length
    .ok (i, { nodes := st.nodes ++ [.scalar (resolveScalarTag t p x) x],
              anchors := addAnchor a i st.anchors })
  | .seq a t xs, st =>
    let i := st.nodes.length
    let st1 : CState := { nodes := st.nodes ++ [.seq (t.getD tagSeq) []],
                          anchors := addAnchor a i st.anchors }
    match composeL xs st1 with
    | .ok (ids, st2) => .ok (i, { st2 with nodes := st2.nodes.set i (.seq (t.getD tagSeq) ids) })
    | .error e => .error e
  | .map a t es, st =>
    let i := st.nodes.length
    let st1 : CState := { nodes := st.nodes ++ [.map (t.getD tagMap) []],
                          anchors := addAnchor a i st.anchors }
    match composeE es st1 with
    | .ok (ids, st2) => .ok (i, { st2 with nodes := st2.nodes.set i (.map (t.getD tagMap) ids) })
    | .error e => .error e
/-- Compose a list of nodes. -/
def composeL : List SNode → CState → Except LoadErr (List Nat × CState)
  | [], st => .ok ([], st)
  | x :: xs, st => match compose x st with
    | .ok (i, st1) => match composeL xs st1 with
      | .ok (is, st2) => .ok (i :: is, st2)
      | .error e => .error e
    | .error e => .error e
/-- Compose mapping entries (key, then value). -/
def composeE : List (SNode × SNode) → CState → Except LoadErr (List (Nat × Nat) × CState)
  | [], st => .ok ([], st)
  | (k, v) :: es, st => match compose k st with
    | .ok (ik, st1) => match compose v st1 with
      | .ok (iv, st2) => match composeE es st2 with
        | .ok (is, st3) => .ok ((ik, iv) :: is, st3)
        | .error e => .error e
      | .error e => .error e
    | .error e => .error e
end

/-- Compose one document (anchors are local to a document). -/
def composeDoc (n : SNode) : Except LoadErr RGraph :=
  match compose n ⟨[], []⟩ with
  | .ok (r, st) => .ok ⟨st.nodes, r⟩
  | .error e => .error e

/-! ## §4.4 Native data structure: construction -/

/-- How scalars, sequences and mappings are turned into values of the target representation
`V` (the internal representation for the basic profile; the extended internal representation
for the extended profile), and how a constructed mapping key is recognised as a string. -/
structure Builder (V : Type) where
  scalar : String → String → Except LoadErr V
  arr : List V → V
  obj : List (String × V) → V
  key : V → Option String

/-- §4.3.1 Core Schema construction of a scalar with a `tag:yaml.org,2002:` tag.  Infinity and
not-a-number "MUST cause a loading-document-failed error"; a scalar whose content does not
match its tag is an ill-formed document (`loading document failed`). -/
def coreScalar (tag : String) (text : String) : Option (Except LoadErr Json) :=
  let cs := text.toList
  if tag = tagNull then some (if isNullPat cs then .ok .null else .error .loadingDocumentFailed)
  else if tag = tagBool then some (match boolPat cs with
    | some b => .ok (.bool b) | none => .error .loadingDocumentFailed)
  else if tag = tagInt then some (match parseCoreInt cs with
    | some i => .ok (.num (Num.ofInt i)) | none => .error .loadingDocumentFailed)
  else if tag = tagFloat then some (
    if isInfPat cs || isNanPat cs then .error .loadingDocumentFailed else
    match parseFloat cs with
    | some n => .ok (.num n) | none => .error .loadingDocumentFailed)
  else if tag = tagStr then some (.ok (.str text))
  else none

/-- Basic profile: §4.3.1 "A YAML scalar whose resolved node tag is outside the YAML Core
Schema MUST cause a loading-document-failed error". -/
def basicScalar (tag text : String) : Except LoadErr Json :=
  (coreScalar tag text).getD (.error .loadingDocumentFailed)

/-- The basic-profile builder: values are the JSON-LD internal representation. -/
def basicBuilder : Builder Json where
  scalar := basicScalar
  arr := .arr
  obj := .obj
  key := fun v => match v with | .str s => some s | _ => none

/-- Graph construction with fuel.  §4.3 "each reference to that node MUST be treated as a copy
of the node".  §4.4.2 "every mapping key MUST be a YAML scalar whose resolved node tag in the
representation graph is tag:yaml.org,2002:str. Otherwise, a mapping-key-error".  Running out
of fuel means a path longer than the number of nodes, i.e. a cycle (fuel = number of nodes
+ 1, `constructG`). -/
def constructAt {V : Type} (B : Builder V) (g : RGraph) : Nat → Nat → Except LoadErr V
  | 0, _ => .error .loadingDocumentFailed
  | f + 1, i => match g.nodes[i]? with
    | none => .error .loadingDocumentFailed
    | some (.scalar t x) => B.scalar t x
    | some (.seq _ xs) =>
      let step : Nat → Except LoadErr (List V) → Except LoadErr (List V) := fun j acc =>
        match constructAt B g f j, acc with
        | .ok v, .ok vs => .ok (v :: vs)
        | .error e, _ => .error e
        | _, .error e => .error e
      match xs.foldr step (.ok []) with
      | .ok vs => .ok (B.arr vs)
      | .error e => .error e
    | some (.map _ es) =>
      let step : Nat × Nat → Except LoadErr (List (String × V)) →
          Except LoadErr (List (String × V)) := fun p acc =>
        let keyOk : Bool := match g.nodes[p.1]? with
          | some (.scalar t _) => t == tagStr
          | _ => false
        if !keyOk then .error .mappingKeyError else
        match constructAt B g f p.1, constructAt B g f p.2, acc with
        | .ok k, .ok v, .ok kvs => match B.key k with
          | some s => .ok ((s, v) :: kvs)
          | none => .error .mappingKeyError
        | .error e, _, _ => .error e
        | _, .error e, _ => .error e
        | _, _, .error e => .error e
      match es.foldr step (.ok []) with
      | .ok kvs => .ok (B.obj kvs)
      | .error e => .error e

/-- §4.4 "The top-level node of each YAML-LD document MUST be one of the following: a YAML
mapping; a YAML sequence; a YAML scalar that resolves to null under the YAML Core Schema.
Otherwise, a loading-document-failed error". -/
def topLevelOk (n : RNode) : Bool :=
  match n with
  | .seq _ _ => true
  | .map _ _ => true
  | .scalar t _ => t = tagNull

/-- §4.3-§4.4 construct the internal representation from the representation graph. -/
def constructG {V : Type} (B : Builder V) (g : RGraph) : Except LoadErr V :=
  match g.nodes[g.root]? with
  | some n => if topLevelOk n then constructAt B g (g.nodes.length + 1) g.root
              else .error .loadingDocumentFailed
  | none => .error .loadingDocumentFailed

/-- Load one document through the representation graph. -/
def loadDocG {V : Type} (B : Builder V) (n : SNode) : Except LoadErr V :=
  match composeDoc n with
  | .ok g => constructG B g
  | .error e => .error e

/-! ### The one-pass loader on the serialization tree

Anchors are bound to the constructed value once the anchored node is complete, and to `none`
while it is being built; an alias to a `none` binding is an alias to an ancestor, i.e. a
cycle in the representation graph. -/

/-- Anchor environment, in serialization order. -/
abbrev Env (V : Type) := List (String × Option V)

/-- Bind an anchor to "in progress"; returns the position of the binding. -/
def openAnchor {V : Type} (a : Option String) (env : Env V) : Env V × Option Nat :=
  match a with
  | some n => (env ++ [(n, none)], some env.length)
  | none => (env, none)

/-- Bind a completed node to its anchor. -/
def closeAnchor {V : Type} (a : Option String) (pos : Option Nat) (v : V) (env : Env V) :
    Env V :=
  match a, pos with
  | some n, some i => env.set i (n, some v)
  | _, _ => env

/-- Key check on the serialization tree: the key node, after alias resolution, must be a
scalar whose resolved tag is `str`. -/
def keyNodeTag (env : List (String × SNode)) : SNode → Option String
  | .scalar _ t p x => some (resolveScalarTag t p x)
  | .alias a => match lookupLast a env with
    | some (.scalar _ t p x) => some (resolveScalarTag t p x)
    | _ => none
  | _ => none

mutual
/-- One-pass loader (§4.3, §4.4, §4.4.2): returns the value and the updated environments
(constructed values; anchored nodes, for the key check). -/
def loadNode {V : Type} (B : Builder V) :
    SNode → Env V × List (String × SNode) → Except LoadErr (V × (Env V × List (String × SNode)))
  | .alias a, (env, nenv) => match lookupLast a env with
    | none => .error .loadingDocumentFailed
    | some none => .error .loadingDocumentFailed
    | some (some v) => .ok (v, (env, nenv))
  | n@(.scalar a t p x), (env, nenv) =>
    match B.scalar (resolveScalarTag t p x) x with
    | .ok v =>
      let (env1, pos) := openAnchor a env
      .ok (v, (closeAnchor a pos v env1, match a with | some s => nenv ++ [(s, n)] | none => nenv))
    | .error e => .error e
  | n@(.seq a _ xs), (env, nenv) =>
    let (env1, pos) := openAnchor a env
    let nenv1 := match a with | some s => nenv ++ [(s, n)] | none => nenv
    match loadList B xs (env1, nenv1) with
    | .ok (vs, (env2, nenv2)) => .ok (B.arr vs, (closeAnchor a pos (B.arr vs) env2, nenv2))
    | .error e => .error e
  | n@(.map a _ es), (env, nenv) =>
    let (env1, pos) := openAnchor a env
    let nenv1 := match a with | some s => nenv ++ [(s, n)] | none => nenv
    match loadEntries B es (env1, nenv1) with
    | .ok (kvs, (env2, nenv2)) => .ok (B.obj kvs, (closeAnchor a pos (B.obj kvs) env2, nenv2))
    | .error e => .error e
/-- Load a list of nodes. -/
def loadList {V : Type} (B : Builder V) :
    List SNode → Env V × List (String × SNode) →
    Except LoadErr (List V × (Env V × List (String × SNode)))
  | [], s => .ok ([], s)
  | x :: xs, s => match loadNode B x s with
    | .ok (v, s1) => match loadList B xs s1 with
      | .ok (vs, s2) => .ok (v :: vs, s2)
      | .error e => .error e
    | .error e => .error e
/-- Load mapping entries; a key whose node is not a `str` scalar is a mapping-key-error. -/
def loadEntries {V : Type} (B : Builder V) :
    List (SNode × SNode) → Env V × List (String × SNode) →
    Except LoadErr (List (String × V) × (Env V × List (String × SNode)))
  | [], s => .ok ([], s)
  | (k, v) :: es, s =>
    if keyNodeTag s.2 k ≠ some tagStr then .error .mappingKeyError else
    match loadNode B k s with
    | .ok (kv, s1) => match B.key kv with
      | none => .error .mappingKeyError
      | some ks => match loadNode B v s1 with
        | .ok (vv, s2) => match loadEntries B es s2 with
          | .ok (kvs, s3) => .ok ((ks, vv) :: kvs, s3)
          | .error e => .error e
        | .error e => .error e
    | .error e => .error e
end

/-- §4.4 top-level check on the serialization tree. -/
def topLevelTree : SNode → Bool
  | .seq _ _ _ => true
  | .map _ _ _ => true
  | .scalar _ t p x => resolveScalarTag t p x = tagNull
  | .alias _ => false

/-- Load one document with the one-pass loader. -/
def loadDoc {V : Type} (B : Builder V) (n : SNode) : Except LoadErr V :=
  if ¬ topLevelTree n then .error .loadingDocumentFailed else
  match loadNode B n ([], []) with
  | .ok (v, _) => .ok v
  | .error e => .error e

/-! ## §4.1.3, §4.4.1 Streams and stream processing -/

/-- §4.4.1 Stream Processing: "if the stream contains more than one YAML-LD document, a
loading-document-failed error MUST be detected ... If the stream contains one document, the
value produced by its construction MUST be the internal representation. If the stream
contains zero documents, the internal representation MUST be null." -/
def streamProcess {V : Type} (B : Builder V) (null : V) (docs : List SNode) : Except LoadErr V :=
  match docs with
  | [] => .ok null
  | [d] => loadDoc B d
  | _ :: _ :: _ => .error .loadingDocumentFailed

/-- Loading a YAML-LD stream from bytes: §4.1.1 (UTF-8, else `invalid-encoding`), §4.1.3
("If a YAML-LD stream is not well-formed, a loading-document-failed error"), §4.1.2 (comments
dropped), then §4.4.1. -/
def loadBytes {V : Type} (Y : YamlSyntax) (B : Builder V) (null : V) (bs : List Nat) :
    Except LoadErr V :=
  match decodeUtf8 bs with
  | none => .error .invalidEncoding
  | some cs => match Y.parse cs with
    | none => .error .loadingDocumentFailed
    | some docs => streamProcess B null (docs.map (fun d => d.body.strip))

/-- Loading from characters (used by §9, where the script content is already text). -/
def loadChars {V : Type} (Y : YamlSyntax) (B : Builder V) (null : V) (cs : List Char) :
    Except LoadErr V :=
  match Y.parse cs with
  | none => .error .loadingDocumentFailed
  | some docs => streamProcess B null (docs.map (fun d => d.body.strip))

/-- The basic-profile loader (internal representation). -/
def loadBasic (Y : YamlSyntax) (bs : List Nat) : Except LoadErr Json :=
  loadBytes Y basicBuilder .null bs

/-! ## Dump (internal representation → serialization tree), basic profile -/

/-- Normalise every number (the loaded value of a dumped number is its normal form). -/
def normNums : Json → Json
  | .num n => .num (Num.mk' n.m n.e)
  | .arr xs => .arr (xs.attach.map (fun ⟨x, _⟩ => normNums x))
  | .obj kvs => .obj (kvs.attach.map (fun ⟨p, _⟩ => (p.1, normNums p.2)))
  | j => j
termination_by j => sizeOf j
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem ‹_ ∈ xs›; omega
  · have := List.sizeOf_lt_of_mem ‹_ ∈ kvs›
    cases p; simp at this ⊢; omega

mutual
/-- Dump ([YAML] §3.1.1, YAML-LD §4 "Dump proceeds in the opposite direction, producing a
conforming YAML-LD stream from a JSON-compatible internal representation"): strings become
non-plain (quoted) scalars, `null`/`true`/`false` plain scalars, numbers scalars with an
explicit Core Schema tag (`!!int` for integers, `!!float` otherwise), arrays sequences, maps
mappings with quoted string keys.  No anchors are produced (§4.2.1 allows dropping them). -/
def dumpNode : Json → SNode
  | .null => .scalar none none true "null"
  | .bool true => .scalar none none true "true"
  | .bool false => .scalar none none true "false"
  | .num n => if n.e = 0 then .scalar none (some tagInt) true (String.ofList (showIntL n.m))
               else .scalar none (some tagFloat) true (String.ofList (showNumL n))
  | .str s => .scalar none none false s
  | .arr xs => .seq none none (dumpList xs)
  | .obj kvs => .map none none (dumpEntries kvs)
/-- Dump a list. -/
def dumpList : List Json → List SNode
  | [] => []
  | x :: xs => dumpNode x :: dumpList xs
/-- Dump entries. -/
def dumpEntries : List (String × Json) → List (SNode × SNode)
  | [] => []
  | (k, v) :: kvs => (.scalar none none false k, dumpNode v) :: dumpEntries kvs
end

/-- Dump a sequence of values as a stream (one document each). -/
def dumpStream (js : List Json) : List SNode := js.map dumpNode

end Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd
