import Owl2Verify.SemWeb.Full.Hdt.Dictionary

/-!
  Owl2Verify.SemWeb.Full.Hdt.Triples

  HDT (W3C Member Submission, 30 March 2011), Section 3.4 (Triples).

  * 3.4: ID triples after the ID replacement (`IdTriple`, `toIdTriples`, `ofIdTriples`), the
    default codification (Bitmap Triples), the secondary control information between parts.
  * 3.4.1 Plain Triples: three IDs per triple with fixed-width fields; `$$IDCodificationBits`,
    the per-role widths that supersede it, `logBits`; `$$triplesSequence`.
  * 3.4.2 Compact Triples: subject grouping and the two coordinated streams separated by the
    non-assigned ID 0, the six `$$streamsOrder` values, `$$streamFunction`.
  * 3.4.3 Bitmap Triples: the sequences `Sp`, `So` and bitsequences `Bp`, `Bo`, the reading of
    the i-th 1-bit, `$$bitmapFunction`.
-/

namespace Owl2Verify.SemWeb.Full.Hdt

/-! ## 3.4 ID triples -/

/-- 3.4: "the structure of the data after the ID replacement". -/
structure IdTriple where
  s : Nat
  p : Nat
  o : Nat
  deriving DecidableEq, Repr

/-- 3.4: ID replacement of a graph with a dictionary layout. -/
def toIdTriples (L : Layout) (g : Graph) : Option (List IdTriple) :=
  g.mapM (fun t => do
    let s ← L.subjectId t.s
    let p ← L.predicateId t.p
    let o ← L.objectId t.o
    pure ⟨s, p, o⟩)

/-- Back from IDs to terms. `inv` holds, per predicate ID, whether the dictionary wrote it with
the predefined prefix `<=` ("in the inverse direction"); such triples are turned round. -/
def ofIdTriples (L : Layout) (inv : List Bool) (ts : List IdTriple) : Option Graph :=
  ts.mapM (fun t => do
    let s ← L.subjectTerm t.s
    let p ← L.predicateTerm t.p
    let o ← L.objectTerm t.o
    if inv[t.p - 1]?.getD false then pure ⟨o, p, s⟩ else pure ⟨s, p, o⟩)

/-! ## 3.4.1 Plain Triples -/

/-- 3.4.1: a value of a `...CodificationBits` property: a number of bits or `logBits`. -/
inductive Width where
  | bits (w : Nat)
  | logBits
  deriving DecidableEq, Repr

/-- Parse a width value. -/
def Width.ofString (v : String) : Option Width :=
  if v = "logBits" then some .logBits else (Width.bits <$> decimalValue v)

/-- 3.4.1: "each ID is encoded with log(n) bits, n being the number of total subjects,
predicates or objects". Read as the least `w` with `n < 2^w` (the text's `log(n)`, if read as
`⌊log₂ n⌋`, is one bit short whenever `n` is a power of two; Observation). -/
def bitsFor (n : Nat) : Nat := Nat.log2 n + 1

theorem floor_log2_too_short : ¬ (4 < 2 ^ Nat.log2 4) := by decide

theorem bitsFor_four : 4 < 2 ^ bitsFor 4 := by decide

/-- Resolve a width for a role with `n` IDs. -/
def Width.resolve (n : Nat) : Width → Nat
  | .bits w => w
  | .logBits => bitsFor n

/-- 3.4.1 table: "$$IDCodificationBits ... The default value is set to 32" and "$$subject/
predicate/objectCodificationBits ... must supersede the $$IDCodificationBits if both
properties coexist". -/
structure PlainConfig where
  idBits : Width := .bits 32
  subjectBits : Option Width := none
  predicateBits : Option Width := none
  objectBits : Option Width := none
  deriving DecidableEq, Repr

def PlainConfig.ofOptions (os : Options) : PlainConfig :=
  { idBits := ((os.get "$$IDCodificationBits").bind Width.ofString).getD (.bits 32),
    subjectBits := (os.get "$$subjectCodificationBits").bind Width.ofString,
    predicateBits := (os.get "$$predicateCodificationBits").bind Width.ofString,
    objectBits := (os.get "$$objectCodificationBits").bind Width.ofString }

/-- The three field widths, given the numbers of subjects, predicates and objects. -/
def PlainConfig.widths (c : PlainConfig) (nS nP nO : Nat) : Nat × Nat × Nat :=
  ((c.subjectBits.getD c.idBits).resolve nS,
   (c.predicateBits.getD c.idBits).resolve nP,
   (c.objectBits.getD c.idBits).resolve nO)

theorem plain_default_32 : (PlainConfig.ofOptions []).widths 3 4 6 = (32, 32, 32) := by decide

theorem plain_role_supersedes :
    (PlainConfig.ofOptions [("$$IDCodificationBits", "16"),
      ("$$predicateCodificationBits", "4")]).widths 3 4 6 = (16, 4, 16) := by decide

/-- 3.4.1: "The physical file contains three ID per triple". -/
def encodePlain (w : Nat × Nat × Nat) (ts : List IdTriple) : Bits :=
  ts.flatMap (fun t => natToBits w.1 t.s ++ natToBits w.2.1 t.p ++ natToBits w.2.2 t.o)

/-- Read a `w`-bit field. -/
def readField (w : Nat) (bs : Bits) : Option (Nat × Bits) :=
  if w ≤ bs.length then some (bitsToNat (bs.take w), bs.drop w) else none

def decodePlainAux (w : Nat × Nat × Nat) : Nat → Bits → Option (List IdTriple)
  | 0, _ => none
  | fuel + 1, bs =>
    if bs.isEmpty then some [] else do
      let (s, b1) ← readField w.1 bs
      let (p, b2) ← readField w.2.1 b1
      let (o, b3) ← readField w.2.2 b2
      let rest ← decodePlainAux w fuel b3
      pure (⟨s, p, o⟩ :: rest)

/-- 3.4.1 decoder (fuel: one more than the number of bits; each triple uses at least one bit
when the widths are not all zero). -/
def decodePlain (w : Nat × Nat × Nat) (bs : Bits) : Option (List IdTriple) :=
  decodePlainAux w (bs.length + 1) bs

private theorem readField_append (w : Nat) (n : Nat) (rest : Bits) (h : n < 2 ^ w) :
    readField w (natToBits w n ++ rest) = some (n, rest) := by
  have hl := natToBits_length w n
  simp only [readField, List.length_append, hl]
  have h1 : w ≤ w + rest.length := Nat.le_add_right _ _
  simp only [h1, ite_true]
  have ht : (natToBits w n ++ rest).take w = natToBits w n := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd : (natToBits w n ++ rest).drop w = rest := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; rfl
  rw [ht, hd, bitsToNat_natToBits_of_lt _ _ h]

/-- Plain triples round trip: IDs that fit their fields are read back, provided some width is
positive. -/
theorem decodePlain_encodePlain (w : Nat × Nat × Nat) (ts : List IdTriple)
    (hpos : 0 < w.1 + w.2.1 + w.2.2)
    (hfit : ∀ t ∈ ts, t.s < 2 ^ w.1 ∧ t.p < 2 ^ w.2.1 ∧ t.o < 2 ^ w.2.2) :
    decodePlain w (encodePlain w ts) = some ts := by
  unfold decodePlain
  suffices H : ∀ fuel, (encodePlain w ts).length < fuel →
      decodePlainAux w fuel (encodePlain w ts) = some ts from H _ (Nat.lt_succ_self _)
  induction ts with
  | nil => intro fuel h; cases fuel with
    | zero => omega
    | succ f => simp [decodePlainAux, encodePlain]
  | cons t rest ih =>
    intro fuel hlen
    have ht := hfit t (List.mem_cons_self ..)
    have hrest : ∀ t ∈ rest, t.s < 2 ^ w.1 ∧ t.p < 2 ^ w.2.1 ∧ t.o < 2 ^ w.2.2 :=
      fun t' h' => hfit t' (List.mem_cons_of_mem _ h')
    have henc : encodePlain w (t :: rest) =
        natToBits w.1 t.s ++ (natToBits w.2.1 t.p ++ (natToBits w.2.2 t.o ++
          encodePlain w rest)) := by
      simp [encodePlain, List.append_assoc]
    have hl : (encodePlain w (t :: rest)).length =
        w.1 + w.2.1 + w.2.2 + (encodePlain w rest).length := by
      rw [henc]; simp [natToBits_length]; omega
    cases fuel with
    | zero => omega
    | succ f =>
      rw [henc]
      have hne : (natToBits w.1 t.s ++ (natToBits w.2.1 t.p ++ (natToBits w.2.2 t.o ++
          encodePlain w rest))).isEmpty = false := by
        have := congrArg List.length henc
        cases hh : (natToBits w.1 t.s ++ (natToBits w.2.1 t.p ++ (natToBits w.2.2 t.o ++
          encodePlain w rest))) with
        | nil => rw [← henc] at hh; rw [hh] at hl; simp at hl; omega
        | cons _ _ => rfl
      have ih' := ih hrest f (by omega)
      simp [decodePlainAux, hne, readField_append _ _ _ ht.1, readField_append _ _ _ ht.2.1,
        readField_append _ _ _ ht.2.2, ih']

/-- 3.4.1 / 3.4.2 / 3.4.3: "If the triples are split in several files or streams, each chunk
MUST be interpreted as a continuous order, following the $$triplesSequence property." -/
def reassembleTriples {α : Type} (chunks : List (Options × List α)) : Option (List α) := do
  let keyed ← chunks.mapM (fun c => do
    let v ← c.1.get "$$triplesSequence"
    let n ← decimalValue v
    pure (n, c.2))
  pure ((sortBySeq keyed).flatMap (·.2))

/-! ## 3.4.2 Compact Triples -/

/-- 3.4.2 `$$streamsOrder` table. -/
inductive StreamsOrder where
  | SPO | SOP | PSO | POS | OPS | OSP
  deriving DecidableEq, Repr

/-- "This MUST be taken as the default order of the streams." -/
def StreamsOrder.default : StreamsOrder := .SPO

def StreamsOrder.ofString (v : String) : Option StreamsOrder :=
  if v = "SPO" then some .SPO else if v = "SOP" then some .SOP
  else if v = "PSO" then some .PSO else if v = "POS" then some .POS
  else if v = "OPS" then some .OPS else if v = "OSP" then some .OSP else none

/-- The order in effect: the option, else SPO. -/
def StreamsOrder.ofOptions (os : Options) : StreamsOrder :=
  ((os.get "$$streamsOrder").bind StreamsOrder.ofString).getD .SPO

/-- A triple seen in a given order: (first, second, third), the first being implicit. -/
def StreamsOrder.perm : StreamsOrder → IdTriple → Nat × Nat × Nat
  | .SPO, t => (t.s, t.p, t.o)
  | .SOP, t => (t.s, t.o, t.p)
  | .PSO, t => (t.p, t.s, t.o)
  | .POS, t => (t.p, t.o, t.s)
  | .OPS, t => (t.o, t.p, t.s)
  | .OSP, t => (t.o, t.s, t.p)

def StreamsOrder.unperm : StreamsOrder → Nat × Nat × Nat → IdTriple
  | .SPO, (a, b, c) => ⟨a, b, c⟩
  | .SOP, (a, b, c) => ⟨a, c, b⟩
  | .PSO, (a, b, c) => ⟨b, a, c⟩
  | .POS, (a, b, c) => ⟨c, a, b⟩
  | .OPS, (a, b, c) => ⟨c, b, a⟩
  | .OSP, (a, b, c) => ⟨b, c, a⟩

theorem unperm_perm (ord : StreamsOrder) (t : IdTriple) : ord.unperm (ord.perm t) = t := by
  cases ord <;> rfl

/-- Number of IDs of the implicit first role. -/
def StreamsOrder.nFirst (ord : StreamsOrder) (nS nP nO : Nat) : Nat :=
  match ord with
  | .SPO | .SOP => nS
  | .PSO | .POS => nP
  | .OPS | .OSP => nO

/-- Insertion into a sorted list without duplicates. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

def sortUniq (l : List Nat) : List Nat := l.foldr insertSorted []

/-- 3.4.2 encoder. "First, a subject ordered grouping is performed ... in sequential order of
subject IDs ... Then, the representation is split into two coordinated streams ... The end of
a list of predicates implies a change of subject, and must be marked with a separator, the
non-assigned zero ID ... the end of a list of objects (also marked in the stream with the
non-assigned zero ID) implies a change of (s, p) pair". Lists are written in increasing order
(required by the binary searches of Section 6). Returns (key stream, secondary stream). -/
def encodeCompact (ord : StreamsOrder) (nFirst : Nat) (ts : List IdTriple) :
    List Nat × List Nat :=
  let ps := ts.map ord.perm
  let firsts := (List.range nFirst).map (· + 1)
  let seconds (a : Nat) := sortUniq ((ps.filter (·.1 = a)).map (·.2.1))
  let thirds (a b : Nat) := sortUniq ((ps.filter (fun x => x.1 = a ∧ x.2.1 = b)).map (·.2.2))
  (firsts.flatMap (fun a => seconds a ++ [0]),
   firsts.flatMap (fun a => (seconds a).flatMap (fun b => thirds a b ++ [0])))

/-- 3.4.2: "the set of triples {(s, p1, o11), ..., (s, pk, oknk)} can be written as the
adjacency list (named S-P-O Adj. List): s → [(p1, (o11, ..., o1n1)), ..., (pk, (oknk))]".
The adjacency lists of all first-role IDs `1..nFirst` in the given order (Example 5, middle
box). -/
def adjacencyLists (ord : StreamsOrder) (nFirst : Nat) (ts : List IdTriple) :
    List (Nat × List (Nat × List Nat)) :=
  let ps := ts.map ord.perm
  ((List.range nFirst).map (· + 1)).map (fun a =>
    (a, (sortUniq ((ps.filter (·.1 = a)).map (·.2.1))).map (fun b =>
      (b, sortUniq ((ps.filter (fun x => x.1 = a ∧ x.2.1 = b)).map (·.2.2))))))

/-- The compact streams are the adjacency lists with the subjects dropped and 0 after every
list ("an immediate saving can be achieved by omitting the subject representation"). -/
theorem encodeCompact_adjacency (ord : StreamsOrder) (n : Nat) (ts : List IdTriple) :
    encodeCompact ord n ts =
      ((adjacencyLists ord n ts).flatMap (fun x => x.2.map (·.1) ++ [0]),
       (adjacencyLists ord n ts).flatMap (fun x => x.2.flatMap (fun y => y.2 ++ [0]))) := by
  simp [encodeCompact, adjacencyLists, List.flatMap_map, Function.comp_def]

/-- Split at the first 0: the list before it and the rest after it. -/
def splitZero : List Nat → Option (List Nat × List Nat)
  | [] => none
  | 0 :: r => some ([], r)
  | (x + 1) :: r => (fun (a, b) => ((x + 1) :: a, b)) <$> splitZero r

/-- 3.4.2 decoder: "(1) a predicate stream in which the predicate lists are separated by 0s
(i-th list belongs to i-th subject) and (2) an object stream in which the object lists are
separated in the same way (j-th list belongs to j-th predicate in the former predicate
stream)". The secondary stream must be used up exactly. -/
def decodeCompactAux (ord : StreamsOrder) : Nat → List Nat → List Nat → Option (List IdTriple)
  | _, [], sec => if sec.isEmpty then some [] else none
  | a, 0 :: key, sec => decodeCompactAux ord (a + 1) key sec
  | a, (b + 1) :: key, sec => do
      let (thirds, sec') ← splitZero sec
      let rest ← decodeCompactAux ord a key sec'
      pure (thirds.map (fun c => ord.unperm (a, b + 1, c)) ++ rest)

def decodeCompact (ord : StreamsOrder) (key sec : List Nat) : Option (List IdTriple) :=
  decodeCompactAux ord 1 key sec

/-- 3.4.2 well-formedness of the two streams: as many 0s in the key stream as first-role IDs,
as many 0s in the secondary stream as IDs in the key stream, no empty object list. -/
def compactWF (nFirst : Nat) (key sec : List Nat) : Bool :=
  key.count 0 == nFirst && sec.count 0 == key.length - key.count 0 &&
  (key.getLast? == some 0 || key.isEmpty) && (sec.getLast? == some 0 || sec.isEmpty)

/-- 3.4.2 / 3.4.3 `$$streamFunction` and `$$bitmapFunction` values. -/
inductive PartFunction where
  | key | secondary
  deriving DecidableEq, Repr

def PartFunction.ofString (v : String) : Option PartFunction :=
  if v = "key" then some .key else if v = "secondary" then some .secondary else none

/-- A part of a Compact or Bitmap Triples body. -/
inductive TriplesPart where
  | stream (f : PartFunction) (ids : List Nat)
  | bitmap (f : PartFunction) (bits : Bits)
  deriving DecidableEq, Repr

def TriplesPart.isStream : TriplesPart → Bool
  | .stream .. => true
  | .bitmap .. => false

/-- 3.4.2 / 3.4.3: "When the HDT body only comprises one unique stream, its function MUST be
defined with the $$streamFunction property", likewise for `$$bitmapFunction`; "When the same
file or stream comprises both the key stream and the secondary stream, then a secondary
Control Information MUST be included in between the two streams, identifying the
$$streamFunction on each stream" (3.4.3: "additional Control Information MUST be included in
between each stream or bitmap"). A body is a list of parts each with the options of the
control information heading it; every part's options name its function. -/
def TriplesBody.WF (body : List (Options × TriplesPart)) : Prop :=
  ∀ x ∈ body, match x.2 with
    | .stream f _ => (x.1.get "$$streamFunction").bind PartFunction.ofString = some f
    | .bitmap f _ => (x.1.get "$$bitmapFunction").bind PartFunction.ofString = some f

/-- Stream of IDs with `$$IDCodificationBits` bits per ID (default 32). -/
def encodeIdStream (w : Nat) (ids : List Nat) : Bits := ids.flatMap (natToBits w)

/-- Reading an ID stream back (fuel: one more than the number of bits). -/
def decodeIdStreamAux (w : Nat) : Nat → Bits → Option (List Nat)
  | 0, _ => none
  | fuel + 1, bs =>
    if bs.isEmpty then some [] else do
      let (x, rest) ← readField w bs
      let xs ← decodeIdStreamAux w fuel rest
      pure (x :: xs)

def decodeIdStream (w : Nat) (bs : Bits) : Option (List Nat) :=
  decodeIdStreamAux w (bs.length + 1) bs

theorem idStream_example :
    decodeIdStream 32 (encodeIdStream 32 [2, 3, 0, 1, 2, 4, 0, 3, 0]) =
      some [2, 3, 0, 1, 2, 4, 0, 3, 0] := by decide +kernel

/-! ## 3.4.3 Bitmap Triples -/

/-- 3.4.3: "extracts the 0's out of the predicate and object streams ... two bitsequences ...
in which 0-bits mark IDs in the corresponding Sp or So sequence, whereas 1-bits are used to
mark the end of an adjacency list." -/
def toBitmap (stream : List Nat) : List Nat × Bits :=
  (stream.filter (· ≠ 0), stream.map (· == 0))

/-- The inverse: a 0-bit takes the next ID, a 1-bit puts back the separator. -/
def fromBitmap : List Nat → Bits → Option (List Nat)
  | [], [] => some []
  | xs, true :: bs => (0 :: ·) <$> fromBitmap xs bs
  | x :: xs, false :: bs => (x :: ·) <$> fromBitmap xs bs
  | _, _ => none

theorem fromBitmap_toBitmap (l : List Nat) :
    fromBitmap (toBitmap l).1 (toBitmap l).2 = some l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [toBitmap] at ih ⊢
    cases x <;> simp_all [fromBitmap]

/-- 3.4.3: "the i-th 1-bit in Bp marks the end of the predicate adjacency list for the i-th
subject ... the length of the 0-bit sequences between two consecutive 1-bit represents the
number of predicates in the corresponding list". The i-th adjacency list (1-based). -/
def bitmapList (S : List Nat) (B : Bits) (i : Nat) : List Nat :=
  let rec go : List Nat → Bits → Nat → List Nat → List Nat
    | _, [], _, _ => []
    | xs, true :: bs, k, acc => if k = 1 then acc.reverse else go xs bs (k - 1) []
    | x :: xs, false :: bs, k, acc => go xs bs k (x :: acc)
    | [], false :: _, _, _ => []
  if i = 0 then [] else go S B i []

/-- 3.4.3 Bitmap Triples of an ID graph: (Sp, Bp, So, Bo). -/
structure BitmapTriples where
  sp : List Nat
  bp : Bits
  so : List Nat
  bo : Bits
  deriving DecidableEq, Repr

def encodeBitmap (ord : StreamsOrder) (nFirst : Nat) (ts : List IdTriple) : BitmapTriples :=
  let (key, sec) := encodeCompact ord nFirst ts
  { sp := (toBitmap key).1, bp := (toBitmap key).2, so := (toBitmap sec).1,
    bo := (toBitmap sec).2 }

def decodeBitmap (ord : StreamsOrder) (b : BitmapTriples) : Option (List IdTriple) := do
  let key ← fromBitmap b.sp b.bp
  let sec ← fromBitmap b.so b.bo
  decodeCompact ord key sec

theorem decodeBitmap_eq (ord : StreamsOrder) (n : Nat) (ts : List IdTriple) :
    decodeBitmap ord (encodeBitmap ord n ts) =
      decodeCompact ord (encodeCompact ord n ts).1 (encodeCompact ord n ts).2 := by
  simp [decodeBitmap, encodeBitmap, fromBitmap_toBitmap]

/-! ## 3.4 Codifications -/

/-- 3.4: the three codifications given, plus any other URI. -/
inductive TriplesCodification where
  | plain | compact | bitmap
  | other (uri : String)
  deriving DecidableEq, Repr

/-- 3.4: "The codification by default MUST be interpreted as Bitmap Triples". -/
def TriplesCodification.ofOption : Option String → TriplesCodification
  | none => .bitmap
  | some u =>
    if u = triplesPlain then .plain else if u = triplesCompact then .compact
    else if u = triplesBitmap then .bitmap else .other u

theorem triples_default_bitmap : TriplesCodification.ofOption none = .bitmap := rfl

/-- Encoded triples data. -/
inductive TriplesData where
  | plain (bits : Bits)
  | compact (key sec : List Nat)
  | bitmap (b : BitmapTriples)
  deriving DecidableEq, Repr

/-- 3.4 encoder for each codification. -/
def encodeTriples (c : TriplesCodification) (cfg : PlainConfig) (ord : StreamsOrder)
    (nS nP nO : Nat) (ts : List IdTriple) : Option TriplesData :=
  match c with
  | .plain => some (.plain (encodePlain (cfg.widths nS nP nO) ts))
  | .compact =>
    let (k, s) := encodeCompact ord (ord.nFirst nS nP nO) ts
    some (.compact k s)
  | .bitmap => some (.bitmap (encodeBitmap ord (ord.nFirst nS nP nO) ts))
  | .other _ => none

def decodeTriples (cfg : PlainConfig) (ord : StreamsOrder) (nS nP nO : Nat) :
    TriplesData → Option (List IdTriple)
  | .plain bs => decodePlain (cfg.widths nS nP nO) bs
  | .compact k s => decodeCompact ord k s
  | .bitmap b => decodeBitmap ord b

/-! ## HDT encoder and decoder over a graph (Section 2, Figure 2) -/

/-- An HDT encoding of a graph: dictionary text and triples data. -/
structure Encoded where
  dictionary : List Char
  triples : TriplesData
  deriving DecidableEq, Repr

/-- The HDT encoder (Figure 2) with the default dictionary and a chosen layout. -/
def hdtEncode (c : TriplesCodification) (cfg : PlainConfig) (ord : StreamsOrder) (sep : Char)
    (L : Layout) (g : Graph) : Option Encoded := do
  let ts ← toIdTriples L g
  let t ← encodeTriples c cfg ord L.nSubjects L.nPredicates L.nObjects ts
  pure ⟨L.serialise sep, t⟩

/-- The HDT decoder (Figure 2): "getting the original full RDF document". -/
def hdtDecode (ops : IriOps) (dcfg : DictConfig) (cfg : PlainConfig) (ord : StreamsOrder)
    (e : Encoded) : Option Graph := do
  let (L, inv) ← parseDictionaryFlags ops dcfg e.dictionary
  let ts ← decodeTriples cfg ord L.nSubjects L.nPredicates L.nObjects e.triples
  ofIdTriples L inv ts

end Owl2Verify.SemWeb.Full.Hdt
