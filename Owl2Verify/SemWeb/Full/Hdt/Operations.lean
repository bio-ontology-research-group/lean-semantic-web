import Owl2Verify.SemWeb.Full.Hdt.Triples

/-!
  Owl2Verify.SemWeb.Full.Hdt.Operations

  HDT (W3C Member Submission, 30 March 2011), Sections 6 and 7.

  * 6: `rank` and `select` over bit sequences (positions counted from 1, as in "S[1,i]"),
    `retrieve`, `binary_search`, and Algorithm 1 (Check&Find) transcribed line by line
    (`checkFindLiteral`). As written, its index arithmetic is off: the size computed in lines
    3 and 11 is two less than the length of the list, so the transcription misses triples of
    Example 6 (`Examples.lean`). `checkFind` is the same algorithm with the arithmetic that
    the prose explanation describes ("the size of the list is retrieved by locating its
    begin/end positions in Bp"); it is the one used for Section 7.
  * 6: alternative stream orders ("The algorithm MUST be modified for alternative
    representations"): the query triple is permuted in the same way as the stored triples.
  * 7: ASK and CONSTRUCT for the patterns (s,p,o), (s,?p,?o), (s,p,?o) answered by
    Algorithm 1, with their meaning over the ID graph.
-/

namespace Owl2Verify.SemWeb.Full.Hdt

/-! ## Section 6. rank / select -/

/-- 6: "rank_a(S,i): counts the occurrences of a symbol a ∈ {0,1} in S[1,i]." -/
def rank (a : Bool) (S : Bits) (i : Nat) : Nat := (S.take i).count a

/-- 6: "select_a(S,i): finds the i-th occurrence of symbol a ∈ {0,1} in S." The position,
counted from 1. `select a S 0 = 0` (the document uses `select1(Bp, s-1)` with `s = 1` and
does not define it; 0, the position before the first, is the reading that makes the formula
work). An occurrence that does not exist gives `S.length + 1`. -/
def select (a : Bool) (S : Bits) (i : Nat) : Nat :=
  if i = 0 then 0 else
  let rec go : Bits → Nat → Nat → Nat
    | [], _, pos => pos + 1
    | b :: bs, k, pos => if b = a then (if k = 1 then pos + 1 else go bs (k - 1) (pos + 1))
                         else go bs k (pos + 1)
  go S i 0

/-- `retrieve(S, start, size)`: `size` elements of `S` from position `start` (from 1). -/
def retrieve (S : List Nat) (start size : Nat) : List Nat := (S.drop (start - 1)).take size

/-- `binary_search(L, x)`: position of `x` in the sorted list `L`, counted from 1. Fuel is
the length plus one (the interval halves each step). -/
def binarySearch (L : List Nat) (x : Nat) : Option Nat :=
  let rec go : Nat → Nat → Nat → Option Nat
    | 0, _, _ => none
    | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        let v := L.getD mid 0
        if v = x then some (mid + 1)
        else if v < x then go fuel (mid + 1) hi
        else go fuel lo mid
      else none
  go (L.length + 1) 0 L.length

/-- A found position really holds the value. -/
theorem binarySearch_sound (L : List Nat) (x k : Nat) (h : binarySearch L x = some k) :
    L.getD (k - 1) 0 = x := by
  unfold binarySearch at h
  suffices H : ∀ fuel lo hi, binarySearch.go L x fuel lo hi = some k → L.getD (k - 1) 0 = x from
    H _ _ _ h
  intro fuel
  induction fuel with
  | zero => intro lo hi h; simp [binarySearch.go] at h
  | succ f ih =>
    intro lo hi h
    simp only [binarySearch.go] at h
    split at h
    · split at h
      · simp at h; subst h; simp_all
      · split at h
        · exact ih _ _ h
        · exact ih _ _ h
    · simp at h

/-! ## Algorithm 1, as written -/

/-- Result of Check&Find: `pseq` (the global position of `p`), the object list `Osp` ("This
operation does not just find the required triple (s,p,o), but also the triples (s,p,z)"),
and the position of `o` in it. -/
structure CheckFindResult where
  pseq : Nat
  osp : List Nat
  pos : Option Nat
  deriving DecidableEq, Repr

/-- 6 Algorithm 1, line by line:
```
 1: begin ← select1(Bp, s-1) + 2;
 2: end ← select1(Bp, s) - 1;
 3: sizePs ← end - begin;
 4: Ps ← retrieve(Sp, 1 + rank0(Bp, begin), sizePs);
 6: plist ← binary_search(Ps, p);
 7: pseq ← rank0(Bp, begin) + plist;
 9: begin ← select1(Bo, pseq - 1) + 2;
10: end ← select1(Bo, pseq) - 1;
11: sizeOsp ← end - begin;
12: Osp ← retrieve(So, 1 + rank0(Bo, begin), sizeOsp);
14: plist ← binary_search(Osp, o);
```
Arithmetic on natural numbers (truncated subtraction). A failed binary search in line 6 ends
the run with no result. -/
def checkFindLiteral (b : BitmapTriples) (s p o : Nat) : Option CheckFindResult := do
  let begin1 := select true b.bp (s - 1) + 2
  let end1 := select true b.bp s - 1
  let sizePs := end1 - begin1
  let ps := retrieve b.sp (1 + rank false b.bp begin1) sizePs
  let plist ← binarySearch ps p
  let pseq := rank false b.bp begin1 + plist
  let begin2 := select true b.bo (pseq - 1) + 2
  let end2 := select true b.bo pseq - 1
  let sizeOsp := end2 - begin2
  let osp := retrieve b.so (1 + rank false b.bo begin2) sizeOsp
  pure ⟨pseq, osp, binarySearch osp o⟩

/-! ## Algorithm 1, with the arithmetic of its explanation -/

/-- The i-th adjacency list located through rank/select: it occupies the positions strictly
between the (i-1)-th and the i-th 1-bit; the IDs before it are the 0-bits up to the
(i-1)-th 1-bit. Returns (number of IDs before the list, the list). -/
def locateList (S : List Nat) (B : Bits) (i : Nat) : Nat × List Nat :=
  let begin := select true B (i - 1) + 1
  let end_ := select true B i - 1
  let size := end_ + 1 - begin
  let before := rank false B (begin - 1)
  (before, retrieve S (1 + before) size)

/-- 6 Algorithm 1 with the begin/end/size/rank arithmetic described in the prose that follows
it ("the size of the list is retrieved by locating its begin/end positions in Bp ... seeks the
position where Ps begins in Sp (by using the rank0 operation)"). -/
def checkFind (b : BitmapTriples) (s p o : Nat) : Option CheckFindResult := do
  let (before, ps) := locateList b.sp b.bp s
  let plist ← binarySearch ps p
  let pseq := before + plist
  let (_, osp) := locateList b.so b.bo pseq
  pure ⟨pseq, osp, binarySearch osp o⟩

/-- The predicate list `Ps` of a subject (lines 1-4). -/
def predicateList (b : BitmapTriples) (s : Nat) : List Nat := (locateList b.sp b.bp s).2

/-- Found: the triple is in the structure. -/
def CheckFindResult.found (r : CheckFindResult) : Bool := r.pos.isSome

/-- 6: "The S-P-O Adjacency List order MUST be assumed. The algorithm MUST be modified for
alternative representations": for a structure built in order `ord`, permute the query triple
the same way. -/
def checkFindOrd (ord : StreamsOrder) (b : BitmapTriples) (t : IdTriple) :
    Option CheckFindResult :=
  let (a, c, d) := ord.perm t
  checkFind b a c d

/-! ## Section 7. HDT and SPARQL -/

/-- 7: the patterns Algorithm 1 answers: "(s,p,o), (s,?p,?o) and (s,p,?o)". -/
inductive Pattern where
  | spo (s p o : Nat)
  | sVarVar (s : Nat)
  | spVar (s p : Nat)
  deriving DecidableEq, Repr

/-- Meaning of a pattern: the triples it matches. -/
def Pattern.matches : Pattern → IdTriple → Bool
  | .spo s p o, t => t.s == s && t.p == p && t.o == o
  | .sVarVar s, t => t.s == s
  | .spVar s p, t => t.s == s && t.p == p

/-- SPARQL ASK over an ID graph (meaning; SPARQL is another specification, only these three
patterns are modelled). -/
def askSpec (g : List IdTriple) (q : Pattern) : Bool := g.any q.matches

/-- SPARQL CONSTRUCT with the WHERE pattern as template (meaning): the matching triples. -/
def constructSpec (g : List IdTriple) (q : Pattern) : List IdTriple := g.filter q.matches

/-- 7: "Algorithm 1 can response basic ASK queries of SPARQL for patterns (s,p,o), (s,?p,?o)
and (s,p,?o)." Lines 1-4 for (s,?p,?o), lines 1-12 for (s,p,?o), all of it for (s,p,o). -/
def askHdt (b : BitmapTriples) : Pattern → Bool
  | .spo s p o => match checkFind b s p o with
    | some r => r.found
    | none => false
  | .sVarVar s => !(predicateList b s).isEmpty
  | .spVar s p => match checkFind b s p 0 with
    | some r => !r.osp.isEmpty
    | none => false

/-- 7: "Algorithm 1 can response basic CONSTRUCT query of SPARQL for simple WHERE patterns
(s,p,o), (s,?p,?o) and (s,p,?o). The resultant is a RDF HDT graph." The resulting ID triples
(re-encoded with `encodeBitmap` they form an HDT graph). -/
def constructHdt (b : BitmapTriples) : Pattern → List IdTriple
  | .spo s p o => if askHdt b (.spo s p o) then [⟨s, p, o⟩] else []
  | .sVarVar s =>
    let (before, ps) := locateList b.sp b.bp s
    (List.range ps.length).flatMap (fun j =>
      let p := ps.getD j 0
      ((locateList b.so b.bo (before + j + 1)).2).map (fun o => ⟨s, p, o⟩))
  | .spVar s p => match checkFind b s p 0 with
    | some r => r.osp.map (fun o => ⟨s, p, o⟩)
    | none => []

/-- 7: "The response patterns vary for alternative representations": a pattern answered on a
structure in order `ord` (only for the fully bound pattern, by permutation). -/
def askHdtOrd (ord : StreamsOrder) (b : BitmapTriples) (t : IdTriple) : Bool :=
  match checkFindOrd ord b t with
  | some r => r.found
  | none => false

/-! ### 7: the response patterns for alternative representations -/

/-- A triple pattern over IDs: each position bound (`some id`) or a variable (`none`). -/
structure TPattern where
  s : Option Nat
  p : Option Nat
  o : Option Nat
  deriving DecidableEq, Repr

def TPattern.matches (q : TPattern) (t : IdTriple) : Bool :=
  q.s.all (· == t.s) && q.p.all (· == t.p) && q.o.all (· == t.o)

/-- The pattern seen in the order of the streams (first, second, third), as `StreamsOrder.perm`
does for triples. -/
def TPattern.perm (ord : StreamsOrder) (q : TPattern) : Option Nat × Option Nat × Option Nat :=
  match ord with
  | .SPO => (q.s, q.p, q.o) | .SOP => (q.s, q.o, q.p) | .PSO => (q.p, q.s, q.o)
  | .POS => (q.p, q.o, q.s) | .OPS => (q.o, q.p, q.s) | .OSP => (q.o, q.s, q.p)

/-- 7: "The S-P-O Adjacency List order MUST assumed. The response patterns vary for alternative
representations S-O-P, P-S-O, P-O-S, O-P-S and O-S-P Adj. List."  Algorithm 1 on a structure in
order `ord` answers the patterns that are (first, second, third), (first, second, ?) and
(first, ?, ?) in that order (for SPO: (s,p,o), (s,p,?o), (s,?p,?o)); any other pattern is not
answered (`none`). -/
def askHdtGen (ord : StreamsOrder) (b : BitmapTriples) (q : TPattern) : Option Bool :=
  match q.perm ord with
  | (some a, some c, some d) => some (match checkFind b a c d with
      | some r => r.found | none => false)
  | (some a, some c, none) => some (match checkFind b a c 0 with
      | some r => !r.osp.isEmpty | none => false)
  | (some a, none, none) => some (!(predicateList b a).isEmpty)
  | _ => none

/-- The CONSTRUCT answer of the same patterns, as ID triples in the original role order. -/
def constructHdtGen (ord : StreamsOrder) (b : BitmapTriples) (q : TPattern) :
    Option (List IdTriple) :=
  match q.perm ord with
  | (some a, some c, some d) => some (match checkFind b a c d with
      | some r => if r.found then [ord.unperm (a, c, d)] else [] | none => [])
  | (some a, some c, none) => some (match checkFind b a c 0 with
      | some r => r.osp.map (fun x => ord.unperm (a, c, x)) | none => [])
  | (some a, none, none) =>
    let (before, ps) := locateList b.sp b.bp a
    some ((List.range ps.length).flatMap (fun j =>
      let p := ps.getD j 0
      ((locateList b.so b.bo (before + j + 1)).2).map (fun o => ord.unperm (a, p, o))))
  | _ => none

end Owl2Verify.SemWeb.Full.Hdt
