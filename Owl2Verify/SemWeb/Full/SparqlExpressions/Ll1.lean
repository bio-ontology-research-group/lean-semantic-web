import Owl2Verify.SemWeb.Full.SparqlExpressions.Grammar
/-!
  SPARQL 1.1 Query Language, 19.8: "The SPARQL grammar is LL(1) when the rules with uppercased names
  are used as terminals."

  The productions [1]-[138] (`Gram.prod`) are checked for the LL(1) condition on the EBNF: the
  nullable nonterminals, FIRST and FOLLOW sets are computed as fixpoints, and every choice
  (alternative, optional part, repetition) is tested: the alternatives start with different
  terminals, and what may follow a skipped or repeated part does not start with a terminal that
  starts the part.  The terminals are the quoted strings (`Lit`) and the productions of [139]-[173]
  (`TokenKind`), as the sentence says.  Entry points: `QueryUnit` and `UpdateUnit`.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Gram

inductive Sym where
  | lit (l : Lit)
  | tk (k : TokenKind)
  | eof
  deriving DecidableEq, Repr

abbrev Fmap := List (NT × List Sym)

def Fmap.get (m : Fmap) (n : NT) : List Sym :=
  match m.find? (fun p => p.1 == n) with
  | some p => p.2
  | none => []

def dedupS : List Sym → List Sym
  | [] => []
  | x :: r => if r.contains x then dedupS r else x :: dedupS r

def interS (a b : List Sym) : List Sym := dedupS (a.filter (fun x => b.contains x))

def nullable (nu : List NT) : G → Bool
  | .eps => true
  | .lit _ => false
  | .tk _ => false
  | .nt n => nu.contains n
  | .seq a b => nullable nu a && nullable nu b
  | .alt a b => nullable nu a || nullable nu b
  | .opt _ => true
  | .star _ => true
  | .plus a => nullable nu a

def firstOf (nu : List NT) (fm : Fmap) : G → List Sym
  | .eps => []
  | .lit l => [.lit l]
  | .tk k => [.tk k]
  | .nt n => fm.get n
  | .seq a b => firstOf nu fm a ++ (if nullable nu a then firstOf nu fm b else [])
  | .alt a b => firstOf nu fm a ++ firstOf nu fm b
  | .opt a => firstOf nu fm a
  | .star a => firstOf nu fm a
  | .plus a => firstOf nu fm a

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

def nuStep (nu : List NT) : List NT := NT.all.filter (fun n => nullable nu (prod n))
def nullables : List NT := iter nuStep 40 []

def firstStepWith (nu : List NT) (fm : Fmap) : Fmap := NT.all.map (fun n => (n, dedupS (firstOf nu fm (prod n))))
def firstStep (fm : Fmap) : Fmap := firstStepWith nullables fm
def firstMap : Fmap := iter firstStep 40 (NT.all.map (fun n => (n, [])))

/-- The terminals that a continuation `F` adds to each nonterminal occurring in `g`. -/
def walk (nu : List NT) (fm : Fmap) : G → List Sym → List (NT × List Sym)
  | .eps, _ => []
  | .lit _, _ => []
  | .tk _, _ => []
  | .nt m, F => [(m, F)]
  | .seq a b, F => walk nu fm a (firstOf nu fm b ++ (if nullable nu b then F else [])) ++ walk nu fm b F
  | .alt a b, F => walk nu fm a F ++ walk nu fm b F
  | .opt a, F => walk nu fm a F
  | .star a, F => walk nu fm a (firstOf nu fm a ++ F)
  | .plus a, F => walk nu fm a (firstOf nu fm a ++ F)

def followInit (n : NT) : List Sym := if n == .QueryUnit || n == .UpdateUnit then [.eof] else []

def followStepWith (nu : List NT) (fm : Fmap) (fo : Fmap) : Fmap :=
  let cs := NT.all.flatMap (fun n => walk nu fm (prod n) (fo.get n))
  NT.all.map (fun m => (m, dedupS (followInit m ++ (cs.filter (fun p => p.1 == m)).flatMap (·.2))))
def followStep (fo : Fmap) : Fmap := followStepWith nullables firstMap fo
def followMap : Fmap := iter followStep 40 (NT.all.map (fun n => (n, followInit n)))

/-- The conflicts of the choices of `g`, given the terminals `F` that may follow `g`: each conflict
    is the kind of choice and the terminals involved. -/
def conflicts (nu : List NT) (fm : Fmap) : G → List Sym → List (String × List Sym)
  | .eps, _ => []
  | .lit _, _ => []
  | .tk _, _ => []
  | .nt _, _ => []
  | .seq a b, F => conflicts nu fm a (firstOf nu fm b ++ (if nullable nu b then F else [])) ++ conflicts nu fm b F
  | .alt a b, F =>
    let fa := firstOf nu fm a
    let fb := firstOf nu fm b
    (if (interS fa fb).isEmpty then [] else [("alt first/first", interS fa fb)]) ++
    (if nullable nu a && nullable nu b then [("alt both nullable", [])] else []) ++
    (if nullable nu a && !(interS fb F).isEmpty then [("alt first/follow", interS fb F)] else []) ++
    (if nullable nu b && !(interS fa F).isEmpty then [("alt first/follow", interS fa F)] else []) ++
    conflicts nu fm a F ++ conflicts nu fm b F
  | .opt a, F =>
    (if !(interS (firstOf nu fm a) F).isEmpty then [("opt first/follow", interS (firstOf nu fm a) F)] else []) ++
    (if nullable nu a then [("opt nullable body", [])] else []) ++ conflicts nu fm a F
  | .star a, F =>
    (if !(interS (firstOf nu fm a) F).isEmpty then [("star first/follow", interS (firstOf nu fm a) F)] else []) ++
    (if nullable nu a then [("star nullable body", [])] else []) ++ conflicts nu fm a (firstOf nu fm a ++ F)
  | .plus a, F =>
    (if !(interS (firstOf nu fm a) F).isEmpty then [("plus first/follow", interS (firstOf nu fm a) F)] else []) ++
    (if nullable nu a then [("plus nullable body", [])] else []) ++ conflicts nu fm a (firstOf nu fm a ++ F)

/-- All conflicts of the grammar for given nullable, FIRST and FOLLOW data, with the nonterminal in
    whose production they occur. -/
def ll1ConflictsWith (nu : List NT) (fm fo : Fmap) : List (NT × String × List Sym) :=
  NT.all.flatMap (fun n => (conflicts nu fm (prod n) (fo.get n)).map (fun c => (n, c.1, c.2)))

/-- Every list of `a` is contained in the corresponding list of `b`. -/
def Fmap.sub (a b : Fmap) : Bool := NT.all.all (fun n => (a.get n).all (fun x => (b.get n).contains x))

/-- The data are closed under the defining equations (so they contain the least fixpoints: any
    conflict of the exact sets is a conflict of the data). -/
def closedData (nu : List NT) (fm fo : Fmap) : Bool :=
  (nuStep nu).all (fun n => nu.contains n) && Fmap.sub (firstStepWith nu fm) fm &&
  Fmap.sub (followStepWith nu fm fo) fo

