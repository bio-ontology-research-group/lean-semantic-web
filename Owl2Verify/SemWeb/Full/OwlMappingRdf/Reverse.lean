/-
  Owl2Verify.SemWeb.Full.OwlMappingRdf.Reverse  -- part 3 of 4.

  Section 3 of the Mapping: from an RDF graph G to an OWL 2 ontology O_G (the results of steps
  CP 2.2 and CP 3.3 of the canonical parsing process of the Structural Specification).

  Executable, deterministic reading. The Mapping fixes the ORDER OF PHASES (3.1.1, Table 4,
  Table 5, Table 6, Table 7, Table 8, Table 9, Table 10, Tables 11-15, Table 17, Table 16, the
  annotation-assertion step, Table 18, emptiness) but not the order of matches inside a phase.
  This module tries the rows of each table in table order and, for each row, the candidate
  triples / nodes in graph order; the first match fires, its matched triples are removed
  ("Each time ... is matched, the matched triples are removed from G"), and the phase repeats
  until no row matches. This is the one-match-at-a-time reading (see the Observations in the
  coverage file and OWLRDF-2 of the earlier audit).

  Every phase is written as a list of ALL its possible single steps (`annStepAll`, `exprAll`,
  `annotatedAll`, `plainAll`, `t18All`: every row, every candidate, every match); the
  deterministic step is the first element. The order-free reading of the text (any match, in
  any order) is the relation `ParseRel` in `Order.lean`, built on the same lists.

  Fuel. Every matching step of Tables 10-18 removes at least its anchor triple, so a phase
  ends after at most |G| steps; every loop gets fuel |G| + 1 and reports `PErr.fuel` if it
  would need more (this never happens; it is a guard, not a semantic choice). Section 3.1.1
  (includes) is a loop over retrieved documents; its fuel is the parameter `importsFuel`.

  Parameters (things the Mapping delegates, see `Params`): document retrieval and RDF parsing
  of included documents (3.1.1), the declarations of imported documents and the built-in
  declarations (AllDecl, Structural Specification CP 3.1 / Table 5), and the value mapping of
  integer literals used by NN_INT(n).
-/
import Owl2Verify.SemWeb.Full.OwlMappingRdf.Forward

namespace Owl2Verify.SemWeb.Full.OwlMappingRdf

/-! ## Parameters -/

/-! ## NN_INT(n): "any literal whose value n is a nonnegative integer"

The value of a literal is fixed by the OWL 2 datatype map (Structural Specification Section 4),
which takes the integer and decimal datatypes from XML Schema Datatypes 1.1 Part 2 and defines
owl:real and owl:rational itself. Transcribed here (sources saved under
`semweb-audit-scratch/full/owl-mapping-rdf/complete/`, XSD 1.1 Part 2 Appendix E.1 and
Sections 3.4.13-3.4.25; Structural Specification Section 4.1):
* XSD E.1 `unsignedNoDecimalPtNumeral ::= digit+`, `noDecimalPtNumeral ::= ('+' | '-')?
  unsignedNoDecimalPtNumeral`, `fracFrag ::= digit+`, `unsignedDecimalPtNumeral ::=
  (unsignedNoDecimalPtNumeral '.' fracFrag?) | ('.' fracFrag)`, `decimalPtNumeral ::= ('+' |
  '-')? unsignedDecimalPtNumeral`, `decimalLexicalRep ::= decimalPtNumeral | noDecimalPtNumeral`;
* xsd:integer and the twelve datatypes derived from it: `pattern = [\-+]?[0-9]+` and the
  `minInclusive`/`maxInclusive` bounds of each (a lexical form whose value is outside the bounds
  is not in the lexical space);
* owl:rational (4.1): "numerator '/' denominator", numerator with the syntax of xsd:integer,
  denominator "a positive, nonzero integer with the syntax as specified for the xsd:integer
  datatype, not containing the plus sign"; value numerator / denominator;
* owl:real "does not directly provide any lexical forms"; xsd:double and xsd:float have value
  spaces disjoint from owl:real (4.2), so their values are not integers (Observation 17).
Whitespace collapsing (XSD `whiteSpace = collapse`) is not applied: an RDF literal's lexical
form is taken as it is. -/

/-- `unsignedNoDecimalPtNumeral ::= digit+` and its value (XSD 1.1 Part 2, E.1). -/
def digitsVal (l : List Char) : Option Nat :=
  if l.isEmpty then none else
  l.foldl (fun acc c => acc.bind fun a => if c.isDigit then some (a * 10 + (c.toNat - 48)) else none)
    (some 0)

/-- `noDecimalPtNumeral ::= ('+' | '-')? unsignedNoDecimalPtNumeral` and its value: the lexical
space of xsd:integer (3.4.13.1: "a finite-length sequence of one or more decimal digits
(#x30-#x39) with an optional leading sign"). -/
def noDecimalPtVal : List Char → Option Int
  | '+' :: r => (digitsVal r).map Int.ofNat
  | '-' :: r => (digitsVal r).map fun n => - Int.ofNat n
  | r => (digitsVal r).map Int.ofNat

/-- `unsignedDecimalPtNumeral` when its value is an integer: the integer part (possibly empty
before `.`), and a fraction part that is all zeros. `none` for non-numerals and for numerals
whose value is not an integer. -/
def unsignedDecimalIntVal (l : List Char) : Option Nat :=
  match l.span (· ≠ '.') with
  | (a, []) => digitsVal a
  | (a, _ :: f) =>
    if !(f.all Char.isDigit) then none
    else if a.isEmpty then
      -- `'.' fracFrag`: fracFrag must be non-empty
      if !f.isEmpty && f.all (· == '0') then some 0 else none
    else match digitsVal a with
      | some n => if f.all (· == '0') then some n else none
      | none => none

/-- `decimalLexicalRep` (the lexical space of xsd:decimal) when its value is an integer. -/
def decimalIntVal : List Char → Option Int
  | '+' :: r => (unsignedDecimalIntVal r).map Int.ofNat
  | '-' :: r => (unsignedDecimalIntVal r).map fun n => - Int.ofNat n
  | r => (unsignedDecimalIntVal r).map Int.ofNat

/-- owl:rational, `numerator '/' denominator`, when its value is an integer. -/
def rationalIntVal (l : List Char) : Option Int :=
  match l.span (· ≠ '/') with
  | (num, _ :: den) =>
    match noDecimalPtVal num, digitsVal den with
    | some n, some d =>
      if d = 0 then none else if n % Int.ofNat d = 0 then some (n / Int.ofNat d) else none
    | _, _ => none
  | (_, []) => none

/-! The xsd: integer datatypes of the OWL 2 datatype map. `xsdOther i` follows the order of the
list in `Syntax` (double, float, nonPositiveInteger, positiveInteger, negativeInteger, long, int,
short, byte, unsignedLong, unsignedInt, unsignedShort, unsignedByte, ...). -/
def xsdDouble : IRI := xsdOther 0
def xsdFloat : IRI := xsdOther 1
def xsdNonPositiveInteger : IRI := xsdOther 2
def xsdPositiveInteger : IRI := xsdOther 3
def xsdNegativeInteger : IRI := xsdOther 4
def xsdLong : IRI := xsdOther 5
def xsdInt : IRI := xsdOther 6
def xsdShort : IRI := xsdOther 7
def xsdByte : IRI := xsdOther 8
def xsdUnsignedLong : IRI := xsdOther 9
def xsdUnsignedInt : IRI := xsdOther 10
def xsdUnsignedShort : IRI := xsdOther 11
def xsdUnsignedByte : IRI := xsdOther 12

/-- XSD 1.1 Part 2, 3.4.13-3.4.25: xsd:integer and the datatypes derived from it, with their
`minInclusive` / `maxInclusive` facets (`none` = unbounded). -/
def integerTypes : List (IRI × Option Int × Option Int) :=
  [ (xsdInteger, none, none),
    (xsdNonPositiveInteger, none, some 0),
    (xsdNegativeInteger, none, some (-1)),
    (xsdLong, some (-9223372036854775808), some 9223372036854775807),
    (xsdInt, some (-2147483648), some 2147483647),
    (xsdShort, some (-32768), some 32767),
    (xsdByte, some (-128), some 127),
    (xsdNonNegativeInteger, some 0, none),
    (xsdUnsignedLong, some 0, some 18446744073709551615),
    (xsdUnsignedInt, some 0, some 4294967295),
    (xsdUnsignedShort, some 0, some 65535),
    (xsdUnsignedByte, some 0, some 255),
    (xsdPositiveInteger, some 1, none) ]

/-- Within optional bounds. -/
def inBounds (v : Int) (lo hi : Option Int) : Bool :=
  (match lo with | some l => decide (l ≤ v) | none => true) &&
  (match hi with | some h => decide (v ≤ h) | none => true)

/-- The value of a literal of the OWL 2 datatype map, when it is an integer (`none` when the
literal is ill-typed, has no numeric value in owl:real, or its value is not an integer). -/
def intValue : RLit → Option Int
  | .typed lex dt =>
    match integerTypes.find? (fun e => e.1 == dt) with
    | some (_, lo, hi) => (noDecimalPtVal lex.toList).bind fun v => if inBounds v lo hi then some v else none
    | none =>
      if dt = xsdDecimal then decimalIntVal lex.toList
      else if dt = owlRational then rationalIntVal lex.toList
      else none
  | .plain _ _ => none

/-- `NN_INT(n)` (Section 3): matches a literal "whose value n is a nonnegative integer". -/
def xsdNNInt (l : RLit) : Option Nat :=
  (intValue l).bind fun v => if 0 ≤ v then some v.toNat else none

/-- Default NN_INT value mapping: the full one above (this replaced, in the completion pass,
an earlier default that only read decimal digits of xsd:nonNegativeInteger and xsd:integer). -/
def defaultNNInt : RLit → Option Nat := xsdNNInt

/-- Structural Specification Table 5 ("Declarations of Built-In Entities"), which CP 3.1 adds
to AllDecl(D): owl:Thing, owl:Nothing, the top/bottom properties, rdfs:Literal, every datatype
of the OWL 2 datatype map, and the built-in annotation properties of Section 5.5. -/
def builtinDeclarations : List Entity :=
  [.cls owlThing, .cls owlNothing, .objProp owlTopObjectProperty, .objProp owlBottomObjectProperty,
   .dataProp owlTopDataProperty, .dataProp owlBottomDataProperty, .datatype rdfsLiteral,
   .datatype rdfPlainLiteral, .datatype rdfXMLLiteral, .datatype owlReal, .datatype owlRational,
   .datatype xsdBoolean, .datatype xsdNonNegativeInteger, .datatype xsdInteger,
   .datatype xsdDecimal, .datatype xsdString] ++
  (List.range 24).map (fun i => .datatype (xsdOther i)) ++
  [.annProp rdfsLabel, .annProp rdfsComment, .annProp rdfsSeeAlso, .annProp rdfsIsDefinedBy,
   .annProp owlDeprecated, .annProp owlVersionInfo, .annProp owlPriorVersion,
   .annProp owlBackwardCompatibleWith, .annProp owlIncompatibleWith]

/-- What the Mapping delegates to other specifications. -/
structure Params where
  /-- 3.1.1: "The document accessible from the IRI *:y is retrieved using the augmented
  retrieval process ... The document is parsed into an RDF graph G'." `none` = failure. -/
  retrieve : IRI → Option Graph := fun _ => none
  /-- Bound on the number of include steps of 3.1.1. -/
  importsFuel : Nat := 8
  /-- CP 3.1: Decl(D') of every document D' (directly or indirectly) imported. -/
  importedDecls : List Entity := []
  /-- CP 3.1: the built-in declarations (Structural Specification Table 5). -/
  builtinDecls : List Entity := builtinDeclarations
  /-- `NN_INT(n)`: "can be matched to any literal whose value n is a nonnegative integer". -/
  nnInt : RLit → Option Nat := defaultNNInt
  /-- Which transcription of the Section 3 list condition the list rows use: `false` = the
  fast structural check `matchSeq`, `true` = the literal one `matchSeqLit` (maximal pattern
  instances). They agree on well-formed lists, shared tails, crossing lists and cycles; they
  differ on a list entered from its middle (`Completion.suffix_differs`), where `matchSeq` is
  stricter. The literal one is slow under kernel evaluation, so it is not the default. -/
  literalLists : Bool := false

def defaultParams : Params := {}

/-! ## Graph helpers -/

/-- Objects `o` with `s p o .` in g. -/
def objs (g : Graph) (s : Node) (p : IRI) : List Node :=
  g.filterMap fun t => if t.s == s && t.p == .iri p then some t.o else none

/-- Subjects `x` with `x rdf:type K .` in g. -/
def typedAs (g : Graph) (k : IRI) : List Node :=
  g.filterMap fun t => if t.p == .iri rdfType && t.o == .iri k then some t.s else none

def isTyped (g : Graph) (x : Node) (k : IRI) : Bool := g.contains (tr x rdfType (.iri k))

def removeAll (g r : Graph) : Graph := g.filter fun t => !r.contains t

def gadd (g : Graph) (t : Triple) : Graph := if g.contains t then g else g ++ [t]

def nodeDedup : List Node → List Node
  | [] => []
  | x :: xs => let r := nodeDedup xs; if r.contains x then r else x :: r

/-- Blank nodes occurring as subjects (the candidates `_:x` of the expression tables). -/
def blankSubjects (g : Graph) : List Node :=
  nodeDedup (g.filterMap fun t => if t.s.isBlank then some t.s else none)

/-- All combinations of objects of `x` for the listed predicates (one object per predicate). -/
def pick (g : Graph) (x : Node) : List IRI → List (List Node)
  | [] => [[]]
  | p :: ps => (objs g x p).flatMap fun o => (pick g x ps).map (o :: ·)

/-! ## RDF lists (Table 3) -/

/-- Walk an RDF list from node `x`: every cell `_:xi` is a blank node with exactly one
`rdf:first` and one `rdf:rest` (a cell with two would admit two maximal matches), cells are
pairwise different ("all list variables _:xi and _:xj with i ≠ j MUST be matched to different
nodes"), and the walk ends in `rdf:nil`. Returns elements, cells, and the matched triples. -/
def listWalk (g : Graph) : Nat → Node → List Node → Option (List Node × List Node × Graph)
  | _, .iri i, _ => if i = rdfNil then some ([], [], []) else none
  | 0, _, _ => none
  | f + 1, .blank b, vis =>
    if vis.contains (.blank b) then none else
    match objs g (.blank b) rdfFirst, objs g (.blank b) rdfRest with
    | [y], [r] =>
      match listWalk g f r (.blank b :: vis) with
      | some (ys, cs, ts) =>
        some (y :: ys, .blank b :: cs, tr (.blank b) rdfFirst y :: tr (.blank b) rdfRest r :: ts)
      | none => none
    | _, _ => none
  | _, .lit _, _ => none

/-- `T(SEQ y1 ... yn)` matched at head `h` (Table 3, Section 3 list conditions): a fast
structural check. Besides the walk conditions: no cell other than the head is the object of any
triple except its predecessor's `rdf:rest`, and a blank head is not the object of an `rdf:rest`
triple. This rejects shared tails, crossing lists and cycles, the purposes the text gives for
"it MUST NOT be possible to match the list pattern to two maximal subsets of G such that some
list variable in the first pattern instance is matched to the same node as some (possibly
different) variable in the second pattern instance". It is a little stricter than that
condition (it also rejects a cell that is the object of a non-list triple); the literal
transcription is `matchSeqLit` below. (An earlier version of this comment claimed that a
literal reading rejects every list of length ≥ 2; review refuted that: a tail is not a
MAXIMAL instance, its triples being a proper subset of the whole list's.) -/
def matchSeq (g : Graph) (h : Node) : Option (List Node × Graph) :=
  match listWalk g (g.length + 1) h [] with
  | none => none
  | some (ys, cs, ts) =>
    if cs.drop 1 |>.all (fun c => (g.filter (·.o == c)).length == 1) then
      if h.isBlank && g.any (fun t => t.p == .iri rdfRest && t.o == h) then none else some (ys, ts)
    else none

/-! ### The list condition, literally

A list-pattern instance (Table 3) is a choice of cells `_:x1 ... _:xn` (blank nodes, pairwise
different) and elements `y1 ... yn` such that G contains `_:xi rdf:first yi` and
`_:xi rdf:rest _:x(i+1)` (`rdf:nil` for i = n). Instances are compared by their sets of triples;
an instance is MAXIMAL if no other instance has a strictly larger set of triples. -/

/-- One instance of the list pattern: elements, cells, triples. -/
abbrev ListInst := List Node × List Node × Graph

/-- All instances of the list pattern with main node `x` (every choice of `rdf:first` and
`rdf:rest` objects). Fuel |G| + 1 suffices: the cells are pairwise different and each contributes
its own `rdf:first` triple. -/
def listInsts (g : Graph) : Nat → Node → List Node → List ListInst
  | _, .iri i, _ => if i = rdfNil then [([], [], [])] else []
  | 0, _, _ => []
  | f + 1, .blank b, vis =>
    if vis.contains (.blank b) then [] else
    (objs g (.blank b) rdfFirst).flatMap fun y =>
      (objs g (.blank b) rdfRest).flatMap fun r =>
        (listInsts g f r (.blank b :: vis)).map fun (ys, cs, ts) =>
          (y :: ys, .blank b :: cs, tr (.blank b) rdfFirst y :: tr (.blank b) rdfRest r :: ts)
  | _, .lit _, _ => []

/-- Every instance of the list pattern in G (main nodes: the blank subjects of G). -/
def allListInsts (g : Graph) : List ListInst :=
  (blankSubjects g).flatMap fun b => listInsts g (g.length + 1) b []

/-- Same set of triples. -/
def ListInst.same (m1 m2 : ListInst) : Bool :=
  m1.2.2.all (m2.2.2.contains ·) && m2.2.2.all (m1.2.2.contains ·)

/-- `m2` has strictly more triples than `m1` (as sets). -/
def ListInst.strictlyInside (m1 m2 : ListInst) : Bool :=
  m1.2.2.all (m2.2.2.contains ·) && !m2.2.2.all (m1.2.2.contains ·)

/-- The maximal instances (no instance with a strictly larger set of triples). -/
def maximalListInsts (g : Graph) : List ListInst :=
  let all := allListInsts g
  all.filter fun m => !all.any (ListInst.strictlyInside m)

/-- Some list variable of `m1` is matched to the same node as some variable of `m2`. -/
def ListInst.shareCell (m1 m2 : ListInst) : Bool := m1.2.1.any (m2.2.1.contains ·)

/-- "it MUST NOT be possible to match the list pattern to two maximal subsets of G such that
some list variable in the first pattern instance is matched to the same node as some (possibly
different) variable in the second pattern instance", for the instance `m` being matched: two
different maximal instances that share a cell, one of which shares a cell with `m`
(Observation 18: the text does not say whether the two instances must be related to the list
being matched; this reading relates them). -/
def listViolation (g : Graph) (m : ListInst) : Bool :=
  let mx := maximalListInsts g
  mx.any fun m1 => m1.shareCell m && mx.any fun m2 => !m1.same m2 && m1.shareCell m2

/-- `T(SEQ y1 ... yn)` matched at `h`, literal transcription of Table 3 and the two Section 3
list conditions. Two or more instances with main node `h` are rejected: they extend to two
different maximal instances that both contain the cell `h`. -/
def matchSeqLit (g : Graph) (h : Node) : Option (List Node × Graph) :=
  match listInsts g (g.length + 1) h [] with
  | [m] => if listViolation g m then none else some (m.1, m.2.2)
  | _ => none

/-- The list matcher selected by `Params.literalLists`. -/
def seqMatch (P : Params) (g : Graph) (h : Node) : Option (List Node × Graph) :=
  if P.literalLists then matchSeqLit g h else matchSeq g h

/-- `x p T(SEQ ...)`: every object of `x p` that is a well-formed list on which `f` succeeds;
returns the result and the matched triples (the `x p head` triple and the list). -/
def withList {α : Type} (P : Params) (g : Graph) (x : Node) (p : IRI) (f : List Node → Option α) :
    List (α × Graph) :=
  (objs g x p).filterMap fun h =>
    match seqMatch P g h with
    | some (ys, ts) => (f ys).map fun a => (a, tr x p h :: ts)
    | none => none

/-- Option-valued map over a list (all or nothing). -/
def mapAll {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a, mapAll f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-! ## Literals, individuals, annotation values (inverse of the Table 1 literal rows) -/

/-- The structural literal of an RDF literal: inverse of `tLit` (the Mapping does not state
this direction; see Observations). -/
def rlitToLit : RLit → Literal
  | .plain s none => ⟨s ++ "@", rdfPlainLiteral⟩
  | .plain s (some l) => ⟨s ++ "@" ++ l, rdfPlainLiteral⟩
  | .typed l d => ⟨l, d⟩

def indOf : Node → Option Individual
  | .iri i => some (.named i)
  | .blank b => some (.anon b)
  | .lit _ => none

def avOf : Node → AnnValue
  | .iri i => .iri i
  | .blank b => .anon b
  | .lit l => .lit (rlitToLit l)

def asOf : Node → Option AnnSubject
  | .iri i => some (.iri i)
  | .blank b => some (.anon b)
  | .lit _ => none

def litOf : Node → Option Literal
  | .lit l => some (rlitToLit l)
  | _ => none

/-! ## Parse errors -/

inductive PErr where
  /-- Table 4: "It MUST be possible to match exactly one such pattern to G in exactly one
  way." `n` = number of candidate header nodes. -/
  | header (n : Nat)
  /-- Table 4: more than one `owl:versionIRI` triple (more than one way to match). -/
  | headerVersion
  /-- 3.2.1: "at most one of OPE(x), DPE(x), and AP(x) is defined" / "at most one of CE(x)
  and DR(x) is defined". -/
  | typing (x : Node)
  /-- 3.2.1: "the value of any of these functions for any x MUST NOT be redefined". -/
  | redefinition (x : Node)
  /-- Loop guard exhausted (phase number); never expected. -/
  | fuel (phase : Nat)
  /-- 3.2.5: "At the end of this process, the graph G MUST be empty." -/
  | nonEmpty (g : Graph)
deriving Repr

/-! ## The functions CE, DR, OPE, DPE, AP (Section 3.2.1) -/

/-- `CE(x)`, `DR(x)`, `OPE(x)`, `DPE(x)`, `AP(x)` as finite maps; absent = ε. -/
structure Maps where
  ce : List (Node × ClassExpr) := []
  dr : List (Node × DataRange) := []
  ope : List (Node × OPE) := []
  dpe : List (Node × IRI) := []
  ap : List (Node × IRI) := []

def lk {α : Type} (m : List (Node × α)) (x : Node) : Option α := (m.find? (·.1 == x)).map (·.2)

/-- An assignment `F(x) := v` for one of the five functions. -/
inductive Assign where
  | ce (c : ClassExpr)
  | dr (d : DataRange)
  | ope (p : OPE)
  | dpe (p : IRI)
  | ap (p : IRI)

/-- Perform an assignment, enforcing the two invariants of 3.2.1 and the no-redefinition
rule (assigning the SAME value again is not a change and is allowed). -/
def Maps.assign (m : Maps) (x : Node) : Assign → Except PErr Maps
  | .ce c => match lk m.ce x with
    | some c' => if SExp.beq (canonCE c) (canonCE c') then .ok m else .error (.redefinition x)
    | none => if (lk m.dr x).isSome then .error (.typing x) else .ok { m with ce := (x, c) :: m.ce }
  | .dr d => match lk m.dr x with
    | some d' => if SExp.beq (canonDR d) (canonDR d') then .ok m else .error (.redefinition x)
    | none => if (lk m.ce x).isSome then .error (.typing x) else .ok { m with dr := (x, d) :: m.dr }
  | .ope p => match lk m.ope x with
    | some p' => if p = p' then .ok m else .error (.redefinition x)
    | none => if (lk m.dpe x).isSome || (lk m.ap x).isSome then .error (.typing x)
              else .ok { m with ope := (x, p) :: m.ope }
  | .dpe p => match lk m.dpe x with
    | some p' => if p = p' then .ok m else .error (.redefinition x)
    | none => if (lk m.ope x).isSome || (lk m.ap x).isSome then .error (.typing x)
              else .ok { m with dpe := (x, p) :: m.dpe }
  | .ap p => match lk m.ap x with
    | some p' => if p = p' then .ok m else .error (.redefinition x)
    | none => if (lk m.ope x).isSome || (lk m.dpe x).isSome then .error (.typing x)
              else .ok { m with ap := (x, p) :: m.ap }

/-- Table 9: initialisation of CE, DR, OPE, DPE and AP from AllDecl(G). -/
def table9 (e : Entity) : Option (Node × Assign) :=
  match e with
  | .cls x => some (.iri x, .ce (.cls x))
  | .datatype x => some (.iri x, .dr (.datatype x))
  | .objProp x => some (.iri x, .ope (.op x))
  | .dataProp x => some (.iri x, .dpe x)
  | .annProp x => some (.iri x, .ap x)
  | .namedInd _ => none

def initMaps : List Entity → Maps → Except PErr Maps
  | [], m => .ok m
  | e :: es, m => match table9 e with
    | some (x, a) => match m.assign x a with
      | .ok m' => initMaps es m'
      | .error err => .error err
    | none => initMaps es m

/-! ## Parsing state -/

structure St where
  g : Graph
  m : Maps
  /-- ANN(x) (Section 3.2.2), absent = ∅. -/
  ann : List (Node × List Annotation)
  /-- The axioms of O_G found so far. -/
  axs : List Axiom

def annOf (s : St) (x : Node) : List Annotation := (lk s.ann x).getD []

/-- Extend ANN(x) with an annotation (a set: a structurally equal annotation is not added
twice). -/
def addAnn (ann : List (Node × List Annotation)) (x : Node) (a : Annotation) :
    List (Node × List Annotation) :=
  match lk ann x with
  | none => (x, [a]) :: ann
  | some as =>
    if as.any (annEquiv a) then ann
    else ann.map fun e => if e.1 == x then (x, as ++ [a]) else e

/-- Repeat a step until it no longer applies (with fuel). -/
def loop (phase : Nat) (step : St → Option (Except PErr St)) : Nat → St → Except PErr St
  | 0, s => match step s with
    | none => .ok s
    | some _ => .error (.fuel phase)
  | f + 1, s => match step s with
    | none => .ok s
    | some (.ok s') => loop phase step f s'
    | some (.error e) => .error e

/-! ## Section 3.1.1: resolving included RDF graphs -/

def Node.maxBlank : Node → Nat
  | .blank b => b + 1
  | _ => 0

def maxBlank (g : Graph) : Nat :=
  g.foldl (fun m t => max m (max t.s.maxBlank (max t.p.maxBlank t.o.maxBlank))) 0

def Node.shift (n : Nat) : Node → Node
  | .blank b => .blank (b + n)
  | x => x

/-- RDF merge (RDF Semantics): union after renaming the blank nodes of `h` apart from `g`. -/
def rdfMerge (g h : Graph) : Graph :=
  let n := maxBlank g
  h.foldl (fun acc t => gadd acc ⟨t.s.shift n, t.p.shift n, t.o.shift n⟩) g

/-- Pairs `(x, *:y)` with `x rdf:type owl:Ontology . x owl:imports *:y .` in g. -/
def importPairs (g : Graph) : List (Node × IRI) :=
  (typedAs g owlOntology).flatMap fun x =>
    (objs g x owlImports).filterMap fun z => z.asIRI.map fun y => (x, y)

/-- Section 3.1.1, applied "as long as the following rule is applicable": for a pair not yet
considered, retrieve and parse the document at `*:y`; if parsing succeeds and G' contains no
`z rdf:type owl:Ontology` triple, merge G' into G and remove `x owl:imports *:y`. -/
def resolveIncludes (P : Params) : Nat → List (Node × IRI) → Graph → Graph
  | 0, _, g => g
  | f + 1, done, g =>
    match (importPairs g).filter (fun p => !done.contains p) with
    | [] => g
    | (x, y) :: _ =>
      let g' := match P.retrieve y with
        | some h =>
          if (typedAs h owlOntology).isEmpty then
            rdfMerge (removeAll g [tr x owlImports (.iri y)]) h
          else g
        | none => g
      resolveIncludes P f ((x, y) :: done) g'

/-! ## Section 3.1.2: ontology header (Table 4) -/

/-- Candidate header nodes: `x rdf:type owl:Ontology` such that the pattern
`u w x . u rdf:type owl:Ontology . w rdf:type owl:OntologyProperty .` cannot be matched. -/
def headerCandidates (g : Graph) : List Node :=
  (typedAs g owlOntology).filter fun x =>
    x.isRes && !(g.any fun t => t.o == x && isTyped g t.s owlOntology && isTyped g t.p owlOntologyProperty)

/-- The parsed header: node x, version IRI, Imp(G), and the matched triples. -/
structure Header where
  x : Node
  version : Option IRI
  imports : List IRI
  matched : Graph

/-- Table 4, both rows (IRI header with optional version IRI; blank header without). -/
def parseHeader (g : Graph) : Except PErr Header :=
  match headerCandidates g with
  | [x] =>
    let imps := (objs g x owlImports).filterMap Node.asIRI
    let impT := imps.map fun z => tr x owlImports (.iri z)
    match x with
    | .iri _ =>
      match (objs g x owlVersionIRI).filterMap Node.asIRI with
      | [] => .ok ⟨x, none, imps, tr x rdfType (.iri owlOntology) :: impT⟩
      | [v] => .ok ⟨x, some v, imps, tr x rdfType (.iri owlOntology) :: tr x owlVersionIRI (.iri v) :: impT⟩
      | _ => .error .headerVersion
    | _ => .ok ⟨x, none, imps, tr x rdfType (.iri owlOntology) :: impT⟩
  | l => .error (.header l.length)

/-! ## Table 5: triples removed for backwards compatibility with OWL 1 DL -/

/-- A row of Table 5: if `x rdf:type Ki` for all `Ki ∈ types` (and, for the rdf:List row,
`x rdf:first y . x rdf:rest z .`), remove `x rdf:type R`. -/
structure T5Row where
  types : List IRI
  needsCell : Bool
  remove : IRI

def table5Rows : List T5Row :=
  [ ⟨[owlOntology], false, owlOntology⟩,
    ⟨[owlClass, rdfsClass], false, rdfsClass⟩,
    ⟨[rdfsDatatype, rdfsClass], false, rdfsClass⟩,
    ⟨[owlDataRange, rdfsClass], false, rdfsClass⟩,
    ⟨[owlRestriction, rdfsClass], false, rdfsClass⟩,
    ⟨[owlRestriction, owlClass], false, owlClass⟩,
    ⟨[owlObjectProperty, rdfProperty], false, rdfProperty⟩,
    ⟨[owlFunctionalProperty, rdfProperty], false, rdfProperty⟩,
    ⟨[owlInverseFunctionalProperty, rdfProperty], false, rdfProperty⟩,
    ⟨[owlTransitiveProperty, rdfProperty], false, rdfProperty⟩,
    ⟨[owlDatatypeProperty, rdfProperty], false, rdfProperty⟩,
    ⟨[owlAnnotationProperty, rdfProperty], false, rdfProperty⟩,
    ⟨[owlOntologyProperty, rdfProperty], false, rdfProperty⟩,
    ⟨[rdfList], true, rdfList⟩ ]

/-- Apply one row of Table 5 to every match in the current G. -/
def table5Row (g : Graph) (r : T5Row) : Graph :=
  let xs := nodeDedup (g.filterMap fun t => if t.p == .iri rdfType then some t.s else none)
  let hits := xs.filter fun x =>
    r.types.all (isTyped g x) &&
    (!r.needsCell || (!(objs g x rdfFirst).isEmpty && !(objs g x rdfRest).isEmpty))
  removeAll g (hits.map fun x => tr x rdfType (.iri r.remove))

/-- Table 5, rows in order. -/
def table5 (g : Graph) : Graph := table5Rows.foldl table5Row g

/-- The nodes `x` at which row `r` of Table 5 matches in `g`. -/
def table5Hits (g : Graph) (r : T5Row) : List Node :=
  (nodeDedup (g.filterMap fun t => if t.p == .iri rdfType then some t.s else none)).filter fun x =>
    r.types.all (isTyped g x) &&
    (!r.needsCell || (!(objs g x rdfFirst).isEmpty && !(objs g x rdfRest).isEmpty))

/-- Table 5 read without any order: "if the triple pattern from the left-hand side of Table 5 is
matched in G, then the triples on the right-hand side of Table 5 are removed from G", every row
matched against the same G and all the removals done at once. `table5` (rows in sequence) gives
the same graph on every check (`table5_order_irrelevant_*` in `Completion`). -/
def table5Simul (g : Graph) : Graph :=
  removeAll g (table5Rows.flatMap fun r => (table5Hits g r).map fun x => tr x rdfType (.iri r.remove))

/-! ## Table 6: additional declaration triples -/

/-- One pass of Table 6 over all matches: `*:x rdf:type owl:OntologyProperty` is replaced by
`*:x rdf:type owl:AnnotationProperty`; `*:x rdf:type owl:InverseFunctionalProperty` (resp.
Transitive, Symmetric) is replaced by itself plus `*:x rdf:type owl:ObjectProperty`. -/
def table6Once (g : Graph) : Graph :=
  let op := (typedAs g owlOntologyProperty).filter Node.isIRI
  let g1 := op.foldl (fun acc x => gadd (removeAll acc [tr x rdfType (.iri owlOntologyProperty)])
    (tr x rdfType (.iri owlAnnotationProperty))) g
  let objKinds := [owlInverseFunctionalProperty, owlTransitiveProperty, owlSymmetricProperty]
  objKinds.foldl (fun acc k =>
    ((typedAs acc k).filter Node.isIRI).foldl (fun acc2 x => gadd acc2 (tr x rdfType (.iri owlObjectProperty))) acc) g1

/-- "This matching phase stops when matching a pattern and replacing it as specified does not
change G." -/
def table6 : Nat → Graph → Graph
  | 0, g => g
  | f + 1, g => let g' := table6Once g; if Graph.sameSet g g' then g else table6 f g'

/-! ## Table 7 (Decl(G)) and Table 8 (RIND) -/

def declKinds : List (IRI × (IRI → Entity)) :=
  [(owlClass, .cls), (rdfsDatatype, .datatype), (owlObjectProperty, .objProp),
   (owlDatatypeProperty, .dataProp), (owlAnnotationProperty, .annProp),
   (owlNamedIndividual, .namedInd)]

/-- Table 7, all twelve rows: `*:x rdf:type K` and the owl:Axiom-reified form. The matched
triples are not removed. -/
def declOf (g : Graph) : List Entity :=
  (declKinds.flatMap fun (k, mk) => ((typedAs g k).filterMap Node.asIRI).map mk) ++
  (declKinds.flatMap fun (k, mk) =>
    ((typedAs g owlAxiom).filter Node.isBlank).flatMap fun x =>
      if g.contains (tr x owlAnnotatedProperty (.iri rdfType)) &&
         g.contains (tr x owlAnnotatedTarget (.iri k)) then
        ((objs g x owlAnnotatedSource).filterMap Node.asIRI).map mk
      else [])

/-- Table 8: RIND, the blank nodes typed owl:Axiom, owl:Annotation, owl:AllDisjointClasses,
owl:AllDisjointProperties, owl:AllDifferent or owl:NegativePropertyAssertion. -/
def rindOf (g : Graph) : List Node :=
  nodeDedup ([owlAxiom, owlAnnotation, owlAllDisjointClasses, owlAllDisjointProperties,
    owlAllDifferent, owlNegativePropertyAssertion].flatMap fun k => (typedAs g k).filter Node.isBlank)

/-! ## Table 10: parsing of annotations (Section 3.2.2) -/

/-- Blank nodes `_:w` with `_:w rdf:type K . _:w owl:annotatedSource s . _:w
owl:annotatedProperty p . _:w owl:annotatedTarget o .` for the triple `t = s p o`. -/
def reifiers (g : Graph) (kind : IRI) (t : Triple) : List Node :=
  (typedAs g kind).filter fun w => w.isBlank &&
    g.contains (tr w owlAnnotatedSource t.s) && g.contains (tr w owlAnnotatedProperty t.p) &&
    g.contains (tr w owlAnnotatedTarget t.o)

def reifTriples (w : Node) (kind : IRI) (t : Triple) : Graph :=
  [tr w rdfType (.iri kind), tr w owlAnnotatedSource t.s, tr w owlAnnotatedProperty t.p,
   tr w owlAnnotatedTarget t.o]

/-- Table 10, row 1: `x *:y xlt .` with AP(*:y) ≠ ε and no owl:Annotation node reifying it;
adds `Annotation( *:y xlt )` to ANN(x). -/
def annRow1All (s : St) : List (Except PErr St) :=
  s.g.filterMap fun t =>
    match t.p with
    | .iri y =>
      if t.s.isRes && (lk s.m.ap t.p).isSome && (reifiers s.g owlAnnotation t).isEmpty then
        some (.ok { s with g := removeAll s.g [t], ann := addAnn s.ann t.s (.mk [] y (avOf t.o)) })
      else none
    | _ => none

/-- Table 10 row 1, first match in graph order. -/
def annRow1 (s : St) : Option (Except PErr St) := (annRow1All s).head?

/-- Table 10, row 2: the triple plus an owl:Annotation node `_:w` reifying it, with
AP(*:y) ≠ ε and "no other triple in G contains _:w in subject or object position"; adds
`Annotation( ANN(_:w) *:y xlt )` to ANN(x). -/
def annRow2All (s : St) : List (Except PErr St) :=
  s.g.flatMap fun t =>
    match t.p with
    | .iri y =>
      if t.s.isRes && (lk s.m.ap t.p).isSome then
        (reifiers s.g owlAnnotation t).filterMap fun w =>
          let rt := reifTriples w owlAnnotation t
          if s.g.all (fun u => rt.contains u || (u.s != w && u.o != w)) then
            some (.ok { s with g := removeAll s.g (t :: rt),
                               ann := addAnn s.ann t.s (.mk (annOf s w) y (avOf t.o)) })
          else none
      else []
    | _ => []

/-- Table 10 row 2, first match in graph order. -/
def annRow2 (s : St) : Option (Except PErr St) := (annRow2All s).head?

/-- Every single-step outcome of Section 3.2.2 (every row, every match). -/
def annStepAll (s : St) : List (Except PErr St) := annRow1All s ++ annRow2All s

/-- One step of Section 3.2.2 (rows in table order, matches in graph order): the first element
of `annStepAll`. -/
def annStep (s : St) : Option (Except PErr St) := (annStepAll s).head?

/-! ## Tables 11-15: parsing of expressions (Section 3.2.4)

Every row returns ALL its matches for a candidate `_:x` (every choice of objects and list
heads), so that `exprAll` lists every possible single step; the deterministic parser takes the
first one. -/

/-- A row of Tables 11-15: given the candidate `_:x`, every possible assignment with its matched
triples. -/
abbrev ERow := Params → St → Node → List (Assign × Graph)

def ceOf (s : St) (x : Node) : Option ClassExpr := lk s.m.ce x
def drOf (s : St) (x : Node) : Option DataRange := lk s.m.dr x
def opeOf (s : St) (x : Node) : Option OPE := lk s.m.ope x
def dpeOf (s : St) (x : Node) : Option IRI := lk s.m.dpe x

/-- Table 11: `_:x owl:inverseOf *:y .` { OPE(_:x) = ε and OPE(*:y) ≠ ε } ↦
`ObjectInverseOf( OPE(*:y) )`. -/
def t11 : ERow := fun _ s x =>
  if (opeOf s x).isSome then [] else
  (objs s.g x owlInverseOf).filterMap fun y =>
    match y, opeOf s y with
    | .iri _, some (.op p) => some (.ope (.inv p), [tr x owlInverseOf y])
    | _, _ => none

/-- Rows `_:x rdf:type K . _:x p T(SEQ y1 ... yn) .` with a condition on the elements. -/
def seqRow (P : Params) (s : St) (x : Node) (k p : IRI) (f : List Node → Option Assign) :
    List (Assign × Graph) :=
  if isTyped s.g x k then
    (withList P s.g x p f).map fun (a, ts) => (a, tr x rdfType (.iri k) :: ts)
  else []

/-- Table 12 row 1: DataIntersectionOf (n ≥ 2, DR(yi) ≠ ε). -/
def t12a : ERow := fun P s x => seqRow P s x rdfsDatatype owlIntersectionOf fun ys =>
  if ys.length ≥ 2 then (mapAll (drOf s) ys).map (.dr ∘ .intersectionOf) else none
/-- Table 12 row 2: DataUnionOf. -/
def t12b : ERow := fun P s x => seqRow P s x rdfsDatatype owlUnionOf fun ys =>
  if ys.length ≥ 2 then (mapAll (drOf s) ys).map (.dr ∘ .unionOf) else none
/-- Table 12 row 3: DataComplementOf ({ DR(y) ≠ ε }). -/
def t12c : ERow := fun _ s x =>
  if isTyped s.g x rdfsDatatype then
    (objs s.g x owlDatatypeComplementOf).filterMap fun y => (drOf s y).map fun d =>
      (.dr (.complementOf d), [tr x rdfType (.iri rdfsDatatype), tr x owlDatatypeComplementOf y])
  else []
/-- Table 12 row 4: DataOneOf ({ n ≥ 1 }, elements literals). -/
def t12d : ERow := fun P s x => seqRow P s x rdfsDatatype owlOneOf fun ys =>
  if ys.length ≥ 1 then (mapAll litOf ys).map (.dr ∘ .oneOf) else none

/-- The facet triple `_:z *:w lt .` of a restriction cell: `_:z` must be blank with exactly one
triple as subject. -/
def facetOf (g : Graph) (z : Node) : Option ((IRI × Literal) × Triple) :=
  if !z.isBlank then none else
  match g.filter (·.s == z) with
  | [t] => match t.p, t.o with
    | .iri w, .lit l => some ((w, rlitToLit l), t)
    | _, _ => none
  | _ => none

/-- Table 12 row 5: DatatypeRestriction ({ DR(*:y) is a datatype }). -/
def t12e : ERow := fun P s x =>
  if !isTyped s.g x rdfsDatatype then [] else
  (objs s.g x owlOnDatatype).flatMap fun y =>
    match y, drOf s y with
    | .iri _, some (.datatype d) =>
      (withList P s.g x owlWithRestrictions fun zs =>
          if zs.length ≥ 1 then mapAll (facetOf s.g) zs else none).map fun (fs, ts) =>
        (.dr (.restriction d (fs.map (·.1))),
         [tr x rdfType (.iri rdfsDatatype), tr x owlOnDatatype y] ++ ts ++ fs.map (·.2))
    | _, _ => []

/-- Table 13 rows 1-4. -/
def t13a : ERow := fun P s x => seqRow P s x owlClass owlIntersectionOf fun ys =>
  if ys.length ≥ 2 then (mapAll (ceOf s) ys).map (.ce ∘ .intersectionOf) else none
def t13b : ERow := fun P s x => seqRow P s x owlClass owlUnionOf fun ys =>
  if ys.length ≥ 2 then (mapAll (ceOf s) ys).map (.ce ∘ .unionOf) else none
def t13c : ERow := fun _ s x =>
  if isTyped s.g x owlClass then
    (objs s.g x owlComplementOf).filterMap fun y => (ceOf s y).map fun c =>
      (.ce (.complementOf c), [tr x rdfType (.iri owlClass), tr x owlComplementOf y])
  else []
def t13d : ERow := fun P s x => seqRow P s x owlClass owlOneOf fun ys =>
  if ys.length ≥ 1 then
    (mapAll (fun y => y.asIRI.map Individual.named) ys).map (.ce ∘ .oneOf)
  else none

/-- Restriction rows: `_:x rdf:type owl:Restriction . _:x owl:onProperty y .` plus one object
for each predicate in `extra`; `f y zs` builds the expression (or fails). -/
def rRow (s : St) (x : Node) (onP : IRI) (extra : List IRI) (f : Node → List Node → Option Assign) :
    List (Assign × Graph) :=
  if !isTyped s.g x owlRestriction then [] else
  (objs s.g x onP).flatMap fun y =>
    (pick s.g x extra).filterMap fun zs =>
      (f y zs).map fun a =>
        (a, tr x rdfType (.iri owlRestriction) :: tr x onP y :: (extra.zip zs).map fun (p, z) => tr x p z)

/-- Table 13 rows 5-14 (object property restrictions). -/
def t13some : ERow := fun _ s x => rRow s x owlOnProperty [owlSomeValuesFrom] fun y zs =>
  match zs with | [z] => do let p ← opeOf s y; let c ← ceOf s z; pure (.ce (.objSome p c)) | _ => none
def t13all : ERow := fun _ s x => rRow s x owlOnProperty [owlAllValuesFrom] fun y zs =>
  match zs with | [z] => do let p ← opeOf s y; let c ← ceOf s z; pure (.ce (.objAll p c)) | _ => none
def t13hasValue : ERow := fun _ s x => rRow s x owlOnProperty [owlHasValue] fun y zs =>
  match zs with
  | [.iri a] => do let p ← opeOf s y; pure (.ce (.objHasValue p (.named a)))
  | _ => none
def t13hasSelf : ERow := fun _ s x => rRow s x owlOnProperty [owlHasSelf] fun y zs =>
  match zs with
  | [z] => if z = .lit (.typed "true" xsdBoolean) then do let p ← opeOf s y; pure (.ce (.objHasSelf p)) else none
  | _ => none
def t13minQ : ERow := fun P s x => rRow s x owlOnProperty [owlMinQualifiedCardinality, owlOnClass] fun y zs =>
  match zs with
  | [.lit l, z] => do let n ← P.nnInt l; let p ← opeOf s y; let c ← ceOf s z; pure (.ce (.objMinQ n p c))
  | _ => none
def t13maxQ : ERow := fun P s x => rRow s x owlOnProperty [owlMaxQualifiedCardinality, owlOnClass] fun y zs =>
  match zs with
  | [.lit l, z] => do let n ← P.nnInt l; let p ← opeOf s y; let c ← ceOf s z; pure (.ce (.objMaxQ n p c))
  | _ => none
def t13exactQ : ERow := fun P s x => rRow s x owlOnProperty [owlQualifiedCardinality, owlOnClass] fun y zs =>
  match zs with
  | [.lit l, z] => do let n ← P.nnInt l; let p ← opeOf s y; let c ← ceOf s z; pure (.ce (.objExactQ n p c))
  | _ => none
def t13min : ERow := fun P s x => rRow s x owlOnProperty [owlMinCardinality] fun y zs =>
  match zs with
  | [.lit l] => do let n ← P.nnInt l; let p ← opeOf s y; pure (.ce (.objMin n p))
  | _ => none
def t13max : ERow := fun P s x => rRow s x owlOnProperty [owlMaxCardinality] fun y zs =>
  match zs with
  | [.lit l] => do let n ← P.nnInt l; let p ← opeOf s y; pure (.ce (.objMax n p))
  | _ => none
def t13exact : ERow := fun P s x => rRow s x owlOnProperty [owlCardinality] fun y zs =>
  match zs with
  | [.lit l] => do let n ← P.nnInt l; let p ← opeOf s y; pure (.ce (.objExact n p))
  | _ => none

/-- Table 13 rows 15-25 (data property restrictions). -/
def t13dHasValue : ERow := fun _ s x => rRow s x owlOnProperty [owlHasValue] fun y zs =>
  match zs with
  | [.lit l] => do let p ← dpeOf s y; pure (.ce (.dataHasValue p (rlitToLit l)))
  | _ => none
def t13dSome : ERow := fun _ s x => rRow s x owlOnProperty [owlSomeValuesFrom] fun y zs =>
  match zs with | [z] => do let p ← dpeOf s y; let d ← drOf s z; pure (.ce (.dataSome [p] d)) | _ => none
/-- `_:x owl:onProperties T(SEQ y1 ... yn) . _:x owl:someValuesFrom z .` (n ≥ 1). -/
def onPropsRow (P : Params) (s : St) (x : Node) (q : IRI) (mk : List IRI → DataRange → ClassExpr) :
    List (Assign × Graph) :=
  if !isTyped s.g x owlRestriction then [] else
  (objs s.g x q).flatMap fun z =>
    match drOf s z with
    | some d =>
      (withList P s.g x owlOnProperties fun ys =>
          if ys.length ≥ 1 then mapAll (dpeOf s) ys else none).map fun (ps, ts) =>
        (.ce (mk ps d), tr x rdfType (.iri owlRestriction) :: tr x q z :: ts)
    | none => []
def t13dSomeN : ERow := fun P s x => onPropsRow P s x owlSomeValuesFrom .dataSome
def t13dAll : ERow := fun _ s x => rRow s x owlOnProperty [owlAllValuesFrom] fun y zs =>
  match zs with | [z] => do let p ← dpeOf s y; let d ← drOf s z; pure (.ce (.dataAll [p] d)) | _ => none
def t13dAllN : ERow := fun P s x => onPropsRow P s x owlAllValuesFrom .dataAll
def t13dMinQ : ERow := fun P s x => rRow s x owlOnProperty [owlMinQualifiedCardinality, owlOnDataRange] fun y zs =>
  match zs with
  | [.lit l, z] => do let n ← P.nnInt l; let p ← dpeOf s y; let d ← drOf s z; pure (.ce (.dataMinQ n p d))
  | _ => none
def t13dMaxQ : ERow := fun P s x => rRow s x owlOnProperty [owlMaxQualifiedCardinality, owlOnDataRange] fun y zs =>
  match zs with
  | [.lit l, z] => do let n ← P.nnInt l; let p ← dpeOf s y; let d ← drOf s z; pure (.ce (.dataMaxQ n p d))
  | _ => none
def t13dExactQ : ERow := fun P s x => rRow s x owlOnProperty [owlQualifiedCardinality, owlOnDataRange] fun y zs =>
  match zs with
  | [.lit l, z] => do let n ← P.nnInt l; let p ← dpeOf s y; let d ← drOf s z; pure (.ce (.dataExactQ n p d))
  | _ => none
def t13dMin : ERow := fun P s x => rRow s x owlOnProperty [owlMinCardinality] fun y zs =>
  match zs with
  | [.lit l] => do let n ← P.nnInt l; let p ← dpeOf s y; pure (.ce (.dataMin n p))
  | _ => none
def t13dMax : ERow := fun P s x => rRow s x owlOnProperty [owlMaxCardinality] fun y zs =>
  match zs with
  | [.lit l] => do let n ← P.nnInt l; let p ← dpeOf s y; pure (.ce (.dataMax n p))
  | _ => none
def t13dExact : ERow := fun P s x => rRow s x owlOnProperty [owlCardinality] fun y zs =>
  match zs with
  | [.lit l] => do let n ← P.nnInt l; let p ← dpeOf s y; pure (.ce (.dataExact n p))
  | _ => none

/-- Table 14 (OWL 1 DL data ranges): `owl:DataRange` + `owl:oneOf T(SEQ lt1 ... ltn)` (n ≥ 1),
and `owl:oneOf T(SEQ)` ↦ `DataComplementOf( rdfs:Literal )`. -/
def t14a : ERow := fun P s x => seqRow P s x owlDataRange owlOneOf fun ys =>
  if ys.length ≥ 1 then (mapAll litOf ys).map (.dr ∘ .oneOf) else none
def t14b : ERow := fun P s x => seqRow P s x owlDataRange owlOneOf fun ys =>
  if ys.isEmpty then some (.dr (.complementOf (.datatype rdfsLiteral))) else none

/-- Table 15 (OWL 1 DL class expressions). -/
def t15a : ERow := fun P s x => seqRow P s x owlClass owlUnionOf fun ys =>
  if ys.isEmpty then some (.ce (.cls owlNothing)) else none
def t15b : ERow := fun P s x => seqRow P s x owlClass owlUnionOf fun ys =>
  match ys with | [y] => (ceOf s y).map .ce | _ => none
def t15c : ERow := fun P s x => seqRow P s x owlClass owlIntersectionOf fun ys =>
  if ys.isEmpty then some (.ce (.cls owlThing)) else none
def t15d : ERow := fun P s x => seqRow P s x owlClass owlIntersectionOf fun ys =>
  match ys with | [y] => (ceOf s y).map .ce | _ => none
def t15e : ERow := fun P s x => seqRow P s x owlClass owlOneOf fun ys =>
  if ys.isEmpty then some (.ce (.cls owlNothing)) else none

/-- All rows of Tables 11, 12, 13, 14, 15 in document order. -/
def exprRows : List ERow :=
  [t11, t12a, t12b, t12c, t12d, t12e,
   t13a, t13b, t13c, t13d, t13some, t13all, t13hasValue, t13hasSelf, t13minQ, t13maxQ, t13exactQ,
   t13min, t13max, t13exact, t13dHasValue, t13dSome, t13dSomeN, t13dAll, t13dAllN,
   t13dMinQ, t13dMaxQ, t13dExactQ, t13dMin, t13dMax, t13dExact,
   t14a, t14b, t15a, t15b, t15c, t15d, t15e]

/-- Every single-step outcome of Section 3.2.4: every row, every blank candidate, every match.
"Each time a pattern is matched, the matched triples are removed from G." -/
def exprAll (P : Params) (s : St) : List (Except PErr St) :=
  exprRows.flatMap fun row => (blankSubjects s.g).flatMap fun x =>
    (row P s x).map fun (a, ts) =>
      match s.m.assign x a with
      | .ok m => .ok { s with g := removeAll s.g ts, m := m }
      | .error e => .error e

/-- One step of Section 3.2.4: first row (table order), first blank candidate (graph order),
first match. -/
def exprStep (P : Params) (s : St) : Option (Except PErr St) := (exprAll P s).head?

/-! ## Table 16: axioms without annotations (Section 3.2.5) -/

/-- A row of Table 16 (or 18). `main = true`: the anchor triple is the axiom's MAIN triple and
the returned graph lists the side triples (the RDF list of DisjointUnion, property chains and
HasKey). `main = false`: one of the rows for owl:AllDisjointClasses, owl:AllDisjointProperties,
owl:AllDifferent, owl:NegativePropertyAssertion; the anchor is `_:x rdf:type K` and the
returned graph lists the other matched triples; its annotations are ANN(_:x). `f` returns every
match for the anchor. -/
structure ARow where
  main : Bool
  f : Params → St → Triple → List (AxiomBody × Graph)

/-- Rows `x P y .` with a condition. -/
def bin (p : IRI) (f : St → Node → Node → Option AxiomBody) : ARow :=
  ⟨true, fun _ s t => if t.p == .iri p then ((f s t.s t.o).map (·, [])).toList else []⟩

/-- Rows `x rdf:type K .` with a condition on x. -/
def typ (k : IRI) (f : St → Node → Option AxiomBody) : ARow :=
  ⟨true, fun _ s t => if t.p == .iri rdfType && t.o == .iri k then ((f s t.s).map (·, [])).toList else []⟩

/-- Rows `x P T(SEQ y1 ... yn) .` -/
def seqAx (p : IRI) (f : St → Node → List Node → Option AxiomBody) : ARow :=
  ⟨true, fun P s t =>
    if t.p == .iri p then
      match seqMatch P s.g t.o with
      | some (ys, ts) => ((f s t.s ys).map (·, ts)).toList
      | none => []
    else []⟩

/-- Rows `_:x rdf:type K . _:x P T(SEQ y1 ... yn) .` (n ≥ 2). -/
def allRow (k p : IRI) (f : St → List Node → Option AxiomBody) : ARow :=
  ⟨false, fun P s t =>
    if t.p == .iri rdfType && t.o == .iri k && t.s.isBlank then
      withList P s.g t.s p fun ys => if ys.length ≥ 2 then f s ys else none
    else []⟩

def declRow (k : IRI) (mk : IRI → Entity) : ARow :=
  typ k fun _ x => x.asIRI.map fun i => .declaration (mk i)

/-- `_:x rdf:type owl:NegativePropertyAssertion . _:x owl:sourceIndividual w .
_:x owl:assertionProperty y . _:x owl:targetIndividual z .` / `owl:targetValue lt`. -/
def npaRow (target : IRI) (f : St → Node → Node → Node → Option AxiomBody) : ARow :=
  ⟨false, fun _ s t =>
    if t.p == .iri rdfType && t.o == .iri owlNegativePropertyAssertion && t.s.isBlank then
      (pick s.g t.s [owlSourceIndividual, owlAssertionProperty, target]).filterMap fun zs =>
        match zs with
        | [w, y, z] => (f s w y z).map fun b =>
            (b, [tr t.s owlSourceIndividual w, tr t.s owlAssertionProperty y, tr t.s target z])
        | _ => none
    else []⟩

/-- The HasKey partition: every yi has OPE or DPE defined (exactly one, by 3.2.1). -/
def keyPartition (s : St) : List Node → Option (List OPE × List IRI)
  | [] => some ([], [])
  | y :: ys => match keyPartition s ys with
    | none => none
    | some (os, ds) => match opeOf s y, dpeOf s y with
      | some p, _ => some (p :: os, ds)
      | none, some d => some (os, d :: ds)
      | none, none => none

def trueBool : Literal := ⟨"true", xsdBoolean⟩

/-- `x *:y z .` { OPE(*:y) ≠ ε } ↦ `ObjectPropertyAssertion( OPE(*:y) x z )`. -/
def opaRow : ARow :=
  ⟨true, fun _ s t =>
    match t.p with
    | .iri _ => ((opeOf s t.p).bind fun p => (indOf t.s).bind fun a => (indOf t.o).map fun b =>
        (.objectPropertyAssertion p a b, [])).toList
    | _ => []⟩

/-- `x *:y lt .` { DPE(*:y) ≠ ε } ↦ `DataPropertyAssertion( DPE(*:y) x lt )`. -/
def dpaRow : ARow :=
  ⟨true, fun _ s t =>
    match t.p, t.o with
    | .iri _, .lit l => ((dpeOf s t.p).bind fun p => (indOf t.s).map fun a =>
        (.dataPropertyAssertion p a (rlitToLit l), [])).toList
    | _, _ => []⟩

/-- Table 16, all 49 rows in document order. -/
def table16 : List ARow :=
  [ declRow owlClass .cls, declRow rdfsDatatype .datatype, declRow owlObjectProperty .objProp,
    declRow owlDatatypeProperty .dataProp, declRow owlAnnotationProperty .annProp,
    declRow owlNamedIndividual .namedInd,
    bin rdfsSubClassOf fun s x y => do let a ← ceOf s x; let b ← ceOf s y; pure (.subClassOf a b),
    bin owlEquivalentClass fun s x y => do let a ← ceOf s x; let b ← ceOf s y; pure (.equivalentClasses [a, b]),
    bin owlDisjointWith fun s x y => do let a ← ceOf s x; let b ← ceOf s y; pure (.disjointClasses [a, b]),
    allRow owlAllDisjointClasses owlMembers fun s ys => (mapAll (ceOf s) ys).map .disjointClasses,
    seqAx owlDisjointUnionOf fun s x ys =>
      match x with
      | .iri c => if ys.length ≥ 2 && (ceOf s x).isSome then (mapAll (ceOf s) ys).map (.disjointUnion c) else none
      | _ => none,
    bin rdfsSubPropertyOf fun s x y => do let a ← opeOf s x; let b ← opeOf s y; pure (.subObjectPropertyOf (.ope a) b),
    seqAx owlPropertyChainAxiom fun s x ys =>
      if ys.length ≥ 2 then do let ps ← mapAll (opeOf s) ys; let p ← opeOf s x; pure (.subObjectPropertyOf (.chain ps) p)
      else none,
    bin owlEquivalentProperty fun s x y => do let a ← opeOf s x; let b ← opeOf s y; pure (.equivalentObjectProperties [a, b]),
    bin owlPropertyDisjointWith fun s x y => do let a ← opeOf s x; let b ← opeOf s y; pure (.disjointObjectProperties [a, b]),
    allRow owlAllDisjointProperties owlMembers fun s ys => (mapAll (opeOf s) ys).map .disjointObjectProperties,
    bin rdfsDomain fun s x y => do let a ← opeOf s x; let b ← ceOf s y; pure (.objectPropertyDomain a b),
    bin rdfsRange fun s x y => do let a ← opeOf s x; let b ← ceOf s y; pure (.objectPropertyRange a b),
    bin owlInverseOf fun s x y => do let a ← opeOf s x; let b ← opeOf s y; pure (.inverseObjectProperties a b),
    typ owlFunctionalProperty fun s x => (opeOf s x).map .functionalObjectProperty,
    typ owlInverseFunctionalProperty fun s x => (opeOf s x).map .inverseFunctionalObjectProperty,
    typ owlReflexiveProperty fun s x => (opeOf s x).map .reflexiveObjectProperty,
    typ owlIrreflexiveProperty fun s x => (opeOf s x).map .irreflexiveObjectProperty,
    typ owlSymmetricProperty fun s x => (opeOf s x).map .symmetricObjectProperty,
    typ owlAsymmetricProperty fun s x => (opeOf s x).map .asymmetricObjectProperty,
    typ owlTransitiveProperty fun s x => (opeOf s x).map .transitiveObjectProperty,
    bin rdfsSubPropertyOf fun s x y => do let a ← dpeOf s x; let b ← dpeOf s y; pure (.subDataPropertyOf a b),
    bin owlEquivalentProperty fun s x y => do let a ← dpeOf s x; let b ← dpeOf s y; pure (.equivalentDataProperties [a, b]),
    bin owlPropertyDisjointWith fun s x y => do let a ← dpeOf s x; let b ← dpeOf s y; pure (.disjointDataProperties [a, b]),
    allRow owlAllDisjointProperties owlMembers fun s ys => (mapAll (dpeOf s) ys).map .disjointDataProperties,
    bin rdfsDomain fun s x y => do let a ← dpeOf s x; let b ← ceOf s y; pure (.dataPropertyDomain a b),
    bin rdfsRange fun s x y => do let a ← dpeOf s x; let b ← drOf s y; pure (.dataPropertyRange a b),
    typ owlFunctionalProperty fun s x => (dpeOf s x).map .functionalDataProperty,
    bin owlEquivalentClass fun s x y =>
      match x, drOf s x, drOf s y with
      | .iri _, some (.datatype d), some r => some (.datatypeDefinition d r)
      | _, _, _ => none,
    seqAx owlHasKey fun s x ys => do
      let c ← ceOf s x
      let (os, ds) ← keyPartition s ys
      if os.length + ds.length ≥ 1 then pure (.hasKey c os ds) else none,
    bin owlSameAs fun _ x y => do let a ← indOf x; let b ← indOf y; pure (.sameIndividual [a, b]),
    bin owlDifferentFrom fun _ x y => do let a ← indOf x; let b ← indOf y; pure (.differentIndividuals [a, b]),
    allRow owlAllDifferent owlMembers fun _ ys => (mapAll indOf ys).map .differentIndividuals,
    allRow owlAllDifferent owlDistinctMembers fun _ ys => (mapAll indOf ys).map .differentIndividuals,
    bin rdfType fun s x y => do let c ← ceOf s y; let a ← indOf x; pure (.classAssertion c a),
    opaRow,
    npaRow owlTargetIndividual fun s w y z => do
      let p ← opeOf s y; let a ← indOf w; let b ← indOf z; pure (.negativeObjectPropertyAssertion p a b),
    dpaRow,
    npaRow owlTargetValue fun s w y z => do
      let p ← dpeOf s y; let a ← indOf w; let l ← litOf z; pure (.negativeDataPropertyAssertion p a l),
    typ owlDeprecatedClass fun _ x => x.asIRI.map fun i =>
      .annotationAssertion owlDeprecated (.iri i) (.lit trueBool),
    typ owlDeprecatedProperty fun _ x => x.asIRI.map fun i =>
      .annotationAssertion owlDeprecated (.iri i) (.lit trueBool),
    bin rdfsSubPropertyOf fun s x y => match x, y with
      | .iri _, .iri _ => do let a ← lk s.m.ap x; let b ← lk s.m.ap y; pure (.subAnnotationPropertyOf a b)
      | _, _ => none,
    bin rdfsDomain fun s x y => match x, y with
      | .iri _, .iri u => do let a ← lk s.m.ap x; pure (.annotationPropertyDomain a u)
      | _, _ => none,
    bin rdfsRange fun s x y => match x, y with
      | .iri _, .iri u => do let a ← lk s.m.ap x; pure (.annotationPropertyRange a u)
      | _, _ => none ]

/-- Table 17: one annotated axiom. `s *:p xlt .` with an owl:Axiom node `_:x` reifying it, the
triple being "the main triple of an axiom according to Table 16" whose side triples are in G;
the axiom gets the annotations ANN(_:x). -/
def annotatedAll (P : Params) (s : St) : List (Except PErr St) :=
  ((typedAs s.g owlAxiom).filter Node.isBlank).flatMap fun w =>
    (pick s.g w [owlAnnotatedSource, owlAnnotatedProperty, owlAnnotatedTarget]).flatMap fun zs =>
      match zs with
      | [a, .iri p, o] =>
        let t := tr a p o
        if s.g.contains t then
          (table16.filter (·.main)).flatMap fun row =>
            (row.f P s t).map fun (b, side) =>
              .ok { s with g := removeAll s.g (t :: reifTriples w owlAxiom t ++ side),
                           axs := s.axs ++ [⟨annOf s w, b⟩] }
        else []
      | _ => []

/-- Table 17, first match (owl:Axiom nodes in graph order, rows in table order). -/
def annotatedStep (P : Params) (s : St) : Option (Except PErr St) := (annotatedAll P s).head?

/-- Table 16: every single-step outcome (every row, every anchor triple, every match). -/
def plainAll (P : Params) (s : St) : List (Except PErr St) :=
  table16.flatMap fun row => s.g.flatMap fun t =>
    (row.f P s t).map fun (b, side) =>
      .ok { s with g := removeAll s.g (t :: side),
                   axs := s.axs ++ [⟨if row.main then [] else annOf s t.s, b⟩] }

/-- Table 16: one axiom without annotations (rows in order, anchors in graph order). -/
def plainStep (P : Params) (s : St) : Option (Except PErr St) := (plainAll P s).head?

/-- "Next, for each blank node or IRI x such that x ∉ RIND, and for each annotation
Annotation( annotation1 ... annotationn AP y ) ∈ ANN(x) ..., the following annotation assertion
is added to O_G: AnnotationAssertion( annotation1 ... annotationn AP x y )". `skip` lists
nodes to leave out (empty for the literal reading; see `parseWith`). -/
def annAssertions (rind skip : List Node) (ann : List (Node × List Annotation)) : List Axiom :=
  ann.reverse.flatMap fun (x, as) =>
    if rind.contains x || skip.contains x then [] else
    match asOf x with
    | some sb => as.map fun a => match a with
      | .mk inner ap v => ⟨inner, .annotationAssertion ap sb v⟩
    | none => []

/-- Table 18 (OWL 1 DL axioms), all nine rows. -/
def table18 : List ARow :=
  let eqv (s : St) (x : Node) (c : ClassExpr) : Option AxiomBody :=
    match x with
    | .iri _ => (ceOf s x).map fun cx => .equivalentClasses [cx, c]
    | _ => none
  [ bin owlComplementOf fun s x y => (ceOf s y).bind fun c => eqv s x (.complementOf c),
    seqAx owlUnionOf fun s x ys => if ys.isEmpty then eqv s x (.cls owlNothing) else none,
    seqAx owlUnionOf fun s x ys => match ys with | [y] => (ceOf s y).bind (eqv s x) | _ => none,
    seqAx owlUnionOf fun s x ys =>
      if ys.length ≥ 2 then (mapAll (ceOf s) ys).bind fun cs => eqv s x (.unionOf cs) else none,
    seqAx owlIntersectionOf fun s x ys => if ys.isEmpty then eqv s x (.cls owlThing) else none,
    seqAx owlIntersectionOf fun s x ys => match ys with | [y] => (ceOf s y).bind (eqv s x) | _ => none,
    seqAx owlIntersectionOf fun s x ys =>
      if ys.length ≥ 2 then (mapAll (ceOf s) ys).bind fun cs => eqv s x (.intersectionOf cs) else none,
    seqAx owlOneOf fun s x ys => if ys.isEmpty then eqv s x (.cls owlNothing) else none,
    seqAx owlOneOf fun s x ys =>
      if ys.length ≥ 1 then
        (mapAll (fun y => y.asIRI.map Individual.named) ys).bind fun as => eqv s x (.oneOf as)
      else none ]

/-- Table 18: every single-step outcome. -/
def t18All (P : Params) (s : St) : List (Except PErr St) :=
  table18.flatMap fun row => s.g.flatMap fun t =>
    (row.f P s t).map fun (b, side) =>
      .ok { s with g := removeAll s.g (t :: side), axs := s.axs ++ [⟨[], b⟩] }

/-- Table 18: one axiom (rows in order, anchors in graph order). -/
def t18Step (P : Params) (s : St) : Option (Except PErr St) := (t18All P s).head?

/-! ## The whole of Section 3 -/

/-- Everything the reverse mapping computes, for inspection by theorems. -/
structure Trace where
  header : Header
  decl : List Entity
  rind : List Node
  /-- G after Section 3.2.2 (annotations removed). -/
  afterAnn : Graph
  /-- The final state (G should be empty). -/
  final : St

/-- What Section 3 computes before the order-dependent phases, all of it fixed by the text:
3.1.1 (includes), Table 4 (header; "exactly one way"), Tables 5 and 6, Table 7 (Decl(G)) and
Table 9 (initial CE, DR, OPE, DPE, AP from AllDecl(G) = Decl(G) ∪ imported ∪ built-in, CP 3.1). -/
structure Prelude where
  header : Header
  g4 : Graph
  m : Maps

def prelude (P : Params) (g0 : Graph) : Except PErr Prelude :=
  -- 3.1.1
  let g1 := resolveIncludes P P.importsFuel [] g0
  -- 3.1.2, Table 4
  match parseHeader g1 with
  | .error e => .error e
  | .ok h =>
    let g2 := removeAll g1 h.matched
    -- Table 5, Table 6
    let g3 := table5 g2
    let g4 := table6 (g3.length + 1) g3
    -- 3.2.1, Table 9 from Table 7
    match initMaps (declOf g4 ++ P.importedDecls ++ P.builtinDecls) {} with
    | .error e => .error e
    | .ok m => .ok ⟨h, g4, m⟩

/-- The annotation-assertion step of 3.2.5 (after Table 16, before Table 18):
`AnnotationAssertion`s from ANN(x) for x ∉ RIND (Table 8). `skip`: see `runWith`. -/
def withAssertions (pr : Prelude) (skip : Bool) (s4 : St) : St :=
  { s4 with axs := s4.axs ++ annAssertions (rindOf pr.g4) (if skip then [pr.header.x] else []) s4.ann }

/-- Section 3 on G, up to (not including) the emptiness check. `skipHeaderAssertions`:
`false` = literal text (ANN of the header node also yields annotation assertions);
`true` = the reading that excludes the header node (see Observations). -/
def runWith (P : Params) (skipHeaderAssertions : Bool) (g0 : Graph) : Except PErr Trace :=
  match prelude P g0 with
  | .error e => .error e
  | .ok pr =>
    let fuel := pr.g4.length + 1
    -- 3.2.2, Table 10
    match loop 10 annStep fuel ⟨pr.g4, pr.m, [], []⟩ with
    | .error e => .error e
    | .ok s1 =>
    -- 3.2.4, Tables 11-15
    match loop 11 (exprStep P) fuel s1 with
    | .error e => .error e
    | .ok s2 =>
    -- 3.2.5: annotated axioms first (Table 17), then Table 16
    match loop 17 (annotatedStep P) fuel s2 with
    | .error e => .error e
    | .ok s3 =>
    match loop 16 (plainStep P) fuel s3 with
    | .error e => .error e
    | .ok s4 =>
    -- annotation assertions from ANN(x), x ∉ RIND; then Table 18
    match loop 18 (t18Step P) fuel (withAssertions pr skipHeaderAssertions s4) with
    | .error e => .error e
    | .ok s6 => .ok ⟨pr.header, declOf pr.g4, rindOf pr.g4, s1.g, s6⟩

/-- The ontology read off a final state (3.2.3: ANN of the header node gives the ontology
annotations; Table 4 gives the ontology IRI, version IRI and Imp(G)). -/
def ontologyOf (h : Header) (s : St) : Ontology :=
  ⟨h.x.asIRI, h.version, h.imports, annOf s h.x, s.axs⟩

/-- The ontology O_G, provided "At the end of this process, the graph G MUST be empty". -/
def parseWith (P : Params) (skipHeaderAssertions : Bool) (g0 : Graph) : Except PErr Ontology :=
  match runWith P skipHeaderAssertions g0 with
  | .error e => .error e
  | .ok tr =>
    if tr.final.g.isEmpty then .ok (ontologyOf tr.header tr.final)
    else .error (.nonEmpty tr.final.g)

/-- The reverse mapping of Section 3, literal reading, default parameters. -/
def parse (g : Graph) : Except PErr Ontology := parseWith defaultParams false g

/-- Leftover triples after the whole process (empty iff the emptiness condition holds). -/
def leftover (P : Params) (g : Graph) : Option Graph :=
  match runWith P false g with
  | .ok tr => some tr.final.g
  | .error _ => none

/-- Round-trip check: O_{T(O)} exists and is structurally equivalent to O. -/
def roundTrips (o : Ontology) : Bool :=
  match parse (T o) with
  | .ok o' => structEquiv o o'
  | .error _ => false

/-- Round trip in the reading that excludes the header node from annotation assertions. -/
def roundTripsSkipHeader (o : Ontology) : Bool :=
  match parseWith defaultParams true (T o) with
  | .ok o' => structEquiv o o'
  | .error _ => false

end Owl2Verify.SemWeb.Full.OwlMappingRdf
