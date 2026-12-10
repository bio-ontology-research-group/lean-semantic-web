import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Regimes

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Instances

  Concrete instances of the parameters, used only for the validation examples:
  * `simpleRelation`: simple entailment (RDF Semantics 2004 §2, via the
    Interpolation Lemma) packaged as an `EntailmentRelation`, with all the
    assumed properties proved;
  * `toyXsd`: a small XSD-like datatype map (xsd:decimal and integer-derived
    types; ranges of the bounded types and of xsd:nonNegativeInteger are NOT
    modelled), with XSD 1.1 canonical forms and the primitive type xsd:decimal
    as canonical datatype (§5.1 "For the XML Schema Datatypes one can, for
    example, use the primitive type as the canonical datatype").
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-! ## Simple entailment as an `EntailmentRelation` -/

theorem Term.inst_rename (σ : BNode → Term) (f : BNode → BNode) (t : Term) :
    (t.inst σ).rename f = t.inst (fun b => (σ b).rename f) := by
  cases t <;> rfl

theorem Triple.inst_rename (σ : BNode → Term) (f : BNode → BNode) (t : Triple) :
    (t.inst σ).rename f = t.inst (fun b => (σ b).rename f) := by
  cases t; simp [Triple.inst, Triple.rename, Term.inst_rename]

/-- Simple entailment: every graph is simply consistent. -/
def simpleRelation : EntailmentRelation where
  entails := simpleEntails
  consistent := fun _ => True
  inconsistent_entails := fun _ _ h => absurd trivial h
  subgraph := fun G H h => ⟨fun b => .bnode b, fun t ht => by
    have : t.inst (fun b => .bnode b) = t := by
      cases t with
      | mk s p o => cases s <;> cases p <;> cases o <;> rfl
    rw [this]; exact h t ht⟩
  mono := fun G G' H hsub ⟨σ, h⟩ => ⟨σ, fun t ht => hsub _ (h t ht)⟩
  cut := fun G H t hg ⟨_, h1⟩ ⟨σ, h2⟩ => ⟨σ, fun u hu => by
    have := h2 u hu
    rcases List.mem_cons.mp this with h | h
    · have ht := h1 t (List.mem_singleton_self t)
      rw [Triple.inst_ground _ t hg] at ht
      rw [h]; exact ht
    · exact h⟩
  equiv_left := fun G G' H ⟨f, _, _, _, hs⟩ ⟨σ, h⟩ =>
    ⟨fun b => (σ b).rename f, fun t ht => by
      rw [← Triple.inst_rename]
      apply (hs _).mp
      simp only [Graph.rename, List.mem_map]
      exact ⟨_, h t ht, rfl⟩⟩

/-! ## A toy XSD datatype map -/

/-- Values of the decimal-based datatypes: sign, integer digits without leading
  zeros, fraction digits without trailing zeros (zero is unsigned). -/
structure DecVal where
  neg : Bool
  int : List Char
  frac : List Char
  deriving DecidableEq, Repr

def isDigit (c : Char) : Bool := decide ('0' ≤ c) && decide (c ≤ '9')

def stripSign : List Char → Bool × List Char
  | '+' :: r => (false, r)
  | '-' :: r => (true, r)
  | r => (false, r)

/-- Split off the maximal prefix of digits. -/
def takeDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: r => if isDigit c then ((c :: (takeDigits r).1), (takeDigits r).2) else ([], c :: r)

def normFrac (l : List Char) : List Char := (l.reverse.dropWhile (· = '0')).reverse

def mkVal (neg : Bool) (ip fp : List Char) : DecVal :=
  let i := ip.dropWhile (· = '0')
  let f := normFrac fp
  ⟨neg && !(i.isEmpty && f.isEmpty), i, f⟩

/-- XSD decimal lexical space `(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)` and value. -/
def parseDecimal (s : String) : Option DecVal :=
  let (neg, r) := stripSign s.toList
  match takeDigits r with
  | (ip, []) => if ip.isEmpty then none else some (mkVal neg ip [])
  | (ip, '.' :: fp) => if fp.all isDigit && !(ip.isEmpty && fp.isEmpty) then some (mkVal neg ip fp) else none
  | _ => none

/-- XSD integer lexical space `(\+|-)?[0-9]+` and value. -/
def parseInteger (s : String) : Option DecVal :=
  let (neg, r) := stripSign s.toList
  if !r.isEmpty && r.all isDigit then some (mkVal neg r []) else none

/-- XSD 1.1 canonical decimal: no leading zeros, no trailing fraction zeros,
  no decimal point for integral values (§5.2 "the canonical lexical form is: 100
  according to XSD 1.1"). -/
def canonDecimal (v : DecVal) : String :=
  String.ofList ((if v.neg then ['-'] else []) ++ (if v.int.isEmpty then ['0'] else v.int) ++
    (if v.frac.isEmpty then [] else '.' :: v.frac))

def mkDatatype (l2v : String → Option DecVal) (w : String) (hw : (l2v w).isSome = true) : Datatype DecVal where
  lexical := fun s => (l2v s).isSome = true
  value := fun v => ∃ s, l2v s = some v
  l2v := l2v
  l2v_dom := fun _ => Iff.rfl
  l2v_range := fun s v h => ⟨s, h⟩
  lexical_nonempty := ⟨w, hw⟩
  value_nonempty := by
    cases h : l2v w with
    | none => rw [h] at hw; cases hw
    | some v => exact ⟨v, w, h⟩

def dtDecimal : Datatype DecVal := mkDatatype parseDecimal "1" (by decide)
def dtInteger : Datatype DecVal := mkDatatype parseInteger "1" (by decide)

/-- The integer-derived datatypes (ranges not modelled). -/
def integerTypeNames : List String := ["integer", "long", "int", "short", "byte", "nonNegativeInteger"]

def toyMap : DatatypeMap DecVal where
  pairs := (xsd "decimal", dtDecimal) :: integerTypeNames.map fun n => (xsd n, dtInteger)
  nodup := by decide

/-- Canonical mapping of xsd:decimal, restricted to values on which it inverts
  the lexical-to-value mapping ("a prescribed subset of the inverse"). -/
def toyCanonOf (dt : IRI) (v : DecVal) : Option String :=
  if dt = xsd "decimal" ∧ parseDecimal (canonDecimal v) = some v then some (canonDecimal v) else none

def toyCanonDt (v : DecVal) : Option IRI :=
  if parseDecimal (canonDecimal v) = some v then some (xsd "decimal") else none

theorem toyMap_lookup_decimal : toyMap.lookup (xsd "decimal") = some dtDecimal := by
  simp [DatatypeMap.lookup, toyMap]

def toyXsd : CanonicalSetup DecVal where
  D := toyMap
  canonOf := toyCanonOf
  canonDt := toyCanonDt
  canonOf_inverse := fun dt v s h => by
    unfold toyCanonOf at h
    split at h
    · rename_i hc
      obtain ⟨hdt, hp⟩ := hc
      cases h
      exact ⟨dtDecimal, by rw [hdt]; exact toyMap_lookup_decimal, hp⟩
    · cases h
  canonDt_spec := fun v dc h => by
    unfold toyCanonDt at h
    split at h
    · rename_i hp
      cases h
      exact ⟨dtDecimal, toyMap_lookup_decimal, canonDecimal v, hp⟩
    · cases h

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
