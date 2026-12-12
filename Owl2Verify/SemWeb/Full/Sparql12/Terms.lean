/-!
  Owl2Verify.SemWeb.Full.Sparql12.Terms

  SPARQL 1.2 Query Language (W3C Working Draft 11 December 2026), the parts that are NEW or
  CHANGED relative to SPARQL 1.1: RDF terms with triple terms and base direction (1.2.4, 17.1),
  query variables, nested triple patterns (18.1.3), "free of blank nodes" (18.1.3, 18.1.4),
  property path patterns with triple-pattern endpoints (18.1.5), solution mappings (18.1.6),
  datasets whose graph names may be blank nodes (18.1.1), multiplicity (18.4), compatibility and
  merge (18.4), instantiation mu(B) and the new blank-node-free BGP evaluation (18.4.1).

  Small definitions (IRI wrapper, `BaseDir`, `Literal`, ASCII lower-casing, the inductive RDF 1.2
  triple condition) are copied from `Owl2Verify/SemWeb/Full/Rdf12/Concepts.lean`, which is not
  imported.  Blank nodes carry a string label here (results formats print labels).

  Modelling conventions (whole module):
  * errors of expression evaluation are `none` (`Option Term`);
  * multisets of solution mappings are lists, multiplicity is `List.count`;
  * solution mappings are association lists kept sorted by variable name (`Mu.insert`), so that
    equal partial functions are equal lists (`Mu.Canon`).
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## 1.2.4 Terminology: terms defined in RDF 1.2 Concepts -/

/-- An IRI (absolute; the IRI grammar of RFC 3987 is not checked: parameter of RDF Concepts). -/
structure Iri where
  val : String
  deriving DecidableEq, Repr

def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def rdfI (n : String) : Iri := ⟨rdfNS ++ n⟩
def xsdI (n : String) : Iri := ⟨xsdNS ++ n⟩
def rdfLangString : Iri := rdfI "langString"
/-- `rdf:dirLangString`, the datatype of directional language-tagged strings (new). -/
def rdfDirLangString : Iri := rdfI "dirLangString"
/-- `rdf:reifies` (new), the predicate of reifying triples (4.3.1). -/
def rdfReifies : Iri := rdfI "reifies"
def rdfType : Iri := rdfI "type"
def xsdString : Iri := xsdI "string"
def xsdBoolean : Iri := xsdI "boolean"
def xsdInteger : Iri := xsdI "integer"
def xsdDecimal : Iri := xsdI "decimal"
def xsdFloat : Iri := xsdI "float"
def xsdDouble : Iri := xsdI "double"
def xsdDateTime : Iri := xsdI "dateTime"
def xsdDate : Iri := xsdI "date"

/-- 1.2.4 "base direction"; 2.3.1 "The base direction is restricted to either ltr or rtl. Unlike
a language tag, it is always lower case." -/
inductive BaseDir | ltr | rtl
  deriving DecidableEq, Repr

def BaseDir.toText : BaseDir → String
  | .ltr => "ltr"
  | .rtl => "rtl"

def BaseDir.ofText? : String → Option BaseDir
  | "ltr" => some .ltr
  | "rtl" => some .rtl
  | _ => none

/-- 1.2.4 "literal", "lexical form", "language tag", "base direction", "datatype IRI". -/
structure Literal where
  lex : String
  dt : Iri
  lang : Option String := none
  dir : Option BaseDir := none
  deriving DecidableEq, Repr

/-- "abc" is shorthand for "abc"^^xsd:string (17.4.3 Note; "Remove concepts of plain and simple
literals, in favor of explicit mentions of xsd:string", Appendix A). -/
def Literal.str (s : String) : Literal := { lex := s, dt := xsdString }
/-- "abc"@en: datatype rdf:langString (17.4.2.12 Note). -/
def Literal.langStr (s t : String) : Literal := { lex := s, dt := rdfLangString, lang := some t }
/-- "abc"@en--ltr: datatype rdf:dirLangString (17.4.2.12 Note). -/
def Literal.dirLangStr (s t : String) (d : BaseDir) : Literal :=
  { lex := s, dt := rdfDirLangString, lang := some t, dir := some d }
def Literal.typed (s : String) (d : Iri) : Literal := { lex := s, dt := d }

/-- ASCII lower-casing on code points (copied from Rdf12/Concepts, list form). -/
def lowerList (s : String) : List Char := s.toList.map Char.toLower

/-- RDF 1.2 Concepts literal term equality (used by 17.4.2.1 sameTerm "literals that are equal
as literal terms"): language tags compared ASCII case-insensitively. -/
def Literal.eqv (a b : Literal) : Bool :=
  a.lex == b.lex && a.dt == b.dt && a.lang.map lowerList == b.lang.map lowerList && a.dir == b.dir

/-- 1.2.4 / 17.1 "RDF term denotes the types IRI, literal, blank node, or triple term". The
constructor `tt s p o` is the triple term `<<( s p o )>>`. -/
inductive Term where
  | iri (i : Iri)
  | bnode (b : String)
  | lit (l : Literal)
  | tt (s p o : Term)
  deriving DecidableEq, Repr

namespace Term
def isIri : Term → Bool | .iri _ => true | _ => false
def isBnode : Term → Bool | .bnode _ => true | _ => false
def isLit : Term → Bool | .lit _ => true | _ => false
def isTT : Term → Bool | .tt .. => true | _ => false
def isIriOrBnode : Term → Bool | .iri _ => true | .bnode _ => true | _ => false
end Term

/-- 17.4.6.1 (and RDF 1.2 Concepts 3.1): "(subj, pred, obj) is an RDF triple (that is, subj is
an IRI or blank node; pred is an IRI; and obj is an IRI, triple term, blank node or literal)";
a triple term must itself be an RDF triple, recursively. -/
def Term.wfObj : Term → Bool
  | .tt s p o => s.isIriOrBnode && p.isIri && o.wfObj
  | _ => true

/-- An RDF triple in the RDF 1.2 sense (used for graphs and by TRIPLE). -/
def isRdfTriple (s p o : Term) : Bool := s.isIriOrBnode && p.isIri && o.wfObj

/-- 17.4.2.1 "the same RDF term": IRIs the same as IRIs, literals equal as literal terms, blank
nodes equal, triple terms pairwise the same term. -/
def Term.same : Term → Term → Bool
  | .iri a, .iri b => a == b
  | .lit a, .lit b => a.eqv b
  | .bnode a, .bnode b => a == b
  | .tt s p o, .tt s' p' o' => Term.same s s' && Term.same p p' && Term.same o o'
  | _, _ => false

/-- An RDF triple (graph element); graphs are finite lists of triples (sets up to order and
repetition). -/
abbrev Triple := Term × Term × Term
abbrev Graph := List Triple

/-- A graph is an RDF 1.2 graph if every triple is an RDF triple. -/
def Graph.wf (G : Graph) : Bool := G.all fun (s, p, o) => isRdfTriple s p o

/-! ## 18.1.1 RDF Dataset (changed: graph names may be blank nodes) -/

/-- 18.1.1 "{ G, (<u1>, G1), ... (<un>, Gn) } where G and each Gi are graphs, and each <ui> is
an IRI or blank node. Each <ui> is distinct." -/
structure Dataset where
  dflt : Graph
  named : List (Term × Graph)

def Dataset.wf (D : Dataset) : Prop :=
  (∀ p ∈ D.named, p.1.isIriOrBnode = true) ∧ (D.named.map Prod.fst).Nodup

def Dataset.graphNames (D : Dataset) : List Term := D.named.map Prod.fst

def Dataset.graphOf? (D : Dataset) (x : Term) : Option Graph := D.named.lookup x

/-! ## 18.1.2 Query variables -/

/-- 18.1.2 "a countably infinite set V that is disjoint from the set of all RDF terms". -/
structure Var where
  name : String
  deriving DecidableEq, Repr

/-! ## 18.1.3 Triple patterns (changed: nested triple patterns) -/

/-- 18.1.3: the positions of a triple pattern.  "If s is an RDF term, a variable, or a triple
pattern, p is an IRI or a variable, and o is an RDF term, a variable, or a triple pattern, then
(s, p, o) is a triple pattern."  `tp s p o` is a nested triple pattern; an inductive type
cannot contain itself, so "Triple patterns do not permit cycles" holds by construction. -/
inductive PNode where
  | term (t : Term)
  | var (v : Var)
  | tp (s p o : PNode)
  deriving DecidableEq, Repr

/-- 18.1.3 Triple Pattern (top level). -/
structure TriplePattern where
  s : PNode
  p : PNode
  o : PNode
  deriving DecidableEq, Repr

/-- "p is an IRI or a variable" (predicate restriction) and the same for nested patterns. -/
def PNode.isIriOrVar : PNode → Bool
  | .term (.iri _) => true
  | .var _ => true
  | _ => false

def PNode.wf : PNode → Bool
  | .tp s p o => s.wf && p.isIriOrVar && o.wf
  | _ => true

def TriplePattern.wf (t : TriplePattern) : Bool := t.s.wf && t.p.isIriOrVar && t.o.wf

/-- 18.1.3 "A triple pattern (s, p, o) is said to be free of blank nodes if neither s nor o is a
blank node."  Taken literally: only the top-level subject and object are inspected
(Observation 3). -/
def PNode.notBnode : PNode → Bool
  | .term (.bnode _) => false
  | _ => true

def TriplePattern.freeOfBnodes (t : TriplePattern) : Bool := t.s.notBnode && t.o.notBnode

/-- A deep variant: no blank node anywhere, including inside nested patterns and triple
terms.  This is what 18.3.2.2 ("all mentions of blank nodes ... are replaced") produces. -/
def Term.hasBnode : Term → Bool
  | .bnode _ => true
  | .tt s p o => s.hasBnode || p.hasBnode || o.hasBnode
  | _ => false

def PNode.hasBnode : PNode → Bool
  | .term t => t.hasBnode
  | .var _ => false
  | .tp s p o => s.hasBnode || p.hasBnode || o.hasBnode

def TriplePattern.deepFree (t : TriplePattern) : Bool :=
  !(t.s.hasBnode || t.p.hasBnode || t.o.hasBnode)

/-! ## 18.1.4 Basic graph patterns -/

/-- 18.1.4 "A Basic Graph Pattern is a set of Triple Patterns." -/
abbrev BGP := List TriplePattern

/-- 18.1.4 "free of blank nodes if all of its triple patterns are free of blank nodes". -/
def BGP.freeOfBnodes (B : BGP) : Bool := B.all TriplePattern.freeOfBnodes

/-- 18.3.1 "Variable occurrence within BGPs and paths includes variables that occur within
nested triple patterns." -/
def PNode.vars : PNode → List Var
  | .term _ => []
  | .var v => [v]
  | .tp s p o => s.vars ++ p.vars ++ o.vars

def TriplePattern.vars (t : TriplePattern) : List Var := t.s.vars ++ t.p.vars ++ t.o.vars
def BGP.vars (B : BGP) : List Var := B.flatMap TriplePattern.vars

/-! ## 18.1.6 Solution mappings -/

/-- 18.1.6 "a partial function mu : V -> T": association list, kept sorted by variable name. -/
abbrev Mu := List (Var × Term)

def Var.lt (a b : Var) : Bool := decide (a.name < b.name)

/-- Insert/overwrite a binding keeping the list sorted (canonical form). -/
def Mu.insert (v : Var) (t : Term) : Mu → Mu
  | [] => [(v, t)]
  | (w, u) :: r =>
      if v = w then (v, t) :: r
      else if Var.lt v w then (v, t) :: (w, u) :: r
      else (w, u) :: Mu.insert v t r

def Mu.ofList (l : List (Var × Term)) : Mu := l.foldr (fun (v, t) acc => Mu.insert v t acc) []

def Mu.app (μ : Mu) (v : Var) : Option Term := μ.lookup v

/-- 18.1.6 "The domain of mu, denoted by dom(mu)". -/
def Mu.dom (μ : Mu) : List Var := μ.map Prod.fst

/-- Canonical (sorted, duplicate free) mappings. -/
def Mu.canon : Mu → Bool
  | [] => true
  | [_] => true
  | (v, _) :: (w, u) :: r => Var.lt v w && Mu.canon ((w, u) :: r)

/-- 18.4 "Write mu0 for the mapping such that dom(mu0) is the empty set." -/
def mu0 : Mu := []

/-- 18.4 "Omega0 ... the multiset consisting of exactly the empty mapping mu0". -/
def Omega0 : List Mu := [mu0]

/-- 18.4 "Two solution mappings mu1 and mu2 are compatible if, for every variable v in dom(mu1)
and in dom(mu2), mu1(v) = mu2(v)" ("the same RDF term": structural equality, language tags
assumed normalised, Observation 1). -/
def compatible (μ1 μ2 : Mu) : Bool :=
  μ1.all fun (v, t) => match μ2.lookup v with | some u => t == u | none => true

/-- 18.4 "Write merge(mu1, mu2) for mu1 ∪ mu2". -/
def merge (μ1 μ2 : Mu) : Mu := μ1.foldr (fun (v, t) acc => Mu.insert v t acc) μ2

/-- 18.6 Project: "write Proj(mu, PV) to be the restriction of mu to variables in PV". -/
def Mu.restrict (μ : Mu) (vs : List Var) : Mu := μ.filter fun (v, _) => vs.contains v

/-- 18.4 Definition: Multiplicity, "multiplicity(mu | Omega)". -/
def multiplicity (μ : Mu) (Ω : List Mu) : Nat := Ω.count μ

/-! ## 18.4.1 Basic graph pattern matching (changed: free of blank nodes, multiplicity 1) -/

/-- 18.4.1 "mu(B) denotes the result of replacing every occurrence of variable v in B with
mu(v) for every variable v in dom(mu)".  A position whose variables are all bound becomes an RDF
term (a nested pattern becomes a triple term); an unbound variable gives `none`. -/
def PNode.inst (μ : Mu) : PNode → Option Term
  | .term t => some t
  | .var v => μ.lookup v
  | .tp s p o => do
      let a ← s.inst μ
      let b ← p.inst μ
      let c ← o.inst μ
      pure (.tt a b c)

def TriplePattern.inst (μ : Mu) (t : TriplePattern) : Option Triple := do
  let a ← t.s.inst μ
  let b ← t.p.inst μ
  let c ← t.o.inst μ
  pure (a, b, c)

/-- 18.4.1 Definition: Evaluation of a Basic Graph Pattern, the solution condition: "dom(mu) is
the set of all query variables in BGP and mu(BGP) ⊆ G". -/
def IsBgpSolution (B : BGP) (G : Graph) (μ : Mu) : Prop :=
  (∀ v, v ∈ μ.dom ↔ v ∈ B.vars) ∧ ∀ t ∈ B, ∃ tr, t.inst μ = some tr ∧ tr ∈ G

/-- Matching one position against a term, extending a partial solution. -/
def PNode.matchT : PNode → Term → Mu → Option Mu
  | .term t, u, μ => if t = u then some μ else none
  | .var v, u, μ =>
      match μ.lookup v with
      | some w => if w = u then some μ else none
      | none => some (Mu.insert v u μ)
  | .tp s p o, .tt a b c, μ => do
      let μ1 ← s.matchT a μ
      let μ2 ← p.matchT b μ1
      o.matchT c μ2
  | .tp .., _, _ => none

def TriplePattern.matchT (t : TriplePattern) (tr : Triple) (μ : Mu) : Option Mu := do
  let μ1 ← t.s.matchT tr.1 μ
  let μ2 ← t.p.matchT tr.2.1 μ1
  t.o.matchT tr.2.2 μ2

/-- Remove duplicates (a BGP result is a set: multiplicity 1 for every solution). -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: r => if a ∈ dedup r then dedup r else a :: dedup r

/-- Executable [[BGP]]_G: match the patterns left to right against G.  "If a basic graph
pattern is the empty set, then the result is Omega0." -/
def evalBGP (G : Graph) (B : BGP) : List Mu :=
  dedup (B.foldl (fun acc t => acc.flatMap fun μ => G.filterMap fun tr => t.matchT tr μ) Omega0)

theorem evalBGP_empty (G : Graph) : evalBGP G [] = Omega0 := rfl

theorem mem_dedup {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | b :: r => by
      unfold dedup
      by_cases h : b ∈ dedup r
      · simp only [h, ite_true, List.mem_cons]
        constructor
        · intro h1; exact Or.inr (mem_dedup.mp h1)
        · intro h1
          rcases h1 with h1 | h1
          · subst h1; exact h
          · exact mem_dedup.mpr h1
      · simp only [h, ite_false, List.mem_cons]
        constructor
        · intro h1; rcases h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (mem_dedup.mp h1)
        · intro h1; rcases h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (mem_dedup.mpr h1)

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ (l : List α), (dedup l).Nodup
  | [] => List.nodup_nil
  | b :: r => by
      unfold dedup
      by_cases h : b ∈ dedup r
      · simp only [h, ite_true]; exact nodup_dedup r
      · simp only [h, ite_false]; exact List.nodup_cons.mpr ⟨h, nodup_dedup r⟩

theorem count_le_one_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ a, l.count a ≤ 1
  | [], _, a => by simp
  | b :: r, h, a => by
      have hb : b ∉ r := (List.nodup_cons.mp h).1
      have hr := count_le_one_of_nodup (List.nodup_cons.mp h).2 a
      rw [List.count_cons]
      by_cases hab : b = a
      · subst hab
        have : r.count b = 0 := List.count_eq_zero_of_not_mem hb
        simp [this]
      · have : (b == a) = false := by simp [hab]
        simp [this, hr]

/-- 18.4.1: "multiplicity(mu | Omega) = 1 if mu is a solution ... = 0 if not": the executable
result has multiplicity at most 1 for every mapping. -/
theorem evalBGP_mult_le_one (G : Graph) (B : BGP) (μ : Mu) :
    multiplicity μ (evalBGP G B) ≤ 1 := by
  unfold multiplicity evalBGP
  exact count_le_one_of_nodup (nodup_dedup _) μ

/-! ## 18.1.5 Property paths and property path patterns (changed endpoints) -/

/-- 18.1.5 "A Property Path is a sequence of triples ... the object of ti is the same term as
the subject of ti+1" (unchanged, restated for 18.5). -/
def IsPropertyPath : List Triple → Prop
  | [] => True
  | [_] => True
  | t :: u :: r => t.2.2 = u.1 ∧ IsPropertyPath (u :: r)

/-- 18.2 "algebraic property path expression": Link(iri), NPS(I), Seq, Alt, Inv,
ZeroOrOnePath, ZeroOrMorePath, OneOrMorePath. -/
inductive PPE where
  | link (i : Iri)
  | nps (I : List Iri)
  | seq (a b : PPE)
  | alt (a b : PPE)
  | inv (a : PPE)
  | zeroOrOne (a : PPE)
  | zeroOrMore (a : PPE)
  | oneOrMore (a : PPE)
  deriving DecidableEq, Repr

/-- 18.2 "NPS(I) ... if I is a nonempty set of IRIs". -/
def PPE.wf : PPE → Bool
  | .nps I => !I.isEmpty
  | .seq a b | .alt a b => a.wf && b.wf
  | .inv a | .zeroOrOne a | .zeroOrMore a | .oneOrMore a => a.wf
  | .link _ => true

/-- 18.1.5 Definition: Property Path Pattern "(s, p, o) where s is an RDF term, a triple
pattern, or a variable" (new: triple pattern endpoints). -/
structure PathPattern where
  s : PNode
  p : PPE
  o : PNode
  deriving DecidableEq, Repr

/-- 18.2: in the algebraic syntax `Path(x, ppe, y)` "x is an IRI, a literal, a variable, or a
triple pattern" (blank nodes removed). -/
def PNode.isPathEndpoint : PNode → Bool
  | .term (.iri _) | .term (.lit _) | .var _ | .tp .. => true
  | _ => false

/-! ## 17.1 Operand data types (changed: "RDF term" includes triple terms, XSD 1.1) -/

/-- 17.1 "numeric denotes literals with datatypes xsd:integer, xsd:decimal, xsd:float, or
xsd:double" plus the listed derived types. -/
def numericDts : List Iri :=
  [xsdInteger, xsdDecimal, xsdFloat, xsdDouble] ++
  ["nonPositiveInteger", "negativeInteger", "long", "int", "short", "byte",
   "nonNegativeInteger", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte",
   "positiveInteger"].map xsdI

/-- 17.1: the kinds of RDF term, "IRI, literal, blank node, or triple term". -/
inductive TermKind | iri | literal | bnode | tripleTerm
  deriving DecidableEq, Repr

def Term.kind : Term → TermKind
  | .iri _ => .iri
  | .lit _ => .literal
  | .bnode _ => .bnode
  | .tt .. => .tripleTerm

/-! ## Small checks -/

example : isRdfTriple (.iri ⟨"s"⟩) (.iri ⟨"p"⟩)
    (.tt (.bnode "b") (.iri ⟨"q"⟩) (.lit (.str "x"))) = true := by decide
/-- 18.1.3 Note: "A triple pattern that has another triple pattern in its subject position will
fail to match on any RDF graph because an RDF triple cannot have a triple term in its subject
position": a triple-term subject is not an RDF triple. -/
example : isRdfTriple (.tt (.iri ⟨"a"⟩) (.iri ⟨"b"⟩) (.iri ⟨"c"⟩)) (.iri ⟨"p"⟩)
    (.iri ⟨"o"⟩) = false := by decide

/-- 17.4.2.1 examples (sameTerm), with the new triple-term and base-direction rows. -/
example : Term.same (.lit (.langStr "abc" "en")) (.lit (.langStr "abc" "EN")) = true := by decide
example : Term.same (.lit (.dirLangStr "abc" "en" .rtl)) (.lit (.langStr "abc" "en")) = false := by
  decide
example : Term.same (.lit (.langStr "abc" "en")) (.lit (.str "abc")) = false := by decide
example : Term.same (.lit (.typed "2" xsdInteger)) (.lit (.typed "02" xsdInteger)) = false := by
  decide
example : Term.same (.tt (.iri ⟨"s"⟩) (.iri ⟨"p"⟩) (.lit (.langStr "a" "EN")))
    (.tt (.iri ⟨"s"⟩) (.iri ⟨"p"⟩) (.lit (.langStr "a" "en"))) = true := by decide

/-- A pattern whose subject is a nested triple pattern never matches an RDF 1.2 graph (18.1.3
Note), checked on a small graph containing a triple term in object position. -/
example :
    evalBGP [(.iri ⟨"r"⟩, .iri rdfReifies, .tt (.iri ⟨"a"⟩) (.iri ⟨"b"⟩) (.iri ⟨"c"⟩))]
      [⟨.tp (.var ⟨"x"⟩) (.term (.iri ⟨"b"⟩)) (.term (.iri ⟨"c"⟩)), .term (.iri rdfReifies),
        .var ⟨"y"⟩⟩] = [] := by decide

end Owl2Verify.SemWeb.Full.Sparql12
