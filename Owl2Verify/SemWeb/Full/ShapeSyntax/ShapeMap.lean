import Owl2Verify.SemWeb.Full.ShapeSyntax.Lex

/-!
  Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMap

  ShapeMap Structure and Language, Draft Community Group Report 13 July 2017 (ShEx Community
  Group), Sec. 1 (terminology), Sec. 3 (ShapeMap structure: shape associations, node
  selectors, triple patterns, query / fixed / result ShapeMaps, the no-duplicates rule) and
  Sec. 4 (ShapeMap usage: resolving a query ShapeMap against a graph to a fixed ShapeMap).

  Modelling notes
  * "ShapeMap: a set of shape associations" is a list read as a set; the uniqueness condition
    of Sec. 3 is `ShapeMap.noDupPairs`.
  * appInfo, "an application-specific JSON-LD structure", is any JSON value (`Json`); its
    JSON-LD reading is not modelled.
  * The resolution of Sec. 4 is given twice: `resolve` follows the text literally (one shape
    association per original association or matching triple, duplicates kept, since the 2017
    text does not say what happens to them), and `resolveSet` removes duplicates, as the later
    editor's draft states ("A fixed ShapeMap is a set; if the same shape association is
    imputed multiple times, it appears in the fixed ShapeMap only once").  Observation 6.
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
namespace ShapeMap

/-! ## Sec. 3: members of a shape association -/

/-- JSON values, for appInfo ("an application-specific JSON-LD structure") and for the JSON
    form of ShapeMaps (Example 1).  Numbers are kept as their text. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (text : String)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr, Inhabited

/-- Sec. 3 shapeLabel: "ShEx shapeExprLabel or the string "START" for the start shape
    expression".  A shapeExprLabel is an IRI or a blank node (ShEx 2 Sec. 5.2). -/
inductive ShapeLabel where
  | iri (s : String)
  | bnode (s : String)
  | start
  deriving DecidableEq, Repr

/-- Sec. 3 status: `"nonconformant"` or `"conformant"`. -/
inductive Status where
  | conformant
  | nonconformant
  deriving DecidableEq, Repr

/-- Sec. 3 subject pattern: "may be an IRI, a focus selector or a wildcard".  The IRI slot
    carries a term so that the editor's-draft grammar (blank node subject) can be represented;
    `TriplePattern.wf` restricts it to IRIs for the 2017 text. -/
inductive SubjPat where
  | term (t : Term)
  | focus
  | wildcard
  deriving DecidableEq, Repr

/-- Sec. 3 object pattern: "may be an IRI, literal, focus selector or a wildcard". -/
inductive ObjPat where
  | term (t : Term)
  | focus
  | wildcard
  deriving DecidableEq, Repr

/-- Sec. 3: "A triple pattern has a subject pattern, predicate IRI and object pattern." -/
structure TriplePattern where
  subj : SubjPat
  pred : String
  obj : ObjPat
  deriving DecidableEq, Repr

namespace TriplePattern

def subjIsFocus (p : TriplePattern) : Bool := p.subj == .focus
def objIsFocus (p : TriplePattern) : Bool := p.obj == .focus

/-- Sec. 3 restrictions on triple patterns:
    "A triple pattern has exactly one focus selector";
    "The subject pattern may be an IRI, a focus selector or a wildcard";
    "The object pattern may be an IRI, literal, focus selector or a wildcard".
    `allowBlankSubject` admits a blank-node subject (editor's-draft grammar, [4] subjectTerm
    ::= iri | BLANK_NODE_LABEL); the 2017 text does not. -/
def wf (allowBlankSubject : Bool) (p : TriplePattern) : Bool :=
  ((p.subjIsFocus && !p.objIsFocus) || (!p.subjIsFocus && p.objIsFocus)) &&
  (match p.subj with
   | .term t => t.isIri || (allowBlankSubject && t.isBlank)
   | _ => true) &&
  (match p.obj with
   | .term t => t.isIri || t.isLit
   | _ => true)

end TriplePattern

/-- Sec. 3 nodeSelector: "an RDF node, or a triple pattern which is used to select RDF nodes". -/
inductive NodeSelector where
  | node (n : Term)
  | pattern (p : TriplePattern)
  deriving DecidableEq, Repr

/-- Sec. 3 shape association: nodeSelector and shapeLabel, and "when used for the result of
    validation, may have any of status, reason, or appInfo" (all optional). -/
structure ShapeAssociation where
  nodeSelector : NodeSelector
  shapeLabel : ShapeLabel
  status : Option Status := none
  reason : Option String := none
  appInfo : Option Json := none
  deriving Repr

/-- Sec. 3 "If the status member is absent, the status is assumed to be "conformant"." -/
def ShapeAssociation.effectiveStatus (a : ShapeAssociation) : Status :=
  a.status.getD .conformant

/-- Sec. 3 "ShapeMap: a set of shape associations." -/
abbrev ShapeMapT := List ShapeAssociation

/-- The (nodeSelector, shapeLabel) pair of an association. -/
def ShapeAssociation.key (a : ShapeAssociation) : NodeSelector × ShapeLabel :=
  (a.nodeSelector, a.shapeLabel)

def pairsNoDup : List (NodeSelector × ShapeLabel) → Bool
  | [] => true
  | k :: ks => !ks.contains k && pairsNoDup ks

/-- Sec. 3 "No two shape associations in a ShapeMap may have the same combination of
    nodeSelector and shapeLabel." -/
def noDupPairs (m : ShapeMapT) : Bool := pairsNoDup (m.map ShapeAssociation.key)

/-- Sec. 3: the triple patterns of a ShapeMap meet the triple-pattern restrictions. -/
def patternsWf (allowBlankSubject : Bool) (m : ShapeMapT) : Bool :=
  m.all fun a => match a.nodeSelector with
    | .pattern p => p.wf allowBlankSubject
    | .node _ => true

/-- A valid ShapeMap structure (Sec. 2 "resulting in a valid ShapeMap structure"): the
    restrictions of Sec. 3. -/
def valid (allowBlankSubject : Bool) (m : ShapeMapT) : Bool :=
  noDupPairs m && patternsWf allowBlankSubject m

/-- Sec. 3 "A query ShapeMap is a ShapeMap in which each shape association has only the
    members nodeSelector and shapeLabel." -/
def isQuery (m : ShapeMapT) : Bool :=
  m.all fun a => a.status.isNone && a.reason.isNone && a.appInfo.isNone

def NodeSelector.isNode : NodeSelector → Bool
  | .node _ => true
  | .pattern _ => false

/-- Sec. 3 "A fixed ShapeMap is a query ShapeMap in which each nodeSelector is an RDF node." -/
def isFixed (m : ShapeMapT) : Bool := isQuery m && m.all (·.nodeSelector.isNode)

/-- Sec. 3 "A result ShapeMap is a fixed ShapeMap with the addition of optional members status,
    reason and appInfo": every nodeSelector is an RDF node, the other members are free. -/
def isResult (m : ShapeMapT) : Bool := m.all (·.nodeSelector.isNode)

theorem fixed_isQuery (m : ShapeMapT) (h : isFixed m = true) : isQuery m = true := by
  unfold isFixed at h; simp only [Bool.and_eq_true] at h; exact h.1

theorem fixed_isResult (m : ShapeMapT) (h : isFixed m = true) : isResult m = true := by
  unfold isFixed at h; simp only [Bool.and_eq_true] at h; exact h.2

/-! ## Sec. 3: triple patterns as SPARQL triple patterns -/

/-- A SPARQL 1.1 triple pattern position (SPARQL 18.1.3, (RDF-T ∪ V)): a term or a variable.
    Variables are numbered; "a fresh variable" is a number not used elsewhere. -/
inductive SPos where
  | term (t : Term)
  | var (v : Nat)
  deriving DecidableEq, Repr

/-- A SPARQL triple pattern whose predicate is an IRI ("The predicate position is filled by an
    IRI (I in the SPARQL definitions)"). -/
structure SparqlTP where
  s : SPos
  p : String
  o : SPos
  deriving DecidableEq, Repr

/-- SPARQL 18.3 solution mapping for one triple pattern, restricted to this case: there is a
    substitution of the variables making the pattern equal to the triple.  Two positions with
    the same variable must then receive the same term. -/
def SparqlTP.matches (P : SparqlTP) (T : Triple) : Bool :=
  (match P.s with | .term t => T.s == t | .var _ => true) &&
  T.p == .iri P.p &&
  (match P.o with | .term t => T.o == t | .var _ => true) &&
  (match P.s, P.o with
   | .var a, .var b => a != b || T.s == T.o
   | _, _ => true)

/-! ## Sec. 4: query ShapeMap to fixed ShapeMap -/

/-- Sec. 4: "let P be a SPARQL Triple Pattern where
    * If A's subject is a focus selector or a wildcard, P's subject is a fresh variable,
      otherwise P's subject is A's subject.
    * P's predicate is A's predicate.
    * If A's object is a focus selector or a wildcard, P's object is a fresh variable,
      otherwise P's subject is A's object."
    The last clause is read as "P's object is A's object" (Observation 4).  The two fresh
    variables are distinct (0 and 1). -/
def toSparql (A : TriplePattern) : SparqlTP :=
  { s := match A.subj with | .term t => .term t | _ => .var 0
    p := A.pred
    o := match A.obj with | .term t => .term t | _ => .var 1 }

/-- Sec. 4: "For each triple T in G which matches P, the fixed ShapeMap has a shape
    association F where F.shapeLabel = A.shapeLabel and
    * If A's subject is a focus selector, F.nodeSelector is T's subject.
    * If A's object is a focus selector, F.nodeSelector is T's object." -/
def selectFoci (A : TriplePattern) (G : Graph) : List Term :=
  (G.filter (toSparql A).matches).filterMap fun T =>
    if A.subjIsFocus then some T.s else if A.objIsFocus then some T.o else none

/-- Sec. 4 for one shape association: "If A.nodeSelector is an RDF node, A is in the fixed
    ShapeMap"; for a triple pattern, one association per matching triple. -/
def resolveOne (G : Graph) (A : ShapeAssociation) : ShapeMapT :=
  match A.nodeSelector with
  | .node _ => [A]
  | .pattern p => (selectFoci p G).map fun n => { nodeSelector := .node n, shapeLabel := A.shapeLabel }

/-- Sec. 4 "This process takes as input a query ShapeMap and a graph and produces a fixed
    ShapeMap", read literally (duplicates kept). -/
def resolve (Q : ShapeMapT) (G : Graph) : ShapeMapT := Q.flatMap (resolveOne G)

def dedupAux : List ShapeAssociation → List (NodeSelector × ShapeLabel) → ShapeMapT
  | [], _ => []
  | a :: as, seen =>
    if seen.contains a.key then dedupAux as seen else a :: dedupAux as (a.key :: seen)

/-- Duplicate (nodeSelector, shapeLabel) pairs removed, first occurrence kept. -/
def dedup (m : ShapeMapT) : ShapeMapT := dedupAux m []

/-- Sec. 4 resolution with duplicates removed (the editor's-draft reading). -/
def resolveSet (Q : ShapeMapT) (G : Graph) : ShapeMapT := dedup (resolve Q G)

/-! ## Structural facts -/

theorem resolveOne_isNode (G : Graph) (A : ShapeAssociation) :
    ∀ F ∈ resolveOne G A, F.nodeSelector.isNode = true ∨ F = A := by
  intro F hF
  unfold resolveOne at hF
  split at hF
  · simp at hF; exact Or.inr hF
  · simp at hF
    obtain ⟨n, _, rfl⟩ := hF
    exact Or.inl rfl

/-- Sec. 4: the result of resolution is a fixed ShapeMap when the input is a query ShapeMap. -/
theorem resolve_isFixed (Q : ShapeMapT) (G : Graph) (hQ : isQuery Q = true) :
    isFixed (resolve Q G) = true := by
  unfold isFixed isQuery resolve
  unfold isQuery at hQ
  simp only [List.all_eq_true, Bool.and_eq_true, List.mem_flatMap] at hQ ⊢
  constructor
  · intro F ⟨A, hA, hF⟩
    have h := hQ A hA
    simp only [Option.isNone_iff_eq_none] at h ⊢
    unfold resolveOne at hF
    split at hF
    · simp at hF; subst hF; exact h
    · simp at hF; obtain ⟨n, _, rfl⟩ := hF; simp
  · intro F ⟨A, hA, hF⟩
    unfold resolveOne at hF
    split at hF
    · rename_i n hn; simp at hF; subst hF; rw [hn]; rfl
    · simp at hF; obtain ⟨n, _, rfl⟩ := hF; rfl

theorem dedupAux_noDup (m : ShapeMapT) (seen : List (NodeSelector × ShapeLabel)) :
    ∀ k ∈ (dedupAux m seen).map ShapeAssociation.key, k ∉ seen := by
  induction m generalizing seen with
  | nil => simp [dedupAux]
  | cons a as ih =>
    unfold dedupAux
    split
    · exact ih seen
    · rename_i h
      intro k hk
      simp only [List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · simpa using h
      · have := ih (a.key :: seen) k hk
        simp only [List.mem_cons, not_or] at this
        exact this.2

theorem pairsNoDup_dedupAux (m : ShapeMapT) (seen : List (NodeSelector × ShapeLabel)) :
    pairsNoDup ((dedupAux m seen).map ShapeAssociation.key) = true := by
  induction m generalizing seen with
  | nil => simp [dedupAux, pairsNoDup]
  | cons a as ih =>
    unfold dedupAux
    split
    · exact ih seen
    · simp only [List.map_cons, pairsNoDup, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, ih _⟩
      have := dedupAux_noDup as (a.key :: seen)
      cases hc : ((dedupAux as (a.key :: seen)).map ShapeAssociation.key).contains a.key
      · rfl
      · exfalso
        have hm := List.mem_of_elem_eq_true hc
        exact this a.key hm (List.mem_cons_self ..)

/-- `resolveSet` always meets the Sec. 3 uniqueness condition. -/
theorem resolveSet_noDup (Q : ShapeMapT) (G : Graph) : noDupPairs (resolveSet Q G) = true :=
  pairsNoDup_dedupAux _ _

end ShapeMap
end Owl2Verify.SemWeb.Full.ShapeSyntax
