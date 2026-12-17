/-
  LeanSemanticWeb.Logic.OwlRdfBased

  Audit of the OWL 2 Mapping to RDF Graphs (W3C Recommendation, Second Edition,
  11 December 2012, https://www.w3.org/TR/owl2-mapping-to-rdf/) as the bridge between
  the RDF graph view (used by the OWL 2 RDF-Based Semantics, "OWL 2 Full") and the
  structural / Direct-Semantics view.

  What is modelled (a faithful FRAGMENT, see "Modelling simplifications" below):

  * the forward mapping T (Table 1 ontology row, Table 2 = TANN, Section 2.3.1
    "Axioms that Generate a Main Triple") for declarations of classes and annotation
    properties, SubClassOf between named classes, ClassAssertion with a named class,
    AnnotationAssertion, ontology annotations, and axiom annotations whose
    annotations may themselves be annotated once;
  * the reverse mapping (Section 3) as a NON-DETERMINISTIC triple-consumption
    system: Table 4 (header removal), Tables 7/9 (typing from declarations),
    Table 10 rows 1 and 2 (annotation parsing, run to exhaustion, Section 3.2.2),
    Table 17 (annotated axioms, parsed first) and Table 16 (unannotated axioms,
    only when no annotated pattern matches), Section 3.2.5 final step
    (annotation assertions from ANN(x) for x not in RIND), and the requirement
    "At the end of this process, the graph G MUST be empty."
    In `succs` every single rule instance that the spec allows to fire is a
    successor (one-match-at-a-time reading; the spec fixes no order between
    instances of the same phase). `roundSucc` models the second reading, where
    all instances of the current phase are matched against the same G and their
    union is removed.

  Headline results (all kernel-checked by exhaustive exploration of the finite
  state space, with a proved closure lemma `reach_subset`):

  * `c1_forward`, `c1_parse_never_empties` : for the OWL 2 DL ontology
      O1 = { Declaration(AnnotationProperty(:p)), Declaration(AnnotationProperty(:q)),
             Declaration(Class(:A)),
             AnnotationAssertion( Annotation(:q "1") :p :A "a" ) }
    the graph T(O1) cannot be parsed back: on EVERY rule order the graph never
    becomes empty, so the canonical parsing process fails on T(O1).
    The same holds when matches are applied in rounds (`c1_round_never_empties`).
  * OWLRDF-2 (UNDERSPECIFICATION, two readings): Section 3 does not say whether
    matched triples are removed after each single match or after each round of
    matches. Two axioms that differ only in their annotations,
    SubClassOf(Annotation(:q "1") :A :B) and SubClassOf(Annotation(:q "2") :A :B),
    share one main triple (likewise two ontology annotations that differ only in
    nested annotations, O3).
    - one-match reading (`succs`): `c2_parse_never_empties`, `c3_parse_never_empties`;
      `c2_nonconfluent`, `c3_nonconfluent` (stranded intermediate states differ);
    - round reading (`roundSucc`): `c2_round_parses`, `c3_round_parses`;
    - `c2_readings_diverge`, `c3_readings_diverge` combine the two.
  * `c1_repaired_parses`, `c2_repaired_parses`, `c3_repaired_parses` : a two-line
    repair of the reverse mapping (see `Repair`) parses all three graphs on every
    rule order, always to the original ontology content.
  * `rdfbased_lv_not_disjoint` : the interpretation J built in the proof sketch of
    the Correspondence Theorem (RDF-Based Semantics Section 7.3, Delta_I := IR,
    Delta_D := LV) violates the Direct Semantics requirement that Delta_D is
    disjoint with Delta_I, because the RDF-Based Semantics requires LV ⊆ IR and
    LV nonempty (only a slip in an informative proof sketch).
-/
namespace LeanSemanticWeb.Logic.OwlRdfBased

/-! ## RDF terms

Modelling simplification: IRIs, blank nodes and literals are identified by natural
numbers; literals carry no datatype (only literal identity matters for the
pattern matching studied here). -/
inductive Node where
  | iri (n : Nat)
  | blank (n : Nat)
  | lit (n : Nat)
  deriving DecidableEq, Repr

def Node.isIRI : Node → Bool
  | .iri _ => true
  | _ => false

def Node.isBlank : Node → Bool
  | .blank _ => true
  | _ => false

structure Triple where
  s : Node
  p : Node
  o : Node
  deriving DecidableEq, Repr

/-- Reserved vocabulary used by the fragment. -/
def rdfType : Node := .iri 0
def owlClass : Node := .iri 1
def owlAnnotationProperty : Node := .iri 2
def owlAxiom : Node := .iri 3
def owlAnnotation : Node := .iri 4
def annSource : Node := .iri 5      -- owl:annotatedSource
def annProperty : Node := .iri 6    -- owl:annotatedProperty
def annTarget : Node := .iri 7      -- owl:annotatedTarget
def rdfsSubClassOf : Node := .iri 8
def owlOntology : Node := .iri 9

/-- User vocabulary of the witnesses. -/
def exO : Node := .iri 100
def exP : Node := .iri 101
def exQ : Node := .iri 102
def exA : Node := .iri 103
def exB : Node := .iri 104
def litA : Node := .lit 0   -- "a"
def lit1 : Node := .lit 1   -- "1"
def lit2 : Node := .lit 2   -- "2"
def litV : Node := .lit 3   -- "v"

/-! ## Structural side (fragment)

Modelling simplification: annotations are nested at most two levels deep
(an annotation may carry plain annotations). `Ann0` is a plain annotation
`Annotation( AP av )`, `Ann` is `Annotation( Ann0* AP av )`. All witnesses
fit; deeper nesting is not represented. -/
structure Ann0 where
  prop : Node
  val : Node
  deriving DecidableEq, Repr

structure Ann where
  inner : List Ann0
  prop : Node
  val : Node
  deriving DecidableEq, Repr

inductive Ax where
  | declClass (anns : List Ann) (c : Node)
  | declAP (anns : List Ann) (p : Node)
  | subClassOf (anns : List Ann) (c d : Node)
  | classAssertion (anns : List Ann) (c x : Node)
  | annotationAssertion (anns : List Ann) (p s v : Node)
  deriving DecidableEq, Repr

structure Ontology where
  iri : Node
  annots : List Ann
  axioms : List Ax
  deriving DecidableEq, Repr

/-! ## Forward mapping T (Table 1, Table 2, Section 2.3.1)

Fresh blank nodes are drawn from a counter. -/

/-- The four reification triples `_:w rdf:type k . _:w owl:annotatedSource s . ...`. -/
def reif (w k s p o : Node) : List Triple :=
  [⟨w, rdfType, k⟩, ⟨w, annSource, s⟩, ⟨w, annProperty, p⟩, ⟨w, annTarget, o⟩]

/-- TANN(ann, y) of Table 2, returning the triples and the next fresh counter. -/
def tann (y : Node) (a : Ann) (k : Nat) : List Triple × Nat :=
  match a.inner with
  | [] => ([⟨y, a.prop, a.val⟩], k)
  | inner =>
    let w := Node.blank k
    ([⟨y, a.prop, a.val⟩] ++ reif w owlAnnotation y a.prop a.val ++
      inner.map (fun b => ⟨w, b.prop, b.val⟩), k + 1)

def tannList (y : Node) : List Ann → Nat → List Triple × Nat
  | [], k => ([], k)
  | a :: as, k =>
    let (t1, k1) := tann y a k
    let (t2, k2) := tannList y as k1
    (t1 ++ t2, k2)

/-- Main triple of an axiom without annotations (Table 1). -/
def mainTriple : Ax → Triple
  | .declClass _ c => ⟨c, rdfType, owlClass⟩
  | .declAP _ p => ⟨p, rdfType, owlAnnotationProperty⟩
  | .subClassOf _ c d => ⟨c, rdfsSubClassOf, d⟩
  | .classAssertion _ c x => ⟨x, rdfType, c⟩
  | .annotationAssertion _ p s v => ⟨s, p, v⟩

def Ax.anns : Ax → List Ann
  | .declClass a _ | .declAP a _ | .subClassOf a _ _ | .classAssertion a _ _
  | .annotationAssertion a _ _ _ => a

/-- Section 2.3.1: main triple, plus `_:x rdf:type owl:Axiom` reification and
TANN of each axiom annotation on `_:x` when the axiom is annotated. -/
def tAx (ax : Ax) (k : Nat) : List Triple × Nat :=
  let m := mainTriple ax
  match ax.anns with
  | [] => ([m], k)
  | anns =>
    let x := Node.blank k
    let (ts, k') := tannList x anns (k + 1)
    ([m] ++ reif x owlAxiom m.s m.p m.o ++ ts, k')

def tAxList : List Ax → Nat → List Triple × Nat
  | [], k => ([], k)
  | a :: as, k =>
    let (t1, k1) := tAx a k
    let (t2, k2) := tAxList as k1
    (t1 ++ t2, k2)

/-- Union of triple lists as a set (RDF graphs are sets). -/
def setUnion (g h : List Triple) : List Triple :=
  h.foldl (fun acc t => if t ∈ acc then acc else acc ++ [t]) g

/-- T(O) for the fragment (Table 1, ontology row). -/
def fwd (O : Ontology) : List Triple :=
  let hdr : List Triple := [⟨O.iri, rdfType, owlOntology⟩]
  let (ta, k1) := tannList O.iri O.annots 0
  let (tx, _) := tAxList O.axioms k1
  setUnion [] (hdr ++ ta ++ tx)

/-! ## Reverse mapping (Section 3), non-deterministic

State: remaining graph G, the function ANN as a list of (node, annotation),
and the axioms of O[G] produced so far. -/
structure State where
  g : List Triple
  ann : List (Node × Ann)
  axs : List Ax
  deriving DecidableEq, Repr

/-- Remove a set of triples from G. -/
def removeAll (g r : List Triple) : List Triple :=
  g.filter (fun t => !decide (t ∈ r))

def allIn (g r : List Triple) : Bool := r.all (fun t => decide (t ∈ g))

/-- Tables 7 and 9: AP(y) ≠ ε iff y is declared an annotation property in the
initial graph (declarations are extracted before any triple is consumed). -/
def isAP (g0 : List Triple) (y : Node) : Bool :=
  y.isIRI && decide (⟨y, rdfType, owlAnnotationProperty⟩ ∈ g0)

/-- Tables 7 and 9: CE(y) ≠ ε for named classes declared in the initial graph.
Simplification: the fragment has no complex class expressions. -/
def isCE (g0 : List Triple) (y : Node) : Bool :=
  y.isIRI && decide (⟨y, rdfType, owlClass⟩ ∈ g0)

/-- Blank nodes typed `k` in G. -/
def typedBlanks (g : List Triple) (k : Node) : List Node :=
  g.filterMap fun t =>
    if t.p = rdfType ∧ t.o = k ∧ t.s.isBlank then some t.s else none

/-- ANN(x). -/
def annsOf (ann : List (Node × Ann)) (x : Node) : List Ann :=
  (ann.filter (fun e => decide (e.1 = x))).map (·.2)

/-- Truncation to the two-level annotation representation (see `Ann`). -/
def toAnn0 (a : Ann) : Ann0 := ⟨a.prop, a.val⟩

/-- "no other triple in G contains _:w in subject or object position" -/
def onlyMentionedBy (g : List Triple) (w : Node) (r : List Triple) : Bool :=
  g.all (fun u => !(decide (u.s = w) || decide (u.o = w)) || decide (u ∈ r))

/-- Switch between the literal W3C rules and the proposed repair. -/
inductive Mode where
  | spec
  | repair
  deriving DecidableEq

/-- Does G contain a complete reification (owl:Axiom or owl:Annotation node) of `t`? -/
def reifiedIn (g : List Triple) (t : Triple) : Bool :=
  (typedBlanks g owlAxiom ++ typedBlanks g owlAnnotation).any fun w =>
    allIn g (reif w owlAxiom t.s t.p t.o) || allIn g (reif w owlAnnotation t.s t.p t.o)

/-- Triples removed together with a reification. The spec removes the main triple
with every matched reification. The repair (R2) removes only the reification
triples; the main triple is removed by `cleanup` once no reification of it is left. -/
def withMain (m : Mode) (_g : List Triple) (_w : Node) (t : Triple) (r : List Triple) :
    List Triple :=
  match m with
  | .spec => t :: r
  | .repair => r

/-- Repair R2: "a triple that is reified in the input graph is removed from G as soon
as G contains no reification of it any more". Identity for the literal rules. -/
def cleanup (m : Mode) (g0 : List Triple) (s : State) : State :=
  match m with
  | .spec => s
  | .repair => { s with g := s.g.filter (fun t => !(reifiedIn g0 t && !reifiedIn s.g t)) }

/-- Table 10 (Section 3.2.2), all rule instances.
Row 1: `x *:y xlt {AP(y) ≠ ε and no _:w owl:Annotation reifies it}`.
Row 2: main triple + `_:w` owl:Annotation reification, `_:w` mentioned nowhere else.
Repair (mode `.repair` only): row 1 is also blocked by an `owl:Axiom`
reification, and a row 3 turns main triple + `owl:Axiom` reification into
`AnnotationAssertion( ANN(_:w) y x xlt )`. -/
def annSuccs (m : Mode) (g0 : List Triple) (s : State) : List State :=
  s.g.flatMap fun t =>
    if isAP g0 t.p then
      let blocked := (typedBlanks s.g owlAnnotation).any
          (fun w => allIn s.g (reif w owlAnnotation t.s t.p t.o)) ||
        (m = .repair && (typedBlanks s.g owlAxiom).any
          (fun w => allIn s.g (reif w owlAxiom t.s t.p t.o)))
      let row1 : List State :=
        if blocked then [] else
          [{ s with g := removeAll s.g [t], ann := s.ann ++ [(t.s, ⟨[], t.p, t.o⟩)] }]
      let row2 : List State := (typedBlanks s.g owlAnnotation).filterMap fun w =>
        let r := reif w owlAnnotation t.s t.p t.o
        if allIn s.g r && onlyMentionedBy s.g w r then
          some { s with g := removeAll s.g (withMain m s.g w t r),
                        ann := s.ann ++ [(t.s, ⟨(annsOf s.ann w).map toAnn0, t.p, t.o⟩)] }
        else none
      let row3 : List State :=
        if m = .repair then
          (typedBlanks s.g owlAxiom).filterMap fun w =>
            let r := reif w owlAxiom t.s t.p t.o
            if allIn s.g r && onlyMentionedBy s.g w r then
              some { s with g := removeAll s.g (withMain m s.g w t r),
                            axs := s.axs ++ [.annotationAssertion (annsOf s.ann w) t.p t.s t.o] }
            else none
        else []
      row1 ++ row2 ++ row3
    else []

/-- Table 16 rows of the fragment, all that match (the spec gives no priority). -/
def table16 (g0 : List Triple) (t : Triple) (anns : List Ann) : List Ax :=
  (if t.p = rdfType ∧ t.o = owlClass ∧ t.s.isIRI then [.declClass anns t.s] else []) ++
  (if t.p = rdfType ∧ t.o = owlAnnotationProperty ∧ t.s.isIRI then [.declAP anns t.s] else []) ++
  (if t.p = rdfsSubClassOf ∧ isCE g0 t.s ∧ isCE g0 t.o then [.subClassOf anns t.s t.o] else []) ++
  (if t.p = rdfType ∧ isCE g0 t.o then [.classAssertion anns t.o t.s] else [])

/-- Table 17: main triple of a Table 16 axiom + `_:x` owl:Axiom reification;
the axiom gets the annotations ANN(_:x). -/
def annotatedSuccs (m : Mode) (g0 : List Triple) (s : State) : List State :=
  (typedBlanks s.g owlAxiom).flatMap fun w =>
    s.g.flatMap fun t =>
      let r := reif w owlAxiom t.s t.p t.o
      if allIn s.g r then
        (table16 g0 t (annsOf s.ann w)).map fun ax =>
          { s with g := removeAll s.g (withMain m s.g w t r), axs := s.axs ++ [ax] }
      else []

/-- Table 16 without annotations. -/
def plainSuccs (g0 : List Triple) (s : State) : List State :=
  s.g.flatMap fun t =>
    (table16 g0 t []).map fun ax => { s with g := removeAll s.g [t], axs := s.axs ++ [ax] }

/-- One step of the reverse mapping. Phases as in the spec: annotations (3.2.2)
until exhaustion; then annotated axioms (Table 17) first; only when none can be
matched, unannotated axioms (Table 16). -/
def rawSuccs (m : Mode) (g0 : List Triple) (s : State) : List State :=
  match annSuccs m g0 s with
  | [] =>
    match annotatedSuccs m g0 s with
    | [] => plainSuccs g0 s
    | l => l
  | l => l

/-- One step (one-match-at-a-time reading), followed by the repair's cleanup. -/
def succs (m : Mode) (g0 : List Triple) (s : State) : List State :=
  (rawSuccs m g0 s).map (cleanup m g0)

/-- Initial state: Table 4 removes the ontology header triple. -/
def initState (hdr : Node) (g0 : List Triple) : State :=
  ⟨removeAll g0 [⟨hdr, rdfType, owlOntology⟩], [], []⟩

/-- RIND (Table 8, fragment): blank nodes typed owl:Axiom or owl:Annotation. -/
def rind (g0 : List Triple) : List Node :=
  typedBlanks g0 owlAxiom ++ typedBlanks g0 owlAnnotation

/-- `AnnotationAssertion( annotation[1..n] AP x y )` from `(x, Annotation(...))`
(end of Section 3.2.5). -/
def annAssertOf (e : Node × Ann) : Ax :=
  .annotationAssertion (e.2.inner.map (fun b => ⟨[], b.prop, b.val⟩)) e.2.prop e.1 e.2.val

/-- End of Section 3.2.5 and 3.2.3: the parsed ontology, defined only when G is
empty ("At the end of this process, the graph G MUST be empty."). Annotations of the
ontology node become ontology annotations; ANN(x) for other x ∉ RIND become
annotation assertions. -/
def result' (hdr : Node) (g0 : List Triple) (s : State) : Option Ontology :=
  if s.g = [] then
    some ⟨hdr, annsOf s.ann hdr,
      s.axs ++ (s.ann.filter (fun e => !decide (e.1 ∈ rind g0) && !decide (e.1 = hdr))).map
        annAssertOf⟩
  else none

/-! ## Reachability and the closure lemma -/

inductive Reach (next : State → List State) (s0 : State) : State → Prop
  | refl : Reach next s0 s0
  | step {s s' : State} : Reach next s0 s → s' ∈ next s → Reach next s0 s'

/-- Any list that contains `s0` and is closed under `next` contains every reachable
state. -/
theorem reach_subset {next : State → List State} {S : List State} {s0 s : State}
    (h0 : s0 ∈ S) (hc : ∀ x ∈ S, ∀ y ∈ next x, y ∈ S) (hr : Reach next s0 s) : s ∈ S := by
  induction hr with
  | refl => exact h0
  | step _ hy ih => exact hc _ ih _ hy

def closedB (next : State → List State) (S : List State) : Bool :=
  S.all fun x => (next x).all fun y => decide (y ∈ S)

theorem closedB_sound {next : State → List State} {S : List State}
    (h : closedB next S = true) : ∀ x ∈ S, ∀ y ∈ next x, y ∈ S := by
  intro x hx y hy
  unfold closedB at h
  rw [List.all_eq_true] at h
  have h2 := h x hx
  rw [List.all_eq_true] at h2
  exact of_decide_eq_true (h2 y hy)

/-- Breadth-first exploration with fuel, without duplicates. -/
def explore (next : State → List State) : Nat → List State → List State
  | 0, acc => acc
  | n + 1, acc =>
    explore next n
      ((acc.flatMap next).foldl (fun a y => if y ∈ a then a else a ++ [y]) acc)

/-- A state is terminal when no rule instance applies. -/
def terminal (next : State → List State) (s : State) : Bool := (next s).isEmpty

theorem reach_all {next : State → List State} {S : List State} {s0 : State}
    (h0 : s0 ∈ S) (hc : closedB next S = true) (P : State → Bool)
    (hP : S.all P = true) : ∀ s, Reach next s0 s → P s = true := by
  intro s hr
  have hs := reach_subset h0 (closedB_sound hc) hr
  rw [List.all_eq_true] at hP
  exact hP s hs

/-- Follow a path of successor indices. -/
def follow (next : State → List State) : State → List Nat → Option State
  | s, [] => some s
  | s, i :: is =>
    match (next s).drop i with
    | s' :: _ => follow next s' is
    | [] => none

theorem follow_reach {next : State → List State} {s0 : State} :
    ∀ (p : List Nat) (s t : State), Reach next s0 s → follow next s p = some t →
      Reach next s0 t := by
  intro p
  induction p with
  | nil => intro s t hs h; simp [follow] at h; exact h ▸ hs
  | cons i is ih =>
    intro s t hs h
    simp only [follow] at h
    split at h
    · rename_i s' r hd
      have hm : s' ∈ (next s).drop i := by rw [hd]; simp
      exact ih s' t (.step hs (List.mem_of_mem_drop hm)) h
    · simp at h

/-- A path from `s0` ending in a terminal state that satisfies `P`. -/
def pathOK (next : State → List State) (s0 : State) (p : List Nat) (P : State → Bool) : Bool :=
  match follow next s0 p with
  | some t => terminal next t && P t
  | none => false

theorem pathOK_sound {next : State → List State} {s0 : State} {p : List Nat}
    {P : State → Bool} (h : pathOK next s0 p P = true) :
    ∃ t, Reach next s0 t ∧ terminal next t = true ∧ P t = true := by
  unfold pathOK at h
  split at h
  · rename_i t ht
    simp only [Bool.and_eq_true] at h
    exact ⟨t, follow_reach p s0 t .refl ht, h.1, h.2⟩
  · simp at h

/-! ## Witness 1: an annotated annotation assertion

O1 = Ontology( :o
       Declaration( AnnotationProperty( :p ) ) Declaration( AnnotationProperty( :q ) )
       Declaration( Class( :A ) )
       AnnotationAssertion( Annotation( :q "1" ) :p :A "a" ) )

Section 2.3.1 lists AnnotationAssertion among the axioms that generate a main triple,
so T(O1) reifies `:A :p "a"` with an `owl:Axiom` node. Section 3.2.2, Table 10 row 1
is blocked only by an `owl:Annotation` node, so it consumes the main triple; and
Table 16 has no row for an annotation-assertion main triple, so Table 17 can never
consume the `owl:Axiom` node. -/
def O1 : Ontology :=
  ⟨exO, [],
    [.declAP [] exP, .declAP [] exQ, .declClass [] exA,
     .annotationAssertion [⟨[], exQ, lit1⟩] exP exA litA]⟩

def G1 : List Triple := fwd O1

/-- T(O1) is the graph of the report (blank node `_:0` is the owl:Axiom node). -/
theorem c1_forward :
    G1 = [⟨exO, rdfType, owlOntology⟩,
          ⟨exP, rdfType, owlAnnotationProperty⟩, ⟨exQ, rdfType, owlAnnotationProperty⟩,
          ⟨exA, rdfType, owlClass⟩, ⟨exA, exP, litA⟩,
          ⟨.blank 0, rdfType, owlAxiom⟩, ⟨.blank 0, annSource, exA⟩,
          ⟨.blank 0, annProperty, exP⟩, ⟨.blank 0, annTarget, litA⟩,
          ⟨.blank 0, exQ, lit1⟩] := by decide

def S1spec : List State := explore (succs .spec G1) 12 [initState exO G1]

theorem c1_closed : closedB (succs .spec G1) S1spec = true := by decide +kernel

/-- Headline: on every rule order the literal reverse mapping never empties T(O1),
so `result` is undefined for every reachable state: the canonical parse fails. -/
theorem c1_parse_never_empties :
    ∀ s, Reach (succs .spec G1) (initState exO G1) s → s.g ≠ [] := by
  intro s hr
  have := reach_all (P := fun s => !decide (s.g = [])) (by decide +kernel) c1_closed (by decide +kernel) s hr
  simpa using this

/-- What is always left over: the owl:Axiom node of the annotation assertion. -/
theorem c1_axiom_node_stuck :
    ∀ s, Reach (succs .spec G1) (initState exO G1) s →
      (⟨.blank 0, rdfType, owlAxiom⟩ : Triple) ∈ s.g := by
  intro s hr
  have := reach_all (P := fun s => decide ((⟨.blank 0, rdfType, owlAxiom⟩ : Triple) ∈ s.g))
    (by decide +kernel) c1_closed (by decide +kernel) s hr
  simpa using this

/-! ## Witness 2: two axioms that differ only in their annotations

O2 contains SubClassOf( Annotation( :q "1" ) :A :B ) and
SubClassOf( Annotation( :q "2" ) :A :B ). These are two distinct axioms
(Structural Specification Section 3 and 9: annotations affect structural
equivalence). Both share the main triple `:A rdfs:subClassOf :B`. -/
def O2 : Ontology :=
  ⟨exO, [],
    [.declAP [] exQ, .declClass [] exA, .declClass [] exB,
     .subClassOf [⟨[], exQ, lit1⟩] exA exB,
     .subClassOf [⟨[], exQ, lit2⟩] exA exB]⟩

def G2 : List Triple := fwd O2

theorem c2_forward :
    G2 = [⟨exO, rdfType, owlOntology⟩,
          ⟨exQ, rdfType, owlAnnotationProperty⟩, ⟨exA, rdfType, owlClass⟩,
          ⟨exB, rdfType, owlClass⟩, ⟨exA, rdfsSubClassOf, exB⟩,
          ⟨.blank 0, rdfType, owlAxiom⟩, ⟨.blank 0, annSource, exA⟩,
          ⟨.blank 0, annProperty, rdfsSubClassOf⟩, ⟨.blank 0, annTarget, exB⟩,
          ⟨.blank 0, exQ, lit1⟩,
          ⟨.blank 1, rdfType, owlAxiom⟩, ⟨.blank 1, annSource, exA⟩,
          ⟨.blank 1, annProperty, rdfsSubClassOf⟩, ⟨.blank 1, annTarget, exB⟩,
          ⟨.blank 1, exQ, lit2⟩] := by decide

def S2spec : List State := explore (succs .spec G2) 16 [initState exO G2]

theorem c2_closed : closedB (succs .spec G2) S2spec = true := by decide +kernel

theorem c2_parse_never_empties :
    ∀ s, Reach (succs .spec G2) (initState exO G2) s → s.g ≠ [] := by
  intro s hr
  have := reach_all (P := fun s => !decide (s.g = [])) (by decide +kernel) c2_closed (by decide +kernel) s hr
  simpa using this

/-- Non-confluence: two rule orders end in two terminal states that keep different
axioms (one keeps the axiom annotated "1", the other the axiom annotated "2"). -/
theorem c2_nonconfluent :
    ∃ s1 s2, Reach (succs .spec G2) (initState exO G2) s1 ∧
      Reach (succs .spec G2) (initState exO G2) s2 ∧
      terminal (succs .spec G2) s1 = true ∧ terminal (succs .spec G2) s2 = true ∧
      (decide (Ax.subClassOf [⟨[], exQ, lit1⟩] exA exB ∈ s1.axs) &&
        !decide (Ax.subClassOf [⟨[], exQ, lit2⟩] exA exB ∈ s1.axs)) = true ∧
      (decide (Ax.subClassOf [⟨[], exQ, lit2⟩] exA exB ∈ s2.axs) &&
        !decide (Ax.subClassOf [⟨[], exQ, lit1⟩] exA exB ∈ s2.axs)) = true := by
  obtain ⟨s1, r1, t1, h1⟩ := pathOK_sound (P := fun s =>
    decide (Ax.subClassOf [⟨[], exQ, lit1⟩] exA exB ∈ s.axs) &&
      !decide (Ax.subClassOf [⟨[], exQ, lit2⟩] exA exB ∈ s.axs))
    (next := succs .spec G2) (s0 := initState exO G2) (p := [0, 0, 0, 0, 0, 0]) (by decide +kernel)
  obtain ⟨s2, r2, t2, h2⟩ := pathOK_sound (P := fun s =>
    decide (Ax.subClassOf [⟨[], exQ, lit2⟩] exA exB ∈ s.axs) &&
      !decide (Ax.subClassOf [⟨[], exQ, lit1⟩] exA exB ∈ s.axs))
    (next := succs .spec G2) (s0 := initState exO G2) (p := [0, 0, 1, 0, 0, 0]) (by decide +kernel)
  exact ⟨s1, s2, r1, r2, t1, t2, h1, h2⟩

/-! ## Witness 3: two ontology annotations differing only in nested annotations

O3 = Ontology( :o  Annotation( Annotation( :q "1" ) :p "v" )
                   Annotation( Annotation( :q "2" ) :p "v" ) ... )
Both TANN calls emit the same triple `:o :p "v"` (Table 2). -/
def O3 : Ontology :=
  ⟨exO, [⟨[⟨exQ, lit1⟩], exP, litV⟩, ⟨[⟨exQ, lit2⟩], exP, litV⟩],
    [.declAP [] exP, .declAP [] exQ]⟩

def G3 : List Triple := fwd O3

theorem c3_forward :
    G3 = [⟨exO, rdfType, owlOntology⟩, ⟨exO, exP, litV⟩,
          ⟨.blank 0, rdfType, owlAnnotation⟩, ⟨.blank 0, annSource, exO⟩,
          ⟨.blank 0, annProperty, exP⟩, ⟨.blank 0, annTarget, litV⟩,
          ⟨.blank 0, exQ, lit1⟩,
          ⟨.blank 1, rdfType, owlAnnotation⟩, ⟨.blank 1, annSource, exO⟩,
          ⟨.blank 1, annProperty, exP⟩, ⟨.blank 1, annTarget, litV⟩,
          ⟨.blank 1, exQ, lit2⟩,
          ⟨exP, rdfType, owlAnnotationProperty⟩, ⟨exQ, rdfType, owlAnnotationProperty⟩] := by
  decide

def S3spec : List State := explore (succs .spec G3) 14 [initState exO G3]

theorem c3_closed : closedB (succs .spec G3) S3spec = true := by decide +kernel

theorem c3_parse_never_empties :
    ∀ s, Reach (succs .spec G3) (initState exO G3) s → s.g ≠ [] := by
  intro s hr
  have := reach_all (P := fun s => !decide (s.g = [])) (by decide +kernel) c3_closed (by decide +kernel) s hr
  simpa using this

/-- Non-confluence: the ontology annotation kept in ANN(:o) depends on rule order. -/
theorem c3_nonconfluent :
    ∃ s1 s2, Reach (succs .spec G3) (initState exO G3) s1 ∧
      Reach (succs .spec G3) (initState exO G3) s2 ∧
      terminal (succs .spec G3) s1 = true ∧ terminal (succs .spec G3) s2 = true ∧
      decide (annsOf s1.ann exO = [⟨[⟨exQ, lit1⟩], exP, litV⟩]) = true ∧
      decide (annsOf s2.ann exO = [⟨[⟨exQ, lit2⟩], exP, litV⟩]) = true := by
  obtain ⟨s1, r1, t1, h1⟩ := pathOK_sound
    (P := fun s => decide (annsOf s.ann exO = [⟨[⟨exQ, lit1⟩], exP, litV⟩]))
    (next := succs .spec G3) (s0 := initState exO G3) (p := [0, 0, 0, 0, 0]) (by decide +kernel)
  obtain ⟨s2, r2, t2, h2⟩ := pathOK_sound
    (P := fun s => decide (annsOf s.ann exO = [⟨[⟨exQ, lit2⟩], exP, litV⟩]))
    (next := succs .spec G3) (s0 := initState exO G3) (p := [0, 1, 1, 0, 0]) (by decide +kernel)
  exact ⟨s1, s2, r1, r2, t1, t2, h1, h2⟩

/-! ## Repair

(R1) Table 10 row 1 is also blocked by an `owl:Axiom` reification, and a new row
turns `x *:y xlt` + `_:w rdf:type owl:Axiom` reification (with `AP(y) ≠ ε`, `_:w`
mentioned nowhere else) into `AnnotationAssertion( ANN(_:w) *:y x xlt )`.
(R2) Table 10 row 2, row R1 and Table 17 remove only the reification triples; a
main triple is removed (`cleanup`) as soon as G contains no reification of it.
With the repair, the witnesses parse on every rule order and under both readings
(one match at a time, and rounds), and every successful parse returns exactly the
axioms and annotations of the original ontology (compared as sets). -/

def sameSet {α} [DecidableEq α] (l1 l2 : List α) : Bool :=
  l1.all (fun x => decide (x ∈ l2)) && l2.all (fun x => decide (x ∈ l1))

/-- A terminal state parses back to O (up to order of axioms / annotations). -/
def roundTrips (O : Ontology) (g0 : List Triple) (next : State → List State) (s : State) :
    Bool :=
  !terminal next s ||
    match result' O.iri g0 s with
    | some O' => sameSet O'.axioms O.axioms && sameSet O'.annots O.annots
    | none => false

def S1rep : List State := explore (succs .repair G1) 12 [initState exO G1]
theorem c1_repaired_closed : closedB (succs .repair G1) S1rep = true := by decide +kernel
theorem c1_repaired_parses :
    ∀ s, Reach (succs .repair G1) (initState exO G1) s →
      roundTrips O1 G1 (succs .repair G1) s = true :=
  reach_all (by decide +kernel) c1_repaired_closed _ (by decide +kernel)

def S2rep : List State := explore (succs .repair G2) 16 [initState exO G2]
theorem c2_repaired_closed : closedB (succs .repair G2) S2rep = true := by decide +kernel
theorem c2_repaired_parses :
    ∀ s, Reach (succs .repair G2) (initState exO G2) s →
      roundTrips O2 G2 (succs .repair G2) s = true :=
  reach_all (by decide +kernel) c2_repaired_closed _ (by decide +kernel)

def S3rep : List State := explore (succs .repair G3) 14 [initState exO G3]
theorem c3_repaired_closed : closedB (succs .repair G3) S3rep = true := by decide +kernel
theorem c3_repaired_parses :
    ∀ s, Reach (succs .repair G3) (initState exO G3) s →
      roundTrips O3 G3 (succs .repair G3) s = true :=
  reach_all (by decide +kernel) c3_repaired_closed _ (by decide +kernel)

/-- Sanity check that the literal rules do parse the unannotated part of the
fragment: O1 without its axiom annotation round-trips on every rule order. -/
def O1plain : Ontology :=
  ⟨exO, [], [.declAP [] exP, .declAP [] exQ, .declClass [] exA,
             .annotationAssertion [] exP exA litA]⟩
def S1plain : List State := explore (succs .spec (fwd O1plain)) 8 [initState exO (fwd O1plain)]
theorem c1plain_closed : closedB (succs .spec (fwd O1plain)) S1plain = true := by decide +kernel
theorem c1plain_spec_parses :
    ∀ s, Reach (succs .spec (fwd O1plain)) (initState exO (fwd O1plain)) s →
      roundTrips O1plain (fwd O1plain) (succs .spec (fwd O1plain)) s = true :=
  reach_all (by decide +kernel) c1plain_closed _ (by decide +kernel)

/-- Sanity checks that the literal rules work when each triple is reified once:
a single annotated SubClassOf (Table 17) and a single annotated ontology annotation
(Table 10 row 2) both round-trip on every rule order. The failures above are caused
by the shared main triple and by the annotation-assertion case only. -/
def O2single : Ontology :=
  ⟨exO, [], [.declAP [] exQ, .declClass [] exA, .declClass [] exB,
             .subClassOf [⟨[], exQ, lit1⟩] exA exB]⟩
def S2single : List State :=
  explore (succs .spec (fwd O2single)) 12 [initState exO (fwd O2single)]
theorem c2single_closed : closedB (succs .spec (fwd O2single)) S2single = true := by
  decide +kernel
theorem c2single_spec_parses :
    ∀ s, Reach (succs .spec (fwd O2single)) (initState exO (fwd O2single)) s →
      roundTrips O2single (fwd O2single) (succs .spec (fwd O2single)) s = true :=
  reach_all (by decide +kernel) c2single_closed _ (by decide +kernel)

def O3single : Ontology :=
  ⟨exO, [⟨[⟨exQ, lit1⟩], exP, litV⟩], [.declAP [] exP, .declAP [] exQ]⟩
def S3single : List State :=
  explore (succs .spec (fwd O3single)) 12 [initState exO (fwd O3single)]
theorem c3single_closed : closedB (succs .spec (fwd O3single)) S3single = true := by
  decide +kernel
theorem c3single_spec_parses :
    ∀ s, Reach (succs .spec (fwd O3single)) (initState exO (fwd O3single)) s →
      roundTrips O3single (fwd O3single) (succs .spec (fwd O3single)) s = true :=
  reach_all (by decide +kernel) c3single_closed _ (by decide +kernel)

/-! ## Second reading: rounds of matches (review of OWLRDF-2)

Section 3.2.2 ("the triple patterns from Table 10 are matched in G and, for each
matched pattern, ANN(x) is extended ... This process is repeated until no further
matches are possible") and Section 3.2.5 can also be read in ROUNDS: in the current
phase, all pattern instances are matched against the same G, each one's action is
performed, and the union of the matched triples is removed. `roundSucc` builds that
single successor from the one-match successors of `succs` (same phases, same
guards): G keeps the triples that no instance removes, ANN and the axiom list get
the contributions of all instances. -/
def roundSucc (m : Mode) (g0 : List Triple) (s : State) : List State :=
  match rawSuccs m g0 s with
  | [] => []
  | l => [cleanup m g0 ⟨s.g.filter (fun t => l.all (fun s' => decide (t ∈ s'.g))),
           s.ann ++ l.flatMap (fun s' => s'.ann.drop s.ann.length),
           s.axs ++ l.flatMap (fun s' => s'.axs.drop s.axs.length)⟩]

/-- The OWLRDF-1 failure does not depend on the reading: rounds also leave the
owl:Axiom node of the annotated annotation assertion in G. -/
def S1round : List State := explore (roundSucc .spec G1) 8 [initState exO G1]
theorem c1_round_closed : closedB (roundSucc .spec G1) S1round = true := by decide +kernel
theorem c1_round_never_empties :
    ∀ s, Reach (roundSucc .spec G1) (initState exO G1) s → s.g ≠ [] := by
  intro s hr
  have := reach_all (P := fun s => !decide (s.g = [])) (by decide +kernel) c1_round_closed
    (by decide +kernel) s hr
  simpa using this

/-- Under the round reading the OWLRDF-2 witnesses parse back exactly. -/
def S2round : List State := explore (roundSucc .spec G2) 8 [initState exO G2]
theorem c2_round_closed : closedB (roundSucc .spec G2) S2round = true := by decide +kernel
theorem c2_round_parses :
    ∀ s, Reach (roundSucc .spec G2) (initState exO G2) s →
      roundTrips O2 G2 (roundSucc .spec G2) s = true :=
  reach_all (by decide +kernel) c2_round_closed _ (by decide +kernel)

def S3round : List State := explore (roundSucc .spec G3) 8 [initState exO G3]
theorem c3_round_closed : closedB (roundSucc .spec G3) S3round = true := by decide +kernel
theorem c3_round_parses :
    ∀ s, Reach (roundSucc .spec G3) (initState exO G3) s →
      roundTrips O3 G3 (roundSucc .spec G3) s = true :=
  reach_all (by decide +kernel) c3_round_closed _ (by decide +kernel)

/-- The two readings diverge on T(O2): one-match-at-a-time never empties G (parse
error), rounds reach a terminal state whose result is O2 (up to order). -/
theorem c2_readings_diverge :
    (∀ s, Reach (succs .spec G2) (initState exO G2) s → s.g ≠ []) ∧
    (∃ s, Reach (roundSucc .spec G2) (initState exO G2) s ∧
      terminal (roundSucc .spec G2) s = true ∧
      roundTrips O2 G2 (roundSucc .spec G2) s = true) := by
  refine ⟨c2_parse_never_empties, ?_⟩
  obtain ⟨t, r, ht, hp⟩ := pathOK_sound (next := roundSucc .spec G2) (s0 := initState exO G2)
    (P := roundTrips O2 G2 (roundSucc .spec G2)) (p := [0, 0, 0]) (by decide +kernel)
  exact ⟨t, r, ht, hp⟩

theorem c3_readings_diverge :
    (∀ s, Reach (succs .spec G3) (initState exO G3) s → s.g ≠ []) ∧
    (∃ s, Reach (roundSucc .spec G3) (initState exO G3) s ∧
      terminal (roundSucc .spec G3) s = true ∧
      roundTrips O3 G3 (roundSucc .spec G3) s = true) := by
  refine ⟨c3_parse_never_empties, ?_⟩
  obtain ⟨t, r, ht, hp⟩ := pathOK_sound (next := roundSucc .spec G3) (s0 := initState exO G3)
    (P := roundTrips O3 G3 (roundSucc .spec G3)) (p := [0, 0, 0]) (by decide +kernel)
  exact ⟨t, r, ht, hp⟩

/-- Greedy path: always take the first successor until a terminal state. -/
def greedy (next : State → List State) : Nat → State → List Nat
  | 0, _ => []
  | n + 1, s =>
    match next s with
    | [] => []
    | s' :: _ => 0 :: greedy next n s'

/-- Parsing `T(O)` succeeds and is exact: every reachable terminal state returns O,
and some terminal state is reachable. -/
def ParsesExactly (O : Ontology) (g0 : List Triple) (next : State → List State) : Prop :=
  (∀ s, Reach next (initState O.iri g0) s → roundTrips O g0 next s = true) ∧
  ∃ s, Reach next (initState O.iri g0) s ∧ terminal next s = true ∧
    roundTrips O g0 next s = true

theorem parsesExactly_of {O : Ontology} {g0 : List Triple} {next : State → List State}
    {S : List State} (h0 : initState O.iri g0 ∈ S) (hc : closedB next S = true)
    (hall : S.all (roundTrips O g0 next) = true) (p : List Nat)
    (hp : pathOK next (initState O.iri g0) p (roundTrips O g0 next) = true) :
    ParsesExactly O g0 next :=
  ⟨reach_all h0 hc _ hall, pathOK_sound hp⟩

/-- Witness 4 (both defects at once): two annotation assertions that differ only in
their annotations, so one main triple carries two `owl:Axiom` reifications. -/
def O4 : Ontology :=
  ⟨exO, [],
    [.declAP [] exP, .declAP [] exQ, .declClass [] exA,
     .annotationAssertion [⟨[], exQ, lit1⟩] exP exA litA,
     .annotationAssertion [⟨[], exQ, lit2⟩] exP exA litA]⟩
def G4 : List Triple := fwd O4

def S4spec : List State := explore (succs .spec G4) 16 [initState exO G4]
theorem c4_closed : closedB (succs .spec G4) S4spec = true := by decide +kernel
theorem c4_parse_never_empties :
    ∀ s, Reach (succs .spec G4) (initState exO G4) s → s.g ≠ [] := by
  intro s hr
  have := reach_all (P := fun s => !decide (s.g = [])) (by decide +kernel) c4_closed
    (by decide +kernel) s hr
  simpa using this

theorem repair_c1_one : ParsesExactly O1 G1 (succs .repair G1) :=
  parsesExactly_of (S := explore (succs .repair G1) 16 [initState exO G1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (succs .repair G1) 30 (initState exO G1)) (by decide +kernel)

theorem repair_c1_round : ParsesExactly O1 G1 (roundSucc .repair G1) :=
  parsesExactly_of (S := explore (roundSucc .repair G1) 10 [initState exO G1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (roundSucc .repair G1) 30 (initState exO G1)) (by decide +kernel)

theorem repair_c2_one : ParsesExactly O2 G2 (succs .repair G2) :=
  parsesExactly_of (S := explore (succs .repair G2) 16 [initState exO G2])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (succs .repair G2) 30 (initState exO G2)) (by decide +kernel)

theorem repair_c2_round : ParsesExactly O2 G2 (roundSucc .repair G2) :=
  parsesExactly_of (S := explore (roundSucc .repair G2) 10 [initState exO G2])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (roundSucc .repair G2) 30 (initState exO G2)) (by decide +kernel)

theorem repair_c3_one : ParsesExactly O3 G3 (succs .repair G3) :=
  parsesExactly_of (S := explore (succs .repair G3) 16 [initState exO G3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (succs .repair G3) 30 (initState exO G3)) (by decide +kernel)

theorem repair_c3_round : ParsesExactly O3 G3 (roundSucc .repair G3) :=
  parsesExactly_of (S := explore (roundSucc .repair G3) 10 [initState exO G3])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (roundSucc .repair G3) 30 (initState exO G3)) (by decide +kernel)

theorem repair_c1plain_one : ParsesExactly O1plain (fwd O1plain) (succs .repair (fwd O1plain)) :=
  parsesExactly_of (S := explore (succs .repair (fwd O1plain)) 16 [initState exO (fwd O1plain)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (succs .repair (fwd O1plain)) 30 (initState exO (fwd O1plain))) (by decide +kernel)

theorem repair_c1plain_round : ParsesExactly O1plain (fwd O1plain) (roundSucc .repair (fwd O1plain)) :=
  parsesExactly_of (S := explore (roundSucc .repair (fwd O1plain)) 10 [initState exO (fwd O1plain)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (roundSucc .repair (fwd O1plain)) 30 (initState exO (fwd O1plain))) (by decide +kernel)

theorem repair_c2single_one : ParsesExactly O2single (fwd O2single) (succs .repair (fwd O2single)) :=
  parsesExactly_of (S := explore (succs .repair (fwd O2single)) 16 [initState exO (fwd O2single)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (succs .repair (fwd O2single)) 30 (initState exO (fwd O2single))) (by decide +kernel)

theorem repair_c2single_round : ParsesExactly O2single (fwd O2single) (roundSucc .repair (fwd O2single)) :=
  parsesExactly_of (S := explore (roundSucc .repair (fwd O2single)) 10 [initState exO (fwd O2single)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (roundSucc .repair (fwd O2single)) 30 (initState exO (fwd O2single))) (by decide +kernel)

theorem repair_c3single_one : ParsesExactly O3single (fwd O3single) (succs .repair (fwd O3single)) :=
  parsesExactly_of (S := explore (succs .repair (fwd O3single)) 16 [initState exO (fwd O3single)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (succs .repair (fwd O3single)) 30 (initState exO (fwd O3single))) (by decide +kernel)

theorem repair_c3single_round : ParsesExactly O3single (fwd O3single) (roundSucc .repair (fwd O3single)) :=
  parsesExactly_of (S := explore (roundSucc .repair (fwd O3single)) 10 [initState exO (fwd O3single)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (roundSucc .repair (fwd O3single)) 30 (initState exO (fwd O3single))) (by decide +kernel)

theorem repair_c4_one : ParsesExactly O4 G4 (succs .repair G4) :=
  parsesExactly_of (S := explore (succs .repair G4) 16 [initState exO G4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (succs .repair G4) 30 (initState exO G4)) (by decide +kernel)

theorem repair_c4_round : ParsesExactly O4 G4 (roundSucc .repair G4) :=
  parsesExactly_of (S := explore (roundSucc .repair G4) 10 [initState exO G4])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (greedy (roundSucc .repair G4) 30 (initState exO G4)) (by decide +kernel)

/-- Under the repair the two readings agree on the OWLRDF-2 witnesses (both parse
exactly), whereas under the literal text they diverge (`c2_readings_diverge`). -/
theorem repair_readings_agree :
    ParsesExactly O2 G2 (succs .repair G2) ∧ ParsesExactly O2 G2 (roundSucc .repair G2) ∧
    ParsesExactly O3 G3 (succs .repair G3) ∧ ParsesExactly O3 G3 (roundSucc .repair G3) ∧
    ParsesExactly O4 G4 (succs .repair G4) ∧ ParsesExactly O4 G4 (roundSucc .repair G4) :=
  ⟨repair_c2_one, repair_c2_round, repair_c3_one, repair_c3_round, repair_c4_one,
   repair_c4_round⟩

/-- General property of R2 (any graphs, any state): after `cleanup`, a triple that was
reified in the input and is still in G still has a reification in the pre-cleanup
graph, i.e. the repaired process never keeps a main triple whose reifications are
gone, and never removes a main triple while a reification of it is left. -/
theorem repair_cleanup_exact (g0 : List Triple) (s : State) (t : Triple)
    (ht : t ∈ s.g) (hr : reifiedIn g0 t = true) :
    t ∈ (cleanup .repair g0 s).g ↔ reifiedIn s.g t = true := by
  simp only [cleanup, List.mem_filter]
  constructor
  · intro ⟨_, h⟩
    simp [hr] at h
    exact h
  · intro h
    exact ⟨ht, by simp [hr, h]⟩

/-- Repair of the informative proof-sketch slip in RDF-Based Semantics 7.3: take the
data domain as a disjoint copy of LV (here: the right summand of `IR ⊕ LV`); then the
object and data domains are disjoint as the Direct Semantics requires. -/
theorem repair_proofsketch_disjoint {IR LV : Type} (x : IR) (v : LV) :
    (Sum.inl x : IR ⊕ LV) ≠ Sum.inr v := by
  intro h
  cases h

/-! ## Correspondence-theorem proof sketch: Delta_I and Delta_D overlap

RDF-Based Semantics Section 5.1: "IR ≠ ∅", "LV ⊆ IR"; Section 7.3 proof sketch:
"Δ[I] := IR and Δ[D] := LV". Direct Semantics Section 2.2: "Δ[D] is a nonempty set
disjoint with Δ[I]". Modelled with universes as predicates over an arbitrary type. -/
theorem rdfbased_lv_not_disjoint {U : Type} (IR LV : U → Prop)
    (hLV : ∀ x, LV x → IR x) (hne : ∃ x, LV x) :
    ¬ (∀ x, LV x → ¬ IR x) := by
  intro hdisj
  obtain ⟨x, hx⟩ := hne
  exact hdisj x hx (hLV x hx)

/-!
## Headline theorems
* `c1_forward`, `c1_parse_never_empties`, `c1_axiom_node_stuck`
* `c1_round_never_empties`
* `c2_forward`, `c2_parse_never_empties`, `c2_nonconfluent` (one-match reading)
* `c3_forward`, `c3_parse_never_empties`, `c3_nonconfluent` (one-match reading)
* `c2_round_parses`, `c3_round_parses` (round reading)
* `c2_readings_diverge`, `c3_readings_diverge`
* `c1_repaired_parses`, `c2_repaired_parses`, `c3_repaired_parses`
* `c1plain_spec_parses`, `c2single_spec_parses`, `c3single_spec_parses`
* `c4_parse_never_empties`
* `repair_c1_one`, `repair_c1_round`, `repair_c2_one`, `repair_c2_round`, `repair_c3_one`,
  `repair_c3_round`, `repair_c4_one`, `repair_c4_round`, `repair_c1plain_one`,
  `repair_c1plain_round`, `repair_c2single_one`, `repair_c2single_round`,
  `repair_c3single_one`, `repair_c3single_round`, `repair_readings_agree`
* `repair_cleanup_exact`, `repair_proofsketch_disjoint`
* `reach_subset`, `rdfbased_lv_not_disjoint`
-/

end LeanSemanticWeb.Logic.OwlRdfBased
