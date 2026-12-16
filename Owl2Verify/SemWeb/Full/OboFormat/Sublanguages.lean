import Owl2Verify.SemWeb.Full.OboFormat.Translate

/-!
# OBO Flat File Format 1.4: OWL to OBO (§5.11), inferred axioms (§5.4), sublanguages (§6)

* §5.4 "Inferred Axioms": the two rows are checked against the relational reading of
  `equivalent_to_chain` (guide: "equivalent_to_chain(R R1 R2) ==> R1(x y) R2(y z) -> R(x z)
  ... R(x z) -> exists y: R1(x y) R2(y z)"): the first row is sound, the second as printed is
  not (Observation 24), the repaired row is sound.
* §5.11 "OWL to OBO": the document gives three rules and one normative writer behaviour
  (§5.0.4), not a full inverse mapping.  `owlToObo` inverts the basic rows of §5.1, §5.2.1 and
  §5.6 (labels, comments), applies the three rules, and writes every other axiom as an
  `owl-axioms` clause (simplified, see the coverage table).
* §6: every sublanguage characteristic as a check on the processed document or its
  translation; "fully asserted" needs an entailment relation (parameter).
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

open Gram (LexParams defaultLex)

/-! ## §5.4 Inferred axioms: relational check -/

/-- Composition of binary relations (the meaning of `ObjectPropertyChain(R S)`). -/
def Comp {α} (r s : α → α → Prop) : α → α → Prop := fun x z => ∃ y, r x y ∧ s y z

/-- `equivalent_to_chain(R R1 R2)` in the guide's reading: `R = R1 ∘ R2`. -/
def EquivChain {α} (r r1 r2 : α → α → Prop) : Prop := ∀ x z, r x z ↔ Comp r1 r2 x z

/-- Transitivity. -/
def Trans' {α} (r : α → α → Prop) : Prop := ∀ x y z, r x y → r y z → r x z

/-- First row of the table: with `is_transitive(Rel2-ID)`,
`SubObjectPropertyOf(ObjectPropertyChain(T(Rel-ID) T(Rel2-ID)) T(Rel-ID))` holds. -/
theorem inferred_row1_sound {α} (r r1 r2 : α → α → Prop) (h : EquivChain r r1 r2)
    (t : Trans' r2) : ∀ x z, Comp r r2 x z → r x z := by
  intro x z ⟨y, hxy, hyz⟩
  obtain ⟨w, hxw, hwy⟩ := (h x y).1 hxy
  exact (h x z).2 ⟨w, hxw, t w y z hwy hyz⟩

/-- Second row, repaired: with `is_transitive(Rel1-ID)`,
`SubObjectPropertyOf(ObjectPropertyChain(T(Rel1-ID) T(Rel-ID)) T(Rel-ID))` holds. -/
theorem inferred_row2_repaired_sound {α} (r r1 r2 : α → α → Prop) (h : EquivChain r r1 r2)
    (t : Trans' r1) : ∀ x z, Comp r1 r x z → r x z := by
  intro x z ⟨y, hxy, hyz⟩
  obtain ⟨w, hyw, hwz⟩ := (h y z).1 hyz
  exact (h x z).2 ⟨w, t x y w hxy hyw, hwz⟩

/-- Second row, as printed: with `is_transitive(Rel1-ID)`,
`SubObjectPropertyOf(ObjectPropertyChain(T(Rel-ID) T(Rel1-ID)) T(Rel-ID))` does NOT follow.
Counter-model on the natural numbers: `R1 = {(0,1), (2,3)}` (transitive), `R2 = {(1,2)}`,
`R = R1 ∘ R2 = {(0,2)}`; then `(0,3) ∈ R ∘ R1` but `(0,3) ∉ R`. -/
theorem inferred_row2_printed_unsound :
    ¬ ∀ (r r1 r2 : Nat → Nat → Prop), EquivChain r r1 r2 → Trans' r1 → ∀ x z, Comp r r1 x z → r x z := by
  intro hall
  let r1 : Nat → Nat → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 3)
  let r2 : Nat → Nat → Prop := fun y z => y = 1 ∧ z = 2
  let r : Nat → Nat → Prop := fun x z => x = 0 ∧ z = 2
  have hc : EquivChain r r1 r2 := by
    intro x z
    constructor
    · intro ⟨hx, hz⟩; exact ⟨1, Or.inl ⟨hx, rfl⟩, ⟨rfl, hz⟩⟩
    · intro ⟨y, h1, h2⟩
      obtain ⟨hy, hz⟩ := h2
      rcases h1 with ⟨hx, _⟩ | ⟨_, hy'⟩
      · exact ⟨hx, hz⟩
      · omega
  have ht : Trans' r1 := by
    intro x y z h1 h2
    rcases h1 with ⟨_, hy⟩ | ⟨_, hy⟩ <;> rcases h2 with ⟨hy', _⟩ | ⟨hy', _⟩ <;> omega
  have := hall r r1 r2 hc ht 0 3 ⟨2, ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  exact absurd this.2 (by decide)

/-! ## §5.11 OWL to OBO -/

/-- Inverse of §5.9.2 for the IRIs the translation produces from canonical identifiers:
`http://purl.obolibrary.org/obo/P_L` with a canonical prefix `P` and digits `L` becomes `P:L`;
other IRIs are kept as `URL-as-ID`. -/
def compactIRI (i : IRI) : Text :=
  match dropPrefix? oboNS i with
  | some rest =>
    match splitAt1 cUnderscore rest.reverse with
    | some (lrev, prev) =>
      let p := prev.reverse
      let l := lrev.reverse
      if isCanonicalPrefix p && l.all isDigit && !p.contains cUnderscore then p ++ [cColon] ++ l else i
    | none => i
  | none => i

mutual
/-- Does a class expression mention `owl:Thing`? -/
def mentionsThing : CE → Bool
  | .cls i => i == owlNS ++ obo! "Thing"
  | .not x => mentionsThing x
  | .some _ x => mentionsThing x
  | .all _ x => mentionsThing x
  | .exact _ _ x => mentionsThing x
  | .min _ _ x => mentionsThing x
  | .max _ _ x => mentionsThing x
  | .and l => mentionsThingL l
  | .or l => mentionsThingL l
  | .hasValue _ _ => false
/-- Does one of the class expressions mention `owl:Thing`? -/
def mentionsThingL : List CE → Bool
  | [] => false
  | x :: xs => mentionsThing x || mentionsThingL xs
end

/-- One axiom to OBO: the frame identifier and kind it belongs to and the clause (the inverses of
the basic rows), or `none` if the axiom is not in the OBO subset. -/
def axiomToClause : Axiom → Option (Text × FrameKind × Clause)
  | .subClassOf [] (.cls a) (.cls b) => some (compactIRI a, .term, ⟨obo! "is_a", [.id (compactIRI b)], []⟩)
  | .subClassOf [] (.cls a) (.some p (.cls b)) =>
    some (compactIRI a, .term, ⟨obo! "relationship", [.id (compactIRI p), .id (compactIRI b)], []⟩)
  | .equivClasses [] [.cls a, .cls b] => some (compactIRI a, .term, ⟨obo! "equivalent_to", [.id (compactIRI b)], []⟩)
  | .disjointClasses [] [.cls a, .cls b] => some (compactIRI a, .term, ⟨obo! "disjoint_from", [.id (compactIRI b)], []⟩)
  | .subObjProp [] [p] q => some (compactIRI p, .typedef, ⟨obo! "is_a", [.id (compactIRI q)], []⟩)
  | .transitive [] p => some (compactIRI p, .typedef, ⟨obo! "is_transitive", [.bool true], []⟩)
  | .classAssertion [] (.cls c) a => some (compactIRI a, .instance, ⟨obo! "instance_of", [.id (compactIRI c)], []⟩)
  | _ => none

/-- Result of the OWL-to-OBO conversion: the document and the warnings fired. -/
structure O2OResult where
  doc : Doc
  warnings : List Text
  deriving Repr

/-- §5.11 rules on names and comments of one frame: "If a Frame has more than one name after
translation, an arbitrary one is selected, and a warning is fired" (the first one is selected);
"If a Frame has more than one comment after translation, the set of distinct comments for that
frame is concatenated using the \n escape character" (the escape is written in the serialised
form; the abstract value contains a new line). -/
def nameCommentClauses (labels comments : List Text) : List Clause × List Text :=
  let ls := dedup labels
  let cs := dedup comments
  let nameC := match ls.head? with | some l => [⟨obo! "name", [.str l], []⟩] | none => []
  let comC := if cs.isEmpty then [] else [⟨obo! "comment", [.str (joinWith [cLF] cs)], []⟩]
  (nameC ++ comC, if ls.length > 1 then [obo! "more than one name"] else [])

/-- §5.11 "OWL to OBO" (simplified): declarations become frames; the inverses of the basic rows
give clauses; "Any axioms refering to owl:Thing should be removed"; "any axiom that is not
translated according to the standard obo2owl rules must be added as an owl-axioms clause"
(§5.0.4, normative); imports are kept unchanged (§8.4, normative). -/
def owlToObo (o : Ontology) : O2OResult :=
  let label := rdfsNS ++ obo! "label"
  let comment := rdfsNS ++ obo! "comment"
  let decls : List (Text × FrameKind) := o.axioms.filterMap fun ax => match ax with
    | .declClass i => some (i, .term)
    | .declObjProp i => some (i, .typedef)
    | .declAnnProp i => some (i, .typedef)
    | .declInd i => some (i, .instance)
    | _ => none
  let thingAx (ax : Axiom) : Bool := match ax with
    | .subClassOf _ a b => mentionsThing a || mentionsThing b
    | .equivClasses _ l => mentionsThingL l
    | .disjointClasses _ l => mentionsThingL l
    | _ => false
  let kept := o.axioms.filter fun ax => !thingAx ax
  let labelsOf (i : IRI) : List Text := kept.filterMap fun ax => match ax with
    | .annAssertion [] p s (.lit l) => if p == label && s == i then some l.lex else none
    | _ => none
  let commentsOf (i : IRI) : List Text := kept.filterMap fun ax => match ax with
    | .annAssertion [] p s (.lit l) => if p == comment && s == i then some l.lex else none
    | _ => none
  let isDeclOrNameComment (ax : Axiom) : Bool := match ax with
    | .declClass _ | .declObjProp _ | .declAnnProp _ | .declInd _ => true
    | .annAssertion [] p _ (.lit _) => p == label || p == comment
    | _ => false
  let placed := kept.filterMap axiomToClause
  let rest := kept.filter fun ax => !isDeclOrNameComment ax && (axiomToClause ax).isNone
  let frames := decls.map fun (i, k) =>
    let (nc, _) := nameCommentClauses (labelsOf i) (commentsOf i)
    let extra := (placed.filter fun (j, _, _) => j == compactIRI i).map (·.2.2)
    let md := match o.axioms.find? (fun ax => match ax with | .declAnnProp j => j == i | _ => false) with
      | some _ => [⟨obo! "is_metadata_tag", [.bool true], []⟩]
      | none => []
    (⟨k, compactIRI i, nc ++ extra ++ md⟩ : Frame)
  let warns := decls.flatMap fun (i, _) => (nameCommentClauses (labelsOf i) (commentsOf i)).2
  let hdr : List Clause :=
    (match o.iri with | some i => [⟨obo! "ontology", [.str i], []⟩] | none => []) ++
    o.imports.map (fun i => ⟨obo! "import", [.str i], []⟩) ++
    rest.map fun ax => ⟨obo! "owl-axioms", [.str ax.show], []⟩
  ⟨⟨hdr, frames⟩, warns⟩

/-- §5.11 "all classes in an OBO Document are assumed to satisfiable ... An ontology with
unsatisfiable classes is not translateable": no result unless every declared class is satisfiable.
Satisfiability is the OWL 2 Direct Semantics notion, the argument `satisfiable`. -/
def owlToOboChecked (satisfiable : Ontology → IRI → Bool) (o : Ontology) : Option O2OResult :=
  if (o.axioms.filterMap fun ax => match ax with | .declClass i => some i | _ => none).all
      (satisfiable o) then some (owlToObo o) else none

theorem owlToOboChecked_unsat (satisfiable : Ontology → IRI → Bool) (o : Ontology) (i : IRI)
    (hd : Axiom.declClass i ∈ o.axioms) (hu : satisfiable o i = false) :
    owlToOboChecked satisfiable o = none := by
  unfold owlToOboChecked
  have : (o.axioms.filterMap fun ax => match ax with | .declClass i => some i | _ => none).all
      (satisfiable o) = false := by
    simp only [List.all_eq_false, List.mem_filterMap]
    exact ⟨i, ⟨Axiom.declClass i, hd, rfl⟩, by simpa using hu⟩
  simp [this]

/-! ## §6.1 Sublanguage characteristics -/

/-- The term identifiers (§6.1.1 "V be a set of nodes corresponding to all Term frames"). -/
def termIds (d : Doc) : List Text := (d.frames.filter (·.kind == .term)).map (·.id)

/-- §6.1.1 the edge set `E`: "A is_a B ... or relationship: R B", both ends in `V`. -/
def dagEdges (d : Doc) : List (Text × Text) :=
  let v := termIds d
  (d.frames.filter (·.kind == .term)).flatMap fun f =>
    f.clauses.filterMap fun c =>
      match c.tag == obo! "is_a", c.tag == obo! "relationship", c.vals with
      | true, _, [.id b] => if v.contains b then some (f.id, b) else none
      | _, true, [.id _, .id b] => if v.contains b then some (f.id, b) else none
      | _, _, _ => none

/-- Nodes reachable in one or more steps (breadth first; fuel: number of edges + 1). -/
def reachAux (e : List (Text × Text)) : Nat → List Text → List Text → List Text
  | 0, _, seen => seen
  | n + 1, front, seen =>
    let nxt := dedup ((e.filter fun (a, _) => front.contains a).map (·.2))
    let new := nxt.filter fun b => !seen.contains b
    if new.isEmpty then seen else reachAux e n new (seen ++ new)

/-- The nodes reachable from `a` by one or more edges. -/
def reach (e : List (Text × Text)) (a : Text) : List Text :=
  let first := dedup ((e.filter fun (x, _) => x == a).map (·.2))
  reachAux e (e.length + 1) first first

/-- §6.1.1 "The ontology is a DAG if the transitive closure of E contains no cycles". -/
def isDAG (d : Doc) : Bool := (termIds d).all fun a => !(reach (dagEdges d) a).contains a

/-- Kinds of referenced entity, for the three sub-characteristics of §6.1.2. -/
inductive RefKind
  | cls
  | rel
  | ind
  deriving DecidableEq, Repr

/-- §6.1.2 the tags of dangling clauses: "an is_a, relationship, intersection_of, union_of,
transitive_over, equivalent_to_chain, holds_over_chain, disjoint_from, domain or range clause". -/
def danglingTags : List Text :=
  [obo! "is_a", obo! "relationship", obo! "intersection_of", obo! "union_of", obo! "transitive_over",
   obo! "equivalent_to_chain", obo! "holds_over_chain", obo! "disjoint_from", obo! "domain", obo! "range"]

/-- The values of a clause of the listed tags, with the kind of entity each refers to. -/
def refsOf (k : FrameKind) (c : Clause) : List (Text × RefKind) :=
  if !danglingTags.contains c.tag then [] else
  match k, c.vals with
  | .term, [.id x] => [(x, .cls)]
  | .term, [.id r, .id x] => [(r, .rel), (x, .cls)]
  | .typedef, [.id x] =>
    if c.tag == obo! "domain" || c.tag == obo! "range" then [(x, .cls)] else [(x, .rel)]
  | .typedef, [.id x, .id y] => [(x, .rel), (y, .rel)]
  | .instance, [.id r, .id x] => [(r, .rel), (x, .ind)]
  | _, _ => []

/-- §6.1.2 the dangling references: values "not declared in the ontology document.  Here
declaration means there exists a frame with the corresponding identifier." -/
def danglingRefs (d : Doc) : List (Text × RefKind) :=
  dedup <| d.frames.flatMap fun f =>
    (f.clauses.flatMap (refsOf f.kind)).filter fun (x, _) => (frameOf d.frames x).isNone

/-- §6.1.2 "Dangling Classes", "Dangling Relations", "Dangling Individuals". -/
def hasDangling (d : Doc) (k : RefKind) : Bool := (danglingRefs d).any (·.2 == k)

/-- No dangling clauses. -/
def noDangling (d : Doc) : Bool := (danglingRefs d).isEmpty

/-- The properties used in `relationship` clauses of Term frames ("class assertion involving
property P", read as the relationship tags of §6.1.3's example). -/
def usedRelations (d : Doc) : List Text :=
  dedup <| (d.frames.filter (·.kind == .term)).flatMap fun f =>
    (f.withTag (obo! "relationship")).filterMap fun c => match c.vals with
      | [.id r, .id _] => some r | _ => none

/-- `inverse_of` pairs declared in Typedef frames. -/
def inversePairs (d : Doc) : List (Text × Text) :=
  (d.frames.filter (·.kind == .typedef)).flatMap fun f =>
    (f.withTag (obo! "inverse_of")).filterMap fun c => match c.vals with
      | [.id r] => some (f.id, r) | _ => none

/-- §6.1.3 "An ontology is said to be multidirectional if it contains a class assertion involving
property P and a class assertion involving property P', where P is the inverse of P'.  An ontology
is unidirectional if it is not multidirectional." -/
def unidirectional (d : Doc) : Bool :=
  let u := usedRelations d
  !(inversePairs d).any fun (p, q) => u.contains p && u.contains q

/-- §6.1.4 "O' is an ontology consisting only of is_a and relationship tags asserted in O"
(frames kept, other clauses dropped; the header kept for the identifier translation). -/
def assertedPart (d : Doc) : Doc :=
  { d with frames := d.frames.map fun f =>
      { f with clauses := f.clauses.filter fun c => c.tag == obo! "is_a" || c.tag == obo! "relationship" } }

/-- §6.1.4 "O is fully-asserted if there is no SubClassOf axiom that is entailed by O but not by
O'."  The entailment relation of OWL 2 (Direct Semantics) is a parameter. -/
def fullyAsserted (entails : Ontology → Axiom → Prop) (tp : TParams) (d : Doc) : Prop :=
  ∀ o o', translate tp d = some o → translate tp (assertedPart d) = some o' →
    ∀ a b : CE, entails o (.subClassOf [] a b) → entails o' (.subClassOf [] a b)

/-- §6.1.5 "fully labeled if and only if every frame has a "name" tag". -/
def fullyLabeled (d : Doc) : Bool := d.frames.all fun f => !(f.withTag (obo! "name")).isEmpty

/-- The (entity, name) pairs of a document. -/
def namesOf (d : Doc) : List (Text × Text) :=
  d.frames.flatMap fun f => (f.withTag (obo! "name")).filterMap fun c => c.text1.map (f.id, ·)

/-- No two distinct entities share a name. -/
def uniqueNames (l : List (Text × Text)) : Bool :=
  l.all fun (i, n) => l.all fun (j, m) => n != m || i == j

/-- §6.1.6 "uniquely labeled ... including both the source ontology and its full import closure"
(the import closure is given as a list of documents; resolving imports is outside the format). -/
def uniquelyLabeled (d : Doc) (closure : List Doc) : Bool :=
  uniqueNames (namesOf d ++ closure.flatMap namesOf)

/-- §6.1.7 "locally uniquely labeled ... considering only the source ontology". -/
def locallyUniquelyLabeled (d : Doc) : Bool := uniqueNames (namesOf d)

/-- §6.1.8 "no equivalence axioms if the OWL translation contains no EquivalentClasses axioms". -/
def noEquivalenceAxioms (o : Ontology) : Bool :=
  !o.axioms.any fun ax => match ax with | .equivClasses _ _ => true | _ => false

/-- The namespace of a frame. -/
def nsOf (f : Frame) : Option Text := (f.withTag (obo! "namespace")).head?.bind Clause.text1

/-- §6.1.9 "no is_a, relationship, intersection_of (genus portion) or union_of clauses that span two
obo-namespaces" (clauses whose target is declared). -/
def noNamespaceCrossing (d : Doc) : Bool :=
  d.frames.all fun f => f.clauses.all fun c =>
    let tgt : Option Text :=
      match c.tag == obo! "relationship", c.vals with
      | true, [.id _, .id x] => some x
      | false, [.id x] =>
        if c.tag == obo! "is_a" || c.tag == obo! "intersection_of" || c.tag == obo! "union_of" then some x else none
      | _, _ => none
    match tgt.bind (frameOf d.frames) with
    | some g => nsOf g == nsOf f
    | none => true

/-- §6.1.10 "no classes A and B such that there are two asserted relationships connecting A and
B" (is_a and relationship clauses from A to B counted together). -/
def singlyLabeledEdges (d : Doc) : Bool :=
  (d.frames.filter (·.kind == .term)).all fun f =>
    let tgts := f.clauses.filterMap fun c =>
      match c.tag == obo! "is_a", c.tag == obo! "relationship", c.vals with
      | true, _, [.id b] => some b
      | _, true, [.id _, .id b] => some b
      | _, _, _ => none
    tgts.length == (dedup tgts).length

/-- §6.1.11 "no DisjointClasses, DisjointUnion or DisjointObjectProperties axioms" (OWL level). -/
def noDisjointnessOWL (o : Ontology) : Bool :=
  !o.axioms.any fun ax => match ax with
    | .disjointClasses _ _ => true
    | .disjointObjProps _ _ _ => true
    | _ => false

/-- §6.1.11 "On the obo-format level this manifests as no "disjoint_from:" tags." -/
def noDisjointnessOBO (d : Doc) : Bool := d.frames.all fun f => (f.withTag (obo! "disjoint_from")).isEmpty

/-- §6.1.11 (second) "no qualifier blocks". -/
def noQualifierLists (d : Doc) : Bool :=
  d.header.all (·.quals.isEmpty) && d.frames.all fun f => f.clauses.all (·.quals.isEmpty)

/-- §6.1.12 "no owl-axioms header if the header does not contain an "owl-axioms:" tag". -/
def noOwlAxiomsHeader (d : Doc) : Bool := (d.headerWithTag (obo! "owl-axioms")).isEmpty

/-- §6.1.13 "no imports if the header does not contain any "import:" tags". -/
def noImports (d : Doc) : Bool := (d.headerWithTag (obo! "import")).isEmpty

/-! ## §6.2 OBO Basic -/

/-- §6.2 all characteristics except "Fully Asserted" (decidable part). -/
def oboBasicDecidable (tp : TParams) (d : Doc) : Bool :=
  match translate tp d with
  | none => false
  | some o =>
    isDAG d && unidirectional d && noDangling d && fullyLabeled d && noEquivalenceAxioms o &&
      singlyLabeledEdges d && noQualifierLists d && noDisjointnessOWL o && noOwlAxiomsHeader d &&
      noImports d

/-- §6.2 "An ontology is OBO Basic if and only if it has the following characteristics: DAG,
Unidirectional, No Dangling Clauses, Fully Asserted, Fully Labeled, No equivalence axioms, Singly
labeled edges, No qualifier lists, No disjointness axioms, No owl-axioms header, No imports". -/
def oboBasic (entails : Ontology → Axiom → Prop) (tp : TParams) (d : Doc) : Prop :=
  oboBasicDecidable tp d = true ∧ fullyAsserted entails tp d

/-! ## §6.3 Conversion to sub-languages -/

/-- §6.3 "An OBO-Dangling-Clause ontology can be converted to a semantically equivalent ontology
with declarations for all undeclared referenced frames": one empty frame per dangling reference
(classes as Term, relations as Typedef, individuals as Instance frames). -/
def declareDangling (d : Doc) : Doc :=
  { d with frames := d.frames ++ (danglingRefs d).map fun (x, k) =>
      ⟨match k with | .cls => .term | .rel => .typedef | .ind => .instance, x, []⟩ }

end Owl2Verify.SemWeb.Full.OboFormat
