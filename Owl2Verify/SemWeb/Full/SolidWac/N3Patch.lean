import Owl2Verify.SemWeb.Full.SolidWac.Wac
/-!
  Owl2Verify.SemWeb.Full.SolidWac.N3Patch

  Solid Protocol 5.3.1 "Modifying Resources Using N3 Patches": the structure of an N3 Patch
  document, the general constraints, the additional constraints the Solid Protocol governs
  (else 422), the access modes a patch requires, and the eight-step application algorithm.

  Modelling notes.
  * N3 parsing is a parameter: a patch document is given as its list of N3 statements whose
    objects are terms or cited formulae.  A formula is a list of items, each a triple / triple
    pattern or `other` (any other N3 construct: a nested formula, a rule, a path, ...), which is
    what the constraint "non-nested cited formulae ... consisting only of triples and/or triple
    patterns" needs to observe.
  * Blank nodes in `?conditions` are matched as constants (the document speaks of "variable
    mappings" only; Observation 8).
  * Mappings are compared on the variables of `?conditions` ("multiple mappings" = more than one
    distinct mapping).
-/

namespace Owl2Verify.SemWeb.Full.SolidWac

/-- A term of a triple pattern (SPARQL 1.1 Query: a term or a variable). -/
inductive PTerm where
  | t (x : Term)
  | var (v : String)
  deriving DecidableEq, Repr

/-- A triple or triple pattern. -/
structure PTriple where
  s : PTerm
  p : PTerm
  o : PTerm
  deriving DecidableEq, Repr

/-- An item of a cited formula: a triple (pattern), or another N3 construct. -/
inductive FItem where
  | tp (x : PTriple)
  | other
  deriving DecidableEq, Repr

/-- The object of an N3 statement: a term, or a cited formula `{ ... }`. -/
inductive N3Obj where
  | t (x : PTerm)
  | formula (items : List FItem)
  deriving DecidableEq, Repr

/-- An N3 statement of the patch document. -/
structure N3Stmt where
  s : PTerm
  p : PTerm
  o : N3Obj
  deriving DecidableEq, Repr

/-- "An N3 Patch is a document in the Notation3 (N3) format [N3], identified by the media type
text/n3": its statements (parsing is a parameter). -/
abbrev N3Doc := List N3Stmt

/-- The media type of N3 Patch documents. -/
def n3MediaType : String := "text/n3"

/-- IRI term helper. -/
def piri (x : String) : PTerm := .t (.iri x)

/-- A statement that identifies a patch resource: one of the triple patterns of 5.3.1
(`?patch rdf:type solid:Patch`, `?patch solid:deletes ?deletions`, `?patch solid:inserts
?insertions`, `?patch solid:where ?conditions`); `solid:InsertDeletePatch` typing too. -/
def isPatchStmt (st : N3Stmt) : Bool :=
  decide (st.p = piri V.solidDeletes) || decide (st.p = piri V.solidInserts) ||
  decide (st.p = piri V.solidWhere) ||
  (decide (st.p = piri V.rdfType) &&
    (decide (st.o = .t (piri V.solidPatch)) || decide (st.o = .t (piri V.solidInsertDeletePatch))))

/-- The patch resources of a document (distinct subjects of patch statements). -/
def patchResources (d : N3Doc) : List PTerm := dedup ((d.filter isPatchStmt).map (·.s))

/-- The objects of statements `(s, p, ?)`. -/
def valuesOf (d : N3Doc) (s : PTerm) (p : String) : List N3Obj :=
  (d.filter (fun st => decide (st.s = s ∧ st.p = piri p))).map (·.o)

/-- A formula "consisting only of triples and/or triple patterns". -/
def simpleFormula : N3Obj → Option (List PTriple)
  | .formula items => items.mapM (fun i => match i with | .tp x => some x | .other => none)
  | .t _ => none

/-! ## General constraints (5.3.1, first list) -/

/-- 5.3.1: "A patch document MUST contain one or more patch resources." -/
def G1 (d : N3Doc) : Bool := !(patchResources d).isEmpty

/-- 5.3.1: "A patch resource MUST be identified by a URI or blank node". -/
def G2 (d : N3Doc) : Bool :=
  (patchResources d).all (fun s => match s with | .t (.iri _) | .t (.bnode _) => true | _ => false)

/-- 5.3.1: "A patch resource MUST contain at most one triple of the form ?patch solid:deletes
?deletions" (likewise `solid:inserts`, `solid:where`). -/
def G456 (d : N3Doc) : Bool :=
  (patchResources d).all (fun s =>
    [V.solidDeletes, V.solidInserts, V.solidWhere].all (fun p => (valuesOf d s p).length ≤ 1))

/-- 5.3.1: "When present, ?deletions, ?insertions, and ?conditions MUST be non-nested cited
formulae [N3] consisting only of triples and/or triple patterns [SPARQL11-QUERY]." -/
def G7 (d : N3Doc) : Bool :=
  (patchResources d).all (fun s =>
    [V.solidDeletes, V.solidInserts, V.solidWhere].all (fun p =>
      (valuesOf d s p).all (fun o => (simpleFormula o).isSome)))

/-- All general constraints. -/
def generalOk (d : N3Doc) : Bool := G1 d && G2 d && G456 d && G7 d

/-! ## The patch resource and the constraints governed by the Solid Protocol -/

/-- The content of a patch resource: "When not present, they are presumed to be the empty
formula {}." -/
structure Patch where
  id : PTerm
  deletes : List PTriple
  inserts : List PTriple
  conds : List PTriple
  deriving DecidableEq, Repr

/-- The formula value of `p` for resource `s`, `{}` when absent. -/
def formulaOf (d : N3Doc) (s : PTerm) (p : String) : List PTriple :=
  match valuesOf d s p with
  | o :: _ => (simpleFormula o).getD []
  | [] => []

/-- Variables of a pattern term / triple / formula. -/
def PTerm.vars : PTerm → List String
  | .var v => [v]
  | .t _ => []

/-- Variables of a triple pattern. -/
def PTriple.vars (x : PTriple) : List String := x.s.vars ++ x.p.vars ++ x.o.vars

/-- Variables of a formula. -/
def fvars (f : List PTriple) : List String := f.flatMap PTriple.vars

/-- A pattern term is a blank node. -/
def PTerm.isBnode : PTerm → Bool
  | .t (.bnode _) => true
  | _ => false

/-- A formula contains a blank node. -/
def hasBnode (f : List PTriple) : Bool := f.any (fun x => x.s.isBnode || x.p.isBnode || x.o.isBnode)

/-- 5.3.1, second list: "The patch document MUST contain exactly one patch resource, identified
by one or more of the triple patterns described above, which all share the same ?patch
subject." -/
def S1 (d : N3Doc) : Bool := (patchResources d).length == 1

/-- 5.3.1: "A patch resource MUST contain a triple ?patch rdf:type solid:InsertDeletePatch." -/
def S2 (d : N3Doc) : Bool :=
  (patchResources d).all (fun s => d.contains ⟨s, piri V.rdfType, .t (piri V.solidInsertDeletePatch)⟩)

/-- 5.3.1: "The ?insertions and ?deletions formulae MUST NOT contain variables that do not occur
in the ?conditions formula." -/
def S3 (d : N3Doc) : Bool :=
  (patchResources d).all (fun s =>
    let cv := fvars (formulaOf d s V.solidWhere)
    (fvars (formulaOf d s V.solidInserts) ++ fvars (formulaOf d s V.solidDeletes)).all
      (fun v => cv.contains v))

/-- 5.3.1: "The ?insertions and ?deletions formulae MUST NOT contain blank nodes." -/
def S4 (d : N3Doc) : Bool :=
  (patchResources d).all (fun s =>
    !hasBnode (formulaOf d s V.solidInserts) && !hasBnode (formulaOf d s V.solidDeletes))

/-- 5.3.1: "Servers MUST respond with a 422 status code [RFC4918] if a patch document does not
satisfy all of the above constraints."  `none` means 422; otherwise the patch resource. -/
def parsePatch (d : N3Doc) : Option Patch :=
  if generalOk d && S1 d && S2 d && S3 d && S4 d then
    match patchResources d with
    | [s] => some ⟨s, formulaOf d s V.solidDeletes, formulaOf d s V.solidInserts,
                   formulaOf d s V.solidWhere⟩
    | _ => none
  else none

/-! ## Required access modes -/

/-- 5.3.1: "When ?conditions is non-empty, servers MUST treat the request as a Read operation.
When ?insertions is non-empty, servers MUST (also) treat the request as an Append operation.
When ?deletions is non-empty, servers MUST treat the request as a Read and Write operation."
Each listed mode is required (an Append requirement is met by Write, WAC 5.3). -/
def Patch.modes (p : Patch) : List Mode :=
  (if p.conds.isEmpty then [] else [.read]) ++ (if p.inserts.isEmpty then [] else [.append]) ++
  (if p.deletes.isEmpty then [] else [.read, .write])

/-! ## Application algorithm -/

/-- A variable mapping. -/
abbrev Mapping := List (String × Term)

/-- Look up a variable. -/
def lookupVar (μ : Mapping) (v : String) : Option Term := (μ.find? (fun p => p.1 == v)).map (·.2)

/-- Match a pattern term against a term, extending `μ`. -/
def matchTerm (μ : Mapping) (pt : PTerm) (x : Term) : Option Mapping :=
  match pt with
  | .t y => if y = x then some μ else none
  | .var v => match lookupVar μ v with
    | some y => if y = x then some μ else none
    | none => some ((v, x) :: μ)

/-- Match a triple pattern against a triple. -/
def matchTriple (μ : Mapping) (pt : PTriple) (tr : Triple) : Option Mapping :=
  (matchTerm μ pt.s tr.s).bind (fun μ1 => (matchTerm μ1 pt.p tr.p).bind (fun μ2 => matchTerm μ2 pt.o tr.o))

/-- All mappings extending `μ` under which every pattern of the formula gives a triple of the
dataset (step 2). -/
def solutions (D : Graph) : List PTriple → Mapping → List Mapping
  | [], μ => [μ]
  | p :: ps, μ => D.flatMap (fun tr => match matchTriple μ p tr with
      | some μ' => solutions D ps μ'
      | none => [])

/-- The distinct mappings of step 2, each as its values on the variables of `?conditions`. -/
def distinctMappings (D : Graph) (conds : List PTriple) : List Mapping :=
  let vs := dedup (fvars conds)
  let keyOf (μ : Mapping) : List (Option Term) := vs.map (lookupVar μ)
  let sols := solutions D conds []
  let keys := dedup (sols.map keyOf)
  keys.map (fun k => (vs.zip k).filterMap (fun p => p.2.map (fun x => (p.1, x))))

/-- Instantiate a pattern term (none: unbound variable). -/
def instTerm (μ : Mapping) : PTerm → Option Term
  | .t x => some x
  | .var v => lookupVar μ v

/-- Instantiate a triple pattern (step 4). -/
def instTriple (μ : Mapping) (pt : PTriple) : Option Triple :=
  (instTerm μ pt.s).bind (fun s => (instTerm μ pt.p).bind (fun p => (instTerm μ pt.o).map (fun o => ⟨s, p, o⟩)))

/-- Blank node labels of a graph. -/
def bnodeLabels (g : Graph) : List String :=
  g.flatMap (fun t => [t.s, t.p, t.o].filterMap (fun x => match x with | .bnode b => some b | _ => none))

/-- A label not in `used`, derived from `l` (one of the `used.length + 1` candidates is free). -/
def freshLabel (used : List String) (l : String) : String :=
  ((List.range (used.length + 1)).map (fun k => l ++ "_" ++ toString k)).find? (fun c => !used.contains c)
    |>.getD l

/-- Step 7: "with each blank node from ?insertions resulting in a newly created blank node". -/
def freshenBnodes (used : List String) (g : Graph) : Graph :=
  let ren (x : Term) : Term := match x with | .bnode b => .bnode (freshLabel used b) | y => y
  g.map (fun t => ⟨ren t.s, ren t.p, ren t.o⟩)

/-- The outcome of applying a patch: the new graph, or an error status. -/
inductive PatchOutcome where
  | ok (g : Graph)
  | err (status : Nat)
  deriving DecidableEq, Repr

/-- 5.3.1: "Servers MUST process a patch resource against the target document as follows:
1. Start from the RDF dataset in the target document, or an empty RDF dataset if the target
resource does not exist yet.
2. If ?conditions is non-empty, find all (possibly empty) variable mappings such that all of
the resulting triples occur in the dataset.
3. If no such mapping exists, or if multiple mappings exist, the server MUST respond with a 409
status code.
4. The resulting variable mapping is propagated to the ?deletions and ?insertions formulae to
obtain two sets of resulting triples.
5. If the set of triples resulting from ?deletions is non-empty and the dataset does not contain
all of these triples, the server MUST respond with a 409 status code.
6. The triples resulting from ?deletions are to be removed from the RDF dataset.
7. The triples resulting from ?insertions are to be added to the RDF dataset, with each blank
node from ?insertions resulting in a newly created blank node.
8. The combination of deletions followed by insertions then forms the new resource state of the
RDF document, and the server responds with the appropriate status code."
An empty `?conditions` gives the single empty mapping.  An unbound variable in step 4 cannot
occur under S3; it is answered 422. -/
def applyPatch (target : Option Graph) (p : Patch) : PatchOutcome :=
  let D := target.getD []                                       -- step 1
  match distinctMappings D p.conds with                         -- step 2
  | [μ] =>
    match p.deletes.mapM (instTriple μ), p.inserts.mapM (instTriple μ) with   -- step 4
    | some dels, some ins =>
      if !dels.isEmpty && !dels.all (fun t => D.contains t) then .err 409     -- step 5
      else
        let D6 := D.filter (fun t => !dels.contains t)                       -- step 6
        let D7 := D6 ++ freshenBnodes (bnodeLabels D) ins                   -- step 7
        .ok (dedup D7)                                                       -- step 8
    | _, _ => .err 422
  | _ => .err 409                                                            -- step 3

/-- The whole of 5.3.1 for one document: constraints (422), then the algorithm. -/
def processN3Patch (target : Option Graph) (d : N3Doc) : PatchOutcome :=
  match parsePatch d with
  | none => .err 422
  | some p => applyPatch target p

/-! ## Properties -/

/-- Membership is preserved by `dedup`. -/
theorem mem_dedup {α : Type} [DecidableEq α] (x : α) (l : List α) (hx : x ∈ l) : x ∈ dedup l := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [dedup]
    split
    · rcases List.mem_cons.mp hx with h1 | h1
      · subst h1; exact ih (by assumption)
      · exact ih h1
    · rcases List.mem_cons.mp hx with h1 | h1
      · subst h1; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h1)

/-- Without deletions, a successful patch only adds: every triple of the target remains. -/
theorem no_delete_monotone (D : Graph) (p : Patch) (g : Graph)
    (hd : p.deletes = []) (h : applyPatch (some D) p = .ok g) :
    ∀ t ∈ D, t ∈ g := by
  intro t ht
  unfold applyPatch at h
  dsimp only [Option.getD] at h
  split at h
  · split at h
    · rename_i dels ins hdi hins
      rw [hd] at hdi
      simp only [List.mapM_nil] at hdi
      have hdels : dels = [] := by
        cases hdi; rfl
      subst hdels
      simp at h
      rw [← h]
      exact mem_dedup _ _ (List.mem_append_left _ (by simp [ht]))
    · simp at h
  · simp at h

end Owl2Verify.SemWeb.Full.SolidWac
