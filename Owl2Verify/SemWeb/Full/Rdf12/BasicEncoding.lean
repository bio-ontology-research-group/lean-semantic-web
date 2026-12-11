import Owl2Verify.SemWeb.Full.Rdf12.Concepts

/-!
  Owl2Verify.SemWeb.Full.Rdf12.BasicEncoding: the "unstar" mapping of RDF 1.2.

  RDF 1.2 Concepts 2.1 delegates "details of encoding "1.2" as "1.2-basic"" to RDF 1.2
  Interoperability [RDF-INTEROP] (W3C Group Note Draft, 23 July 2026,
  https://www.w3.org/TR/rdf12-interop/, saved as `interop-2026-12-11.html`), and Concepts
  Appendix C.1 names it "basic encoding".  It is the successor of the RDF-star "unstar" mapping:
  each triple term is replaced by a fresh blank node described with `rdf:PropositionForm`,
  `rdf:propositionFormSubject`, `rdf:propositionFormPredicate`, `rdf:propositionFormObject`.
  Translated here: Section 3.1 (prose), 3.4.1 basic-encode, 3.4.2 basic-encode-triple-term, and
  3.2 (the reverse transformation, given only as prose: the note's algorithm 3.4.3 is "Issue 2:
  Write this algorithm").  The note is not normative ("the methods and tools provided here are not
  normative").  Completion pass, December 2026.

  Graphs are finite here: lists of triples (a list stands for the set of its members).
-/

namespace Owl2Verify.SemWeb.Full.Rdf12

deriving instance DecidableEq for Except

def rdfPropositionForm : Iri := rdfI "PropositionForm"
def rdfPFSubject : Iri := rdfI "propositionFormSubject"
def rdfPFPredicate : Iri := rdfI "propositionFormPredicate"
def rdfPFObject : Iri := rdfI "propositionFormObject"

/-! ## Fresh blank nodes -/

/-- Largest blank-node id occurring in a term (0 if none). -/
def Term.maxBnode : Term → Nat
  | .bnode b => b.id
  | .tt s p o => max s.maxBnode (max p.maxBnode o.maxBnode)
  | _ => 0

def Triple.maxBnode (t : Triple) : Nat := max t.s.maxBnode (max t.p.maxBnode t.o.maxBnode)

def listMaxBnode : List Triple → Nat
  | [] => 0
  | t :: ts => max t.maxBnode (listMaxBnode ts)

/-! ## 3.4.2 basic-encode-triple-term -/

/-- "a map Mᵢ from triple terms to blank nodes": an association list; keys are compared by RDF
term equality (`Term.norm`, Concepts 3.2). -/
abbrev TTMap := List (Term × BNode)

def TTMap.find (M : TTMap) (t : Term) : Option BNode :=
  (M.find? (fun kv => decide (kv.1.norm = t.norm))).map Prod.snd

/-- The four triples describing a minted blank node (3.4.2 step 4.5). -/
def pfTriples (b : BNode) (s p o : Term) : List Triple :=
  [⟨.bnode b, .iri rdfType, .iri rdfPropositionForm⟩, ⟨.bnode b, .iri rdfPFSubject, s⟩,
   ⟨.bnode b, .iri rdfPFPredicate, p⟩, ⟨.bnode b, .iri rdfPFObject, o⟩]

/-- 3.4.2 "The basic-encode-triple-term algorithm": input a triple term `t` and a map `Mᵢ`;
returns a blank node `b`, a map `Mₒ`, a Basic RDF graph `G`.  The extra `next` / returned number is
the supply of fresh blank nodes ("Let b be a fresh blank node"): ids `next, next+1, ...`.  The
recursion follows the object ("processes it recursively (in case its object is itself a triple
term)").  For a non-triple-term input (never passed by basic-encode) the result is meaningless. -/
def encodeTT (Mi : TTMap) : Nat → Term → BNode × TTMap × List Triple × Nat
  | next, t@(.tt s p o) =>
    match Mi.find t with
    | some b => (b, [], [], next)                                  -- step 3
    | none =>                                                       -- step 4
      let (o', M1, G1, next1) :=                                    -- step 4.2
        match o with
        | .tt .. => let r := encodeTT Mi next o; (Term.bnode r.1, r.2.1, r.2.2.1, r.2.2.2)
        | _ => (o, [], [], next)
      let b : BNode := ⟨next1⟩                                      -- step 4.3
      (b, M1 ++ [(t, b)], G1 ++ pfTriples b s p o', next1 + 1)      -- steps 4.4, 4.5, 5
  | next, _ => (⟨next⟩, [], [], next)

/-! ## 3.4.1 basic-encode -/

/-- "Let inputKind be null" / "basic" / "full". -/
inductive InputKind | basic | full
  deriving DecidableEq

/-- `(s, rdf:type, rdf:PropositionForm)` with a blank-node subject (3.4.1 step 4.1). -/
def Triple.isPFDecl (t : Triple) : Bool :=
  (match t.s with | .bnode _ => true | _ => false) &&
  decide (t.p = .iri rdfType) && decide (t.o = .iri rdfPropositionForm)

def Term.isTT : Term → Bool | .tt .. => true | _ => false

/-- 3.4.1 step 4, the loop over the triples of Gᵢ, with the map M, inputKind and the fresh-node
supply as state.  Errors are `Except.error`. -/
def encodeLoop : TTMap → Option InputKind → Nat → List Triple → Except String (List Triple)
  | _, _, _, [] => .ok []
  | M, kind, next, t :: rest =>
    -- step 4.1
    let kind1 : Except String (Option InputKind) :=
      if t.isPFDecl then (if kind = some .full then .error "PropositionForm in a Full graph"
        else .ok (some .basic)) else .ok kind
    match kind1 with
    | .error e => .error e
    | .ok kind1 =>
      if t.o.isTT then
        -- step 4.2
        if kind1 = some .basic then .error "triple term in a basic-encoded graph" else
        let (b, M', G', next') := encodeTT M next t.o
        match encodeLoop (M ++ M') (some .full) next' rest with
        | .error e => .error e
        | .ok r => .ok (G' ++ ⟨t.s, t.p, .bnode b⟩ :: r)            -- steps 4.2.4-4.2.6, 4.3
      else
        match encodeLoop M kind1 next rest with
        | .error e => .error e
        | .ok r => .ok (t :: r)                                       -- step 4.3

/-- 3.4.1 "The basic-encode algorithm": returns a Basic RDF graph or an error.  Fresh blank nodes
are numbered above every blank node of the input. -/
def basicEncode (Gi : List Triple) : Except String (List Triple) :=
  encodeLoop [] none (listMaxBnode Gi + 1) Gi

/-! ## 3.2 From Basic to Full (the reverse transformation) -/

/-- Replace a blank node by a term, everywhere (also inside triple terms). -/
def Term.replaceBnode (b : BNode) (r : Term) : Term → Term
  | .bnode c => if c = b then r else .bnode c
  | .tt s p o => .tt (Term.replaceBnode b r s) (Term.replaceBnode b r p) (Term.replaceBnode b r o)
  | t => t

def Triple.replaceBnode (b : BNode) (r : Term) (t : Triple) : Triple :=
  ⟨Term.replaceBnode b r t.s, Term.replaceBnode b r t.p, Term.replaceBnode b r t.o⟩

/-- The values `x` with `(b, prop, x)` in the graph (without repetitions). -/
def propValues (G : List Triple) (b : BNode) (prop : Iri) : List Term :=
  (G.filterMap fun t => if t.s = .bnode b ∧ t.p = .iri prop then some t.o else none).eraseDups

def Term.mentionsBnode (b : BNode) : Term → Bool
  | .bnode c => decide (c = b)
  | .tt s p o => s.mentionsBnode b || p.mentionsBnode b || o.mentionsBnode b
  | _ => false

/-- 3.2, for one blank node `b`: "locating each asserted triple (b, rdf:type, rdf:PropositionForm)
... along with the three associated asserted triples ...; removing these four triples from the
graph; and replacing all remaining occurrences of b appearing in the graph with the triple term
(s, p, o)".  Error "if, for a given b, it can not unambiguously determine s, p, or o (i.e., if one
of the properties of b ... is missing or duplicated)".  MODELLING: a component that mentions `b`
itself (a cycle, possible only in input that was not produced by basic encoding) is also an error. -/
def decodeOne (G : List Triple) (b : BNode) : Except String (List Triple) :=
  match propValues G b rdfPFSubject, propValues G b rdfPFPredicate, propValues G b rdfPFObject with
  | [s], [p], [o] =>
    if s.mentionsBnode b || p.mentionsBnode b || o.mentionsBnode b then .error "cyclic proposition form"
    else
      let four := pfTriples b s p o
      .ok ((G.filter fun t => !(four.contains t)).map (Triple.replaceBnode b (.tt s p o)))
  | _, _, _ => .error "missing or duplicated propositionForm property"

/-- The blank nodes declared `rdf:PropositionForm`. -/
def pfNodes (G : List Triple) : List BNode :=
  (G.filterMap fun t => if t.isPFDecl then (match t.s with | .bnode b => some b | _ => none)
    else none).eraseDups

def decodeAll : List BNode → List Triple → Except String (List Triple)
  | [], G => .ok G
  | b :: bs, G => match decodeOne G b with
    | .error e => .error e
    | .ok G' => decodeAll bs G'

/-- 3.2 "Reverting a basic encoded graph to its original form", with the error of 3.2/3.3: "if
the input graph contains at the same time a triple term and an asserted triple (b, rdf:type,
rdf:PropositionForm) where b is [a] blank node". -/
def basicDecode (G : List Triple) : Except String (List Triple) :=
  let nodes := pfNodes G
  if !nodes.isEmpty && G.any (fun t => t.o.isTT) then .error "triple term and PropositionForm together"
  else decodeAll nodes G

/-! ## Examples of Section 3.1.1 -/

def exNS (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩

/-- Example 2 of the note: "_:r1 rdf:reifies <<( ex:s ex:p ex:o )>>. _:r1 ex:q "some value"." -/
def interopEx2 : List Triple :=
  [⟨.bnode ⟨0⟩, .iri rdfReifies, .tt (exNS "s") (exNS "p") (exNS "o")⟩,
   ⟨.bnode ⟨0⟩, exNS "q", .lit (Literal.simple "some value")⟩]

/-- Example 3 of the note: "The result of basic encoding the dataset above" (with `_:gen1` the
blank node with id 1). -/
def interopEx3 : List Triple :=
  pfTriples ⟨1⟩ (exNS "s") (exNS "p") (exNS "o") ++
  [⟨.bnode ⟨0⟩, .iri rdfReifies, .bnode ⟨1⟩⟩,
   ⟨.bnode ⟨0⟩, exNS "q", .lit (Literal.simple "some value")⟩]

/-- 3.1.1: basic-encode maps Example 2 to Example 3 (the same set of triples; the list order is
the order in which the algorithm adds them). -/
theorem interop_example : basicEncode interopEx2 = .ok interopEx3 := by decide +kernel

/-- 3.2 applied to Example 3 gives back Example 2 ("Information preserving"). -/
theorem interop_example_decode : basicDecode interopEx3 = .ok interopEx2 := by
  decide +kernel

/-- A nested triple term: `ex:a ex:b <<( ex:c ex:d <<( ex:e ex:f ex:g )>> )>>` (the rdfs14
example of RDF 1.2 Semantics 9.2.1). -/
def nestedG : List Triple :=
  [⟨exNS "a", exNS "b", .tt (exNS "c") (exNS "d") (.tt (exNS "e") (exNS "f") (exNS "g"))⟩]

/-- 3.4.2: the inner triple term gets its own blank node (`_:1`), the outer one `_:2`. -/
theorem nested_encode : basicEncode nestedG = .ok
    (pfTriples ⟨1⟩ (exNS "e") (exNS "f") (exNS "g") ++ pfTriples ⟨2⟩ (exNS "c") (exNS "d") (.bnode ⟨1⟩) ++
     [⟨exNS "a", exNS "b", .bnode ⟨2⟩⟩]) := by
  decide +kernel

/-- Round trip on the nested example. -/
theorem nested_roundtrip : (basicEncode nestedG).bind basicDecode = .ok nestedG := by decide +kernel

/-- 3.4.1: the same triple term twice is encoded once (the map M). -/
theorem shared_tt_encoded_once :
    basicEncode [⟨exNS "a", exNS "p", .tt (exNS "s") (exNS "p") (exNS "o")⟩,
                 ⟨exNS "b", exNS "p", .tt (exNS "s") (exNS "p") (exNS "o")⟩] =
    .ok (pfTriples ⟨1⟩ (exNS "s") (exNS "p") (exNS "o") ++
      [⟨exNS "a", exNS "p", .bnode ⟨1⟩⟩, ⟨exNS "b", exNS "p", .bnode ⟨1⟩⟩]) := by
  decide +kernel

/-- 3.1 / 3.3: a Full graph that also declares a blank-node `rdf:PropositionForm` is rejected. -/
theorem encode_rejects_hybrid :
    (match basicEncode [⟨.bnode ⟨0⟩, .iri rdfType, .iri rdfPropositionForm⟩,
        ⟨exNS "a", exNS "p", .tt (exNS "s") (exNS "p") (exNS "o")⟩] with
      | .error _ => true | .ok _ => false) = true := by decide +kernel

/-- 3.2: a missing `rdf:propositionFormObject` is an error. -/
theorem decode_rejects_incomplete :
    (match basicDecode (pfTriples ⟨1⟩ (exNS "s") (exNS "p") (exNS "o")).dropLast with
      | .error _ => true | .ok _ => false) = true := by decide +kernel

/-! ## Idempotence on Basic graphs (3, "Idempotent") -/

/-- "basic encoding a graph ... that is already complying with RDF Basic (i.e., containing no
triple term) must result in the same graph" -- proved for graphs whose objects are not triple
terms (for RDF triples this is "no triple term appears"). -/
theorem encodeLoop_basic (M : TTMap) (next : Nat) :
    ∀ (G : List Triple) (kind : Option InputKind), kind ≠ some .full →
      (∀ t ∈ G, t.o.isTT = false) → encodeLoop M kind next G = .ok G := by
  intro G
  induction G with
  | nil => intro _ _ _; rfl
  | cons t rest ih =>
    intro kind hk hG
    have ht : t.o.isTT = false := hG t (List.mem_cons_self ..)
    have hr : ∀ t ∈ rest, t.o.isTT = false := fun t' h => hG t' (List.mem_cons_of_mem _ h)
    unfold encodeLoop
    by_cases hpf : t.isPFDecl = true
    · simp only [hpf, hk, ht, ↓reduceIte, Bool.false_eq_true]
      rw [ih (some .basic) (by simp) hr]
    · simp only [hpf, ht, ↓reduceIte, Bool.false_eq_true]
      rw [ih kind hk hr]

theorem basicEncode_basic (G : List Triple) (hG : ∀ t ∈ G, t.o.isTT = false) :
    basicEncode G = .ok G :=
  encodeLoop_basic [] _ G none (by simp) hG

/-- 3.2: "this transformation has no effect on any RDF graph ... that does not use the
rdf:PropositionForm type". -/
theorem basicDecode_noPF (G : List Triple) (h : pfNodes G = []) : basicDecode G = .ok G := by
  unfold basicDecode
  simp [h, decodeAll]

end Owl2Verify.SemWeb.Full.Rdf12
