import Owl2Verify.SemWeb.Full.Rdfc10.Core

/-!
  Owl2Verify.SemWeb.Full.Rdfc10.Urgna2012

  Appendix C (informative): URGNA2012 "differs from the stated algorithm in the following ways"
  (four bullets).  Each bullet is transcribed as a variant of the corresponding `Core`
  function; everything else (Issue Identifier, the main algorithm's steps, the permutation
  search, serialization) is the RDFC-1.0 text, so the variant functions below are copies of the
  `Core` ones with only the stated differences.  The appendix does not name a hash algorithm
  for URGNA2012; it stays the `Params.hash` parameter.

  Appendix B (URDNA2015) is not transcribed: it says only that "some control characters were
  previously represented without escaping", without saying which.
-/

namespace Owl2Verify.SemWeb.Full.Rdfc10
namespace Urgna2012

/-- App. C bullet 1: "In 4.6 Hash First Degree Quads, if any blank node was used in the graph
    name position in the quad, then the value was serialized using the special blank node
    identifier, g, instead of z."  Read literally: a graph-name blank node that would get `z`
    gets `g`; the reference node keeps `a`. -/
def quadNQFirstDegree (reference : Str) (q : Quad) : Str :=
  termNQ (firstDegreeLabel reference) q.subject ++ [32] ++
  termNQ (firstDegreeLabel reference) q.predicate ++ [32] ++
  termNQ (firstDegreeLabel reference) q.object ++ [32] ++
  (match q.graphName with
   | some g => termNQ (fun b => if b = reference then str "a" else str "g") g ++ [32]
   | none => []) ++ [46, 10]

def firstDegreeNQuads (st : CanonicalizationState) (reference : Str) : List Str :=
  (st.quadsFor reference).map (quadNQFirstDegree reference)

def hashFirstDegreeQuads (P : Params) (st : CanonicalizationState) (reference : Str) : Str :=
  P.hash.digest (sortBy P.lt id (firstDegreeNQuads st reference)).flatten

/-- App. C bullet 3: "the position parameter ... was instead modeled as a direction parameter,
    where it could have the value p, for property, when the related blank node was a subject
    and the value r, for reverse or reference, when the related blank node was an object". -/
inductive Direction where
  | p | r
  deriving DecidableEq, Repr

def Direction.toStr : Direction → Str
  | .p => str "p"
  | .r => str "r"

/-- §4.7.3 with App. C bullet 2: "value of the predicate was not delimited by < and >; there were
    no delimiters" (and the first degree hash of bullet 1). -/
def hashRelatedBlankNodeInput (P : Params) (st : CanonicalizationState) (related : Str)
    (quad : Quad) (issuer : IdentifierIssuer) (d : Direction) : Str :=
  let input := d.toStr ++ predicateValue quad
  match st.canonicalIssuer.issued? related, issuer.issued? related with
  | some c, _ => input ++ str "_:" ++ c
  | none, some t => input ++ str "_:" ++ t
  | none, none => input ++ hashFirstDegreeQuads P st related

def hashRelatedBlankNode (P : Params) (st : CanonicalizationState) (related : Str)
    (quad : Quad) (issuer : IdentifierIssuer) (d : Direction) : Str :=
  P.hash.digest (hashRelatedBlankNodeInput P st related quad issuer d)

/-- App. C bullet 4: "building the H[n] was done as follows: 1. For each quad in quads: 1.1 If the
    quad's subject is a blank node that does not match identifier, set hash to the result of
    the Hash Related Blank Node algorithm, passing the blank node identifier for subject as
    related, quad, issuer, and p as position. 1.2 Otherwise, if quad's object is a blank node
    that does not match identifier, set hash to ... passing the blank node identifier for
    object as related, quad, issuer, and r as position. 1.3 Otherwise, continue to the next
    quad. 1.4 Add a mapping of hash to the blank node identifier for the component that matched
    (subject or object) to H[n], adding an entry as necessary." -/
def relatedHashMap (P : Params) (st : CanonicalizationState) (identifier : Str)
    (issuer : IdentifierIssuer) : OMap (List Str) :=
  (st.quadsFor identifier).foldl (fun hn quad =>
    match quad.subject, quad.object with
    | .blank s, _ =>
      if s ≠ identifier then hn.append (hashRelatedBlankNode P st s quad issuer .p) s
      else match quad.object with
        | .blank o => if o ≠ identifier then hn.append (hashRelatedBlankNode P st o quad issuer .r) o
                      else hn
        | _ => hn
    | _, .blank o =>
      if o ≠ identifier then hn.append (hashRelatedBlankNode P st o quad issuer .r) o else hn
    | _, _ => hn) []

/-- §4.8.3 with the URGNA2012 H[n] (steps 4-6 as in `Core.hashNDegreeQuads`). -/
def hashNDegreeQuads (P : Params) (st : CanonicalizationState) :
    Nat → Str → IdentifierIssuer → M (Str × IdentifierIssuer)
  | 0, _, _ => throw .depthExceeded
  | depth + 1, identifier, issuer0 => do
    tickCall
    let hn := relatedHashMap P st identifier issuer0
    let mut dataToHash : Str := []
    let mut issuer := issuer0
    for (relatedHash, blankNodeList) in sortBy P.lt (·.1) hn do
      dataToHash := dataToHash ++ relatedHash
      let mut chosenPath : Str := []
      let mut chosenIssuer : Option IdentifierIssuer := none
      for p in permutations blankNodeList do
        tickPerm
        let mut issuerCopy := issuer
        let mut path : Str := []
        let mut recursionList : List Str := []
        let mut skip := false
        for related in p do
          match st.canonicalIssuer.issued? related with
          | some c => path := path ++ str "_:" ++ c
          | none =>
            if (issuerCopy.issued? related).isNone then
              recursionList := recursionList ++ [related]
            let (tid, ic) := issueIdentifier issuerCopy related
            issuerCopy := ic
            path := path ++ str "_:" ++ tid
          if shouldSkip P.lt chosenPath path && P.earlyExit then
            skip := true
            break
        if !skip then
          for related in recursionList do
            let result ← hashNDegreeQuads P st depth related issuerCopy
            let (tid, ic) := issueIdentifier issuerCopy related
            issuerCopy := ic
            path := path ++ str "_:" ++ tid
            path := path ++ [60] ++ result.1 ++ [62]
            issuerCopy := result.2
            if shouldSkip P.lt chosenPath path && P.earlyExit then
              skip := true
              break
        if !skip then
          if chosenPath.isEmpty || P.lt path chosenPath then
            chosenPath := path
            chosenIssuer := some issuerCopy
      dataToHash := dataToHash ++ chosenPath
      match chosenIssuer with
      | some ci => issuer := ci
      | none => pure ()
    return (P.hash.digest dataToHash, issuer)

/-- §4.4.3 step 3 with the URGNA2012 first degree hash. -/
def step3 (P : Params) (st : CanonicalizationState) : CanonicalizationState :=
  { st with hashToBlankNodes := (st.blankNodeToQuads.foldl
      (fun m (n, _) => m.append (hashFirstDegreeQuads P st n) n) st.hashToBlankNodes) }

/-- §4.4.3 step 5 with the URGNA2012 Hash N-Degree Quads. -/
def step5 (P : Params) (depth : Nat) (st0 : CanonicalizationState) : M CanonicalizationState := do
  let mut st := st0
  for (_, identifierList) in sortBy P.lt (·.1) st0.hashToBlankNodes do
    let mut hashPathList : List (Str × IdentifierIssuer) := []
    for n in identifierList do
      if (st.canonicalIssuer.issued? n).isSome then continue
      let temporaryIssuer := (issueIdentifier (.new (str "b")) n).2
      let result ← hashNDegreeQuads P st depth n temporaryIssuer
      hashPathList := hashPathList ++ [result]
    for result in sortBy P.lt (·.1) hashPathList do
      for (existingIdentifier, _) in result.2.issuedIdentifiersMap do
        st := { st with canonicalIssuer :=
                  (issueIdentifier st.canonicalIssuer existingIdentifier).2 }
  return st

/-- URGNA2012 steps 1-6 (step 4 is the RDFC-1.0 one: it only reads the hash to blank nodes
    map). -/
def canonicalizeDataset (P : Params) (D : Dataset) : Except CanonError CanonicalizedDataset := do
  let st1 := initState D
  let st3 := step3 P st1
  let st4 := Rdfc10.step4 P st3
  let depth := st1.blankNodeToQuads.length + 1
  let (st5, _) ← (step5 P depth st4).run (initialBudget P st1)
  return { inputDataset := D.toSet,
           inputBlankNodeIdentifierMap := inputBlankNodeIdentifierMap st1,
           issuedIdentifiersMap := st5.canonicalIssuer.issuedIdentifiersMap }

def canonicalize (P : Params) (D : Dataset) : Except CanonError Str :=
  (canonicalizeDataset P D).map (serializedCanonicalForm P.lt)

/-! ## Checks (derived by hand from the four bullets; no official URGNA2012 vectors used) -/

/-- Bullet 1 on Example 10: for e0, the quad `_:e0 :p1 _:e1 _:g0` is serialized
    `_:a :p1 _:z _:g` (RDFC-1.0: `_:a :p1 _:z _:z`, `example10_first_degree`). -/
theorem urgna_first_degree_graph :
    firstDegreeNQuads (initState dsNamedGraph) (str "e0") =
      [str "_:a <http://example.com/#p1> _:z .\n", str "_:a <http://example.com/#p1> _:z _:g .\n"] := by
  decide +kernel

/-- Bullet 2 on Example 6: the related input is `p<http…>` without delimiters, here
    "rhttp://example.com/#p_:c14n0" (e2 is the object of the quad, so direction r). -/
theorem urgna_related_input :
    hashRelatedBlankNodeInput testParams stTable10 (str "e2") (tr (bn "e0") (ex "p") (bn "e2"))
      ((issueIdentifier (.new (str "b")) (str "e0")).2) .r =
      str "rhttp://example.com/#p_:c14n0" := by decide +kernel

/-- Bullet 4: in a quad whose subject and object are both other blank nodes, only the subject
    is related (RDFC-1.0 relates both), e.g. for e3 in `_:e2 :r _:e3`… and for a node mentioned
    only as graph name nothing is related. -/
theorem urgna_related_map_subject_only :
    let D : Dataset := [qd (bn "x") (ex "p") (bn "y") (bn "n")]
    (relatedHashMap testParams (initState D) (str "n") (.new (str "b"))).map (·.2) = [[str "x"]] ∧
    (Rdfc10.relatedHashMap testParams (initState D) (str "n") (.new (str "b"))).map (·.2) =
      [[str "x"], [str "y"]] := by
  decide +kernel

/-- The variant runs on the specification's examples and labels every blank node. -/
theorem urgna_runs :
    [dsUnique, dsShared, dsDupPaths, dsNamedGraph, dsDoubleCircle].all
      (fun D => ((canonicalizeDataset testParams D).toOption.map allLabelled) == some true) = true := by
  decide +kernel

end Urgna2012

end Owl2Verify.SemWeb.Full.Rdfc10
