import Owl2Verify.SemWeb.Full.Sparql12.Algebra
import Owl2Verify.SemWeb.Full.Sparql12.Syntax

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Update

  SPARQL 1.2 Update (W3C Working Draft 25 November 2026), the changes: the graph store holds
  RDF 1.2 graphs (triple terms; "valid RDF triples" in 4.2.3 now means RDF 1.2 triples), the
  triple-term examples of 3.1.1-3.1.3, and the revised LOAD (3.1.4, 4.3.4: a document may be
  a dataset, merged with the dataset merge, blank nodes standardised apart; with INTO GRAPH it
  is an error if named graphs are encountered).  The unchanged auxiliary operations
  Dataset-UNION / Dataset-DIFF (4.2.1, 4.2.2) and Insert/Delete Data / Delete Insert (4.3.1-
  4.3.3) are restated because the checks need them.
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## 4.1 Graph store and 4.2 auxiliary operations -/

/-- 4.1 "A Graph Store is a mutable container of RDF graphs" viewed as an RDF dataset; graph
names are IRIs (as terms). -/
abbrev GraphStore := Dataset

def gUnion (G H : Graph) : Graph := dedup (G ++ H)
def gMinus (G H : Graph) : Graph := G.filter fun t => !H.contains t

/-- 4.2.1 Dataset-UNION: union of default graphs; a name in one dataset only keeps its graph; a
name in both gets the union. -/
def dsUnion (DS DS' : Dataset) : Dataset where
  dflt := gUnion DS.dflt DS'.dflt
  named :=
    (DS.named.map fun (i, G) => (i, match DS'.graphOf? i with | some G' => gUnion G G' | none => G))
    ++ DS'.named.filter fun (i, _) => (DS.graphOf? i).isNone

/-- 4.2.2 Dataset-DIFF: "{DG minus DG'} union { (iri, G) | iri in graphNames(DS) }". -/
def dsDiff (DS DS' : Dataset) : Dataset where
  dflt := gMinus DS.dflt DS'.dflt
  named := DS.named.map fun (i, G) => (i, match DS'.graphOf? i with | some G' => gMinus G G' | none => G)

/-- A quad template: an optional graph (VarOrIri) and a triple pattern (QuadPattern / QuadData,
[50]-[54]), after expansion of the 1.2 abbreviations (4.3). -/
structure QuadT where
  graph : Option PNode
  tp : TriplePattern

/-- 4.2.3 sk_mu: "replacing any blank nodes occurring in the TriplesTemplate with a new, unique
blank node (unique to the current update request and to each mu and different from any blank
nodes used in DS or in GS)": label `#u<i>.<l>` for the i-th solution (labels containing '#'
are assumed not to occur in the store). -/
def skTerm (i : Nat) : Term → Term
  | .bnode l => .bnode ("#u" ++ toString i ++ "." ++ l)
  | .tt s p o => .tt (skTerm i s) (skTerm i p) (skTerm i o)
  | t => t

def skNode (i : Nat) : PNode → PNode
  | .term t => .term (skTerm i t)
  | .var v => .var v
  | .tp s p o => .tp (skNode i s) (skNode i p) (skNode i o)

/-- 4.2.3 Dataset(QuadPattern, mu, DS, GS): "all valid RDF triples obtained from substituting the
variables in sk_mu(TriplesTemplate) according to mu" (validity per RDF 1.2: an instantiation
with an unbound variable, a literal subject or a triple-term subject is dropped); a GRAPH
template contributes a named graph "in case mu(VarOrIri) yields a valid IRI". -/
def datasetOf (i : Nat) (μ : Mu) (Q : List QuadT) : Dataset :=
  let inst (q : QuadT) : Option Triple := do
    let tr ← (⟨skNode i q.tp.s, skNode i q.tp.p, skNode i q.tp.o⟩ : TriplePattern).inst μ
    if isRdfTriple tr.1 tr.2.1 tr.2.2 then some tr else none
  let dfl := dedup (Q.filterMap fun q => if q.graph.isNone then inst q else none)
  let names := dedup (Q.filterMap fun q => q.graph.bind fun g => g.inst μ |>.bind fun n =>
    if n.isIri then some n else none)
  { dflt := dfl
    named := names.map fun n => (n, dedup (Q.filterMap fun q =>
      if (q.graph.bind (·.inst μ)) == some n then inst q else none)) }

/-- 4.3.1 OpInsertData(GS, QuadPattern) = Dataset-UNION(GS, Dataset(QuadPattern, {}, GS, GS)). -/
def opInsertData (GS : GraphStore) (Q : List QuadT) : GraphStore := dsUnion GS (datasetOf 0 mu0 Q)

/-- 4.3.2 OpDeleteData(GS, QuadPattern) = Dataset-DIFF(GS, Dataset(QuadPattern, {}, GS, GS)). -/
def opDeleteData (GS : GraphStore) (Q : List QuadT) : GraphStore := dsDiff GS (datasetOf 0 mu0 Q)

/-- 4.2.4 Dataset(QuadPattern, P, DS, GS) = Dataset-UNION over mu in eval'(DS(DG), P).  eval' is
"defined exactly like the evaluation function eval()" of Query; the Query function now has a
third argument mu_ctx, which Update does not mention (Observation 16); mu0 is used. -/
def datasetOfP (c : Ctx) (fuel : Nat) (DS : Dataset) (Q : List QuadT) (P : Alg) : Dataset :=
  let sols := evalA c DS DS.dflt fuel mu0 P
  (sols.zipIdx).foldl (fun acc (μ, i) => dsUnion acc (datasetOf (i + 1) μ Q)) ⟨[], []⟩

/-- 4.3.3 OpDeleteInsert(GS, DS, QuadPattern_DEL, QuadPattern_INS, P) = Dataset-UNION(
Dataset-DIFF(GS, Dataset(QuadPattern_DEL, P, DS, GS)), Dataset(QuadPattern_INS, P, DS, GS)). -/
def opDeleteInsert (c : Ctx) (fuel : Nat) (GS DS : Dataset) (Qdel Qins : List QuadT) (P : Alg) :
    GraphStore :=
  dsUnion (dsDiff GS (datasetOfP c fuel DS Qdel P)) (datasetOfP c fuel DS Qins P)

/-! ## 3.1.4 / 4.3.4 LOAD (revised) -/

/-- The retrieval of a document (HTTP, parsing of any RDF syntax): a PARAMETER returning the
serialised dataset, or `none` when "no RDF data can be retrieved". -/
abbrev Retrieve := String → Option Dataset

def renameB (pre : String) : Term → Term
  | .bnode l => .bnode (pre ++ l)
  | .tt s p o => .tt (renameB pre s) (renameB pre p) (renameB pre o)
  | t => t

def renameG (pre : String) (G : Graph) : Graph :=
  G.map fun (s, p, o) => (renameB pre s, renameB pre p, renameB pre o)

/-- 4.3.4 dataset-merge: "Blank nodes present in the retrieved graph or dataset are
"standardized apart"; i.e., blank nodes from a loaded graph or dataset are disjoint from the
blank nodes already present in the Graph Store GS" (renaming with a prefix `pre` assumed not to
occur in GS), then union. -/
def datasetMerge (pre : String) (GS D : Dataset) : Dataset :=
  dsUnion GS ⟨renameG pre D.dflt, D.named.map fun (n, G) => (renameB pre n, renameG pre G)⟩

/-- 4.3.4 OpLoad(GS, documentIRI) = dataset-merge(GS, dataset(documentIRI)) and
OpLoad(GS, documentIRI, iri) = dataset-merge(GS, { {}, (iri, graph(documentIRI)) }); 3.1.4
"When the LOAD operation has an INTO GRAPH clause, it is an error if named graphs are
encountered when parsing the RDF document."  Failure is `none` (SILENT not modelled). -/
def opLoad (R : Retrieve) (pre : String) (GS : GraphStore) (doc : String) (into : Option Iri) :
    Option GraphStore := do
  let D ← R doc
  match into with
  | none => pure (datasetMerge pre GS D)
  | some iri =>
      if D.named.isEmpty then pure (datasetMerge pre GS ⟨[], [(.iri iri, D.dflt)]⟩) else none

/-! ## Checks: the triple-term examples -/

def exO (n : String) : Term := .iri ⟨"http://www.example.org/" ++ n⟩
def bobAge : Term := .tt (exO "bob") (exO "age") (.lit (.typed "23" xsdInteger))

def q (s p o : Term) : QuadT := ⟨none, ⟨.term s, .term p, .term o⟩⟩

/-- Example 6: "the default graph will still contain the triple :bob :age 23". -/
example : (opDeleteData ⟨[(exO "claim1", exO "claimedBy", exO "alice"),
      (exO "claim1", .iri rdfReifies, bobAge),
      (exO "bob", exO "age", .lit (.typed "23" xsdInteger))], []⟩
    [q (exO "claim1") (exO "claimedBy") (exO "alice"), q (exO "claim1") (.iri rdfReifies) bobAge]).dflt =
    [(exO "bob", exO "age", .lit (.typed "23" xsdInteger))] := by decide

/-- ... and "deleting an asserted triple ... would not delete any triple containing this triple
as a triple term". -/
example : (opDeleteData ⟨[(exO "claim1", .iri rdfReifies, bobAge),
      (exO "bob", exO "age", .lit (.typed "23" xsdInteger))], []⟩
    [q (exO "bob") (exO "age") (.lit (.typed "23" xsdInteger))]).dflt =
    [(exO "claim1", .iri rdfReifies, bobAge)] := by decide

/-- Example 6 written with the reifying triple syntax `<< :bob :age 23 ~ :claim1 >> :claimedBy
:alice` expands (4.3.1) to the same two triples. -/
example : sameSet (expand [⟨.reified (.t (exO "bob")) (.t (exO "age"))
      (.t (.lit (.typed "23" xsdInteger))) (some (.t (exO "claim1"))),
      [(.t (exO "claimedBy"), [(.t (exO "alice"), [])])]⟩])
    [⟨.term (exO "claim1"), .term (.iri rdfReifies),
       .tp (.term (exO "bob")) (.term (exO "age")) (.term (.lit (.typed "23" xsdInteger)))⟩,
     ⟨.term (exO "claim1"), .term (exO "claimedBy"), .term (exO "alice")⟩] = true := by decide

/-- Example 8, short INSERT form `?s ?p ?o ~ ?claim {| ?pp :carol |}` expands to the long form
`?claim rdf:reifies <<( ?s ?p ?o )>> ; ?pp :carol . ?s ?p ?o .`. -/
example : sameSet (expand [⟨.v ⟨"s"⟩, [(.v ⟨"p"⟩, [(.v ⟨"o"⟩,
      [.reifier (some (.v ⟨"claim"⟩)), .block [(.v ⟨"pp"⟩, [(.t (exO "carol"), [])])]])])]⟩])
    [⟨.var ⟨"claim"⟩, .term (.iri rdfReifies), .tp (.var ⟨"s"⟩) (.var ⟨"p"⟩) (.var ⟨"o"⟩)⟩,
     ⟨.var ⟨"claim"⟩, .var ⟨"pp"⟩, .term (exO "carol")⟩,
     ⟨.var ⟨"s"⟩, .var ⟨"p"⟩, .var ⟨"o"⟩⟩] = true := by decide

/-- 4.2.3: an instantiation that would put a triple term in subject position is not a valid RDF
triple and is dropped. -/
example : (datasetOf 0 [(⟨"x"⟩, bobAge)] [⟨none, ⟨.var ⟨"x"⟩, .term (exO "p"), .term (exO "o")⟩⟩]).dflt
    = [] := by decide

/-- LOAD INTO GRAPH of a document containing named graphs is an error (3.1.4). -/
example : opLoad (fun _ => some ⟨[], [(exO "g", [])]⟩) "L" ⟨[], []⟩ "doc" (some ⟨"http://x/"⟩)
    = none := by decide

end Owl2Verify.SemWeb.Full.Sparql12
