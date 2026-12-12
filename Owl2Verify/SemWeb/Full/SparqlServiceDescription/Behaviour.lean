import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Traces

/-!
# Behavioural meaning of the vocabulary (3.1, 3.2.12, 3.2.13, 3.4.4 to 3.4.8)

Several terms are defined by what the described service does: the five features of 3.4.4 to
3.4.8 ("when used as the object of the sd:feature property, indicates that ..."), the default
dataset (3.2.12) and the limit on dataset construction (3.2.13).  The behaviour itself belongs to
other specifications (SPARQL 1.1 Query 13 for datasets, Update 3.1 for graph stores, Federated
Query for `SERVICE`, Web Architecture for dereferencing), so it is given as DATA in a
`ServiceBehaviour` structure; this file states, as `Prop`s, what each declaration claims about
that data, and checks them on small examples.
-/

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000

/-- An RDF dataset (SPARQL 1.1 Query 13): a default graph and named graphs. -/
structure RdfDataset where
  dflt : Graph
  named : List (Iri × Graph)
  deriving DecidableEq, Repr

/-- A graph store (SPARQL 1.1 Update 3.1): the named graphs it holds. -/
abbrev GraphStore := List (Iri × Graph)

/-- The behaviour of a service as far as the vocabulary refers to it.  All fields are parameters
(delegated to the specifications named in the module comment). -/
structure ServiceBehaviour where
  /-- The dataset used "when no explicit dataset is specified" (3.2.12, 3.4.5); `none` when the
  service refuses requests without a dataset (3.4.6). -/
  defaultDataset : Option RdfDataset
  /-- The dataset built from the IRIs of FROM and FROM NAMED (or USING / USING NAMED, or the
  protocol parameters); `none` when the service refuses to build it. -/
  datasetFor : List Iri → List Iri → Option RdfDataset
  /-- The effect on the graph store of removing a set of triples from every graph (the triple
  removal of SPARQL 1.1 Update `DELETE DATA` / `DELETE`). -/
  delete : GraphStore → Graph → GraphStore
  /-- Whether the service evaluates `SERVICE` patterns as SPARQL 1.1 Federated Query defines
  (delegated entirely). -/
  federates : Prop

/-- A declaration of feature `f` for service node `svc` in description `g`: 3.4.4 to 3.4.8 "when
used as the object of the sd:feature property". -/
def declaresFeature (g : Graph) (svc : Term) (f : String) : Bool :=
  g.contains ⟨svc, .sd "feature", .iri (.sd f)⟩

/-- 3.4.4 `sd:DereferencesURIs`: "a SPARQL service will dereference [AWWW] URIs used in FROM/FROM
NAMED and USING/USING NAMED clauses and use the resulting RDF in the dataset during query
evaluation".  `deref` (dereferencing per Web Architecture, then parsing) is a parameter.  Reading:
the triples obtained from a FROM IRI are in the default graph, those from a FROM NAMED IRI are in
the named graph of that name. -/
def DereferencesURIsHolds (b : ServiceBehaviour) (deref : Iri → Option Graph) : Prop :=
  ∀ fr nm ds, b.datasetFor fr nm = some ds →
    (∀ u ∈ fr, ∀ g, deref u = some g → ∀ t ∈ g, t ∈ ds.dflt) ∧
    (∀ u ∈ nm, ∀ g, deref u = some g → ∃ g', (u, g') ∈ ds.named ∧ ∀ t ∈ g, t ∈ g')

/-- 3.4.5 `sd:UnionDefaultGraph`: "the default graph of the dataset used during query and update
evaluation (when an explicit dataset is not specified) is comprised of the union of all the named
graphs in that dataset". -/
def UnionDefaultGraphHolds (b : ServiceBehaviour) : Prop :=
  ∀ ds, b.defaultDataset = some ds → ∀ t, t ∈ ds.dflt ↔ ∃ ng ∈ ds.named, t ∈ ng.2

/-- Decidable form of the union condition for one dataset. -/
def isUnionDefault (ds : RdfDataset) : Bool :=
  ds.dflt.all (fun t => ds.named.any (fun ng => ng.2.contains t)) &&
  ds.named.all (fun ng => ng.2.all (fun t => ds.dflt.contains t))

theorem isUnionDefault_iff (ds : RdfDataset) :
    isUnionDefault ds = true ↔ ∀ t, t ∈ ds.dflt ↔ ∃ ng ∈ ds.named, t ∈ ng.2 := by
  unfold isUnionDefault
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩ t
    exact ⟨fun ht => h1 t ht, fun ⟨ng, hng, ht⟩ => h2 ng hng t ht⟩
  · intro h
    exact ⟨fun t ht => (h t).mp ht, fun ng hng t ht => (h t).mpr ⟨ng, hng, ht⟩⟩

/-- 3.4.6 `sd:RequiresDataset`: "the SPARQL service requires an explicit dataset declaration":
there is no dataset for requests that declare none. -/
def RequiresDatasetHolds (b : ServiceBehaviour) : Prop :=
  b.defaultDataset = none ∧ b.datasetFor [] [] = none

/-- Names of the graphs of a store. -/
def storeNames (st : GraphStore) : List Iri := st.map (·.1)

/-- 3.4.7 `sd:EmptyGraphs`: "A graph store that supports empty graphs MUST NOT remove graphs that
are left empty after triples are removed from them": after a removal, every graph whose triples
were all removed is still in the store. -/
def PreservesEmptyGraphs (del : GraphStore → Graph → GraphStore) : Prop :=
  ∀ st ts, ∀ ng ∈ st, minus ng.2 ts = [] → ng.1 ∈ storeNames (del st ts)

/-- 3.4.7 for a service: its triple removal preserves empty graphs. -/
def EmptyGraphsHolds (b : ServiceBehaviour) : Prop := PreservesEmptyGraphs b.delete

/-- 3.4.8 `sd:BasicFederatedQuery`: "supports basic federated query using the SERVICE keyword as
defined by SPARQL 1.1 Federation Extensions" (delegated: the `federates` parameter). -/
def BasicFederatedQueryHolds (b : ServiceBehaviour) : Prop := b.federates

/-- All five feature declarations of 3.4.4 to 3.4.8 made in `g` for `svc` are honoured. -/
def HonoursFeatures (g : Graph) (svc : Term) (b : ServiceBehaviour) (deref : Iri → Option Graph) : Prop :=
  (declaresFeature g svc "DereferencesURIs" = true → DereferencesURIsHolds b deref) ∧
  (declaresFeature g svc "UnionDefaultGraph" = true → UnionDefaultGraphHolds b) ∧
  (declaresFeature g svc "RequiresDataset" = true → RequiresDatasetHolds b) ∧
  (declaresFeature g svc "EmptyGraphs" = true → EmptyGraphsHolds b) ∧
  (declaresFeature g svc "BasicFederatedQuery" = true → BasicFederatedQueryHolds b)

/-- Objects of `p` from subject `s` in `g`. -/
def objectsOf (g : Graph) (s : Term) (p : Iri) : List Term :=
  (g.filter (fun t => t.s == s && t.p == p)).map (·.o)

/-- Graph names (objects of `sd:name`) of the named graphs of a graph collection node `c`. -/
def collectionNames (g : Graph) (c : Term) : List Term :=
  (objectsOf g c (.sd "namedGraph")).flatMap (fun ng => objectsOf g ng (.sd "name"))

/-- 3.2.13 `sd:availableGraphs`: "a description of the graphs which are allowed in the
construction of a dataset ... if the service limits the scope of dataset construction".  Reading:
when the description gives a collection `c` with `svc sd:availableGraphs c`, every dataset the
service builds uses only IRIs named in `c`. -/
def AvailableGraphsRespected (g : Graph) (svc : Term) (b : ServiceBehaviour) : Prop :=
  ∀ c ∈ objectsOf g svc (.sd "availableGraphs"), ∀ fr nm ds, b.datasetFor fr nm = some ds →
    ∀ u ∈ fr ++ nm, Term.iri u ∈ collectionNames g c

/-- 3.2.12 `sd:defaultDataset`: "a description of the default dataset available when no explicit
dataset is specified".  Reading: the service has a default dataset, and the graph names the
description lists for it are the names of that dataset's named graphs (as sets). -/
def DefaultDatasetDescribed (g : Graph) (svc : Term) (b : ServiceBehaviour) : Prop :=
  ∀ d ∈ objectsOf g svc (.sd "defaultDataset"), ∃ ds, b.defaultDataset = some ds ∧
    (∀ n ∈ collectionNames g d, ∃ ng ∈ ds.named, n = Term.iri ng.1) ∧
    (∀ ng ∈ ds.named, Term.iri ng.1 ∈ collectionNames g d)

/-- 3.1 "An RDF encoding of the Service Description ontology is available by HTTP content
negotiation from the namespace IRI", for a Web `web` (parameter): for some RDF media type, a GET
on the namespace document that accepts exactly that type returns a parseable graph. -/
def NamespaceServesOntology (env : Env) (web : HttpRequest → HttpResponse) : Prop :=
  ∃ m, env.isRdfMediaType m = true ∧
    ∀ r : HttpRequest, r.method = .get → r.url = "http://www.w3.org/ns/sparql-service-description" →
      r.accept = [m] → statusOk (web r).status = true ∧ (env.parse (web r).mediaType (web r).body).isSome = true

/-! ### Checks -/

/-- Triple removal that keeps empty graphs. -/
def deleteKeep (st : GraphStore) (ts : Graph) : GraphStore := st.map (fun ng => (ng.1, minus ng.2 ts))

/-- Triple removal that drops graphs left empty. -/
def deleteDrop (st : GraphStore) (ts : Graph) : GraphStore :=
  (deleteKeep st ts).filter (fun ng => !ng.2.isEmpty)

/-- 3.4.7: removal that keeps empty graphs satisfies the MUST NOT. -/
theorem deleteKeep_preserves : PreservesEmptyGraphs deleteKeep := by
  intro st ts ng hng _
  unfold storeNames deleteKeep
  simp only [List.map_map]
  exact List.mem_map.mpr ⟨ng, hng, rfl⟩

/-- 3.4.7: removal that drops empty graphs violates it (one graph, its only triple removed). -/
theorem deleteDrop_violates : ¬ PreservesEmptyGraphs deleteDrop := by
  intro h
  have := h [(.other "http://ex/g", [tr (.other "http://ex/s") (.other "http://ex/p") (.other "http://ex/o")])]
    [tr (.other "http://ex/s") (.other "http://ex/p") (.other "http://ex/o")]
    _ (List.mem_singleton.mpr rfl) (by decide)
  revert this
  decide

/-- 3.4.5 on two small datasets: a default graph equal to the union of the named graphs passes,
one that misses a named-graph triple fails. -/
theorem union_default_checks :
    let a := tr (.other "http://ex/a") (.other "http://ex/p") (.other "http://ex/b")
    let c := tr (.other "http://ex/c") (.other "http://ex/p") (.other "http://ex/d")
    isUnionDefault ⟨[a, c], [(.other "http://ex/g1", [a]), (.other "http://ex/g2", [c])]⟩ = true ∧
    isUnionDefault ⟨[a], [(.other "http://ex/g1", [a]), (.other "http://ex/g2", [c])]⟩ = false := by
  decide

/-- Dereferencing for the example: `http://ex/doc` yields one triple, nothing else resolves. -/
def exampleDeref (u : Iri) : Option Graph :=
  if u == .other "http://ex/doc" then some [tr (.other "http://ex/doc") (.other "http://ex/p") (.other "http://ex/o")]
  else none

/-- A behaviour for the example of Section 4: it builds datasets by dereferencing (the default
graph is the merge of the FROM documents, each FROM NAMED document becomes a named graph), keeps
empty graphs, and has the described default dataset (one named graph). -/
def exampleBehaviour : ServiceBehaviour where
  defaultDataset := some ⟨[], [(.other "http://www.example/named-graph", [])]⟩
  datasetFor fr nm := some ⟨fr.flatMap (fun u => (exampleDeref u).getD []),
                             nm.map (fun u => (u, (exampleDeref u).getD []))⟩
  delete := deleteKeep
  federates := False

/-- The example behaviour honours every feature the example description declares (it declares
only `sd:DereferencesURIs`). -/
theorem example_honours_features :
    HonoursFeatures exampleTurtle (.bnode "svc") exampleBehaviour exampleDeref := by
  refine ⟨?_, fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  intro _ fr nm ds h
  simp only [exampleBehaviour, Option.some.injEq] at h
  subst h
  refine ⟨?_, ?_⟩
  · intro u hu g hg t ht
    simp only [List.mem_flatMap]
    exact ⟨u, hu, by simp [hg, ht]⟩
  · intro u hu g hg
    refine ⟨g, ?_, fun t ht => ht⟩
    simp only [List.mem_map]
    exact ⟨u, hu, by simp [hg]⟩

/-- 3.2.12 for the example: the described default dataset (one named graph,
`http://www.example/named-graph`) is the behaviour's default dataset. -/
theorem example_default_dataset_described :
    DefaultDatasetDescribed exampleTurtle (.bnode "svc") exampleBehaviour := by
  intro d hd
  have hobj : objectsOf exampleTurtle (.bnode "svc") (.sd "defaultDataset") = [.bnode "ds"] := by decide
  rw [hobj, List.mem_singleton] at hd
  subst hd
  refine ⟨_, rfl, ?_, ?_⟩
  · intro n hn
    have : collectionNames exampleTurtle (.bnode "ds") = [.iri (.other "http://www.example/named-graph")] := by decide
    rw [this] at hn
    simp at hn; subst hn
    exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
  · intro ng hng
    simp at hng; subst hng
    decide

/-- 3.4.6: a behaviour without a default dataset that refuses empty dataset declarations
honours `sd:RequiresDataset`; the example behaviour does not. -/
theorem requires_dataset_checks :
    RequiresDatasetHolds { exampleBehaviour with defaultDataset := none, datasetFor := fun _ _ => none } ∧
    ¬ RequiresDatasetHolds exampleBehaviour := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro h; cases h.1

/-- 3.2.13: a service that limits dataset construction to an empty collection of graphs but
builds a dataset anyway does not respect its `sd:availableGraphs` description. -/
theorem available_graphs_violation :
    ¬ AvailableGraphsRespected
        (⟨.bnode "svc", .sd "availableGraphs", .bnode "c"⟩ :: exampleTurtle) (.bnode "svc") exampleBehaviour := by
  intro h
  have := h (.bnode "c") (by decide) [.other "http://ex/doc"] [] _ rfl (.other "http://ex/doc") (by simp)
  revert this; decide

/-- Under the readings above, a description that declares `sd:RequiresDataset` (3.4.6) and also
gives an `sd:defaultDataset` (3.2.12, "the default dataset available when no explicit dataset is
specified") cannot be honoured by any behaviour: the first says there is no such dataset, the
second describes one.  The document does not say the two are exclusive (see Observations). -/
theorem requiresDataset_excludes_defaultDataset (g : Graph) (svc : Term) (b : ServiceBehaviour)
    (deref : Iri → Option Graph) (hf : HonoursFeatures g svc b deref)
    (hr : declaresFeature g svc "RequiresDataset" = true) (hd : DefaultDatasetDescribed g svc b)
    (d : Term) (hdm : d ∈ objectsOf g svc (.sd "defaultDataset")) : False := by
  obtain ⟨ds, hds, _⟩ := hd d hdm
  have := (hf.2.2.1 hr).1
  rw [this] at hds; cases hds

/-- The example of Section 4 with `sd:feature sd:RequiresDataset` added is such a description. -/
theorem example_with_requiresDataset_unsatisfiable (b : ServiceBehaviour) (deref : Iri → Option Graph) :
    let g := ⟨.bnode "svc", .sd "feature", .iri (.sd "RequiresDataset")⟩ :: exampleTurtle
    ¬ (HonoursFeatures g (.bnode "svc") b deref ∧ DefaultDatasetDescribed g (.bnode "svc") b) := by
  intro g ⟨hf, hd⟩
  exact requiresDataset_excludes_defaultDataset g _ b deref hf (by decide) hd (.bnode "ds") (by decide)

end Owl2Verify.SemWeb.Full.SparqlServiceDescription
