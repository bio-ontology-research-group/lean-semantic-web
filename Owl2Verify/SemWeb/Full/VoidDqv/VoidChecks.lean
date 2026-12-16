import Owl2Verify.SemWeb.Full.VoidDqv.Void

/-!
  Owl2Verify.SemWeb.Full.VoidDqv.VoidChecks
  The examples of the VoID document checked against the domains and ranges of the file (and of
  the prose), against the prose constraints, and a semantics of VoID descriptions (datasets as
  sets of triples: subsets, partitions, statistics, linksets) with the claims of sections 4.5,
  4.6 and 5.2 stated against it.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv.Void

open Owl2Verify.SemWeb.Full.VoidDqv

/-- All 35 example graphs of the document, with their section. -/
def voidExamples : List (String × Graph) :=
  [("1.3", voidEx_1_3), ("1.4", voidEx_1_4), ("2.1", voidEx_2_1a), ("2.1", voidEx_2_1b),
   ("2.2", voidEx_2_2), ("2.3", voidEx_2_3), ("2.4", voidEx_2_4), ("2.5", voidEx_2_5a),
   ("2.5", voidEx_2_5b), ("2.6", voidEx_2_6a), ("2.6", voidEx_2_6b), ("3.2", voidEx_3_2),
   ("3.3", voidEx_3_3), ("3.5", voidEx_3_5), ("3.6", voidEx_3_6), ("4.1", voidEx_4_1a),
   ("4.1", voidEx_4_1b), ("4.2", voidEx_4_2a), ("4.2", voidEx_4_2b), ("4.2", voidEx_4_2c),
   ("4.3", voidEx_4_3), ("4.4", voidEx_4_4a), ("4.4", voidEx_4_4b), ("4.5", voidEx_4_5),
   ("4.6", voidEx_4_6a), ("4.6", voidEx_4_6b), ("4.6", voidEx_4_6c), ("5.1", voidEx_5_1),
   ("5.2", voidEx_5_2), ("5.3", voidEx_5_3a), ("5.3", voidEx_5_3b), ("6.2", voidEx_6_2),
   ("6.3", voidEx_6_3), ("6.5", voidEx_6_5), ("7.1", voidEx_7_1)]

/-! ## Examples against domain and range -/

/-- No example has a hard finding (a literal where the range is a class, a resource where the
    range is a datatype, a literal outside the range datatype) against the file and the prose
    axioms: the statistics are `xsd:integer` literals, `void:uriSpace` values are literals. -/
theorem examples_no_hard_findings :
    voidExamples.all (fun e => hardCheck basicDatatypes voidAll e.2 == []) = true := by
  decide +kernel

/-- 2.6: with the file alone, the format URI is not known to be a `void:TechnicalFeature`; the
    prose statement that W3C format URIs are instances of a sub-class of `void:TechnicalFeature`
    supplies the typing. -/
theorem ex2_6a_range :
    check basicDatatypes voidFile voidEx_2_6a =
      [.rangeUntyped ⟨.iri ":DBpedia", "void:feature", .iri "formats:RDF_XML"⟩ "void:TechnicalFeature"] ∧
    check basicDatatypes voidAll voidEx_2_6a = [] := by
  decide +kernel

/-- 6.5: the statistics on the `sd:Dataset` node need the prose alignment ("void:Dataset is a
    superclass of sd:Dataset and of sd:Graph"), which the file does not contain. -/
theorem ex6_5_domain :
    check basicDatatypes voidFile voidEx_6_5 =
      [.domainUntyped ⟨.bnode "e6_5_6", "void:triples", .lit "1100000100" "xsd:integer" ""⟩ "void:Dataset"] ∧
    check basicDatatypes voidAll voidEx_6_5 = [] := by
  decide +kernel

/-- 6.3: a backlink's subject is untyped (the file's domain is `foaf:Document`) and its object
    is described elsewhere. -/
theorem ex6_3_soft :
    check basicDatatypes voidAll voidEx_6_3 =
      [.domainUntyped ⟨.iri "http://dbpedia.org/data/Berlin", "void:inDataset", .iri ":DBpedia"⟩ "foaf:Document",
       .rangeUntyped ⟨.iri "http://dbpedia.org/data/Berlin", "void:inDataset", .iri ":DBpedia"⟩ "void:Dataset"] := by
  decide +kernel

/-- 4.6: the targets and the link predicate of the DBpedia-DBLP linkset are typed elsewhere in
    the document (or not at all: `owl:sameAs` is not typed `rdf:Property` by any example). -/
theorem ex4_6b_soft :
    check basicDatatypes voidAll voidEx_4_6b =
      [.rangeUntyped ⟨.iri ":DBpedia2DBLP", "void:target", .iri ":DBpedia"⟩ "void:Dataset",
       .rangeUntyped ⟨.iri ":DBpedia2DBLP", "void:target", .iri ":DBLP"⟩ "void:Dataset",
       .rangeUntyped ⟨.iri ":DBpedia2DBLP", "void:linkPredicate", .iri "owl:sameAs"⟩ "rdf:Property"] := by
  decide +kernel

/-- The full entailment closure (domain and range inference included) types every node of the
    examples of 4.5 as the prose says: "the partition is itself a dataset". -/
theorem ex4_5_partitions_are_datasets :
    let c := closure voidAll voidEx_4_5
    ((voidEx_4_5.filter (·.p == "void:classPartition")).map (·.o)).all
      (fun x => c.isA x "void:Dataset") = true ∧
    ((voidEx_4_5.filter (·.p == "void:propertyPartition")).map (·.o)).all
      (fun x => c.isA x "void:Dataset") = true ∧
    c.has (.iri ":MyDataset") "void:subset" (.bnode "e4_5_1") = true := by
  decide +kernel

/-- Entailment: the examples of 5.1/5.3 with only `void:target`, and the description of 1.4
    (linkset without targets) are classified as datasets (1.4: "void:Linkset is a subclass of
    void:Dataset"). -/
theorem ex1_4_linkset_is_dataset :
    (closure voidAll voidEx_1_4).isA (.iri ":DBpedia_Geonames") "void:Dataset" = true := by
  decide +kernel

/-! ## Examples against the prose constraints -/

/-- Expected from the text: every example passes every prose check, except that the linkset of
    1.4 has no targets yet ("A good next step would be to make this clear by stating that these
    two datasets are the targets"), and the SPARQL service description of 6.5 uses four blank
    nodes for datasets that are not subsets or partitions (6.1: "generally discouraged"). -/
theorem examples_prose_checks :
    voidExamples.map (fun e => proseChecks e.2) =
      [[0,0,0,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,0,0,0]] ++
      List.replicate 31 [0,0,0,0,0,0,0,0,0,0] ++
      [[0,0,0,0,0,0,0,0,4,0], [0,0,0,0,0,0,0,0,0,0]] := by
  decide +kernel

theorem ex1_4_targets :
    targetViolations (closureNoDR voidAll voidEx_1_4) = [(.iri ":DBpedia_Geonames", 0)] := by
  decide +kernel

/-- A description with three targets violates 5.1, one with two `void:linkPredicate` values
    violates 5.3 (constructed counter-examples). -/
example : targetViolations (closureNoDR voidAll
    [ty ":L" "void:Linkset", ⟨.iri ":L", "void:target", .iri ":A"⟩,
     ⟨.iri ":L", "void:subjectsTarget", .iri ":B"⟩, ⟨.iri ":L", "void:objectsTarget", .iri ":C"⟩]) =
    [(.iri ":L", 3)] := by decide +kernel

example : atMostOneViolations
    [ty ":L" "void:Linkset", ⟨.iri ":L", "void:linkPredicate", .iri "owl:sameAs"⟩,
     ⟨.iri ":L", "void:linkPredicate", .iri "rdfs:seeAlso"⟩] = [(.iri ":L", "void:linkPredicate")] := by
  decide +kernel

/-- 4.5 counter-example: a class partition with two classes. -/
example : partitionViolations
    [⟨.iri ":D", "void:classPartition", .bnode "p"⟩, ⟨.bnode "p", "void:class", .iri "foaf:Person"⟩,
     ⟨.bnode "p", "void:class", .iri "foaf:Agent"⟩] = [(.bnode "p", "void:class")] := by decide +kernel

/-- 6.5: the triple counts of the example add up: the dataset (1,100,000,100) is the default
    graph (100) plus the two named graphs (1,000,000,000 and 100,000,000).  Only the arithmetic
    is checked (whether counts of a union add up depends on the graphs being disjoint). -/
theorem ex6_5_counts : (100 + 1000000000 + 100000000 : Nat) = 1100000100 := by decide

/-! ## Statistics (4.6) -/

/-- `void:triples`: "The total number of triples contained in the dataset." -/
def statTriples (g : Graph) : Nat := (Graph.dedup g).length

/-- `void:classes`: "the number of distinct class URIs occuring as objects of rdf:type triples". -/
def statClasses (g : Graph) : Nat :=
  (Graph.dedup ((g.filter (·.p == rdfType)).filterMap fun t => match t.o with
    | .iri c => some c
    | _ => none)).length

/-- `void:properties`: "the number of distinct property URIs that occur in the predicate
    position". -/
def statProperties (g : Graph) : Nat := (Graph.dedup (g.map (·.p))).length

/-- `void:distinctSubjects`: "the number of distinct URIs or blank nodes that occur in the subject
    position". -/
def statDistinctSubjects (g : Graph) : Nat := (Graph.dedup (g.map (·.s))).length

/-- `void:distinctObjects`: "the number of distinct URIs, blank nodes, or literals that occur in
    the object position". -/
def statDistinctObjects (g : Graph) : Nat := (Graph.dedup (g.map (·.o))).length

/-- Entities of a dataset: "To be an entity in a dataset, a resource must have a URI, and the URI
    must match the dataset's void:uriRegexPattern, if any. Authors of VoID files may impose
    arbitrary additional requirements".  "Described in the dataset" is read as: occurring as a
    subject (modelling choice).  The regex engine and the additional requirement are
    PARAMETERS. -/
def entityOk (R : RegexEngine) (pat : Option String) (extra : String → Bool) (u : String) : Bool :=
  (match pat with
   | some p => R.test p u
   | none => true) && extra u

def entityOf (R : RegexEngine) (pat : Option String) (extra : String → Bool) : Term → Option String
  | .iri u => if entityOk R pat extra u then some u else none
  | _ => none

def entitiesOf (R : RegexEngine) (pat : Option String) (extra : String → Bool) (g : Graph) :
    List String :=
  Graph.dedup (g.filterMap fun t => entityOf R pat extra t.s)

theorem entityOf_iri (R : RegexEngine) (pat : Option String) (extra : String → Bool) (x : Term)
    (u : String) (h : entityOf R pat extra x = some u) : x = .iri u := by
  cases x with
  | iri v =>
    simp only [entityOf] at h
    split at h
    · cases h; rfl
    · cases h
  | bnode _ => simp [entityOf] at h
  | lit _ _ _ => simp [entityOf] at h

/-- `void:entities`. -/
def statEntities (R : RegexEngine) (pat : Option String) (extra : String → Bool) (g : Graph) : Nat :=
  (entitiesOf R pat extra g).length

/-- `void:documents`: the number of documents the dataset is published as (PARAMETER: the
    publication as documents is not visible in the triples). -/
def statDocuments (docs : List String) : Nat := (Graph.dedup docs).length

/-- A small dataset to exercise the definitions. -/
def sampleData : Graph :=
  [ty "ex:alice" "foaf:Person", ty "ex:bob" "foaf:Person", ty "ex:acme" "foaf:Organization",
   ⟨.iri "ex:alice", "foaf:name", .lit "Alice" "xsd:string" ""⟩,
   ⟨.iri "ex:bob", "foaf:name", .lit "Bob" "xsd:string" ""⟩,
   ⟨.iri "ex:acme", "foaf:member", .iri "ex:alice"⟩,
   ⟨.bnode "x", "foaf:name", .lit "Bob" "xsd:string" ""⟩]

/-- Counting by hand: 7 triples; classes foaf:Person, foaf:Organization; properties rdf:type,
    foaf:name, foaf:member; subjects alice, bob, acme, _:x; objects Person, Organization,
    "Alice", "Bob", alice. -/
example : statTriples sampleData = 7 ∧ statClasses sampleData = 2 ∧
    statProperties sampleData = 3 ∧ statDistinctSubjects sampleData = 4 ∧
    statDistinctObjects sampleData = 5 := by decide +kernel

/-! ## Partitions (4.5) -/

/-- "A class-based partition contains only that subset of a dataset which describes instances of
    a particular class ... The partition contains all triples that describe entities that have
    this class as their rdf:type.  A class-based partition with rdfs:Resource as its void:class is
    defined to also contain all resources that have no explicit rdf:type statement."  "Describe"
    is read as: have the entity as subject. -/
def classPartitionOf (g : Graph) (c : IRI) : Graph :=
  g.filter fun t => g.contains ⟨t.s, rdfType, .iri c⟩ ||
    (c == "rdfs:Resource" && !(g.any fun u => u.s == t.s && u.p == rdfType))

/-- "The partition contains all triples that have this property as their predicate." -/
def propertyPartitionOf (g : Graph) (p : IRI) : Graph := g.filter (·.p == p)

example : classPartitionOf sampleData "foaf:Person" =
    [ty "ex:alice" "foaf:Person", ty "ex:bob" "foaf:Person",
     ⟨.iri "ex:alice", "foaf:name", .lit "Alice" "xsd:string" ""⟩,
     ⟨.iri "ex:bob", "foaf:name", .lit "Bob" "xsd:string" ""⟩] := by decide +kernel

/-- The rdfs:Resource partition includes the untyped blank node's triple. -/
example : (classPartitionOf sampleData "rdfs:Resource").length = 1 := by decide +kernel

theorem mem_dedup {β : Type} [BEq β] [LawfulBEq β] (l : List β) (x : β) :
    x ∈ Graph.dedup l ↔ x ∈ l := by
  unfold Graph.dedup
  have key : ∀ (l acc : List β), x ∈ l.foldl
      (fun acc y => if acc.contains y then acc else acc ++ [y]) acc ↔ x ∈ acc ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      by_cases h : acc.contains y = true
      · have hy : y ∈ acc := List.elem_iff.mp h
        simp only [h, ite_true, List.mem_cons]
        constructor
        · rintro (h1 | h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h1)
        · rintro (h1 | h1 | h1)
          · exact Or.inl h1
          · subst h1; exact Or.inl hy
          · exact Or.inr h1
      · simp only [h, Bool.false_eq_true, ite_false, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro ((h1 | h1) | h1)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h1)
        · rintro (h1 | h1 | h1)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h1
  rw [key]; simp

/-- 4.6: "Because a class-based partition contains only the subset that describes entities of a
    single class ... we can conclude that the DBpedia dataset describes 312,000 people."  The
    entities of the class partition for `c` are exactly the entities of the dataset that are typed
    `c` (for any regex and additional requirement): so a count stated on the partition is the
    count of the dataset's entities of that class. -/
theorem classPartition_entities (R : RegexEngine) (pat : Option String) (extra : String → Bool)
    (g : Graph) (c : IRI) (hc : c ≠ "rdfs:Resource") (u : String) :
    u ∈ entitiesOf R pat extra (classPartitionOf g c) ↔
      u ∈ entitiesOf R pat extra g ∧ ⟨.iri u, rdfType, .iri c⟩ ∈ g := by
  have hc' : (c == "rdfs:Resource") = false := by simp [hc]
  unfold entitiesOf classPartitionOf
  rw [mem_dedup, mem_dedup]
  simp only [List.mem_filterMap, List.mem_filter, hc', Bool.false_and, Bool.or_false]
  constructor
  · rintro ⟨t, ⟨ht, hty⟩, hm⟩
    refine ⟨⟨t, ht, hm⟩, ?_⟩
    have hs := entityOf_iri R pat extra t.s u hm
    rw [hs] at hty; exact List.elem_iff.mp hty
  · rintro ⟨⟨t, ht, hm⟩, hty⟩
    have hs := entityOf_iri R pat extra t.s u hm
    refine ⟨⟨.iri u, rdfType, .iri c⟩, ⟨hty, List.elem_iff.mpr hty⟩, ?_⟩
    show entityOf R pat extra (.iri u) = some u
    rw [← hs]; exact hm

/-! ## Semantics of VoID descriptions -/

/-- PARAMETER: what each dataset resource stands for.  1.3: "The relationship between a
    void:Dataset instance and the concrete triples contained in the dataset is established
    through access information"; the content behind the access methods is not visible in a
    description, so it is given as a function from dataset terms to graphs. -/
structure Extension where
  ext : Term → Graph

/-- Parse the lexical form of a non-negative integer literal. -/
def parseNat (s : String) : Option Nat :=
  if s.toList.isEmpty || !(s.toList.all Char.isDigit) then none
  else some (s.toList.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)

/-- 4.6: "statistics in VoID can always be provided as approximate numbers": the tolerance is a
    PARAMETER (`approx stated actual`); `Eq` is the exact reading. -/
abbrev Approx := Nat → Nat → Prop

/-- 4.4 `void:subset`: "A part of a dataset is itself a void:Dataset"; the triples of the part are
    triples of the whole. -/
def SubsetSem (E : Extension) (d : Graph) : Prop :=
  ∀ t ∈ d, t.p = "void:subset" → ∀ x ∈ E.ext t.o, x ∈ E.ext t.s

/-- 4.5: the extension of a class or property partition is the partition of the parent's
    extension; with sub-property closure, a partition is also a subset. -/
def PartitionSem (E : Extension) (d : Graph) : Prop :=
  (∀ t ∈ d, t.p = "void:classPartition" → ∀ c, ⟨t.o, "void:class", .iri c⟩ ∈ d →
     ∀ x, x ∈ E.ext t.o ↔ x ∈ classPartitionOf (E.ext t.s) c) ∧
  (∀ t ∈ d, t.p = "void:propertyPartition" → ∀ p, ⟨t.o, "void:property", .iri p⟩ ∈ d →
     ∀ x, x ∈ E.ext t.o ↔ x ∈ propertyPartitionOf (E.ext t.s) p)

/-- 4.5: "A partition without any statistical properties is thought to contain at least one
    triple." -/
def NonEmptyPartitionSem (E : Extension) (d : Graph) : Prop :=
  ∀ t ∈ d, (t.p = "void:classPartition" ∨ t.p = "void:propertyPartition") →
    (d.all fun u => !(u.s == t.o && ["void:triples", "void:entities", "void:classes",
      "void:properties", "void:distinctSubjects", "void:distinctObjects"].contains u.p)) = true →
    E.ext t.o ≠ []

/-- 4.6: the statistics stated in the description hold of the extension, up to `approx`. -/
def StatsSem (approx : Approx) (R : RegexEngine) (extra : String → Bool) (E : Extension)
    (d : Graph) : Prop :=
  ∀ t ∈ d, ∀ lex dt n, t.o = .lit lex dt "" → parseNat lex = some n →
    (t.p = "void:triples" → approx n (statTriples (E.ext t.s))) ∧
    (t.p = "void:classes" → approx n (statClasses (E.ext t.s))) ∧
    (t.p = "void:properties" → approx n (statProperties (E.ext t.s))) ∧
    (t.p = "void:distinctSubjects" → approx n (statDistinctSubjects (E.ext t.s))) ∧
    (t.p = "void:distinctObjects" → approx n (statDistinctObjects (E.ext t.s))) ∧
    (t.p = "void:entities" → approx n (statEntities R (litValue d t.s "void:uriRegexPattern")
       extra (E.ext t.s)))

/-- PARAMETER: "described in" a dataset (1.4: "An RDF link is an RDF triple whose subject and
    object are described in different datasets").  Default reading: occurs as a subject. -/
def describedIn (g : Graph) (x : Term) : Prop := ∃ t ∈ g, t.s = x

/-- 1.4 / 5.1 / 5.3: a linkset is "a set of RDF triples where all subjects are in one dataset and
    all objects are in another dataset"; `void:subjectsTarget` / `void:objectsTarget` fix the
    direction; `void:linkPredicate` "names the RDF property in the predicate position". -/
def LinksetSem (E : Extension) (d : Graph) : Prop :=
  (∀ t ∈ d, t.p = "void:subjectsTarget" → ∀ x ∈ E.ext t.s, describedIn (E.ext t.o) x.s) ∧
  (∀ t ∈ d, t.p = "void:objectsTarget" → ∀ x ∈ E.ext t.s, describedIn (E.ext t.o) x.o) ∧
  (∀ t ∈ d, t.p = "void:linkPredicate" → ∀ x ∈ E.ext t.s, t.o = .iri x.p) ∧
  (∀ l, (d.instances "void:Linkset").contains l →
     ∀ a b, (Graph.dedup (d.objs l "void:target")) = [a, b] →
       (∀ x ∈ E.ext l, describedIn (E.ext a) x.s ∧ describedIn (E.ext b) x.o) ∨
       (∀ x ∈ E.ext l, describedIn (E.ext b) x.s ∧ describedIn (E.ext a) x.o))

/-- 1.4 Note: "rdf:type statements are not considered links for the purposes of VoID". -/
def NoTypeLinks (E : Extension) (d : Graph) : Prop :=
  ∀ l ∈ d.instances "void:Linkset", ∀ x ∈ E.ext l, x.p ≠ rdfType

/-- An extension is a model of a description. -/
def DescriptionSem (approx : Approx) (R : RegexEngine) (extra : String → Bool) (E : Extension)
    (d : Graph) : Prop :=
  SubsetSem E d ∧ PartitionSem E d ∧ NonEmptyPartitionSem E d ∧ StatsSem approx R extra E d ∧
  LinksetSem E d ∧ NoTypeLinks E d

/-- 4.1: "Example resources can also be given for linksets. The resource should be either the
    subject or the object of a representative link from the set." -/
def ExampleResourceOfLinkset (E : Extension) (d : Graph) : Prop :=
  ∀ t ∈ d, t.p = "void:exampleResource" → (d.isA t.s "void:Linkset") = true →
    ∃ x ∈ E.ext t.s, x.s = t.o ∨ x.o = t.o

/-! ### 5.2: the direction of `void:subset` -/

/-- Under the meaning of `void:subset` in 4.4 (used there as "dataset void:subset part"), the
    example of 5.2, `:DBpedia_Geonames void:subset :DBpedia`, makes every DBpedia triple a triple
    of the linkset. -/
theorem ex5_2_subset_direction (E : Extension) (h : SubsetSem E voidEx_5_2) :
    ∀ x ∈ E.ext (.iri ":DBpedia"), x ∈ E.ext (.iri ":DBpedia_Geonames") := by
  apply h ⟨.iri ":DBpedia_Geonames", "void:subset", .iri ":DBpedia"⟩
  · decide +kernel
  · rfl

/-- Observation: the situation 5.2 describes ("the DBpedia dataset contains a linkset of
    252,000 links to Geonames", i.e. the linkset is part of a larger DBpedia) cannot satisfy the
    5.2 description under the 4.4 meaning of `void:subset`: DBpedia would need a triple that is
    not a link. -/
theorem ex5_2_contradicts_reading (E : Extension) (h : SubsetSem E voidEx_5_2)
    (hbig : ∃ x ∈ E.ext (.iri ":DBpedia"), x ∉ E.ext (.iri ":DBpedia_Geonames")) : False := by
  obtain ⟨x, hx, hn⟩ := hbig
  exact hn (ex5_2_subset_direction E h x hx)

/-- The 4.4 example uses the property in the other direction (`:DBpedia void:subset
    :DBpedia_shortabstracts`): the abstracts are part of DBpedia. -/
theorem ex4_4_subset_direction (E : Extension) (h : SubsetSem E voidEx_4_4a) :
    ∀ x ∈ E.ext (.iri ":DBpedia_shortabstracts"), x ∈ E.ext (.iri ":DBpedia") := by
  apply h ⟨.iri ":DBpedia", "void:subset", .iri ":DBpedia_shortabstracts"⟩
  · decide +kernel
  · rfl

/-! ### 4.6: statistics of a class partition -/

/-- The 4.6 example: under the description semantics with exact statistics, the class
    partition of DBpedia for `foaf:Person` has 312,000 entities. -/
theorem ex4_6c_partition_entities (R : RegexEngine) (extra : String → Bool) (E : Extension)
    (h : StatsSem Eq R extra E voidEx_4_6c) :
    312000 = statEntities R none extra (E.ext (.bnode "e4_6c_1")) := by
  have := h ⟨.bnode "e4_6c_1", "void:entities", .lit "312000" "xsd:integer" ""⟩ (by decide +kernel)
    "312000" "xsd:integer" 312000 rfl (by decide +kernel)
  have hl : litValue voidEx_4_6c (.bnode "e4_6c_1") "void:uriRegexPattern" = none := by decide +kernel
  have h6 := this.2.2.2.2.2 rfl
  rw [hl] at h6
  exact h6

/-- The blank node `e4_6c_1` is the class partition for `foaf:Person` of `:DBpedia` in the
    example, so by `classPartition_entities` its entities are the people described in
    DBpedia. -/
theorem ex4_6c_shape :
    voidEx_4_6c.contains ⟨.iri ":DBpedia", "void:classPartition", .bnode "e4_6c_1"⟩ = true ∧
    voidEx_4_6c.contains ⟨.bnode "e4_6c_1", "void:class", .iri "foaf:Person"⟩ = true := by
  decide +kernel

/-- Putting the two together: in any model of the 4.6 example (exact statistics), the entities
    of DBpedia's extension typed `foaf:Person` are exactly the 312,000 entities of the partition. -/
theorem ex4_6c_people (R : RegexEngine) (extra : String → Bool) (E : Extension)
    (hp : PartitionSem E voidEx_4_6c) (u : String) :
    u ∈ entitiesOf R none extra (E.ext (.bnode "e4_6c_1")) ↔
      u ∈ entitiesOf R none extra (E.ext (.iri ":DBpedia")) ∧
        ⟨.iri u, rdfType, .iri "foaf:Person"⟩ ∈ E.ext (.iri ":DBpedia") := by
  have hext := hp.1 ⟨.iri ":DBpedia", "void:classPartition", .bnode "e4_6c_1"⟩ (by decide +kernel)
    rfl "foaf:Person" (by decide +kernel)
  rw [← classPartition_entities R none extra _ "foaf:Person" (by decide) u]
  unfold entitiesOf
  rw [mem_dedup, mem_dedup]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hm⟩; exact ⟨t, (hext t).1 ht, hm⟩
  · rintro ⟨t, ht, hm⟩; exact ⟨t, (hext t).2 ht, hm⟩

/-! ### Parameters of the semantics: "described in", "describes", "representative link" -/

/-- 1.4 / 5.1 / 5.3 with "described in a dataset" as an argument (`inDs triples x`: the resource
    `x` is described in the dataset with triples `triples`): the VoID text does not define it;
    `LinksetSem` is the instance `describedIn` (occurs as a subject). -/
def LinksetSemWith (inDs : Graph → Term → Prop) (E : Extension) (d : Graph) : Prop :=
  (∀ t ∈ d, t.p = "void:subjectsTarget" → ∀ x ∈ E.ext t.s, inDs (E.ext t.o) x.s) ∧
  (∀ t ∈ d, t.p = "void:objectsTarget" → ∀ x ∈ E.ext t.s, inDs (E.ext t.o) x.o) ∧
  (∀ t ∈ d, t.p = "void:linkPredicate" → ∀ x ∈ E.ext t.s, t.o = .iri x.p) ∧
  (∀ l, (d.instances "void:Linkset").contains l →
     ∀ a b, (Graph.dedup (d.objs l "void:target")) = [a, b] →
       (∀ x ∈ E.ext l, inDs (E.ext a) x.s ∧ inDs (E.ext b) x.o) ∨
       (∀ x ∈ E.ext l, inDs (E.ext b) x.s ∧ inDs (E.ext a) x.o))

theorem linksetSem_eq_with (E : Extension) (d : Graph) :
    LinksetSem E d = LinksetSemWith describedIn E d := rfl

/-- 4.5 with the class and property partition of a dataset as arguments (they say what it is for a
    triple to "describe" an entity); `PartitionSem` is the instance `classPartitionOf`,
    `propertyPartitionOf`. -/
def PartitionSemWith (cp pp : Graph → IRI → Graph) (E : Extension) (d : Graph) : Prop :=
  (∀ t ∈ d, t.p = "void:classPartition" → ∀ c, ⟨t.o, "void:class", .iri c⟩ ∈ d →
     ∀ x, x ∈ E.ext t.o ↔ x ∈ cp (E.ext t.s) c) ∧
  (∀ t ∈ d, t.p = "void:propertyPartition" → ∀ p, ⟨t.o, "void:property", .iri p⟩ ∈ d →
     ∀ x, x ∈ E.ext t.o ↔ x ∈ pp (E.ext t.s) p)

theorem partitionSem_eq_with (E : Extension) (d : Graph) :
    PartitionSem E d = PartitionSemWith classPartitionOf propertyPartitionOf E d := rfl

/-- 4.1: "Example resources can also be given for linksets. The resource should be either the
    subject or the object of a representative link from the set" (`rep`: which links are
    representative, an argument), and "If the linkset is a void:subset of another dataset D ...
    then a resource described in D should be preferred as the example for the linkset": when some
    representative link has an end described in `D` (`D void:subset linkset`, the direction of
    4.4), the example resource is an end of a representative link described in `D`. -/
def ExampleResourceOfLinksetWith (rep : Triple → Prop) (inDs : Graph → Term → Prop)
    (E : Extension) (d : Graph) : Prop :=
  ∀ t ∈ d, t.p = "void:exampleResource" → (d.isA t.s "void:Linkset") = true →
    (∃ x ∈ E.ext t.s, rep x ∧ (x.s = t.o ∨ x.o = t.o)) ∧
    ∀ D, (⟨D, "void:subset", t.s⟩ : Triple) ∈ d →
      (∃ x ∈ E.ext t.s, rep x ∧ (inDs (E.ext D) x.s ∨ inDs (E.ext D) x.o)) →
      inDs (E.ext D) t.o

/-- Without a notion of representative link (all links) the weak reading `ExampleResourceOfLinkset`
    is implied. -/
theorem exampleResourceOfLinkset_of_with (inDs : Graph → Term → Prop) (E : Extension) (d : Graph)
    (h : ExampleResourceOfLinksetWith (fun _ => True) inDs E d) :
    ExampleResourceOfLinkset E d := by
  intro t ht hp hl
  obtain ⟨x, hx, _, hxo⟩ := (h t ht hp hl).1
  exact ⟨x, hx, hxo⟩

end Owl2Verify.SemWeb.Full.VoidDqv.Void
