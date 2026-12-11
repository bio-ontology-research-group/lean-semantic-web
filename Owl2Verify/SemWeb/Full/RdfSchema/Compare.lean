import Owl2Verify.SemWeb.Full.RdfSchema.Graphs

/-!
  Owl2Verify.SemWeb.Full.RdfSchema.Compare

  Decidable comparisons, every one an exact statement proved by kernel evaluation
  (`decide +kernel`: the kernel evaluates the Boolean, no extra axiom):

  * the Section 6 tables against the prose of Sections 2, 3 and 5;
  * the prose and the tables against the two namespace documents;
  * the namespace documents and the prose against the axiomatic triples of RDF 1.1 Semantics;
  * labels, comments and `rdfs:isDefinedBy` of the namespace documents;
  * `rdf:_n` IRI syntax (Section 5.1.5).

  "Closure" below is the fuel-bounded rule engine of `Closure.lean`; each closure used is
  certified closed by `isClosed`, so a "not in the closure" statement means "not derivable by
  the rules rdfs2, 3, 5-13" (complete for ground RDFS entailment on schema triples is not
  proved here).
-/

namespace Owl2Verify.SemWeb.Full.RdfSchema

/-- Section 1 prefix expansion examples and `rdf:_n` syntax (Section 5.1.5). -/
theorem expand_examples :
    expand "rdf" "type" = some "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" ∧
    expand "rdfs" "Class" = some "http://www.w3.org/2000/01/rdf-schema#Class" ∧
    expand "ex" "a" = none := by decide

/-- Every named term is recovered from its IRI. -/
theorem ofIri_iri_rdf : ∀ x ∈ rdfNames, N.ofIri (rdfNS ++ x.localName) = N.rdf x := by
  decide +kernel
theorem ofIri_iri_rdfs : ∀ x ∈ rdfsNames, N.ofIri (rdfsNS ++ x.localName) = N.rdfs x := by
  decide +kernel

/-- The 37 IRIs of the two lists are pairwise distinct. -/
theorem iris_nodup :
    ((rdfNames.map fun x => rdfNS ++ x.localName) ++ (rdfsNames.map fun x => rdfsNS ++ x.localName)).Nodup := by
  decide +kernel

/-- `rdf:_n`: parsed back for 1 ≤ n ≤ 12; `rdf:_0`, leading zeros and non-digits are not
    container membership IRIs (Section 5.1.5). -/
theorem cmp_roundtrip : (List.range 12).all (fun n => N.ofIri (cmpIri (n + 1)) == N.rdfn (n + 1)) = true := by
  decide +kernel
theorem cmp_not_zero : N.ofIri (cmpIri 0) = N.ext (cmpIri 0) := by decide +kernel
theorem cmp_no_leading_zero : N.ofIri (rdfNS ++ "_01") = N.ext (rdfNS ++ "_01") := by decide +kernel
theorem cmp_not_digits : N.ofIri (rdfNS ++ "_1a") = N.ext (rdfNS ++ "_1a") := by decide +kernel
theorem cmp_big : N.ofIri (rdfNS ++ "_1000") = N.rdfn 1000 := by decide +kernel

/-! ## Graphs compared -/

theorem docRdfs_length : docRdfs.length = 87 := by decide +kernel
theorem docRdf_length : docRdf.length = 127 := by decide +kernel
theorem docStruct_length : docStruct.length = 89 := by decide +kernel
theorem specStmts_length : specStmts.length = 61 := by decide +kernel
theorem mtAxioms_length : (mtRdfAx.length, mtRdfsAx.length, mtValid.length) = (8, 38, 23) := by
  decide +kernel

/-! ## Section 6 tables against the prose -/

/-- Every domain and range of Table 6.2 is stated in the prose, and conversely every domain and
    range stated in the prose is a row of Table 6.2: 16 properties on both sides. -/
theorem tab62_eq_prose :
    subset tab62Triples (specGraph 0) = true ∧
    subset ((specGraph 0).filter fun t => t.p == S.domain || t.p == S.range) tab62Triples = true := by
  decide +kernel

/-- Table 6.1 lists the 12 classes the prose declares `rdfs:Class`, plus the three datatypes
    `rdf:langString`, `rdf:HTML`, `rdf:XMLLiteral`, which the prose calls instances of
    `rdfs:Datatype` (hence classes, by `rdfs:Datatype rdfs:subClassOf rdfs:Class`). -/
theorem tab61_vs_prose :
    missing tab61Triples (specGraph 0) =
      [tp S.langString S.type S.Class, tp S.HTML S.type S.Class, tp S.XMLLiteral S.type S.Class] ∧
    missing ((specGraph 0).filter fun t => t.p == S.type && t.o == S.Class) tab61Triples = [] := by
  decide +kernel

/-! ## Labels, comments, definitions in the namespace documents -/

/-- The object of the first triple of the namespace documents with subject `s`, predicate `p`. -/
def docObj (p s : N) : Option N := (docAll.find? fun t => t.s == s && t.p == p).map Tp.o

/-- Every term has `rdfs:label` equal to its local name, and `rdfs:isDefinedBy` its own
    namespace document. -/
theorem doc_labels_defined :
    (rdfNames.all fun x => docObj S.label (.rdf x) == some (.lit x.localName) &&
        docObj S.isDefinedBy (.rdf x) == some rdfDocIri) = true ∧
    (rdfsNames.all fun x => docObj S.label (.rdfs x) == some (.lit x.localName) &&
        docObj S.isDefinedBy (.rdfs x) == some rdfsDocIri) = true := by
  decide +kernel

/-- Table 6.2: the 16 comments are exactly the `rdfs:comment`s of the namespace documents.
    Table 6.1: all comments agree except four rows (Literal "e.g." against "eg.", and the three
    datatype rows, which the namespace document phrases as "datatype ..."). -/
theorem comments_vs_doc :
    (tab62.filter fun r => docObj S.comment r.1 != some (.lit r.2.1)).length = 0 ∧
    (tab61.filter fun r => docObj S.comment r.1 != some (.lit r.2)).map Prod.fst =
      [S.Literal, S.langString, S.HTML, S.XMLLiteral] := by
  decide +kernel

/-- Table 6.1/6.2 rows are in the same namespace-document comments for 11 of 15 classes
    and 16 of 16 properties. -/
theorem comments_agree_count :
    (tab61.filter fun r => docObj S.comment r.1 == some (.lit r.2)).length = 11 := by
  decide +kernel

/-! ## Integrity of the vocabulary graphs (Sections 3.1 to 3.5) -/

/-- Sections 3.1-3.5: "P rdfs:domain C" / "P rdfs:range C" state that P is an `rdf:Property`
    and C an `rdfs:Class`; "C1 rdfs:subClassOf C2" states that both are `rdfs:Class`;
    "P1 rdfs:subPropertyOf P2" that both are `rdf:Property`; "R rdf:type C" that C is an
    `rdfs:Class`.  `C` is a closure of `G` (given as argument so it is computed once). -/
def wellTyped (G C : List Tp) : Bool :=
  G.all fun t =>
    (!(t.p == S.domain || t.p == S.range) ||
      (C.contains (tp t.s S.type S.Property) && C.contains (tp t.o S.type S.Class))) &&
    (!(t.p == S.subClassOf) ||
      (C.contains (tp t.s S.type S.Class) && C.contains (tp t.o S.type S.Class))) &&
    (!(t.p == S.subPropertyOf) ||
      (C.contains (tp t.s S.type S.Property) && C.contains (tp t.o S.type S.Property))) &&
    (!(t.p == S.type) || C.contains (tp t.o S.type S.Class))

/-- No property of the namespace documents or of the (de-duplicated) prose graph has two domains or two ranges, so the "more than one
    rdfs:domain / rdfs:range" clauses of 3.1 and 3.2 are not exercised by the vocabulary. -/
def maxMulti (G : List Tp) (q : N) : Nat :=
  (G.map fun t => (G.filter fun u => u.s == t.s && u.p == q).length).foldl max 0

theorem single_domain_range :
    maxMulti docStruct S.domain ≤ 1 ∧ maxMulti docStruct S.range ≤ 1 ∧
    maxMulti (addNew [] (specAll 2)) S.domain ≤ 1 ∧ maxMulti (addNew [] (specAll 2)) S.range ≤ 1 := by
  decide +kernel

/-- Sections 5.1.2-5.1.4: "Whilst formally it is no different from an rdf:Seq or an rdf:Alt":
    in each graph, exchanging the names `rdf:Bag`, `rdf:Seq`, `rdf:Alt` (all three
    transpositions) maps the graph to itself. -/
def swapN (a b : N) (x : N) : N := if x == a then b else if x == b then a else x
def swapG (a b : N) (G : List Tp) : List Tp :=
  G.map fun t => tp (swapN a b t.s) (swapN a b t.p) (swapN a b t.o)

theorem container_classes_symmetric :
    ∀ G ∈ [docStruct, specAll 2, mtAxioms 2],
      ∀ ab ∈ [(S.Bag, S.Seq), (S.Bag, S.Alt), (S.Seq, S.Alt)],
        subset (swapG ab.1 ab.2 G) G = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.RdfSchema
