import Owl2Verify.SemWeb.Full.RdfSchema.Docs

/-!
  Owl2Verify.SemWeb.Full.RdfSchema.Closure

  (1) The axiomatic triples and "rdfs-valid triples" of RDF 1.1 Semantics (REC 25 Feb 2014,
      https://www.w3.org/TR/rdf11-mt/), Sections 8 and 9, transcribed from the saved text.
  (2) A small forward-chaining engine for the ground RDFS rules (rdfs2, 3, 5-13 of Appendix A
      of RDF 1.1 Semantics), used to compare graphs.  Fuel-bounded; a result is only
      trusted together with `isClosed` (no rule application adds a triple).  Rules rdfs4a and
      rdfs4b (`x rdf:type rdfs:Resource`) and rdfs1 are not included, see the coverage file.
      Soundness of every rule against the model theory is in `Semantics.lean`.
-/

namespace Owl2Verify.SemWeb.Full.RdfSchema

/-! ## RDF 1.1 Semantics: axiomatic triples -/

/-- Section 8 "RDF axioms" (the finite part): 8 triples. -/
def mtRdfAx : List Tp := [
  tp S.type S.type S.Property, tp S.subject S.type S.Property, tp S.predicate S.type S.Property,
  tp S.object S.type S.Property, tp S.first S.type S.Property, tp S.rest S.type S.Property,
  tp S.value S.type S.Property, tp S.nil S.type S.RList]

/-- Section 8 "RDF axioms", the family `rdf:_n rdf:type rdf:Property`. -/
def mtRdfCmp (n : Nat) : List Tp := [tp (S.cmp n) S.type S.Property]

/-- Section 9 "RDFS axiomatic triples" (the finite part): 38 triples, in the order of the
    document. -/
def mtRdfsAx : List Tp := [
  tp S.type S.domain S.Resource, tp S.domain S.domain S.Property, tp S.range S.domain S.Property,
  tp S.subPropertyOf S.domain S.Property, tp S.subClassOf S.domain S.Class,
  tp S.subject S.domain S.Statement, tp S.predicate S.domain S.Statement,
  tp S.object S.domain S.Statement, tp S.member S.domain S.Resource,
  tp S.first S.domain S.RList, tp S.rest S.domain S.RList, tp S.seeAlso S.domain S.Resource,
  tp S.isDefinedBy S.domain S.Resource, tp S.comment S.domain S.Resource,
  tp S.label S.domain S.Resource, tp S.value S.domain S.Resource,
  tp S.type S.range S.Class, tp S.domain S.range S.Class, tp S.range S.range S.Class,
  tp S.subPropertyOf S.range S.Property, tp S.subClassOf S.range S.Class,
  tp S.subject S.range S.Resource, tp S.predicate S.range S.Resource,
  tp S.object S.range S.Resource, tp S.member S.range S.Resource, tp S.first S.range S.Resource,
  tp S.rest S.range S.RList, tp S.seeAlso S.range S.Resource,
  tp S.isDefinedBy S.range S.Resource, tp S.comment S.range S.Literal,
  tp S.label S.range S.Literal, tp S.value S.range S.Resource,
  tp S.Alt S.subClassOf S.Container, tp S.Bag S.subClassOf S.Container,
  tp S.Seq S.subClassOf S.Container, tp S.CMP S.subClassOf S.Property,
  tp S.isDefinedBy S.subPropertyOf S.seeAlso, tp S.Datatype S.subClassOf S.Class]

/-- Section 9 "RDFS axiomatic triples", the family for `rdf:_n`. -/
def mtRdfsCmp (n : Nat) : List Tp :=
  [tp (S.cmp n) S.type S.CMP, tp (S.cmp n) S.domain S.Resource, tp (S.cmp n) S.range S.Resource]

/-- Section 9 "Some rdfs-valid triples": 14 classes then 9 properties. -/
def mtValid : List Tp := [
  tp S.Resource S.type S.Class, tp S.Class S.type S.Class, tp S.Literal S.type S.Class,
  tp S.XMLLiteral S.type S.Class, tp S.HTML S.type S.Class, tp S.Datatype S.type S.Class,
  tp S.Seq S.type S.Class, tp S.Bag S.type S.Class, tp S.Alt S.type S.Class,
  tp S.Container S.type S.Class, tp S.RList S.type S.Class, tp S.CMP S.type S.Class,
  tp S.Property S.type S.Class, tp S.Statement S.type S.Class,
  tp S.domain S.type S.Property, tp S.range S.type S.Property, tp S.subPropertyOf S.type S.Property,
  tp S.subClassOf S.type S.Property, tp S.member S.type S.Property, tp S.seeAlso S.type S.Property,
  tp S.isDefinedBy S.type S.Property, tp S.comment S.type S.Property, tp S.label S.type S.Property]

/-- Section 9, semantic condition "for every IRI aaa in D, I(aaa) is in ICEXT(I(rdfs:Datatype))"
    for D = {rdf:langString, xsd:string}: the part of it that is a triple over our vocabulary. -/
def mtDatatypeCond : List Tp := [tp S.langString S.type S.Datatype]

/-- All finite axiomatic triples with `rdf:_1 .. rdf:_k`, plus the datatype condition. -/
def mtAxioms (k : Nat) : List Tp :=
  mtRdfAx ++ mtRdfsAx ++ mtDatatypeCond ++
  (List.range k).flatMap fun i => mtRdfCmp (i + 1) ++ mtRdfsCmp (i + 1)

/-! ## The rule engine -/

/-- Triples of `G` with predicate `p`. -/
def byP (G : List Tp) (p : N) : List Tp := G.filter fun t => t.p == p

/-- Triples of `G` with subject `s`. -/
def byS (G : List Tp) (s : N) : List Tp := G.filter fun t => t.s == s

/-- All one-step consequences of `G` (rules rdfs2, rdfs3, rdfs5-rdfs13 of Appendix A). -/
def derive (G : List Tp) : List Tp :=
  let dom := byP G S.domain
  let rng := byP G S.range
  let sp := byP G S.subPropertyOf
  let sc := byP G S.subClassOf
  let ty := byP G S.type
  -- rdfs2: a domain x, y a z => y type x
  dom.flatMap (fun d => (byP G d.s).map fun u => tp u.s S.type d.o) ++
  -- rdfs3: a range x, y a z => z type x
  rng.flatMap (fun d => (byP G d.s).map fun u => tp u.o S.type d.o) ++
  -- rdfs5: x sp y, y sp z => x sp z
  (sp.filter fun a => a.s != a.o).flatMap (fun a => ((byS sp a.o).filter fun b => b.s != b.o).map fun b => tp a.s S.subPropertyOf b.o) ++
  -- rdfs6: x type Property => x sp x
  (ty.filter fun t => t.o == S.Property).map (fun t => tp t.s S.subPropertyOf t.s) ++
  -- rdfs7: a sp b, x a y => x b y
  (sp.filter fun a => a.s != a.o).flatMap (fun a => (byP G a.s).map fun u => tp u.s a.o u.o) ++
  -- rdfs8: x type Class => x sc Resource
  (ty.filter fun t => t.o == S.Class).map (fun t => tp t.s S.subClassOf S.Resource) ++
  -- rdfs9: x sc y, z type x => z type y
  (sc.filter fun a => a.s != a.o).flatMap (fun a => (ty.filter fun t => t.o == a.s).map fun u => tp u.s S.type a.o) ++
  -- rdfs10: x type Class => x sc x
  (ty.filter fun t => t.o == S.Class).map (fun t => tp t.s S.subClassOf t.s) ++
  -- rdfs11: x sc y, y sc z => x sc z
  (sc.filter fun a => a.s != a.o).flatMap (fun a => ((byS sc a.o).filter fun b => b.s != b.o).map fun b => tp a.s S.subClassOf b.o) ++
  -- rdfs12: x type CMP => x sp member
  (ty.filter fun t => t.o == S.CMP).map (fun t => tp t.s S.subPropertyOf S.member) ++
  -- rdfs13: x type Datatype => x sc Literal
  (ty.filter fun t => t.o == S.Datatype).map (fun t => tp t.s S.subClassOf S.Literal)

/-- Add the triples of `new` that are not yet present. -/
def addNew (G new : List Tp) : List Tp :=
  new.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) G

/-- `n` rounds of forward chaining (fuel = number of rounds; modelling note). -/
def closureAux : Nat → List Tp → List Tp
  | 0, G => G
  | n + 1, G => closureAux n (addNew G (derive G))

/-- Closure of a graph (duplicates of the input are removed first). -/
def closure (n : Nat) (G : List Tp) : List Tp := closureAux n (addNew [] G)

/-- No rule application adds a triple: `G` is closed under the rules.  Together with
    `G = closure n G₀` this makes `G` the least set containing `G₀` closed under the rules. -/
def isClosed (G : List Tp) : Bool := (derive G).all G.contains

/-- Set inclusion of triple lists. -/
def subset (A B : List Tp) : Bool := A.all B.contains

/-- Triples of `A` missing from `B`. -/
def missing (A B : List Tp) : List Tp := A.filter fun t => !B.contains t

end Owl2Verify.SemWeb.Full.RdfSchema
