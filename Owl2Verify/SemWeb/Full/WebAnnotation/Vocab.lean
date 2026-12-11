import Owl2Verify.SemWeb.Full.WebAnnotation.Compare
/-!
# The vocabulary as constraints on RDF graphs

* `profileIssues`: the "Required Predicates" (REQUIRED, Vocabulary 1.3) and "Recommended
  Predicates" lines of every class entry, as clauses on a node with that asserted type.
* `rangeIssues`: the "Range" lines of the property entries: datatype ranges (`xsd:`) and class
  ranges (the object of a class-ranged property is not a literal).
* `entailedTypes`: what the `Domain`, `Range`, `Sub Class Of` and `Instance Of` lines entail
  (RDFS), a closure to a fixed number of rounds.
* `newMotivationIssues`: Vocabulary Appendix C, "Extending Motivations".
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-- Entries of the vocabulary document that describe classes and properties (all sections). -/
def vocabClassEntries : List VEntry := vocabEntries.filter (fun e => e.kind == .cls)

/-- The profile clauses on one node of a graph: for each asserted type with a class entry, the
required predicates must occur (MUST) and the recommended ones should (SHOULD). `rdf:type` is
satisfied by the assertion itself. Asserted types only, no subclass inheritance (see Observation
on `oa:Choice`, a subclass of `as:OrderedCollection`, which requires `as:first`). -/
def profileIssues (g : Graph) (n : Term) : List Issue :=
  let a := graphAttrs g n
  (g.types n).eraseDups.flatMap (fun t =>
    match vocabClassEntries.find? (fun e => expandIri e.name == t) with
    | none => []
    | some e =>
      (e.required.flatMap (fun p =>
        if p == "rdf:type" || countOf a (expandIri p) > 0 then []
        else [⟨.must, e.sec, e.name, "required:" ++ p⟩])) ++
      (e.recommended.flatMap (fun p =>
        if p == "rdf:type" || countOf a (expandIri p) > 0 then []
        else [⟨.should, e.sec, e.name, "recommended:" ++ p⟩])))

/-- Profile clauses over all nodes of a graph. -/
def graphProfileIssues (g : Graph) : List Issue :=
  (g.subjects.flatMap (profileIssues g)).eraseDups

/-- Range clauses of the property entries. A datatype range requires a literal of that datatype;
a class range (other than `rdf:List`) forbids a literal. -/
def rangeIssues (g : Graph) : List Issue :=
  (g.flatMap (fun t =>
    (vocabEntries.filter (fun e => e.kind == .prop && expandIri e.name == t.p)).flatMap (fun e =>
      e.range.flatMap (fun r =>
        match t.o with
        | .lit _ d _ =>
          if hasPrefix "xsd:" r then (if d == expandIri r then [] else [⟨.must, e.sec, e.name, "range-datatype:" ++ r⟩])
          else [⟨.must, e.sec, e.name, "range-class-has-literal:" ++ r⟩]
        | _ => if hasPrefix "xsd:" r then [⟨.must, e.sec, e.name, "range-datatype-has-resource:" ++ r⟩] else [])))).eraseDups

/-- Subclass pairs known to the ontology and the vocabulary (expanded IRIs). -/
def subClassPairs : List (String × String) :=
  (vocabEntries.flatMap (fun e => e.subClassOf.map (fun c => (expandIri e.name, expandIri c)))) ++
  (vocabEntries.flatMap (fun e => e.superClassOf.map (fun c => (expandIri c, expandIri e.name)))) ++
  (ontoTriples.filterMap (fun t => if t.2.1 == "rdfs:subClassOf" then some (expandIri t.1, expandIri t.2.2) else none))

/-- One round of subclass closure. -/
def superOf (c : String) : List String := (subClassPairs.filter (fun p => p.1 == c)).map (·.2)

/-- Types entailed for a node: asserted types, domains of the properties it is subject of, ranges of
the properties it is object of, then up the subclass relation (three rounds, enough for the
shallow hierarchy of this vocabulary). -/
def entailedTypes (g : Graph) (n : Term) : List String :=
  let asserted := g.types n
  let dom := (g.filter (fun t => t.s == n)).flatMap (fun t =>
    (vocabEntries.filter (fun e => e.kind == .prop && expandIri e.name == t.p)).flatMap
      (fun e => e.domain.map expandIri))
  let rng := (g.filter (fun t => t.o == n)).flatMap (fun t =>
    (vocabEntries.filter (fun e => e.kind == .prop && expandIri e.name == t.p)).flatMap
      (fun e => e.range.map expandIri))
  let t0 := (asserted ++ dom ++ rng).eraseDups
  let t1 := (t0 ++ t0.flatMap superOf).eraseDups
  let t2 := (t1 ++ t1.flatMap superOf).eraseDups
  (t2 ++ t2.flatMap superOf).eraseDups

/-- Vocabulary Appendix C: a new Motivation MUST be an instance of `oa:Motivation`; `skos:broader`
SHOULD be asserted to at least one existing Motivation. Checked on the nodes that are the object of
`oa:motivatedBy` or `oa:hasPurpose` and that are not one of the thirteen named Motivations. -/
def newMotivationIssues (g : Graph) : List Issue :=
  let known := modelMotivations.map (fun m => oa m)
  let used := (g.filter (fun t => t.p == pMotivatedBy || t.p == pHasPurpose)).map (·.o)
  (used.eraseDups.flatMap (fun m =>
    match m with
    | .iri i =>
      if known.contains i then [] else
      (if (g.types m).contains (oa "Motivation") then [] else [⟨.must, "C", "Motivation", "new-motivation:instance-of-Motivation"⟩]) ++
      (if (g.objs m (skosIri "broader")).isEmpty then [⟨.should, "C", "Motivation", "new-motivation:skos-broader"⟩] else [])
    | _ => [])).eraseDups
where
  skosIri (l : String) : String := "http://www.w3.org/2004/02/skos/core#" ++ l

end Owl2Verify.SemWeb.Full.WebAnnotation
