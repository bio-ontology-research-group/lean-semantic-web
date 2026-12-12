/-
Dublin Core to PROV Mapping (PROV-DC), W3C Working Group Note 30 April 2013 -- Lean
translation (secondary document of this module), from the saved copy of
https://www.w3.org/TR/prov-dc/.

* Table 1 (namespaces), Table 2 and Table 3 (categorisation of DC terms), Tables 4-8 (direct
  mappings), Section 3.2 (PROV refinements), Tables 9 and 10 (terms excluded) as data;
* the complex mappings of Section 3.3 (twelve SPARQL CONSTRUCT queries) and the clean-up example
  of Section 3.4 as data, with an interpreter for CONSTRUCT queries whose WHERE clause is a basic
  graph pattern (SPARQL 1.1 Query 16.2: one instantiation of the template per solution, fresh
  blank nodes per solution, triples with unbound variables or literal subjects dropped);
* the direct mappings applied with the OWL 2 RL rules they rely on ("by applying OWL 2 RL
  reasoning": prp-spo1, cax-sco, cax-eqc1, cax-eqc2, scm-spo, scm-sco, plus prp-inv1/2 over the
  PROV-O inverse names), as a closure on triples;
* Example 1 and the statements the text makes about it, checked by evaluation.

Modelling notes. IRIs are a namespace and a local name. The CONSTRUCT templates are transcribed
as the triples they evidently denote: several are not syntactically valid SPARQL as printed
(Observations P1-P3), which is recorded but not reproduced. SPARQL itself (parsing, other
algebra operators) is not modelled.
-/

namespace Owl2Verify.SemWeb.Full.OwlRlRif.ProvDc

/-- Table 1, the namespaces of the document (plus rdf:, used by `a`). -/
inductive NS where
  | owl | rdfs | prov | dct | ex | rdf | xsd
deriving DecidableEq, Repr

/-- Table 1: prefix, namespace IRI. -/
def table1 : List (String × String) :=
  [("owl", "http://www.w3.org/2002/07/owl#"), ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("prov", "http://www.w3.org/ns/prov#"), ("dct", "http://purl.org/dc/terms/"),
   ("ex", "http://example.org")]

/-- RDF terms. A literal has a lexical form and an optional datatype. -/
inductive N where
  | iri (ns : NS) (name : String)
  | bn (n : Nat)
  | lit (lex : String) (dt : Option String)
deriving DecidableEq, Repr

abbrev dct (s : String) : N := .iri .dct s
abbrev prov (s : String) : N := .iri .prov s
abbrev exi (s : String) : N := .iri .ex s
abbrev rdfType : N := .iri .rdf "type"
abbrev subPropertyOf : N := .iri .rdfs "subPropertyOf"
abbrev subClassOf : N := .iri .rdfs "subClassOf"
abbrev equivalentClass : N := .iri .owl "equivalentClass"

abbrev Tr := N × N × N

/-! ## Section 2: Tables 2 and 3 -/

/-- Table 2 categories. -/
inductive Cat where
  | what | who | when | how
deriving DecidableEq, Repr

/-- Table 2: Categorization of the DC Terms (properties), in document order. -/
def table2 : List (Cat × List String) :=
  [(.what, ["abstract", "accrualMethod", "accrualPeriodicity", "accrualPolicy", "alternative",
      "audience", "bibliographicCitation", "conformsTo", "coverage", "description",
      "educationLevel", "extent", "format", "hasPart", "isPartOf", "identifier",
      "instructionalMethod", "isRequiredBy", "language", "mediator", "medium", "relation",
      "requires", "spatial", "subject", "tableOfContents", "temporal", "title", "type"]),
   (.who, ["contributor", "creator", "publisher", "rightsHolder"]),
   (.when, ["available", "created", "date", "dateAccepted", "dateCopyrighted", "dateSubmitted",
      "issued", "modified", "valid"]),
   (.how, ["accessRights", "hasFormat", "hasVersion", "isFormatOf", "isVersionOf", "license",
      "isReferencedBy", "isReplacedBy", "references", "replaces", "rights", "source"])]

/-- "This leaves one very special term: provenance". -/
def specialTerm : String := "provenance"

/-- Category of a property in Table 2. -/
def catOf (t : String) : Option Cat :=
  (table2.find? (fun p => p.2.contains t)).map Prod.fst

/-- "Descriptive Terms (What?): ... (a total of 25 out of 55 terms)": Table 2 lists 29 descriptive
terms, and 54 terms plus dct:provenance = 55 (Observation P5). -/
theorem table2_counts :
    ((table2.find? (fun p => p.1 = .what)).map (fun p => p.2.length)) = some 29 ∧
    (table2.map (fun p => p.2.length)).sum + 1 = 55 := by decide +kernel

/-- Table 3: Categorization of the DC Terms (Classes). -/
def table3Descriptive : List String :=
  ["AgentClass", "BibliographicResource", "FileFormat", "Frequency", "Jurisdiction",
   "LicenseDocument", "LinguisticSystem", "Location", "LocationPeriodOrJurisdiction", "MediaType",
   "MediaTypeOrExtent", "MethodOfAccrual", "MethodOfInstruction", "PeriodOfTime",
   "PhysicalMedium", "PhysicalResource", "Policy", "ProvenanceStatement", "RightsStatement",
   "SizeOrDuration", "Standard"]
def table3Who : List String := ["Agent"]

/-! ## Section 3.1: direct mappings -/

/-- A mapping row: subject term, relation (rdfs:subPropertyOf, rdfs:subClassOf or
owl:equivalentClass), object term. -/
abbrev Row := N × N × N

/-- Table 4: Direct mappings (Properties), document order (15 rows). -/
def table4 : List Row :=
  [(dct "created", subPropertyOf, prov "generatedAtTime"),
   (dct "creator", subPropertyOf, prov "wasAttributedTo"),
   (dct "contributor", subPropertyOf, prov "wasAttributedTo"),
   (dct "dateAccepted", subPropertyOf, prov "generatedAtTime"),
   (dct "dateCopyrighted", subPropertyOf, prov "generatedAtTime"),
   (dct "dateSubmitted", subPropertyOf, prov "generatedAtTime"),
   (dct "hasFormat", subPropertyOf, prov "alternateOf"),
   (dct "isFormatOf", subPropertyOf, prov "alternateOf"),
   (dct "isFormatOf", subPropertyOf, prov "wasDerivedFrom"),
   (dct "issued", subPropertyOf, prov "generatedAtTime"),
   (dct "modified", subPropertyOf, prov "generatedAtTime"),
   (dct "publisher", subPropertyOf, prov "wasAttributedTo"),
   (dct "references", subPropertyOf, prov "wasDerivedFrom"),
   (dct "rightsHolder", subPropertyOf, prov "wasAttributedTo"),
   (dct "source", subPropertyOf, prov "wasDerivedFrom")]

/-- Table 5: Direct mappings (Classes), document order (11 rows). -/
def table5 : List Row :=
  [(dct "Agent", equivalentClass, prov "Agent"),
   (dct "BibliographicResource", subClassOf, prov "Entity"),
   (dct "LicenseDocument", subClassOf, prov "Entity"),
   (dct "LinguisticSystem", subClassOf, prov "Plan"),
   (dct "Location", equivalentClass, prov "Location"),
   (dct "MethodOfAccrual", subClassOf, prov "Plan"),
   (dct "MethodOfInstruction", subClassOf, prov "Plan"),
   (dct "RightsStatement", subClassOf, prov "Entity"),
   (dct "PhysicalResource", subClassOf, prov "Entity"),
   (dct "Policy", subClassOf, prov "Plan"),
   (dct "ProvenanceStatement", subClassOf, prov "Bundle")]

/-- Table 6: Direct mappings (Properties generalizing PROV terms). -/
def table6 : List Row :=
  [(prov "hadPrimarySource", subPropertyOf, dct "source"),
   (prov "wasRevisionOf", subPropertyOf, dct "isVersionOf")]

/-- Table 7: Direct mappings (Classes generalizing PROV terms). -/
def table7 : List Row := [(prov "Location", subClassOf, dct "LocationPeriodOrJurisdiction")]

/-- Table 8: Direct mappings to the PROV terms not included in the core. -/
def table8 : List Row :=
  [(dct "hasFormat", subPropertyOf, prov "hadDerivation"),
   (dct "hasVersion", subPropertyOf, prov "hadRevision"),
   (dct "isReferencedBy", subPropertyOf, prov "hadDerivation"),
   (dct "provenance", subPropertyOf, prov "has_provenance")]

/-- All direct mappings [PROV-DC-DIRECT-MAPPINGS] as stated in Tables 4-8. -/
def directMappings : List Row := table4 ++ table5 ++ table6 ++ table7 ++ table8

/-- Section 3.2: PROV refinements [PROV-DC-REFINEMENTS] (13 lines, 15 triples). -/
def refinements : List Row :=
  [(prov "Publish", subClassOf, prov "Activity"), (prov "Contribute", subClassOf, prov "Activity"),
   (prov "Create", subClassOf, prov "Activity"), (prov "Create", subClassOf, prov "Contribute"),
   (prov "RightsAssignment", subClassOf, prov "Activity"),
   (prov "Modify", subClassOf, prov "Activity"), (prov "Accept", subClassOf, prov "Activity"),
   (prov "Copyright", subClassOf, prov "Activity"), (prov "Submit", subClassOf, prov "Activity"),
   (prov "Replace", subClassOf, prov "Activity"), (prov "Publisher", subClassOf, prov "Role"),
   (prov "Contributor", subClassOf, prov "Role"), (prov "Creator", subClassOf, prov "Role"),
   (prov "Creator", subClassOf, prov "Contributor"),
   (prov "RightsHolder", subClassOf, prov "Role")]

example : table4.length = 15 ∧ table5.length = 11 ∧ refinements.length = 15 := by decide

/-- PARAMETER from PROV-O (saved copy, prov-o.ttl): the inverse names declared with the
annotation prov:inverse that the mapping uses ("hadDerivation" for prov:wasDerivedFrom,
"hadRevision" for prov:wasRevisionOf). PROV-O does not declare them with owl:inverseOf; reading
them as inverse properties is the assumption of Table 8 ("Inverse property of ..."). -/
def provInverses : List (N × N) :=
  [(prov "wasDerivedFrom", prov "hadDerivation"), (prov "wasRevisionOf", prov "hadRevision")]

/-! ## Section 3.5: excluded terms -/

/-- Table 9: List of properties excluded from the mapping (term, category), document order. -/
def table9 : List (String × Cat) :=
  [("abstract", .what), ("accessRights", .how), ("accrualMethod", .what),
   ("accrualPeriodicity", .what), ("accrualPolicy", .what), ("alternative", .what),
   ("audience", .what), ("available", .when), ("bibliographicCitation", .what),
   ("conformsTo", .what), ("coverage", .what), ("description", .what), ("educationLevel", .what),
   ("extent", .what), ("format", .what), ("hasPart", .what), ("identifier", .what),
   ("instructionalMethod", .what), ("isPartOf", .what), ("isRequiredBy", .what),
   ("language", .what), ("license", .how), ("mediator", .what), ("medium", .what),
   ("rights", .how), ("relation", .what), ("requires", .what), ("spatial", .what),
   ("subject", .what), ("tableOfContents", .what), ("temporal", .what), ("title", .what),
   ("type", .what), ("valid", .when)]

/-- Table 10: List of classes excluded from the mapping. -/
def table10 : List String :=
  ["AgentClass", "FileFormat", "Frequency", "Jurisdiction", "MediaType", "MediaTypeOrExtent",
   "PeriodOfTime", "PhysicalMedium", "SizeOrDuration", "Standard"]

/-- The category given in Table 9 agrees with Table 2 for every excluded property. -/
theorem table9_categories_agree :
    table9.all (fun p => catOf p.1 == some p.2) = true := by decide +kernel

/-! ## Section 3.3: complex mappings (SPARQL CONSTRUCT) -/

/-- A term of a query: variable, template blank node (named by its label; Turtle [ ... ] nodes
get a label here), or constant. -/
inductive QT where
  | var (x : String)
  | bn (label : String)
  | c (n : N)
deriving DecidableEq, Repr

abbrev QTr := QT × QT × QT

/-- A CONSTRUCT query with a basic graph pattern. `dateVar` names the variable that Section
3.3.2 says must be an xsd:dateTime literal ("the mapping is only valid for those literals that
have the datatype xsd:dateTime"), which the printed WHERE clauses do not test. -/
structure Construct where
  name : String
  template : List QTr
  wherePat : List QTr
  dateVar : Option String := none
deriving Repr

private abbrev v := QT.var
private abbrev b := QT.bn
private abbrev pc (s : String) : QT := .c (prov s)
private abbrev a : QT := .c rdfType

/-- The qualified association of the Who mappings with role class `role`. -/
private def assoc (act : String) (role : String) : List QTr :=
  [(b act, pc "wasAssociatedWith", v "agent"), (b act, pc "qualifiedAssociation", b "assoc"),
   (b "assoc", a, pc "Association"), (b "assoc", pc "agent", v "agent"),
   (b "assoc", pc "hadRole", b "role"), (b "role", a, pc role)]

/-- 3.3.1.1 dct:creator. -/
def q_creator : Construct where
  name := "dct:creator"
  template :=
    [(v "document", a, pc "Entity"), (v "document", pc "wasAttributedTo", v "agent"),
     (v "agent", a, pc "Agent"),
     (b "activity", a, pc "Activity"), (b "activity", a, pc "Create")] ++ assoc "activity" "Creator" ++
    [(b "resultingEntity", a, pc "Entity"), (b "resultingEntity", pc "specializationOf", v "document"),
     (b "resultingEntity", pc "wasGeneratedBy", b "activity"),
     (b "resultingEntity", pc "wasAttributedTo", v "agent")]
  wherePat := [(v "document", .c (dct "creator"), v "agent")]

/-- 3.3.1.2 dct:contributor. -/
def q_contributor : Construct where
  name := "dct:contributor"
  template :=
    [(v "document", a, pc "Entity"), (v "document", pc "wasAttributedTo", v "agent"),
     (v "agent", a, pc "Agent"),
     (b "activity", a, pc "Activity"), (b "activity", a, pc "Contribute")] ++
    assoc "activity" "Contributor" ++
    [(b "resultingEntity", a, pc "Entity"), (b "resultingEntity", pc "specializationOf", v "document"),
     (b "resultingEntity", pc "wasGeneratedBy", b "activity"),
     (b "resultingEntity", pc "wasAttributedTo", v "agent")]
  wherePat := [(v "document", .c (dct "contributor"), v "agent")]

/-- 3.3.1.3 dct:publisher (the printed template lacks ';' after prov:wasDerivedFrom _:usedEntity,
Observation P1). -/
def q_publisher : Construct where
  name := "dct:publisher"
  template :=
    [(v "document", a, pc "Entity"), (v "document", pc "wasAttributedTo", v "agent"),
     (v "agent", a, pc "Agent"),
     (b "usedEntity", a, pc "Entity"), (b "usedEntity", pc "specializationOf", v "document"),
     (b "activity", a, pc "Activity"), (b "activity", a, pc "Publish"),
     (b "activity", pc "used", b "usedEntity")] ++ assoc "activity" "Publisher" ++
    [(b "resultingEntity", a, pc "Entity"), (b "resultingEntity", pc "specializationOf", v "document"),
     (b "resultingEntity", pc "wasDerivedFrom", b "usedEntity"),
     (b "resultingEntity", pc "wasGeneratedBy", b "activity"),
     (b "resultingEntity", pc "wasAttributedTo", v "agent")]
  wherePat := [(v "document", .c (dct "publisher"), v "agent")]

/-- 3.3.1.4 dct:rightsHolder (same missing ';', Observation P1). -/
def q_rightsHolder : Construct where
  name := "dct:rightsHolder"
  template :=
    [(v "document", a, pc "Entity"), (v "document", pc "wasAttributedTo", v "agent"),
     (v "agent", a, pc "Agent"),
     (b "oldRightsEntity", a, pc "Entity"), (b "oldRightsEntity", pc "specializationOf", v "document"),
     (b "activity", a, pc "Activity"), (b "activity", a, pc "RightsAssignment"),
     (b "activity", pc "used", b "oldRightsEntity")] ++ assoc "activity" "RightsHolder" ++
    [(b "newRightsEntity", a, pc "Entity"), (b "newRightsEntity", pc "specializationOf", v "document"),
     (b "newRightsEntity", pc "wasDerivedFrom", b "oldRightsEntity"),
     (b "newRightsEntity", pc "wasGeneratedBy", b "activity"),
     (b "newRightsEntity", pc "wasAttributedTo", v "agent")]
  wherePat := [(v "document", .c (dct "rightsHolder"), v "agent")]

/-- 3.3.2.1 dct:date. -/
def q_date : Construct where
  name := "dct:date"
  template := [(b "event", a, pc "InstantaneousEvent"), (b "event", pc "atTime", v "date")]
  wherePat := [(v "document", .c (dct "date"), v "date")]
  dateVar := some "date"

/-- The output part shared by the When mappings: the specialisation generated at ?date by
_:activity, with a qualified generation (`gen` is the [ a prov:Generation ... ] node). -/
private def generated (ent : String) : List QTr :=
  [(b ent, a, pc "Entity"), (b ent, pc "specializationOf", v "document"),
   (b ent, pc "wasGeneratedBy", b "activity"), (b ent, pc "wasGeneratedAtTime", v "date"),
   (b ent, pc "qualifiedGeneration", b "gen"), (b "gen", a, pc "Generation"),
   (b "gen", pc "atTime", v "date"), (b "gen", pc "activity", b "activity")]

/-- A When mapping with an input specialisation (issued, modified, dateAccepted,
dateSubmitted; the printed "_:usedEntity a prov:Entity. prov:specializationOf ?document." is not
valid syntax, Observation P2). -/
private def whenWithInput (nm term act ent : String) : Construct where
  name := nm
  template :=
    [(v "document", a, pc "Entity"), (b "activity", a, pc "Activity"), (b "activity", a, pc act),
     (b "activity", pc "used", b "usedEntity"),
     (b "usedEntity", a, pc "Entity"), (b "usedEntity", pc "specializationOf", v "document")] ++
    generated ent ++ [(b ent, pc "wasDerivedFrom", b "usedEntity")]
  wherePat := [(v "document", .c (dct term), v "date")]
  dateVar := some "date"

/-- 3.3.2.2 dct:created (the printed "_:activity a prov:Activity, prov:Create;" followed by a new
subject is not valid syntax, Observation P2). -/
def q_created : Construct where
  name := "dct:created"
  template := [(v "document", a, pc "Entity"), (b "activity", a, pc "Activity"),
    (b "activity", a, pc "Create")] ++ generated "createdEntity"
  wherePat := [(v "document", .c (dct "created"), v "date")]
  dateVar := some "date"

/-- 3.3.2.3 dct:issued. -/
def q_issued : Construct := whenWithInput "dct:issued" "issued" "Publish" "issEntity"
/-- 3.3.2.4 dct:modified. -/
def q_modified : Construct := whenWithInput "dct:modified" "modified" "Modify" "modifiedEntity"
/-- 3.3.2.5 dct:dateAccepted. -/
def q_dateAccepted : Construct := whenWithInput "dct:dateAccepted" "dateAccepted" "Accept" "acceptedEntity"

/-- 3.3.2.6 dct:dateCopyrighted ("_:usedEntity is not required"). -/
def q_dateCopyrighted : Construct where
  name := "dct:dateCopyrighted"
  template := [(v "document", a, pc "Entity"), (b "activity", a, pc "Activity"),
    (b "activity", a, pc "Copyright")] ++ generated "copyrightedEntity"
  wherePat := [(v "document", .c (dct "dateCopyrighted"), v "date")]
  dateVar := some "date"

/-- 3.3.2.7 dct:dateSubmitted. -/
def q_dateSubmitted : Construct := whenWithInput "dct:dateSubmitted" "dateSubmitted" "Submit" "submittedEntity"

/-- 3.3.3.1 dct:replaces (the printed "prov:specializationOf ?document2;" followed by a new
subject is not valid syntax, Observation P2). -/
def q_replaces : Construct where
  name := "dct:replaces"
  template :=
    [(v "document", a, pc "Entity"), (v "document2", a, pc "Entity"),
     (b "activity", a, pc "Activity"), (b "activity", a, pc "Replace"),
     (b "activity", pc "used", b "oldEntity"),
     (b "oldEntity", a, pc "Entity"), (b "oldEntity", pc "specializationOf", v "document2"),
     (b "newEntity", a, pc "Entity"), (b "newEntity", pc "specializationOf", v "document"),
     (b "newEntity", pc "wasGeneratedBy", b "activity"),
     (b "newEntity", pc "wasDerivedFrom", b "oldEntity"),
     (b "newEntity", pc "alternateOf", b "oldEntity")]
  wherePat := [(v "document", .c (dct "replaces"), v "document2")]

/-- "The term dct:isReplacedBy would produce a similar mapping, inverting the roles of document
and document2" (derived, not printed). -/
def q_isReplacedBy : Construct :=
  { q_replaces with
    name := "dct:isReplacedBy"
    wherePat := [(v "document2", .c (dct "isReplacedBy"), v "document")] }

/-- The twelve complex mappings of Section 3.3, document order. -/
def complexMappings : List Construct :=
  [q_creator, q_contributor, q_publisher, q_rightsHolder, q_date, q_created, q_issued,
   q_modified, q_dateAccepted, q_dateCopyrighted, q_dateSubmitted, q_replaces]

/-- Section 3.4, clean-up suggestion 1: dct:creator and dct:created conflated (the printed
"_:activity a prov:Activity, prov:Create." followed by predicates is not valid syntax,
Observation P2). -/
def q_cleanupCreatorCreated : Construct where
  name := "cleanup creator+created"
  template := [(v "document", a, pc "Entity"), (b "activity", a, pc "Activity"),
    (b "activity", a, pc "Create")] ++
    [(b "activity", pc "wasAssociatedWith", v "agent"), (b "activity", pc "qualifiedAssociation", b "assoc"),
     (b "assoc", a, pc "Association"), (b "assoc", pc "agent", v "agent"),
     (b "assoc", pc "hadRole", b "role"), (b "role", a, pc "Creator")] ++ generated "createdEntity"
  wherePat := [(v "document", .c (dct "creator"), v "agent"),
               (v "document", .c (dct "created"), v "date")]

/-! ## The CONSTRUCT interpreter -/

/-- A solution mapping. -/
abbrev Sol := List (String × N)

def Sol.get (μ : Sol) (x : String) : Option N := (μ.find? (fun p => p.1 = x)).map Prod.snd

/-- Match a pattern term. -/
def QT.matchN (μ : Sol) : QT → N → Option Sol
  | .c n, m => if n = m then some μ else none
  | .var x, m => match μ.get x with
    | some n => if n = m then some μ else none
    | none => some ((x, m) :: μ)
  | .bn _, _ => none

/-- Evaluate a basic graph pattern (SPARQL 1.1 Query 18.3.1, simple entailment): all solutions. -/
def bgp (G : List Tr) : List QTr → Sol → List Sol
  | [], μ => [μ]
  | p :: ps, μ => (G.filterMap (fun t => (p.1.matchN μ t.1).bind (fun μ =>
      (p.2.1.matchN μ t.2.1).bind (fun μ => p.2.2.matchN μ t.2.2)))).flatMap (bgp G ps)

/-- Index of a blank-node label in the template (to make fresh nodes). -/
def bnIndex (labels : List String) (l : String) : Nat := labels.idxOf l

/-- Instantiate a template term for solution number `k` (blank nodes renamed apart per solution:
SPARQL 1.1 Query 16.2, "blank nodes ... scoped to the template for each solution"). -/
def QT.inst (base k width : Nat) (labels : List String) (μ : Sol) : QT → Option N
  | .c n => some n
  | .var x => μ.get x
  | .bn l => some (.bn (base + k * width + bnIndex labels l))

/-- Blank-node labels of a template. -/
def Construct.labels (q : Construct) : List String :=
  (q.template.flatMap (fun t => [t.1, t.2.1, t.2.2])).filterMap
    (fun x => match x with | .bn l => some l | _ => none) |>.eraseDups

/-- Is a solution admissible under the xsd:dateTime condition of 3.3.2? -/
def Construct.dateOk (q : Construct) (μ : Sol) : Bool :=
  match q.dateVar with
  | none => true
  | some x => match μ.get x with
    | some (.lit _ (some "xsd:dateTime")) => true
    | _ => false

/-- Add without duplicates. -/
def addAll (G : List Tr) (ts : List Tr) : List Tr :=
  ts.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) G

/-- The result of a CONSTRUCT query: the set union of the template instances, one per solution;
triples with an unbound variable or with a literal subject are not included. With
`enforceDate`, solutions violating the stated xsd:dateTime condition are skipped. -/
def Construct.run (q : Construct) (enforceDate : Bool) (base : Nat) (G : List Tr) : List Tr :=
  let sols := bgp G q.wherePat []
  let sols := if enforceDate then sols.filter q.dateOk else sols
  let labels := q.labels
  let width := labels.length + 1
  let insts := (sols.zip (List.range sols.length)).flatMap (fun p =>
    q.template.filterMap (fun t =>
      match t.1.inst base p.2 width labels p.1, t.2.1.inst base p.2 width labels p.1,
            t.2.2.inst base p.2 width labels p.1 with
      | some (.lit _ _), _, _ => none
      | some s, some pr, some o => some (s, pr, o)
      | _, _, _ => none))
  addAll [] insts

/-! ## OWL 2 RL reasoning with the direct mappings -/

/-- One round of prp-spo1, cax-sco, cax-eqc1/2, scm-spo, scm-sco and prp-inv1/2 (over the
inverse names of `provInverses`). -/
def rlStep (G : List Tr) : List Tr :=
  let new := G.flatMap (fun t =>
    G.filterMap (fun s =>
      if s.2.1 = subPropertyOf ∧ s.1 = t.2.1 then some (t.1, s.2.2, t.2.2)          -- prp-spo1
      else if s.2.1 = subClassOf ∧ t.2.1 = rdfType ∧ s.1 = t.2.2 then some (t.1, rdfType, s.2.2) -- cax-sco
      else if s.2.1 = equivalentClass ∧ t.2.1 = rdfType ∧ s.1 = t.2.2 then some (t.1, rdfType, s.2.2)
      else if s.2.1 = equivalentClass ∧ t.2.1 = rdfType ∧ s.2.2 = t.2.2 then some (t.1, rdfType, s.1)
      else if s.2.1 = subPropertyOf ∧ t.2.1 = subPropertyOf ∧ t.2.2 = s.1 then some (t.1, subPropertyOf, s.2.2)
      else if s.2.1 = subClassOf ∧ t.2.1 = subClassOf ∧ t.2.2 = s.1 then some (t.1, subClassOf, s.2.2)
      else none)) ++
    G.flatMap (fun t => provInverses.filterMap (fun pq =>
      if t.2.1 = pq.1 then some (t.2.2, pq.2, t.1)
      else if t.2.1 = pq.2 then some (t.2.2, pq.1, t.1) else none))
  addAll G new

/-- Closure with fuel. -/
def rlClosure (fuel : Nat) (G : List Tr) : List Tr :=
  (List.range fuel).foldl (fun G _ => rlStep G) G

/-! ## Example 1 and the statements about it -/

/-- Example 1 (Section 2.2), a simple metadata record. -/
def example1 : List Tr :=
  [(exi "prov-dc-20130312", dct "title", .lit "A mapping from Dublin Core..." none),
   (exi "prov-dc-20130312", dct "creator", exi "kai"),
   (exi "prov-dc-20130312", dct "creator", exi "daniel"),
   (exi "prov-dc-20130312", dct "creator", exi "simon"),
   (exi "prov-dc-20130312", dct "creator", exi "michael"),
   (exi "prov-dc-20130312", dct "created", .lit "2012-02-28" none),
   (exi "prov-dc-20130312", dct "publisher", exi "w3c"),
   (exi "prov-dc-20130312", dct "issued", .lit "2012-02-29" none),
   (exi "prov-dc-20130312", dct "subject", exi "dublincore"),
   (exi "prov-dc-20130312", dct "replaces", exi "prov-dc-20121211"),
   (exi "prov-dc-20130312", dct "format", .lit "HTML" none)]

def doc1 : N := exi "prov-dc-20130312"

/-- Section 3.1: "applying the direct mappings to a metadata record such as Example 1 will infer
that the resource (ex:prov-dc-20130312) was prov:generatedAtTime at two different times", and
the creators and publisher are inferred as prov:wasAttributedTo. -/
theorem example1_direct :
    let C := rlClosure 2 (example1 ++ directMappings)
    ((C.filter (fun t => t.1 = doc1 ∧ t.2.1 = prov "generatedAtTime")).map (fun t => t.2.2) =
      [.lit "2012-02-28" none, .lit "2012-02-29" none]) ∧
    ((C.filter (fun t => t.1 = doc1 ∧ t.2.1 = prov "wasAttributedTo")).length = 5) := by
  decide +kernel

/-- Section 3.3.1.1 applied to Example 1: four solutions, 15 template triples each, the triple
?document a prov:Entity shared: 57 distinct triples, 16 fresh blank nodes. -/
theorem example1_creator :
    let out := q_creator.run false 1000 example1
    out.length = 4 * 15 - 3 ∧ q_creator.labels.length = 4 := by decide +kernel

/-- Figure 1 (dct:publisher): 19 triples and five blank nodes (usedEntity, activity, the
association, the role, resultingEntity) for one dct:publisher statement. -/
theorem example1_publisher :
    (q_publisher.run false 1000 example1).length = 19 ∧ q_publisher.labels.length = 5 := by
  decide +kernel

/-- Section 3.3.2: "the mapping is only valid for those literals that have the datatype
xsd:dateTime": Example 1's dates are plain literals, so the printed query (no FILTER) produces
the When mapping although the stated condition excludes it (Observation P4). -/
theorem example1_created_dateCondition :
    (q_created.run false 1000 example1).length = 11 ∧
    (q_created.run true 1000 example1).length = 0 := by decide +kernel

/-- dct:replaces on Example 1: 12 triples, three blank nodes. -/
theorem example1_replaces :
    (q_replaces.run false 1000 example1).length = 12 := by decide +kernel

/-- The complex mappings use prov:wasGeneratedAtTime, which is not a PROV-O term (the saved
prov-o.ttl has no occurrence; the direct mappings of Table 4 use prov:generatedAtTime):
Observation P3. -/
theorem complex_uses_wasGeneratedAtTime :
    (complexMappings.filter (fun q => q.template.any (fun t => t.2.1 == .c (prov "wasGeneratedAtTime")))).map
      Construct.name =
      ["dct:created", "dct:issued", "dct:modified", "dct:dateAccepted", "dct:dateCopyrighted",
       "dct:dateSubmitted"] ∧
    directMappings.all (fun r => r.2.2 != prov "wasGeneratedAtTime") = true := by decide +kernel

/-- Section 3.4: the clean-up query yields one activity for a record with one creator and one
creation date, linking agent and date (17 triples). -/
theorem cleanup_example :
    let g : List Tr := [(doc1, dct "creator", exi "kai"),
      (doc1, dct "created", .lit "2012-02-28T00:00:00" (some "xsd:dateTime"))]
    (q_cleanupCreatorCreated.run false 0 g).length = 17 := by decide +kernel

/-! ## Coverage of Table 2 by the mapping -/

/-- DC properties mapped directly (Tables 4, 6, 8). -/
def directlyMapped : List String :=
  (directMappings.flatMap (fun r => [r.1, r.2.2])).filterMap
    (fun n => match n with | .iri .dct s => some s | _ => none)

/-- DC properties with a complex mapping (Section 3.3). -/
def complexlyMapped : List String :=
  ["creator", "contributor", "publisher", "rightsHolder", "date", "created", "issued", "modified",
   "dateAccepted", "dateCopyrighted", "dateSubmitted", "replaces"]

/-- Every property of Table 2 is mapped (directly or by a complex mapping) or excluded in
Table 9, except dct:isReplacedBy, which only gets a sentence ("would produce a similar
mapping") (Observation P6). -/
theorem table2_accounted :
    ((table2.flatMap Prod.snd).filter (fun t => !(directlyMapped.contains t ||
      complexlyMapped.contains t || table9.any (fun p => p.1 = t)))) = ["isReplacedBy"] := by
  decide +kernel

/-- Every class of Table 3 is mapped (Tables 5, 7) or excluded (Table 10). -/
theorem table3_accounted :
    ((table3Descriptive ++ table3Who).filter (fun t => !(directlyMapped.contains t ||
      table10.contains t))) = [] := by decide +kernel

/-- No term is both mapped and excluded. -/
theorem mapped_excluded_disjoint :
    table9.all (fun p => !(directlyMapped.contains p.1 || complexlyMapped.contains p.1)) = true ∧
    table10.all (fun t => !directlyMapped.contains t) = true := by decide +kernel

/-! ## The version/revision mapping (Tables 6 and 8) -/

/-- "West Side Story is a version (adaptation) of Romeo and Juliet, but not a revision"
(Table 6, rationale for prov:wasRevisionOf ⊑ dct:isVersionOf). With Table 8's
dct:hasVersion ⊑ prov:hadRevision and the PROV-O inverse name hadRevision of wasRevisionOf, the
statement "Romeo and Juliet dct:hasVersion West Side Story" entails "West Side Story
prov:wasRevisionOf Romeo and Juliet" (Observation P7). -/
theorem version_becomes_revision :
    (rlClosure 2 ((exi "romeoAndJuliet", dct "hasVersion", exi "westSideStory") :: directMappings)).contains
      (exi "westSideStory", prov "wasRevisionOf", exi "romeoAndJuliet") = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlRlRif.ProvDc
