import Owl2Verify.SemWeb.Full.VoidDqv.DqvData
import Owl2Verify.SemWeb.Full.VoidDqv.DuvData

/-!
  Owl2Verify.SemWeb.Full.VoidDqv.Duv
  "Data on the Web Best Practices: Dataset Usage Vocabulary", W3C Working Group Note
  15 December 2016 (https://www.w3.org/TR/vocab-duv/), and the DUV vocabulary file
  (http://www.w3.org/ns/duv, src/duv.ttl).

  * Section 7 as data (`duvDocEntries`, generated) and as axioms (`duvDoc`), compared with the
    file (`duvFile`, `duvFileOther`, `duvFileUsageNotes` in `DqvData`).
  * The usage notes read as (subject class, predicate, object class) patterns and the examples
    checked against them.
  * The bibliographic reference template of 6.1 as a function, checked on Example 1.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv.Duv

open Owl2Verify.SemWeb.Full.VoidDqv
open Owl2Verify.SemWeb.Full.VoidDqv.Dqv (duvFile duvFileOther duvFileUsageNotes)

/-! ## Section 7 against the file -/

/-- Section 7 read as axioms: the four classes and their `rdfs:subClassOf` rows, the DUV
    properties of 7.5 declared. -/
def duvDoc : Ontology :=
  (duvDocEntries.flatMap fun e =>
    let (_, kind, t, _, sup) := e
    if kind == "class" then .declClass t :: sup.map (fun s => .subClassOf t (.named s))
    else if t.startsWith "duv:" then [.declProp t .rdfProperty] else [])

/-- The classes agree; the file lacks both subclass axioms: the one of 7.1 is written
    `rdfs:subclassOf` in the file (not an RDFS term, so no axiom), the one of 7.4
    (`duv:UserFeedback rdfs:subClassOf oa:Annotation`) is absent. -/
theorem duv_classes :
    duvDoc.classes = duvFile.classes ∧
    (duvDoc.filter fun ax => match ax with
      | .subClassOf .. => true
      | _ => false) =
      [.subClassOf "duv:RatingFeedback" (.named "duv:UserFeedback"),
       .subClassOf "duv:UserFeedback" (.named "oa:Annotation")] ∧
    (duvFile.all fun ax => match ax with
      | .subClassOf .. => false
      | _ => true) = true ∧
    duvFileOther = [⟨.iri "duv:RatingFeedback", "rdfs:subclassOf", .iri "duv:UserFeedback"⟩] := by
  decide +kernel

/-- The DUV properties: section 7.5 has `duv:performedBy`, which the file does not declare; the
    file has `duv:hasFeedback`, which 7.5 does not list (6.3 names it in the feedback model). -/
theorem duv_props :
    duvDoc.props.filter (fun p => !duvFile.props.contains p) = ["duv:performedBy"] ∧
    duvFile.props.filter (fun p => !duvDoc.props.contains p) = ["duv:hasFeedback"] := by
  decide +kernel

/-- The file has no domain or range axioms: its constraints are the usage notes. -/
theorem duv_file_no_domain_range :
    (duvFile.all fun ax => match ax with
      | .domain .. => false
      | .range .. => false
      | _ => true) = true := by decide +kernel

/-! ## Usage notes -/

/-- Usage-note rows whose printed predicate is not the term of the entry: `fundedBy` without
    prefix, `oa:hasUsage` for `duv:hasUsage` (twice), `oa:hasUsageTool` for
    `duv:hasUsageTool`. -/
theorem usage_note_predicates :
    (duvDocEntries.flatMap fun e => (e.2.2.2.1.filter fun n => n.2.1 != e.2.2.1).map
      fun n => (e.2.2.1, n.2.1)) =
      [("disco:fundedBy", "fundedBy"), ("duv:hasUsage", "oa:hasUsage"),
       ("duv:hasUsage", "oa:hasUsage"), ("duv:hasUsageTool", "oa:hasUsageTool")] := by
  decide +kernel

/-- Classes the usage notes use.  `dcat:Usage` (subject of the `hasUsageTool` note) is not a
    DCAT class; `duv:Usage` is meant.  One note leaves the object blank (`oa:hasBody` for
    `duv:UserFeedback`). -/
def knownClasses : List IRI :=
  ["dcat:Dataset", "dcat:Distribution", "rdfs:Literal", "foaf:Agent", "duv:Usage", "duv:UsageTool",
   "duv:UserFeedback", "duv:RatingFeedback", "oa:Annotation", "oa:TextualBody", "oa:Motivation",
   "skos:Concept"]

theorem usage_note_classes :
    (duvDocEntries.flatMap fun e => e.2.2.2.1.flatMap fun n =>
      [n.1, n.2.2].filter fun c => !knownClasses.contains c) = ["", "dcat:Usage"] := by
  decide +kernel

/-- Split a character list at a separator (structural recursion, reduces in the kernel). -/
def splitChar (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: r =>
    let rest := splitChar c r
    if x == c then [] :: rest else
      match rest with
      | w :: ws => (x :: w) :: ws
      | [] => [[x]]

/-- Parse a usage-note string of the file ("S (subject) P (predicate) O (object)"). -/
def parseNote (s : String) : Option (IRI × IRI × IRI) :=
  match (splitChar ' ' s.toList).map String.ofList with
  | [a, "(subject)", b, "(predicate)", c, "(object)"] => some (a, b, c)
  | _ => none

/-- The usage notes of the file agree with the document for `duv:hasDistributor`; the file also
    has the two `duv:hasFeedback` notes (Dataset / Distribution to UserFeedback). -/
theorem file_usage_notes :
    duvFileUsageNotes.filterMap (fun n => parseNote n.2) =
      [("dcat:Dataset", "duv:hasFeedback", "duv:UserFeedback"),
       ("dcat:Distribution", "duv:hasFeedback", "duv:UserFeedback"),
       ("dcat:Dataset", "duv:hasDistributor", "foaf:Agent"),
       ("dcat:Distribution", "duv:hasDistributor", "foaf:Agent")] ∧
    ((duvDocEntries.filter (·.2.2.1 == "duv:hasDistributor")).flatMap (·.2.2.2.1)) =
      [("dcat:Dataset", "duv:hasDistributor", "foaf:Agent"),
       ("dcat:Distribution", "duv:hasDistributor", "foaf:Agent")] := by
  decide +kernel

/-- The document writes `dct:`, the examples (and this translation) `dcterms:` for the same
    namespace. -/
def normDct (s : IRI) : IRI :=
  if s.startsWith "dct:" then "dcterms:" ++ String.ofList (s.toList.drop 4) else s

/-- All usage patterns (document 7.5 and file), with the predicate of each document row taken
    from its entry heading (so the printed `oa:hasUsage` counts as `duv:hasUsage`). -/
def patterns : List (IRI × IRI × IRI) :=
  (duvDocEntries.flatMap fun e => e.2.2.2.1.map fun n => (n.1, normDct e.2.2.1, n.2.2)) ++
  (duvFileUsageNotes.filterMap fun n => parseNote n.2).filter (·.2.1 == "duv:hasFeedback")

/-- A node fits a class position of a pattern: blank position (anything); `rdfs:Literal` (a
    literal); a class (a typed resource of that class, in the closure). -/
def fits (cl : Graph) (c : IRI) (x : Term) : Bool :=
  c == "" || (if c == "rdfs:Literal" then x.isLit else !x.isLit && cl.isA x c)

/-- Typed in the closure (untyped nodes are not judged: open world). -/
def typed (cl : Graph) (x : Term) : Bool := x.isLit || cl.any fun t => t.s == x && t.p == rdfType

/-- Triples whose predicate has usage patterns, whose subject and object are typed (or literal),
    and that fit none of the patterns of that predicate. -/
def outsidePatterns (g : Graph) : List Triple :=
  let cl := closureNoDR duvDoc g
  g.filter fun t =>
    let ps := patterns.filter (·.2.1 == t.p)
    !ps.isEmpty && typed cl t.s && typed cl t.o &&
      !(ps.any fun p => fits cl p.1 t.s && fits cl p.2.2 t.o)

/-- Expected from reading the examples against the notes: Examples 1-3 and 5 fit; in Example 4
    the distribution has a `dct:description` (notes: only Usage / UsageTool) and both feedback
    resources have a `dct:creator` (notes: only Dataset / Distribution); in Example 6 the
    description of the distribution, title and creation date of the usage and of the tool, the
    identifier of the tool, `duv:hasUsageTool` (the note's subject is `dcat:Usage`) and
    `duv:refersTo` to a distribution (the note's object is `dcat:Dataset`) are outside. -/
theorem examples_against_usage_notes :
    duvExamples.map (fun e => (outsidePatterns e.2).length) = [0, 0, 0, 3, 0, 8] := by
  decide +kernel

/-- Example 6: the usage refers to a distribution, the usage note of `duv:refersTo` to a
    dataset. -/
theorem ex6_refersTo :
    (outsidePatterns duvEx_6).contains ⟨.iri ":route-vis", "duv:refersTo", .iri ":stops-2015-05-05.csv"⟩ = true := by
  decide +kernel

/-- Example 4 (feedback): the bodies are string literals; the note of `oa:hasBody` for
    `oa:Annotation` (of which `duv:UserFeedback` is a subclass, 7.4) gives `oa:TextualBody`. -/
theorem ex4_literal_bodies :
    ((duvEx_4.filter (·.p == "oa:hasBody")).all (·.o.isLit)) = true ∧
    (closureNoDR duvDoc duvEx_4).isA (.iri ":comment1") "oa:Annotation" = true ∧
    patterns.contains ("oa:Annotation", "oa:hasBody", "oa:TextualBody") = true := by
  decide +kernel

/-- Example 5 (rating feedback) gives the rating with `oa:hasBody`; `duv:hasRating`, defined for
    exactly this ("RatingFeedback has rating opinion"), is used by no example. -/
theorem hasRating_unused :
    (duvExamples.all fun e => !(e.2.any (·.p == "duv:hasRating"))) = true ∧
    duvEx_5.contains ⟨.iri ":rating1", "oa:hasBody", .iri ":good"⟩ = true := by
  decide +kernel

/-- Example 4 uses `foaf:Name` (the FOAF property is `foaf:name`); Example 6 gives the tool the
    DOI of the dataset as identifier. -/
theorem example_slips :
    duvEx_4.contains ⟨.iri ":localresident", "foaf:Name", .lit "Alan Law" "xsd:string" ""⟩ = true ∧
    duvEx_6.contains ⟨.iri ":route-calculator", "dcterms:identifier",
      .lit "http://dx.doi.org/10.0902/1975.16" "xsd:anyURI" ""⟩ = true ∧
    duvEx_1.contains ⟨.iri ":stops-2015-05-05", "dcterms:identifier",
      .lit "http://dx.doi.org/10.0902/1975.16" "xsd:anyURI" ""⟩ = true := by
  decide +kernel

/-! ## 6.1: the reference template -/

/-- Names of agents (PARAMETER: the examples do not give them). -/
abbrev Names := Term → String

def lit1 (g : Graph) (s : Term) (p : IRI) : String :=
  match g.objs s p with
  | .lit l _ _ :: _ => l
  | _ => ""

/-- 6.1: "dct:creator + . + dct:title + pav:version + . + dct:publisher + [. + duv:hasDistributor
    + ] . + dct:identifier", with the punctuation of the worked reference ("version", the year
    of `dct:created` after the publisher, the roles in brackets, the identifier as `doi:`). -/
def reference (names : Names) (g : Graph) (d : Term) : String :=
  let one := fun p => match g.objs d p with
    | x :: _ => names x
    | [] => ""
  let year := String.ofList ((lit1 g d "dcterms:created").toList.take 4)
  let ident := lit1 g d "dcterms:identifier"
  let doi := if ident.startsWith "http://dx.doi.org/" then "doi:" ++ String.ofList (ident.toList.drop 18) else ident
  one "dcterms:creator" ++ ". " ++ lit1 g d "dcterms:title" ++ ". " ++ lit1 g d "pav:version" ++
    " version. " ++ one "dcterms:publisher" ++ ", " ++ year ++
    (if g.objs d "duv:hasDistributor" == g.objs d "dcterms:publisher" then " [publisher,distributor]" else "") ++
    ". " ++ doi

def exampleNames : Names := fun x =>
  if x == .iri ":bus-association-mycity" then "MyCity Bus Association"
  else if x == .iri ":transport-agency-mycity" then "Transport Agency" else ""

/-- 6.1: with the names of the agents supplied, Example 1 yields the printed reference
    "MyCity Bus Association. Bus stops of MyCity. 1.0 version. Transport Agency, 2015
    [publisher,distributor]. doi:10.0902/1975.16" (the same string as the
    `dct:bibliographicCitation` of Examples 2 and 3). -/
theorem reference_example1 :
    reference exampleNames duvEx_1 (.iri ":stops-2015-05-05") =
      "MyCity Bus Association. Bus stops of MyCity. 1.0 version. Transport Agency, 2015 [publisher,distributor]. doi:10.0902/1975.16" ∧
    duvEx_2.contains ⟨.iri ":reference-to-stops-dataset", "dcterms:bibliographicCitation",
      .lit "MyCity Bus Association. Bus stops of MyCity. 1.0 version. Transport Agency, 2015 [publisher,distributor]. doi:10.0902/1975.16" "xsd:string" ""⟩ = true := by
  decide +kernel

/-- The usage model of 6.2: the citation of the dataset is in the graph of the dataset (the
    reference resource `biro:references` the dataset, and the dataset `biro:isReferencedBy` the
    work that contains it). -/
theorem ex2_reference_links :
    duvEx_2.contains ⟨.iri ":reference-to-stops-dataset", "biro:references", .iri ":stops-2015-05-05"⟩ = true ∧
    duvEx_2.contains ⟨.iri ":memo-a-expression", "frbr:part", .iri ":reference-to-stops-dataset"⟩ = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.VoidDqv.Duv
