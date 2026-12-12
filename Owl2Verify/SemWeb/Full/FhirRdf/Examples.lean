import Owl2Verify.SemWeb.Full.FhirRdf.Serialize
/-!
  Owl2Verify.SemWeb.Full.FhirRdf.Examples

  FHIR RDF (HL7 FHIR R5, 2.1.6.6), part 4 of 4: the page's worked examples and the Datatypes
  page's examples, checked against the model.

  Expected graphs are transcribed by hand from the Turtle of the page (Turtle parsing is not
  modelled).  Blank nodes are numbered in the order their `[` or `(` opens in the Turtle text,
  a list cell before its item; graphs are compared as sets (`sameGraph`).  Prefixes the page
  uses without declaring (`loinc:`, `sct:`) are read as stated in 2.1.6.6.3.10 and in the
  Appendix 1 table.
-/

namespace Owl2Verify.SemWeb.Full.FhirRdf.Examples

open Owl2Verify.SemWeb.Full.FhirRdf

/-! ## Builders -/

def prim (p : PrimType) (v : String) : Elem := .mk (.primitive p) (some v) .nil
def cx (n : String) (fs : List (String × Bool × Val)) : Elem := .mk (.complex n) none (Fields.ofList fs)
def res (n : String) (fs : List (String × Bool × Val)) : Elem := .mk (.resource n) none (Fields.ofList fs)
def one (n : String) (e : Elem) : String × Bool × Val := (n, false, .one e)
def chc (n : String) (e : Elem) : String × Bool × Val := (n, true, .one e)
def many (n : String) (es : List Elem) : String × Bool × Val := (n, false, .many (Elems.ofList es))

def tr (s : Term) (p : String) (o : Term) : Triple := ⟨s, p, o⟩
def b (n : Nat) : Term := .bnode n
def I (s : String) : Term := .iri s
def plain (s : String) : Term := .lit s none
def typed (s : String) (t : XsdType) : Term := .lit s (some t.iri)
/-- `s fhir:p [ fhir:v o ]` with the inner node `n`. -/
def pv (s : Term) (p : String) (n : Nat) (o : Term) : List Triple :=
  [tr s (fhir p) (b n), tr (b n) fhirV o]

/-- An approximate `scheme ":"` test, standing in for RFC 3987 in the examples only. -/
def approxIri (s : String) : Bool := hasScheme s && !s.toList.any isWs

/-- Registry of IRI stems used in the examples.  "http://loinc.org" maps to the stem the
    2.1.6.6.2 example uses (`<http://loinc.org/rdf#29463-7>`); see `appendixStems` for the
    Appendix 1 table. -/
def exStems (s : String) : List String :=
  if s == "http://loinc.org" then ["http://loinc.org/rdf#"] else []

/-- The environment of the 2.1.6.6.2 example: ShEx datatypes, concept types on. -/
def exEnv : Env where
  policy := shexPolicy
  resolveRef := fun r => some ("http://example.org/fhir/" ++ r)
  stems := exStems
  isAbsoluteIri := approxIri
  isIri := approxIri
  addLinks := true
  addConcepts := true

/-- The FHIR definitions needed by the examples (an excerpt of the R5 StructureDefinitions). -/
def exField : Kind → String → Option FieldSpec
  | .resource _, "id" => some (.fixed (.primitive .id) false)
  | _, "id" => some (.fixed (.primitive .string) false)
  | _, "extension" => some (.fixed (.complex "Extension") true)
  | _, "modifierExtension" => some (.fixed (.complex "Extension") true)
  | .resource _, "status" => some (.fixed (.primitive .code) false)
  | .resource _, "code" => some (.fixed (.complex "CodeableConcept") false)
  | .resource _, "value" => some (.choice false)
  | .resource _, "effective" => some (.choice false)
  | .resource _, "subject" => some (.fixed (.complex "Reference") false)
  | .resource _, "contained" => some (.inline true)
  | .resource _, "text" => some (.fixed (.complex "Narrative") false)
  | .resource _, "birthDate" => some (.fixed (.primitive .date) false)
  | .complex "CodeableConcept", "coding" => some (.fixed (.complex "Coding") true)
  | .complex "CodeableConcept", "text" => some (.fixed (.primitive .string) false)
  | .complex "Coding", "system" => some (.fixed (.primitive .uri) false)
  | .complex "Coding", "version" => some (.fixed (.primitive .string) false)
  | .complex "Coding", "code" => some (.fixed (.primitive .code) false)
  | .complex "Coding", "display" => some (.fixed (.primitive .string) false)
  | .complex "Quantity", "value" => some (.fixed (.primitive .decimal) false)
  | .complex "Quantity", "unit" => some (.fixed (.primitive .string) false)
  | .complex "Quantity", "system" => some (.fixed (.primitive .uri) false)
  | .complex "Quantity", "code" => some (.fixed (.primitive .code) false)
  | .complex "Reference", "reference" => some (.fixed (.primitive .string) false)
  | .complex "Reference", "display" => some (.fixed (.primitive .string) false)
  | .complex "Extension", "url" => some (.fixed (.primitive .uri) false)
  | .complex "Extension", "value" => some (.choice false)
  | .complex "Narrative", "status" => some (.fixed (.primitive .code) false)
  | .complex "Narrative", "div" => some (.fixed .xhtml false)
  | .complex "Timing", "event" => some (.fixed (.primitive .dateTime) true)
  | _, _ => none

def exSchema : Schema where
  field := exField
  isResource := fun n =>
    ["Observation", "Patient", "Medication", "MedicationRequest", "Bundle"].contains n

/-! ## 2.1.6.6.2 FHIR RDF Example (the Observation `Obs123`) -/

def obs123Iri : String := "http://example.org/fhir/Observation/Obs123"
def loincSys : Elem := prim .uri "http://loinc.org"

/-- The Observation of 2.1.6.6.2 as FHIR content. -/
def obs123 : Elem :=
  res "Observation"
    [one "id" (prim .id "Obs123"),
     one "status" (prim .code "final"),
     one "code" (cx "CodeableConcept"
       [many "coding"
         [cx "Coding" [one "system" loincSys, one "code" (prim .code "29463-7")],
          cx "Coding" [one "system" loincSys, one "code" (prim .code "3141-9"),
                       one "display" (prim .string "Body weight Measured")]]]),
     chc "value" (cx "Quantity"
       [one "value" (prim .decimal "185"), one "unit" (prim .string "lbs"),
        one "system" (prim .uri "http://unitsofmeasure.org"),
        one "code" (prim .code "[lb_av]")])]

/-- The Turtle of 2.1.6.6.2 (without the ontology header), transcribed. -/
def obs123Expected : Graph :=
  let R := I obs123Iri
  [tr R rdfType (I (fhir "Observation")), tr R fhirNodeRole (I fhirTreeRoot)] ++
  pv R "id" 0 (plain "Obs123") ++
  pv R "status" 1 (plain "final") ++
  [tr R (fhir "code") (b 2), tr (b 2) (fhir "coding") (b 3),
   tr (b 3) rdfFirst (b 4),
   tr (b 4) rdfType (I "http://loinc.org/rdf#29463-7")] ++
  pv (b 4) "system" 5 (typed "http://loinc.org" .anyURI) ++
  pv (b 4) "code" 6 (plain "29463-7") ++
  [tr (b 3) rdfRest (b 7), tr (b 7) rdfFirst (b 8),
   tr (b 8) rdfType (I "http://loinc.org/rdf#3141-9")] ++
  pv (b 8) "system" 9 (typed "http://loinc.org" .anyURI) ++
  pv (b 8) "code" 10 (plain "3141-9") ++
  pv (b 8) "display" 11 (plain "Body weight Measured") ++
  [tr (b 7) rdfRest (I rdfNil),
   tr R (fhir "value") (b 12), tr (b 12) rdfType (I (fhir "Quantity"))] ++
  pv (b 12) "value" 13 (typed "185" .decimal) ++
  pv (b 12) "unit" 14 (plain "lbs") ++
  pv (b 12) "system" 15 (typed "http://unitsofmeasure.org" .anyURI) ++
  pv (b 12) "code" 16 (plain "[lb_av]")

/-- 2.1.6.6.2: the serializer produces exactly the example's graph. -/
theorem obs123_serialize :
    sameGraph (serialize exEnv (.persistent obs123Iri) obs123) obs123Expected = true := by
  decide +kernel

/-- 2.1.6.6.2: the example is well formed FHIR content. -/
theorem obs123_wf : obs123.wf = true := by decide +kernel

/-- 2.1.6.6.5 "Resources are losslessly round-trippable": reading the graph back gives the
    same content. -/
theorem obs123_roundtrip :
    decode exSchema (serialize exEnv (.persistent obs123Iri) obs123) = some obs123 := by
  decide +kernel

/-- 2.1.6.6.2 the ontology header `<...Obs123.ttl> an owl:Ontology; owl:imports fhir:fhir.ttl;
    owl:versionIRI <...Obs123.ttl>` (reading "an" as "a", Observation 2). -/
theorem obs123_header :
    ontologyHeader "http://example.org/fhir/Observation/Obs123.ttl" =
      [tr (I "http://example.org/fhir/Observation/Obs123.ttl") rdfType (I owlOntology),
       tr (I "http://example.org/fhir/Observation/Obs123.ttl") owlImports
         (I "http://hl7.org/fhir/fhir.ttl"),
       tr (I "http://example.org/fhir/Observation/Obs123.ttl") owlVersionIRI
         (I "http://example.org/fhir/Observation/Obs123.ttl")] := by decide

/-- 2.1.6.6.3.3: `<.../Obs123> fhir:status [ fhir:v "final" ]` is part of the graph. -/
theorem obs123_status :
    (serialize exEnv (.persistent obs123Iri) obs123).contains
        (tr (I obs123Iri) (fhir "status") (b 1)) = true ∧
      (serialize exEnv (.persistent obs123Iri) obs123).contains
        (tr (b 1) fhirV (plain "final")) = true := by decide +kernel

/-- The same content under the literal reading of 2.1.6.6.3.6 (`listPolicy`) does not give the
    example's graph: `"http://loinc.org"^^xsd:anyURI` uses a type the list does not name
    (Observation 5). -/
theorem obs123_listPolicy_differs :
    sameGraph (serialize { exEnv with policy := listPolicy } (.persistent obs123Iri) obs123)
      obs123Expected = false := by decide +kernel

/-- 2.1.6.6.3.1 "Resources with no persistent identity ... have the identity of the root
    document": the focal resource is the document IRI. -/
theorem obs123_document_identity :
    focal (serialize exEnv (.document "http://example.org/doc.ttl") obs123) =
      some (I "http://example.org/doc.ttl") := focal_serialize _ _ _

/-- 2.1.6.6.3.1 "If there is more than one node labeled as a 'treeRoot' ..., it cannot be
    determined how to parse them": two resources in one graph have no focal resource. -/
theorem two_roots_no_focal :
    focal (serialize exEnv (.persistent obs123Iri) obs123 ++
      serialize exEnv (.persistent "http://example.org/fhir/Observation/Obs124") obs123) = none := by
  decide +kernel

/-! ## 2.1.6.6.3.6 Primitive elements and the Datatypes page -/

/-- "the lexical value "185" is given the datatype xsd:decimal"; "any value with an 'e' or 'E'
    in it is a double". -/
theorem decimal_examples :
    decimalXsd "185" = .decimal ∧ decimalXsd "1.85E2" = .double ∧ decimalXsd "0.010" = .decimal := by
  decide

/-- Date and dateTime: datatype chosen by inspecting the value (examples of 2.1.28.0.1). -/
theorem date_examples :
    dateXsd "2018" = some .gYear ∧ dateXsd "1973-06" = some .gYearMonth ∧
    dateXsd "1905-08-23" = some .date ∧ dateXsd "2015-02-07T13:28:17-05:00" = some .dateTime ∧
    dateXsd "2017-01-01T00:00:00.000Z" = some .dateTime := by decide

/-- Lexical examples of the Datatypes page (2.1.28.0.1). -/
theorem lexical_examples :
    lexValid .date "2018" ∧ lexValid .date "1973-06" ∧ lexValid .date "1905-08-23" ∧
    lexValid .dateTime "2015-02-07T13:28:17-05:00" ∧ lexValid .dateTime "2017-01-01T00:00:00.000Z" ∧
    lexValid .instant "2015-02-07T13:28:17.239+02:00" ∧ lexValid .instant "2017-01-01T00:00:00Z" ∧
    lexValid .oid "urn:oid:1.2.3.4.5" ∧
    lexValid .uuid "urn:uuid:c757873d-ec9a-4326-a141-556f43239520" ∧
    lexValid .uuid "urn:uuid:53fefa32-fcbb-4ff8-8a92-55ee120877b7" ∧
    lexValid .id "1234" ∧ lexValid .decimal "185" ∧ lexValid .decimal "0.010" ∧
    lexValid .integer "2" ∧ lexValid .boolean "true" ∧ lexValid .code "final" ∧
    lexValid .code "[lb_av]" ∧ lexValid .time "13:28:17" ∧ lexValid .base64Binary "SGVsbG8=" = true := by
  decide

/-- Values the Datatypes page excludes: a date with a time-zone offset ("There SHALL be no
    timezone offset"), an invalid date, "24:00", the XSD booleans 0/1, leading zeros, a
    dateTime with hours but no offset, a code with outer or double spaces, an integer out of
    range, an instant without seconds. -/
theorem lexical_rejections :
    lexValid .date "2018-01-01Z" = false ∧ lexValid .date "1900-02-29" = false ∧
    lexValid .date "2000-02-29" = true ∧ lexValid .time "24:00:00" = false ∧
    lexValid .boolean "1" = false ∧ lexValid .integer "007" = false ∧
    lexValid .dateTime "2015-02-07T13:28:17" = false ∧ lexValid .code " a" = false ∧
    lexValid .code "a  b" = false ∧ lexValid .integer "2147483648" = false ∧
    lexValid .instant "2015-02-07T13:28Z" = false ∧ lexValid .positiveInt "0" = false ∧
    lexValid .unsignedInt "0" = true := by
  decide

/-- 2.1.6.6.1 "Nodes are never empty": an element without a value and without children is not
    well formed; 2.1.6.6.3.6 "The fhir:v property can never be empty". -/
theorem empty_nodes_rejected :
    (Elem.mk (.primitive .string) none .nil).wf = false ∧ (prim .string "").wf = false ∧
    (cx "Quantity" []).wf = false := by decide

/-- Datatypes 2.1.28.0.1.1 "Primitive types other than string SHALL NOT have leading or trailing
    whitespace" (strings may). -/
theorem outer_ws : (prim .code "final ").wf = false ∧ (prim .string " x ").wf = true := by decide

/-! ## 2.1.6.6.3.7 Representing References -/

/-- `fhir:subject[Reference] [ fhir:reference [ fhir:v "Patient/example" ]; fhir:display [ fhir:v
    "Example Patient" ] ]` in an Observation. -/
def obsRef : Elem :=
  res "Observation"
    [one "status" (prim .code "final"),
     one "subject" (cx "Reference"
       [one "reference" (prim .string "Patient/example"),
        one "display" (prim .string "Example Patient")])]

/-- With `fhir:link` (second example of 2.1.6.6.3.7).  The page writes the predicate
    `fhir:subjectReference`; in R5 the predicate is the element name `fhir:subject`
    (2.1.6.6.3.4; Observation 4). -/
def obsRefExpected : Graph :=
  let R := I obs123Iri
  [tr R rdfType (I (fhir "Observation")), tr R fhirNodeRole (I fhirTreeRoot)] ++
  pv R "status" 0 (plain "final") ++
  [tr R (fhir "subject") (b 1), tr (b 1) fhirLink (I "http://example.org/fhir/Patient/example")] ++
  pv (b 1) "reference" 2 (plain "Patient/example") ++
  pv (b 1) "display" 3 (plain "Example Patient")

theorem obsRef_serialize :
    sameGraph (serialize exEnv (.persistent obs123Iri) obsRef) obsRefExpected = true := by
  decide +kernel

/-- Without `fhir:link` (first example): the same graph minus the link triple. -/
theorem obsRef_nolink :
    sameGraph (serialize { exEnv with addLinks := false } (.persistent obs123Iri) obsRef)
      (obsRefExpected.filter (fun t => t.p != fhirLink)) = true := by decide +kernel

/-- The link is derived data: the round trip holds with or without it. -/
theorem obsRef_roundtrip :
    decode exSchema (serialize exEnv (.persistent obs123Iri) obsRef) = some obsRef ∧
    decode exSchema (serialize { exEnv with addLinks := false } (.persistent obs123Iri) obsRef) =
      some obsRef := by decide +kernel

/-! ## 2.1.6.6.3.8 Inline (contained) resources -/

/-- `fhir:contained ([ a fhir:Medication; ... ])` (an `id` stands for "triples for the
    Medication", since nodes are never empty). -/
def medReq : Elem :=
  res "MedicationRequest" [many "contained" [res "Medication" [one "id" (prim .id "med1")]]]

def medReqExpected : Graph :=
  let R := I "http://example.org/fhir/MedicationRequest/MR1"
  [tr R rdfType (I (fhir "MedicationRequest")), tr R fhirNodeRole (I fhirTreeRoot),
   tr R (fhir "contained") (b 0), tr (b 0) rdfFirst (b 1), tr (b 0) rdfRest (I rdfNil),
   tr (b 1) rdfType (I (fhir "Medication"))] ++
  pv (b 1) "id" 2 (plain "med1")

theorem medReq_serialize :
    sameGraph (serialize exEnv (.persistent "http://example.org/fhir/MedicationRequest/MR1") medReq)
      medReqExpected = true := by decide +kernel

theorem medReq_roundtrip :
    decode exSchema (serialize exEnv (.persistent "http://example.org/fhir/MedicationRequest/MR1")
      medReq) = some medReq := by decide +kernel

/-! ## 2.1.6.6.3.9 Representing Concepts -/

/-- Stems for the 2.1.6.6.3.9 example: `loinc:` as in 2.1.6.6.3.10 ("the IRI stem
    http://loinc.org/rdf/"), `sct:` as in the Appendix 1 table ("http://snomed.info/id/"). -/
def conceptStems (s : String) : List String :=
  if s == "http://loinc.org" then ["http://loinc.org/rdf/"]
  else if s == "http://snomed.info/sct" then ["http://snomed.info/id/"] else []

/-- The page's 2.1.6.6.3.9 examples write `fhir:system [ fhir:v "http://loinc.org" ]` without
    `^^xsd:anyURI`, which is what the literal reading of 2.1.6.6.3.6 gives (`listPolicy`). -/
def conceptEnv : Env := { exEnv with policy := listPolicy, stems := conceptStems }

def weightCode : Elem :=
  cx "CodeableConcept"
    [many "coding"
      [cx "Coding" [one "system" (prim .uri "http://loinc.org"), one "code" (prim .code "29463-7"),
                    one "display" (prim .string "Body Weight")],
       cx "Coding" [one "system" (prim .uri "http://snomed.info/sct"),
                    one "code" (prim .code "27113001"), one "display" (prim .string "Body weight")]]]

def weightObs : Elem := res "Observation" [one "code" weightCode]

/-- The second example of 2.1.6.6.3.9 (with `a loinc:29463-7` and `a sct:27113001`). -/
def weightExpected : Graph :=
  let R := I obs123Iri
  [tr R rdfType (I (fhir "Observation")), tr R fhirNodeRole (I fhirTreeRoot),
   tr R (fhir "code") (b 0), tr (b 0) (fhir "coding") (b 1), tr (b 1) rdfFirst (b 2),
   tr (b 2) rdfType (I "http://loinc.org/rdf/29463-7")] ++
  pv (b 2) "system" 3 (plain "http://loinc.org") ++
  pv (b 2) "code" 4 (plain "29463-7") ++
  pv (b 2) "display" 5 (plain "Body Weight") ++
  [tr (b 1) rdfRest (b 6), tr (b 6) rdfFirst (b 7),
   tr (b 7) rdfType (I "http://snomed.info/id/27113001")] ++
  pv (b 7) "system" 8 (plain "http://snomed.info/sct") ++
  pv (b 7) "code" 9 (plain "27113001") ++
  pv (b 7) "display" 10 (plain "Body weight") ++
  [tr (b 6) rdfRest (I rdfNil)]

theorem weight_serialize :
    sameGraph (serialize conceptEnv (.persistent obs123Iri) weightObs) weightExpected = true := by
  decide +kernel

/-- The first example of 2.1.6.6.3.9 (no concept types): the same graph minus the concept
    `rdf:type` triples. -/
theorem weight_noConcepts :
    sameGraph (serialize { conceptEnv with addConcepts := false } (.persistent obs123Iri) weightObs)
      (weightExpected.filter (fun t => !(t.p == rdfType && t.s != I obs123Iri))) = true := by
  decide +kernel

theorem weight_roundtrip :
    decode exSchema (serialize conceptEnv (.persistent obs123Iri) weightObs) = some weightObs := by
  decide +kernel

/-! ## 2.1.6.6.3.11 Non-modifier extensions -/

/-- `fhir:birthDate [ fhir:v "1970-03-30"^^xsd:date ; fhir:extension ( [ fhir:url [ fhir:v
    "http://example.org/fhir/StructureDefinition/text"^^xsd:anyURI ] ; fhir:value [ a fhir:string ;
    fhir:v "Easter 1970" ] ] ) ]`. -/
def patient : Elem :=
  res "Patient"
    [one "birthDate" (.mk (.primitive .date) (some "1970-03-30") (Fields.ofList
      [many "extension"
        [cx "Extension" [one "url" (prim .uri "http://example.org/fhir/StructureDefinition/text"),
                         chc "value" (prim .string "Easter 1970")]]]))]

def patientExpected : Graph :=
  let R := I "http://example.org/fhir/Patient/p1"
  [tr R rdfType (I (fhir "Patient")), tr R fhirNodeRole (I fhirTreeRoot),
   tr R (fhir "birthDate") (b 0), tr (b 0) fhirV (typed "1970-03-30" .date),
   tr (b 0) (fhir "extension") (b 1), tr (b 1) rdfFirst (b 2), tr (b 1) rdfRest (I rdfNil)] ++
  pv (b 2) "url" 3 (typed "http://example.org/fhir/StructureDefinition/text" .anyURI) ++
  [tr (b 2) (fhir "value") (b 4), tr (b 4) rdfType (I (fhir "string")),
   tr (b 4) fhirV (plain "Easter 1970")]

theorem patient_serialize :
    sameGraph (serialize exEnv (.persistent "http://example.org/fhir/Patient/p1") patient)
      patientExpected = true := by decide +kernel

theorem patient_roundtrip :
    decode exSchema (serialize exEnv (.persistent "http://example.org/fhir/Patient/p1") patient) =
      some patient := by decide +kernel

/-- The first example of 2.1.6.6.3.11 cannot be read as Turtle (Observation 11); its evident
    content: an extension whose value is a CodeableConcept.  As a choice element the value node
    gets `a fhir:CodeableConcept`, which the page's example omits. -/
def bodyPosition : Elem :=
  res "Observation"
    [many "extension"
      [cx "Extension"
        [one "url" (prim .uri "http://example.org/fhir/StructureDefinition/observation-bodyPosition"),
         chc "value" (cx "CodeableConcept" [many "coding"
           [cx "Coding" [one "system" (prim .uri "http://snomed.info/sct"),
                         one "code" (prim .code "33586001"),
                         one "display" (prim .string "Sitting position (finding)")]]])]]]

theorem bodyPosition_typed :
    (serialize conceptEnv (.persistent obs123Iri) bodyPosition).contains
      (tr (b 3) rdfType (I (fhir "CodeableConcept"))) = true ∧
    (serialize conceptEnv (.persistent obs123Iri) bodyPosition).contains
      (tr (b 5) rdfType (I "http://snomed.info/id/33586001")) = true ∧
    decode exSchema (serialize conceptEnv (.persistent obs123Iri) bodyPosition) =
      some bodyPosition := by decide +kernel

/-! ## 2.1.6.6.3.12 Modifier extensions -/

def antiPrescription : Elem :=
  cx "Extension" [one "url" (prim .uri "http://example.org/fhir/StructureDefinition/anti-prescription"),
                  chc "value" (prim .boolean "true")]

/-- `<.../MR321> a fhir:_MedicationRequest; ... fhir:modifierExtension ( [ fhir:url [...] ;
    fhir:value [ a fhir:boolean ; fhir:v true ] ] )`. -/
def mr321 : Elem := res "MedicationRequest" [many "modifierExtension" [antiPrescription]]

def mr321Iri : String := "http://example.org/fhir/MedicationRequest/MR321"

theorem mr321_class :
    (serialize exEnv (.persistent mr321Iri) mr321).contains
        (tr (I mr321Iri) rdfType (I (fhir "_MedicationRequest"))) = true ∧
    (serialize exEnv (.persistent mr321Iri) mr321).contains
        (tr (b 3) fhirV (typed "true" .boolean)) = true ∧
    (serialize exEnv (.persistent mr321Iri) mr321).contains
        (tr (b 3) rdfType (I (fhir "boolean"))) = true ∧
    decode exSchema (serialize exEnv (.persistent mr321Iri) mr321) = some mr321 := by
  decide +kernel

/-- `fhir:MedicationRequest fhir:modifierExtensionClass fhir:_MedicationRequest .` and
    `fhir:value fhir:modifierExtensionProperty fhir:_value .` -/
theorem modifier_ontology :
    modifierOntology ["MedicationRequest"] ["value"] =
      [tr (I "http://hl7.org/fhir/MedicationRequest") (fhir "modifierExtensionClass")
          (I "http://hl7.org/fhir/_MedicationRequest"),
       tr (I "http://hl7.org/fhir/value") (fhir "modifierExtensionProperty")
          (I "http://hl7.org/fhir/_value")] := by decide

def antiObservation : Elem :=
  cx "Extension" [one "url" (prim .uri "http://example.org/fhir/StructureDefinition/anti-observation"),
                  chc "value" (prim .boolean "true")]

/-- The page's `fhir:_value [ a fhir:Quantity; ... fhir:modifierExtension (...) ]`. -/
def modQuantityObs : Elem :=
  res "Observation"
    [chc "value" (cx "Quantity"
      [one "value" (prim .decimal "185"), one "unit" (prim .string "lbs"),
       many "modifierExtension" [antiObservation]])]

/-- Observation 12: Quantity is neither a BackboneElement nor a BackboneType (Datatypes: only
    Timing, Dosage and ElementDefinition may include modifier extensions), so the content is not
    well formed and the rule as written gives `fhir:value`, not the example's `fhir:_value`. -/
theorem modQuantity :
    modQuantityObs.wf = false ∧
    (serialize exEnv (.persistent obs123Iri) modQuantityObs).contains
      (tr (I obs123Iri) (fhir "value") (b 0)) = true ∧
    (serialize exEnv (.persistent obs123Iri) modQuantityObs).contains
      (tr (I obs123Iri) (fhir "_value") (b 0)) = false := by decide +kernel

/-- With a BackboneType (Timing) the predicate is prefixed: `fhir:_effective`. -/
def modTimingObs : Elem :=
  res "Observation"
    [chc "effective" (cx "Timing"
      [many "event" [prim .dateTime "2015-02-07T13:28:17-05:00"],
       many "modifierExtension" [antiObservation]])]

theorem modTiming :
    modTimingObs.wf = true ∧
    (serialize exEnv (.persistent obs123Iri) modTimingObs).contains
      (tr (I obs123Iri) (fhir "_effective") (b 0)) = true ∧
    decode exSchema (serialize exEnv (.persistent obs123Iri) modTimingObs) = some modTimingObs := by
  decide +kernel

/-! ## Appendix 1 (2.1.6.6.7): Concept IRIs -/

/-- The IRI stems of the Appendix 1 table, plus a system using the special stem. -/
def appendixStems (s : String) : List String :=
  if s == "http://hl7.org/fhir/sid/icd-10" then ["http://purl.bioontology.org/ontology/ICD10/"]
  else if s == "http://snomed.info/sct" then ["http://snomed.info/id/"]
  else if s == "https://www.nlm.nih.gov/mesh" then ["https://id.nlm.nih.gov/mesh/"]
  else if s == "http://loinc.org" then ["https://loinc.org/rdf/"]
  else if s == "http://example.org/" then ["http://example.org/"]
  else if s == "http://example.org/iri-codes" then [rfc3987Stem]
  else []

def appendixEnv : Env := { exEnv with stems := appendixStems }

/-- Every row of the Appendix 1 table. -/
theorem appendix1_table :
    conceptIri appendixEnv "http://hl7.org/fhir/sid/icd-10" "G44.1" =
      .iri "http://purl.bioontology.org/ontology/ICD10/G44.1" ∧
    conceptIri appendixEnv "http://snomed.info/sct" "128045006" = .iri "http://snomed.info/id/128045006" ∧
    conceptIri appendixEnv "https://www.nlm.nih.gov/mesh" "D000305" =
      .iri "https://id.nlm.nih.gov/mesh/D000305" ∧
    conceptIri appendixEnv "http://loinc.org" "35217-9" = .iri "https://loinc.org/rdf/35217-9" ∧
    conceptIri appendixEnv "http://example.org/" "☺" = .iri "http://example.org/☺" ∧
    conceptIri appendixEnv "http://example.org/" "👋🏾" = .iri "http://example.org/👋🏾" := by
  decide

/-- The other branches: no stem (undefined), the special stem `urn:ietf:rfc:3987` (the code
    itself, which MUST be an absolute IRI), and percent-encoding of reserved characters. -/
theorem appendix1_branches :
    conceptIri appendixEnv "http://unknown.example/" "x" = .undefined ∧
    conceptIri appendixEnv "http://example.org/iri-codes" "http://purl.obolibrary.org/obo/HP_0000118" =
      .iri "http://purl.obolibrary.org/obo/HP_0000118" ∧
    conceptIri appendixEnv "http://example.org/iri-codes" "not an IRI" = .invalidCode ∧
    conceptIri appendixEnv "http://example.org/" "a b/c#d" = .iri "http://example.org/a%20b%2Fc%23d" ∧
    conceptIri appendixEnv "http://example.org/" "é" = .iri "http://example.org/é" := by
  decide

/-! ## Appendix 2 (2.1.6.6.8): IRI stems -/

/-- "Examples of valid IRI stems": each has a scheme and ends with a delimiter. -/
theorem appendix2_valid_stems :
    ["doi:10.1111/", "urn:loinc.org:", "http://loinc.org/rdf/", "http://purl.obolibrary.org/obo/HP_",
     "https://example.org/terminologies/?action=search&id=",
     "ftp://user@example.org:2222/loinc/"].all (fun s => hasScheme s && endsWithDelimiter s) = true := by
  decide

/-- Observation 10: two of those examples have no authority, against "MUST start with a
    "scheme:" string ... followed by an authority". -/
theorem appendix2_no_authority :
    hasSchemeAndAuthority "doi:10.1111/" = false ∧ hasSchemeAndAuthority "urn:loinc.org:" = false ∧
    hasSchemeAndAuthority "http://loinc.org/rdf/" = true := by decide

/-- "an IRI stem of "http://example.org" when concatenated with the code "39" will result in a
    concept IRI of "http://example.org39"". -/
theorem appendix2_no_delimiter :
    endsWithDelimiter "http://example.org" = false ∧
    conceptIriWithStem approxIri "http://example.org" "39" = .iri "http://example.org39" := by decide

/-- "if the IRI stem is `http://hospital.org`, a code of `.attacker.com` could be used to
    generate a concept IRI of `http://hospital.org.attacker.com`". -/
theorem appendix2_attack :
    conceptIriWithStem approxIri "http://hospital.org" ".attacker.com" =
      .iri "http://hospital.org.attacker.com" := by decide

/-- A registration following the recorded process (stem of the LOINC User Guide). -/
def loincCs : CodeSystemStemIdentifier :=
  ⟨rfc3987Stem, "http://terminology.hl7.org/CodeSystem/v2-0203", "IRISTEM", "http://loinc.org/rdf/",
   none, "LOINC User Guide S12.7.2"⟩
def loincNs : NamingSystemStemUniqueId :=
  ⟨"iri-stem", "http://loinc.org/rdf/", none, "LOINC User Guide S12.7.2", false, true⟩

theorem loinc_registration :
    stemRegistrationConsistent loincCs loincNs .official = true ∧
    stemRegistrationConsistent loincCs { loincNs with preferred := true } .official = false ∧
    (StemSource.community true false true).permitted = false := by decide

/-! ## 2.1.6.6.3.2 Case sensitivity -/

theorem case_examples :
    noCaseClash ["code", "status", "value", "v", "link", "nodeRole", "coding", "system"] = true ∧
    noCaseClash ["code", "Code"] = false := by decide

/-! ## Checks against `fhir.shex` and the Datatypes page (Observations 5, 7, 8) -/

/-- Observation 5: the literal reading of 2.1.6.6.3.6 types a FHIR integer as `xsd:integer`,
    while `fhir.shex` requires `xsd:int` and the Datatypes page says `xs:int`; for positiveInt
    the Datatypes page says `xs:positiveInteger` but `fhir.shex` requires `xsd:int`. -/
theorem integer_typing_conflict :
    listPolicy.dt .integer "2" = some .integer ∧ XsdType.integer ∉ shexDatatypes .integer ∧
    xmlRepresentation .integer = [.int] ∧
    xmlRepresentation .positiveInt = [.positiveInteger] ∧ shexDatatypes .positiveInt = [.int] ∧
    XsdType.anyURI ∉ rdfListedTypes ∧ XsdType.double ∉ rdfListedTypes := by decide

/-- Observation 8: "XHTML is represented as an escaped xsd:string" (via `fhir:v`), but
    `fhir.shex` declares `<xhtml> CLOSED { }`, which no node with a `fhir:v` triple satisfies. -/
def narrativeObs : Elem :=
  res "Observation"
    [one "text" (cx "Narrative"
      [one "status" (prim .code "generated"),
       one "div" (.mk .xhtml (some "<div xmlns=\"http://www.w3.org/1999/xhtml\">185 lbs</div>") .nil)])]

theorem xhtml_shape_conflict :
    narrativeObs.wf = true ∧
    (serialize exEnv (.persistent obs123Iri) narrativeObs).contains
      (tr (b 2) fhirV (plain "<div xmlns=\"http://www.w3.org/1999/xhtml\">185 lbs</div>")) = true ∧
    satisfiesClosed (serialize exEnv (.persistent obs123Iri) narrativeObs) (b 2) xhtmlShape = false ∧
    decode exSchema (serialize exEnv (.persistent obs123Iri) narrativeObs) = some narrativeObs := by
  decide +kernel

end Owl2Verify.SemWeb.Full.FhirRdf.Examples
