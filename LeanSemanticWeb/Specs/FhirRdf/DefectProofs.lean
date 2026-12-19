import LeanSemanticWeb.Specs.FhirRdf.Examples
/-!
  Defect statements for FHIR RDF (batch d13): FHIR-RDF-O1, FHIR-RDF-O3.
-/

namespace LeanSemanticWeb.Specs.FhirRdf.DefectProofs

open LeanSemanticWeb.Specs.FhirRdf
open LeanSemanticWeb.Specs.FhirRdf.Examples

/-- An Observation with a choice element `effective[x]` holding a dateTime (own example data). -/
def obsEffective : Elem :=
  res "Observation" [chc "effective" (prim .dateTime "2020-01-01T10:00:00+01:00")]

/-- FHIR-RDF-O1, 2.1.6.6.1 template vs 2.1.6.6.3.4: the template writes the choice element as
`fhir:effectiveDateTime [ fhir:v "<dateTime>" ]`, but serialising an `effective[x]` choice element
following 2.1.6.6.3.4 gives the predicate `fhir:effective` (object typed explicitly) and no triple
with the template's predicate `fhir:effectiveDateTime`.  Depends on the own example element
`obsEffective`. -/
theorem fhir_rdf_o1_template_choice_predicate :
    ((serialize exEnv (.persistent obs123Iri) obsEffective).any
        (fun t => t.p == fhir "effective")) = true ∧
    ((serialize exEnv (.persistent obs123Iri) obsEffective).any
        (fun t => t.p == fhir "effectiveDateTime")) = false := by
  decide +kernel

/-- Own helper: the exponent part exactly as printed, `([eE][+-]?[0-9]{1,9}})?`, i.e. with the
literal `}` after the digits. -/
def expOkPrinted : List Char → Bool
  | [] => true
  | e :: rest =>
    (e == 'e' || e == 'E') &&
      (let r := match rest with
         | '+' :: x => x
         | '-' :: x => x
         | x => x
       let d := spanDigits r
       1 ≤ d.1.length && d.1.length ≤ 9 && d.2 == ['}'])

/-- Own helper: the printed decimal regex, `isDecimalLex` with the exponent as printed. -/
def isDecimalPrinted (l : List Char) : Bool :=
  let l1 := match l with
    | '-' :: x => x
    | x => x
  let ip := spanDigits l1
  let intOk := ip.1 == ['0'] || (1 ≤ ip.1.length && ip.1.length ≤ 18 && ip.1.head? != some '0')
  intOk &&
    (match ip.2 with
     | '.' :: rest =>
       let fp := spanDigits rest
       1 ≤ fp.1.length && fp.1.length ≤ 17 && expOkPrinted fp.2
     | rest => expOkPrinted rest)

/-- FHIR-RDF-O3, Datatypes 2.1.28.0.1, decimal: with the regex as printed (doubled `}`), "1e5" does
not match and "1e5}" does; the translation (`isDecimalLex`, the evident intent) has it the other
way round; forms without an exponent agree.  Depends on the own helpers `expOkPrinted` and
`isDecimalPrinted`, which copy `isDecimalLex` and change only the exponent. -/
theorem fhir_rdf_o3_decimal_regex :
    isDecimalPrinted "1e5".toList = false ∧ isDecimalPrinted "1e5}".toList = true ∧
    isDecimalLex "1e5".toList = true ∧ isDecimalLex "1e5}".toList = false ∧
    isDecimalPrinted "185".toList = true ∧ isDecimalLex "185".toList = true := by
  decide +kernel

end LeanSemanticWeb.Specs.FhirRdf.DefectProofs
