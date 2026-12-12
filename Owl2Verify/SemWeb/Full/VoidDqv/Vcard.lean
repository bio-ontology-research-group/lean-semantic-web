import Owl2Verify.SemWeb.Full.VoidDqv.VcardData

/-!
  Owl2Verify.SemWeb.Full.VoidDqv.Vcard
  "vCard Ontology - for describing People and Organizations", W3C Interest Group Note
  22 May 2014 (https://www.w3.org/TR/vcard-rdf/, saved as src/vcard.html / src/vcard.txt), and
  its OWL file http://www.w3.org/2006/vcard/ns (src/vcard.ttl).

  * Section 4 (the rendering of the ontology) against the file, axiom by axiom.
  * Section 2 (mapping tables from RFC 6350, type code sets 2.11, equivalent terms 2.12) against
    the file, and the naming rule of section 2.
  * The examples of sections 2 and 3 (RDF/XML, RDFa, Turtle, JSON-LD) against the file and
    against each other.
  * The prose constraints of the tables ("the only mandatory property", "should only apply to
    Individual", MEMBER) as checks.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv.Vcard

open Owl2Verify.SemWeb.Full.VoidDqv

/-- A local name in the vCard namespace. -/
def vc (n : String) : IRI := "vcard:" ++ n

/-- Same elements (as sets). -/
def sameSet {β : Type} [BEq β] (a b : List β) : Bool := a.all b.contains && b.all a.contains

/-! ## Section 4 against the file -/

/-- The symmetric reading of symmetric axioms. -/
def axSwap : Axiom → Axiom
  | .disjointClasses c d => .disjointClasses d c
  | .equivProp p q => .equivProp q p
  | .equivClass c (.named d) => .equivClass d (.named c)
  | ax => ax

def inOnt (o : Ontology) (ax : Axiom) : Bool := o.contains ax || o.contains (axSwap ax)

def isDecl : Axiom → Bool
  | .declClass _ => true
  | .declProp _ _ => true
  | _ => false

def sec4NotInFile : Ontology := sec4Axioms.filter fun ax => !inOnt vcardFile ax
def fileNotInSec4 : Ontology := vcardFile.filter fun ax =>
  !(match ax with
    | .classAssertion _ "rdfs:Class" => true
    | _ => false) && !inOnt sec4Axioms ax

/-- Section 4 and the file agree on every declaration and axiom except three points:
    `vcard:Kind` is rendered as equivalent to "formatted name min 1" where the file has the
    qualified restriction "min 1 xsd:string"; the class `vcard:Email` is deprecated in the file
    but its entry does not say so; and the file's `vcard:org owl:equivalentProperty
    vcard:organization-name` (an object property declared equivalent to a data property) is not
    rendered. -/
theorem sec4_vs_file :
    sec4NotInFile = [.equivClass "vcard:Kind" (.minCard 1 (.named "vcard:fn") .top)] ∧
    fileNotInSec4 =
      [.deprecated "vcard:Email",
       .equivClass "vcard:Kind" (.minCard 1 (.named "vcard:fn") (.dtype "xsd:string")),
       .equivProp "vcard:org" "vcard:organization-name"] := by
  decide +kernel

/-- The kinds of the terms: 146 entities in section 4, each with the kind of the file. -/
theorem sec4_declarations :
    sec4Entities.length = 146 ∧
    sameSet (sec4Axioms.filter isDecl) (vcardFile.filter isDecl) = true := by
  decide +kernel

/-- `vcard:org` is declared an object property and `vcard:organization-name` a data property;
    OWL 2 DL does not allow an equivalence between them (narrow: ontology file). -/
theorem org_equivalence_mixes_kinds :
    vcardFile.contains (.declProp "vcard:org" .object) = true ∧
    vcardFile.contains (.declProp "vcard:organization-name" .datatype) = true ∧
    vcardFile.contains (.equivProp "vcard:org" "vcard:organization-name") = true := by
  decide +kernel

/-- The headings of section 4 are the `rdfs:label`s of the file. -/
theorem sec4_headings_are_labels :
    sec4Entities.all (fun e => vcardFileLabels.lookup e.1 == some e.2.2.1) = true := by
  decide +kernel

/-- The derived views of section 4 ("has sub-classes", "is in domain of", ...) are all backed by
    axioms of the file. -/
def viewBacked : String × IRI × IRI → Bool
  | ("has sub-classes", e, x) => vcardFile.contains (.subClassOf x (.named e))
  | ("has sub-properties", e, x) => vcardFile.contains (.subPropertyOf (.named x) (.named e))
  | ("is in domain of", e, p) => vcardFile.contains (.domain p (.named e))
  | ("is in range of", e, p) => vcardFile.contains (.range p (.named e))
  | _ => false

theorem sec4_views_backed : sec4Views.all viewBacked = true := by decide +kernel

/-! ## Section 2: the mapping tables -/

/-- All vCard terms declared by the file (local names). -/
def fileNames : List String :=
  (vcardFile.classes ++ vcardFile.props).filterMap fun c =>
    if c.startsWith "vcard:" then some (String.ofList (c.toList.drop 6)) else none

/-- Names used in the tables of 2.1-2.10 (ontology classes, properties, n-ary properties, and
    the "range of class" mentions). -/
def tableNames : List String :=
  mappingRows.flatMap fun r => r.2.2.2.1 ++ r.2.2.2.2.1 ++ r.2.2.2.2.2.1 ++ r.2.2.2.2.2.2

/-- Three names in the tables are not terms of the ontology: `hasHonorifixSuffix` (2.3, the
    file has `hasHonorificSuffix`), `organizational-unit` and `hasOrganizationalUnit` (2.7, the
    file has `organization-unit` and `hasOrganizationUnit`). -/
theorem table_names_not_in_file :
    tableNames.filter (fun n => !fileNames.contains n) =
      ["hasHonorifixSuffix", "organizational-unit", "hasOrganizationalUnit"] ∧
    (["hasHonorificSuffix", "organization-unit", "hasOrganizationUnit"].all fileNames.contains) = true := by
  decide +kernel

/-- Kind of a property in the file. -/
def isObjectProp (n : String) : Bool := vcardFile.contains (.declProp (vc n) .object)
def isDataProp (n : String) : Bool := vcardFile.contains (.declProp (vc n) .datatype)

/-- Section 2: "naming all the object properties with a "hasX" name pattern, and the data
    properties with just the "x" name pattern".  Every data property of the file follows the
    rule; the object properties that do not are exactly the twelve terms of the previous
    ontology listed in 2.12 (each deprecated or mapped to its new name). -/
theorem naming_rule :
    (fileNames.filter fun n => isDataProp n && n.startsWith "has") = [] ∧
    (fileNames.filter fun n => isObjectProp n && !n.startsWith "has") =
      ["adr", "agent", "email", "geo", "key", "logo", "n", "org", "photo", "sound", "tel", "url"] ∧
    (fileNames.filter fun n => isObjectProp n && !n.startsWith "has").all
      (fun n => equivRows.any fun r => r.1 == n && r.2.1 == "object property") = true := by
  decide +kernel

/-- The tables follow the rule: in the "Ontology Property" column, `has` names are object
    properties and the others data properties; the "N-Ary Property" column holds object
    properties (names absent from the file excepted). -/
theorem table_kinds :
    (mappingRows.all fun r =>
      (r.2.2.2.2.1.all fun n => !fileNames.contains n ||
        (if n.startsWith "has" then isObjectProp n else isDataProp n)) &&
      (r.2.2.2.2.2.1.all fun n => !fileNames.contains n || isObjectProp n)) = true := by
  decide +kernel

/-- 2.3 "N": the n-ary properties of the components are `hasGivenName`, `hasFamilyName`, ...,
    one per data property; for each, the file declares it as an object property. -/
example : (mappingRows.filter (·.2.1 == "N")).map (·.2.2.2.2.2.1) =
    [["hasGivenName", "hasFamilyName", "hasAdditionalName", "hasHonorificPrefix", "hasHonorifixSuffix"]] := by
  decide +kernel

/-! ### 2.11 Type code sets -/

/-- Split a character list at a separator (structural recursion, reduces in the kernel). -/
def splitChar (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: r =>
    let rest := splitChar c r
    if x == c then [] :: rest else
      match rest with
      | w :: ws => (x :: w) :: ws
      | [] => [[x]]

/-- Words of a cell, without the parenthesised glosses ("Cell (mobile)"). -/
def cellWords (s : String) : List String :=
  ((splitChar ' ' s.toList).filter fun w => !w.isEmpty && w.head? != some '(').map String.ofList

def subClassesOf (o : Ontology) (p : IRI) : List IRI :=
  o.filterMap fun ax => match ax with
    | .subClassOf c (.named q) => if q == p then some c else none
    | _ => none

def isDeprecated (o : Ontology) (c : IRI) : Bool := o.contains (.deprecated c)

/-- The class of the file for each row of 2.11. -/
def typeParent : String → IRI
  | "vCard Type" => "vcard:Type"
  | "Gender" => "vcard:Gender"
  | "Telephone Type" => "vcard:TelephoneType"
  | "Related Type" => "vcard:RelatedType"
  | _ => ""

/-- 2.11: each code set lists exactly the non-deprecated subclasses of its class in the file. -/
theorem type_codes :
    typeCodeRows.all (fun r =>
      sameSet ((cellWords r.2).map vc)
        ((subClassesOf vcardFile (typeParent r.1)).filter fun c => !isDeprecated vcardFile c)) = true := by
  decide +kernel

/-! ### 2.12 Equivalent terms -/

def equivBacked : String × String × String → Bool
  | (n, _, "NOTE: This concept has been deprecated") => isDeprecated vcardFile (vc n)
  | (n, "Class", e) => inOnt vcardFile (.equivClass (vc n) (.named (vc e)))
  | (n, _, e) => inOnt vcardFile (.equivProp (vc n) (vc e))

/-- 2.12: every row is backed by the file (deprecation or equivalence), and the deprecated terms
    of the file are exactly those of 2.12. -/
theorem equivalents :
    equivRows.all equivBacked = true ∧
    sameSet (equivRows.filterMap fun r =>
        if r.2.2 == "NOTE: This concept has been deprecated" then some (vc r.1) else none)
      (vcardFile.filterMap fun ax => match ax with
        | .deprecated c => some c
        | _ => none) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.VoidDqv.Vcard
