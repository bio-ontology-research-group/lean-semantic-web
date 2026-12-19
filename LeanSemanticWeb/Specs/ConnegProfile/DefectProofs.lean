import LeanSemanticWeb.Specs.ConnegProfile.Examples
/-!
  Defect statements for Content Negotiation by Profile (batch d13): CONNEG-PROFILE-O8, -O12.
  (O7 is the existing theorem `Examples.ex23_resource_is_representation`.)
-/

namespace LeanSemanticWeb.Specs.ConnegProfile.DefectProofs

open LeanSemanticWeb.Specs.ConnegProfile

/-- A.4.2 Code Listing 4, `ex:defaultFormat`: the printed predicate-object list is
`rdfs:domain rdfs:range xsd:boolean` (own helper: the three tokens as printed). -/
def defaultFormatTail : List String := ["rdfs:domain", "rdfs:range", "xsd:boolean"]

/-- A predicate-object list needs predicate/object pairs, so an even number of tokens
(own helper; Turtle `predicateObjectList` without commas). -/
def pairsOk (l : List String) : Bool := l.length % 2 == 0

/-- CONNEG-PROFILE-O8, A.4.2 Code Listing 4: the printed `rdfs:domain rdfs:range xsd:boolean` has
three tokens, so it is not a list of predicate-object pairs (the domain has no object); the
class name `owl:DataTypeProperty` expands to a URI different from the OWL name the module uses
for `owl:DatatypeProperty`; and Example 22's `ex:isProfilesDefault` is not the declared
`ex:defaultFormat`.  Depends on the own helpers `defaultFormatTail` and `pairsOk`. -/
theorem conneg_profile_o8_code_listing_4 :
    pairsOk defaultFormatTail = false ∧
    "http://www.w3.org/2002/07/owl#" ++ "DataTypeProperty" ≠ owlDatatypeProperty ∧
    exDefaultFormat ≠ exIsProfilesDefault := by
  decide +kernel

/-- Own helper: the heading titles of section 7 and 8 subsections, from the table of contents. -/
def toc : List (String × String) :=
  [("7.2", "Profile Identification"), ("7.3", "Requests and Responses"),
   ("7.3.2", "Get Resource by Profile"), ("8.2", "Hypertext Transfer Protocol Headers"),
   ("8.3", "URL Query String Arguments"), ("8.3.3", "Get Resource by Profile")]

/-- Own helper: what Code Listing 1 cites, as (section number it prints, title it prints). -/
def cites : List (String × String) :=
  [("7.2", "Hypertext Transfer Protocol Headers"), ("7.3", "URL Query String Arguments"),
   ("6.3.2", "get resource by profile")]

/-- Own helper: the header's "Latest published version" URI. -/
def headerLatestUri : URI := "https://www.w3.org/TR/dx-prof-conneg/"

/-- Own helper: the header's test-suite repository versus the one printed in section 10. -/
def headerTestSuite : String := "https://github.com/w3c/prof-conneg-testing"
def sec10TestSuite : String := "https://github.com/w3c/conneg-prof-testing"

/-- CONNEG-PROFILE-O12, A.2 Code Listing 1: the specification URI the module takes from the listing
(`connegSpecUri`) differs from the header's latest-version URI; the listing's section citations
"7.2" and "7.3" name titles that the table of contents gives to 8.2 and 8.3 (7.2/7.3 have other
titles); the test-suite URL in the header differs from the one in section 10.  Depends on the own
helpers `toc`, `cites`, `headerLatestUri` and the two test-suite strings. -/
theorem conneg_profile_o12_code_listing_1 :
    connegSpecUri ≠ headerLatestUri ∧
    (cites.map fun c => (toc.find? (·.1 == c.1)).map (·.2) == some c.2) = [false, false, false] ∧
    (toc.find? (·.2 == "Hypertext Transfer Protocol Headers")).map (·.1) = some "8.2" ∧
    (toc.find? (·.2 == "URL Query String Arguments")).map (·.1) = some "8.3" ∧
    headerTestSuite ≠ sec10TestSuite := by
  decide +kernel

end LeanSemanticWeb.Specs.ConnegProfile.DefectProofs
