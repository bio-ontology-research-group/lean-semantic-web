import Owl2Verify.SemWeb.Full.VoidDqv.Vcard

/-!
  Owl2Verify.SemWeb.Full.VoidDqv.VcardChecks
  The examples of the vCard document (sections 2 and 3) against the file, against each other and
  against the prose constraints of the mapping tables.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv.Vcard

open Owl2Verify.SemWeb.Full.VoidDqv

/-! ## Examples -/

/-- Rename blank nodes. -/
def rn (m : List (String × String)) (g : Graph) : Graph :=
  let f : Term → Term := fun x => match x with
    | .bnode l => .bnode ((m.lookup l).getD l)
    | y => y
  g.map fun t => ⟨f t.s, t.p, f t.o⟩

/-- Section 3: the RDF/XML, RDFa and Turtle examples give the same graph (up to blank node
    names; the RDFa processor adds one `rdfa:usesVocabulary` triple about the page). -/
theorem examples_same_graph :
    Graph.same vcEx_rdfxml (rn [("eturtle_1", "erdfxml_2"), ("eturtle_2", "erdfxml_1")] vcEx_turtle) = true ∧
    Graph.same vcEx_rdfxml
      (rn [("erdfa_1", "erdfxml_1"), ("erdfa_2", "erdfxml_2")]
        (vcEx_rdfa.filter fun t => t.p != "rdfa:usesVocabulary")) = true ∧
    vcEx_rdfxml.length = 14 := by
  decide +kernel

/-- Section 2: the direct example is part of the section 3 example. -/
theorem direct_in_full : Graph.sub vcEx_direct vcEx_rdfxml = true := by decide +kernel

/-- JSON-LD example of section 3, read with the intended context (an `@vocab` of the vCard
    namespace, no type coercion; the context served at the namespace URI does not define the
    vCard terms).  Strings stay strings: `hasEmail` and `hasValue` get string literals. -/
def vcEx_jsonld_intended : Graph :=
  [⟨.iri "http://example.com/me/corky", rdfType, .iri "vcard:Individual"⟩,
   ⟨.iri "http://example.com/me/corky", "vcard:fn", .lit "Corky Crystal" "xsd:string" ""⟩,
   ⟨.iri "http://example.com/me/corky", "vcard:nickname", .lit "Corks" "xsd:string" ""⟩,
   ⟨.iri "http://example.com/me/corky", "vcard:hasEmail", .lit "mailto:corky@example.com" "xsd:string" ""⟩,
   ⟨.iri "http://example.com/me/corky", "vcard:hasAddress", .bnode "j1"⟩,
   ⟨.bnode "j1", rdfType, .iri "vcard:Home"⟩,
   ⟨.bnode "j1", "vcard:country-name", .lit "Australia" "xsd:string" ""⟩,
   ⟨.bnode "j1", "vcard:locality", .lit "WonderCity" "xsd:string" ""⟩,
   ⟨.bnode "j1", "vcard:postal-code", .lit "5555" "xsd:string" ""⟩,
   ⟨.bnode "j1", "vcard:street-address", .lit "111 Lake Drive" "xsd:string" ""⟩,
   ⟨.iri "http://example.com/me/corky", "vcard:hasTelephone", .bnode "j2"⟩,
   ⟨.bnode "j2", rdfType, .iri "vcard:Home"⟩,
   ⟨.bnode "j2", rdfType, .iri "vcard:Voice"⟩,
   ⟨.bnode "j2", "vcard:hasValue", .lit "tel:+61755555555" "xsd:string" ""⟩]

/-- JSON-LD example read with the context actually served at the namespace URI (saved as
    src/vcard-context.jsonld): it defines no vCard term and no `@vocab`, so every vCard key is
    dropped and `"@type": "Individual"` is resolved against the document base (PARAMETER). -/
def vcEx_jsonld_served (base : String) : Graph :=
  [⟨.iri "http://example.com/me/corky", rdfType, .iri (base ++ "Individual")⟩]

/-- The JSON-LD example does not give the graph of the other serialisations under either
    reading; under the intended reading `hasEmail` has a literal where the range is the class
    `vcard:Email` (a hard finding). -/
theorem jsonld_differs :
    Graph.same vcEx_rdfxml (rn [("j1", "erdfxml_2"), ("j2", "erdfxml_1")] vcEx_jsonld_intended) = false ∧
    hardCheck basicDatatypes vcardFile vcEx_jsonld_intended =
      [.literalForClass ⟨.iri "http://example.com/me/corky", "vcard:hasEmail",
        .lit "mailto:corky@example.com" "xsd:string" ""⟩ "vcard:Email"] ∧
    (vcEx_jsonld_served "http://example.com/").length = 1 := by
  decide +kernel

/-- All example graphs of the document (JSON-LD under the intended reading). -/
def vcardExamples : List (String × Graph) :=
  [("2 direct", vcEx_direct), ("2 n-ary", vcEx_nary), ("3 RDF/XML", vcEx_rdfxml),
   ("3 RDFa", vcEx_rdfa), ("3 Turtle", vcEx_turtle)]

/-- Domain and range: no hard finding in the RDF examples.  Soft findings: the e-mail value is
    not typed `vcard:Email` and the address node is typed `vcard:Home` but not `vcard:Address`
    (the file defines `vcard:Address` only by an equivalence to a union of restrictions, which
    the checking reading does not use for classification). -/
theorem examples_domain_range :
    check basicDatatypes vcardFile vcEx_rdfxml =
      [.rangeUntyped ⟨.iri "http://example.com/me/corky", "vcard:hasEmail", .iri "mailto:corky@example.com"⟩ "vcard:Email",
       .rangeUntyped ⟨.iri "http://example.com/me/corky", "vcard:hasAddress", .bnode "erdfxml_2"⟩ "vcard:Address"] := by
  decide +kernel

theorem hard_direct : hardCheck basicDatatypes vcardFile vcEx_direct = [] := by decide +kernel
theorem hard_nary : hardCheck basicDatatypes vcardFile vcEx_nary = [] := by decide +kernel
theorem hard_rdfa : hardCheck basicDatatypes vcardFile vcEx_rdfa = [] := by decide +kernel
theorem hard_turtle : hardCheck basicDatatypes vcardFile vcEx_turtle = [] := by decide +kernel

/-- No hard finding in any RDF example. -/
theorem examples_no_hard_findings :
    vcardExamples.all (fun e => hardCheck basicDatatypes vcardFile e.2 == []) = true := by
  have h2 : hardCheck basicDatatypes vcardFile vcEx_rdfxml = [] := by
    unfold hardCheck; rw [examples_domain_range]; rfl
  simp only [vcardExamples, List.all_cons, List.all_nil, hard_direct, hard_nary, h2, hard_rdfa,
    hard_turtle]
  rfl

/-- The range of `vcard:hasEmail` is `vcard:Email`, a class the file deprecates: every use of
    `hasEmail` (as recommended by 2.5 and 2.12) entails membership in a deprecated class. -/
theorem hasEmail_range_deprecated :
    vcardFile.contains (.range "vcard:hasEmail" (.named "vcard:Email")) = true ∧
    isDeprecated vcardFile "vcard:Email" = true ∧
    GraphEntails vcardFile vcEx_direct (ty "mailto:corky@example.com" "vcard:Email") := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h : ty "mailto:corky@example.com" "vcard:Email" ∈ closure vcardFile vcEx_direct := by
    decide +kernel
  exact closure_sound _ _ _ h

/-! ## Prose constraints -/

/-- 2.3 FN: "This is the only mandatory property" (and the file: `Kind` ≡ at least one `fn`):
    kinds (after closure) without `vcard:fn`. -/
def kindsWithoutFn (g : Graph) : List Term :=
  let c := closureNoDR vcardFile g
  Graph.dedup ((c.instances "vcard:Kind").filter fun x => (g.objs x "vcard:fn").isEmpty)

/-- 2.3 BDAY, ANNIVERSARY, GENDER: "Should only apply to Individual": subjects typed with a kind
    disjoint from `vcard:Individual`. -/
def notIndividual (g : Graph) : List Triple :=
  let c := closureNoDR vcardFile g
  g.filter fun t => ["vcard:bday", "vcard:anniversary", "vcard:hasGender"].contains t.p &&
    ["vcard:Group", "vcard:Organization", "vcard:Location"].any (c.isA t.s)

/-- 2.7 MEMBER: "Can only be used for Group Kind objects.  Must point to other Individual or
    Organization objects": subjects typed (after closure) with a kind other than Group, objects
    typed Group or Location. -/
def memberViolations (g : Graph) : List Triple :=
  let c := closureNoDR vcardFile g
  g.filter fun t => t.p == "vcard:hasMember" &&
    (["vcard:Individual", "vcard:Organization", "vcard:Location"].any (c.isA t.s) ||
     ["vcard:Group", "vcard:Location"].any (c.isA t.o))

def proseChecks (g : Graph) : List Nat :=
  [(kindsWithoutFn g).length, (notIndividual g).length, (memberViolations g).length]

/-- Expected from reading: every example passes the prose checks (corky is an Individual with
    a formatted name, no birthday, gender or members). -/
theorem prose_direct : proseChecks vcEx_direct = [0, 0, 0] := by decide +kernel
theorem prose_nary : proseChecks vcEx_nary = [0, 0, 0] := by decide +kernel
theorem prose_rdfxml : proseChecks vcEx_rdfxml = [0, 0, 0] := by decide +kernel
theorem prose_rdfa : proseChecks vcEx_rdfa = [0, 0, 0] := by decide +kernel
theorem prose_turtle : proseChecks vcEx_turtle = [0, 0, 0] := by decide +kernel
theorem prose_jsonld : proseChecks vcEx_jsonld_intended = [0, 0, 0] := by decide +kernel

/-- A group with a location as member: the file's axioms (range `vcard:Kind`) accept it, the
    MEMBER row of 2.7 does not.  The prose is stronger than the file (narrow). -/
def groupWithLocation : Graph :=
  [ty ":g" "vcard:Group", ty ":l" "vcard:Location",
   ⟨.iri ":g", "vcard:fn", .lit "G" "xsd:string" ""⟩, ⟨.iri ":l", "vcard:fn", .lit "L" "xsd:string" ""⟩,
   ⟨.iri ":g", "vcard:hasMember", .iri ":l"⟩]

theorem member_prose_stronger_than_file :
    check basicDatatypes vcardFile groupWithLocation = [] ∧
    memberViolations groupWithLocation = [⟨.iri ":g", "vcard:hasMember", .iri ":l"⟩] := by
  decide +kernel

/-- Counter-examples: a kind without a formatted name; an organization with a birthday; a
    resource typed both Individual and Organization (disjoint in the file). -/
example : kindsWithoutFn [ty ":o" "vcard:Organization"] = [.iri ":o"] := by decide +kernel

example : notIndividual [ty ":o" "vcard:Organization",
    ⟨.iri ":o", "vcard:bday", .lit "2000" "xsd:gYear" ""⟩] =
    [⟨.iri ":o", "vcard:bday", .lit "2000" "xsd:gYear" ""⟩] := by decide +kernel

example : (hardCheck basicDatatypes vcardFile [ty ":x" "vcard:Individual", ty ":x" "vcard:Organization"]).length > 0 := by
  decide +kernel

/-- `hasMember` entails the subject is a Group ("This property can only be used by Group
    individuals", 4 and the domain axiom). -/
theorem hasMember_domain :
    GraphEntails vcardFile [⟨.iri ":g", "vcard:hasMember", .iri ":p"⟩] (ty ":g" "vcard:Group") := by
  have h : ty ":g" "vcard:Group" ∈ closure vcardFile [⟨.iri ":g", "vcard:hasMember", .iri ":p"⟩] := by
    decide +kernel
  exact closure_sound _ _ _ h

end Owl2Verify.SemWeb.Full.VoidDqv.Vcard
