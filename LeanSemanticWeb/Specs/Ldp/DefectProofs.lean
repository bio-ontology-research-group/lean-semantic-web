import LeanSemanticWeb.Specs.Ldp

/-!
  LeanSemanticWeb.Specs.Ldp.DefectProofs

  Lean statements of defects in the Linked Data Platform 1.0 text and vocabulary file (batch d4:
  NDW-4, NDW-12, NDW-13, NDW-14).  Where a statement needs a reading or a small table that the
  module does not contain, the table is defined here, marked as such in its doc comment, and
  named in the `shows` field of the result file.
-/

namespace LeanSemanticWeb.Specs.Ldp.DefectProofs

open LeanSemanticWeb.Specs.Ldp

/-! ## NDW-4: the label of `ldp:isMemberOfRelation` in the vocabulary file -/

/-- The local name of a term of the LDP namespace `http://www.w3.org/ns/ldp#`
(helper of this file, not part of the transcription). -/
def localName (e : Entity) : String := String.ofList (e.iri.toList.drop "http://www.w3.org/ns/ldp#".length)

/-- NDW-4 (LDP vocabulary file): the label of `ldp:isMemberOfRelation` is "isMemmberOfRelation"
(doubled m), one letter longer than the local name `isMemberOfRelation` of its IRI, while the
labels of the other member-relation terms equal their local names.  Uses the helper `localName`
(own definition). -/
theorem ndw_4_isMemberOfRelation_label :
    (Entity.find? V.isMemberOfRelation).map (·.label) = some "isMemmberOfRelation" ∧
    (Entity.find? V.isMemberOfRelation).map localName = some "isMemberOfRelation" ∧
    ((Entity.find? V.isMemberOfRelation).map (·.label.length) =
      (Entity.find? V.isMemberOfRelation).map (fun e => (localName e).length + 1)) ∧
    ([V.hasMemberRelation, V.membershipResource, V.insertedContentRelation].all fun i =>
      (Entity.find? i).map (fun e => e.label == localName e) == some true) = true := by
  decide +kernel

/-! ## NDW-12: the name of status 412 in 4.2.4.5 -/

/-- The parenthetical names of the two status codes in LDP 4.2.4.5, as printed:
"412 (Condition Failed)" and "428 (Precondition Required)". -/
def doc_4_2_4_5_names : List (Nat × String) := [(412, "Condition Failed"), (428, "Precondition Required")]

/-- The reason phrases registered for these codes in RFC 7232 (412) and RFC 6585 (428).  This table
is a helper of this file (it is not part of the LDP text); it is the standard the clause cites
("[RFC7232]"). -/
def registeredNames : List (Nat × String) := [(412, "Precondition Failed"), (428, "Precondition Required")]

/-- NDW-12 (LDP 4.2.4.5): the clause names status 412 "Condition Failed", while the registered name
is "Precondition Failed"; the name it gives for 428 in the same clause agrees with the registry.
Depends on the helper table `registeredNames` (own definition). -/
theorem ndw_12_status_412_name :
    doc_4_2_4_5_names.lookup 412 = some "Condition Failed" ∧
    registeredNames.lookup 412 = some "Precondition Failed" ∧
    doc_4_2_4_5_names.lookup 412 ≠ registeredNames.lookup 412 ∧
    doc_4_2_4_5_names.lookup 428 = registeredNames.lookup 428 := by
  decide +kernel

/-! ## NDW-13: the status list of the sections (Section 3) -/

/-- NDW-13 (LDP 3): the status list gives the number 8 to "Security Considerations", but in the
document's own headings "Security Considerations" is section 9; section 8 ("Link Relations") has no
entry in the status list and section 9 has none either.  Uses the module's transcription
`sectionStatus` and `sectionHeadings`. -/
theorem ndw_13_status_list_section_numbers :
    (sectionStatus.filter (fun e => e.2.1 == "Security Considerations")).map (·.1) = ["8"] ∧
    (sectionHeadings.filter (fun e => e.2 == "Security Considerations")).map (·.1) = ["9"] ∧
    (sectionStatus.map (·.2.1)).contains "Link Relations" = false ∧
    (sectionStatus.lookup "9").isNone = true := by
  decide +kernel

/-! ## NDW-14: the cross-reference "see section 5.2.1" in Section 2 -/

/-- For each clause of Sections 5.2.1, 5.4.1 and 5.5.1, which of the four properties that expose a
container's membership configuration (`ldp:membershipResource`, `ldp:hasMemberRelation`,
`ldp:isMemberOfRelation`, `ldp:insertedContentRelation`) the clause text names.  Read off the
clause texts by hand: a helper table of this file, not part of the module's transcription. -/
def clausePropertyMentions : List (String × List String) :=
  [("5.2.1.1", []), ("5.2.1.2", []), ("5.2.1.3", []), ("5.2.1.4", []), ("5.2.1.5", []),
   ("5.4.1.1", []), ("5.4.1.2", []),
   ("5.4.1.3", [V.membershipResource]),
   ("5.4.1.4", [V.hasMemberRelation, V.isMemberOfRelation]),
   ("5.4.1.4.1", [V.hasMemberRelation]), ("5.4.1.4.2", [V.isMemberOfRelation]),
   ("5.4.1.5", [V.insertedContentRelation]),
   ("5.5.1.1", []), ("5.5.1.2", [V.insertedContentRelation])]

/-- The four properties of the sentence in Section 2: "Each linked container exposes properties
(see section 5.2.1 General) that allow clients to determine which pattern it uses, ...". -/
def configProperties : List String :=
  [V.membershipResource, V.hasMemberRelation, V.isMemberOfRelation, V.insertedContentRelation]

/-- NDW-14 (LDP 2, "Membership triples"): no clause of Section 5.2.1 names any of the four
properties that tell a client the membership pattern; each of them is named by a clause in
5.4.1 or 5.5.1, so the cross-reference "see section 5.2.1" points to the wrong section.  Depends on
the hand-made table `clausePropertyMentions` (own definition). -/
theorem ndw_14_cross_reference_5_2_1 :
    (clausePropertyMentions.filter (fun c => c.1.startsWith "5.2.1")).all
      (fun c => configProperties.all (fun p => !c.2.contains p)) = true ∧
    (configProperties.all fun p =>
      (clausePropertyMentions.filter (fun c => c.1.startsWith "5.4.1" || c.1.startsWith "5.5.1")).any
        (fun c => c.2.contains p)) = true := by
  decide +kernel

end LeanSemanticWeb.Specs.Ldp.DefectProofs
