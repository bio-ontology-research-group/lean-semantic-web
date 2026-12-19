import LeanSemanticWeb.Specs.ProvDc.Complex
/-!
  Defect statements for PROV-DC (batch d13): PROV-DC-O7, PROV-DC-O13.
  (PROV-DC-O1 is the existing theorem `ProvDc.descriptive_count_vs_text`.)
-/

namespace LeanSemanticWeb.Specs.ProvDc.DefectProofs

open LeanSemanticWeb.Specs.ProvDc

/-- Own helper: tokens of a triple-pattern block as printed (a bracketed property list is one
atomic term, its inside is not examined). -/
inductive Tok where
  | term (s : String)
  | semi | comma | dot
  deriving DecidableEq, Repr

open Tok

/-- Own helper: states of the Turtle/SPARQL triples-block grammar (`TriplesBlock`):
subject, predicate, object expected, or after an object. -/
inductive St where
  | subj | pred (s : Unit) | obj | after
  deriving DecidableEq

/-- Own helper: a recogniser for `subject predicate object (',' object)* (';' predicate object)* '.'`
repeated; it accepts the end of the block after an object or a dot. -/
def validBlock : St → List Tok → Bool
  | .subj, [] => true
  | .after, [] => true
  | _, [] => false
  | .subj, term _ :: r => validBlock (.pred ()) r
  | .pred _, term _ :: r => validBlock .obj r
  | .obj, term _ :: r => validBlock .after r
  | .after, semi :: r => validBlock (.pred ()) r
  | .after, comma :: r => validBlock .obj r
  | .after, dot :: r => validBlock .subj r
  | _, _ => false

/-- 3.3.1.3 as printed (the `_:resultingEntity` block): `prov:wasDerivedFrom _:usedEntity` is
followed by `prov:wasGeneratedBy` with no `;`. -/
def publisherBlockPrinted : List Tok :=
  [term "_:resultingEntity", term "a", term "prov:Entity", semi,
   term "prov:specializationOf", term "?document", semi,
   term "prov:wasDerivedFrom", term "_:usedEntity",
   term "prov:wasGeneratedBy", term "_:activity", semi,
   term "prov:wasAttributedTo", term "?agent", dot]

/-- The same block with the missing `;` added (own correction, the evident intent). -/
def publisherBlockFixed : List Tok :=
  [term "_:resultingEntity", term "a", term "prov:Entity", semi,
   term "prov:specializationOf", term "?document", semi,
   term "prov:wasDerivedFrom", term "_:usedEntity", semi,
   term "prov:wasGeneratedBy", term "_:activity", semi,
   term "prov:wasAttributedTo", term "?agent", dot]

/-- 3.3.2.5 as printed (the "input" block): `_:usedEntity a prov:Entity.` ends the statement, so
`prov:specializationOf ?document.` has no object. -/
def acceptedInputPrinted : List Tok :=
  [term "_:usedEntity", term "a", term "prov:Entity", dot,
   term "prov:specializationOf", term "?document", dot]

/-- 3.3.1.3 with `;` instead of the first dot (own correction). -/
def acceptedInputFixed : List Tok :=
  [term "_:usedEntity", term "a", term "prov:Entity", semi,
   term "prov:specializationOf", term "?document", dot]

/-- 3.3.2.2 as printed: `_:activity a prov:Activity, prov:Create;` is followed by a new subject
`_:createdEntity a prov:Entity;`, so after the `;` the new subject is read as a predicate. -/
def createdBlockPrinted : List Tok :=
  [term "_:activity", term "a", term "prov:Activity", comma, term "prov:Create", semi,
   term "_:createdEntity", term "a", term "prov:Entity", semi,
   term "prov:specializationOf", term "?document", dot]

/-- PROV-DC-O7, 3.3.1.3, 3.3.2.2 and 3.3.2.5 (and 3.3.2.7, same block as 3.3.2.5): the printed triple blocks are not
valid triples syntax (missing `;`, stray `.`), while the blocks with the evident correction are.
Depends on the own helper grammar `validBlock` and the token lists transcribed from the printed
queries; the printed queries cannot be parsed, which is why the module transcribes the evident
triples. -/
theorem prov_dc_o7_invalid_queries :
    validBlock .subj publisherBlockPrinted = false ∧
    validBlock .subj publisherBlockFixed = true ∧
    validBlock .subj acceptedInputPrinted = false ∧
    validBlock .subj acceptedInputFixed = true ∧
    validBlock .subj createdBlockPrinted = false := by
  decide +kernel

/-- Own helper: the agents a 3.3.1 sentence names ("three terms: dct:contributor, dct:creator and
dct:publisher"). -/
def claimedWho : List DctProp := [.contributor, .creator, .publisher]

/-- PROV-DC-O13, 3.3.1: Table 2 puts four terms in the "who" category, and the module has four
3.3.1 mappings (the subsections 3.3.1.1-3.3.1.4); `dct:rightsHolder` is a "who" term with a
complex mapping yet is not among the three the sentence names.  Depends on the own list
`claimedWho`. -/
theorem prov_dc_o13_three_terms :
    (table2.find? (·.1 == .who)).map (·.2.length) = some 4 ∧
    claimedWho.length = 3 ∧
    DctProp.rightsHolder ∈ ((table2.find? (·.1 == .who)).map (·.2)).getD [] ∧
    DctProp.rightsHolder ∉ claimedWho ∧
    (complexMappings.filter fun m => m.1 ∈ ((table2.find? (·.1 == .who)).map (·.2)).getD []).length
      = 4 := by
  decide +kernel

end LeanSemanticWeb.Specs.ProvDc.DefectProofs
