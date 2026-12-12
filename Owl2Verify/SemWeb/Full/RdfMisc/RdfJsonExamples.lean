import Owl2Verify.SemWeb.Full.RdfMisc.RdfJson

/-!
  Owl2Verify.SemWeb.Full.RdfMisc.RdfJsonExamples

  RDF/JSON (W3C Note, 7 November 2013), Section 5 Examples 1-13: each JSON example as a
  `JVal`, checked to be a well-formed document whose parse is exactly the N-Triples example
  that follows it, and the serializer of Section 4 checked on the same graphs.  Example 7 as
  printed is not balanced JSON (Observations); its evident intended structure is checked.
  Plus checks of the Section 3 constraints on malformed documents.
-/

namespace Owl2Verify.SemWeb.Full.RdfMisc.RdfJson

/-- A minimal IRI check for the examples: a letter, then some text containing `:` (an
    absolute IRI starts with a scheme). -/
def basicIri : IriCheck where
  ok u := match u.toList with
    | c :: rest => c.isAlpha && rest.contains ':'
    | [] => false
  noBN u h := by
    unfold startsBN
    revert h
    generalize u.toList = l
    intro h
    rcases l with _ | ⟨c, rest⟩
    · rfl
    · by_cases hc : c = '_'
      · subst hc
        have : '_'.isAlpha = false := by decide
        simp [this] at h
      · split
        · simp_all
        · rfl

def about : String := "http://example.org/about"
def dcTitle : String := "http://purl.org/dc/terms/title"
def dcCreator : String := "http://purl.org/dc/terms/creator"
def foafName : String := "http://xmlns.com/foaf/0.1/name"
def foafHomepage : String := "http://xmlns.com/foaf/0.1/homepage"
def rdfXMLLiteral : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral"

/-- Example 1. -/
def ex1 : JVal := .obj [(about, .obj [(dcTitle, .arr [.obj [("value", .str "Anna's Homepage"),
  ("type", .str "literal"), ("lang", .str "en")]])])]

/-- Example 2 (N-Triples). -/
def nt2 : JGraph := [⟨.iri about, dcTitle, .lit "Anna's Homepage" rdfLangString (some "en")⟩]

theorem ex1_wf : wfDoc basicIri ex1 = true := by decide +kernel
theorem ex1_parse : parse basicIri ex1 = some nt2 := by decide +kernel

/-- Example 3. -/
def ex3 : JVal := .obj [(about, .obj [(dcTitle, .arr [
  .obj [("value", .str "Anna's Homepage"), ("type", .str "literal"), ("lang", .str "en")],
  .obj [("value", .str "Annas hjemmeside"), ("type", .str "literal"), ("lang", .str "da")]])])]

/-- Example 4. -/
def nt4 : JGraph :=
  [⟨.iri about, dcTitle, .lit "Anna's Homepage" rdfLangString (some "en")⟩,
   ⟨.iri about, dcTitle, .lit "Annas hjemmeside" rdfLangString (some "da")⟩]

theorem ex3_parse : parse basicIri ex3 = some nt4 := by decide +kernel

/-- Example 5 (lexical form as printed, including `Homepage>/p>`). -/
def xmlLex : String := "<p xmlns=\"http://www.w3.org/1999/xhtml\"><b>Anna's</b> Homepage>/p>"
def ex5 : JVal := .obj [(about, .obj [(dcTitle, .arr [.obj [("value", .str xmlLex),
  ("type", .str "literal"), ("datatype", .str rdfXMLLiteral)]])])]

/-- Example 6. -/
def nt6 : JGraph := [⟨.iri about, dcTitle, .lit xmlLex rdfXMLLiteral none⟩]

theorem ex5_parse : parse basicIri ex5 = some nt6 := by decide +kernel

/-- Example 7 as printed (JSON text). -/
def ex7Text : String :=
  "{\n  \"http://example.org/about\" : {\n      \"http://purl.org/dc/terms/creator\" : [ { \"value\" : \"_:anna\", \n                                               \"type\" : \"bnode\" } ] ,\n  \"_:anna\" : {\n      \"http://xmlns.com/foaf/0.1/name\" : [ { \"value\" : \"Anna\", \n                                             \"type\" : \"literal\" } ] \n  }\n}"

/-- Example 7 as printed has five `{` and only four `}`: it is not a JSON text. -/
theorem ex7_text_unbalanced :
    (ex7Text.toList.filter (· == '{')).length = 5 ∧
    (ex7Text.toList.filter (· == '}')).length = 4 := by decide +kernel

/-- Example 7, intended structure: two root keys. -/
def ex7 : JVal := .obj [
  (about, .obj [(dcCreator, .arr [.obj [("value", .str "_:anna"), ("type", .str "bnode")]])]),
  ("_:anna", .obj [(foafName, .arr [.obj [("value", .str "Anna"), ("type", .str "literal")]])])]

/-- Example 8. -/
def nt8 : JGraph :=
  [⟨.iri about, dcCreator, .bnode "anna"⟩, ⟨.bnode "anna", foafName, .lit "Anna" xsdString none⟩]

theorem ex7_parse : parse basicIri ex7 = some nt8 := by decide +kernel

/-- Example 7 read literally as nested (the `"_:anna"` member inside the subject object of
    `about`) is rejected: `_:anna` is not a predicate IRI and its value is not an array. -/
def ex7Nested : JVal := .obj [
  (about, .obj [(dcCreator, .arr [.obj [("value", .str "_:anna"), ("type", .str "bnode")]]),
    ("_:anna", .obj [(foafName, .arr [.obj [("value", .str "Anna"), ("type", .str "literal")]])])])]

theorem ex7Nested_rejected : parse basicIri ex7Nested = none := by decide +kernel

/-- Example 9. -/
def ex9 : JVal := .obj [("_:anna", .obj [(foafHomepage, .arr [.obj [
  ("value", .str "http://example.org/anna"), ("type", .str "uri")]])])]

/-- Example 10. -/
def nt10 : JGraph := [⟨.bnode "anna", foafHomepage, .iri "http://example.org/anna"⟩]

theorem ex9_parse : parse basicIri ex9 = some nt10 := by decide +kernel

/-- Example 11. -/
def ex11 : JVal := .obj [("_:anna", .obj [
  (foafName, .arr [.obj [("value", .str "Anna"), ("type", .str "literal")]]),
  (foafHomepage, .arr [.obj [("value", .str "http://example.org/anna"), ("type", .str "uri")]])])]

/-- Example 12. -/
def nt12 : JGraph :=
  [⟨.bnode "anna", foafName, .lit "Anna" xsdString none⟩,
   ⟨.bnode "anna", foafHomepage, .iri "http://example.org/anna"⟩]

theorem ex11_parse : parse basicIri ex11 = some nt12 := by decide +kernel

/-- Example 13: "An empty RDF graph is serialized as a JSON object with zero keys." -/
theorem ex13 : parse basicIri (.obj []) = some [] ∧ (serialize []).beq (.obj []) = true := by
  decide +kernel

/-! ## The serializer on the example graphs -/

/-- Section 4 on Example 2: the value object has keys in algorithm order type, value, lang
    (Example 1 prints value first; member order is not significant in JSON). -/
theorem ser_nt2 : (serialize nt2).beq (.obj [(about, .obj [(dcTitle, .arr [.obj [
    ("type", .str "literal"), ("value", .str "Anna's Homepage"), ("lang", .str "en")]])])]) = true := by
  decide +kernel

/-- Section 4 on Example 8 (blank node value `_:anna`, simple literal without datatype). -/
theorem ser_nt8 : (serialize nt8).beq (.obj [
    (about, .obj [(dcCreator, .arr [.obj [("type", .str "bnode"), ("value", .str "_:anna")]])]),
    ("_:anna", .obj [(foafName, .arr [.obj [("type", .str "literal"), ("value", .str "Anna")]])])]) = true := by
  decide +kernel

/-- Round trips on the example graphs (exact list equality, by computation). -/
theorem roundtrips :
    parse basicIri (serialize nt2) = some nt2 ∧ parse basicIri (serialize nt4) = some nt4 ∧
    parse basicIri (serialize nt6) = some nt6 ∧ parse basicIri (serialize nt8) = some nt8 ∧
    parse basicIri (serialize nt10) = some nt10 ∧ parse basicIri (serialize nt12) = some nt12 := by
  decide +kernel

/-! ## Section 3 constraints on malformed documents -/

/-- A value object for a URI. -/
def vUri (u : String) : JVal := .obj [("type", .str "uri"), ("value", .str u)]

/-- "No key may appear more than once in the root object." -/
theorem dup_root_rejected :
    wfDoc basicIri (.obj [(about, .obj [(dcTitle, .arr [vUri about])]),
      (about, .obj [(dcTitle, .arr [vUri about])])]) = false := by decide +kernel

/-- "No predicate key may appear more than once within a single object." -/
theorem dup_pred_rejected :
    wfDoc basicIri (.obj [(about, .obj [(dcTitle, .arr [vUri about]),
      (dcTitle, .arr [vUri about])])]) = false := by decide +kernel

/-- `lang`: "if supplied it must not be empty". -/
theorem empty_lang_rejected :
    wfDoc basicIri (.obj [(about, .obj [(dcTitle, .arr [.obj [("type", .str "literal"),
      ("value", .str "x"), ("lang", .str "")]])])]) = false := by decide +kernel

/-- "All keywords defined in this document are case sensitive, and must be lowercase." -/
theorem uppercase_rejected :
    wfDoc basicIri (.obj [(about, .obj [(dcTitle, .arr [.obj [("Type", .str "uri"),
      ("value", .str about)]])])]) = false ∧
    wfDoc basicIri (.obj [(about, .obj [(dcTitle, .arr [.obj [("type", .str "URI"),
      ("value", .str about)]])])]) = false := by decide +kernel

/-- `type` is required. -/
theorem missing_type_rejected :
    wfDoc basicIri (.obj [(about, .obj [(dcTitle, .arr [.obj [("value", .str about)]])])]) = false := by
  decide +kernel

/-- A blank node subject must be `_:` followed by a Turtle blank node label. -/
theorem bad_label_rejected :
    wfDoc basicIri (.obj [("_:-a", .obj [(dcTitle, .arr [vUri about])])]) = false ∧
    wfDoc basicIri (.obj [("_:a.", .obj [(dcTitle, .arr [vUri about])])]) = false ∧
    wfDoc basicIri (.obj [("_:A1", .obj [(dcTitle, .arr [vUri about])])]) = true := by
  decide +kernel

/-- The root must be an object. -/
theorem root_array_rejected : parse basicIri (.arr []) = none := by decide +kernel

/-- "The 'lang' and 'datatype' keys should only be used if the value of the 'type' key is
    "literal"": such a document is conforming (MUST level) but fails the SHOULD check. -/
theorem lang_on_uri_should :
    wfDoc basicIri (.obj [(about, .obj [(dcTitle, .arr [.obj [("type", .str "uri"),
      ("value", .str about), ("lang", .str "en")]])])]) = true ∧
    wfShould (.obj [(about, .obj [(dcTitle, .arr [.obj [("type", .str "uri"),
      ("value", .str about), ("lang", .str "en")]])])]) = false := by decide +kernel

end Owl2Verify.SemWeb.Full.RdfMisc.RdfJson
