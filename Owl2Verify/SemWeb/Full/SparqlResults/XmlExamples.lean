import Owl2Verify.SemWeb.Full.SparqlResults.Xml

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.XmlExamples

  Every example of the SPARQL Query Results XML Format (Second Edition): the head of 2.2 (with
  and without `link`), the term table and the solution of 2.3.1, the boolean document of 2.3.2,
  and the two documents of section 3 (output.srx for the SELECT of example.rq, output2.srx for
  the ASK of example2.rq), with the whitespace the files contain.
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-- Permissive instantiation of the schema datatype parameters (every string accepted). -/
def lxAll : XsdLex := ⟨fun _ => true, fun _ => true⟩

private def E (n : String) (a : List (QName × String)) (k : List XNode) : XNode :=
  .elem (sr n) a k
private def vr (v : String) : XNode := E "variable" [(nameAttr, v)] []
private def bd (v : String) (t : XNode) : XNode := E "binding" [(nameAttr, v)] [t]
private def U (s : String) : XNode := E "uri" [] [.text s]
private def B (s : String) : XNode := E "bnode" [] [.text s]
private def L (s : String) : XNode := E "literal" [] [.text s]
private def LL (s l : String) : XNode := E "literal" [(langAttr, l)] [.text s]
private def LD (s d : String) : XNode := E "literal" [(datatypeAttr, d)] [.text s]
/-- Whitespace text between the children, as in the example files. -/
private def pad (k : List XNode) : List XNode :=
  XNode.text "\n  " :: k.flatMap (fun x => [x, XNode.text "\n  "])

/-! ### 2.3.1: the five RDF term encodings (the table) -/

theorem enc_uri : termToXml (.iri "U") = U "U" := rfl
theorem enc_literal : termToXml (.lit "S" .plain) = L "S" := rfl
theorem enc_lang : termToXml (.lit "S" (.lang "L")) = LL "S" "L" := rfl
theorem enc_typed : termToXml (.lit "S" (.typed "D")) = LD "S" "D" := rfl
theorem enc_bnode : termToXml (.bnode "I") = B "I" := rfl

/-! ### 2.2: head examples -/

/-- The first head example of 2.2. -/
def head22 : XNode :=
  E "head" [] (pad [vr "x", vr "hpage", vr "name", vr "mbox", vr "blurb"])

theorem head22_reads :
    headFromXml head22 = some ⟨["x", "hpage", "name", "mbox", "blurb"], []⟩ := by decide

/-- The `link` example of 2.2 (variables elided in the document: here, none). -/
def head22link : XNode := E "head" [] (pad [E "link" [(hrefAttr, "metadata.rdf")] []])

theorem head22link_reads :
    headFromXml head22link = some ⟨[], ["metadata.rdf"]⟩ := by decide

/-- 2.2: "link elements must appear after any variable elements": a link before a variable
is rejected by the reader and by the schema. -/
theorem link_before_variable_rejected :
    headFromXml (E "head" [] [E "link" [(hrefAttr, "m.rdf")] [], vr "x"]) = none := by decide

theorem link_before_variable_invalid :
    vHead rncFlavor sparqlNs lxAll (E "head" [] [E "link" [(hrefAttr, "m.rdf")] [], vr "x"]) = false := by
  decide

/-! ### 2.3.1: the example solution -/

/-- The document of 2.3.1 ("An example of a query solution encoded in this format"), with the
`...` after the first result removed. -/
def ex231 : XNode :=
  .elem (sr "sparql") [] (pad [
    E "head" [] (pad [vr "x", vr "hpage", vr "name", vr "age", vr "mbox", vr "friend"]),
    E "results" [] (pad [
      E "result" [] (pad [
        bd "x" (B "r2"),
        bd "hpage" (U "http://work.example.org/bob/"),
        bd "name" (LL "Bob" "en"),
        bd "age" (LD "30" "http://www.w3.org/2001/XMLSchema#integer"),
        bd "mbox" (U "mailto:bob@work.example.org")])])])

def ex231Doc : SrDoc :=
  ⟨⟨["x", "hpage", "name", "age", "mbox", "friend"], []⟩,
   .bindings [[("x", .bnode "r2"), ("hpage", .iri "http://work.example.org/bob/"),
               ("name", .lit "Bob" (.lang "en")), ("age", .lit "30" (.typed xsdInteger)),
               ("mbox", .iri "mailto:bob@work.example.org")]]⟩

theorem ex231_reads : fromXml ex231 = some ex231Doc := by decide

/-- "If, for a particular solution, a variable is unbound, no binding element for that
variable is included": `friend` is unbound in `ex231Doc`. -/
theorem ex231_friend_unbound :
    Solution.get [("x", .bnode "r2")] "friend" = none := by decide

theorem ex231_valid : xmlValid sparqlNs lxAll ex231 = true := by decide

/-! ### 2.3.2 and 3.2: boolean results -/

def ex232 : XNode :=
  .elem (sr "sparql") [] (pad [E "head" [] [], E "boolean" [] [.text "true"]])

theorem ex232_reads : fromXml ex232 = some ⟨⟨[], []⟩, .boolean true⟩ := by decide
theorem ex232_valid : xmlValid sparqlNs lxAll ex232 = true := by decide

/-- output2.srx of 3.2 (the ASK of example2.rq). -/
def output2Srx : XNode :=
  .elem (sr "sparql") [] (pad [
    E "head" [] (pad [E "link" [(hrefAttr, "example2.rq")] []]),
    E "boolean" [] [.text "true"]])

theorem output2_reads :
    fromXml output2Srx = some ⟨⟨[], ["example2.rq"]⟩, .boolean true⟩ := by decide
theorem output2_valid : xmlValid sparqlNs lxAll output2Srx = true := by decide

/-- A boolean head carrying a variable is rejected (2.2: "variable must not be present"). -/
theorem boolean_with_variable_rejected :
    fromXml (.elem (sr "sparql") [] [E "head" [] [vr "x"], E "boolean" [] [.text "true"]])
      = none := by decide

/-! ### 3.1: output.srx -/

def outputSrx : XNode :=
  .elem (sr "sparql") [] (pad [
    E "head" [] (pad [vr "x", vr "hpage", vr "name", vr "mbox", vr "age", vr "blurb",
      vr "friend", E "link" [(hrefAttr, "example.rq")] []]),
    E "results" [] (pad [
      E "result" [] (pad [
        bd "x" (B "r1"),
        bd "hpage" (U "http://work.example.org/alice/"),
        bd "name" (E "literal" [] [.text "Alice"]),
        bd "mbox" (E "literal" [] []),
        bd "friend" (B "r2"),
        bd "blurb" (LD "<p xmlns=\"http://www.w3.org/1999/xhtml\">My name is <b>alice</b></p>"
          rdfXMLLiteral)]),
      E "result" [] (pad [
        bd "x" (B "r2"),
        bd "hpage" (U "http://work.example.org/bob/"),
        bd "name" (LL "Bob" "en"),
        bd "mbox" (U "mailto:bob@work.example.org"),
        bd "age" (LD "30" xsdInteger),
        bd "friend" (B "r1")])])])

/-- The results output.srx encodes (bindings in document order). -/
def outputDoc : SrDoc :=
  ⟨⟨["x", "hpage", "name", "mbox", "age", "blurb", "friend"], ["example.rq"]⟩,
   .bindings [
     [("x", .bnode "r1"), ("hpage", .iri "http://work.example.org/alice/"),
      ("name", .lit "Alice" .plain), ("mbox", .lit "" .plain), ("friend", .bnode "r2"),
      ("blurb", .lit "<p xmlns=\"http://www.w3.org/1999/xhtml\">My name is <b>alice</b></p>"
        (.typed rdfXMLLiteral))],
     [("x", .bnode "r2"), ("hpage", .iri "http://work.example.org/bob/"),
      ("name", .lit "Bob" (.lang "en")), ("mbox", .iri "mailto:bob@work.example.org"),
      ("age", .lit "30" (.typed xsdInteger)), ("friend", .bnode "r1")]]⟩

theorem output_reads : fromXml outputSrx = some outputDoc := by decide

theorem output_valid : xmlValid sparqlNs lxAll outputSrx = true := by decide

/-- The normative schema files declare their elements in another namespace than the one the
prose of 2.1 requires of documents: with the schema's namespace, the example document of the
specification itself is invalid. -/
theorem output_invalid_in_schemaTargetNs : xmlValid schemaTargetNs lxAll outputSrx = false := by
  decide

/-- Round trip instance for the output.srx solutions (the serialiser fixes the order of
bindings to the solution's, the document files list them in another order). -/
theorem output_roundtrip : fromXml (toXml outputDoc) = some outputDoc :=
  fromXml_toXml outputDoc trivial

/-- The serialiser's output for `outputDoc` is also schema-valid. -/
theorem output_serialised_valid : xmlValid sparqlNs lxAll (toXml outputDoc) = true := by decide

/-- Reader rejects a document with wrong element order (results before head). -/
theorem results_before_head_rejected :
    fromXml (.elem (sr "sparql") [] [E "results" [] [], E "head" [] []]) = none := by decide

/-- Reader rejects a document with both `results` and `boolean`, as the schema does. -/
theorem results_and_boolean_rejected :
    fromXml (.elem (sr "sparql") [] [E "head" [] [], E "results" [] [], E "boolean" [] [.text "true"]])
      = none := by decide

/-! ### Section 2: the two schemas, and where they differ -/

/-- output.srx is valid against both normative schemas (with the prose namespace). -/
theorem output_valid_rnc : xmlValidRnc sparqlNs lxAll outputSrx = true := by decide
theorem output_valid_xsd : xmlValidXsd sparqlNs lxAll outputSrx = true := by decide
theorem output2_valid_rnc : xmlValidRnc sparqlNs lxAll output2Srx = true := by decide
theorem output2_valid_xsd : xmlValidXsd sparqlNs lxAll output2Srx = true := by decide

/-- The section 4 example: `xsi:schemaLocation` on the document element is allowed by both. -/
def ex4 : XNode :=
  .elem (sr "sparql") [(⟨xsiNs, "schemaLocation"⟩, "http://www.w3.org/2007/SPARQL/result.xsd")]
    [E "head" [] [], E "boolean" [] [.text "true"]]

theorem ex4_valid_rnc : xmlValidRnc sparqlNs lxAll ex4 = true := by decide
theorem ex4_valid_xsd : xmlValidXsd sparqlNs lxAll ex4 = true := by decide
theorem ex4_reads : fromXml ex4 = some ⟨⟨[], []⟩, .boolean true⟩ := by decide

/-- `xsi:schemaLocation` on `head`: allowed by an XML Schema processor, not by result.rnc
(which declares it on `sparql` only). -/
def xsiOnHead : XNode :=
  .elem (sr "sparql") []
    [E "head" [(⟨xsiNs, "schemaLocation"⟩, "a b")] [], E "boolean" [] [.text "true"]]

theorem xsiOnHead_rnc : xmlValidRnc sparqlNs lxAll xsiOnHead = false := by decide
theorem xsiOnHead_xsd : xmlValidXsd sparqlNs lxAll xsiOnHead = true := by decide

/-- `xsi:type` is not accepted by either checker. -/
theorem xsiType_rejected :
    xmlValid sparqlNs lxAll (.elem (sr "sparql") [(⟨xsiNs, "type"⟩, "t")]
      [E "head" [] [], E "boolean" [] [.text "true"]]) = false := by decide

/-- Whitespace inside an empty `variable` element: valid for RELAX NG, not for XML Schema. -/
def wsInVariable : XNode :=
  .elem (sr "sparql") [] [E "head" [] [E "variable" [(nameAttr, "x")] [.text " "]], E "results" [] []]

theorem wsInVariable_rnc : xmlValidRnc sparqlNs lxAll wsInVariable = true := by decide
theorem wsInVariable_xsd : xmlValidXsd sparqlNs lxAll wsInVariable = false := by decide
/-- The reader accepts it (whitespace is ignorable in element-only content). -/
theorem wsInVariable_reads : fromXml wsInVariable = some ⟨⟨["x"], []⟩, .bindings []⟩ := by decide

/-- `xml:lang` outside `xs:language`: valid for RELAX NG (`text`), not for XML Schema. -/
def badLang : XNode :=
  .elem (sr "sparql") [] [E "head" [] [vr "x"],
    E "results" [] [E "result" [] [bd "x" (LL "chat" "not a tag")]]]

theorem badLang_rnc : xmlValidRnc sparqlNs lxAll badLang = true := by decide
theorem badLang_xsd : xmlValidXsd sparqlNs lxAll badLang = false := by decide

/-- `xs:language` checks (pattern `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*`). -/
theorem lang_en : isXsLanguage "en" = true := by decide
theorem lang_en_US : isXsLanguage "en-US" = true := by decide
theorem lang_long_subtag : isXsLanguage "de-CH-1901" = true := by decide
theorem lang_nine : isXsLanguage "abcdefghi" = false := by decide
theorem lang_digit_first : isXsLanguage "1en" = false := by decide
theorem lang_trailing_dash : isXsLanguage "en-" = false := by decide
/-- xml.xsd also admits the empty string (`xml:lang=""`). -/
theorem lang_empty_xsd : xsdFlavor.langOk "" = true := by decide

/-- A `result` with the undocumented `index` attribute (Observation 3) is valid for both. -/
theorem index_attr_valid :
    xmlValid sparqlNs lxAll (.elem (sr "sparql") [] [E "head" [] [vr "x"],
      E "results" [] [E "result" [(indexAttr, "1")] [bd "x" (U "http://a")]]]) = true := by
  decide

/-! ### 2.3.2: the `xsd:boolean` lexical space (Observation 4) -/

/-- `<boolean>1</boolean>` is schema-valid and the reader takes it as `true`; `" true "` too. -/
def boolDoc (s : String) : XNode :=
  .elem (sr "sparql") [] [E "head" [] [], E "boolean" [] [.text s]]

theorem boolean_1_valid : xmlValid sparqlNs lxAll (boolDoc "1") = true := by decide
theorem boolean_1_reads : fromXml (boolDoc "1") = some ⟨⟨[], []⟩, .boolean true⟩ := by decide
theorem boolean_ws_reads : fromXml (boolDoc " true ") = some ⟨⟨[], []⟩, .boolean true⟩ := by
  decide
theorem boolean_0_reads : fromXml (boolDoc "0") = some ⟨⟨[], []⟩, .boolean false⟩ := by decide
theorem boolean_yes_invalid : xmlValid sparqlNs lxAll (boolDoc "yes") = false := by decide

/-! ### 2.2: order of the header variables -/

/-- output.srx answers example.rq, whose `SELECT ?x ?hpage ?name ?mbox ?age ?blurb ?friend`
fixes the header order. -/
theorem output_head_order :
    HeadOrderOk (.explicit ["x", "hpage", "name", "mbox", "age", "blurb", "friend"])
      outputDoc.head.vars := rfl

/-- With `SELECT *` any order of the in-scope variables is allowed. -/
theorem star_any_order : HeadOrderOk (.star ["a", "b"]) ["b", "a"] := List.Perm.swap _ _ _

/-- ... but not a different set of names. -/
theorem star_needs_same_names : ¬ HeadOrderOk (.star ["a", "b"]) ["a", "c"] := by
  intro h
  have := h.mem_iff (a := "c")
  simp at this

end Owl2Verify.SemWeb.Full.SparqlResults
