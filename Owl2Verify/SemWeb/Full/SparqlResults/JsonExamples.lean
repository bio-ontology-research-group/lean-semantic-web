import Owl2Verify.SemWeb.Full.SparqlResults.Json

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.JsonExamples

  Every example of the SPARQL 1.1 Query Results JSON Format: the SELECT result and the ASK
  result of section 2, the `vars`, `link`, `bindings` snippets of 3.1-3.2.1, the term table of
  3.2.2, the boolean snippet of 4.2, and the example of section 5.
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

private def S (s : String) : Json := .str s
private def O (kv : List (String × Json)) : Json := .obj kv
private def A (l : List Json) : Json := .arr l
private def uriT (v : String) : Json := O [("type", S "uri"), ("value", S v)]
private def litT (v : String) : Json := O [("type", S "literal"), ("value", S v)]

/-! ### 3.2.2: the term table -/

theorem tbl_iri : termToJson (.iri "I") = O [("type", S "uri"), ("value", S "I")] := rfl
theorem tbl_lit : termToJson (.lit "S" .plain) = O [("type", S "literal"), ("value", S "S")] :=
  rfl
theorem tbl_lang : termToJson (.lit "S" (.lang "L"))
    = O [("type", S "literal"), ("value", S "S"), ("xml:lang", S "L")] := rfl
theorem tbl_typed : termToJson (.lit "S" (.typed "D"))
    = O [("type", S "literal"), ("value", S "S"), ("datatype", S "D")] := rfl
theorem tbl_bnode : termToJson (.bnode "B") = O [("type", S "bnode"), ("value", S "B")] := rfl

/-! ### Section 2: SELECT example (seven books) -/

private def bookRow (n title : String) : Json :=
  O [("book", uriT ("http://example.org/book/" ++ n)), ("title", litT title)]

def ex2Select : Json :=
  O [("head", O [("vars", A [S "book", S "title"])]),
     ("results", O [("bindings", A [
       bookRow "book6" "Harry Potter and the Half-Blood Prince",
       bookRow "book7" "Harry Potter and the Deathly Hallows",
       bookRow "book5" "Harry Potter and the Order of the Phoenix",
       bookRow "book4" "Harry Potter and the Goblet of Fire",
       bookRow "book2" "Harry Potter and the Chamber of Secrets",
       bookRow "book3" "Harry Potter and the Prisoner Of Azkaban",
       bookRow "book1" "Harry Potter and the Philosopher's Stone"])])]

private def bookSol (n title : String) : Solution :=
  [("book", .iri ("http://example.org/book/" ++ n)), ("title", .lit title .plain)]

def ex2SelectDoc : SrDoc :=
  ⟨⟨["book", "title"], []⟩, .bindings [
    bookSol "book6" "Harry Potter and the Half-Blood Prince",
    bookSol "book7" "Harry Potter and the Deathly Hallows",
    bookSol "book5" "Harry Potter and the Order of the Phoenix",
    bookSol "book4" "Harry Potter and the Goblet of Fire",
    bookSol "book2" "Harry Potter and the Chamber of Secrets",
    bookSol "book3" "Harry Potter and the Prisoner Of Azkaban",
    bookSol "book1" "Harry Potter and the Philosopher's Stone"]⟩

theorem ex2Select_reads : fromJson ex2Select = some ex2SelectDoc := by decide

/-- The serialiser reproduces the example exactly (same member order). -/
theorem ex2Select_written : toJson ex2SelectDoc = ex2Select := rfl

theorem ex2Select_wf : ex2SelectDoc.WF := by
  refine ⟨trivial, ?_⟩
  intro μ hμ
  simp only [ex2SelectDoc, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

/-! ### Section 2: ASK example -/

def ex2Ask : Json := O [("head", O []), ("boolean", .bool true)]

theorem ex2Ask_reads : fromJson ex2Ask = some ⟨⟨[], []⟩, .boolean true⟩ := by decide
theorem ex2Ask_written : toJson ⟨⟨[], []⟩, .boolean true⟩ = ex2Ask := rfl

/-! ### 3.1, 3.2.1, 4.1.1, 4.2: snippets -/

/-- 3.1.1 `"vars" : [ "book" , "title" ]` and 3.1.2
`"link" : [ "http://example/dataset/metadata.ttl" ]` together. -/
def ex31Head : Json :=
  O [("vars", A [S "book", S "title"]), ("link", A [S "http://example/dataset/metadata.ttl"])]

theorem ex31_reads :
    fromJson (O [("head", ex31Head), ("results", O [("bindings", A [])])])
      = some ⟨⟨["book", "title"], ["http://example/dataset/metadata.ttl"]⟩, .bindings []⟩ := by
  decide

/-- 3.2.1: "If the query returns no solutions, an empty array is used." -/
theorem empty_bindings :
    toJson ⟨⟨["a"], []⟩, .bindings []⟩
      = O [("head", O [("vars", A [S "a"])]), ("results", O [("bindings", A [])])] := rfl

/-- 4.1.1: an ASK result with a `link`. -/
theorem ask_link :
    fromJson (O [("head", O [("link", A [S "http://example/dataset/metadata.ttl"])]),
                 ("boolean", .bool false)])
      = some ⟨⟨[], ["http://example/dataset/metadata.ttl"]⟩, .boolean false⟩ := by decide

/-- 3.2.1: a variable that is unbound in a solution is absent from the object. -/
theorem unbound_absent :
    solutionToJson [("a", .iri "x")] = O [("a", uriT "x")] := rfl

/-! ### Section 5: the example -/

def ex5 : Json :=
  O [("head", O [("link", A [S "http://www.w3.org/TR/rdf-sparql-XMLres/example.rq"]),
                 ("vars", A [S "x", S "hpage", S "name", S "mbox", S "age", S "blurb",
                             S "friend"])]),
     ("results", O [("bindings", A [
       O [("x", O [("type", S "bnode"), ("value", S "r1")]),
          ("hpage", uriT "http://work.example.org/alice/"),
          ("name", litT "Alice"),
          ("mbox", litT ""),
          ("blurb", O [("datatype", S "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral"),
                       ("type", S "literal"),
                       ("value", S "<p xmlns=\"http://www.w3.org/1999/xhtml\">My name is <b>alice</b></p>")]),
          ("friend", O [("type", S "bnode"), ("value", S "r2")])],
       O [("x", O [("type", S "bnode"), ("value", S "r2")]),
          ("hpage", uriT "http://work.example.org/bob/"),
          ("name", O [("type", S "literal"), ("value", S "Bob"), ("xml:lang", S "en")]),
          ("mbox", uriT "mailto:bob@work.example.org"),
          ("friend", O [("type", S "bnode"), ("value", S "r1")])]])])]

def ex5Doc : SrDoc :=
  ⟨⟨["x", "hpage", "name", "mbox", "age", "blurb", "friend"],
    ["http://www.w3.org/TR/rdf-sparql-XMLres/example.rq"]⟩, .bindings [
    [("x", .bnode "r1"), ("hpage", .iri "http://work.example.org/alice/"),
     ("name", .lit "Alice" .plain), ("mbox", .lit "" .plain),
     ("blurb", .lit "<p xmlns=\"http://www.w3.org/1999/xhtml\">My name is <b>alice</b></p>"
       (.typed rdfXMLLiteral)),
     ("friend", .bnode "r2")],
    [("x", .bnode "r2"), ("hpage", .iri "http://work.example.org/bob/"),
     ("name", .lit "Bob" (.lang "en")), ("mbox", .iri "mailto:bob@work.example.org"),
     ("friend", .bnode "r1")]]⟩

theorem ex5_reads : fromJson ex5 = some ex5Doc := by decide

theorem ex5_roundtrip : fromJson (toJson ex5Doc) = some ex5Doc := fromJson_toJson _ trivial

theorem ex5_wf : ex5Doc.WF := by
  refine ⟨trivial, ?_⟩
  intro μ hμ
  simp only [ex5Doc, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem ex5_conforms : JsonConforms ex5 := ⟨ex5Doc, ex5_reads, ex5_wf.jsonWF, by decide⟩

theorem ex2Select_conforms : JsonConforms ex2Select :=
  ⟨ex2SelectDoc, ex2Select_reads, ex2Select_wf.jsonWF, by decide⟩
theorem ex2Ask_conforms : JsonConforms ex2Ask :=
  ⟨⟨⟨[], []⟩, .boolean true⟩, ex2Ask_reads, trivial, by decide⟩

/-! ### Review corrections -/

/-- Section 4.1 does not forbid `vars` in an ASK head (review NSPF-39): the reader accepts such
a document and keeps the names. -/
theorem ask_with_vars_reads :
    fromJson (O [("head", O [("vars", A [S "x"])]), ("boolean", .bool true)])
      = some ⟨⟨["x"], []⟩, .boolean true⟩ := by decide

theorem ask_with_vars_conforms :
    JsonConforms (O [("head", O [("vars", A [S "x"])]), ("boolean", .bool true)]) :=
  ⟨⟨⟨["x"], []⟩, .boolean true⟩, ask_with_vars_reads, trivial, by decide⟩

/-- Extra members of the top-level object are allowed (section 2: "Other keys ... may be
present in the JSON Results Object") ... -/
theorem extra_top_key_conforms :
    JsonConforms (O [("head", O []), ("boolean", .bool true), ("x-extra", .null)]) :=
  ⟨⟨⟨[], []⟩, .boolean true⟩, by decide, trivial, by decide⟩

/-- ... but the `results` object has "a single key, "bindings"" (3.2): an extra member there is
read (the reader is lenient, as deployed readers are) but does not conform. -/
def extraResultsKey : Json :=
  O [("head", O [("vars", A [S "x"])]),
     ("results", O [("distinct", .bool false), ("bindings", A [])])]

theorem extraResultsKey_reads :
    fromJson extraResultsKey = some ⟨⟨["x"], []⟩, .bindings []⟩ := by decide
theorem extraResultsKey_not_single : resultsSingleKey extraResultsKey = false := by decide

/-! ### Test suite: W3C rdf-tests `sparql/sparql11/json-res` (hand-transcribed) -/

private def tLit (v d : String) : Json :=
  O [("datatype", S d), ("type", S "literal"), ("value", S v)]
private def ex (s : String) : String := "http://example.org/" ++ s

/-- jsonres01.srj (`SELECT * WHERE { ?s ?p ?o }`, data.ttl). -/
def jsonres01 : Json :=
  O [("head", O [("vars", A [S "s", S "p", S "o"])]),
     ("results", O [("bindings", A [
       O [("s", uriT (ex "s1")), ("p", uriT (ex "p1")), ("o", uriT (ex "s2"))],
       O [("s", uriT (ex "s2")), ("p", uriT (ex "p2")), ("o", litT "foo")],
       O [("s", uriT (ex "s3")), ("p", uriT (ex "p2")), ("o", litT "bar")],
       O [("s", uriT (ex "s4")), ("p", uriT (ex "p4")), ("o", tLit "4" xsdInteger)],
       O [("s", uriT (ex "s5")), ("p", uriT (ex "p5")), ("o", tLit "5" xsdDecimal)],
       O [("s", uriT (ex "s6")), ("p", uriT (ex "p6")), ("o", O [("type", S "bnode"), ("value", S "b0")])]])])]

/-- The solutions of jsonres01, as the query over data.ttl gives them. -/
def jsonres01Doc : SrDoc :=
  ⟨⟨["s", "p", "o"], []⟩, .bindings [
    [("s", .iri (ex "s1")), ("p", .iri (ex "p1")), ("o", .iri (ex "s2"))],
    [("s", .iri (ex "s2")), ("p", .iri (ex "p2")), ("o", .lit "foo" .plain)],
    [("s", .iri (ex "s3")), ("p", .iri (ex "p2")), ("o", .lit "bar" .plain)],
    [("s", .iri (ex "s4")), ("p", .iri (ex "p4")), ("o", .lit "4" (.typed xsdInteger))],
    [("s", .iri (ex "s5")), ("p", .iri (ex "p5")), ("o", .lit "5" (.typed xsdDecimal))],
    [("s", .iri (ex "s6")), ("p", .iri (ex "p6")), ("o", .bnode "b0")]]⟩

theorem jsonres01_reads : fromJson jsonres01 = some jsonres01Doc := by decide

/-- data.ttl has `:s3 :p2 "bar"^^xsd:string`; the expected result writes it as a simple literal.
The two are the same term only under RDF 1.1 (`Term.rdf11`, Observation 6). -/
theorem jsonres01_bar_rdf11 :
    Term.Rdf11Eq (.lit "bar" (.typed xsdString)) (.lit "bar" .plain) := by
  unfold Term.Rdf11Eq; decide

/-- jsonres02.srj (OPTIONAL: `p2`, `o2` unbound in all but the first row); its first two of six
solutions (the other four are those of jsonres01). -/
def jsonres02 : Json :=
  O [("head", O [("vars", A [S "s", S "p", S "o", S "p2", S "o2"])]),
     ("results", O [("bindings", A [
       O [("s", uriT (ex "s1")), ("p", uriT (ex "p1")), ("o", uriT (ex "s2")),
          ("p2", uriT (ex "p2")), ("o2", litT "foo")],
       O [("s", uriT (ex "s2")), ("p", uriT (ex "p2")), ("o", litT "foo")]])])]

theorem jsonres02_reads :
    fromJson jsonres02 = some ⟨⟨["s", "p", "o", "p2", "o2"], []⟩, .bindings [
      [("s", .iri (ex "s1")), ("p", .iri (ex "p1")), ("o", .iri (ex "s2")),
       ("p2", .iri (ex "p2")), ("o2", .lit "foo" .plain)],
      [("s", .iri (ex "s2")), ("p", .iri (ex "p2")), ("o", .lit "foo" .plain)]]⟩ := by decide

/-- jsonres03.srj and jsonres04.srj (ASK, true and false). -/
theorem jsonres03_reads :
    fromJson (O [("head", O []), ("boolean", .bool true)]) = some ⟨⟨[], []⟩, .boolean true⟩ := by
  decide
theorem jsonres04_reads :
    fromJson (O [("head", O []), ("boolean", .bool false)]) = some ⟨⟨[], []⟩, .boolean false⟩ := by
  decide

end Owl2Verify.SemWeb.Full.SparqlResults
