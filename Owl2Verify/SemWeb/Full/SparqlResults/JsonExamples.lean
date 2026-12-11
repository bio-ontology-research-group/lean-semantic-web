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

theorem ex5_conforms : JsonConforms ex5 := ⟨ex5Doc, ex5_reads, ex5_wf⟩

end Owl2Verify.SemWeb.Full.SparqlResults
