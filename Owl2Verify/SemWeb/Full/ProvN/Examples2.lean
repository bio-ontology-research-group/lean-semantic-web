import Owl2Verify.SemWeb.Full.ProvN.Examples1

/-!
  Owl2Verify.SemWeb.Full.ProvN.Examples2

  PROV-N Examples 29-38 (§3.4-§3.7.3) and the IRIs the examples state in their comments.  All checks by `decide +kernel`.
-/

namespace Owl2Verify.SemWeb.Full.ProvN

/-- Example 29: a bundle with its own namespace declaration and a comment. -/
def ex29 : String := "bundle ex:author-view
  prefix ex  <http://example.org/>
  agent(ex:Paolo,   [ prov:type='prov:Person' ])
  agent(ex:Simon,   [ prov:type='prov:Person' ])
  //...
endBundle"

/-- Example 29 is a bundle with identifier `ex:author-view` ("the name of the bundle") and two
agents of type prov:Person. -/
theorem example29 :
    ((parseBundle ex29).map (fun b =>
      (b.id, b.expressions.length,
       b.expressions.all (fun e => (e.toStmt.map (Stmt.isAgentOfType "Person")) == some true))))
      = some (exq "author-view", 2, true) := by decide +kernel

/-- Example 29 in a document: the bundle identifier and its agents resolve with respect to the
bundle's own declaration (§3.4.1). -/
theorem example29_in_document :
    acceptDocument ("document\n" ++ ex29 ++ "\nendDocument") = true := by decide +kernel

/-- Example 30: the bundle described as an entity of type prov:Bundle. -/
theorem example30 :
    ((parseStmt "entity(ex:author-view,   [ prov:type='prov:Bundle' ])").map
      (Stmt.isEntityOfType "Bundle")) = some true := by decide +kernel

/-- Example 31: "tr:WD-prov-dm-20111215 is alternate for ex:alternate-20111215". -/
theorem example31 :
    parseStmt "alternateOf(tr:WD-prov-dm-20111215,ex:alternate-20111215)" =
      some (.alternate ⟨some "tr", "WD-prov-dm-20111215"⟩ (exq "alternate-20111215")) := by
  decide +kernel

/-- Example 32: "tr:WD-prov-dm-20111215 is a specialization of tr:prov-dm". -/
theorem example32 :
    parseStmt "specializationOf(tr:WD-prov-dm-20111215,tr:prov-dm)" =
      some (.specialization ⟨some "tr", "WD-prov-dm-20111215"⟩ ⟨some "tr", "prov-dm"⟩) := by
  decide +kernel

/-- Example 33: a collection and an empty collection. -/
theorem example33 :
    ((parseStmts "entity(ex:col1,   [ prov:type='prov:Collection' ])
  entity(ex:col2,   [ prov:type='prov:EmptyCollection' ])").map
      (fun ss => ss.map (fun s => (s.isEntityOfType "Collection", s.isEntityOfType "EmptyCollection"))))
      = some [(true, false), (false, true)] := by decide +kernel

/-- Example 34: "ex:c is the identifier for the collection whose membership is stated, and
ex:e1 and ex:e2 are the entities that are members", with end-of-line comments. -/
theorem example34 :
    parseStmts "   hadMember(ex:c, ex:e1)   // ex:c contained ex:e1
   hadMember(ex:c, ex:e2)   // ex:c contained ex:e2 " =
      some [.membership (exq "c") (exq "e1"), .membership (exq "c") (exq "e2")] := by
  decide +kernel

/-- Example 35. -/
def ex35 : String := "document
  prefix bbc <http://www.bbc.co.uk/>
  prefix bbcNews <http://www.bbc.co.uk/news/>

  entity(bbc:)                          // bbc site itself
  entity(bbc:news/)                     // bbc news
  entity(bbc:news/world-asia-17507976)  // a given news article

  entity(bbcNews:)                      // an alternative way of referring to the bbc news site

endDocument"

/-- IRIs of the identifiers of the toplevel entity expressions of a document. -/
def entityIRIs (d : Document) : List (Option String) :=
  d.expressions.filterMap (fun e => match e with
    | .entity id _ => some (id.toIRI (documentEnv d))
    | _ => none)

/-- Example 35: the document is acceptable, and `bbc:news/` and `bbcNews:` denote the same IRI
("an alternative way of referring to the bbc news site"). -/
theorem example35 :
    ((parseDocument ex35).map (fun d => (d.wf, entityIRIs d))) =
      some (true, [some "http://www.bbc.co.uk/", some "http://www.bbc.co.uk/news/",
            some "http://www.bbc.co.uk/news/world-asia-17507976", some "http://www.bbc.co.uk/news/"])
    := by decide +kernel

/-- Example 36. -/
def ex36 : String := "document
  default <http://example.org/2/>
  prefix ex <http://example.org/1/>

  entity(ex:a)     //  corresponds to IRI http://example.org/1/a
  entity(ex:a/)    //  corresponds to IRI http://example.org/1/a/
  entity(ex:a/b)   //  corresponds to IRI http://example.org/1/a/b
  entity(b)        //  corresponds to IRI http://example.org/2/b
  entity(ex:1234)  //  corresponds to IRI http://example.org/1/1234
  entity(4567)     //  corresponds to IRI http://example.org/2/4567
  entity(c/)       //  corresponds to IRI http://example.org/2/c/
  entity(ex:/)     //  corresponds to IRI http://example.org/1//
endDocument"

/-- Example 36: the IRIs stated in its comments. -/
theorem example36 :
    ((parseDocument ex36).map (fun d => (d.wf, entityIRIs d))) =
      some (true, [some "http://example.org/1/a", some "http://example.org/1/a/",
            some "http://example.org/1/a/b", some "http://example.org/2/b",
            some "http://example.org/1/1234", some "http://example.org/2/4567",
            some "http://example.org/2/c/", some "http://example.org/1//"]) := by decide +kernel

/-- Example 37 as published: `prefix ex ...` comes before `default ...`, which production [45]
does not allow (a defaultNamespaceDeclaration can only come first).  The document is rejected
by the grammar. -/
def ex37 : String := "document
  prefix ex <http://example.org/>
  default <http://example.org/default>

  entity(ex:foo?a\\=1)            // corresponds to IRI http://example.org/foo?a=1
  entity(ex:\\-)                  // corresponds to IRI http://example.org/-
  entity(ex:?fred\\=fish%20soup)  // corresponds to IRI http://example.org/?fred=fish%20soup

  used(-;a1,e1,-)                // identifier not specified for usage
  used(\\-;a1,e1,-)               // usage identifier corresponds to http://example.org/default-
endDocument"

theorem example37_rejected_by_45 : parseDocument ex37 = none := by decide +kernel

/-- Example 37 with the two declarations swapped (the only change): accepted, and the IRIs of
its comments hold; the first usage has no identifier, the second has the identifier `\-`
whose IRI is http://example.org/default-. -/
def ex37swapped : String := "document
  default <http://example.org/default>
  prefix ex <http://example.org/>

  entity(ex:foo?a\\=1)            // corresponds to IRI http://example.org/foo?a=1
  entity(ex:\\-)                  // corresponds to IRI http://example.org/-
  entity(ex:?fred\\=fish%20soup)  // corresponds to IRI http://example.org/?fred=fish%20soup

  used(-;a1,e1,-)                // identifier not specified for usage
  used(\\-;a1,e1,-)               // usage identifier corresponds to http://example.org/default-
endDocument"

/-- Identifiers of the usage statements of a document, as IRIs. -/
def usageIdIRIs (d : Document) : List (Option (Option String)) :=
  d.expressions.filterMap (fun e => match e.toStmt with
    | some (.usage id _ _ _ _) => some (id.map (QName.toIRI (documentEnv d)))
    | _ => none)

theorem example37_swapped :
    ((parseDocument ex37swapped).map (fun d => (d.wf, entityIRIs d, usageIdIRIs d))) =
      some (true, [some "http://example.org/foo?a=1", some "http://example.org/-",
            some "http://example.org/?fred=fish%20soup"],
            [none, some (some "http://example.org/default-")]) := by decide +kernel

/-- Example 38: `"abc" %% xsd:string` and `"abc"` are the same value; `"ex:value" %%
prov:QUALIFIED_NAME` and `'ex:value'` are the same value.  For integers the example pairs
`"1234" %% xsd:integer` with `1234`, but §3.7.3 makes INT_LITERAL sugar for xsd:int, so under
the normative text the two values differ in datatype.  See Observations. -/
theorem example38 :
    (parseLiteral "\"abc\" %% xsd:string").map Literal.toValue =
      (parseLiteral "\"abc\"").map Literal.toValue ∧
    (parseLiteral "\"ex:value\" %% prov:QUALIFIED_NAME").map Literal.toValue =
      (parseLiteral "'ex:value'").map Literal.toValue ∧
    (parseLiteral "\"1234\" %% xsd:integer").map Literal.toValue = some ⟨"1234", xsdQ "integer", none⟩ ∧
    (parseLiteral "1234").map Literal.toValue = some ⟨"1234", xsdQ "int", none⟩ ∧
    (parseLiteral "-1234").map Literal.toValue = some ⟨"-1234", xsdQ "int", none⟩ ∧
    (parseLiteral "\"-1234\" %% xsd:integer").isSome = true := by decide +kernel

end Owl2Verify.SemWeb.Full.ProvN
