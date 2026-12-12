import Owl2Verify.SemWeb.Full.ProvN.Examples2

/-!
  Owl2Verify.SemWeb.Full.ProvN.Examples3

  PROV-N Examples 39-46, the Table 2 examples of §3.7.5, namespace and document-order rules,
  comments, escapes and the media type.  All checks by `decide +kernel`.
-/

namespace Owl2Verify.SemWeb.Full.ProvN

/-- Example 39: "the string "abc", the string (in French) "bonjour", the integer number 1, and
the IRI "http://example.org/foo""; "the floating point number 1.01 and the boolean true". -/
theorem example39 :
    parseLiteral "\"abc\"" = some (.str "abc" none) ∧
    parseLiteral "\"bonjour\"@fr" = some (.str "bonjour" (some "fr")) ∧
    parseLiteral "\"1\" %% xsd:integer" = some (.typed "1" (xsdQ "integer")) ∧
    parseLiteral "\"http://example.org/foo\" %% xsd:anyURI" =
      some (.typed "http://example.org/foo" (xsdQ "anyURI")) ∧
    parseLiteral "\"1.01\" %% xsd:float" = some (.typed "1.01" (xsdQ "float")) ∧
    parseLiteral "\"true\" %% xsd:boolean" = some (.typed "true" (xsdQ "boolean")) := by
  decide +kernel

/-- Example 40: "The agent ag is a person (type: prov:Person), whereas the entity pl is a plan
(type: prov:Plan)." -/
theorem example40 :
    ((parseStmts "agent(ag,  [ prov:type='prov:Person' ])\nentity(pl, [ prov:type='prov:Plan' ])").map
      (fun ss => ss.map (fun s => (s.isAgentOfType "Person", s.isEntityOfType "Plan"))))
      = some [(true, false), (false, true)] := by decide +kernel

/-- Example 41: "The third argument in the following usage expression is a time instance,
namely 4pm on 2011-11-16." -/
theorem example41 :
    parseStmt "used(ex:act2, ar3:0111, 2011-11-16T16:00:00)" =
      some (.usage none (exq "act2") (some ⟨some "ar3", "0111"⟩) (some "2011-11-16T16:00:00") [])
    := by decide +kernel

/-- Example 42: "declares three namespaces, one default, and two with explicit prefixes ex1 and
ex2" (the elided `...` part of the example is left out). -/
theorem example42 :
    parseNamespaceDeclarations "default <http://example.org/0/>
  prefix ex1 <http://example.org/1/>
  prefix ex2 <http://example.org/2/>" =
      some [.default "http://example.org/0/", .pfx "ex1" "http://example.org/1/",
            .pfx "ex2" "http://example.org/2/"] ∧
    acceptDocument "document
  default <http://example.org/0/>
  prefix ex1 <http://example.org/1/>
  prefix ex2 <http://example.org/2/>
endDocument" = true := by decide +kernel

/-- Example 43. -/
def ex43 : String := "document
  default <http://example.org/1/>
  entity(e001)                             // IRI: http://example.org/1/e001

  bundle e001                              // IRI: http://example.org/2/e001
    default <http://example.org/2/>
    entity(e001)                           // IRI: http://example.org/2/e001
  endBundle
endDocument"

/-- IRIs of the bundle identifiers and of the entity identifiers inside the bundles. -/
def bundleIRIs (d : Document) : List (Option String × List (Option String)) :=
  d.bundles.map (fun b => (b.id.toIRI (bundleEnv d b),
    b.expressions.filterMap (fun e => match e with
      | .entity id _ => some (id.toIRI (bundleEnv d b))
      | _ => none)))

/-- Example 43: "the occurrence of e001 directly occurring in the document refers to that
namespace ... In that bundle, the occurrences of e001, including the bundle name, refer to the
latest default namespace." -/
theorem example43 :
    ((parseDocument ex43).map (fun d => (d.wf, entityIRIs d, bundleIRIs d))) =
      some (true, [some "http://example.org/1/e001"],
            [(some "http://example.org/2/e001", [some "http://example.org/2/e001"])]) := by
  decide +kernel

/-- Example 44. -/
def ex44 : String := "document
  prefix ex <http://example.org/1/>
  entity(ex:e001)                            // IRI: http://example.org/1/e001

  bundle b
    entity(ex:001)                           // IRI: http://example.org/1/e001
  endBundle
endDocument"

/-- Example 44: the document-level `ex` prefix is in scope inside the bundle.  The bundle's
entity is written `ex:001`, so its IRI is http://example.org/1/001, not the
http://example.org/1/e001 of the comment (see Observations).  The bundle identifier `b` has no
prefix and neither the bundle nor the document declares a default namespace, so `b` does not
resolve and the document violates §3.7.1 ("In the absence of prefix, the qualified name belongs
to the default namespace"). -/
theorem example44 :
    ((parseDocument ex44).map (fun d => (d.wf, entityIRIs d, bundleIRIs d))) =
      some (false, [some "http://example.org/1/e001"], [(none, [some "http://example.org/1/001"])]) := by
  decide +kernel

/-- Example 45. -/
def ex45 : String := "document
  default <http://anotherexample.org/>
  prefix ex <http://example.org/>

  entity(e2, [ prov:type=\"File\", ex:path=\"/shared/crime.txt\", ex:creator=\"Alice\",
               ex:content=\"There was a lot of crime in London last month.\"])
  activity(a1, 2011-11-16T16:05:00, -, [prov:type=\"edit\"])
  wasGeneratedBy(e2, a1, -, [ex:fct=\"save\"])
  wasAssociatedWith(a1, ag2, -, [prov:role=\"author\"])
  agent(ag2, [ prov:type='prov:Person', ex:name=\"Bob\" ])

endDocument"

/-- Example 45: "The following document contains expressions related to the provenance of
entity e2": accepted; five statements. -/
theorem example45 :
    ((parseDocument ex45).map (fun d => (d.wf, d.toDM.descriptions.length))) = some (true, 5) := by
  decide +kernel

/-- Example 46, first form: a dictionary-membership extension expression with a set of pairs. -/
def ex46a : String :=
  "dictExt:hadMembers(mId; d, {(\"k1\",e1), (\"k2\",e2), (\"k3\",e3)}, [])"

/-- Example 46, second form, with nested extensibility expressions. -/
def ex46b : String := "dictExt:hadMembers(mid; d, dictExt:set(dictExt:pair(\"k1\",e1),
                                         dictExt:pair(\"k2\",e2),
                                         dictExt:pair(\"k3\",e3)),
                            [dictExt:uniqueKeys=\"true\"])"

/-- Example 46: both forms are extensibility expressions with predicate `dictExt:hadMembers`
and two arguments; they have no PROV-DM statement. -/
theorem example46a :
    (match parseExpression ex46a with
     | some e@(.extensibility x) =>
         x.name == ⟨some "dictExt", "hadMembers"⟩ && x.args.length == 2 && e.toStmt.isNone
     | _ => false) = true := by decide +kernel

theorem example46b :
    (match parseExpression ex46b with
     | some e@(.extensibility x) =>
         x.name == ⟨some "dictExt", "hadMembers"⟩ && x.args.length == 2 && e.toStmt.isNone
     | _ => false) = true := by decide +kernel

/-- Example 46 precedes each expression by the declaration `prefix dictExt <...>`. -/
theorem example46_prefix :
    parseNamespaceDeclarations "prefix dictExt <http://example.org/dictionaries#>" =
      some [.pfx "dictExt" "http://example.org/dictionaries#"] := by decide +kernel

/-- §3.7.5 Table 2: every example of "syntactically correct but unacceptable forms" parses as
the named expression and violates its additional semantic rule (in three parts). -/
theorem table2_examples_1 :
    ["wasGeneratedBy(e2, -, -)", "wasGeneratedBy(-; e2, -, -)", "used(a2, -, -)",
     "used(-; a2, -, -)"].all
      (fun s => ((parseStmt s).map Stmt.table2Ok) == some false) = true := by decide +kernel

theorem table2_examples_2 :
    ["wasStartedBy(e2, -, -, -)", "wasStartedBy(-; e2, -, -, -)",
     "wasEndedBy(e2, -, -, -)", "wasEndedBy(-; e2, -, -, -)"].all
      (fun s => ((parseStmt s).map Stmt.table2Ok) == some false) = true := by decide +kernel

theorem table2_examples_3 :
    ["wasInvalidatedBy(e2, -, -)", "wasInvalidatedBy(-; e2, -, -)", "wasAssociatedWith(a, -, -)",
     "wasAssociatedWith(-; a, -, -)"].all
      (fun s => ((parseStmt s).map Stmt.table2Ok) == some false) = true := by decide +kernel


/-- §3.7.5: an empty attribute list does not count as present ("Lack of attributes can be
equivalently expressed by omitting the list, or by using an empty list"), a non-empty one
does. -/
theorem table2_attributes :
    ((parseStmt "wasGeneratedBy(e2, -, -, [])").map Stmt.table2Ok) = some false ∧
    ((parseStmt "wasGeneratedBy(e2, -, -, [ex:a=1])").map Stmt.table2Ok) = some true := by
  decide +kernel

/-- §3.7.4: a set of declarations must not re-declare a prefix, nor declare `prov` or `xsd`;
a bundle may re-declare a document prefix. -/
theorem namespace_rules :
    acceptDocument "document prefix ex <http://a/> prefix ex <http://b/> endDocument" = false ∧
    acceptDocument "document prefix prov <http://a/> endDocument" = false ∧
    acceptDocument "document prefix xsd <http://a/> endDocument" = false ∧
    acceptDocument "document prefix ex <http://a/> bundle ex:b prefix ex <http://b/> entity(ex:e) endBundle endDocument" = true ∧
    acceptDocument "document entity(ex:e) endDocument" = false := by decide +kernel

/-- §3.4.1 "Bundles cannot be nested": a bundle inside a bundle is not a document. -/
theorem bundles_not_nested :
    recogniseDocument "document bundle ex:a bundle ex:b endBundle endBundle endDocument" = false ∧
    recogniseDocument "document bundle ex:a endBundle bundle ex:b endBundle endDocument" = true := by
  decide +kernel

/-- [1]: expressions come before bundles in a document. -/
theorem document_order :
    recogniseDocument "document bundle ex:a endBundle entity(ex:e) endDocument" = false := by
  decide +kernel

/-- §5 conformance on the examples: the recogniser for expressions accepts both forms of
Example 46 (which match [49]). -/
theorem extensibility_compliance_examples :
    recogniseExpression ex46a = true ∧ recogniseExpression ex46b = true := by decide +kernel

/-- §2.6: block comments are white space, also inside an expression. -/
theorem comments_as_whitespace :
    parseStmt "entity(/* comment */ e1 /* another */)" = some (.entity (nq "e1") []) := by
  decide +kernel

/-- §6: `\u` escapes are decoded before parsing. -/
theorem uescape_example :
    parseStmt "entity(e\\u0031)" = some (.entity (nq "e1") []) := by decide +kernel

/-- §6 media type. -/
theorem media_type :
    provnMediaType.typeName ++ "/" ++ provnMediaType.subtypeName = "text/provenance-notation" ∧
    charsetOk [("charset", "utf-8")] = true ∧ charsetOk [("charset", "ISO-8859-1")] = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ProvN
