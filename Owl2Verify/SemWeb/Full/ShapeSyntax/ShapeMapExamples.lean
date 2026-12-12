import Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMapGrammar

/-!
  Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMapExamples

  The examples of ShapeMap Structure and Language (13 July 2017) as checks, plus small checks of
  the Sec. 3 conditions and of the Sec. 4 resolution.  Expected values are read off the
  document's text (what it says each example is), not off the code.
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
namespace ShapeMap

/-! ## Example 1 (Sec. 3): invalid ShapeMaps — duplicate nodeSelector/shapeLabel pairs -/

/-- Example 1, first JSON text, verbatim.  The strings lack their closing quotes. -/
def ex1aVerbatim : String :=
  "[\n  { \"nodeSelector\": \"<http://data.example/node1>,\n    \"shapeLabel\": \"<http://schema.example/Shape2>,\n    \"status\": \"nonconformant\" },\n  { \"nodeSelector\": \"<http://data.example/node1>,\n    \"shapeLabel\": \"<http://schema.example/Shape2> }\n]"

/-- Example 1, second JSON text, verbatim. -/
def ex1bVerbatim : String :=
  "[\n  { \"nodeSelector\": \"<http://data.example/node1>,\n    \"shapeLabel\": \"<http://schema.example/Shape2> },\n  { \"nodeSelector\": \"<http://data.example/node1>,\n    \"shapeLabel\": \"<http://schema.example/Shape2> }\n]"

/-- As printed, neither text of Example 1 is JSON (Observation 1). -/
theorem ex1a_verbatim_not_json : parseJson ex1aVerbatim = none := by decide +kernel
theorem ex1b_verbatim_not_json : parseJson ex1bVerbatim = none := by decide +kernel

/-- Example 1, first text, with the closing quotes supplied. -/
def ex1a : String :=
  "[\n  { \"nodeSelector\": \"<http://data.example/node1>\",\n    \"shapeLabel\": \"<http://schema.example/Shape2>\",\n    \"status\": \"nonconformant\" },\n  { \"nodeSelector\": \"<http://data.example/node1>\",\n    \"shapeLabel\": \"<http://schema.example/Shape2>\" }\n]"

/-- Example 1, second text, with the closing quotes supplied. -/
def ex1b : String :=
  "[\n  { \"nodeSelector\": \"<http://data.example/node1>\",\n    \"shapeLabel\": \"<http://schema.example/Shape2>\" },\n  { \"nodeSelector\": \"<http://data.example/node1>\",\n    \"shapeLabel\": \"<http://schema.example/Shape2>\" }\n]"

/-- "This JSON ShapeMap would not be valid as it has two entries for a nodeSelector/shapeLabel
    pair": it reads as two associations, and fails the uniqueness condition. -/
theorem ex1a_invalid :
    (parseJsonShapeMap .cg2017 ex1a).map List.length = some 2 ∧
    (parseJsonShapeMap .cg2017 ex1a).map (valid false) = some false := by decide +kernel

/-- "the first asserts that node1 does not conform to Shape2; the second has no status and so
    asserts the default which is that it does conform." -/
theorem ex1a_statuses :
    (parseJsonShapeMap .cg2017 ex1a).map (·.map ShapeAssociation.effectiveStatus) =
      some [.nonconformant, .conformant] := by decide +kernel

/-- "The following example is also invalid because it has duplicates even though they do not
    conflict". -/
theorem ex1b_invalid :
    (parseJsonShapeMap .cg2017 ex1b).map (valid false) = some false := by decide +kernel

/-- Removing the duplicate gives a valid map. -/
theorem ex1_single_valid :
    (parseJsonShapeMap .cg2017
      "[{\"nodeSelector\": \"<http://data.example/node1>\", \"shapeLabel\": \"<http://schema.example/Shape2>\"}]").map
      (valid false) = some true := by decide +kernel

/-! ## Example 2 (Sec. 5): simple fixed ShapeMap -/

/-- Example 2, verbatim (note the trailing comma). -/
def ex2Verbatim : String :=
  "# a simple nodeSelector/shapeLabel pair\n<http://data.example/#n1> @ <http://data.example/#S2>,"

/-- Grammar [1] has no trailing comma, so Example 2 as printed does not parse
    (Observation 3). -/
theorem ex2_verbatim_rejected :
    parse .cg2017 ex2Verbatim = none ∧ parse .editorsDraft ex2Verbatim = none := by decide +kernel

/-- Example 2 without the trailing comma: one association n1@S2, a fixed ShapeMap, compliant. -/
theorem ex2_fixed :
    (parse .cg2017 "# a simple nodeSelector/shapeLabel pair\n<http://data.example/#n1> @ <http://data.example/#S2>").map
      (·.map ShapeAssociation.key) =
      some [(.node (.iri "http://data.example/#n1"), .iri "http://data.example/#S2")] := by
  decide +kernel

theorem ex2_isFixed :
    (parse .cg2017 "<http://data.example/#n1> @ <http://data.example/#S2>").map isFixed = some true ∧
    complies .cg2017 "<http://data.example/#n1> @ <http://data.example/#S2>" = true := by decide +kernel

/-! ## Example 3 (Sec. 5): query ShapeMap with four shape associations -/

def ex3 : String :=
  "# Validate a simple nodeSelector/shapeLabel pair.\n<http://data.example/#n1> @ <http://data.example/#S2>,\n# Validate a literal as S3.\n\"chat\"@en-fr@<http://...S3>,\n# validate everything with type Some/Type as the START shape.\n{FOCUS a <http://schema.example/Some/Type>}@START,\n# Validate all objects of p3.\n{_ <http://...p3> FOCUS}@START"

/-- The four shape associations the text of Sec. 5 describes for Example 3. -/
def ex3Expected : ShapeMapT :=
  [ { nodeSelector := .node (.iri "http://data.example/#n1"), shapeLabel := .iri "http://data.example/#S2" },
    { nodeSelector := .node (.lit "chat" (rdfNs "langString") (some "en-fr")), shapeLabel := .iri "http://...S3" },
    { nodeSelector := .pattern (TriplePattern.mk .focus (rdfNs "type")
        (.term (.iri "http://schema.example/Some/Type"))), shapeLabel := .start },
    { nodeSelector := .pattern (TriplePattern.mk .wildcard "http://...p3" .focus),
      shapeLabel := .start } ]

/-- Under the 2017 grammar, `a` is not allowed in the predicate position of [6], so Example 3
    does not parse (Observation 2). -/
theorem ex3_rejected_2017 : parse .cg2017 ex3 = none := by decide +kernel

/-- Under the editor's-draft grammar Example 3 gives the four associations of the text. -/
theorem ex3_editorsDraft :
    (parse .editorsDraft ex3).map (·.map ShapeAssociation.key) =
      some (ex3Expected.map ShapeAssociation.key) := by decide +kernel

theorem ex3_query_not_fixed :
    (parse .editorsDraft ex3).map (fun m => (isQuery m, isFixed m)) = some (true, false) := by
  decide +kernel

/-- The third and fourth lines of Example 3, one per map, parse under the 2017 grammar only in
    the forms it allows: `{_ <p3> FOCUS}` yes; with `a` as a subject term also. -/
theorem ex3_line4_2017 :
    (parse .cg2017 "{_ <http://...p3> FOCUS}@START").map (·.length) = some 1 := by decide +kernel

theorem ex3_a_subject_2017 :
    (parse .cg2017 "{a <http://ex/p> FOCUS}@START").map (·.map ShapeAssociation.key) =
      some [(.pattern { subj := .term (.iri (rdfNs "type")), pred := "http://ex/p", obj := .focus },
             .start)] := by decide +kernel

/-! ## Terminals: AT_START, LANG_STRING, keyword case -/

/-- "The <AT_START> terminal has precendence over LANGTAG": `@START` is AT_START. -/
theorem atStart_token : lex "@START" = some [.atStart] := by decide +kernel

/-- Longest match makes `"chat"@START` one LANG_STRING_LITERAL2 token, so a literal followed
    directly by `@START` has no shape label (Observation 7). -/
theorem chat_atStart :
    lex "\"chat\"@START" = some [.langStr "chat" "START"] ∧
    parse .cg2017 "\"chat\"@START" = none ∧
    (parse .cg2017 "\"chat\" @START").map (·.length) = some 1 := by decide +kernel

/-- Keywords are case-sensitive in this translation (Observation 8). -/
theorem focus_case : parse .editorsDraft "{focus a <http://ex/T>}@START" = none := by decide +kernel

/-- Typed, numeric and boolean literals as node selectors. -/
theorem literal_forms :
    (parse .cg2017 "\"1\"^^<http://www.w3.org/2001/XMLSchema#integer>@START, 1@START, 1.5@START, true@START").map
      (·.map ShapeAssociation.key) =
      some [(.node (.lit "1" (xsd "integer") none), .start),
            (.node (.lit "1" (xsd "integer") none), .start),
            (.node (.lit "1.5" (xsd "decimal") none), .start),
            (.node (.lit "true" (xsd "boolean") none), .start)] := by decide +kernel

/-- The second and first association above have the same key, so the map is not valid
    (Sec. 3 uniqueness compares nodes as RDF terms). -/
theorem literal_forms_dup :
    (parse .cg2017 "\"1\"^^<http://www.w3.org/2001/XMLSchema#integer>@START, 1@START").map
      (valid false) = some false := by decide +kernel

/-! ## Sec. 3: triple-pattern restrictions -/

theorem tp_two_foci :
    TriplePattern.wf false { subj := .focus, pred := "http://ex/p", obj := .focus } = false := by decide
theorem tp_no_focus :
    TriplePattern.wf false { subj := .wildcard, pred := "http://ex/p", obj := .wildcard } = false := by decide
theorem tp_literal_subject :
    TriplePattern.wf false { subj := .term (strLit "x"), pred := "http://ex/p", obj := .focus } = false := by decide
theorem tp_blank_subject :
    TriplePattern.wf false { subj := .term (.bnode "b"), pred := "http://ex/p", obj := .focus } = false ∧
    TriplePattern.wf true { subj := .term (.bnode "b"), pred := "http://ex/p", obj := .focus } = true := by decide

/-! ## Sec. 4: resolution of a query ShapeMap against a graph -/

def gEx : Graph :=
  [ ⟨.iri "http://ex/x", .iri (rdfNs "type"), .iri "http://schema.example/Some/Type"⟩,
    ⟨.iri "http://ex/y", .iri (rdfNs "type"), .iri "http://ex/Other"⟩,
    ⟨.iri "http://ex/x", .iri "http://...p3", strLit "lit"⟩,
    ⟨.iri "http://ex/y", .iri "http://...p3", .iri "http://ex/z"⟩ ]

/-- Example 3 resolved against `gEx`, per the rules of Sec. 4: n1@S2 and the literal kept;
    `{FOCUS a Some/Type}` selects x; `{_ p3 FOCUS}` selects "lit" and z. -/
theorem ex3_resolved :
    (resolve ex3Expected gEx).map ShapeAssociation.key =
      [ (.node (.iri "http://data.example/#n1"), .iri "http://data.example/#S2"),
        (.node (.lit "chat" (rdfNs "langString") (some "en-fr")), .iri "http://...S3"),
        (.node (.iri "http://ex/x"), .start),
        (.node (strLit "lit"), .start),
        (.node (.iri "http://ex/z"), .start) ] := by decide

theorem ex3_resolved_fixed : isFixed (resolve ex3Expected gEx) = true := by decide

def gTwoTypes : Graph :=
  [ ⟨.iri "http://ex/x", .iri (rdfNs "type"), .iri "http://ex/A"⟩,
    ⟨.iri "http://ex/x", .iri (rdfNs "type"), .iri "http://ex/B"⟩ ]

def qTyped : ShapeMapT :=
  [ { nodeSelector := .pattern (TriplePattern.mk .focus (rdfNs "type") .wildcard),
      shapeLabel := .start } ]

/-- Read literally, Sec. 4 produces one association per matching triple, so a node with two
    types gives the same association twice and the fixed ShapeMap breaks the Sec. 3 rule
    "No two shape associations ... same combination" (Observation 6); removing duplicates (the
    editor's-draft reading) repairs it. -/
theorem resolve_duplicates :
    (resolve qTyped gTwoTypes).length = 2 ∧ noDupPairs (resolve qTyped gTwoTypes) = false ∧
    (resolveSet qTyped gTwoTypes).length = 1 := by decide

/-- The object of the SPARQL pattern is A's object (Observation 4): `{_ p FOCUS}` with a fixed
    subject selects only that subject's objects. -/
theorem resolve_fixed_subject :
    (resolve [{ nodeSelector := .pattern (TriplePattern.mk (.term (.iri "http://ex/y")) "http://...p3"
                  .focus), shapeLabel := .start }] gEx).map ShapeAssociation.key =
      [(.node (.iri "http://ex/z"), .start)] := by decide

end ShapeMap
end Owl2Verify.SemWeb.Full.ShapeSyntax
