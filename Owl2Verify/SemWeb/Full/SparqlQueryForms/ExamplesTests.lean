import Owl2Verify.SemWeb.Full.SparqlQueryForms.Harness
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Update

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesTests

  Completion pass (December 2026): cases of the official W3C test suite
  (github.com/w3c/rdf-tests, `sparql/sparql11/`), transcribed by hand from the downloaded
  files; the expected outcome (accepted / rejected) is the test type in the manifest
  (PositiveUpdateSyntaxTest11 / NegativeUpdateSyntaxTest11, PositiveSyntaxTest11 /
  NegativeSyntaxTest11), never what the code returns.

  * `syntax-update-1`: all 54 update syntax tests, against `parseUpdateChecked` (the
    UpdateUnit grammar of 19.8 with the restrictions of 19.6 and notes 8-10);
  * `syntax-query`: syntax-BINDscope1 to 8, against the three statements of the BIND
    restriction (10.1, 18.2.1, 19.8 note 13; Observation 6).

  Syntax tests are run with base IRI `http://example/base/` (4.1.1.2: the base of a test
  file is its retrieval location; any absolute base does for syntax).
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesTests

open Owl2Verify.SemWeb.Full.SparqlQueryForms

/-- The base IRI used for the syntax tests. -/
def tb : Option IRI := some k!"http://example/base/"

/-- A positive update syntax test: parsed and well-formed. -/
def pos (s : Str) : Bool := isOk (parseUpdateChecked tb s)

/-- A negative update syntax test: rejected. -/
def neg (s : Str) : Bool := isErr (parseUpdateChecked tb s)

/-! ## syntax-update-1: positive tests (manifest :test_1 to :test_40, :test_53) -/

example : pos k!"BASE <http://example/base#>\nPREFIX : <http://example/>\nLOAD <http://example.org/faraway>" = true := by decide +kernel
example : pos k!"# Comment\nBASE <http://example/base#>\n# Comment\nPREFIX : <http://example/>\n# Comment\nLOAD <http://example.org/faraway>\n# Comment" = true := by decide +kernel
example : pos k!"LOAD <http://example.org/faraway> ;" = true := by decide +kernel
example : pos k!"LOAD <http://example.org/faraway> INTO GRAPH <localCopy>" = true := by decide +kernel
example : pos k!"DROP NAMED" = true := by decide +kernel
example : pos k!"DROP DEFAULT" = true := by decide +kernel
example : pos k!"DROP ALL" = true := by decide +kernel
example : pos k!"DROP GRAPH <graph>" = true := by decide +kernel
example : pos k!"DROP SILENT NAMED" = true := by decide +kernel
example : pos k!"DROP SILENT DEFAULT" = true := by decide +kernel
example : pos k!"DROP SILENT ALL" = true := by decide +kernel
example : pos k!"DROP SILENT GRAPH <graph>" = true := by decide +kernel
example : pos k!"CREATE GRAPH <graph>" = true := by decide +kernel
example : pos k!"CREATE SILENT GRAPH <graph>" = true := by decide +kernel
example : pos k!"CLEAR NAMED" = true := by decide +kernel
example : pos k!"CLEAR DEFAULT" = true := by decide +kernel
example : pos k!"CLEAR ALL" = true := by decide +kernel
example : pos k!"CLEAR GRAPH <graph>" = true := by decide +kernel
example : pos k!"CLEAR SILENT NAMED" = true := by decide +kernel
example : pos k!"CLEAR SILENT DEFAULT" = true := by decide +kernel
example : pos k!"CLEAR SILENT ALL" = true := by decide +kernel
example : pos k!"CLEAR SILENT GRAPH <graph>" = true := by decide +kernel
example : pos k!"INSERT DATA { <s> <p> 'o1', 'o2', 'o3' }" = true := by decide +kernel
example : pos k!"INSERT DATA { GRAPH <G> { <s> <p> 'o1', 'o2', 'o3' } }" = true := by decide +kernel
example : pos k!"INSERT DATA { \n  <s1> <p1> <o1>\n  GRAPH <G> { <s> <p1> 'o1'; <p2> <o2> } \n  GRAPH <G1> { <s> <p1> 'o1'; <p2> <o2> } \n  <s1> <p1> <o1>\n}" = true := by decide +kernel
/-- syntax-update-26: a comment between INSERT and DATA (19.4 with 19.8 note 7). -/
example : pos k!"INSERT \n# Comment\nDATA { GRAPH <G> { <s> <p> 'o1', 'o2', 'o3' } }" = true := by decide +kernel
example : pos k!"INSERT \nDATA { }" = true := by decide +kernel
example : pos k!"INSERT \nDATA {  GRAPH <G>{} }" = true := by decide +kernel
example : pos k!"DELETE DATA { <s> <p> 'o1', 'o2', 'o3' }" = true := by decide +kernel
example : pos k!"DELETE DATA { GRAPH <G> { <s> <p> 'o1', 'o2', 'o3' } }" = true := by decide +kernel
example : pos k!"DELETE DATA { \n  <s1> <p1> <o1>\n  GRAPH <G> { <s> <p1> 'o1'; <p2> <o2> } \n  GRAPH <G1> { <s> <p1> 'o1'; <p2> <o2> } \n  <s1> <p1> <o1>\n}" = true := by decide +kernel

/-- syntax-update-32. -/
def u32 : Str := k!"BASE    <base:>\nPREFIX  :     <http://example/>\n\nWITH :g\nDELETE {\n  <s> ?p ?o .\n}\nINSERT {\n  ?s ?p <#o> .\n}\nUSING <base:g1>\nUSING <base:g2>\nUSING NAMED :gn1\nUSING NAMED :gn2\nWHERE\n  { ?s ?p ?o }"
example : pos u32 = true := by decide +kernel
example : pos k!"PREFIX  :     <http://example/>\nWITH :g\nDELETE {\n  <base:s> ?p ?o .\n}\nWHERE\n  { ?s ?p ?o }" = true := by decide +kernel
example : pos k!"PREFIX  :     <http://example/>\nWITH :g\nINSERT {\n  <base:s> ?p ?o .\n}\nWHERE\n  { ?s ?p ?o }" = true := by decide +kernel
example : pos k!"DELETE WHERE { ?s ?p ?o }" = true := by decide +kernel
/-- syntax-update-36: comments between DELETE and WHERE. -/
example : pos k!"# Comment\nDELETE \n# Comment\nWHERE \n# Comment\n{ GRAPH <G> { <s> <p> 123 ; <q> 4567.0 . } }" = true := by decide +kernel
example : pos k!"CREATE GRAPH <g> ;\nLOAD <remote> INTO GRAPH <g> ;" = true := by decide +kernel
example : pos k!"# Empty" = true := by decide +kernel
example : pos k!"BASE <http://example/>\n# Otherwise empty" = true := by decide +kernel
example : pos k!"PREFIX : <http://example/>\n# Otherwise empty" = true := by decide +kernel
/-- syntax-update-53: 19.6 "the same blank node label can occur in different QuadPattern
clauses"; one INSERT DATA operation with the label in two GRAPH blocks. -/
example : pos k!"PREFIX : <http://www.example.org/>\n\nINSERT DATA { \n              GRAPH<g1> { _:b1 :p :o } \n              GRAPH<g2> { _:b1 :p :o } \n            }" = true := by decide +kernel

/-! ## syntax-update-1: negative tests (:test_41 to :test_52, :test_54) -/

example : neg k!"# No URL\nLOAD ;" = true := by decide +kernel
example : neg k!"# Typo in keyword.\nCREATE DEAFULT" = true := by decide +kernel
/-- syntax-update-bad-03 and -04: note 8, variables in QuadData. -/
example : neg k!"# Variable in data.\nDELETE DATA { ?s <p> <o> }" = true := by decide +kernel
example : neg k!"# Variable in data.\nINSERT DATA { GRAPH ?g {<s> <p> <o> } }" = true := by decide +kernel
example : neg k!"# Nested GRAPH\nDELETE DATA { \n  GRAPH <G> { \n    <s> <p> <o> .\n    GRAPH <G1> { <s> <p1> 'o1' }\n  }\n}" = true := by decide +kernel
example : neg k!"# Missing template\nINSERT WHERE { ?s ?p ?o }" = true := by decide +kernel
example : neg k!"# No separator\nCREATE GRAPH <g>\nLOAD <remote> INTO GRAPH <g>" = true := by decide +kernel
example : neg k!"# Too many separators\nCREATE GRAPH <g>\n;;\nLOAD <remote> INTO GRAPH <g>" = true := by decide +kernel
example : neg k!"CREATE GRAPH <g>\n;\nLOAD <remote> INTO GRAPH <g>\n;;" = true := by decide +kernel
/-- syntax-update-bad-10 to -12: 19.6 / note 9, blank nodes in DELETE WHERE, a DELETE
template and DELETE DATA. -/
example : neg k!"# BNode in DELETE WHERE\nDELETE WHERE { _:a <p> <o> }" = true := by decide +kernel
example : neg k!"# BNode in DELETE template\nDELETE { <s> <p> [] } WHERE { ?x <p> <o> }" = true := by decide +kernel
example : neg k!"# BNode in DELETE DATA\nDELETE DATA { _:a <p> <o> }" = true := by decide +kernel
/-- syntax-update-54: 19.6 "two INSERT DATA operations within a single SPARQL Update
request". -/
example : neg k!"PREFIX : <http://www.example.org/>\n\nINSERT DATA { _:b1 :p :o }\n;\nINSERT DATA { _:b1 :p :o } " = true := by decide +kernel

/-! ## The negative tests fail for the intended reason -/

/-! bad-03, bad-04, bad-10 to bad-12 and 54 parse; they are rejected by the restriction
named in the test's comment, not by the grammar. -/

/-- The three update restrictions (note 8, note 9, 19.6 labels) on a parsed request. -/
def chk3 (s : Str) : Option (Bool × Bool × Bool) :=
  ((fun r => (quadDataNoVarsOK r, deleteNoBNodesOK r, updateLabelsOK r)) <$>
    parseUpdateWith tb s).toOption

example : chk3 k!"DELETE DATA { ?s <p> <o> }" = some (false, true, true) := by decide +kernel
example : chk3 k!"INSERT DATA { GRAPH ?g {<s> <p> <o> } }" = some (false, true, true) := by
  decide +kernel
example : chk3 k!"DELETE { <s> <p> [] } WHERE { ?x <p> <o> }" = some (true, false, true) := by
  decide +kernel
example : chk3 k!"DELETE WHERE { _:a <p> <o> }" = some (true, false, true) := by decide +kernel
example : chk3 k!"DELETE DATA { _:a <p> <o> }" = some (true, false, true) := by decide +kernel
example : chk3 k!"PREFIX : <http://www.example.org/> INSERT DATA { _:b1 :p :o } ; INSERT DATA { _:b1 :p :o }" =
    some (true, true, false) := by decide +kernel

/-- 19.6 "two WHERE clauses within a single SPARQL Update request" (no W3C test; written
from the text): the same label in the WHERE clauses of two Modify operations is rejected,
in a WHERE clause and in an INSERT template it is not, and in the INSERT and DELETE
templates of two operations it is not ("can occur in different QuadPattern clauses"). -/
example : neg k!"INSERT { <a:s> <a:p> ?o } WHERE { _:x <a:p> ?o } ; INSERT { <a:s> <a:q> ?o } WHERE { _:x <a:q> ?o }" = true := by decide +kernel
example : pos k!"INSERT { _:x <a:p> ?o } WHERE { _:x <a:p> ?o }" = true := by decide +kernel
example : pos k!"INSERT { _:x <a:p> ?o } WHERE { ?s <a:p> ?o } ; INSERT { _:x <a:q> ?o } WHERE { ?s <a:q> ?o }" = true := by decide +kernel

/-! ## Structure of parsed update requests -/

/-- Operation names, for checking the parse. -/
def opName : Update1 → Str
  | .load .. => k!"LOAD" | .clear .. => k!"CLEAR" | .drop .. => k!"DROP"
  | .create .. => k!"CREATE" | .add .. => k!"ADD" | .move .. => k!"MOVE" | .copy .. => k!"COPY"
  | .insertData _ => k!"INSERT DATA" | .deleteData _ => k!"DELETE DATA"
  | .deleteWhere _ => k!"DELETE WHERE" | .modify .. => k!"MODIFY"

def opNames (s : Str) : Option (List Str) :=
  ((·.ops.map opName) <$> parseUpdateWith tb s).toOption

/-- syntax-update-37: two operations separated by ';' (the trailing ';' is allowed by [29]). -/
example : opNames k!"CREATE GRAPH <g> ;\nLOAD <remote> INTO GRAPH <g> ;" =
    some [k!"CREATE", k!"LOAD"] := by decide +kernel
/-- syntax-update-38: the empty request is an update with no operations. -/
example : opNames k!"# Empty" = some [] := by decide +kernel
/-- [35]-[37] (no W3C syntax test): ADD, MOVE, COPY with DEFAULT and 'GRAPH'? iri. -/
example : opNames k!"ADD SILENT DEFAULT TO <g> ; MOVE GRAPH <a> TO DEFAULT ; COPY <a> TO GRAPH <b>" =
    some [k!"ADD", k!"MOVE", k!"COPY"] := by decide +kernel
example : isErr (parseUpdateWith tb k!"ADD DEFAULT <g>") = true := by decide +kernel

/-- The WITH IRI and the USING clauses of syntax-update-32: `:g` with `PREFIX :
<http://example/>`, and the four USING clauses in order (NAMED for the last two). -/
def modifyParts : Update1 → Option (Option IRI × List (Bool × IRI))
  | .modify w _ _ us _ => some (w, us)
  | _ => none

example : ((·.ops.filterMap modifyParts) <$> parseUpdateWith tb u32).toOption =
    some [(some k!"http://example/g",
      [(false, k!"base:g1"), (false, k!"base:g2"), (true, k!"http://example/gn1"),
       (true, k!"http://example/gn2")])] := by decide +kernel

/-- syntax-update-25: Quads with triples, two GRAPH blocks and triples again: four blocks,
default graph first and last. -/
def quadGraphs : Update1 → List (Option TV)
  | .insertData q | .deleteData q | .deleteWhere q => q.map Prod.fst
  | _ => []

example : ((·.ops.flatMap quadGraphs) <$> parseUpdateWith tb
    k!"INSERT DATA { <s1> <p1> <o1> GRAPH <G> { <s> <p1> 'o1'; <p2> <o2> } GRAPH <G1> { <s> <p1> 'o1'; <p2> <o2> } <s1> <p1> <o1> }").toOption =
    some [none, some (.term (.iri k!"http://example/base/G")),
          some (.term (.iri k!"http://example/base/G1")), none] := by decide +kernel

/-- 19.5 / 4.1.1.2 in updates: syntax-update-23 has the relative IRI `<s>`; without a base
IRI it cannot be resolved. -/
example : isErr (parseUpdate k!"INSERT DATA { <s> <p> 'o1', 'o2', 'o3' }") = true := by
  decide +kernel

/-- 19.8 note 5: a query is not an update and an update is not a query. -/
example : isErr (parseUpdateWith tb k!"SELECT * { ?s ?p ?o }") = true := by decide +kernel
example : isErr (parseQueryWith tb k!"DELETE WHERE { ?s ?p ?o }") = true := by decide +kernel

/-! ## syntax-query: syntax-BINDscope1 to 8 (Observation 6) -/

def bs1 : Str := k!" PREFIX : <http://www.example.org>\n SELECT *\n WHERE {\n    :s :p ?o .\n    BIND((1+?o) AS ?o1)\n    :s :q ?o1\n }"
def bs2 : Str := k!" PREFIX : <http://www.example.org>\n SELECT *\n WHERE {\n    :s :p ?o .\n    :s :q ?o1\n    { BIND((1+?o) AS ?o1) }\n }"
def bs3 : Str := k!" PREFIX : <http://www.example.org>\n SELECT *\n WHERE {\n    { \n    :s :p ?o .\n    :s :q ?o1\n    }\n    { BIND((1+?o) AS ?o1) }\n }"
def bs4 : Str := k!"PREFIX : <http://www.example.org>\nSELECT *\n   {\n    { BIND (1 AS ?Y) }\n     UNION\n    { :s :p ?Y }\n  }"
def bs5 : Str := k!"PREFIX : <http://www.example.org>\nSELECT *\n   {\n    { :s :p ?Y }\n     UNION\n    { BIND (1 AS ?Y) } \n   }"
def bs6 : Str := k!" PREFIX : <http://www.example.org>\n SELECT *\n WHERE {\n    :s :p ?o .\n    :s :q ?o1 .\n    BIND((1+?o) AS ?o1)\n }  "
def bs7 : Str := k!"PREFIX : <http://www.example.org>\n SELECT *\n WHERE {\n    {\n    :s :p ?o .\n    :s :q ?o1 .\n    }\n    BIND((1+?o) AS ?o1)\n }  "
def bs8 : Str := k!"PREFIX : <http://www.example.org>\nSELECT *\n  {\n    {\n       { :s :p ?Y }\n       UNION\n       { :s :p ?Z }\n    }\n   BIND (1 AS ?Y) \n }"

/-- The three readings (10.1, 18.2.1, 19.8 note 13) on a query. -/
def bind3 (s : Str) : Option (Bool × Bool × Bool) :=
  ((fun q => (bindOK_10_1 q, bindOK_18_2_1 q, bindOK_19_8 q)) <$> parseQuery s).toOption

/-- Positive tests 1-5: accepted by all three readings, and by `Query.wf`. -/
example : [bs1, bs2, bs3, bs4, bs5].map bind3 = List.replicate 5 (some (true, true, true)) := by
  decide +kernel
example : [bs1, bs2, bs3, bs4, bs5].map (fun s => ((Query.wf (fun _ => false)) <$> parseQuery s).toOption) =
    List.replicate 5 (some true) := by decide +kernel
/-- Negative test 6: rejected by all three readings. -/
example : bind3 bs6 = some (false, false, false) := by decide +kernel
/-- Negative tests 7 and 8: rejected by 10.1 and 18.2.1, but ACCEPTED by the note-13 reading
(the variable is bound in an earlier nested group, not in "the immediately preceding
TriplesBlock"). The test suite follows 18.2.1 (review NSPF-6). -/
example : bind3 bs7 = some (false, false, true) := by decide +kernel
example : bind3 bs8 = some (false, false, true) := by decide +kernel
/-- `Query.wf` (10.1 reading) agrees with the test suite on 6, 7 and 8. -/
example : [bs6, bs7, bs8].map (fun s => ((Query.wf (fun _ => false)) <$> parseQuery s).toOption) =
    List.replicate 3 (some false) := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesTests
