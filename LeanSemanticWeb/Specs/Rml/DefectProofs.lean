import LeanSemanticWeb.Specs.Rml.Fnml
import LeanSemanticWeb.Specs.Rml.Cc
import LeanSemanticWeb.Specs.Rml.Io
/-!
  LeanSemanticWeb.Specs.Rml.DefectProofs

  Lean statements of audit defects in RML-Core, RML-IO, RML-CC and RML-FNML over the existing
  translation.
-/

namespace LeanSemanticWeb.Specs.Rml.DefectProofs

open LeanSemanticWeb.Specs.Rml LeanSemanticWeb.Specs.Rml.Toy
open LeanSemanticWeb.Specs.Rml.FnmlExamples

/-- The ten classes RML-Core 3.2 lists as the classes of the vocabulary. -/
def core32Classes : List String :=
  ["TriplesMap", "LogicalSource", "TermMap", "SubjectMap", "PredicateMap", "ObjectMap",
   "GraphMap", "PredicateObjectMap", "RefObjectMap", "Join"]

/-- RML-O4, Core 3.2 vs 9.1: 3.2 lists `rml:RefObjectMap` as the class of referencing object
maps, 9.1 calls them `rml:ReferencingObjectMap`; these are two different IRIs, the second is not
among the classes of 3.2, and the translation has to carry both in its vocabulary. -/
theorem rml_o4_two_names_for_referencing_object_map :
    rml "RefObjectMap" ≠ rml "ReferencingObjectMap" ∧
    ("RefObjectMap" ∈ core32Classes) ∧ ("ReferencingObjectMap" ∉ core32Classes) ∧
    (coreVocab.any (fun e => e.name == "RefObjectMap" && e.kind == .cls)) = true ∧
    (coreVocab.any (fun e => e.name == "ReferencingObjectMap" && e.kind == .cls)) = true := by
  refine ⟨?_, by simp [core32Classes], by simp [core32Classes], by decide +kernel, by decide +kernel⟩
  simp [rml, rmlNs]

/-- A mapping graph in which `rml:serialization` is on the logical target, as in the property
table of RML-IO 4.2 and in the examples (IO 4.3). -/
def gOnLogicalTarget : Graph :=
  [ T (I "L") (I rdfType) (I (rml "LogicalTarget")),
    T (I "L") (I (rml "target")) (.bnode "t"),
    T (.bnode "t") (I (rml "path")) (S "/data/dump.ttl"),
    T (I "L") (I (rml "serialization")) (I (formats "Turtle")) ]

/-- The same graph with `rml:serialization` on the `rml:Target`, as the text of RML-IO 4.2 says
("A Target (rml:Target) MAY contain ... The serialization format (rml:serialization)"). -/
def gOnTarget : Graph :=
  [ T (I "L") (I rdfType) (I (rml "LogicalTarget")),
    T (I "L") (I (rml "target")) (.bnode "t"),
    T (.bnode "t") (I (rml "path")) (S "/data/dump.ttl"),
    T (.bnode "t") (I (rml "serialization")) (I (formats "Turtle")) ]

/-- RML-O14, IO 4.2: the property table gives `rml:serialization` the domain `rml:LogicalTarget`
(as do the examples), the text lists it among the properties of an `rml:Target`.  The graph that
follows the table is read as a Turtle target; the graph that follows the text is read as a target
without serialization, whose default is N-Quads. -/
theorem rml_o14_serialization_domain :
    (readLogicalTarget gOnLogicalTarget (I "L")).effectiveSerialization = formats "Turtle" ∧
    (readLogicalTarget gOnTarget (I "L")).effectiveSerialization = formats "N-Quads" := by
  decide +kernel

/-- RML-O18, CC 6.2 / 7.4 vs 7.2: the printed output of 6.2 (named `rdf:Seq`) has no `rdf:type`
triple, the printed output of 7.2 (unnamed `rdf:Bag`) has one.  No setting of the translation's
option `typeContainers` reproduces both: with `false` the bag of 7.2 has no type triple, with
`true` the sequence of 6.2 gets one. -/
theorem rml_o18_container_type_triples_inconsistent :
    open LeanSemanticWeb.Specs.Rml.CcExamples in
    let seqMapping := [tmWith (gatherMap (.template "seq{id}") [.ref "values.*"] .seq)]
    open LeanSemanticWeb.Specs.Rml.CcExamples in
    T (o "seqa") (I rdfType) (I (rdf "Seq")) ∈ outOf abc seqMapping true ∧
    T (o "seqa") (I rdfType) (I (rdf "Seq")) ∉ outOf abc seqMapping false ∧
    T (.bnode "1") (I rdfType) (I (rdf "Bag")) ∉
      (outputDataset envRel { triplesMaps := [authorTM true] } { typeContainers := false }).dflt ∧
    T (.bnode "1") (I rdfType) (I (rdf "Bag")) ∈
      (outputDataset envRel { triplesMaps := [authorTM true] } { typeContainers := true }).dflt := by
  decide +kernel

/-- RML-O24, FNML 6.4 vs Core Example 2: the translation of the 6.4 example emits the scores as
JSON numbers with the natural datatype, the objects `"10"^^xsd:integer` and `"25"^^xsd:integer`
(as Core Example 2 does for `ex:height 600`), which are not the plain strings `"10"` and
`"25"` that 6.4 prints (RDF terms with different datatypes). -/
theorem rml_o24_fnml_6_4_numbers_not_strings :
    let cond := fnMap (exec (rmlFn "notEquals") [(rmlFn "param", .ref "scores"), (rmlFn "compared", .const (S "0"))])
      (some (rmlFn "boolOut"))
    let tm : TriplesMap :=
      { name := "Score_Mapping", logicalSource := some (jsonSource "scores.json" "$[*]")
        subjectMap := { tm := .tpl "http://example.com/item/{id}" }
        predicateObjectMaps := [ { predicateMaps := [.constIRI (ex "validScore")],
                                   objectMaps := [.term ((TermMap.ref "scores").withCondition cond)] } ] }
    let out := (outputDataset (mkEnv [("scores.json", [[("id", [.str "item1"]), ("scores", [.num 10, .num 0, .num 25])]])]
        none toyDecls toyImpl) { triplesMaps := [tm] } {}).dflt.map (·.o)
    out = [N "10", N "25"] ∧ out ≠ [S "10", S "25"] := by
  decide +kernel

/-- RML-O29, Core 12.1 vs 12.1.1: a subject graph map that generates no term for an iteration
(here a reference that is missing in the data) makes `subject_graphs` empty.  The triples that
the same triples map generates without the graph map are then placed in no graph at all: the
output dataset has no triple, in the default graph or in a named one. -/
theorem rml_o29_empty_subject_graphs_lose_triples :
    let tm0 := personTM [("title", .ref "name")]
    let tm1 : TriplesMap := { tm0 with subjectMap := { tm0.subjectMap with graphMaps := [TermMap.ref "graph"] } }
    (outputDataset envP { triplesMaps := [tm0] } {}).dflt.length = 2 ∧
    (outputDataset envP { triplesMaps := [tm1] } {}).dflt = [] ∧
    (outputDataset envP { triplesMaps := [tm1] } {}).named = [] := by
  decide +kernel

/-- RML-O33, Core 12.2 rule 1 vs FNML 5.2: Core drops null values before terms are generated, so
the expression `name` as an object map generates nothing for the record with a null name; but
`rml-fn:isNull` "returns true if the input is null", and as a condition on the same expression it
selects exactly that record: null values must reach the function although rule 1 removes them. -/
theorem rml_o33_null_dropped_but_isNull_needs_it :
    let om := fun (tm : TermMap) => (outputDataset envP { triplesMaps := [personTM [("v", tm)]] } {}).dflt
    let cond := fnMap (exec (rmlFn "isNull") [(rmlFn "param", .ref "name")]) (some (rmlFn "boolOut"))
    (om (.ref "name")).all (fun t => t.s ≠ p "3") = true ∧
    om ((TermMap.const (S "unknown")).withCondition cond) = [T (p "3") (I (ex "v")) (S "unknown")] ∧
    builtinImpl jvModel (fun a b => a.lex == b.lex) .bool (rmlFn "isNull") [(rmlFn "param", .null)] =
      some [(rmlFn "boolOut", .bool true)] := by
  decide +kernel

end LeanSemanticWeb.Specs.Rml.DefectProofs
