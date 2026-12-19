import LeanSemanticWeb.Specs.Sssom.SchemaProse
import LeanSemanticWeb.Specs.Sssom.Rdf
import LeanSemanticWeb.Specs.Sssom.Hashing
import LeanSemanticWeb.Specs.Sssom.OboExamples

/-!
  LeanSemanticWeb.Specs.Sssom.DefectProofs

  Lean statements of audit defects SSSOM-O1, O3, O7, O12, O14, O17, O18 of the SSSOM specification and
  the OBO Graphs README. SSSOM-X1 (a repeated, misspelt heading) is not formalisable. O1, O3, O17 and the
  `subj` part of O18 restate theorems that exist in other files of the module in the form of the defect;
  the others are new.
-/

namespace LeanSemanticWeb.Specs.Sssom.DefectProofs
open LeanSemanticWeb.Specs.Sssom

/-! ## SSSOM-O1: propagatable slots, spec-model -/

/-- SSSOM-O1, spec-model "Propagatable slots": the list printed in the text has 19 slots, the schema's
`propagated: true` marks 20; the extra slot is `mapping_tool_id`, and the text list is otherwise a subset
of the schema's. (`prosePropagatable` is the module's transcription of the printed list.) -/
theorem sssom_o1_propagatable_list :
    prosePropagatable.length = 19 ∧ propagatableSlots.length = 20 ∧
    (propagatableSlots.filter fun s => !prosePropagatable.contains s.name) = [.mapping_tool_id] ∧
    ((propagatableSlots.map Slot.name).all fun n => prosePropagatable.contains n || n == "mapping_tool_id")
      = true := by
  decide +kernel

/-! ## SSSOM-O3: defined extensions, spec-model -/

/-- SSSOM-O3, spec-model "Defined extensions": the text names the `MappingSet` slot `extension_definition`;
no slot of the schema has that name, the slot is `extension_definitions` (the singular is the name of the class
`extension definition`, whose own slots are `slot_name`, `property`, `type_hint`). -/
theorem sssom_o3_extension_definition_slot :
    Slot.ofName "extension_definition" = none ∧ Slot.ofName "extension_definitions" = some .extension_definitions ∧
    mappingSetSlots.contains .extension_definitions = true := by
  decide +kernel

/-! ## SSSOM-O7: floating point values in SSSOM/TSV -/

/-- Number of digits after the decimal point in a written number. Helper of this file. -/
def fracDigits (s : String) : Nat :=
  match s.toList.dropWhile (· != '.') with
  | _ :: f => f.length
  | [] => 0

/-- Reading 1 of "up to three digits as needed after the decimal point": an integral value has no
fractional digit (the form of the FOODON example, `1`; the module's `formatFloat`). Helper of this file. -/
def floatReading1 (d : Dec) : String := formatFloat .halfUp d

/-- Reading 2: an integral value keeps one fractional digit, `1.0`. Helper of this file. -/
def floatReading2 (d : Dec) : String :=
  let s := formatFloat .halfUp d
  if s.toList.contains '.' then s else s ++ ".0"

/-- SSSOM-O7, spec-formats-tsv canonical mappings block: for the value 1, both readings write at most three
digits after the point and read back as the number 1, yet differ as text (`1` against `1.0`); the sentence does not
choose. Both readings are helpers of this file. -/
theorem sssom_o7_integral_float_two_readings :
    floatReading1 ⟨1, 0⟩ = "1" ∧ floatReading2 ⟨1, 0⟩ = "1.0" ∧
    fracDigits (floatReading1 ⟨1, 0⟩) ≤ 3 ∧ fracDigits (floatReading2 ⟨1, 0⟩) ≤ 3 ∧
    (parseDec (toL (floatReading1 ⟨1, 0⟩))).any (Dec.eqv ⟨1, 0⟩) = true ∧
    (parseDec (toL (floatReading2 ⟨1, 0⟩))).any (Dec.eqv ⟨1, 0⟩) = true ∧
    floatReading1 ⟨1, 0⟩ ≠ floatReading2 ⟨1, 0⟩ := by
  decide +kernel

/-! ## SSSOM-O12: SSSOM/RDF slot values and the example -/

/-- The ranges for which "Representation of slot values" gives a rule: entity references, URIs, dates,
doubles, enumerations and objects (the six headings of the section). Helper of this file. -/
def rdfRuleRange : Range → Bool
  | .entityReference | .nonRelativeURI | .date | .double | .enum _ | .cls _ => true
  | _ => false

/-- The type triple that "The RDF type of an ExtensionDefinition object is sssom:ExtensionDefinition"
requires for the blank node of the example's extension definition. -/
def extDefTypeTriple : Triple := (.bnode 2, rdfType, .iri (sssomIri "ExtensionDefinition"))

/-- SSSOM-O12, spec-formats-rdf: the example's `slot_name` slot has range `ncname` and `mapping_set_title`
has range `string`, for which the section has no rule; and the Turtle example (`rdfExampleGraph`) has no
`rdf:type sssom:ExtensionDefinition` triple although the writer, applied to the example's own SSSOM/TSV,
produces it. -/
theorem sssom_o12_rdf_rules_and_example :
    Slot.slot_name.range = .ncname ∧ rdfRuleRange Slot.slot_name.range = false ∧
    Slot.mapping_set_title.range = .string ∧ rdfRuleRange Slot.mapping_set_title.range = false ∧
    rdfExampleGraph.contains extDefTypeTriple = false ∧
    (readTsvL refYaml {} rdfExampleTsv).map (fun ms => (toRdf ms).contains extDefTypeTriple) = some true := by
  decide +kernel

/-! ## SSSOM-O14: chaining rules RG1, RG2, RI3 -/

/-- SSSOM-O14, chaining-rules: (a) RG1 and RG2 name `owl:equivalentTo` and `owl:subClassOf`, which are neither
among the predicates that the same page treats as transitive or role-chain predicates, nor the terms of the
OWL vocabulary: an `owl:equivalentClass` or `rdfs:subClassOf` mapping is not weakened by the rules; (b) RI3
is an inverse rule for the symmetric `semapv:crossSpeciesExactMatch`, although the text says the inverse
rules exclude the exact predicates (there is no such rule for `skos:exactMatch`); (c) the rules act on
positive mappings only: from `A exactMatch B` and `B NOT exactMatch C` the step derives nothing negative,
though the inference page chains it (`negChain`). -/
theorem sssom_o14_chaining_rules :
    generalisationPairs.map (·.1) = ["owl:equivalentTo", "owl:subClassOf"] ∧
    ("owl:equivalentTo" ∉ transitivePreds ∧ "owl:subClassOf" ∉ transitivePreds) ∧
    pos "A" Pred.exact "B" ∉ chainStep [pos "A" Pred.eqClass "B"] ∧
    pos "A" Pred.broad "B" ∉ chainStep [pos "A" Pred.subClass "B"] ∧
    pos "A" Pred.exact "B" ∈ chainStep [pos "A" "owl:equivalentTo" "B"] ∧
    ("semapv:crossSpeciesExactMatch", "semapv:crossSpeciesExactMatch") ∈ inversePairs ∧
    (Pred.exact, Pred.exact) ∉ inversePairs ∧
    (⟨"A", Pred.exact, "C", true⟩ : Quad) ∉ chainStep [pos "A" Pred.exact "B", ⟨"B", Pred.exact, "C", true⟩] ∧
    negChain (pos "A" Pred.exact "B") ⟨"B", Pred.exact, "C", true⟩ = some ⟨"A", Pred.exact, "C", true⟩ := by
  decide +kernel

/-! ## SSSOM-O17, O18: OBO Graphs README -/

/-- SSSOM-O17, README-owlmapping "LogicalDefinitionAxioms": the example `logicalDefinitionTest.json` is
valid against the schema and has its `logicalDefinitionAxioms` array in the graph object, not under `meta` as
the text says ("placed immediately under the meta object"); the reader finds the logical definition there. -/
theorem sssom_o17_logical_definitions_under_graph :
    Obo.valid Obo.docST Obo.ldtDoc = true ∧
    (Obo.asObj Obo.ldtDoc).map (fun o => (Obo.fObjs "graphs" o).map fun g =>
      ((Obo.field "logicalDefinitionAxioms" g).isSome,
       ((Obo.field "meta" g).bind Obo.asObj).map fun m => (Obo.field "logicalDefinitionAxioms" m).isSome))
      = some [(true, some false)] ∧
    (Obo.decDoc Obo.ldtDoc).map (fun d => d.graphs.map fun g => g.logicalDefinitionAxioms.length) = some [1] := by
  decide +kernel

/-- A graph document with `allValuesFromEdges` at the top level of the graph, as README-owlmapping writes it.
Helper of this file. -/
def avfTop : Obo.J :=
  .obj [("graphs", .arr [.obj [("id", .str "g"),
    ("allValuesFromEdges", .arr [.obj [("sub", .str "C"), ("pred", .str "P"), ("obj", .str "D")]])]])]

/-- The same edge inside `domainRangeAxioms`, where the schema has it. Helper of this file. -/
def avfSchema : Obo.J :=
  .obj [("graphs", .arr [.obj [("id", .str "g"),
    ("domainRangeAxioms", .arr [.obj [("predicateId", .str "P"),
      ("allValuesFromEdges", .arr [.obj [("sub", .str "C"), ("pred", .str "P"), ("obj", .str "D")]])]])]])]

/-- SSSOM-O18, OBO Graphs README and README-owlmapping: (a) the README example uses the edge key `subj`;
the schema accepts it (nothing is required) but its edges have no subject; (b) `allValuesFromEdges` at the top level of
a graph, as README-owlmapping writes it, is accepted by the schema (other properties are allowed) but read as
nothing, while the schema's place (inside `domainRangeAxioms`) gives the edge. -/
theorem sssom_o18_readme_vs_schema :
    Obo.valid Obo.docST Obo.readmeDoc = true ∧
    (Obo.decDoc Obo.readmeDoc).map (fun d => d.graphs.map fun g => g.edges.map Obo.Edge.sub) =
      some [[none, none, none, none]] ∧
    Obo.valid Obo.docST avfTop = true ∧
    (Obo.decDoc avfTop).map (fun d => d.graphs.map fun g => g.domainRangeAxioms.length) = some [0] ∧
    Obo.valid Obo.docST avfSchema = true ∧
    (Obo.decDoc avfSchema).map (fun d => d.graphs.map fun g =>
      g.domainRangeAxioms.map fun a => a.allValuesFromEdges.length) = some [[1]] := by
  decide +kernel

end LeanSemanticWeb.Specs.Sssom.DefectProofs
