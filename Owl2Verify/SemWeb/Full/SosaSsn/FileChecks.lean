import Owl2Verify.SemWeb.Full.SosaSsn.Entail
import Owl2Verify.SemWeb.Full.SosaSsn.AlignFiles
import Owl2Verify.SemWeb.Full.SosaSsn.Consistency

/-!
# SOSA / SSN full translation, part 11: the served alignment files, models of the modules,
# namespaces (completion pass, December 2026)

* `servedLib`: the module library made only of the served files (the four core ontologies of
  `Core` and the five alignment files of `AlignFiles`), with the external ontologies as parameters;
* the differences between the printed tables of Section 6 and the served files, including the
  corrections of errata 6 and 7 and the points raised by the review (NVOCB-1, 3, 6, 7, 9);
* Section 2 "logically consistent on their own": models of every module (`Consistency`);
* the namespace tables of Sections 4.1, 5.1, 5.2 and 6.x.1.
Expected values come from the document, the errata page, the served Turtle files, or the
external tool runs of the review report (`audit/semweb/newdefects/vocab2.md`), as stated on each
theorem.
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

set_option maxRecDepth 200000

/-! ## The library of served files -/

/-- Modelling note: the DUL alignment file imports `http://www.w3.org/ns/sosa/sampling` (no final
slash); the document at that address is the Sample Relations ontology, whose ontology IRI is
`http://www.w3.org/ns/sosa/sampling/`.  Imports are resolved by document location, so the import
is mapped to that ontology. -/
def resolveImport (i : String) : String :=
  if i == "http://www.w3.org/ns/sosa/sampling" then samplingIri else i

/-- All axioms of the five served alignment files. -/
def servedAlignAxioms : List Ax :=
  dulFileAxioms ++ ssnxFileAxioms ++ omFileAxioms ++ oboeFileAxioms ++ provFileAxioms

/-- External ontologies (parameters) for the served files: each declares every term of its
namespace that the served alignment files use. -/
def servedExternal : List Onto := [
  externalOnto dulIri .dul servedAlignAxioms,
  externalOnto skosIri .skos (samplingOnto.axioms),
  externalOnto oboeCoreIri .oboe servedAlignAxioms,
  externalOnto provOIri .prov servedAlignAxioms,
  externalOnto isoSsfIri .iso19156 servedAlignAxioms,
  externalOnto isoSpecimenIri .iso19156 servedAlignAxioms ]

/-- The served files with their own `owl:imports`. -/
def servedLib : List Onto :=
  [ sosaOnto, ssnOnto, ssnSystemOnto, samplingOnto,
    { iri := dulAlignIri, imports := dulFileImports.map resolveImport, axioms := dulFileAxioms },
    { iri := ssnxAlignIri, imports := ssnxFileImports.map resolveImport, axioms := ssnxFileAxioms },
    { iri := omAlignIri, imports := omFileImports.map resolveImport, axioms := omFileAxioms },
    { iri := oboeAlignIri, imports := oboeFileImports.map resolveImport, axioms := oboeFileAxioms },
    { iri := provAlignIri, imports := provFileImports.map resolveImport, axioms := provFileAxioms } ]
  ++ servedExternal

/-- The import lists that `fileLib` uses for the alignment modules are those of the served files
(after resolving the DUL file's `sampling` import). -/
theorem served_imports_match_fileLib :
    dulFileImports.map resolveImport = [dulIri, samplingIri] ∧
    ssnxFileImports = [ssnSystemIri, dulIri, dulAlignIri] ∧
    omFileImports = [isoSsfIri, isoSpecimenIri, sosaIri] ∧
    oboeFileImports = [oboeCoreIri, sosaIri] ∧
    provFileImports = [provOIri, sosaIri] := by decide +kernel

/-- The DUL alignment file names the Sample Relations module by an IRI that is not its ontology
IRI (no final slash). -/
theorem served_dul_sampling_import_iri :
    dulFileImports.contains samplingIri = false ∧
    dulFileImports.contains "http://www.w3.org/ns/sosa/sampling" = true := by decide +kernel

/-- The served library resolves, is acyclic and respects the vertical order of Section 2. -/
theorem served_lib_wellformed :
    Lib.resolvable servedLib = true ∧ Lib.acyclic servedLib = true ∧
    Lib.downwardSpec servedLib = true := by decide +kernel

/-- With the served files every module except the DUL alignment is signature-closed (in particular
the PROV alignment, whose served file has no `sosa:invokedBy`; review NVOCB-6). -/
theorem served_modules_closed :
    [sosaIri, ssnIri, ssnSystemIri, samplingIri, ssnxAlignIri, omAlignIri, oboeAlignIri,
      provAlignIri].all (Lib.signatureClosed servedLib) = true := by decide +kernel

/-- Review NVOCB-6: the served PROV alignment uses no `sosa:invokedBy` (the printed row is
stale) and is signature-closed. -/
theorem served_prov_closed :
    (provFileAxioms.flatMap Ax.used).contains (sosa "invokedBy") = false ∧
    Lib.signatureClosed servedLib provAlignIri = true := by decide +kernel

/-- Section 2 claim versus the served DUL alignment: SSN is not in its import closure, and the 13
SSN names its axioms use (4 classes, 9 object properties, counted in `ssn-dul.ttl`) are declared
nowhere in the closure.  (`dul_file_does_not_import_ssn` counts 15 for the printed rows, which add
two old-SSN names.) -/
theorem served_dul_undeclared :
    (Lib.closure servedLib dulAlignIri).contains ssnIri = false ∧
    (Lib.undeclared servedLib dulAlignIri).length = 13 ∧
    (Lib.undeclared servedLib dulAlignIri).all (fun n => n.ns == .ssn) = true := by decide +kernel

/-! ## Printed tables versus served files (Section 6, errata 6 and 7) -/

/-- Errata 7 (6.1): the served DUL file has the relaxed row `sosa:FeatureOfInterest ⊑ dul:Entity`
and not the printed union row. -/
theorem served_dul_errata7 :
    dulFileAxioms.contains (scn (sosa "FeatureOfInterest") (dul "Entity")) = true ∧
    dulFileAxioms.contains (.subClass (ca (sosa "FeatureOfInterest"))
      (.union (ca (dul "Event")) (.union (ca (dul "Object")) (ca (dul "InformationEntity"))))) = false := by
  decide +kernel

/-- 6.2 (review NVOCB-2, NVOCB-3, NVOCB-8; errata 6 and 7): the served SSNX file has the second
chain of `oldssn:observes` only; it has no number restriction on `oldssn:sensingMethodUsed`, no row
`oldssn:hasSurvivalRange ⊑ sosa:hasResult`; `oldssn:hasValue` and `oldssn:observationResult` are
sub-properties (not equivalents) of `sosa:hasResult` (errata 6); `oldssn:FeatureOfInterest` is a
subclass (not an equivalent) of `sosa:FeatureOfInterest` (errata 7). -/
theorem served_ssnx_vs_printed :
    ssnxFileAxioms.contains ssnxChain1 = false ∧
    ssnxFileAxioms.contains ssnxChain2 = true ∧
    ssnxFileAxioms.contains (qcOld (old "Observation") (old "sensingMethodUsed") (old "Sensing")) = false ∧
    ssnxFileAxioms.contains (allOld (old "Observation") (old "sensingMethodUsed") (old "Sensing")) = true ∧
    ssnxFileAxioms.contains (spn (old "hasSurvivalRange") (sosa "hasResult")) = false ∧
    ssnxFileAxioms.contains (epn (old "hasValue") (sosa "hasResult")) = false ∧
    ssnxFileAxioms.contains (spn (old "hasValue") (sosa "hasResult")) = true ∧
    ssnxFileAxioms.contains (epn (old "observationResult") (sosa "hasResult")) = false ∧
    ssnxFileAxioms.contains (spn (old "observationResult") (sosa "hasResult")) = true ∧
    ssnxFileAxioms.contains (ecn (old "FeatureOfInterest") (sosa "FeatureOfInterest")) = false ∧
    ssnxFileAxioms.contains (scn (old "FeatureOfInterest") (sosa "FeatureOfInterest")) = true := by
  decide +kernel

/-- Review NVOCB-3: the served SSNX file, with SOSA, SSN and the System Capabilities module, has no
non-simple property in a number restriction (the violation of `ssnx_nonsimple_cardinality` is in
the printed table only); OWL API found the served closure in OWL 2 DL apart from one SKOS
declaration. -/
theorem served_ssnx_simple :
    simpleViolations (sosaOnto.axioms ++ ssnOnto.axioms ++ ssnSystemOnto.axioms ++ ssnxFileAxioms) = [] := by
  decide +kernel

/-- Review NVOCB-2: the served SSNX file gives a regular property hierarchy. -/
theorem served_ssnx_regular :
    regularHierarchy (sosaOnto.axioms ++ ssnOnto.axioms ++ ssnSystemOnto.axioms ++ ssnxFileAxioms) = true := by
  decide +kernel

/-- Review NVOCB-7 (6.4): the served OBOE file states `oboe:Measurement ≡ sosa:Observation` (the
table prints a subclass) and the three properties `hasValue`, `usesProtocol`, `usesMethod` as
sub-properties (the table prints "equivalent property"; the sentence below the table says
sub-property). -/
theorem served_oboe_vs_printed :
    oboeFileAxioms.contains (ecn (oboeN "Measurement") (sosa "Observation")) = true ∧
    oboeFileAxioms.contains (scn (oboeN "Measurement") (sosa "Observation")) = false ∧
    (oboePropertyRowsText.all oboeFileAxioms.contains) = true ∧
    (oboePropertyRowsTable.any fun a => a != epn (oboeN "ofCharacteristic") (sosa "observedProperty") &&
      oboeFileAxioms.contains a) = false := by decide +kernel

/-- Review NVOCB-1 on the served OBOE file: with SSN, `sosa:hasFeatureOfInterest` is non-simple
(chain of the file) and restricted by `EXACTLY 1` in SSN (OWL API: three
UseOfNonSimplePropertyInCardinalityRestriction on `hasFeatureOfInterest`); with SOSA alone it is
fine. -/
theorem served_ssn_with_oboe_not_dl :
    simpleViolations (ssnOnto.axioms ++ sosaOnto.axioms ++ oboeFileAxioms) = [rn (sosa "hasFeatureOfInterest")] ∧
    roleRestrictionsOk (sosaOnto.axioms ++ oboeFileAxioms) = true := by decide +kernel

/-- The served PROV file has every printed row of 6.5 except the stale `sosa:invokedBy` row. -/
theorem served_prov_vs_printed :
    provRows.filter (fun a => !provFileAxioms.contains a) = [spn (sosa "invokedBy") (provN "wasAssociatedWith")] := by
  decide +kernel

/-- Section 6.3 (review NVOCB-9): every printed row of the O&M tables except one, and every
file-only row of `omFileOnlyRows` other than the disjoint union, is in the served file.  The
exception: the text prints `iso19156-sp:SF_Specimen.processingDetails sub-property of
sosa:isResultOf`, the file has `iso19156-sp:PreparationStep.processingDetails` instead.  The
disjoint union is written in the file on a blank-node class that is `owl:equivalentClass` to
`sosa:Procedure`. -/
theorem served_om_vs_printed :
    (omClassRows ++ omPropertyRows).filter (fun a => !omFileAxioms.contains a) =
      [spn (omC "sp/SF_Specimen.processingDetails") (sosa "isResultOf")] ∧
    omFileAxioms.contains (spn (omC "sp/PreparationStep.processingDetails") (sosa "isResultOf")) = true ∧
    (omFileOnlyRows.drop 1).all omFileAxioms.contains = true ∧
    omFileAxioms.contains (.equivClass (ca (sosa "Procedure")) (ca ⟨.sosaOm, "_:b3"⟩)) = true ∧
    omFileAxioms.contains (.disjointUnion ⟨.sosaOm, "_:b3"⟩
      [ca (somN "ActuationProcedure"), ca (somN "ObservationProcedure"), ca (somN "SamplingProcedure")]) = true := by
  decide +kernel

/-- Consequence of the served O&M file UNDER THIS TRANSLATION'S READING (review NVOCB-9): every
`sosa:Procedure` is one of the three utility classes, and no procedure is both an observation and a
sampling procedure.  The reading: the blank node `_:b3` that the file makes equivalent to
`sosa:Procedure` is taken as a declared class and `owl:disjointUnionOf` is read on it
(`omFileAxioms`).  That triple pattern has no image in the OWL 2 RDF mapping (a `DisjointUnion`
takes a named class), and it is not what OWL tools compute: OWL API 4.5.29 and 5.1.20 keep the
pairwise disjointness (second conjunct) but drop the covering (first conjunct), so HermiT and
Openllet accept a procedure of none of the three kinds (second correction pass, review XVOC-12).
The theorem is a fact about the intended partition, not about the file as OWL tools parse it. -/
theorem served_om_procedure_partition :
    Entails omFileAxioms (.subClass (ca (sosa "Procedure"))
      (.union (ca (somN "ActuationProcedure")) (.union (ca (somN "ObservationProcedure")) (ca (somN "SamplingProcedure"))))) ∧
    Entails omFileAxioms (.disjointWith (ca (somN "ObservationProcedure")) (ca (somN "SamplingProcedure"))) := by
  constructor
  · intro I hI x hx
    have he : (Ax.equivClass (ca (sosa "Procedure")) (ca ⟨.sosaOm, "_:b3"⟩)).sat I := hI _ (by decide +kernel)
    have hd : (Ax.disjointUnion ⟨.sosaOm, "_:b3"⟩
      [ca (somN "ActuationProcedure"), ca (somN "ObservationProcedure"), ca (somN "SamplingProcedure")]).sat I :=
      hI _ (by decide +kernel)
    simp only [Ax.sat, CE.ev] at he hd hx ⊢
    obtain ⟨d, hdm, hdx⟩ := (hd.1 x).mp ((he x).mp hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl | rfl
    · exact Or.inl hdx
    · exact Or.inr (Or.inl hdx)
    · exact Or.inr (Or.inr hdx)
  · exact entails_of_mem (by decide +kernel)

/-! ## Section 2: "logically consistent on their own" -/

/-- Section 2: SOSA, SSN, the System Capabilities module and the Sample Relations module, each with
its import closure, are consistent, and every named class is satisfiable (one model in which every
class is non-empty).  The external SKOS ontology is a parameter. -/
theorem core_modules_consistent :
    ([sosaIri, ssnIri, ssnSystemIri, samplingIri].all fun i =>
      (Lib.axiomsOf fileLib i).all (Ax.ptB allT allT allT)) = true := by decide +kernel

theorem sosa_consistent : Consistent (Lib.axiomsOf fileLib sosaIri) :=
  consistent_of_ptB allT allT allT _ (by decide +kernel)
theorem ssn_consistent : Consistent (Lib.axiomsOf fileLib ssnIri) :=
  consistent_of_ptB allT allT allT _ (by decide +kernel)
theorem system_consistent : Consistent (Lib.axiomsOf fileLib ssnSystemIri) :=
  consistent_of_ptB allT allT allT _ (by decide +kernel)
theorem sampling_consistent : Consistent (Lib.axiomsOf fileLib samplingIri) :=
  consistent_of_ptB allT allT allT _ (by decide +kernel)

/-- No named class of SOSA, SSN and the System Capabilities module is unsatisfiable (HermiT, in the
first pass: no unsatisfiable class). -/
theorem system_closure_all_classes_satisfiable (c : Nm) :
    ClassSatisfiable (Lib.axiomsOf fileLib ssnSystemIri) c :=
  satisfiable_of_ptB allT allT allT _ (by decide +kernel) c rfl

/-- The served DUL, OBOE and PROV alignment files with their import closures (external ontologies
as parameters) are consistent, with every named class satisfiable. -/
theorem served_dul_oboe_prov_consistent :
    ([dulAlignIri, oboeAlignIri, provAlignIri].all fun i =>
      (Lib.axiomsOf servedLib i).all (Ax.ptB allT allT allT)) = true := by decide +kernel

/-- Class choice for the O&M model: every class except two of the three disjoint utility classes. -/
def omS : Nm → Bool := fun n => !(n == somN "ActuationProcedure" || n == somN "SamplingProcedure")

/-- The served O&M alignment with its import closure is consistent (a model in which
`sosa:Procedure` is an observation procedure). -/
theorem served_om_consistent : Consistent (Lib.axiomsOf servedLib omAlignIri) :=
  consistent_of_ptB omS allT allT _ (by decide +kernel)

/-- Class and property choice for the SSNX model: the disjoint classes `oldssn:Input` /
`oldssn:Output` force one of them (and its SSN equivalent, with the `hasInput` properties) empty. -/
def ssnxS : Nm → Bool := fun n => !(n == old "Input" || n == ssn "Input")
def ssnxR : Nm → Bool := fun n => !(n == old "hasInput" || n == ssn "hasInput")

/-- The served SSNX alignment (the whole old SSN ontology included) with its import closure
(System Capabilities, SSN, SOSA, the DUL alignment, Sample Relations; DUL and SKOS as parameters)
is consistent. -/
theorem served_ssnx_consistent : Consistent (Lib.axiomsOf servedLib ssnxAlignIri) :=
  consistent_of_ptB ssnxS ssnxR allT _ (by decide +kernel)

/-! ## Namespaces (Sections 4.1, 5.1, 5.2, 6.1.1, 6.2.1, 6.3.2, 6.4.1, 6.5.1) -/

/-- The prefix tables of the document, verbatim: (prefix, namespace). -/
def prefixTables : List (String × String) := [
  ("ssn", "http://www.w3.org/ns/ssn/"), ("sosa", "http://www.w3.org/ns/sosa/"),
  ("ssn-system", "http://www.w3.org/ns/ssn/systems/"), ("sampling", "http://www.w3.org/ns/sosa/sampling/"),
  ("dul", "http://www.ontologydesignpatterns.org/ont/dul/DUL.owl#"),
  ("oldssn", "http://purl.oclc.org/NET/ssnx/ssn#"),
  ("sosa-om", "http://www.w3.org/ns/sosa/om#"),
  ("iso19156-gfi", "http://def.isotc211.org/iso19156/2011/GeneralFeatureInstance#"),
  ("iso19156-om", "http://def.isotc211.org/iso19156/2011/Observation#"),
  ("iso19156-sf", "http://def.isotc211.org/iso19156/2011/SamplingFeature#"),
  ("iso19156-sfs", "http://def.isotc211.org/iso19156/2011/SpatialSamplingFeature#"),
  ("iso19156-sp", "http://def.isotc211.org/iso19156/2011/Specimen#"),
  ("oboe", "http://ecoinformatics.org/oboe/oboe.1.0/oboe-core.owl#"),
  ("prov", "http://www.w3.org/ns/prov#"), ("sp", "http://www.w3.org/ns/sosa/prov/") ]

/-- A representative name for each prefix of the tables. -/
def prefixNs : String → Option Nm
  | "ssn" => some (ssn "")
  | "sosa" => some (sosa "")
  | "ssn-system" => some (ssnS "")
  | "sampling" => some (samp "")
  | "dul" => some (dul "")
  | "oldssn" => some (old "")
  | "sosa-om" => some (somN "")
  | "iso19156-gfi" => some (iso "gfi/")
  | "iso19156-om" => some (iso "om/")
  | "iso19156-sf" => some (iso "sf/")
  | "iso19156-sfs" => some (iso "sfs/")
  | "iso19156-sp" => some (iso "sp/")
  | "oboe" => some (oboeN "")
  | "prov" => some (provN "")
  | "sp" => some (spN "")
  | _ => none

/-- Every prefix of the document's tables denotes the namespace the translation uses for it. -/
theorem prefix_tables_match :
    prefixTables.all (fun (p, i) => (prefixNs p).map Nm.iri == some i) = true := by decide +kernel

/-- Section 4.1, 5.1, 5.2: "The SSN ontology is available at http://www.w3.org/ns/ssn/" (and the
same for SOSA, System Capabilities, Sample Relations): ontology IRI = namespace IRI. -/
theorem ontology_iris_are_namespaces :
    sosaOnto.iri = Ns.iri .sosa ∧ ssnOnto.iri = Ns.iri .ssn ∧
    ssnSystemOnto.iri = Ns.iri .ssnSystem ∧ samplingOnto.iri = Ns.iri .sampling := by decide +kernel

/-! ## `rdfs:isDefinedBy` of the core files -/

/-- `rdfs:isDefinedBy` (metadata of the core files, `AlignFiles`): in SOSA, SSN and the System
Capabilities file every term is defined by the ontology of its own namespace, except
`ssn-system:qualityOfObservation`, whose IRI is `http://www.w3.org/ns/ssn/systems/qualityOfObservation`
(5.1.2.32) but which the System Capabilities file says is defined by `ssn:`; the Sample Relations
file has no `rdfs:isDefinedBy` triple. -/
theorem core_isDefinedBy :
    ((sosaDefinedBy ++ ssnDefinedBy ++ ssnSystemDefinedBy).filter (fun (n, o) => o != n.ns.iri)).map (·.1) =
      [ssnS "qualityOfObservation"] ∧
    samplingDefinedBy = [] := by decide +kernel

end Owl2Verify.SemWeb.Full.SosaSsn
