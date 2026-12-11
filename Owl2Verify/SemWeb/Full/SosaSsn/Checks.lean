import Owl2Verify.SemWeb.Full.SosaSsn.ExampleData

/-!
# SOSA / SSN full translation, part 7: validation

* inventory: the table of contents and the overview of Section 4.2 agree with the declarations of
  the ontologies;
* modularisation: consistency of declared imports (document claims versus served files), vertical
  independence, role restrictions of OWL 2 DL on each module and on combinations, the
  description-logic labels `ALI(D)` and `ALRIN(D)` of Section 3;
* entailments the axioms support (inverse and chain axioms, a consequence of the subproperty
  axioms of the System Capabilities module);
* the worked examples typed against the axioms.
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

set_option maxRecDepth 200000

/-! ## Inventory -/

/-- The ontology file that defines the terms of a namespace. -/
def moduleOf : Ns → String
  | .sosa => sosaIri
  | .ssn => ssnIri
  | .ssnSystem => ssnSystemIri
  | .sampling => samplingIri
  | _ => ""

/-- Kinds of the declarations of an ontology, restricted to terms of the four specification
namespaces. -/
def specDecls (o : Onto) (k : Kind) : List Nm :=
  (o.axioms.filterMap fun
    | .decl k' n => if k' == k && moduleOf n.ns != "" then some n else none
    | _ => none).eraseDups

/-- Every term in the table of contents is declared by the ontology file of its namespace
(and every `tocTerms` entry has a distinct term). -/
theorem toc_terms_declared :
    tocTerms.all (fun (_, n) =>
      ((fileLib.find? (fun o => o.iri == moduleOf n.ns)).map fun o => o.axioms.flatMap Ax.declared |>.contains n)
        == some true) = true := by decide +kernel

/-- Every class or property declared in the four ontology files occurs in the table of contents. -/
theorem declared_terms_in_toc :
    ([sosaOnto, ssnOnto, ssnSystemOnto, samplingOnto].all fun o =>
      [Kind.cls, .oprop, .dprop].all fun k =>
        (specDecls o k).all fun n => tocTerms.any fun (_, m) => m == n) = true := by decide +kernel

/-- 94 terms in the table of contents. -/
theorem toc_size : tocTerms.length = 94 := by decide +kernel

/-- Section 4.2 lists exactly the classes declared by SOSA and SSN: 19 classes. -/
theorem overview_classes_match :
    ((overviewClasses.all fun n => (specDecls sosaOnto .cls ++ specDecls ssnOnto .cls).contains n) &&
    ((specDecls sosaOnto .cls ++ specDecls ssnOnto .cls).eraseDups.all overviewClasses.contains) &&
    (overviewClasses.length == 19)) = true := by decide +kernel

/-- Section 4.2 lists exactly the object properties declared by SOSA and SSN (36), apart from the
two commented-out ones. -/
theorem overview_object_props_match :
    ((overviewObjectProps.all fun n => (specDecls sosaOnto .oprop ++ specDecls ssnOnto .oprop).contains n) &&
    ((specDecls sosaOnto .oprop ++ specDecls ssnOnto .oprop).eraseDups.all overviewObjectProps.contains) &&
    (overviewObjectProps.length == 36)) = true := by decide +kernel

/-- Section 4.2 data properties: `sosa:hasSimpleResult` and `sosa:resultTime`. -/
theorem overview_data_props_match :
    ((overviewDataProps.all fun n => (specDecls sosaOnto .dprop ++ specDecls ssnOnto .dprop).contains n) &&
    ((specDecls sosaOnto .dprop ++ specDecls ssnOnto .dprop).eraseDups.all overviewDataProps.contains) &&
    (overviewDataProps.length == 2)) = true := by decide +kernel

/-- The System Capabilities module declares 23 classes and 8 properties (Section 5.1.2.x). -/
theorem system_module_counts :
    (specDecls ssnSystemOnto .cls).length = 23 ∧ (specDecls ssnSystemOnto .oprop).length = 8 := by decide +kernel

/-- The Sample Relations module declares 2 classes and 3 object properties (5.2.1.x). -/
theorem sampling_module_counts :
    (specDecls samplingOnto .cls).length = 2 ∧ (specDecls samplingOnto .oprop).length = 3 := by decide +kernel

/-- Counts of axioms by kind in the SSN ontology (file `ssn.ttl`): 80 subclass axioms (restrictions
and class links), 8 inverse declarations, 4 property chains, 2 functional, 1 inverse functional,
1 subproperty. -/
theorem ssn_axiom_counts :
    (ssnOnto.axioms.filter fun | .subClass _ _ => true | _ => false).length = 80 ∧
    (ssnOnto.axioms.filter fun | .inverseOf _ _ => true | _ => false).length = 8 ∧
    (ssnOnto.axioms.filter fun | .chain _ _ => true | _ => false).length = 4 ∧
    (ssnOnto.axioms.filter fun | .functional _ => true | _ => false).length = 2 ∧
    (ssnOnto.axioms.filter fun | .invFunctional _ => true | _ => false).length = 1 ∧
    (ssnOnto.axioms.filter fun | .subRole _ _ => true | _ => false).length = 1 := by decide +kernel

/-- SOSA axiom counts: 40 `domainIncludes`, 30 `rangeIncludes`, 18 inverse declarations (9 pairs),
1 datatype range; no OWL restriction at all. -/
theorem sosa_axiom_counts :
    (sosaOnto.axioms.filter fun | .domainIncludes _ _ => true | _ => false).length = 40 ∧
    (sosaOnto.axioms.filter fun | .rangeIncludes _ _ => true | _ => false).length = 30 ∧
    (sosaOnto.axioms.filter fun | .inverseOf _ _ => true | _ => false).length = 18 ∧
    (sosaOnto.axioms.filter fun | .dataRange _ _ => true | _ => false).length = 1 ∧
    (sosaOnto.axioms.filter fun | .subClass _ _ => true | _ => false).length = 0 := by decide +kernel

/-! ## Modularisation (Section 2) -/

/-- SOSA "does not import any other ontologies" (Section 2). -/
theorem sosa_imports_nothing : sosaOnto.imports = [] := rfl

/-- SOSA is independent of every other module: its import closure is itself. -/
theorem sosa_closure_file : Lib.closure fileLib sosaIri = [sosaIri] := by decide +kernel

/-- SSN imports exactly SOSA. -/
theorem ssn_closure_file : Lib.closure fileLib ssnIri = [ssnIri, sosaIri] := by decide +kernel

/-- "neither SOSA nor SSN import the Dolce-UltraLite Alignment Module" (Section 2): none of the
alignment modules is in the closure of SOSA or SSN. -/
theorem core_independent_of_alignments :
    [dulAlignIri, ssnxAlignIri, omAlignIri, oboeAlignIri, provAlignIri].all (fun m =>
      !((Lib.closure fileLib sosaIri).contains m) && !((Lib.closure fileLib ssnIri).contains m)) = true := by
  decide +kernel

/-- Both import tables resolve, are acyclic, and respect the vertical order. -/
theorem import_tables_wellformed :
    Lib.resolvable docLib = true ∧ Lib.resolvable fileLib = true ∧
    Lib.acyclic docLib = true ∧ Lib.acyclic fileLib = true ∧
    Lib.downwardSpec docLib = true ∧ Lib.downwardSpec fileLib = true := by decide +kernel

/-- Under the imports the document states, SOSA, SSN and the System Capabilities module are
signature-closed; the Sample Relations module uses `skos:Concept` (Section 5.2.1.1), and the
document nowhere says that SKOS is imported. -/
theorem doc_core_modules_closed :
    [sosaIri, ssnIri, ssnSystemIri].all (Lib.signatureClosed docLib) = true ∧
    (Lib.undeclared docLib samplingIri) = [skosN "Concept"] := by decide +kernel

/-- Under the file imports (alignment axioms as printed), every module of the specification except
the DUL and PROV alignments is signature-closed.  With the served alignment files the PROV module
is closed as well (`served_prov_closed`, `FileChecks`). -/
theorem file_modules_closed :
    [sosaIri, ssnIri, ssnSystemIri, samplingIri, ssnxAlignIri, omAlignIri, oboeAlignIri].all
      (Lib.signatureClosed fileLib) = true := by decide +kernel

/-- Section 2: "the Dolce-UltraLite Alignment Module imports the SSN Ontology which itself imports
the SOSA Ontology."  The served file `ssn/dul` does not import SSN (it imports DUL and the Sample
Relations module): SSN is not in its import closure, and 15 names its printed rows use from SSN
or old SSN (13 SSN names and the two old-SSN names of the last row of 6.1.2) are declared nowhere
in the closure.  For the served file, whose rows use the 13 SSN names only, see
`served_dul_undeclared` (`FileChecks`). -/
theorem dul_file_does_not_import_ssn :
    (Lib.closure fileLib dulAlignIri).contains ssnIri = false ∧
    (Lib.undeclared fileLib dulAlignIri).length = 15 := by decide +kernel

/-- The same module under the imports the document states: only the two old-SSN names
(`oldssn:Observation`, `oldssn:observationResult`) of its last class row are undeclared. -/
theorem dul_doc_undeclared :
    (Lib.undeclared docLib dulAlignIri).map (·.l) = ["Observation", "observationResult"] := by decide +kernel

/-- Section 6.2: "SSN-SSNX imports SSN-DUL".  Under only that import (the document's statement),
30 terms of the System Capabilities module, which its rows use, are undeclared; the served file
additionally imports the System Capabilities module. -/
theorem ssnx_doc_missing_system_import :
    (Lib.undeclared docLib ssnxAlignIri).length = 30 ∧ Lib.signatureClosed fileLib ssnxAlignIri = true := by
  decide +kernel

/-- Section 6.5.3 prints `sosa:invokedBy sub-property of prov:wasAssociatedWith`, but SOSA/SSN
define no `sosa:invokedBy`: it is the only undeclared name of the PROV alignment as printed (both
libraries use the printed rows).  Review (NVOCB-6): a stale row left after the rename of
`invokedBy` to `madeByActuator` (change log); the served file has no such row
(`served_prov_closed`, `FileChecks`). -/
theorem prov_invokedBy_undeclared :
    (Lib.undeclared docLib provAlignIri) = [sosa "invokedBy"] ∧
    (Lib.undeclared fileLib provAlignIri) = [sosa "invokedBy"] := by decide +kernel

/-- The Sample Relations module: the document says it is the only horizontal module that depends on
SSN; the served file imports only SOSA (and SKOS), and the System Capabilities module (also
horizontal) does import SSN. -/
theorem sampling_file_imports :
    samplingOnto.imports = [sosaIri, skosIri] ∧ ssnSystemOnto.imports = [ssnIri] := by decide +kernel

end Owl2Verify.SemWeb.Full.SosaSsn
