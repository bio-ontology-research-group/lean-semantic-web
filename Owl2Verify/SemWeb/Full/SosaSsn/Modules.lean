import Owl2Verify.SemWeb.Full.SosaSsn.Align
import Owl2Verify.SemWeb.Full.SosaSsn.Inventory

/-!
# SOSA / SSN full translation, part 4: modularisation (Sections 2, 5, 6) and import consistency

Section 2: "Our modularization uses the first approach by composing the ontology into several
modules that use owl:import statements, whereby we distinguish two methods ... a vertical
segmentation and a horizontal segmentation."  The module library is built twice: once with the
imports the document states in prose (`docLib`) and once with the `owl:imports` triples of the
served Turtle files (`fileLib`); the consistency of each is checked by the functions of part 1.
External ontologies (DUL, OBOE core, PROV-O, ISO 19156, SKOS) are parameters: an external ontology
is assumed to declare every term the alignments use from its namespace (`externalOnto`).
-/

namespace Owl2Verify.SemWeb.Full.SosaSsn

def sosaIri : String := "http://www.w3.org/ns/sosa/"
def ssnIri : String := "http://www.w3.org/ns/ssn/"
def ssnSystemIri : String := "http://www.w3.org/ns/ssn/systems/"
def samplingIri : String := "http://www.w3.org/ns/sosa/sampling/"
def dulAlignIri : String := "http://www.w3.org/ns/ssn/dul"
def ssnxAlignIri : String := "http://www.w3.org/2017/01/ssn-ssnx/"
def omAlignIri : String := "http://www.w3.org/ns/sosa/om"
def oboeAlignIri : String := "http://www.w3.org/ns/sosa/oboe"
def provAlignIri : String := "http://www.w3.org/ns/sosa/prov"
def dulIri : String := "http://www.ontologydesignpatterns.org/ont/dul/DUL.owl"
def skosIri : String := "http://www.w3.org/2004/02/skos/core"
def oboeCoreIri : String := "http://ecoinformatics.org/oboe/oboe.1.0/oboe-core.owl"
def provOIri : String := "http://www.w3.org/ns/prov-o#"
def isoSsfIri : String := "http://def.isotc211.org/iso19156/2011/SpatialSamplingFeature"
def isoSpecimenIri : String := "http://def.isotc211.org/iso19156/2011/Specimen"

/-- Declarations (as classes, for the purpose of the signature check) of every name of namespace
`n` used by the axioms `axs`. -/
def usedDecls (n : Ns) (axs : List Ax) : List Ax :=
  ((axs.flatMap Ax.used).filter (fun x => x.ns == n)).eraseDups.map (Ax.decl .cls)

/-- An external ontology: parameter, assumed to declare every used term of its namespace. -/
def externalOnto (iri : String) (n : Ns) (axs : List Ax) : Onto :=
  { iri := iri, imports := [], axioms := usedDecls n axs }

/-- Rows of all alignment tables, used to determine which external names are used. -/
def allAlignRows : List Ax :=
  dulRows ++ ssnxRows ++ omRows ++ omFileOnlyRows ++ oboeRows ++ provRows

def externalOntos : List Onto := [
  externalOnto dulIri .dul allAlignRows,
  externalOnto skosIri .skos (samplingOnto.axioms),
  externalOnto oboeCoreIri .oboe allAlignRows,
  externalOnto provOIri .prov allAlignRows,
  externalOnto isoSsfIri .iso19156 allAlignRows,
  externalOnto isoSpecimenIri .iso19156 allAlignRows ]

/-- The alignment ontologies, parametrised by their import lists. -/
def dulAlignOnto (imps : List String) : Onto :=
  { iri := dulAlignIri, imports := imps, axioms := dulRows }
/-- SSNX: the old SSN terms are declared by the module itself (the served file is the old SSN
ontology). -/
def ssnxAlignOnto (imps : List String) (rows : List Ax) : Onto :=
  { iri := ssnxAlignIri, imports := imps, axioms := rows ++ usedDecls .oldssn rows }
def omAlignOnto (imps : List String) : Onto :=
  { iri := omAlignIri, imports := imps, axioms := omRows ++ omFileOnlyRows }
def oboeAlignOnto (imps : List String) : Onto :=
  { iri := oboeAlignIri, imports := imps, axioms := oboeRows }
def provAlignOnto (imps : List String) : Onto :=
  { iri := provAlignIri, imports := imps, axioms := provRows }

/-- Imports as the served Turtle files declare them (`owl:imports` triples), with the alignment
modules' axioms as the document's tables print them (the four core modules are the served files).
Completion pass: the library made only of the served files, alignment axioms included, is
`servedLib` (`FileChecks`).  Modelling note: the DUL alignment file imports
`http://www.w3.org/ns/sosa/sampling` (no final slash) while the Sample Relations ontology IRI is
`http://www.w3.org/ns/sosa/sampling/`; here the import is resolved to that ontology. -/
def fileLib : List Onto :=
  [ sosaOnto, ssnOnto, ssnSystemOnto, samplingOnto,
    dulAlignOnto [dulIri, samplingIri],
    ssnxAlignOnto [ssnSystemIri, dulIri, dulAlignIri] ssnxRowsFile,
    omAlignOnto [isoSsfIri, isoSpecimenIri, sosaIri],
    oboeAlignOnto [oboeCoreIri, sosaIri],
    provAlignOnto [provOIri, sosaIri] ] ++ externalOntos

/-- Imports as the document's prose states them: Section 2 ("the Dolce-UltraLite Alignment Module
imports the SSN Ontology which itself imports the SOSA Ontology"; "Only one horizontal module that
is dependent on the SSN ontology ... the Sample Relations Module"), Section 6.2 ("SSN-SSNX imports
SSN-DUL"), and, for the other modules, the SOSA import their titles imply (6.3 to 6.5 "alignment of
SOSA to ..."; the external ontology each one aligns to is named in 6.3 to 6.5). The System Capabilities Module is horizontal on SSN (the file says so; the prose of
5.1 is silent). -/
def docLib : List Onto :=
  [ sosaOnto, { ssnOnto with imports := [sosaIri] }, ssnSystemOnto,
    { samplingOnto with imports := [ssnIri] },
    dulAlignOnto [ssnIri, dulIri],
    ssnxAlignOnto [dulAlignIri] ssnxRows,
    omAlignOnto [isoSsfIri, isoSpecimenIri, sosaIri],
    oboeAlignOnto [oboeCoreIri, sosaIri],
    provAlignOnto [provOIri, sosaIri] ] ++ externalOntos

/-- Vertical level: SOSA is the core (0); a vertical module sits above what it imports.  Horizontal
modules are not leveled (they "may depend on each other"). -/
def level (i : String) : Nat :=
  if i == sosaIri then 0
  else if i == ssnIri || i == omAlignIri || i == oboeAlignIri || i == provAlignIri then 1
  else if i == dulAlignIri then 2
  else if i == ssnxAlignIri then 3
  else 0

/-- Layer of a module. -/
inductive Layer | core | vertical | horizontal deriving DecidableEq, Repr

def layerOf (i : String) : Layer :=
  if i == sosaIri then .core
  else if i == ssnSystemIri || i == samplingIri then .horizontal
  else .vertical

/-- The modules of the specification (Figure 1), each with its layer. -/
def specModules : List (String × Layer) :=
  [(sosaIri, .core), (ssnIri, .vertical), (dulAlignIri, .vertical), (ssnxAlignIri, .vertical),
   (omAlignIri, .vertical), (oboeAlignIri, .vertical), (provAlignIri, .vertical),
   (ssnSystemIri, .horizontal), (samplingIri, .horizontal)]

/-- Section 2 "Vertical Segmentation": vertical modules "directionally owl:import lower level
modules".  Checked: every import of a core or vertical module that is itself a core or vertical
module of the specification goes to a strictly lower level; horizontal modules are exempt. -/
def Lib.downwardSpec (lib : List Onto) : Bool :=
  specModules.all fun (i, l) =>
    l == .horizontal ||
    match lib.find? (fun o => o.iri == i) with
    | none => false
    | some o => o.imports.all fun j =>
        match specModules.find? (fun (k, _) => k == j) with
        | none => true
        | some (_, lj) => lj == .horizontal || level j < level i

/-- The ontologies of the specification's own modules (without the external parameters). -/
def specIris : List String := specModules.map (·.1)

end Owl2Verify.SemWeb.Full.SosaSsn
