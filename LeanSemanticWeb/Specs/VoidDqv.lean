import LeanSemanticWeb.Specs.VoidDqv.Core
import LeanSemanticWeb.Specs.VoidDqv.VoidData
import LeanSemanticWeb.Specs.VoidDqv.Void
import LeanSemanticWeb.Specs.VoidDqv.VoidChecks
import LeanSemanticWeb.Specs.VoidDqv.DqvData
import LeanSemanticWeb.Specs.VoidDqv.Dqv
import LeanSemanticWeb.Specs.VoidDqv.DqvChecks
import LeanSemanticWeb.Specs.VoidDqv.DqvExamples
import LeanSemanticWeb.Specs.VoidDqv.DuvData
import LeanSemanticWeb.Specs.VoidDqv.Duv
import LeanSemanticWeb.Specs.VoidDqv.VcardData
import LeanSemanticWeb.Specs.VoidDqv.Vcard
import LeanSemanticWeb.Specs.VoidDqv.VcardChecks

/-!
  LeanSemanticWeb.Specs.VoidDqv
  Translation of three W3C vocabulary documents and their vocabulary files:

  1. "Describing Linked Datasets with the VoID Vocabulary", W3C Interest Group Note 3 March 2011,
     and the VoID RDFS/OWL file (parts `VoidData`, `Void`, `VoidChecks`);
  2. "Data on the Web Best Practices: Data Quality Vocabulary" and "... Dataset Usage
     Vocabulary", W3C Working Group Notes 15 December 2016, and their files (parts `DqvData`,
     `Dqv`, `DuvData`, `Duv`);
  3. "vCard Ontology - for describing People and Organizations", W3C Interest Group Note
     22 May 2014, and its OWL file (parts `VcardData`, `Vcard`).

  `Core` holds the shared RDF/OWL machinery: terms, triples, a small OWL class-expression
  language with an RDF-based set semantics, a sound forward-chaining closure, and the "checking
  reading" of domains and ranges.  The coverage file is coverage/void-dqv.md.
-/

namespace LeanSemanticWeb.Specs.VoidDqv

/-- The main results, collected (see the parts for statements and documentation). -/
theorem main_results :
    Void.voidExamples.all (fun e => hardCheck basicDatatypes Void.voidAll e.2 == []) = true ∧
    Vcard.vcardExamples.all (fun e => hardCheck basicDatatypes Vcard.vcardFile e.2 == []) = true :=
  ⟨Void.examples_no_hard_findings, Vcard.examples_no_hard_findings⟩

end LeanSemanticWeb.Specs.VoidDqv
