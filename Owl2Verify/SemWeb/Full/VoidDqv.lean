import Owl2Verify.SemWeb.Full.VoidDqv.Core
import Owl2Verify.SemWeb.Full.VoidDqv.VoidData
import Owl2Verify.SemWeb.Full.VoidDqv.Void
import Owl2Verify.SemWeb.Full.VoidDqv.VoidChecks
import Owl2Verify.SemWeb.Full.VoidDqv.DqvData
import Owl2Verify.SemWeb.Full.VoidDqv.Dqv
import Owl2Verify.SemWeb.Full.VoidDqv.DqvChecks
import Owl2Verify.SemWeb.Full.VoidDqv.DqvExamples
import Owl2Verify.SemWeb.Full.VoidDqv.DuvData
import Owl2Verify.SemWeb.Full.VoidDqv.Duv
import Owl2Verify.SemWeb.Full.VoidDqv.VcardData
import Owl2Verify.SemWeb.Full.VoidDqv.Vcard
import Owl2Verify.SemWeb.Full.VoidDqv.VcardChecks

/-!
  Owl2Verify.SemWeb.Full.VoidDqv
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
  reading" of domains and ranges.  The coverage file is audit/semweb/coverage/void-dqv.md.
-/

namespace Owl2Verify.SemWeb.Full.VoidDqv

/-- The main results, collected (see the parts for statements and documentation). -/
theorem main_results :
    Void.voidExamples.all (fun e => hardCheck basicDatatypes Void.voidAll e.2 == []) = true ∧
    Vcard.vcardExamples.all (fun e => hardCheck basicDatatypes Vcard.vcardFile e.2 == []) = true :=
  ⟨Void.examples_no_hard_findings, Vcard.examples_no_hard_findings⟩

end Owl2Verify.SemWeb.Full.VoidDqv
