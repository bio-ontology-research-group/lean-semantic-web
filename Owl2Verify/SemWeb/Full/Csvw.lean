import Owl2Verify.SemWeb.Full.Csvw.Core
import Owl2Verify.SemWeb.Full.Csvw.Datatypes
import Owl2Verify.SemWeb.Full.Csvw.Model
import Owl2Verify.SemWeb.Full.Csvw.Parsing
import Owl2Verify.SemWeb.Full.Csvw.ParsingExamples
import Owl2Verify.SemWeb.Full.Csvw.Cells
import Owl2Verify.SemWeb.Full.Csvw.Metadata
import Owl2Verify.SemWeb.Full.Csvw.Annotate
import Owl2Verify.SemWeb.Full.Csvw.Csv2Rdf
import Owl2Verify.SemWeb.Full.Csvw.Csv2Json
import Owl2Verify.SemWeb.Full.Csvw.JsonText
import Owl2Verify.SemWeb.Full.Csvw.Examples
import Owl2Verify.SemWeb.Full.Csvw.MetadataExamples
import Owl2Verify.SemWeb.Full.Csvw.TestSuite
import Owl2Verify.SemWeb.Full.Csvw.Examples2
import Owl2Verify.SemWeb.Full.Csvw.ForeignKeyExamples
import Owl2Verify.SemWeb.Full.Csvw.TestSuite2
import Owl2Verify.SemWeb.Full.Csvw.Gap

/-!
  Owl2Verify.SemWeb.Full.Csvw

  The CSV on the Web Recommendations (W3C, 17 December 2015):
  * Model for Tabular Data and Metadata on the Web — `Model` (§4 the annotated tabular data
    model), `Parsing` (§7.5 grammar, §8 dialect flags and parsing algorithm), `Cells` (§6.4
    parsing cells, §4.6 datatypes and constraints), `Annotate` (§5 locating metadata, §6.1
    creating annotated tables, §6.6 validation);
  * Metadata Vocabulary for Tabular Data — `Metadata` (property catalogue and types, error
    rules, §5.8 common properties and Appendix A, §6 normalization, dialects, datatypes,
    compatibility, URL compaction);
  * Generating RDF from Tabular Data on the Web — `Csv2Rdf`;
  * Generating JSON from Tabular Data on the Web — `Csv2Json`.
  Shared definitions (strings, decimals, JSON values, RDF terms, prefixes, and the parameters
  `Params` for what is delegated to other specifications) are in `Core`; XML Schema datatypes
  in `Datatypes`.  Examples and a sample of the test suite are in `ParsingExamples`,
  `Examples`, `MetadataExamples` and `TestSuite` (with the JSON reader `JsonText`); the
  completion pass (December 2026) added `Examples2` (csv2rdf §7.2 and §7.4, csv2json §6.2 and
  §6.4, csv2rdf Appendix A), `ForeignKeyExamples` (Metadata §5.5.2) and `TestSuite2` (a
  further sample of the test suite).
  Coverage: audit/semweb/coverage/csvw.md.
-/

namespace Owl2Verify.SemWeb.Full.Csvw
end Owl2Verify.SemWeb.Full.Csvw
