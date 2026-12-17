import LeanSemanticWeb.Specs.Csvw.Core
import LeanSemanticWeb.Specs.Csvw.Datatypes
import LeanSemanticWeb.Specs.Csvw.Model
import LeanSemanticWeb.Specs.Csvw.Parsing
import LeanSemanticWeb.Specs.Csvw.ParsingExamples
import LeanSemanticWeb.Specs.Csvw.Cells
import LeanSemanticWeb.Specs.Csvw.Metadata
import LeanSemanticWeb.Specs.Csvw.Annotate
import LeanSemanticWeb.Specs.Csvw.Csv2Rdf
import LeanSemanticWeb.Specs.Csvw.Csv2Json
import LeanSemanticWeb.Specs.Csvw.JsonText
import LeanSemanticWeb.Specs.Csvw.Examples
import LeanSemanticWeb.Specs.Csvw.MetadataExamples
import LeanSemanticWeb.Specs.Csvw.TestSuite
import LeanSemanticWeb.Specs.Csvw.Examples2
import LeanSemanticWeb.Specs.Csvw.ForeignKeyExamples
import LeanSemanticWeb.Specs.Csvw.TestSuite2
import LeanSemanticWeb.Specs.Csvw.Gap

/-!
  LeanSemanticWeb.Specs.Csvw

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
  Coverage: coverage/csvw.md.
-/

namespace LeanSemanticWeb.Specs.Csvw
end LeanSemanticWeb.Specs.Csvw
