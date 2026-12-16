import Owl2Verify.SemWeb.Full.Sparql12.Terms
import Owl2Verify.SemWeb.Full.Sparql12.Syntax
import Owl2Verify.SemWeb.Full.Sparql12.Expr
import Owl2Verify.SemWeb.Full.Sparql12.Algebra
import Owl2Verify.SemWeb.Full.Sparql12.Translate
import Owl2Verify.SemWeb.Full.Sparql12.Results
import Owl2Verify.SemWeb.Full.Sparql12.Update
import Owl2Verify.SemWeb.Full.Sparql12.Entailment
import Owl2Verify.SemWeb.Full.Sparql12.Protocol
import Owl2Verify.SemWeb.Full.Sparql12.Functions
import Owl2Verify.SemWeb.Full.Sparql12.GraphMgmt
import Owl2Verify.SemWeb.Full.Sparql12.Examples

/-!
  Owl2Verify.SemWeb.Full.Sparql12

  Translation of what is new or changed in SPARQL 1.2 relative to SPARQL 1.1 (W3C Working
  Drafts, fetched 11 December 2026): Query Language (main document), Update, Query Results
  JSON / XML / CSV-TSV, Entailment Regimes, Protocol.  Coverage, the section-by-section diff
  against SPARQL 1.1 and observations: audit/semweb/coverage/sparql12.md.

  Parts:
  * `Terms`      RDF 1.2 terms (triple terms, directional literals), datasets, variables,
                 solution mappings, triple patterns with nested triple patterns, BGP matching
                 (18.4), property path expressions;
  * `Syntax`     4.3 reified triples / annotation syntax and their expansion, 18.3.2.2 blank
                 node replacement, 4.4 VERSION, 19.2 escape processing, LANG_DIR;
  * `Expr`       17.2 errors and EBV, 17.3 operator mapping, 17.4 functions (sameValue,
                 LANGDIR, hasLANG, hasLANGDIR, STRLANGDIR, TRIPLE, SUBJECT, ...), 15.1 ordering;
  * `Algebra`    18.2 algebraic syntax and 18.5/18.6 evaluation with mu_ctx;
  * `Translate`  18.3 translation of graph patterns and SELECT;
  * `Functions`  17.4 IRI, BNODE, UUID, STRUUID, langMATCHES, REGEX, REPLACE, ENCODE_FOR_URI,
                 numeric, date-time and hash functions (XPath etc. as arguments);
  * `GraphMgmt`  Update 4.3.5 / 4.4 CLEAR, CREATE, DROP, 3.2 COPY, MOVE, ADD; Query 18.4.2
                 scoping graph;
  * `Results`, `Update`, `Entailment`, `Protocol`   the secondary documents;
  * `Examples`   the document's examples and tables as checks.
-/
