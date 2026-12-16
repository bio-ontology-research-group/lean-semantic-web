/-
OWL 2 RL in RIF (Second Edition), W3C Working Group Note 5 February 2013, and Dublin Core to
PROV Mapping (PROV-DC), W3C Working Group Note 30 April 2013 -- Lean translation.

Parts (each compiled on its own, in this order):
* `Basic`     -- RDF terms over the OWL 2 RL vocabulary and datatypes, graphs, RDF lists, a
                 datatype map (parameter) with a small concrete instance;
* `Profiles`  -- OWL 2 Profiles Section 4.3, Tables 3-9: all 78 OWL 2 RL/RDF rows as data, their
                 instantiation (LIST expansion, "for each 1 ≤ i < j ≤ n"), model semantics and an
                 executable closure;
* `Rif`       -- the fragment of RIF Core used by the Note: syntax, well-formedness, safeness,
                 model semantics over the RIF-RDF combination, and an evaluator, with the two
                 readings of func:index-of (as RIF-DTB defines it, and as the Note intends);
* `RuleSet`   -- Appendix 7, the complete fixed rule set, and the rules quoted in Section 4,
                 with syntactic checks (well-formedness, safeness);
* `Templates` -- Appendix 8: FixedRules, the template language and algorithm, all templates;
* `Compare`   -- Section 4.1/4.2 translation and its correctness theorem; row-by-row syntactic
                 comparison of the 60 triple-pattern rows with Appendix 7;
* `Evaluate`, `Evaluate2` -- row-by-row comparison by evaluation of the 18 remaining rows
                 (lists, datatypes, prp-ap) and of the template output;
* `ProvDc`    -- PROV-DC: all direct mappings, refinements, categorisation and exclusion tables,
                 the twelve complex CONSTRUCT mappings and the clean-up query with an interpreter,
                 and Example 1.

No definition is imported from, or copied out of, other Owl2Verify/SemWeb/Full modules.
-/
import Owl2Verify.SemWeb.Full.OwlRlRif.Evaluate2
import Owl2Verify.SemWeb.Full.OwlRlRif.ProvDc
import Owl2Verify.SemWeb.Full.OwlRlRif.Prefixes

