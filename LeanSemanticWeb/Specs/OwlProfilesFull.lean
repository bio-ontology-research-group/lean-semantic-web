/-
OWL 2 Web Ontology Language Profiles (Second Edition), W3C Recommendation 11 December 2012,
https://www.w3.org/TR/owl2-profiles/ -- complete Lean translation.

Parts (namespace `LeanSemanticWeb.Specs.OwlProfilesFull`):
* `Syntax`     -- the full OWL 2 abstract syntax the profiles restrict, datatype lists (2.2.1,
                  3.2.1, 4.2.1);
* `Profiles`   -- OWL 2 EL (Section 2, Appendix 6.1), QL (Section 3, Appendix 6.2) and RL
                  (Section 4.2, Appendix 6.3) as Bool-valued membership predicates, and the EL
                  global restriction of 2.2.6;
* `ELGlobal`   -- correctness of the executable 2.2.6 check;
* `Rules`      -- Section 4.3: Table 3 (LIST), the 78 rules of Tables 4-9 as data, and their
                  first-order semantics;
* `Engine`     -- an executable forward-chaining interpreter for the rules, proved sound;
* `PR1`        -- Theorem PR1 stated (with its conditions as decidable checks) and Table 10 of
                  Section 5 as stated claims;
* `Validation` -- checks of the feature tables, interpreter runs, and reproduction of the
                  earlier audit's findings (`LeanSemanticWeb/Logic/OwlProfiles.lean`);
* `Completion` -- completion pass (December 2026): annotations, data-range arity, the
                  "rules are not minimal" and "most, but not all of the RDFS rules" claims,
                  and a sample of the official OWL 2 test cases;
* `Gaps`       -- Appendix 6 lexical productions over the lexical classes of the Structural
                  Specification (arguments), and profile membership of ontology documents.
Coverage table: `coverage/owl-profiles.md`.
-/
import LeanSemanticWeb.Specs.OwlProfilesFull.Syntax
import LeanSemanticWeb.Specs.OwlProfilesFull.Profiles
import LeanSemanticWeb.Specs.OwlProfilesFull.ELGlobal
import LeanSemanticWeb.Specs.OwlProfilesFull.Rules
import LeanSemanticWeb.Specs.OwlProfilesFull.Engine
import LeanSemanticWeb.Specs.OwlProfilesFull.PR1
import LeanSemanticWeb.Specs.OwlProfilesFull.Validation
import LeanSemanticWeb.Specs.OwlProfilesFull.Completion
import LeanSemanticWeb.Specs.OwlProfilesFull.Gaps
