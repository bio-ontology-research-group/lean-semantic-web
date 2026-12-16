/-
OWL 2 Web Ontology Language Profiles (Second Edition), W3C Recommendation 11 December 2012,
https://www.w3.org/TR/owl2-profiles/ -- complete Lean translation.

Parts (namespace `Owl2Verify.SemWeb.Full.OwlProfilesFull`):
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
                  earlier audit's findings (`Owl2Verify/SemWeb/OwlProfiles.lean`);
* `Completion` -- completion pass (December 2026): annotations, data-range arity, the
                  "rules are not minimal" and "most, but not all of the RDFS rules" claims,
                  and a sample of the official OWL 2 test cases;
* `Gaps`       -- Appendix 6 lexical productions over the lexical classes of the Structural
                  Specification (arguments), and profile membership of ontology documents.
Coverage table: `audit/semweb/coverage/owl-profiles.md`.
-/
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Syntax
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Profiles
import Owl2Verify.SemWeb.Full.OwlProfilesFull.ELGlobal
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Rules
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Engine
import Owl2Verify.SemWeb.Full.OwlProfilesFull.PR1
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Validation
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Completion
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Gaps
