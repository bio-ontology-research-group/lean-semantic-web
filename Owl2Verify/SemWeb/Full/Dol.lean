import Owl2Verify.SemWeb.Full.Dol.Syntax
import Owl2Verify.SemWeb.Full.Dol.Institution
import Owl2Verify.SemWeb.Full.Dol.Lexical
import Owl2Verify.SemWeb.Full.Dol.Env
import Owl2Verify.SemWeb.Full.Dol.Params
import Owl2Verify.SemWeb.Full.Dol.SemNet
import Owl2Verify.SemWeb.Full.Dol.SemOMS
import Owl2Verify.SemWeb.Full.Dol.SemMap
import Owl2Verify.SemWeb.Full.Dol.SemDoc
import Owl2Verify.SemWeb.Full.Dol.PropLogic
import Owl2Verify.SemWeb.Full.Dol.PropEnv
import Owl2Verify.SemWeb.Full.Dol.Examples
import Owl2Verify.SemWeb.Full.Dol.Text
import Owl2Verify.SemWeb.Full.Dol.Conformance
import Owl2Verify.SemWeb.Full.Dol.Gaps
import Owl2Verify.SemWeb.Full.Dol.TextFull
/-!
  Owl2Verify.SemWeb.Full.Dol

  A Lean 4 translation of the OMG Distributed Ontology, Model and Specification Language (DOL),
  version 1.0 (OMG document formal/18-09-02, October 2018), from the
  official PDF at https://www.omg.org/spec/DOL/1.0/PDF.

  Parts:
  * `Syntax`      clause 9 abstract syntax (documents, networks, OMS, mappings, alignments)
  * `Institution` clause 10.2 institutions, comorphisms, morphisms, theoroidal comorphisms,
                  amalgamation, inclusive institutions; clause 4.3 extension kinds
  * `Lexical`     9.7 IRIs, CURIEs, prefix maps, the algorithm of 9.7.3; 9.8 keywords, key signs
  * `Env`         10.3 heterogeneous logical environment, OMS semantics, graphs, global environment
  * `Params`      logic-specific parameters of 10.3; qualifications, translations, symbols
  * `SemNet`      10.3.2 networks
  * `SemOMS`      10.3.3 OMS and OMS definitions
  * `SemMap`      10.3.4 interpretations, refinements, entailments, equivalences,
                  conservative extensions, alignments
  * `SemDoc`      10.3.1 documents, libraries, imports
  * `PropLogic`   Definition 3 propositional logic as an inclusive institution
  * `PropEnv`     a propositional heterogeneous logical environment and its parameters
  * `Examples`    annex M.2, M.3, a minimization example, theorems for the findings
  * `Text`        concrete syntax: printer with 9.5.2 precedence, tokenizer, parser
  * `Conformance` clause 2
  * `Gaps`        2.2.1, 2.3, 2.6, 9.6.1, 9.7, 9.8, 9.9 over arguments for other standards; 10.3 extras
  * `TextFull`    9.3-9.6 concrete syntax of networks, mappings, alignments and separators;
                  2.5 well-formed documents, 2.6 conformant parsers and printers
-/
