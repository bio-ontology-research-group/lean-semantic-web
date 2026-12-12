import Owl2Verify.SemWeb.Full.VerifiableCredentials.Basic
import Owl2Verify.SemWeb.Full.VerifiableCredentials.BaseContext
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Graphs
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Core
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Verify
import Owl2Verify.SemWeb.Full.VerifiableCredentials.VocabData
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Vocab
import Owl2Verify.SemWeb.Full.VerifiableCredentials.ExampleData
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Violations
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Validation
import Owl2Verify.SemWeb.Full.VerifiableCredentials.ContextFacts
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Figures
import Owl2Verify.SemWeb.Full.VerifiableCredentials.TermScope
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Processing
import Owl2Verify.SemWeb.Full.VerifiableCredentials.AppendixA
import Owl2Verify.SemWeb.Full.VerifiableCredentials.CompletionChecks

/-!
# Verifiable Credentials Data Model v2.0 (W3C Recommendation, 15 May 2025)

Complete Lean translation, one part per file:

* `Basic`: JSON values, `dateTimeStamp` and its timeline order, `sriString`, syntax approximations.
* `BaseContext`: the base context `https://www.w3.org/ns/credentials/v2` term by term.
* `Graphs`: claims, graphs, datasets, verifiable credential graphs, proof graphs.
* `Core`: the conformance check (sections 1.3, 4, 5, 6): one `Req` per MUST.
* `Verify`: securing mechanisms, the verification algorithm, problem details, media types.
* `VocabData`, `Vocab`: the vocabulary `https://www.w3.org/2018/credentials#` and its comparison.
* `ExampleData`: the examples of the document as data.
* `Violations`: one violating document per MUST.
* `Validation`: examples checked, dates, miscellaneous facts.
* `ContextFacts`: base context term tables and the vocabulary comparison.
* `Figures`: the figures as datasets, toy securing mechanism and verifier.
* `TermScope` (completion pass): which keys the contexts in force define (JSON-LD 1.1 scoping).
* `Processing` (completion pass): Figure 1, secured documents, schemas, HTTP advice, 5.7, other
  syntaxes, the reordered verification algorithm, context and vocabulary files (B.1, B.2).
* `AppendixA` (completion pass): Appendix A, validation with a policy of business rules.
* `CompletionChecks` (completion pass): checks for everything added in the completion pass.

JSON-LD processing, cryptographic proofs, URL and media type syntax are parameters
(`Env`, `SecuringMechanism`, `JsonLdProcessor`, `ResourceAccess`).
-/
