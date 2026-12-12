import Owl2Verify.SemWeb.Full.LdPatch.Exec

/-!
# LD Patch: running the official test suite

The test suite named on the document's title page (https://github.com/pchampin/ld-patch-testsuite,
saved under the scratch directory `src/ts/`) has three manifests: `manifest.ttl` (51
evaluation tests, among them the document's own examples), `manifest-syntax.ttl` (77 syntax
tests) and `turtle/manifest-ldpatch.ttl` (375 Turtle tests adapted to LD Patch). The files
`TestSuite*.lean` state one theorem per test, generated from the manifests by a script kept
outside the repository; the test files' texts are copied verbatim, except that whole-line `#`
comments of data and result graphs (Turtle files, read by the data-mode parser, which is test
equipment) are dropped. Expected outcomes are those of the manifests:

* positive syntax test: the document parses;
* negative syntax test: parsing fails (status 400);
* positive evaluation test: status 200, and the result is the manifest's result graph up to a
  renaming of blank nodes (given explicitly; it was found by a search outside the
  repository and is checked here by `isoBy`);
* negative evaluation test: the manifest's status code, and the graph unchanged.

Base IRI: the test's `:base` if given, otherwise a stand-in for the target graph file's IRI
(`http://example.org/ldpatch-testsuite/` followed by its path in the suite), used for the data,
the patch and the result.
-/

namespace Owl2Verify.SemWeb.Full.LdPatch.TestSuite
open Owl2Verify.SemWeb.Full.LdPatch

def posSyntax (base doc : Text) : Bool :=
  match parse sampleEnv base doc with
  | .ok _ => true
  | .error _ => false

def negSyntax (base doc : Text) : Bool := !posSyntax base doc

def posEval (base data patch result : Text) (m : List (BNode × BNode)) : Bool :=
  match parseData sampleEnv base data, parseData sampleEnv base result with
  | .ok G, .ok R =>
      let r := serve sampleEnv base G patch
      r.code == 200 && isoBy m r.graph R
  | _, _ => false

def negEval (base data patch : Text) (code : Nat) : Bool :=
  match parseData sampleEnv base data with
  | .ok G =>
      let r := serve sampleEnv base G patch
      r.code == code && decide (r.graph = G)
  | .error _ => false

end Owl2Verify.SemWeb.Full.LdPatch.TestSuite
