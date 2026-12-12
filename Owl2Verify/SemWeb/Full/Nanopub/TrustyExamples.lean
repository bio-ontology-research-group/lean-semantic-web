import Owl2Verify.SemWeb.Full.Nanopub.Examples
/-!
  Owl2Verify.SemWeb.Full.Nanopub.TrustyExamples

  Checks for the Trusty URI specification: Definitions 1-3 on the document's example URIs,
  Module FA on the document's empty-file suffix, on the test-suite file `file2` and on the
  specification's own permanent URL, and Module RA on seven cases of the official test suite
  (trustyuri-testsuite, `RA/valid`) and on the §7 example of the Nanopublication Guidelines.

  SHA-256 is a parameter, so the RA checks are stated as: for every SHA-256 function that maps
  the UTF-8 bytes of the string `s` computed here to the value encoded in the URI, the URI is a
  verified trusty URI of the data. That SHA-256 really does so for each `s` was checked outside
  Lean (see the coverage file, Validation), and is what tests the sorting and serialisation.
  The test data were transcribed from the saved test files by a script.
-/

namespace Owl2Verify.SemWeb.Full.Nanopub.TrustyExamples

open Owl2Verify.SemWeb.Full.Nanopub
open Owl2Verify.SemWeb.Full.Nanopub.Examples (simpleValidURI)

/-! ## Definition 1 -/

example : base64Value 'A' = some 0 ∧ base64Value 'Z' = some 25 ∧ base64Value 'a' = some 26 ∧
    base64Value 'z' = some 51 ∧ base64Value '0' = some 52 ∧ base64Value '9' = some 61 ∧
    base64Value '-' = some 62 ∧ base64Value '_' = some 63 := by decide

example : base64Value '.' = none ∧ base64Value '/' = none ∧ base64Value '#' = none ∧
    base64Value '+' = none ∧ base64Value '=' = none := by decide

/-! ## Definitions 2 and 3 on the document's URIs -/

/-- `http://example.org/r1.RAcbjcRIQozo2wBMq4WcCYkFAjRz0AX-Ux3PquZZrC68s` (the home page and the
specification's file-name example). -/
def r1 : IRI := npcs% "http://example.org/r1.RAcbjcRIQozo2wBMq4WcCYkFAjRz0AX-Ux3PquZZrC68s"

theorem r1_parts :
    artifactCode r1 = npcs% "RAcbjcRIQozo2wBMq4WcCYkFAjRz0AX-Ux3PquZZrC68s" ∧
    moduleId r1 = npcs% "RA" ∧
    dataPart r1 = npcs% "cbjcRIQozo2wBMq4WcCYkFAjRz0AX-Ux3PquZZrC68s" ∧
    (artifactCode r1).length = 45 := by decide +kernel

theorem r1_potential : PotentialTrusty simpleValidURI r1 := by decide +kernel

/-- "URIs consisting of the given trusty URI and a suffix are also supported, such as:
`http://example.org/r2.RA5AbX...O70#Part1`". Such a URI is not itself a potential trusty URI
(its artifact code is `Part1`); the trusty URI is the part before `#`. -/
def r2 : IRI := npcs% "http://example.org/r2.RA5AbXdpz5DcaYXCh9l3eI9ruBosiL5XDU3rxBbBaUO70"

theorem r2_part :
    PotentialTrusty simpleValidURI r2 ∧ ¬ PotentialTrusty simpleValidURI (r2 ++ npcs% "#Part1") ∧
    artifactCode (r2 ++ npcs% "#Part1") = npcs% "Part1" := by decide +kernel

/-- A file extension makes the URI no trusty URI ("technically no trusty URIs anymore"), and
stripping it gives the trusty URI back; `r1.RAcbjc....nq` is a trusty file name. -/
theorem extension :
    ¬ PotentialTrusty simpleValidURI (r1 ++ npcs% ".nq") ∧ stripExtension (r1 ++ npcs% ".nq") = r1 ∧
    IsTrustyFileName (npcs% "r1.RAcbjcRIQozo2wBMq4WcCYkFAjRz0AX-Ux3PquZZrC68s.nq") := by
  decide +kernel

/-- Module identifier not defined: not a potential trusty URI. -/
theorem undefined_module :
    ¬ PotentialTrusty simpleValidURI (npcs% "http://example.org/r1.XAcbjcRIQozo2wBMq4WcCYkFAjRz0AX-Ux3PquZZrC68s") := by
  decide +kernel

/-- Data part one character short: not a potential trusty URI. -/
theorem short_data :
    ¬ PotentialTrusty simpleValidURI (npcs% "http://example.org/r1.RAcbjcRIQozo2wBMq4WcCYkFAjRz0AX-Ux3PquZZrC68") := by
  decide +kernel

/-! ## Module FA -/

/-- SHA-256 of the empty byte sequence (FIPS 180-4 test value). -/
def shaEmpty : Nat := 0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855

/-- "Empty files, for example, get the following URI suffix: `FA47DEQpj8HBSa-\_TImW-5JCeuQeRkm5NMpJWZG3hSuFU`"
(the `\` is a Markdown escape that the rendered document shows literally; Observation 9). -/
theorem empty_file_suffix :
    Module.FA.id ++ hashToData shaEmpty = npcs% "FA47DEQpj8HBSa-_TImW-5JCeuQeRkm5NMpJWZG3hSuFU" := by
  decide +kernel

/-- Test suite `FA/valid/file1.FA47DEQpj8HBSa-_TImW-5JCeuQeRkm5NMpJWZG3hSuFU.txt` (empty) is
verified, and `FA/invalid/file1.FA47DEQpj8HBSa-_TImW-5JCeuQeRkm5NMpJWZG3hSuFA.txt` is not. -/
theorem fa_file1 (sha : Sha256) (h : sha.hash [] = shaEmpty) :
    VerifiedTrusty simpleValidURI sha asciiLower
      (npcs% "file:file1.FA47DEQpj8HBSa-_TImW-5JCeuQeRkm5NMpJWZG3hSuFU") (.file []) ∧
    ¬ VerifiedTrusty simpleValidURI sha asciiLower
      (npcs% "file:file1.FA47DEQpj8HBSa-_TImW-5JCeuQeRkm5NMpJWZG3hSuFA") (.file []) := by
  constructor
  · refine ⟨by decide +kernel, .FA, by decide +kernel, ?_⟩
    simp only [moduleData, dataFA, h]
    decide +kernel
  · rintro ⟨_, m, hm, hd⟩
    have e : moduleOf (moduleId (npcs% "file:file1.FA47DEQpj8HBSa-_TImW-5JCeuQeRkm5NMpJWZG3hSuFA")) = some .FA := by decide +kernel
    rw [e] at hm; cases hm
    simp only [moduleData, dataFA, h] at hd
    revert hd; decide +kernel

/-- SHA-256 of `This is some content.\n`, the content of test-suite `file2` (computed with
`sha256sum`, a value of the parameter). -/
def shaFile2 : Nat := 0x4fe366c97ef67271487fd682c7e4efa122338272c12df66003adfc3ec6c064af

/-- Test suite `FA/valid/file2.FAT-NmyX72cnFIf9aCx-TvoSIzgnLBLfZgA638PsbAZK8.txt` is verified,
`FA/invalid/file2.FAT-MmyX...` is not. -/
theorem fa_file2 (sha : Sha256) (h : sha.hash (utf8 (npcs% "This is some content.\n")) = shaFile2) :
    VerifiedTrusty simpleValidURI sha asciiLower
      (npcs% "file:file2.FAT-NmyX72cnFIf9aCx-TvoSIzgnLBLfZgA638PsbAZK8") (.file (utf8 (npcs% "This is some content.\n"))) ∧
    ¬ VerifiedTrusty simpleValidURI sha asciiLower
      (npcs% "file:file2.FAT-MmyX72cnFIf9aCx-TvoSIzgnLBLfZgA638PsbAZK8") (.file (utf8 (npcs% "This is some content.\n"))) := by
  constructor
  · refine ⟨by decide +kernel, .FA, by decide +kernel, ?_⟩
    simp only [moduleData, dataFA, h]
    decide +kernel
  · rintro ⟨_, m, hm, hd⟩
    have e : moduleOf (moduleId (npcs% "file:file2.FAT-MmyX72cnFIf9aCx-TvoSIzgnLBLfZgA638PsbAZK8")) = some .FA := by decide +kernel
    rw [e] at hm; cases hm
    simp only [moduleData, dataFA, h] at hd
    revert hd; decide +kernel

/-- SHA-256 of the saved specification file `trustyuri-spec-v1.md` (9,155 bytes, computed
with `sha256sum`). -/
def shaSpec : Nat := 0x0d0a1959c62e81e9006f88d6f999b7ff909df6d9a4918115d1bc4ad9f2d229aa

/-- The specification's "Permanent URL, itself a trusty URI":
`http://trustyuri.net/spec/v1.FADQoZWcYugekAb4jW-Zm3_5Cd9tmkkYEV0bxK2fLSKao.md`; without the
`.md` extension it is a potential trusty URI whose data part encodes `shaSpec`. -/
theorem spec_url :
    let u := stripExtension (npcs% "http://trustyuri.net/spec/v1.FADQoZWcYugekAb4jW-Zm3_5Cd9tmkkYEV0bxK2fLSKao.md")
    PotentialTrusty simpleValidURI u ∧ moduleOf (moduleId u) = some .FA ∧
    dataPart u = hashToData shaSpec := by
  decide +kernel

/-! ## Module RA: ordering, serialisation, preprocessing -/

def exI (l : Str) : Term := .iri (npcs% "http://example.com/" ++ l)
def xsdString : IRI := xsdNS ++ npcs% "string"
def xsdInt : IRI := xsdNS ++ npcs% "int"

/-- Rule 1 with the special graph: a triple without named graph (empty string) comes first. -/
example : cmpQuad asciiLower [] ⟨exI ['z'], exI ['z'], exI ['z'], none⟩ ⟨exI ['a'], exI ['a'], exI ['a'], some (npcs% "http://example.com/g")⟩ = .lt := by
  decide +kernel

/-- Rule 4: the triple with a URI object comes before the one with a literal object. -/
example : cmpQuad asciiLower [] ⟨exI ['s'], exI ['p'], .lit (.typed (npcs% "a") xsdString), none⟩ ⟨exI ['s'], exI ['p'], exI ['z'], none⟩ = .gt := by
  decide +kernel

/-- Rule 6: `" 42 "` before `"42"` (U+0020 < `4`). -/
example : cmpQuad asciiLower [] ⟨exI ['s'], exI ['p'], .lit (.typed (npcs% " 42 ") xsdInt), none⟩ ⟨exI ['s'], exI ['p'], .lit (.langTagged (npcs% "42") (npcs% "en")), none⟩ = .lt := by
  decide +kernel

/-- Rule 7 (this model: a language-tagged literal has no datatype identifier): `"42"@en` before
`"42"^^xsd:int`. -/
example : cmpQuad asciiLower [] ⟨exI ['s'], exI ['p'], .lit (.langTagged (npcs% "42") (npcs% "en")), none⟩ ⟨exI ['s'], exI ['p'], .lit (.typed (npcs% "42") xsdInt), none⟩ = .lt := by
  decide +kernel

/-- Rule 9: `"42"@en` before `"42"@en-gb` (shorter string first); `xsd:int` before `xsd:string`. -/
example : cmpQuad asciiLower [] ⟨exI ['s'], exI ['p'], .lit (.langTagged (npcs% "42") (npcs% "en")), none⟩ ⟨exI ['s'], exI ['p'], .lit (.langTagged (npcs% "42") (npcs% "en-gb")), none⟩ = .lt ∧
    cmpQuad asciiLower [] ⟨exI ['s'], exI ['p'], .lit (.typed (npcs% "42") xsdInt), none⟩ ⟨exI ['s'], exI ['p'], .lit (.typed (npcs% "42") xsdString), none⟩ = .lt := by
  decide +kernel

/-- Escaping: `\` becomes `\\`, newline becomes `\n`, other characters (tab, carriage return)
stay. -/
example : escapeLit (npcs% "a\\b\nc\td\re") = npcs% "a\\\\b\\nc\td\re" := by decide

/-- Serialisation of a literal without language tag (datatype `xsd:string` "if not explicitly
specified") and of a language-tagged literal (tag canonicalised). -/
example : objStr asciiLower [] (.lit (.typed (npcs% "x y") xsdString)) = npcs% "^http://www.w3.org/2001/XMLSchema#string x y" ∧
    objStr asciiLower [] (.lit (.langTagged (npcs% "Taxi") (npcs% "DE"))) = npcs% "@de Taxi" := by
  decide +kernel

/-- Preprocessing of a self-reference: the artifact code is replaced by a blank. -/
example : preprocess (artifactCode Examples.this6) (Examples.sub6 (npcs% "Head")) = npcs% "http://example.org/pub1/ #Head" := by
  decide +kernel

/-- Blank nodes are not supported: no string, so no hash. -/
example : raString asciiLower [] [⟨.bnode ['b'], exI ['p'], exI ['o'], none⟩] = none := by decide +kernel

/-- One quad: the four lines of `s`. -/
example : raString asciiLower [] [⟨exI ['s'], exI ['p'], .lit (.langTagged (npcs% "a\nb") (npcs% "EN")), some (npcs% "http://example.com/g")⟩] =
    some (npcs% "http://example.com/g\nhttp://example.com/s\nhttp://example.com/p\n@en a\\nb\n") := by
  decide +kernel

/-! ## Module RA: test-suite sample -/

/-- A test case: a URI and the RDF data it should represent. -/
structure TestCase where
  uri : IRI
  data : List Quad

/-- The hash value encoded in a 43-character data part. -/
def decodeHash (d : Str) : Nat := (base64Decode d).getD 0 / 4

/-- Verification for module RA from the facts that a test establishes. -/
theorem verifiedRA_of (v : IRI → Bool) (sha : Sha256) (cl : Str → Str) (u : IRI) (Q : List Quad)
    (hpot : potentialB v u = true) (hmod : moduleOf (moduleId u) = some .RA)
    (hsome : (raString cl (artifactCode u) Q).isSome = true)
    (henc : hashToData (decodeHash (hashPart u)) = hashPart u)
    (hsha : ∀ s, raString cl (artifactCode u) Q = some s → sha.hash (utf8 s) = decodeHash (hashPart u)) :
    VerifiedTrusty v sha cl u (.rdf Q) := by
  refine ⟨(potentialB_iff v u).mp hpot, .RA, hmod, ?_⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
  simp only [moduleData, dataRA, hs, Option.map_some, hsha s hs, henc]

/-- Test suite `RA/valid/sorting1...nq` (36 quads, one repeated). -/
def sorting1 : TestCase :=
  { uri := npcs% "http://trustyuri.net/testsuite/sorting1.RAJ8oOBI5SUieR_rIlCJRU5p2PtcSQS_jNmeYJwlfQVu0",
    data := [
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.lit (.typed (npcs% "a") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.lit (.typed (npcs% "1") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/1")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.lit (.typed (npcs% "1") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.lit (.typed (npcs% "a") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/a")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/x")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/x")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/x")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.lit (.typed (npcs% "1") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), some (npcs% "http://example.com/x")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.lit (.typed (npcs% "a") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), some (npcs% "http://example.com/x")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/x")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/y")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/y")⟩,
      ⟨(.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), (.lit (.typed (npcs% "1") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), some (npcs% "http://example.com/y")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/y")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/y")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), (.lit (.typed (npcs% "a") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), some (npcs% "http://example.com/y")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/y")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/1")), some (npcs% "http://example.com/y")⟩,
      ⟨(.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), (.iri (npcs% "http://example.com/a")), some (npcs% "http://example.com/y")⟩
    ] }

/-- Test suite `RA/valid/nanopub1...nq` (a nanopublication with self-references). -/
def nanopub1 : TestCase :=
  { uri := npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8",
    data := [
      ⟨(.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8")), (.iri (npcs% "http://www.nanopub.org/nschema#hasAssertion")), (.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#assertion")), some (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#Head")⟩,
      ⟨(.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8")), (.iri (npcs% "http://www.nanopub.org/nschema#hasProvenance")), (.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#provenance")), some (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#Head")⟩,
      ⟨(.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8")), (.iri (npcs% "http://www.nanopub.org/nschema#hasPublicationInfo")), (.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#pubinfo")), some (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#Head")⟩,
      ⟨(.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8")), (.iri (npcs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")), (.iri (npcs% "http://www.nanopub.org/nschema#Nanopublication")), some (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#Head")⟩,
      ⟨(.iri (npcs% "http://example.com/mosquito")), (.iri (npcs% "http://example.com/transmits")), (.iri (npcs% "http://example.com/malaria")), some (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#assertion")⟩,
      ⟨(.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#assertion")), (.iri (npcs% "http://www.w3.org/ns/prov#wasDerivedFrom")), (.iri (npcs% "http://dx.doi.org/10.3233/ISU-2010-0613")), some (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#provenance")⟩,
      ⟨(.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8")), (.iri (npcs% "http://purl.org/dc/terms/created")), (.lit (.typed (npcs% "2013-02-25T14:33:21+01:00") (npcs% "http://www.w3.org/2001/XMLSchema#dateTime"))), some (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#pubinfo")⟩,
      ⟨(.iri (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8")), (.iri (npcs% "http://purl.org/pav/createdBy")), (.iri (npcs% "http://orcid.org/0000-0002-1267-0234")), some (npcs% "http://trustyuri.net/testsuite/nanopub1.RAC__rNHIdWuEBi0QWf7FaCcNzfbUyXfz98ds_b8Ho3D8#pubinfo")⟩
    ] }

/-- Test suite `RA/valid/literals1...ttl` (default graph; literals that differ in label, datatype, language; repeated `"42"` and `"43"`). -/
def literals1 : TestCase :=
  { uri := npcs% "http://trustyuri.net/testsuite/literals1.RAmlIKbud0SUy-7wuH9zwuuQSaGp8Doyd1RM4N3RoPoEk",
    data := [
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.iri (npcs% "http://example.com/foo42")), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% " 42 ") (npcs% "en"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% " 42 ") (npcs% "en-gb"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% " 42 ") (npcs% "en-us"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% " 42 ") (npcs% "http://www.w3.org/2001/XMLSchema#int"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% " 42 ") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% " 42 ") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% "42") (npcs% "en"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% "42") (npcs% "en-gb"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% "42") (npcs% "en-us"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "42") (npcs% "http://www.w3.org/2001/XMLSchema#int"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "42") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "42") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% "43") (npcs% "en"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% "43") (npcs% "en-gb"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% "43") (npcs% "en-us"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "43") (npcs% "http://www.w3.org/2001/XMLSchema#int"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "43") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), none⟩,
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "43") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), none⟩
    ] }

/-- Test suite `RA/valid/language-de1...ttl`. -/
def languageDe1 : TestCase :=
  { uri := npcs% "http://trustyuri.net/testsuite/language-de1.RAalZIsk4BTDcuA_hvKuCo6s6MFkDyX7210Z9epifEw9s",
    data := [
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.langTagged (npcs% "Taxi taxi") (npcs% "de"))), none⟩
    ] }

/-- Test suite `RA/valid/datatype-int1...ttl`. -/
def datatypeInt1 : TestCase :=
  { uri := npcs% "http://trustyuri.net/testsuite/datatype-int1.RA5fsw7Zno_l__3D_bb-fPTz52CAhAWlknPvEqblNt1zk",
    data := [
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "42") (npcs% "http://www.w3.org/2001/XMLSchema#int"))), none⟩
    ] }

/-- Test suite `RA/valid/datatype-string1...ttl`. -/
def datatypeString1 : TestCase :=
  { uri := npcs% "http://trustyuri.net/testsuite/datatype-string1.RA8B9vxcgh9IgnoVKPAlErVDFS2r_bRG4eYrWNS-R5MvA",
    data := [
      ⟨(.iri (npcs% "http://example.com/foo")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "This is a string") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), none⟩
    ] }

/-- Test suite `RA/valid/whitespace...ttl` (form feed, carriage return, tab, backspace, newline; self-reference). -/
def whitespace : TestCase :=
  { uri := npcs% "http://trustyuri.net/testsuite/whitespace.RA9GZZpn3DbLz2UK3vbJbSUY_-p1K-wc-2CVEAvDv2ZRA",
    data := [
      ⟨(.iri (npcs% "http://trustyuri.net/testsuite/whitespace.RA9GZZpn3DbLz2UK3vbJbSUY_-p1K-wc-2CVEAvDv2ZRA")), (.iri (npcs% "http://purl.org/dc/elements/1.1/title")), (.lit (.typed (npcs% "This is \x0c some text \r with \twhitespacex\x08 \n characters") (npcs% "http://www.w3.org/2001/XMLSchema#string"))), none⟩
    ] }


/-- The cases checked, with the guidelines' §7 example last. -/
def cases : List TestCase :=
  [sorting1, nanopub1, literals1, languageDe1, datatypeInt1, datatypeString1, whitespace,
   { uri := Examples.this6, data := Examples.Q6 }]

/-- Module RA, `sorting1`: verified for every SHA-256 that hashes the computed string to the encoded
value (that SHA-256 does so was checked outside Lean). -/
theorem ra_sorting1 (sha : Sha256)
    (h : ∀ s, raString asciiLower (artifactCode sorting1.uri) sorting1.data = some s →
      sha.hash (utf8 s) = decodeHash (hashPart sorting1.uri)) :
    VerifiedTrusty simpleValidURI sha asciiLower sorting1.uri (.rdf sorting1.data) :=
  verifiedRA_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- Module RA, `nanopub1`: verified for every SHA-256 that hashes the computed string to the encoded
value (that SHA-256 does so was checked outside Lean). -/
theorem ra_nanopub1 (sha : Sha256)
    (h : ∀ s, raString asciiLower (artifactCode nanopub1.uri) nanopub1.data = some s →
      sha.hash (utf8 s) = decodeHash (hashPart nanopub1.uri)) :
    VerifiedTrusty simpleValidURI sha asciiLower nanopub1.uri (.rdf nanopub1.data) :=
  verifiedRA_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- Module RA, `literals1`: verified for every SHA-256 that hashes the computed string to the encoded
value (that SHA-256 does so was checked outside Lean). -/
theorem ra_literals1 (sha : Sha256)
    (h : ∀ s, raString asciiLower (artifactCode literals1.uri) literals1.data = some s →
      sha.hash (utf8 s) = decodeHash (hashPart literals1.uri)) :
    VerifiedTrusty simpleValidURI sha asciiLower literals1.uri (.rdf literals1.data) :=
  verifiedRA_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- Module RA, `languageDe1`: verified for every SHA-256 that hashes the computed string to the encoded
value (that SHA-256 does so was checked outside Lean). -/
theorem ra_languageDe1 (sha : Sha256)
    (h : ∀ s, raString asciiLower (artifactCode languageDe1.uri) languageDe1.data = some s →
      sha.hash (utf8 s) = decodeHash (hashPart languageDe1.uri)) :
    VerifiedTrusty simpleValidURI sha asciiLower languageDe1.uri (.rdf languageDe1.data) :=
  verifiedRA_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- Module RA, `datatypeInt1`: verified for every SHA-256 that hashes the computed string to the encoded
value (that SHA-256 does so was checked outside Lean). -/
theorem ra_datatypeInt1 (sha : Sha256)
    (h : ∀ s, raString asciiLower (artifactCode datatypeInt1.uri) datatypeInt1.data = some s →
      sha.hash (utf8 s) = decodeHash (hashPart datatypeInt1.uri)) :
    VerifiedTrusty simpleValidURI sha asciiLower datatypeInt1.uri (.rdf datatypeInt1.data) :=
  verifiedRA_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- Module RA, `datatypeString1`: verified for every SHA-256 that hashes the computed string to the encoded
value (that SHA-256 does so was checked outside Lean). -/
theorem ra_datatypeString1 (sha : Sha256)
    (h : ∀ s, raString asciiLower (artifactCode datatypeString1.uri) datatypeString1.data = some s →
      sha.hash (utf8 s) = decodeHash (hashPart datatypeString1.uri)) :
    VerifiedTrusty simpleValidURI sha asciiLower datatypeString1.uri (.rdf datatypeString1.data) :=
  verifiedRA_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- Module RA, `whitespace`: verified for every SHA-256 that hashes the computed string to the encoded
value (that SHA-256 does so was checked outside Lean). -/
theorem ra_whitespace (sha : Sha256)
    (h : ∀ s, raString asciiLower (artifactCode whitespace.uri) whitespace.data = some s →
      sha.hash (utf8 s) = decodeHash (hashPart whitespace.uri)) :
    VerifiedTrusty simpleValidURI sha asciiLower whitespace.uri (.rdf whitespace.data) :=
  verifiedRA_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- Module RA, `guidelines6`: verified for every SHA-256 that hashes the computed string to the encoded
value (that SHA-256 does so was checked outside Lean). -/
theorem ra_guidelines6 (sha : Sha256)
    (h : ∀ s, raString asciiLower (artifactCode ({ uri := Examples.this6, data := Examples.Q6 } : TestCase).uri) ({ uri := Examples.this6, data := Examples.Q6 } : TestCase).data = some s →
      sha.hash (utf8 s) = decodeHash (hashPart ({ uri := Examples.this6, data := Examples.Q6 } : TestCase).uri)) :
    VerifiedTrusty simpleValidURI sha asciiLower ({ uri := Examples.this6, data := Examples.Q6 } : TestCase).uri (.rdf ({ uri := Examples.this6, data := Examples.Q6 } : TestCase).data) :=
  verifiedRA_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

/-- `nanopub1` of the test suite is also a well-formed nanopublication (Guidelines §5); with
`ra_nanopub1` it has a trusty integrity key (§7). -/
theorem nanopub1_wellFormed : WellFormed simpleValidURI nanopub1.data :=
  (wellFormedB_iff _ _).mp (by decide +kernel)

end Owl2Verify.SemWeb.Full.Nanopub.TrustyExamples
