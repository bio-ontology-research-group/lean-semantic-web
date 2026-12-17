import LeanSemanticWeb.Logic.RdfModel
import LeanSemanticWeb.Specs.Rdfc10.Core

/-!
  LeanSemanticWeb.Specs.Rdfc10.Validation

  RDFC-1.0 translation, validation part: the earlier audit's RDFMODEL-4 witness run through
  the full translation, results proved for every hash algorithm, the early-exit check, and a
  sample of the official test suite (inputs as Lean values).  Definitions are in `Core`.
-/

namespace LeanSemanticWeb.Specs.Rdfc10

/-! ## Restating the earlier audit's headline finding (RDFMODEL-4) against this translation

  `LeanSemanticWeb.Logic.RdfModel` (defects/logic/rdf-model.md, RDFMODEL-4) shows with its own
  partial transcription that one dataset, given in two quad orders, gets two different
  canonical forms.  Here the same witness is run through this full translation. -/

/-- Conversion of the earlier module's quads (blank node `n` gets identifier "n<k>"). -/
def ofOldTerm : Logic.RdfModel.QT → Term
  | .iri s => .iri (str s)
  | .bn n => .blank (str "n" ++ natStr n)

def ofOld (q : Logic.RdfModel.Quad) : Quad :=
  ⟨ofOldTerm q.s, .iri (str q.p), ofOldTerm q.o, q.g.map ofOldTerm⟩

/-- The witness `_:n0 <x:p> _:n1 _:n2 . _:n1 <x:p> _:n0 _:n3 . _:n2 <x:p> _:n3 .` in two orders. -/
def witness1 : Dataset := Logic.RdfModel.dsC.map ofOld
def witness2 : Dataset := Logic.RdfModel.dsC'.map ofOld

theorem witness_same_set : witness1.all (witness2.contains ·) ∧ witness2.all (witness1.contains ·) := by
  decide

/-- **RDFMODEL-4 reproduced by the full translation** (stand-in hash, stable tie order): the
    two orders of one dataset get two different serialized canonical forms, and these are
    exactly the two forms the earlier module computed. -/
theorem rdfmodel4_reproduced :
    (canonicalize testParams witness1).toOption = some (Logic.RdfModel.canonicalize id false Logic.RdfModel.dsC) ∧
    (canonicalize testParams witness2).toOption = some (Logic.RdfModel.canonicalize id false Logic.RdfModel.dsC') ∧
    Logic.RdfModel.canonicalize id false Logic.RdfModel.dsC ≠ Logic.RdfModel.canonicalize id false Logic.RdfModel.dsC' := by
  decide +kernel

/-- The cause, in this translation: n0 and n1 get the same N-degree hash (step 5.2), so step 5.3
    orders their results by input order only. -/
theorem rdfmodel4_ndegree_tie :
    let st := step4 testParams (step3 testParams (initState witness1))
    ((hashNDegreeQuads testParams st 5 (str "n0")
        ((issueIdentifier (.new (str "b")) (str "n0")).2)).run ⟨10, 10⟩).toOption.map (·.1.1) =
    ((hashNDegreeQuads testParams st 5 (str "n1")
        ((issueIdentifier (.new (str "b")) (str "n1")).2)).run ⟨10, 10⟩).toOption.map (·.1.1) := by
  decide +kernel

/-! ## Validation for EVERY hash algorithm, order and guard: Examples 6 and 7

  The state of Table 10 is given directly (e2 ↦ c14n0, e3 ↦ c14n1), so that it does not depend
  on the hash algorithm; the results below then hold for an arbitrary hash function `H`, an
  arbitrary order `lt` and any non-exhausted budget, by evaluation (`rfl`) with `H` and `lt`
  left symbolic. -/

/-- Table 10 as a state: "Established canonical identifiers from canonical issuer". -/
def stTable10Given : CanonicalizationState :=
  { initState dsShared with
    canonicalIssuer := ⟨str "c14n", 2, [(str "e2", str "c14n0"), (str "e3", str "c14n1")]⟩ }

/-- Example 6 for every parameter choice: the input "o<http://example.com/#p>_:c14n0". -/
theorem example6_every_params (P : Params) (I : IdentifierIssuer) (hI : I.issued? (str "e2") = none) :
    hashRelatedBlankNodeInput P stTable10Given (str "e2") (tr (bn "e0") (ex "p") (bn "e2")) I .o =
      str "o<http://example.com/#p>_:c14n0" := by
  unfold hashRelatedBlankNodeInput
  rw [hI]
  rfl

/-- Example 7 (Table 14) for every hash algorithm `H`, order `lt` and guard: Hash N-Degree
    Quads on e0 with temporary issuer {e0: b0} returns
    hash(hash("o<http://example.com/#p>_:c14n0") ++ "_:c14n0") — "The string data to hash is
    composed of the single related hash and the chosen path" — and the issuer {e0: b0}. -/
theorem example7_e0_every_hash (H : HashAlgorithm) (lt : Str → Str → Bool) (g : Guard) (ee : Bool)
    (b : Budget) (hb : b.calls ≠ 0) (hp : b.perms ≠ 0) :
    ((hashNDegreeQuads ⟨H, lt, g, ee⟩ stTable10Given 5 (str "e0")
        ((issueIdentifier (.new (str "b")) (str "e0")).2)).run b).toOption.map (·.1) =
      some (H.digest (H.digest (str "o<http://example.com/#p>_:c14n0") ++ str "_:c14n0"),
            (issueIdentifier (.new (str "b")) (str "e0")).2) := by
  obtain ⟨c, p⟩ := b
  cases c with
  | zero => exact absurd rfl hb
  | succ c => cases p with
    | zero => exact absurd rfl hp
    | succ p => rfl

/-- Example 7 (Tables 16-18), e1, for every hash algorithm, order and guard:
    hash(hash("o<http://example.com/#p>_:c14n1") ++ "_:c14n1"), issuer {e1: b0}. -/
theorem example7_e1_every_hash (H : HashAlgorithm) (lt : Str → Str → Bool) (g : Guard) (ee : Bool)
    (b : Budget) (hb : b.calls ≠ 0) (hp : b.perms ≠ 0) :
    ((hashNDegreeQuads ⟨H, lt, g, ee⟩ stTable10Given 5 (str "e1")
        ((issueIdentifier (.new (str "b")) (str "e1")).2)).run b).toOption.map (·.1) =
      some (H.digest (H.digest (str "o<http://example.com/#p>_:c14n1") ++ str "_:c14n1"),
            (issueIdentifier (.new (str "b")) (str "e1")).2) := by
  obtain ⟨c, p⟩ := b
  cases c with
  | zero => exact absurd rfl hb
  | succ c => cases p with
    | zero => exact absurd rfl hp
    | succ p => rfl

/-! ## Validation: early exits do not change results on the examples

  §4.8.3 steps 5.4.4.3 and 5.4.5.5 are presented as optimisations ("If path is already longer
  than the prospective chosen path, we can terminate this iteration early").  On every example
  of this file, running with and without them gives the same canonicalized dataset. -/

def noEarlyExit : Params := { testParams with earlyExit := false }

theorem early_exit_irrelevant :
    [dsUnique, dsShared, dsDupPaths, dsNamedGraph, dsDoubleCircle, witness1, witness2].all
      (fun D => (canonicalizeDataset testParams D).toOption.map (·.issuedIdentifiersMap) ==
                (canonicalizeDataset noEarlyExit D).toOption.map (·.issuedIdentifiersMap)) = true := by
  decide +kernel

/-! ## Validation against the official test suite (sample)

  The inputs and expected outputs below are transcribed from the RDFC-1.0 test suite
  (https://w3c.github.io/rdf-canon/tests/, files rdfc10/testNNN-in.nq and
  testNNN-rdfc10.nq) by a converter (N-Quads parsing is not part of this translation).
  The official outputs are computed with SHA-256; the checks below use the stand-in hash, so
  they are of two kinds:
  * exact equality, where the output does not depend on the order of distinct hashes (no or
    one blank node, or symmetric blank nodes), including the escaping test 060;
  * equality up to a renaming of the canonical labels c14n0 … c14n(k-1) (`equalUpToLabels`),
    where it does.  This checks the serialization and that the canonical labels form a
    bijection consistent with the official one up to order; it does NOT check that the
    labels come in the official order (that needs SHA-256). -/

/-- `cp! "…"` is the list of code points of a string literal, computed when the file is
    elaborated, so that the term is a list of numerals.  It denotes the same value as
    `str "…"`, but the kernel does not have to decode the literal's UTF-8 bytes (in Lean 4.36 a
    `String` is a byte array, and decoding a few hundred characters in the kernel costs
    gigabytes).  Used for the test-suite data below (completion pass, to keep the checks within
    the machine's memory). -/
syntax (name := cpLit) "cp! " str : term

macro_rules
  | `(cp! $s:str) => do
    let elems : Array (Lean.TSyntax `term) :=
      (s.getString.toList.map fun c => Lean.Syntax.mkNumLit (toString c.toNat)).toArray
    `(([$elems,*] : Str))

example : (cp! "aé😀") = str "aé😀" := by decide

/-- Rename the blank nodes of a dataset. -/
def relabelTerm (f : Str → Str) : Term → Term
  | .blank b => .blank (f b)
  | t => t

def relabelDataset (f : Str → Str) (D : Dataset) : Dataset :=
  D.map fun q => ⟨relabelTerm f q.subject, relabelTerm f q.predicate, relabelTerm f q.object,
                  q.graphName.map (relabelTerm f)⟩

/-- `ours` equals the official canonical dataset `official` (blank nodes labelled c14n0, …),
    serialized, after some permutation of its first `k` canonical labels. -/
def equalUpToLabels (ours : Str) (official : Dataset) (k : Nat) : Bool :=
  (permutations (List.range k)).any fun π =>
    let ren : OMap Str := (List.range k).map fun i =>
      (str "c14n" ++ natStr i, str "c14n" ++ natStr (π.getD i i))
    (sortBy cpLt id ((relabelDataset (fun b => (ren.find? b).getD b) official).map
      (quadNQ id))).flatten == ours

/-- Test suite, test002: input. -/
def test002in : Dataset :=
  [⟨(.iri (cp! "http://example.org/test#example1")), (.iri (cp! "http://example.org/vocab#p")), (.iri (cp! "http://example.org/test#example2")), none⟩]

/-- Test suite, test002: expected output (official, SHA-256). -/
def test002out : Str :=
  cp! "<http://example.org/test#example1> <http://example.org/vocab#p> <http://example.org/test#example2> .\n"

/-- Test suite, test003: input. -/
def test003in : Dataset :=
  [⟨(.blank (cp! "e0")), (.iri (cp! "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")), (.iri (cp! "http://example.org/vocab#Foo")), none⟩]

/-- Test suite, test003: expected output (official, SHA-256). -/
def test003out : Str :=
  cp! "_:c14n0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/vocab#Foo> .\n"

/-- Test suite, test005: input. -/
def test005in : Dataset :=
  [⟨(.iri (cp! "http://example.org/test#example")), (.iri (cp! "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")), (.iri (cp! "http://example.org/vocab#Foo")), none⟩,
   ⟨(.iri (cp! "http://example.org/test#example")), (.iri (cp! "http://example.org/vocab#embed")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")), (.iri (cp! "http://example.org/vocab#Bar")), none⟩]

/-- Test suite, test005: expected output (official, SHA-256). -/
def test005out : Str :=
  cp! "<http://example.org/test#example> <http://example.org/vocab#embed> _:c14n0 .\n<http://example.org/test#example> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/vocab#Foo> .\n_:c14n0 <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/vocab#Bar> .\n"

/-- Test suite, test017: input. -/
def test017in : Dataset :=
  [⟨(.iri (cp! "http://example.org/test")), (.iri (cp! "http://example.org/vocab#A")), (.blank (cp! "e0")), none⟩,
   ⟨(.iri (cp! "http://example.org/test")), (.iri (cp! "http://example.org/vocab#B")), (.blank (cp! "e0")), none⟩]

/-- Test suite, test017: expected output (official, SHA-256). -/
def test017out : Str :=
  cp! "<http://example.org/test> <http://example.org/vocab#A> _:c14n0 .\n<http://example.org/test> <http://example.org/vocab#B> _:c14n0 .\n"

/-- Test suite, test021: input. -/
def test021in : Dataset :=
  [⟨(.blank (cp! "e0")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e0")), none⟩]

/-- Test suite, test021: expected output (official, SHA-256). -/
def test021out : Str :=
  cp! "_:c14n0 <http://example.org/vocab#next> _:c14n1 .\n_:c14n1 <http://example.org/vocab#next> _:c14n0 .\n"

/-- Test suite, test022: input. -/
def test022in : Dataset :=
  [⟨(.blank (cp! "e0")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http://example.org/vocab#prev")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http://example.org/vocab#prev")), (.blank (cp! "e0")), none⟩]

/-- Test suite, test022: expected output (official, SHA-256). -/
def test022out : Str :=
  cp! "_:c14n0 <http://example.org/vocab#next> _:c14n1 .\n_:c14n0 <http://example.org/vocab#prev> _:c14n1 .\n_:c14n1 <http://example.org/vocab#next> _:c14n0 .\n_:c14n1 <http://example.org/vocab#prev> _:c14n0 .\n"

/-- Test suite, test043: input. -/
def test043in : Dataset :=
  [⟨(.iri (cp! "http://example.org/test")), (.iri (cp! "http://example.org/vocab#test")), (.literal (cp! "test") rdfLangString (some (cp! "en"))), none⟩]

/-- Test suite, test043: expected output (official, SHA-256). -/
def test043out : Str :=
  [60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 111, 114, 103, 47, 116, 101, 115, 116, 62, 32, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 111, 114, 103, 47, 118, 111, 99, 97, 98, 35, 116, 101, 115, 116, 62, 32, 34, 116, 101, 115, 116, 34, 64, 101, 110, 32, 46, 10]

/-- Test suite, test060: input. -/
def test060in : Dataset :=
  [⟨(.iri [117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 48, 58, 115, 8304, 49]), (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 112, 8304]), (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 111, 8304]), some (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 103, 8304])⟩,
   ⟨(.iri [117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 48, 58, 115, 8304, 50]), (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 112, 8304]), (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 111, 8304]), some (.iri [117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 103, 8304])⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:000:empty")), (.literal (cp! "") xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:001:simple")), (.literal (cp! "simple") xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:002:quote")), (.literal [34] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:003:backslash")), (.literal [92] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:004:nl")), (.literal [10] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:005:cr")), (.literal [13] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:006:all")), (.literal [34, 92, 10, 13] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:007:uchar")), (.literal [34, 92] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:008:echar")), (.literal [9, 8, 10, 13, 12, 34, 39, 92] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:009")), (.literal [92, 117, 48, 48, 51, 57] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:010")), (.literal [92, 110] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:011")), (.literal [92, 92] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:012")), (.literal [34, 34] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:013")), (.literal [92, 92, 92] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:014")), (.literal [34, 34, 34] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:015")), (.literal [8734] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:016")), (.literal [8734] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:017")), (.iri (cp! "urn:ex:ex")), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:018")), (.iri [117, 114, 110, 58, 101, 120, 58, 8734]), none⟩,
   ⟨(.iri (cp! "urn:ex:s:001")), (.iri (cp! "urn:ex:019")), (.iri (cp! "urn:ex:+")), none⟩,
   ⟨(.iri (cp! "urn:ex:s:003")), (.iri (cp! "urn:ex:020")), (.iri [117, 114, 110, 58, 101, 120, 58, 160]), none⟩,
   ⟨(.iri (cp! "urn:ex:s:003")), (.iri (cp! "urn:ex:021")), (.literal [62976] [117, 114, 110, 58, 101, 120, 58, 8003] none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:003")), (.iri (cp! "urn:ex:022")), (.literal (cp! "d") (cp! "urn:ex:dt") none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:003")), (.iri (cp! "urn:ex:023")), (.literal (cp! "d") (cp! "urn:ex:d") none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:024")), (.literal [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:025")), (.literal [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:026")), (.literal [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:027")), (.literal (cp! "0123456789:;<=>?") xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:028")), (.literal (cp! "@ABCDEFGHIJKLMNO") xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:029")), (.literal [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:030")), (.literal (cp! "`abcdefghijklmno") xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:031")), (.literal [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:032")), (.literal [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:033")), (.literal [127747] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:004")), (.iri (cp! "urn:ex:034")), (.literal [127747] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:005")), (.iri (cp! "urn:ex:035")), (.iri [117, 114, 110, 58, 101, 120, 58, 127747]), none⟩,
   ⟨(.iri (cp! "urn:ex:s:006")), (.iri (cp! "urn:ex:036")), (.literal (cp! "o") xsdString none), some (.iri [117, 114, 110, 58, 101, 120, 58, 8734])⟩,
   ⟨(.iri (cp! "urn:ex:s:006")), (.iri (cp! "urn:ex:037")), (.literal (cp! "o") xsdString none), some (.iri [117, 114, 110, 58, 101, 120, 58, 8734])⟩,
   ⟨(.iri (cp! "urn:ex:s:006")), (.iri (cp! "urn:ex:038")), (.literal (cp! "o") xsdString none), some (.iri [117, 114, 110, 58, 101, 120, 58, 8734])⟩,
   ⟨(.iri (cp! "urn:ex:s:006")), (.iri (cp! "urn:ex:039")), (.literal [9, 32, 60, 62, 34, 123, 125, 124, 94, 96, 92] xsdString none), none⟩,
   ⟨(.iri (cp! "urn:ex:s:007")), (.iri (cp! "urn:ex:040")), (.literal [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] xsdString none), none⟩]

/-- Test suite, test060: expected output (official, SHA-256). -/
def test060out : Str :=
  [60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 48, 58, 115, 8304, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 112, 8304, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 111, 8304, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 103, 8304, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 48, 58, 115, 8304, 50, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 112, 8304, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 111, 8304, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 103, 8304, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 48, 58, 101, 109, 112, 116, 121, 62, 32, 34, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 49, 58, 115, 105, 109, 112, 108, 101, 62, 32, 34, 115, 105, 109, 112, 108, 101, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 50, 58, 113, 117, 111, 116, 101, 62, 32, 34, 92, 34, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 51, 58, 98, 97, 99, 107, 115, 108, 97, 115, 104, 62, 32, 34, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 52, 58, 110, 108, 62, 32, 34, 92, 110, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 53, 58, 99, 114, 62, 32, 34, 92, 114, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 54, 58, 97, 108, 108, 62, 32, 34, 92, 34, 92, 92, 92, 110, 92, 114, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 55, 58, 117, 99, 104, 97, 114, 62, 32, 34, 92, 34, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 56, 58, 101, 99, 104, 97, 114, 62, 32, 34, 92, 116, 92, 98, 92, 110, 92, 114, 92, 102, 92, 34, 39, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 48, 57, 62, 32, 34, 92, 92, 117, 48, 48, 51, 57, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 48, 62, 32, 34, 92, 92, 110, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 49, 62, 32, 34, 92, 92, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 50, 62, 32, 34, 92, 34, 92, 34, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 51, 62, 32, 34, 92, 92, 92, 92, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 52, 62, 32, 34, 92, 34, 92, 34, 92, 34, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 53, 62, 32, 34, 8734, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 54, 62, 32, 34, 8734, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 55, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 101, 120, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 56, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 8734, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 49, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 49, 57, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 43, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 51, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 48, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 160, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 51, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 49, 62, 32, 34, 62976, 34, 94, 94, 60, 117, 114, 110, 58, 101, 120, 58, 8003, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 51, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 50, 62, 32, 34, 100, 34, 94, 94, 60, 117, 114, 110, 58, 101, 120, 58, 100, 116, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 51, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 51, 62, 32, 34, 100, 34, 94, 94, 60, 117, 114, 110, 58, 101, 120, 58, 100, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 52, 62, 32, 34, 92, 117, 48, 48, 48, 48, 92, 117, 48, 48, 48, 49, 92, 117, 48, 48, 48, 50, 92, 117, 48, 48, 48, 51, 92, 117, 48, 48, 48, 52, 92, 117, 48, 48, 48, 53, 92, 117, 48, 48, 48, 54, 92, 117, 48, 48, 48, 55, 92, 98, 92, 116, 92, 110, 92, 117, 48, 48, 48, 66, 92, 102, 92, 114, 92, 117, 48, 48, 48, 69, 92, 117, 48, 48, 48, 70, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 53, 62, 32, 34, 92, 117, 48, 48, 49, 48, 92, 117, 48, 48, 49, 49, 92, 117, 48, 48, 49, 50, 92, 117, 48, 48, 49, 51, 92, 117, 48, 48, 49, 52, 92, 117, 48, 48, 49, 53, 92, 117, 48, 48, 49, 54, 92, 117, 48, 48, 49, 55, 92, 117, 48, 48, 49, 56, 92, 117, 48, 48, 49, 57, 92, 117, 48, 48, 49, 65, 92, 117, 48, 48, 49, 66, 92, 117, 48, 48, 49, 67, 92, 117, 48, 48, 49, 68, 92, 117, 48, 48, 49, 69, 92, 117, 48, 48, 49, 70, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 54, 62, 32, 34, 32, 33, 92, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 55, 62, 32, 34, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 56, 62, 32, 34, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 50, 57, 62, 32, 34, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 92, 93, 94, 95, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 48, 62, 32, 34, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 49, 62, 32, 34, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 92, 117, 48, 48, 55, 70, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 50, 62, 32, 34, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 51, 62, 32, 34, 127747, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 52, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 52, 62, 32, 34, 127747, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 53, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 53, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 127747, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 54, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 54, 62, 32, 34, 111, 34, 32, 60, 117, 114, 110, 58, 101, 120, 58, 8734, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 54, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 55, 62, 32, 34, 111, 34, 32, 60, 117, 114, 110, 58, 101, 120, 58, 8734, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 54, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 56, 62, 32, 34, 111, 34, 32, 60, 117, 114, 110, 58, 101, 120, 58, 8734, 62, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 54, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 51, 57, 62, 32, 34, 92, 116, 32, 60, 62, 92, 34, 123, 125, 124, 94, 96, 92, 92, 34, 32, 46, 10, 60, 117, 114, 110, 58, 101, 120, 58, 115, 58, 48, 48, 55, 62, 32, 60, 117, 114, 110, 58, 101, 120, 58, 48, 52, 48, 62, 32, 34, 92, 117, 48, 48, 48, 48, 92, 117, 48, 48, 48, 49, 92, 117, 48, 48, 48, 50, 92, 117, 48, 48, 48, 51, 92, 117, 48, 48, 48, 52, 92, 117, 48, 48, 48, 53, 92, 117, 48, 48, 48, 54, 92, 117, 48, 48, 48, 55, 92, 98, 92, 116, 92, 110, 92, 117, 48, 48, 48, 66, 92, 102, 92, 114, 92, 117, 48, 48, 48, 69, 92, 117, 48, 48, 48, 70, 34, 32, 46, 10]

/-- Test suite, test062: input. -/
def test062in : Dataset :=
  [⟨(.iri (cp! "http://example.com")), (.iri (cp! "http://example.com/label")), (.literal (cp! "test") (cp! "http://example.com/t1") none), none⟩,
   ⟨(.iri (cp! "http://example.com")), (.iri (cp! "http://example.com/label")), (.literal (cp! "test") (cp! "http://example.com/t2") none), none⟩]

/-- Test suite, test062: expected output (official, SHA-256). -/
def test062out : Str :=
  [60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 62, 32, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 108, 97, 98, 101, 108, 62, 32, 34, 116, 101, 115, 116, 34, 94, 94, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 116, 49, 62, 32, 46, 10, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 62, 32, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 108, 97, 98, 101, 108, 62, 32, 34, 116, 101, 115, 116, 34, 94, 94, 60, 104, 116, 116, 112, 58, 47, 47, 101, 120, 97, 109, 112, 108, 101, 46, 99, 111, 109, 47, 116, 50, 62, 32, 46, 10]

/-- Test suite, test020: input. -/
def test020in : Dataset :=
  [⟨(.iri (cp! "http://example.org/vocab#test")), (.iri (cp! "http://example.org/vocab#A")), (.blank (cp! "e0")), none⟩,
   ⟨(.iri (cp! "http://example.org/vocab#test")), (.iri (cp! "http://example.org/vocab#B")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e2")), none⟩]

/-- Test suite, test020: expected output (official, SHA-256), as a dataset. -/
def test020outD : Dataset :=
  [⟨(.iri (cp! "http://example.org/vocab#test")), (.iri (cp! "http://example.org/vocab#A")), (.blank (cp! "c14n2")), none⟩,
   ⟨(.iri (cp! "http://example.org/vocab#test")), (.iri (cp! "http://example.org/vocab#B")), (.blank (cp! "c14n0")), none⟩,
   ⟨(.blank (cp! "c14n0")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "c14n1")), none⟩,
   ⟨(.blank (cp! "c14n2")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "c14n1")), none⟩]

/-- Test suite, test024: input. -/
def test024in : Dataset :=
  [⟨(.blank (cp! "e0")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http://example.org/vocab#prev")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http://example.org/vocab#prev")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http://example.org/vocab#prev")), (.blank (cp! "e1")), none⟩]

/-- Test suite, test024: expected output (official, SHA-256), as a dataset. -/
def test024outD : Dataset :=
  [⟨(.blank (cp! "c14n0")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "c14n2")), none⟩,
   ⟨(.blank (cp! "c14n0")), (.iri (cp! "http://example.org/vocab#prev")), (.blank (cp! "c14n1")), none⟩,
   ⟨(.blank (cp! "c14n1")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "c14n0")), none⟩,
   ⟨(.blank (cp! "c14n1")), (.iri (cp! "http://example.org/vocab#prev")), (.blank (cp! "c14n2")), none⟩,
   ⟨(.blank (cp! "c14n2")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "c14n1")), none⟩,
   ⟨(.blank (cp! "c14n2")), (.iri (cp! "http://example.org/vocab#prev")), (.blank (cp! "c14n0")), none⟩]

/-- Test suite, test063: input. -/
def test063in : Dataset :=
  [⟨(.iri (cp! "http://example.org/vocab#test")), (.iri (cp! "http://example.org/vocab#A")), (.blank (cp! "b0")), none⟩,
   ⟨(.iri (cp! "http://example.org/vocab#test")), (.iri (cp! "http://example.org/vocab#B")), (.blank (cp! "b1")), none⟩,
   ⟨(.blank (cp! "b0")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "b2")), none⟩,
   ⟨(.blank (cp! "b1")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "b2")), none⟩]

/-- Test suite, test063: expected output (official, SHA-256), as a dataset. -/
def test063outD : Dataset :=
  [⟨(.iri (cp! "http://example.org/vocab#test")), (.iri (cp! "http://example.org/vocab#A")), (.blank (cp! "c14n2")), none⟩,
   ⟨(.iri (cp! "http://example.org/vocab#test")), (.iri (cp! "http://example.org/vocab#B")), (.blank (cp! "c14n0")), none⟩,
   ⟨(.blank (cp! "c14n0")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "c14n1")), none⟩,
   ⟨(.blank (cp! "c14n2")), (.iri (cp! "http://example.org/vocab#next")), (.blank (cp! "c14n1")), none⟩]

/-- Test suite, test074: input. -/
def test074in : Dataset :=
  [⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e0")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e1")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e2")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e3")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e4")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e5")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e6")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e7")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e8")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e0")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e1")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e2")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e3")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e4")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e5")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e6")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e7")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e8")), none⟩,
   ⟨(.blank (cp! "e9")), (.iri (cp! "http:/example.com/p")), (.blank (cp! "e9")), none⟩]


/-- Part of `testsuite_exact_small` (one kernel check per test, to keep memory low). -/
theorem testsuite_exact_002 : (canonicalize testParams test002in).toOption = some test002out := by
  decide +kernel

/-- Part of `testsuite_exact_small` (one kernel check per test, to keep memory low). -/
theorem testsuite_exact_003 : (canonicalize testParams test003in).toOption = some test003out := by
  decide +kernel

/-- Part of `testsuite_exact_small` (one kernel check per test, to keep memory low). -/
theorem testsuite_exact_005 : (canonicalize testParams test005in).toOption = some test005out := by
  decide +kernel

/-- Part of `testsuite_exact_small` (one kernel check per test, to keep memory low). -/
theorem testsuite_exact_017 : (canonicalize testParams test017in).toOption = some test017out := by
  decide +kernel

/-- Part of `testsuite_exact_small` (one kernel check per test, to keep memory low). -/
theorem testsuite_exact_021 : (canonicalize testParams test021in).toOption = some test021out := by
  decide +kernel

/-- Part of `testsuite_exact_small` (one kernel check per test, to keep memory low). -/
theorem testsuite_exact_022 : (canonicalize testParams test022in).toOption = some test022out := by
  decide +kernel

/-- Part of `testsuite_exact_small` (one kernel check per test, to keep memory low). -/
theorem testsuite_exact_043 : (canonicalize testParams test043in).toOption = some test043out := by
  decide +kernel

/-- Part of `testsuite_exact_small` (one kernel check per test, to keep memory low). -/
theorem testsuite_exact_062 : (canonicalize testParams test062in).toOption = some test062out := by
  decide +kernel

/-- Tests 002 (ground triple), 003, 005, 017 (one blank node), 021, 022 (circles of two:
    symmetric), 043 (language tag), 062 (datatypes): the stand-in gives exactly the official
    canonical form. -/
theorem testsuite_exact_small :
    (canonicalize testParams test002in).toOption = some test002out ∧
    (canonicalize testParams test003in).toOption = some test003out ∧
    (canonicalize testParams test005in).toOption = some test005out ∧
    (canonicalize testParams test017in).toOption = some test017out ∧
    (canonicalize testParams test021in).toOption = some test021out ∧
    (canonicalize testParams test022in).toOption = some test022out ∧
    (canonicalize testParams test043in).toOption = some test043out ∧
    (canonicalize testParams test062in).toOption = some test062out :=
  ⟨testsuite_exact_002, testsuite_exact_003, testsuite_exact_005, testsuite_exact_017,
   testsuite_exact_021, testsuite_exact_022, testsuite_exact_043, testsuite_exact_062⟩

/-- Test 060 ("n-quads escaping"): no blank nodes, so the canonical form is independent of the
    hash; the Appendix A escaping rules (ECHAR, UCHAR with uppercase HEX, native characters,
    xsd:string without datatype, IRIs with native characters) reproduce the official output
    exactly. -/
theorem testsuite_060_escaping :
    (canonicalize testParams test060in).toOption = some test060out := by
  decide +kernel

/-- Part of `testsuite_up_to_labels`. -/
theorem testsuite_up_to_labels_020 :
    ((canonicalize testParams test020in).toOption.map fun o => equalUpToLabels o test020outD 3) = some true := by
  decide +kernel

/-- Part of `testsuite_up_to_labels`. -/
theorem testsuite_up_to_labels_024 :
    ((canonicalize testParams test024in).toOption.map fun o => equalUpToLabels o test024outD 3) = some true := by
  decide +kernel

/-- Part of `testsuite_up_to_labels`. -/
theorem testsuite_up_to_labels_063 :
    ((canonicalize testParams test063in).toOption.map fun o => equalUpToLabels o test063outD 3) = some true := by
  decide +kernel

/-- Tests 020 (diamond), 024 (double circle of 3), 063 (diamond with _:b): equal to the official
    output up to a renaming of the canonical labels (with SHA-256 the labels come in another
    order). -/
theorem testsuite_up_to_labels :
    ((canonicalize testParams test020in).toOption.map fun o => equalUpToLabels o test020outD 3) = some true ∧
    ((canonicalize testParams test024in).toOption.map fun o => equalUpToLabels o test024outD 3) = some true ∧
    ((canonicalize testParams test063in).toOption.map fun o => equalUpToLabels o test063outD 3) = some true :=
  ⟨testsuite_up_to_labels_020, testsuite_up_to_labels_024, testsuite_up_to_labels_063⟩

/-- Test 074 ("poison - Clique Graph (negative test)", expected: an error): with a small guard the
    translation raises the poison error instead of exploring the 9! permutations. -/
theorem testsuite_074_poison :
    (match canonicalize ⟨idHash, cpLt, ⟨1, 20⟩, true⟩ test074in with
     | .error _ => true | .ok _ => false) = true := by
  decide +kernel
