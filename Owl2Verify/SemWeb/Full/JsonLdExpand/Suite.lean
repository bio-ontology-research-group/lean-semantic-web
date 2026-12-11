import Owl2Verify.SemWeb.Full.JsonLdExpand.Expansion
import Owl2Verify.SemWeb.Full.JsonLdExpand.Iri

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

  Part 9 of the JSON-LD 1.1 translation: the harness for the official expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, README
  https://w3c.github.io/json-ld-api/tests/).  TEST HARNESS, not part of the specification.

  * Each test case carries its input file, its expected output file (or the expected error
    code string), and every context file it loads.  A file is given either as its verbatim
    text (a raw payload, `JValue.str`), which API §9.1 `expand()` step 4 and API §4.1.2 step
    5.2.5.1 parse with the RFC 8259 parser of Part 7 (`toInternal`), or transcribed into the
    internal representation.  The kernel-checked theorems (`SuiteA`...) use the transcribed
    form: evaluating the parser on whole files inside the kernel exhausts memory, so the
    parser is checked on small texts in `JsonText` only.
  * The parameters are the standard instance `Env.standard` (RFC 3987 IRIs, RFC 3986
    resolution, RFC 5646 language tags) with the case's loader.
  * Results are compared with "JSON-LD Object comparison" of the test-suite README: maps
    member by member without regard to order; arrays without regard to order except values of
    `@list`; language tags case-insensitively; numbers by value.
  * Options: documentUrl is the URL of the input file; `base`, `expandContext` (an IRI relative
    to the manifest) and `processingMode` are taken from the manifest entry; `ordered` is false
    (the default).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

open Owl2Verify.SemWeb.Full.JsonLdExpand

/-- The location of the test suite. -/
def suiteBase : String := "https://w3c.github.io/json-ld-api/tests/"

/-- Expected outcome of a test: an output document or an error code string. -/
inductive Expected where
  | output (doc : JValue)
  | error (code : String)

/-- One test of the expansion manifest. -/
structure SuiteCase where
  /-- manifest `@id`, e.g. `#t0001` -/
  id : String
  /-- the input file, relative to the manifest, e.g. `expand/0001-in.jsonld` -/
  input : String
  /-- the input document: either the verbatim text of the file as a raw payload (`.str`),
  or the file transcribed into the internal representation -/
  inputDoc : JValue
  /-- the expected result -/
  expected : Expected
  /-- further files the test may load (context files), relative to the manifest, as raw
  text (`.str`) or transcribed -/
  files : List (String × JValue) := []
  /-- option `base` -/
  base : Option String := none
  /-- option `expandContext`, relative to the manifest -/
  expandContext : Option String := none
  /-- option `processingMode` -/
  processingMode : ProcessingMode := .jsonLd11

/-- The LoadDocumentCallback of a test case: every file of the case (its input included),
at its URL in the test suite, as a raw JSON payload. -/
def SuiteCase.loader (c : SuiteCase) (url : String) : Option RemoteDocument :=
  match ((c.input, c.inputDoc) :: c.files).find? (fun f => suiteBase ++ f.1 == url) with
  | some f => some { documentUrl := url, document := f.2 }
  | none => none

/-- The parameters for a test case. -/
def SuiteCase.env (c : SuiteCase) : Env := Env.standard c.loader 32

/-- The options for a test case. -/
def SuiteCase.options (c : SuiteCase) : ExpandOptions :=
  { base := c.base,
    expandContext := c.expandContext.map (fun f => .str (suiteBase ++ f)),
    processingMode := c.processingMode }

/-- Fuel for the suite (bounds the nesting depth of the documents). -/
def suiteFuel : Nat := 200

/-- Run `expand()` on a test case. -/
def SuiteCase.run (c : SuiteCase) : M JValue :=
  expandApi suiteFuel c.env
    (.remote { documentUrl := suiteBase ++ c.input, document := c.inputDoc }) c.options

/-! ## JSON-LD object comparison (test-suite README) -/

/-- ASCII lower case of a string (language tags are compared case-insensitively). -/
def lowerStr (s : String) : String :=
  String.ofList (s.toList.map (fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c))

mutual
/-- "JSON-LD Object comparison compares JSON objects, arrays, and values recursively". -/
def jldEq : Nat → JValue → JValue → Bool
  | 0, _, _ => false
  | n + 1, .obj a, .obj b =>
    -- "JSON objects are compared member by member without regard to the ordering of members"
    a.length == b.length && jldEqMembers n a b
  | n + 1, .arr xs, .arr ys =>
    -- "JSON arrays are generally compared without regard to order"
    xs.length == ys.length && jldEqUnordered n xs ys
  | _ + 1, .num x, .num y => x.numEq y
  | _ + 1, x, y => x == y
/-- Members of `a` all have an equal member in `b` (lengths are compared by the caller). -/
def jldEqMembers : Nat → JObj → JObj → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | n + 1, (k, v) :: rest, b =>
    (match JObj.get? b k with
     | some w =>
       -- "the lone exception being if the referencing key is @list"
       if k == "@list" then jldEqOrdered n v w
       -- "Values of @language ... compare language tags in a case-independent way"
       else if k == "@language" then
         (match v, w with
          | .str s, .str t => lowerStr s == lowerStr t
          | _, _ => jldEq n v w)
       else jldEq n v w
     | none => false) && jldEqMembers n rest b
/-- Arrays compared in order (values of `@list`). -/
def jldEqOrdered : Nat → JValue → JValue → Bool
  | 0, _, _ => false
  | n + 1, .arr xs, .arr ys => xs.length == ys.length && jldEqList n xs ys
  | n + 1, x, y => jldEq n x y
/-- Pointwise comparison. -/
def jldEqList : Nat → List JValue → List JValue → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | n + 1, x :: xs, y :: ys => jldEq n x y && jldEqList n xs ys
  | _ + 1, _, _ => false
/-- Every element of the first list matched with a distinct element of the second. -/
def jldEqUnordered : Nat → List JValue → List JValue → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | n + 1, x :: xs, ys =>
    match removeMatch n x ys with
    | some ys' => jldEqUnordered n xs ys'
    | none => false
  | _ + 1, _, _ => false
/-- Remove the first element equal to `x`. -/
def removeMatch : Nat → JValue → List JValue → Option (List JValue)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | n + 1, x, y :: ys =>
    if jldEq n x y then some ys
    else (removeMatch n x ys).map (y :: ·)
end

/-- The outcome of a test: positive tests pass when the output equals the expected document;
negative tests pass when the expected error code is raised. -/
def SuiteCase.passes (c : SuiteCase) : Bool :=
  match c.run, c.expected with
  | .ok v, .output t =>
    match toInternal t with
    | some e => jldEq 1000 v e
    | none => false
  | .error (.code code), .error name => code.name == name
  | _, _ => false

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
