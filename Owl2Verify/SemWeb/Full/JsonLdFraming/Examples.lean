import Owl2Verify.SemWeb.Full.JsonLdFraming.Api

/-!
  Owl2Verify.SemWeb.Full.JsonLdFraming.Examples

  Part 6 of the Lean translation of JSON-LD 1.1 Framing: validation against the document's own
  examples (§2, the only section with examples; §3 has none).  Every example whose input,
  frame and output are all given is checked.

  Method.  Input, frame and output are hand-transcribed in EXPANDED form: the input as the
  JSON-LD 1.1 expansion algorithm produces it, the frame as expansion with the frameExpansion
  flag produces it (`@id`/`@type`/`@value`/`@language` values as arrays), and the output as the
  framing results of §5.1 step 18, i.e. before compaction (compaction is a parameter of this
  module).  A default value produced by step 7.4 therefore appears as `["@null"]` or as the
  expanded default value.  Each check runs §5.1 steps 14–18 (`frameResults`: node map
  generation, merging, the Framing Algorithm, blank-node pruning, `@preserve` replacement) in
  the kernel and compares with the expected output as JSON (map order and, outside `@list`,
  array order ignored).  Runs use `ordered := true`, which the examples assume ("assuming that
  the ordered flag is true", §2.3.1).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdFraming.Examples

open Owl2Verify.SemWeb.Full.JsonLdFraming

/-! ## Fixtures -/

/-- Test fixture for "valid IRI" ([RFC3987] is delegated): a letter, then a colon somewhere,
and not a blank node identifier. -/
def testIsIRI (s : String) : Bool :=
  match s.toList with
  | c :: cs => (('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')) && cs.contains ':' && !isBlankNodeId s
  | [] => false

/-- String value. -/
abbrev js := JValue.str
/-- Map. -/
abbrev jo := JValue.obj
/-- Array. -/
abbrev ja := JValue.arr
/-- Boolean. -/
abbrev jb := JValue.bool
/-- Integer. -/
def ji (i : Int) : JValue := .num (JNum.ofInt i)
/-- Value object with a string. -/
def vs (s : String) : JValue := jo [("@value", js s)]
/-- Language-tagged value object. -/
def vl (s l : String) : JValue := jo [("@value", js s), ("@language", js l)]
/-- Node reference. -/
def r (s : String) : JValue := jo [("@id", js s)]
/-- The default value `@null` after step 18 (an output property `[{"@preserve": "@null"}]`
becomes `["@null"]`). -/
def nullDefault : JValue := ja [js "@null"]
/-- Wildcard `[{}]`. -/
def wild : JValue := ja [jo []]

/-- The default options of the examples: json-ld-1.1, ordered. -/
def opts : JsonLdOptions := { ordered := true }

/-- Run §5.1 steps 14–18 and compare with the expected output. -/
def checkFrame (o : JsonLdOptions) (frameDefault : Bool) (input frame expected : JValue) : Bool :=
  match frameResults {} testIsIRI o frameDefault input frame with
  | .ok rs => (JValue.arr rs).sameDoc expected
  | .error _ => false

/-- The framing results (for statements about differences). -/
def runFrame (o : JsonLdOptions) (frameDefault : Bool) (input frame : JValue) : M (List JValue) :=
  frameResults {} testIsIRI o frameDefault input frame

/-! ## The library data (Examples 3, 24, 30, 47) -/

/-- IRIs of the library examples. -/
def lib : String := "http://example.org/library"
def rep : String := "http://example.org/library/the-republic"
def intro : String := "http://example.org/library/the-republic#introduction"
def tLibrary : String := "http://example.org/Library"
def tBook : String := "http://example.org/Book"
def tChapter : String := "http://example.org/Chapter"
def pContains : String := "http://example.org/contains"
def pLocation : String := "http://example.org/location"
def pCreator : String := "http://example.org/creator"
def pTitle : String := "http://example.org/title"
def pDescription : String := "http://example.org/description"
def pBooks : String := "http://example.org/books"
def pName : String := "http://example.org/name"

/-- The Chapter node of Example 3 (expanded). -/
def introNode : JValue := jo [("@id", js intro), ("@type", ja [js tChapter]),
  (pDescription, ja [vs "An introductory chapter on The Republic."]),
  (pTitle, ja [vs "The Introduction"])]

/-- The Book node of Example 3 with `contains` value `c`. -/
def repNode (c : JValue) : JValue := jo [("@id", js rep), ("@type", ja [js tBook]),
  (pCreator, ja [vs "Plato"]), (pTitle, ja [vs "The Republic"]), (pContains, ja [c])]

/-- The Library node of Example 3 with `contains` value `c`. -/
def libNode (c : JValue) : JValue := jo [("@id", js lib), ("@type", ja [js tLibrary]),
  (pLocation, ja [vs "Athens"]), (pContains, ja [c])]

/-- Example 3 "Flattened library objects", expanded. -/
def ex3 : JValue := ja [libNode (r rep), repNode (r intro), introNode]

/-- Example 4 "Framed library objects", before compaction. -/
def ex4 : JValue := ja [libNode (repNode introNode)]

/-! ## §2.1 Framing -/

/-- Example 2 "Sample library frame", expanded. -/
def ex2 : JValue := ja [jo [("@type", ja [js tLibrary]),
  (pContains, ja [jo [("@type", ja [js tBook]),
    (pContains, ja [jo [("@type", ja [js tChapter])]])]])]]

/-- Examples 2, 3, 4 (and 5): framing the library. -/
theorem example4 : checkFrame opts false ex3 ex2 ex4 = true := by decide +kernel

/-- Example 6 "Library frame with property matching", expanded. -/
def ex6 : JValue := ja [jo [(pLocation, ja [jo [("@value", ja [js "Athens"])]]),
  (pContains, ja [jo [(pTitle, ja [jo [("@value", ja [js "The Republic"])]]),
    (pContains, ja [jo [(pTitle, ja [jo [("@value", ja [js "The Introduction"])]])]])]])]]

/-- §2.1.1 Examples 6, 3, 7: matching on properties gives the output of Example 4. -/
theorem example7 : checkFrame opts false ex3 ex6 ex4 = true := by decide +kernel

/-- Example 8 "Library frame with wildcard matching", expanded. -/
def ex8 : JValue := ja [jo [(pLocation, wild),
  (pContains, ja [jo [(pCreator, wild), (pContains, ja [jo [(pDescription, wild)]])]])]]

/-- §2.1.2 Examples 8, 3, 9: wildcard matching. -/
theorem example9 : checkFrame opts false ex3 ex8 ex4 = true := by decide +kernel

/-- Example 10 "Library frame with absent matching", expanded. -/
def ex10 : JValue := ja [jo [(pCreator, ja []), (pTitle, ja []),
  (pContains, ja [jo [(pLocation, ja []), (pDescription, ja []),
    (pContains, ja [jo [(pLocation, ja [])]])]])]]

/-- Example 11 before compaction: "additional properties with the value null are added for
those properties explicitly excluded". -/
def ex11 : JValue := ja [jo [("@id", js lib), ("@type", ja [js tLibrary]),
  (pLocation, ja [vs "Athens"]), (pCreator, nullDefault), (pTitle, nullDefault),
  (pContains, ja [jo [("@id", js rep), ("@type", ja [js tBook]),
    (pCreator, ja [vs "Plato"]), (pDescription, nullDefault), (pLocation, nullDefault),
    (pTitle, ja [vs "The Republic"]),
    (pContains, ja [jo [("@id", js intro), ("@type", ja [js tChapter]),
      (pDescription, ja [vs "An introductory chapter on The Republic."]),
      (pLocation, nullDefault), (pTitle, ja [vs "The Introduction"])]])]])]]

/-- §2.1.3 Examples 10, 3, 11: match on the absence of a property (needs the positive
match-none case, Observation O11). -/
theorem example11 : checkFrame opts false ex3 ex10 ex11 = true := by decide +kernel

/-- Under the literal §4.2 (no positive match-none case) Example 10 matches nothing. -/
theorem example11_literal_reading :
    (match frameResults { matchNoneOnAbsent := false } testIsIRI opts false ex3 ex10 with
     | .ok rs => rs.isEmpty
     | .error _ => false) = true := by decide +kernel

/-- Example 12 "Multilingual library objects", expanded. -/
def ex12 : JValue := ja [
  jo [("@id", js lib), ("@type", ja [js tLibrary]),
    (pLocation, ja [vl "Athens" "en", vl "Αθήνα" "grc", vl "Athína" "el-Latn"]),
    (pContains, ja [r rep])],
  jo [("@id", js rep), ("@type", ja [js tBook]),
    (pCreator, ja [vl "Plato" "en", vl "Πλάτων" "grc", vl "Plátōn" "el-Latn"]),
    (pTitle, ja [vl "The Republic" "en", vl "Πολιτεία" "grc", vl "Res Publica" "el-Latn"]),
    (pContains, ja [r intro])],
  introNode]

/-- A value pattern `{"@value": {}, "@language": "el-Latn"}`, expanded. -/
def elLatn : JValue := ja [jo [("@value", wild), ("@language", ja [js "el-Latn"])]]

/-- Example 13 "Library frame with language matching", expanded. -/
def ex13 : JValue := ja [jo [(pLocation, elLatn),
  (pContains, ja [jo [(pCreator, elLatn), (pTitle, elLatn),
    (pContains, ja [jo [(pTitle, ja [jo [("@value", ja [js "The Introduction"])]])]])]])]]

/-- Example 14 before compaction. -/
def ex14 : JValue := ja [jo [("@id", js lib), ("@type", ja [js tLibrary]),
  (pLocation, ja [vl "Athína" "el-Latn"]),
  (pContains, ja [jo [("@id", js rep), ("@type", ja [js tBook]),
    (pCreator, ja [vl "Plátōn" "el-Latn"]), (pTitle, ja [vl "Res Publica" "el-Latn"]),
    (pContains, ja [introNode])]])]]

/-- §2.1.4 Examples 12, 13, 14: matching on values; non-matching values are left out (needs
the value filter of step 7.3.3, Observation O13). -/
theorem example14 : checkFrame opts false ex12 ex13 ex14 = true := by decide +kernel

/-- With the literal step 7.3.3 (every value copied) all three locations are output. -/
theorem example14_literal_reading :
    (match frameResults { filterValues := false } testIsIRI opts false ex12 ex13 with
     | .ok rs => (JValue.arr rs).sameDoc ex14
     | .error _ => true) = false := by decide +kernel

/-- Example 15 "Library frame with @id matching", expanded. -/
def ex15 : JValue := ja [jo [("@id", ja [js lib]),
  (pContains, ja [jo [("@id", ja [js rep]), (pContains, ja [jo [("@id", ja [js intro])]])]])]]

/-- §2.1.5 Examples 15, 3, 16. -/
theorem example16 : checkFrame opts false ex3 ex15 ex4 = true := by decide +kernel

/-- Example 17 "Library frame with array @id matching", expanded. -/
def ex17 : JValue := ja [jo [("@id", ja [js "http://example.org/home", js lib]),
  (pContains, ja [jo [("@id", ja [js rep]), (pContains, ja [jo [("@id", ja [js intro])]])]])]]

/-- §2.1.5 Examples 17, 3, 18. -/
theorem example18 : checkFrame opts false ex3 ex17 ex4 = true := by decide +kernel

/-- Example 20 before compaction: every node at the top level, embedded again in each. -/
def ex20 : JValue := ja [libNode (repNode introNode), repNode introNode, introNode]

/-- §2.1.6 Examples 19, 3, 20: the empty frame.  Expansion turns the frame `{}` into the empty
array (free-floating empty map, JSON-LD 1.1 API §5.1.2 step 19), read as the empty frame
(Observation O6). -/
theorem example20 : checkFrame opts false ex3 (ja []) ex20 = true := by decide +kernel

/-- The same with the frame transcribed as `[{}]`. -/
theorem example20' : checkFrame opts false ex3 (ja [jo []]) ex20 = true := by decide +kernel

/-! ## §2.2 Default content -/

/-- Example 21 "Sample library frame with @default value", expanded. -/
def ex21 : JValue := ja [jo [("@type", ja [js tLibrary]),
  (pDescription, ja [jo [("@value", ja [js "A great Library."])]]),
  (pContains, ja [jo [("@type", ja [js tBook]),
    (pDescription, ja [jo [("@default", ja [vs "A great book."])]]),
    (pContains, ja [jo [("@type", ja [js tChapter])]])]])]]

/-- Example 22 before compaction. -/
def ex22 : JValue := ja [jo [("@id", js lib), ("@type", ja [js tLibrary]),
  (pDescription, nullDefault), (pLocation, ja [vs "Athens"]),
  (pContains, ja [jo [("@id", js rep), ("@type", ja [js tBook]),
    (pCreator, ja [vs "Plato"]), (pDescription, ja [vs "A great book."]),
    (pTitle, ja [vs "The Republic"]), (pContains, ja [introNode])]])]]

/-- §2.2 Examples 21, 3, 22. -/
theorem example22 : checkFrame opts false ex3 ex21 ex22 = true := by decide +kernel

/-- Example 23 "Sample library frame with @default type", expanded. -/
def ex23 : JValue := ja [jo [("@type", ja [js tLibrary]),
  (pContains, ja [jo [("@type", ja [jo [("@default", js tBook)]]),
    (pCreator, ja [jo [("@value", ja [js "Plato"])]]),
    (pContains, ja [jo [("@type", ja [jo [("@default", js tChapter)]]),
      (pDescription, ja [jo [("@value", ja [js "An introductory chapter on The Republic."])]])]])]])]]

/-- Example 24 "Typeless library objects", expanded. -/
def ex24 : JValue := ja [
  jo [("@id", js lib), ("@type", ja [js tLibrary]), (pContains, ja [r rep])],
  jo [("@id", js rep), (pCreator, ja [vs "Plato"]), (pTitle, ja [vs "The Republic"]),
      (pContains, ja [r intro])],
  jo [("@id", js intro), (pDescription, ja [vs "An introductory chapter on The Republic."]),
      (pTitle, ja [vs "The Introduction"])]]

/-- What Examples 23 and 24 give: Example 25 without its `"description": "A great book."`
entry (Observation O2). -/
def ex25derived : JValue := ja [jo [("@id", js lib), ("@type", ja [js tLibrary]),
  (pContains, ja [jo [("@id", js rep), ("@type", ja [js tBook]),
    (pCreator, ja [vs "Plato"]), (pTitle, ja [vs "The Republic"]),
    (pContains, ja [introNode])]])]]

/-- Example 25 as printed, before compaction. -/
def ex25printed : JValue := ja [jo [("@id", js lib), ("@type", ja [js tLibrary]),
  (pContains, ja [jo [("@id", js rep), ("@type", ja [js tBook]),
    (pCreator, ja [vs "Plato"]), (pDescription, ja [vs "A great book."]),
    (pTitle, ja [vs "The Republic"]), (pContains, ja [introNode])]])]]

/-- §2.2 Examples 23, 24: default types are supplied. -/
theorem example25_derived : checkFrame opts false ex24 ex23 ex25derived = true := by
  decide +kernel

/-- Example 25 as printed is not the result of Examples 23 and 24 (Observation O2). -/
theorem example25_printed_differs : checkFrame opts false ex24 ex23 ex25printed = false := by
  decide +kernel

/-! ## §2.3 Framing flags -/

/-- Example 26 "Sample library frame with implicit @embed set to @once", expanded. -/
def ex26 : JValue := ja [jo [("@type", ja [js tLibrary])]]

/-- §2.3.1 Examples 26, 3, 27. -/
theorem example27 : checkFrame opts false ex3 ex26 ex4 = true := by decide +kernel

/-- Example 28 "Sample library frame with explicit @embed set to @never", expanded. -/
def ex28 : JValue := ja [jo [("@type", ja [js tLibrary]),
  (pContains, ja [jo [("@type", ja [js tBook]), ("@embed", ja [vs "@never"])]])]]

/-- §2.3.1 Examples 28, 3, 29. -/
theorem example29 : checkFrame opts false ex3 ex28 (ja [libNode (r rep)]) = true := by
  decide +kernel

/-- Example 30 "Flattened library objects with double index", expanded. -/
def ex30 : JValue := ja [
  jo [("@id", js lib), ("@type", ja [js tLibrary]), (pBooks, ja [r rep]), (pContains, ja [r rep])],
  repNode (r intro), introNode]

/-- §2.3.1 Examples 26, 30, 31: with @once only the first property (in order) embeds. -/
theorem example31 : checkFrame opts false ex30 ex26
    (ja [jo [("@id", js lib), ("@type", ja [js tLibrary]),
      (pBooks, ja [repNode introNode]), (pContains, ja [r rep])]]) = true := by decide +kernel

/-- Example 32 "Sample library frame with explicit @embed set to @always", expanded. -/
def ex32 : JValue := ja [jo [("@type", ja [js tLibrary]), ("@embed", ja [vs "@always"])]]

/-- §2.3.1 Examples 32, 30, 33. -/
theorem example33 : checkFrame opts false ex30 ex32
    (ja [jo [("@id", js lib), ("@type", ja [js tLibrary]),
      (pBooks, ja [repNode introNode]), (pContains, ja [repNode introNode])]]) = true := by
  decide +kernel

/-- Example 34 "Sample library frame with @explicit set to true", expanded. -/
def ex34 : JValue := ja [jo [("@type", ja [js tLibrary]), (pDescription, wild),
  (pContains, ja [jo [("@type", ja [js tBook]), ("@explicit", ja [jo [("@value", jb true)]]),
    (pTitle, wild), (pContains, ja [jo [("@type", ja [js tChapter])]])]])]]

/-- §2.3.2 Examples 34, 3, 35 (Example 35 printed with the omitted `creator` struck through in
the rendering; the prose says it "does not exist in the output"). -/
theorem example35 : checkFrame opts false ex3 ex34
    (ja [jo [("@id", js lib), ("@type", ja [js tLibrary]), (pDescription, nullDefault),
      (pLocation, ja [vs "Athens"]),
      (pContains, ja [jo [("@id", js rep), ("@type", ja [js tBook]),
        (pTitle, ja [vs "The Republic"]), (pContains, ja [introNode])]])]]) = true := by
  decide +kernel

/-- IRIs of Examples 36–40. -/
def john : String := "http://example.org#John"
def jane : String := "http://example.org#Jane"
def tPerson : String := "http://example.org/Person"
def pChild : String := "http://example.org/child"

/-- Example 36 "Sample parent/child relationship data", expanded. -/
def ex36 : JValue := ja [
  jo [("@id", js john), ("@type", ja [js tPerson]), ("http://example.org/name", ja [vs "John"]),
      (pChild, ja [r jane])],
  jo [("@id", js jane), ("@type", ja [js tPerson]), ("http://example.org/name", ja [vs "Jane"])]]

/-- Jane's node. -/
def janeNode : JValue :=
  jo [("@id", js jane), ("@type", ja [js tPerson]), ("http://example.org/name", ja [vs "Jane"])]

/-- §2.3.3 Examples 37, 36, 38: `child` defaults to null for Jane. -/
theorem example38 : checkFrame opts false ex36
    (ja [jo [("@type", ja [js tPerson]), (pChild, ja [jo [("@embed", ja [vs "@always"])]])]])
    (ja [jo [("@id", js john), ("@type", ja [js tPerson]),
          ("http://example.org/name", ja [vs "John"]), (pChild, ja [janeNode])],
         jo [("@id", js jane), ("@type", ja [js tPerson]),
          ("http://example.org/name", ja [vs "Jane"]), (pChild, nullDefault)]]) = true := by
  decide +kernel

/-- §2.3.3 Examples 39, 36, 40: with `@omitDefault` Jane has no `child`. -/
theorem example40 : checkFrame opts false ex36
    (ja [jo [("@type", ja [js tPerson]), (pChild, ja [jo [("@embed", ja [vs "@always"]),
      ("@omitDefault", ja [jo [("@value", jb true)]])]])]])
    (ja [jo [("@id", js john), ("@type", ja [js tPerson]),
          ("http://example.org/name", ja [vs "John"]), (pChild, ja [janeNode])],
         janeNode]) = true := by
  decide +kernel

/-- §2.3.4 Example 41: with the omit graph flag false the single result is wrapped in `@graph`
(step 21, applied to the compacted Example 4). -/
theorem example41 :
    (applyOmitGraph false (jo [("@context", jo [("@vocab", js "http://example.org/")]),
        ("@id", js lib), ("@type", js "Library")]) ==
      jo [("@context", jo [("@vocab", js "http://example.org/")]),
          ("@graph", ja [jo [("@id", js lib), ("@type", js "Library")]])]) = true := by decide

/-- Example 42 "Frame with @requireAll", expanded. -/
def ex42 : JValue := ja [jo [("@type", ja [js tLibrary]),
  (pContains, ja [jo [("@requireAll", ja [jo [("@value", jb true)]]), (pCreator, wild),
    (pTitle, wild),
    (pContains, ja [jo [("@requireAll", ja [jo [("@value", jb true)]]), (pDescription, wild),
      (pTitle, wild)]])]])]]

/-- §2.3.5 Examples 42, 3, 43. -/
theorem example43 : checkFrame opts false ex3 ex42 ex4 = true := by decide +kernel

/-! ## §2.4 Reverse framing -/

/-- Example 44 "Inverted library frame", expanded (`within` is `{"@reverse": "contains"}`). -/
def ex44 : JValue := ja [jo [("@type", ja [js tChapter]),
  ("@reverse", jo [(pContains, ja [jo [("@type", ja [js tBook]),
    ("@reverse", jo [(pContains, ja [jo [("@type", ja [js tLibrary])]])])]])])]]

/-- Example 45 before compaction. -/
def ex45 : JValue := ja [jo [("@id", js intro), ("@type", ja [js tChapter]),
  (pDescription, ja [vs "An introductory chapter on The Republic."]),
  (pTitle, ja [vs "The Introduction"]),
  ("@reverse", jo [(pContains, ja [jo [("@id", js rep), ("@type", ja [js tBook]),
    (pContains, ja [r intro]), (pCreator, ja [vs "Plato"]), (pTitle, ja [vs "The Republic"]),
    ("@reverse", jo [(pContains, ja [jo [("@id", js lib), ("@type", ja [js tLibrary]),
      (pLocation, ja [vs "Athens"]), (pContains, ja [r rep])]])])]])])]]

/-- §2.4 Examples 44, 3, 45. -/
theorem example45 : checkFrame opts false ex3 ex44 ex45 = true := by decide +kernel

/-! ## §2.5 Framing named graphs -/

/-- The named graph of Example 47. -/
def gBooks : String := "http://example.org/graphs/books"

/-- Example 47 "Flattened Input with named graphs", expanded. -/
def ex47 : JValue := ja [
  jo [("@id", js gBooks), ("@graph", ja [repNode (r intro), introNode])],
  jo [("@id", js lib), ("@type", ja [js tLibrary]), (pContains, ja [r gBooks]),
      (pName, ja [vs "Library"])]]

/-- Example 46 "Frame with named graphs", expanded. -/
def ex46 : JValue := ja [jo [("@type", ja [js tLibrary]),
  (pContains, ja [jo [("@id", ja [js gBooks]), ("@graph", ja [jo [("@type", ja [js tBook])]])]])]]

/-- §2.5 Examples 46, 47, 48. -/
theorem example48 : checkFrame opts false ex47 ex46
    (ja [jo [("@id", js lib), ("@type", ja [js tLibrary]), (pName, ja [vs "Library"]),
      (pContains, ja [jo [("@id", js gBooks), ("@graph", ja [repNode introNode])]])]]) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdFraming.Examples
