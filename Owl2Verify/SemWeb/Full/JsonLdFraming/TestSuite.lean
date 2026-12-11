import Owl2Verify.SemWeb.Full.JsonLdFraming.Examples

/-!
  Owl2Verify.SemWeb.Full.JsonLdFraming.TestSuite

  Part 7 of the Lean translation of JSON-LD 1.1 Framing: a hand-transcribed sample of the
  official framing test suite (https://w3c.github.io/json-ld-framing/tests/frame-manifest.jsonld,
  fetched 11 Dec 2026), 38 cases: positive evaluation tests in json-ld-1.1 and json-ld-1.0
  processing mode, the three negative (error) tests, and one 1.0-compatibility test (#t0059,
  `@embed: @last`) where the Recommendation's text and the suite disagree.

  Same method as `Examples`: inputs and frames in expanded form (as JSON-LD 1.1 expansion,
  with frameExpansion for frames, produces them), expected outputs as framing results before
  compaction (§5.1 step 18), comparison as JSON documents, `ordered := true`.  Where the test's
  input has language tags with capitals, the transcription uses the lower-cased tag (JSON-LD
  1.1 API §1.4: "Processors may normalize language tags to lowercase"; the expected outputs of
  the suite assume it).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdFraming.TestSuite

open Owl2Verify.SemWeb.Full.JsonLdFraming
open Owl2Verify.SemWeb.Full.JsonLdFraming.Examples

/-- json-ld-1.0 processing mode, ordered. -/
def opts10 : JsonLdOptions := { ordered := true, processingMode := .jsonLd10 }

/-- The error of a run, if any. -/
def frameError (o : JsonLdOptions) (frameDefault : Bool) (input frame : JValue) : Option Err :=
  errorOf (runFrame o frameDefault input frame)

/-- An expanded boolean flag value. -/
def flagT : JValue := ja [jo [("@value", jb true)]]
def flagF : JValue := ja [jo [("@value", jb false)]]
/-- A value pattern with exactly the given `@value`. -/
def pv (s : String) : JValue := ja [jo [("@value", ja [js s])]]

/-! ## Library tests (#t0001, #t0005; prefixes `ex:` = http://example.org/vocab#) -/

def tlib : String := "http://example.org/test/#library"
def tbook : String := "http://example.org/test#book"
def tchap : String := "http://example.org/test#chapter"
def vLibrary : String := "http://example.org/vocab#Library"
def vBook : String := "http://example.org/vocab#Book"
def vChapter : String := "http://example.org/vocab#Chapter"
def vContains : String := "http://example.org/vocab#contains"
def dcTitle : String := "http://purl.org/dc/terms/title"
def dcContributor : String := "http://purl.org/dc/terms/contributor"
def dcDescription : String := "http://purl.org/dc/terms/description"

def t1chap : JValue := jo [("@id", js tchap), ("@type", ja [js vChapter]),
  (dcDescription, ja [vs "Fun"]), (dcTitle, ja [vs "Chapter One"])]
def t1book (c : JValue) : JValue := jo [("@id", js tbook), ("@type", ja [js vBook]),
  (dcContributor, ja [vs "Writer"]), (dcTitle, ja [vs "My Book"]), (vContains, ja [c])]
def t1lib (c : JValue) : JValue :=
  jo [("@id", js tlib), ("@type", ja [js vLibrary]), (vContains, ja [c])]
/-- frame/0001-in.jsonld, expanded. -/
def t1in : JValue := ja [t1lib (r tbook), t1book (r tchap), t1chap]

/-- #t0001 "Library framing example" (json-ld-1.0). -/
theorem t0001 : checkFrame opts10 false t1in
    (ja [jo [("@type", ja [js vLibrary]), (vContains, ja [jo [("@type", ja [js vBook]),
      (vContains, ja [jo [("@type", ja [js vChapter])]])]])]])
    (ja [t1lib (t1book t1chap)]) = true := by decide +kernel

/-- #t0005 "reframe (explicit)" (json-ld-1.0). -/
theorem t0005 : checkFrame opts10 false t1in
    (ja [jo [("@explicit", flagT), ("@type", ja [js vLibrary]),
      (vContains, ja [jo [("@explicit", flagT), ("@type", ja [js vBook]), (dcTitle, wild),
        (vContains, ja [jo [("@explicit", flagT), ("@type", ja [js vChapter]), (dcTitle, wild),
          ("http://example.org/vocab#null", wild)]])]])]])
    (ja [jo [("@id", js tlib), ("@type", ja [js vLibrary]),
      (vContains, ja [jo [("@id", js tbook), ("@type", ja [js vBook]),
        (dcTitle, ja [vs "My Book"]),
        (vContains, ja [jo [("@id", js tchap), ("@type", ja [js vChapter]),
          (dcTitle, ja [vs "Chapter One"]), ("http://example.org/vocab#null", nullDefault)]])]])]])
    = true := by decide +kernel

/-! ## #t0009 default value -/

def e1 : String := "http://example.org/test/#example1"
def e2 : String := "http://example.org/test/#example2"

/-- #t0009 "default value" (json-ld-1.0): `@default` values, `@omitDefault`, null defaults. -/
theorem t0009 : checkFrame opts10 false
    (ja [jo [("@id", js e1), ("@type", ja [js "http://example.org/vocab#Example1"]),
          ("http://example.org/vocab#p1", ja [vs "non-default"]),
          ("http://example.org/vocab#p6", ja [r e2])],
         jo [("@id", js e2), ("@type", ja [js "http://example.org/vocab#Example2"])]])
    (ja [jo [("@type", ja [js "http://example.org/vocab#Example1"]),
      ("http://example.org/vocab#p2", ja [jo [("@default", ja [vs "custom-default"])]]),
      ("http://example.org/vocab#p3", ja [jo [("@default", ja [jo [("@value", ji 3)]])]]),
      ("http://example.org/vocab#p4", ja [jo [("@omitDefault", flagT)]]),
      ("http://example.org/vocab#p5", wild),
      ("http://example.org/vocab#p6", ja [jo [("@type", ja [js "http://example.org/vocab#Example2"]),
        ("http://example.org/vocab#p3", ja [jo [("@default", ja [jo [("@value", ji 4)]])]])]]),
      ("http://example.org/vocab#p7", ja [jo [("@type", ja [js "http://example.org/vocab#Example3"])]])]])
    (ja [jo [("@id", js e1), ("@type", ja [js "http://example.org/vocab#Example1"]),
      ("http://example.org/vocab#p1", ja [vs "non-default"]),
      ("http://example.org/vocab#p2", ja [vs "custom-default"]),
      ("http://example.org/vocab#p3", ja [jo [("@value", ji 3)]]),
      ("http://example.org/vocab#p5", nullDefault),
      ("http://example.org/vocab#p6", ja [jo [("@id", js e2),
        ("@type", ja [js "http://example.org/vocab#Example2"]),
        ("http://example.org/vocab#p3", ja [jo [("@value", ji 4)]])]]),
      ("http://example.org/vocab#p7", nullDefault)]]) = true := by decide +kernel

/-! ## #t0011, #t0030, #t0054 embedding flags (`ex:` = http://www.example.com/#) -/

def wSubject : String := "http://www.example.com/#subject"
def wEmbedded : String := "http://www.example.com/#embedded"
def wNotEmbedded : String := "http://www.example.com/#notembedded"
def wThing : String := "http://www.example.com/#Thing"
def wEmbed : String := "http://www.example.com/#embed"
def wNoEmbed : String := "http://www.example.com/#noembed"
def wTitle : String := "http://www.example.com/#title"

def wEmbeddedNode : JValue := jo [("@id", js wEmbedded), (wTitle, ja [vs "Embedded"])]
/-- frame/0011-in.jsonld, expanded (not flattened). -/
def t11in : JValue := ja [jo [("@id", js wSubject), ("@type", ja [js wThing]),
  (wEmbed, ja [wEmbeddedNode]),
  (wNoEmbed, ja [jo [("@id", js wNotEmbedded), (wTitle, ja [vs "Not Embedded"])]])]]
def t11out : JValue := ja [jo [("@id", js wSubject), ("@type", ja [js wThing]),
  (wEmbed, ja [wEmbeddedNode]), (wNoEmbed, ja [r wNotEmbedded])]]

/-- #t0011 "@embed true/false": booleans are accepted for `@embed` (Observation O3). -/
theorem t0011 : checkFrame opts false t11in
    (ja [jo [("@type", ja [js wThing]), (wEmbed, ja [jo [("@embed", flagT)]]),
      (wNoEmbed, ja [jo [("@embed", flagF)]])]]) t11out = true := by decide +kernel

/-- #t0030 "@embed @always/@never". -/
theorem t0030 : checkFrame opts false t11in
    (ja [jo [("@type", ja [js wThing]), (wEmbed, ja [jo [("@embed", ja [vs "@always"])]]),
      (wNoEmbed, ja [jo [("@embed", ja [vs "@never"])]])]]) t11out = true := by decide +kernel

/-- #t0054 "Out of range @embed value" (negative test: invalid @embed value). -/
theorem t0054 : frameError opts false t11in
    (ja [jo [("@type", ja [js wThing]), (wEmbed, ja [jo [("@embed", ja [vs "@sometimes"])]])]]) =
    some (.framing .invalidEmbedValue) := by decide +kernel

/-! ## #t0012 array frame -/

def med1 : String := "http://example.org/med-1"
def fill1 : String := "http://example.org/fill-1"
def spMed : String := "http://smartplatforms.org/terms#Medication"
def spFul : String := "http://smartplatforms.org/terms#Fulfillment"
def spHasFul : String := "http://smartplatforms.org/terms#hasFulfillment"
def spHasMed : String := "http://smartplatforms.org/terms#hasMedication"
def spLabel : String := "http://smartplatforms.org/terms#label"

/-- #t0012 "Array frame": `@type` with two IRIs, `@embed: false`, `@omitDefault: true`. -/
theorem t0012 : checkFrame opts false
    (ja [jo [("@id", js med1), ("@type", ja [js spMed]), (spHasFul, ja [r fill1]),
             (spLabel, ja [vs "Lisinopril"])],
         jo [("@id", js fill1), ("@type", ja [js spFul]), (spHasMed, ja [r med1]),
             (spLabel, ja [vs "30 pills on 2/2/2011"])]])
    (ja [jo [("@type", ja [js spMed, js spFul]),
      (spHasFul, ja [jo [("@omitDefault", flagT), ("@embed", flagF)]]),
      (spHasMed, ja [jo [("@omitDefault", flagT), ("@embed", flagF)]])]])
    (ja [jo [("@id", js fill1), ("@type", ja [js spFul]), (spHasMed, ja [r med1]),
             (spLabel, ja [vs "30 pills on 2/2/2011"])],
         jo [("@id", js med1), ("@type", ja [js spMed]), (spHasFul, ja [r fill1]),
             (spLabel, ja [vs "Lisinopril"])]]) = true := by decide +kernel

/-! ## #t0013, #t0019 top-level re-embedding -/

/-- #t0013 "Replace existing embed": empty frame, referenced-only nodes at top level. -/
theorem t0013 : checkFrame opts false
    (ja [jo [("@id", js "http://example.org/looker"),
          ("http://example.org/canSee", ja [r "http://example.org/forgotten", r "http://example.org/spotted"])],
         jo [("@id", js "http://example.org/spotted")]])
    (ja [jo []])
    (ja [jo [("@id", js "http://example.org/forgotten")],
         jo [("@id", js "http://example.org/looker"),
          ("http://example.org/canSee", ja [r "http://example.org/forgotten", r "http://example.org/spotted"])],
         jo [("@id", js "http://example.org/spotted")]]) = true := by decide +kernel

def n1 : String := "http://example.org/terms#node1"
def n2 : String := "http://example.org/terms#node2"
def tNode : String := "http://example.org/terms#Node"
def pSees : String := "http://example.org/terms#sees"
def pColor : String := "http://example.org/terms#color"

/-- #t0019 "Resources can be re-embedded again in each top-level frame match" (the record of
embedded nodes is reset per top-level match, Observation O9). -/
theorem t0019 : checkFrame opts false
    (ja [jo [("@id", js n1), ("@type", ja [js tNode]), (pSees, ja [r n2]), (pColor, ja [vs "blue"])],
         jo [("@id", js n2), ("@type", ja [js tNode]), (pSees, ja [r n1]), (pColor, ja [vs "red"])]])
    (ja [jo [("@type", ja [js tNode])]])
    (ja [jo [("@id", js n1), ("@type", ja [js tNode]), (pColor, ja [vs "blue"]),
          (pSees, ja [jo [("@id", js n2), ("@type", ja [js tNode]), (pSees, ja [r n1]),
            (pColor, ja [vs "red"])]])],
         jo [("@id", js n2), ("@type", ja [js tNode]), (pColor, ja [vs "red"]),
          (pSees, ja [jo [("@id", js n1), ("@type", ja [js tNode]), (pSees, ja [r n2]),
            (pColor, ja [vs "blue"])]])]]) = true := by decide +kernel

/-! ## Matching tests (`ex:` = http://example.org/) -/

def s1 : String := "http://example.org/Sub1"
def s2 : String := "http://example.org/Sub2"
def s3 : String := "http://example.org/Sub3"
def ty1 : String := "http://example.org/Type1"
def ty2 : String := "http://example.org/Type2"
def ty3 : String := "http://example.org/Type3"
def pP : String := "http://example.org/p"
def pQ : String := "http://example.org/q"
def pR : String := "http://example.org/r"

/-- Three typed subjects (#t0022 two of them, #t0033, #t0052, #t0053). -/
def typed3 : JValue := ja [jo [("@id", js s1), ("@type", ja [js ty1])],
  jo [("@id", js s2), ("@type", ja [js ty2])], jo [("@id", js s3), ("@type", ja [js ty3])]]

/-- #t0022 "Match on @id" (json-ld-1.0). -/
theorem t0022 : checkFrame opts10 false
    (ja [jo [("@id", js s1), ("@type", ja [js ty1])], jo [("@id", js s2), ("@type", ja [js ty2])]])
    (ja [jo [("@id", ja [js s1])]]) (ja [jo [("@id", js s1), ("@type", ja [js ty1])]]) = true := by
  decide +kernel

/-- #t0033 "multiple @id match". -/
theorem t0033 : checkFrame opts false typed3 (ja [jo [("@id", ja [js s1, js s2])]])
    (ja [jo [("@id", js s1), ("@type", ja [js ty1])], jo [("@id", js s2), ("@type", ja [js ty2])]])
    = true := by decide +kernel

/-- #t0052 "@id must not include a blank node identifier" (negative test: invalid frame). -/
theorem t0052 : frameError opts false
    (ja [jo [("@id", js s1), ("@type", ja [js ty1])], jo [("@id", js "_:Sub2"), ("@type", ja [js ty2])],
         jo [("@id", js s3), ("@type", ja [js ty3])]])
    (ja [jo [("@id", ja [js s1, js "_:Sub2"])]]) = some (.framing .invalidFrame) := by decide +kernel

/-- #t0053 "@type must not include a blank node identifier" (negative test: invalid frame). -/
theorem t0053 : frameError opts false typed3 (ja [jo [("@type", ja [js ty1, js "_:Type2"])]]) =
    some (.framing .invalidFrame) := by decide +kernel

/-- #t0023 "No match on []": match none on a present property excludes the node; on an absent
one it matches (O11) and adds a null default. -/
theorem t0023 : checkFrame opts false
    (ja [jo [("@id", js s1), (pQ, ja [vs "bar"])],
         jo [("@id", js s2), (pP, ja [vs "foo"]), (pQ, ja [vs "bar"])]])
    (ja [jo [(pP, ja []), (pQ, wild)]])
    (ja [jo [("@id", js s1), (pP, nullDefault), (pQ, ja [vs "bar"])]]) = true := by decide +kernel

/-- Two subjects with disjoint properties (#t0024). -/
def pq2 : JValue := ja [jo [("@id", js s1), (pP, ja [vs "foo"])], jo [("@id", js s2), (pQ, ja [vs "bar"])]]

/-- #t0024 "match on any common properties if @requireAll: false". -/
theorem t0024 : checkFrame opts false pq2
    (ja [jo [("@requireAll", flagF), (pP, wild), (pQ, wild)]])
    (ja [jo [("@id", js s1), (pP, ja [vs "foo"]), (pQ, nullDefault)],
         jo [("@id", js s2), (pP, nullDefault), (pQ, ja [vs "bar"])]]) = true := by decide +kernel

/-- #t0025 "@requireAll with missing values and @default". -/
theorem t0025 : checkFrame opts false
    (ja [jo [("@id", js s1), (pP, ja [vs "foo"])], jo [("@id", js s2), (pQ, ja [vs "bar"])],
         jo [("@id", js s3), (pP, ja [vs "foo"]), (pQ, ja [vs "bar"])]])
    (ja [jo [("@requireAll", flagT), (pP, ja [jo [("@default", ja [vs "Foo"])]]),
      (pQ, ja [jo [("@default", ja [vs "Bar"])]])]])
    (ja [jo [("@id", js s1), (pP, ja [vs "foo"]), (pQ, ja [vs "Bar"])],
         jo [("@id", js s2), (pP, ja [vs "Foo"]), (pQ, ja [vs "bar"])],
         jo [("@id", js s3), (pP, ja [vs "foo"]), (pQ, ja [vs "bar"])]]) = true := by decide +kernel

def obj1 : String := "http://example.org/Obj1"
def pProp1 : String := "http://example.org/prop1"
def pProp2 : String := "http://example.org/prop2"
/-- frame/0026-in.jsonld, expanded. -/
def t26in : JValue := ja [jo [("@id", js s1), ("@type", ja [js ty1]),
  (pProp1, ja [vs "Property 1"]), (pProp2, ja [r obj1])]]

/-- #t0026 "explicitly excludes unframed properties (@explicit: true)". -/
theorem t0026 : checkFrame opts false t26in
    (ja [jo [("@explicit", flagT), ("@type", ja [js ty1])]])
    (ja [jo [("@id", js s1), ("@type", ja [js ty1])]]) = true := by decide +kernel

/-- #t0027 "non-existent framed properties create null property". -/
theorem t0027 : checkFrame opts false t26in
    (ja [jo [("@type", ja [js ty1]), ("http://example.org/null", ja [])]])
    (ja [jo [("@id", js s1), ("@type", ja [js ty1]), (pProp1, ja [vs "Property 1"]),
      (pProp2, ja [r obj1]), ("http://example.org/null", nullDefault)]]) = true := by decide +kernel

/-- #t0028 "embed matched frames with @reverse". -/
theorem t0028 : checkFrame opts false
    (ja [jo [("@id", js s1), ("@type", ja [js ty1])],
         jo [("@id", js s2), ("@type", ja [js ty2]), ("http://example.org/includes", ja [r s1])]])
    (ja [jo [("@type", ja [js ty1]), ("@reverse", jo [("http://example.org/includes", wild)])]])
    (ja [jo [("@id", js s1), ("@type", ja [js ty1]),
      ("@reverse", jo [("http://example.org/includes", ja [jo [("@id", js s2), ("@type", ja [js ty2]),
        ("http://example.org/includes", ja [r s1])]])])]]) = true := by decide +kernel

/-- #t0031 "match none @type match". -/
theorem t0031 : checkFrame opts false
    (ja [jo [("@id", js s1), ("@type", ja [js ty1]), (pP, ja [vs "Foo"])],
         jo [("@id", js s2), (pP, ja [vs "Bar"])]])
    (ja [jo [("@type", ja [])]]) (ja [jo [("@id", js s2), (pP, ja [vs "Bar"])]]) = true := by
  decide +kernel

/-- #t0035 "matches a deep node pattern" (§4.2 step 2.9). -/
theorem t0035 : checkFrame opts false
    (ja [jo [("@id", js s1), ("@type", ja [js ty1]), (pP, ja [jo [("@id", js s2), ("@type", ja [js ty2]),
            (pQ, ja [vs "foo"])]])],
         jo [("@id", js s3), ("@type", ja [js ty1]), (pQ, ja [jo [("@id", js "http://example.org/Sub4"),
            ("@type", ja [js ty2]), (pR, ja [vs "bar"])]])]])
    (ja [jo [(pP, ja [jo [(pQ, wild)]])]])
    (ja [jo [("@id", js s1), ("@type", ja [js ty1]), (pP, ja [jo [("@id", js s2), ("@type", ja [js ty2]),
            (pQ, ja [vs "foo"])]])]]) = true := by decide +kernel

/-! ## Value patterns (#t0036–#t0045) -/

def tq : JValue := jo [("@value", js "Q"), ("@type", js pQ)]
def lr : JValue := vl "R" "r"
/-- The node of #t0036–#t0042. -/
def pqrNode : JValue := jo [("@id", js s1), (pP, ja [vs "P"]), (pQ, ja [tq]), (pR, ja [lr])]

/-- #t0036 "matches exact value pattern". -/
theorem t0036 : checkFrame opts false (ja [pqrNode])
    (ja [jo [("@id", ja [js s1]), (pP, pv "P"),
      (pQ, ja [jo [("@value", ja [js "Q"]), ("@type", ja [js pQ])]]),
      (pR, ja [jo [("@value", ja [js "R"]), ("@language", ja [js "r"])]])]])
    (ja [pqrNode]) = true := by decide +kernel

/-- #t0040 "matches match none @type in value pattern". -/
theorem t0040 : checkFrame opts false (ja [pqrNode])
    (ja [jo [(pP, ja [jo [("@value", wild), ("@type", ja [])]]),
      (pQ, ja [jo [("@value", wild), ("@type", ja [js pQ])]]),
      (pR, ja [jo [("@value", wild), ("@language", ja [js "r"])]])]])
    (ja [pqrNode]) = true := by decide +kernel

/-- #t0042 "matches some @value in value pattern". -/
theorem t0042 : checkFrame opts false (ja [pqrNode])
    (ja [jo [(pP, ja [jo [("@value", ja [js "P", js "Q", js "R"])]]),
      (pQ, ja [jo [("@value", ja [js "P", js "Q", js "R"]), ("@type", ja [js pQ])]]),
      (pR, ja [jo [("@value", ja [js "P", js "Q", js "R"]), ("@language", ja [js "r"])]])]])
    (ja [pqrNode]) = true := by decide +kernel

/-- frame/0045-in.jsonld, expanded (language tags lower-cased). -/
def t45in : JValue := ja [jo [("@id", js s1),
  (pP, ja [vs "P", jo [("@value", js "P"), ("@type", js pP)], vl "P" "p"]),
  (pQ, ja [vs "Q", jo [("@value", js "Q"), ("@type", js pQ)], vl "Q" "q"]),
  (pR, ja [vs "R", jo [("@value", js "R"), ("@type", js pR)], vl "R" "r"])]]
/-- frame/0045-frame.jsonld, expanded. -/
def t45frame : JValue := ja [jo [(pP, ja [jo [("@value", wild)]]),
  (pQ, ja [jo [("@value", wild), ("@type", ja [js pQ])]]),
  (pR, ja [jo [("@value", wild), ("@language", ja [js "R"])]])]]

/-- #t0045 "excludes non-matched values in value pattern": needs both the value filter of step
7.3.3 (O13) and the strict parse of §4.3 (O14). -/
theorem t0045 : checkFrame opts false t45in t45frame (ja [pqrNode]) = true := by decide +kernel

/-- Under the lax parse of §4.3 the typed value `"P"^^ex:p` is not excluded. -/
theorem t0045_lax_reading :
    (match frameResults { valueReading := .lax } testIsIRI opts false t45in t45frame with
     | .ok rs => (JValue.arr rs).sameDoc (ja [pqrNode])
     | .error _ => true) = false := by decide +kernel

/-! ## Named graphs (#t0046, #tp046, #t0047, #t0048; `@vocab` urn:) -/

/-- frame/0046-in.jsonld, expanded. -/
def t46in : JValue := ja [jo [("@id", js "urn:id-1"), ("@type", ja [js "urn:Class"]),
  ("urn:preserve", ja [jo [("@graph", ja [jo [("@id", js "urn:id-2"), ("urn:term", ja [vs "data"])]])]])]]

/-- #t0046 "Merge graphs if no outer @graph is used" (json-ld-1.0: no pruning). -/
theorem t0046 : checkFrame opts10 false t46in (ja [jo [("@type", ja [js "urn:Class"])]])
    (ja [jo [("@id", js "urn:id-1"), ("@type", ja [js "urn:Class"]),
      ("urn:preserve", ja [r "_:b0"])]]) = true := by decide +kernel

/-- #tp046 "Merge graphs if no outer @graph is used (prune bnodes)" (§5.1 step 17). -/
theorem tp046 : checkFrame opts false t46in (ja [jo [("@type", ja [js "urn:Class"])]])
    (ja [jo [("@id", js "urn:id-1"), ("@type", ja [js "urn:Class"]),
      ("urn:preserve", ja [jo []])]]) = true := by decide +kernel

/-- #t0047 "Frame default graph if outer @graph is used" (frameDefault, §5.1 step 13). -/
theorem t0047 : checkFrame opts true
    (ja [jo [("@id", js "urn:id-1"), ("@type", ja [js "urn:Class"]),
      ("urn:preserve", ja [jo [("@id", js "urn:gr-1"),
        ("@graph", ja [jo [("@id", js "urn:id-2"), ("urn:term", ja [vs "data"])]])]])]])
    (ja [jo [("@type", ja [js "urn:Class"]), ("@graph", ja [])]])
    (ja [jo [("@id", js "urn:id-1"), ("@type", ja [js "urn:Class"]),
      ("urn:preserve", ja [jo [("@id", js "urn:gr-1"),
        ("@graph", ja [jo [("@id", js "urn:id-2"), ("urn:term", ja [vs "data"])]])]])]]) = true := by
  decide +kernel

/-- #t0048 "Merge one graph and preserve another". -/
theorem t0048 : checkFrame opts false
    (ja [jo [("@id", js "urn:id-1"), ("@type", ja [js "urn:Class"]),
      ("urn:merge", ja [jo [("@id", js "urn:id-2"),
        ("@graph", ja [jo [("@id", js "urn:id-2"), ("urn:term", ja [vs "foo"])]])]]),
      ("urn:preserve", ja [jo [("@id", js "urn:graph-1"),
        ("@graph", ja [jo [("@id", js "urn:id-3"), ("urn:term", ja [vs "bar"])]])]])]])
    (ja [jo [("@type", ja [js "urn:Class"]), ("urn:preserve", ja [jo [("@graph", ja [])]])]])
    (ja [jo [("@id", js "urn:id-1"), ("@type", ja [js "urn:Class"]),
      ("urn:merge", ja [jo [("@id", js "urn:id-2"), ("urn:term", ja [vs "foo"])]]),
      ("urn:preserve", ja [jo [("@id", js "urn:graph-1"),
        ("@graph", ja [jo [("@id", js "urn:id-3"), ("urn:term", ja [vs "bar"])]])]])]]) = true := by
  decide +kernel

/-! ## Lists, defaults, circular references, @included, @requireAll -/

/-- #t0055 "Framing list with mixed values" (§4.1.2 step 7.3.1). -/
theorem t0055 : checkFrame opts false
    (ja [jo [("@id", js s1), ("@type", ja [js ty1]), ("http://example.org/mixedlist",
      ja [jo [("@list", ja [jo [("@id", js s2), ("@type", ja [js ty2])], vs "literal1"])]])]])
    (ja [jo [("http://example.org/mixedlist", wild)]])
    (ja [jo [("@id", js s1), ("@type", ja [js ty1]), ("http://example.org/mixedlist",
      ja [jo [("@list", ja [jo [("@id", js s2), ("@type", ja [js ty2])], vs "literal1"])]])]]) = true := by
  decide +kernel

/-- #t0059 "@embed: @last replaces previous embed values with node reference" (json-ld-1.0).
The suite expects the 1.0 `@last` behaviour; the Recommendation knows only @always, @once and
@never ("Any other value for @embed is invalid", §1.5), so the translation reports an invalid
@embed value (Observation O4). -/
theorem t0059_rec_text : frameError opts10 false
    (ja [jo [("@id", js "http://example/outer"), ("@type", ja [js "http://www.example.com/#Thing"]),
      ("http://www.example.com/#embed1", ja [jo [("@id", js "http://example/embedded"),
        ("http://www.example.com/#name", ja [vs "Embedded"])]]),
      ("http://www.example.com/#embed2", ja [jo [("@id", js "http://example/embedded"),
        ("http://www.example.com/#name", ja [vs "Embedded"])]])]])
    (ja [jo [("@type", ja [js "http://www.example.com/#Thing"]), ("@embed", ja [vs "@last"])]]) =
    some (.framing .invalidEmbedValue) := by decide +kernel

/-- #t0063 "Using @null in @default" (before compaction the defaults are the expanded `@null`
values; compaction and step 20 turn them into null and []). -/
theorem t0063 : checkFrame opts false
    (ja [jo [("@id", js e1), ("@type", ja [js "http://example.org/vocab#Example"]),
      ("http://example.org/vocab#p1", ja [vs "non-default"])]])
    (ja [jo [("@type", ja [js "http://example.org/vocab#Example"]),
      ("http://example.org/vocab#p1", pv "non-default"),
      ("http://example.org/vocab#p2", ja [jo [("@default", ja [vs "@null"])]]),
      ("http://example.org/vocab#p3", ja [jo [("@default", ja [vs "@null"])]])]])
    (ja [jo [("@id", js e1), ("@type", ja [js "http://example.org/vocab#Example"]),
      ("http://example.org/vocab#p1", ja [vs "non-default"]),
      ("http://example.org/vocab#p2", ja [vs "@null"]),
      ("http://example.org/vocab#p3", ja [vs "@null"])]]) = true := by decide +kernel

/-- #t0064 "Using @default in @type" (O18). -/
theorem t0064 : checkFrame opts false
    (ja [jo [("@id", js s1), ("http://example.org/foo", ja [vs "bar"])]])
    (ja [jo [("@type", ja [jo [("@default", js "http://example.org/Foo")]]),
      ("http://example.org/foo", pv "bar")]])
    (ja [jo [("@id", js s1), ("@type", ja [js "http://example.org/Foo"]),
      ("http://example.org/foo", ja [vs "bar"])]]) = true := by decide +kernel

def gTopic : String := "http://example.org/vocab#topic"
/-- #tg003 "Embed with direct circular reference" (@always, step 4.3). -/
theorem tg003 : checkFrame opts false
    (ja [t1lib (r tbook),
         jo [("@id", js tbook), ("@type", ja [js vBook]), (dcContributor, ja [vs "Writer"]),
           (dcTitle, ja [vs "My Book about a library"]), (vContains, ja [r tchap]), (gTopic, ja [r tlib])],
         t1chap])
    (ja [jo [("@type", ja [js vLibrary]), ("@embed", ja [vs "@always"]),
      (vContains, ja [jo [("@type", ja [js vBook]), ("@embed", ja [vs "@always"]),
        (vContains, ja [jo [("@type", ja [js vChapter]), ("@embed", ja [vs "@always"])]]),
        (gTopic, ja [jo [("@type", ja [js vLibrary]), ("@embed", ja [vs "@always"])]])]])]])
    (ja [t1lib (jo [("@id", js tbook), ("@type", ja [js vBook]), (dcContributor, ja [vs "Writer"]),
           (dcTitle, ja [vs "My Book about a library"]), (vContains, ja [t1chap]),
           (gTopic, ja [r tlib])])]) = true := by decide +kernel

/-- frame/in01-in.jsonld (already expanded). -/
def tin01in : JValue := ja [
  jo [("http://example.org/prop", ja [vs "value"]), ("http://example.org/foo", ja [vs "bar"])],
  jo [("http://example.org/prop", ja [vs "value2"]), ("http://example.org/foo", ja [vs "bar"])]]
/-- frame/in01-frame.jsonld, expanded. -/
def tin01frame : JValue := ja [jo [("@requireAll", flagT), ("http://example.org/foo", pv "bar"),
  ("http://example.org/prop", pv "value"),
  ("@included", ja [jo [("@requireAll", flagT), ("http://example.org/foo", pv "bar"),
    ("http://example.org/prop", pv "value2")]])]]
/-- Expected output of #tin01 before compaction (blank node identifiers pruned). -/
def tin01out : JValue := ja [jo [("http://example.org/foo", ja [vs "bar"]),
  ("http://example.org/prop", ja [vs "value"]),
  ("@included", ja [jo [("http://example.org/foo", ja [vs "bar"]),
    ("http://example.org/prop", ja [vs "value2"])]])]]

/-- #tin01 "Basic Included array" (§4.1.2 step 6 with the `@included` sub-frame, O16). -/
theorem tin01 : checkFrame opts false tin01in tin01frame tin01out = true := by decide +kernel

/-- With the literal step 6 (frame itself as frame) nothing is included. -/
theorem tin01_literal_reading :
    (match frameResults { includedSubframe := false } testIsIRI opts false tin01in tin01frame with
     | .ok rs => (JValue.arr rs).sameDoc tin01out
     | .error _ => true) = false := by decide +kernel

/-- #tra01 "@requireAll only matches if @type and other properties are present". -/
theorem tra01 : checkFrame opts false
    (ja [jo [("@id", js s1), ("@type", ja [js "http://example.org/Type"]), (pP, ja [vs "foo"])],
         jo [("@id", js s2), ("@type", ja [js "http://example.org/Type"])],
         jo [("@id", js s3), (pP, ja [vs "foo"])]])
    (ja [jo [("@requireAll", flagT), ("@type", ja [js "http://example.org/Type"]), (pP, wild)]])
    (ja [jo [("@id", js s1), ("@type", ja [js "http://example.org/Type"]), (pP, ja [vs "foo"])]]) =
    true := by decide +kernel

/-- #tra02 "@requireAll only matches if @id and @type match". -/
theorem tra02 : checkFrame opts false
    (ja [jo [("@id", js s1), ("@type", ja [js "http://example.org/Type"]), (pP, ja [vs "foo"])],
         jo [("@id", js s2), ("@type", ja [js "http://example.org/OtherType"])],
         jo [("@id", js s3), ("@type", ja [js "http://example.org/Type"]), (pP, ja [vs "foo"])]])
    (ja [jo [("@requireAll", flagT), ("@id", ja [js s1, js s2]),
      ("@type", ja [js "http://example.org/Type"])]])
    (ja [jo [("@id", js s1), ("@type", ja [js "http://example.org/Type"]), (pP, ja [vs "foo"])]]) =
    true := by decide +kernel

def sp1 : String := "https://w3c.github.io/json-ld-framing/tests/frame/1"
def sp2 : String := "https://w3c.github.io/json-ld-framing/tests/frame/2"
/-- #tra03 "@requireAll with type and properties" (relative `@id`s resolved against the test's
document URL by expansion). -/
theorem tra03 : checkFrame opts false
    (ja [jo [("@id", js sp1), ("@type", ja [js "https://schema.org/Person"]),
          ("https://schema.org/name", ja [vs "John Doe"]), ("https://schema.org/givenName", ja [vs "John"]),
          ("https://schema.org/familyName", ja [vs "Doe"])],
         jo [("@id", js sp2), ("@type", ja [js "https://schema.org/Person"]),
          ("https://schema.org/name", ja [vs "Jane Doe"]), ("https://schema.org/givenName", ja [vs "Jane"])]])
    (ja [jo [("@type", ja [js "https://schema.org/Person"]), ("@requireAll", flagT),
      ("https://schema.org/givenName", pv "John"), ("https://schema.org/familyName", pv "Doe")]])
    (ja [jo [("@id", js sp1), ("@type", ja [js "https://schema.org/Person"]),
          ("https://schema.org/name", ja [vs "John Doe"]), ("https://schema.org/givenName", ja [vs "John"]),
          ("https://schema.org/familyName", ja [vs "Doe"])]]) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdFraming.TestSuite
