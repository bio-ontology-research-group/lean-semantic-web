import Owl2Verify.SemWeb.Full.JsonLdFraming.TestSuite

/-!
  Owl2Verify.SemWeb.Full.JsonLdFraming.Completion

  Part 8 of the Lean translation of JSON-LD 1.1 Framing: checks added in the completion pass
  (December 2026).

  * list patterns (§4.2, Observation O12, switch `Readings.listPatterns`): official tests
    #t0056, #t0057, #t0058, #t0067, and the literal reading failing #t0056;
  * a further sample of the official test suite: #t0034, #t0037, #t0041, #t0044, #t0060,
    #t0065, #t0066, #tg004;
  * the reading switches added after the second review (`idMatchNoneMatches`, O10 / NJLDF-10);
    the circular-reference reading of O1 (NJLDF-1) on a self-loop;
  * §5.1 steps 19–22 wired end to end with stand-in processors (`frameApiJson`).

  Same method as `Examples` and `TestSuite`: expanded input and frame transcribed by hand from
  the test files (`tests/frame/<id>-{in,frame,out}.jsonld`), expected output = the test's
  `-out` file before compaction, compared as JSON documents, `ordered := true`.  Relative IRIs
  of the tests are resolved against the test file's URL
  (https://w3c.github.io/json-ld-framing/tests/frame/), as expansion does.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdFraming.Completion

open Owl2Verify.SemWeb.Full.JsonLdFraming
open Owl2Verify.SemWeb.Full.JsonLdFraming.Examples
open Owl2Verify.SemWeb.Full.JsonLdFraming.TestSuite

/-! ## List patterns (#t0056, #t0057, #t0058, #t0067; `ex:` = http://example.org/) -/

def lV : String := "http://example.org/list-v"
def lL : String := "http://example.org/list-l"
def lT : String := "http://example.org/list-t"
def lI : String := "http://example.org/list-i"
/-- `"@id": "I"` resolved against the test document URL. -/
def iI : String := "https://w3c.github.io/json-ld-framing/tests/frame/I"
def exTT : String := "http://example.org/T"
def ext : String := "http://example.org/t"

/-- Expanded list items of the tests. -/
def itV : JValue := vs "V"
def itL : JValue := vl "L" "l"
def itT : JValue := jo [("@value", js "T"), ("@type", js ext)]
def itI : JValue := jo [("@id", js iI), ("@type", ja [js exTT])]
/-- A list object as a property value. -/
def lst (xs : List JValue) : JValue := ja [jo [("@list", ja xs)]]

/-- frame/0056-frame.jsonld = 0057-frame = 0058-frame, expanded. -/
def listFrame : JValue := ja [jo [("@requireAll", flagF),
  (lV, ja [jo [("@list", ja [vs "V"])]]),
  (lL, ja [jo [("@list", ja [vl "L" "l"])]]),
  (lT, ja [jo [("@list", ja [jo [("@value", js "T"), ("@type", js ext)]])]]),
  (lI, ja [jo [("@list", ja [jo [("@id", ja [js iI]), ("@type", ja [js exTT])]])]])]]

/-- An output node of the list tests: the one list property, nulls for the other three. -/
def listOut (p : String) (v : JValue) : JValue :=
  jo ([lV, lL, lT, lI].map (fun q => (q, if q == p then v else nullDefault)))

/-- frame/0056-in.jsonld, expanded. -/
def t56in : JValue := ja [jo [(lV, lst [itV])], jo [(lL, lst [itL])], jo [(lT, lst [itT])],
  jo [(lI, lst [itI])]]
def t56out : JValue := ja [listOut lV (lst [itV]), listOut lL (lst [itL]), listOut lT (lst [itT]),
  listOut lI (lst [itI])]

/-- #t0056 "Frame matching on matching value in list" (list patterns, O12). -/
theorem t0056 : checkFrame opts false t56in listFrame t56out = true := by decide +kernel

/-- With the literal §4.2 (no rule for list patterns) #t0056 frames nothing. -/
theorem t0056_literal_reading :
    (match frameResults { listPatterns := false } testIsIRI opts false t56in listFrame with
     | .ok rs => (JValue.arr rs).sameDoc t56out
     | .error _ => true) = false := by decide +kernel

/-- #t0057 "Frame matching on any matching value in list": a list matches if any item matches;
list items are framed with the list's sub-frame (step 7.3.1.1), so the node `I` that does not
match the value pattern of `list-t` is left out, values are copied unfiltered (7.3.1.2). -/
theorem t0057 : checkFrame opts false
    (ja [jo [(lV, lst [itV, itL])], jo [(lL, lst [itL, itT])], jo [(lT, lst [itT, itI])],
         jo [(lI, lst [itV, itI])]])
    listFrame
    (ja [listOut lV (lst [itV, itL]), listOut lL (lst [itL, itT]), listOut lT (lst [itT]),
         listOut lI (lst [itV, itI])]) = true := by decide +kernel

/-- #t0058 "Frame matching with no matching value in list": nothing matches. -/
theorem t0058 : checkFrame opts false
    (ja [jo [(lV, lst [itL, itT, itI])], jo [(lL, lst [itV, itT, itI])], jo [(lT, lst [itL, itI])],
         jo [(lI, lst [itV, itL, itT])]])
    listFrame (ja []) = true := by decide +kernel

/-- IRIs of #t0065–#t0067 (`@vocab` https://schema.org/, `@id`s relative to the test URL). -/
def sJohn : String := "https://w3c.github.io/json-ld-framing/tests/frame/JOHN"
def sJane : String := "https://w3c.github.io/json-ld-framing/tests/frame/JANE"
def sAlice : String := "https://w3c.github.io/json-ld-framing/tests/frame/ALICE"
def oJohn : String := "https://schema.org/JOHN"
def oJane : String := "https://schema.org/JANE"
def sPerson : String := "https://schema.org/Person"
def sGiven : String := "https://schema.org/givenName"
def sFollows : String := "https://schema.org/follows"

/-- A person node of #t0065–#t0067. -/
def person (id name : String) (more : JObj) : JValue :=
  jo ([("@id", js id), ("@type", ja [js sPerson]), (sGiven, ja [vs name])] ++ more)

/-- #t0067 "Match on list value": a list pattern whose element is a node pattern. -/
theorem t0067 : checkFrame opts false
    (ja [person sJohn "John" [(sFollows, lst [r oJane])],
         person sJane "Jane" [(sFollows, lst [r oJohn])],
         person sAlice "Alice" [(sFollows, lst [r oJohn, r oJane])]])
    (ja [jo [(sFollows, ja [jo [("@list", ja [jo [("@id", ja [js oJane])]])]])]])
    (ja [person sAlice "Alice" [(sFollows, lst [r oJane])],
         person sJohn "John" [(sFollows, lst [r oJane])]]) = true := by decide +kernel

/-! ## Further test-suite sample -/

/-- #t0065 "Match on value". -/
theorem t0065 : checkFrame opts false
    (ja [person sJohn "John" [], person sJane "Jane" []])
    (ja [jo [(sGiven, ja [vs "John"])]])
    (ja [person sJohn "John" []]) = true := by decide +kernel

/-- #t0066 "Match on value reference" (node pattern with `@id`, §4.2 step 2.9). -/
theorem t0066 : checkFrame opts false
    (ja [person sJohn "John" [(sFollows, ja [r oJane])], person sJane "Jane" [(sFollows, ja [r oJohn])]])
    (ja [jo [(sFollows, ja [jo [("@id", ja [js oJane])]])]])
    (ja [person sJohn "John" [(sFollows, ja [r oJane])]]) = true := by decide +kernel

/-- #t0034 "wildcard and match none". -/
theorem t0034 : checkFrame opts false
    (ja [jo [("@id", js s1), (pQ, ja [vs "bar"])],
         jo [("@id", js s2), (pP, ja [vs "foo"]), (pQ, ja [vs "bar"])]])
    (ja [jo [(pP, ja []), (pQ, ja [jo []])]])
    (ja [jo [("@id", js s1), (pP, nullDefault), (pQ, ja [vs "bar"])]]) = true := by decide +kernel

/-- #t0037 "matches wildcard @value in value pattern". -/
theorem t0037 : checkFrame opts false (ja [pqrNode])
    (ja [jo [(pP, ja [jo [("@value", wild)]]),
      (pQ, ja [jo [("@value", wild), ("@type", js pQ)]]),
      (pR, ja [jo [("@value", wild), ("@language", js "r")]])]])
    (ja [pqrNode]) = true := by decide +kernel

/-- #t0041 "matches match none @language in value pattern". -/
theorem t0041 : checkFrame opts false (ja [pqrNode])
    (ja [jo [(pP, ja [jo [("@value", wild), ("@language", ja [])]]),
      (pQ, ja [jo [("@value", wild), ("@type", js pQ)]]),
      (pR, ja [jo [("@value", wild), ("@language", js "r")]])]])
    (ja [pqrNode]) = true := by decide +kernel

/-- #t0044 "matches some @language in value pattern". -/
theorem t0044 : checkFrame opts false (ja [jo [("@id", js s1), (pR, ja [lr])]])
    (ja [jo [(pR, ja [jo [("@value", js "R"), ("@language", ja [js "p", js "q", js "r"])]])]])
    (ja [jo [("@id", js s1), (pR, ja [lr])]]) = true := by decide +kernel

/-- #t0060 "@embed: @once only embeds first value with node reference" (ordered). -/
theorem t0060 : checkFrame opts false
    (ja [jo [("@id", js "http://example/outer"), ("@type", ja [js wThing]),
      ("http://www.example.com/#embed1", ja [jo [("@id", js "http://example/embedded"),
        ("http://www.example.com/#name", ja [vs "Embedded"])]]),
      ("http://www.example.com/#embed2", ja [jo [("@id", js "http://example/embedded"),
        ("http://www.example.com/#name", ja [vs "Embedded"])]])]])
    (ja [jo [("@type", ja [js wThing]), ("@embed", ja [vs "@once"])]])
    (ja [jo [("@id", js "http://example/outer"), ("@type", ja [js wThing]),
      ("http://www.example.com/#embed1", ja [jo [("@id", js "http://example/embedded"),
        ("http://www.example.com/#name", ja [vs "Embedded"])]]),
      ("http://www.example.com/#embed2", ja [r "http://example/embedded"])]]) = true := by
  decide +kernel

/-- #tg004 "Embed with indirect circular reference" (@always, step 4.3). -/
theorem tg004 : checkFrame opts false
    (ja [t1lib (r tbook),
         jo [("@id", js tbook), ("@type", ja [js vBook]), (dcContributor, ja [vs "Writer"]),
           (dcTitle, ja [vs "My Book about a library"]), (vContains, ja [r tchap])],
         jo [("@id", js tchap), ("@type", ja [js vChapter]), (dcDescription, ja [vs "Fun"]),
           (dcTitle, ja [vs "Chapter One"]), (gTopic, ja [r tlib])]])
    (ja [jo [("@type", ja [js vLibrary]), ("@embed", ja [vs "@always"]),
      (vContains, ja [jo [("@type", ja [js vBook]), ("@embed", ja [vs "@always"]),
        (vContains, ja [jo [("@type", ja [js vChapter]), ("@embed", ja [vs "@always"]),
          (gTopic, ja [jo [("@type", ja [js vLibrary]), ("@embed", ja [vs "@always"])]])]])]])]])
    (ja [t1lib (jo [("@id", js tbook), ("@type", ja [js vBook]), (dcContributor, ja [vs "Writer"]),
           (dcTitle, ja [vs "My Book about a library"]),
           (vContains, ja [jo [("@id", js tchap), ("@type", ja [js vChapter]),
             (dcDescription, ja [vs "Fun"]), (dcTitle, ja [vs "Chapter One"]),
             (gTopic, ja [r tlib])]])])]) = true := by decide +kernel

/-! ## Readings recorded after the second review -/

/-- §4.2 step 2.1.2 vs its Note (O10, NJLDF-10): with the Note (default) `"@id": []` frames
nothing; with the step as written (switch `idMatchNoneMatches`, the behaviour of jsonld.js,
PyLD and Ruby) it frames every node. -/
theorem idMatchNone_readings :
    (checkFrame opts false typed3 (ja [jo [("@id", ja [])]]) (ja []),
     match frameResults { idMatchNoneMatches := true } testIsIRI opts false typed3
       (ja [jo [("@id", ja [])]]) with
     | .ok rs => (JValue.arr rs).sameDoc typed3
     | .error _ => false) = (true, true) := by decide +kernel

/-- §4.1.2 step 4.3 "circular reference" under the subject-stack reading (O1, NJLDF-1): a node
that refers to itself, framed with `@embed: @always`, gets a node reference at once, because the
top-level match is on the stack (the behaviour of jsonld.js and Titanium; PyLD and Ruby embed
one more level).  A statement of the modelling choice, not a check against the suite. -/
theorem selfLoop_always_reference : checkFrame opts false
    (ja [jo [("@id", js "http://ex/a"), ("http://ex/p", ja [r "http://ex/a"])]])
    (ja [jo [("@embed", ja [vs "@always"])]])
    (ja [jo [("@id", js "http://ex/a"), ("http://ex/p", ja [r "http://ex/a"])]]) = true := by
  decide +kernel

/-! ## §5.1 steps 19–22 end to end -/

/-- Stand-in processors for the delegated JSON-LD 1.1 API algorithms: documents are already
expanded (expand is the identity), contexts are trivial, compaction is the identity,
`expandsToGraph` recognises only the keyword itself.  Used only to exercise the wiring of
§5.1 steps 8–22. -/
def standIn : Processors Unit Unit :=
  { loadDocument := fun _ _ => .error (.api "loading document failed")
    expand := fun d _ _ => pure d
    emptyContext := ()
    processContext := fun _ _ _ => pure ()
    setBase := fun _ _ => ()
    inverseContext := fun _ => ()
    expandsToGraph := fun _ k => k == "@graph"
    compact := fun _ _ v _ _ => pure v
    compactIri := fun _ _ s => s }

/-- §5.1 with the stand-in processors: one matching node, empty frame.  Step 19.2 wraps the
result array in `@graph`, 19.3 adds the (empty) context, step 21 keeps the `@graph` array
(omitGraph true in json-ld-1.1), step 22 serialises. -/
theorem frameApiJson_wiring :
    (match frameApiJson standIn {} testIsIRI
        (.json (ja [jo [("@id", js "http://ex/a"), ("http://ex/p", ja [vs "x"])]]))
        (.json (jo [])) { ordered := true } with
     | .ok s => s == "{\"@graph\":[{\"@id\":\"http://ex/a\",\"http://ex/p\":[{\"@value\":\"x\"}]}],\"@context\":{}}"
     | .error _ => false) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdFraming.Completion
