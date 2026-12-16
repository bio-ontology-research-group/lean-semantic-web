import Owl2Verify.SemWeb.Full.Hdt.Operations

/-!
  Owl2Verify.SemWeb.Full.Hdt.Examples

  The worked examples of the HDT Member Submission (30 March 2011), checked against the
  translation. Examples 1, 2, 4, 5 and 6 are images in the document; the values used here are
  read off those images (Example 1: the graph; Examples 2 and 4: dictionary and the three triple
  codifications; Examples 5 and 6: the compact and bitmap transformations) and, for Example 6,
  from the sentences of 3.4.3 that spell the sequences out. Example 3 is text.

  The document has no test suite.
-/

namespace Owl2Verify.SemWeb.Full.Hdt.Examples

open Owl2Verify.SemWeb.Full.Hdt

/-! ## Example 1: the DBpedia graph -/

def page1 : Term := .iri "http://dbpedia.org/resource/page1"
def page2 : Term := .iri "http://dbpedia.org/resource/page2"
def page3 : Term := .iri "http://dbpedia.org/resource/page3"
def page4 : Term := .iri "http://dbpedia.org/resource/page4"
def example1 : Term := .iri "http://example.org/example1"
def label1 : Term := .literal "Label1" (.lang "en")
def label2 : Term := .literal "Label2" (.lang "en")
def label3 : Term := .literal "Label3" (.lang "en")
def reference : Term := .iri "http://dbpedia.org/property/reference"
def rdfsLabel : Term := .iri "http://www.w3.org/2000/01/rdf-schema#label"
def broader : Term := .iri "http://www.w3.org/2004/02/skos/core#broader"
def subject : Term := .iri "http://www.w3.org/2004/02/skos/core#subject"

/-- Example 1 (image): seven triples. Listed in the order of the plain triples of Example 4. -/
def ex1 : Graph :=
  [⟨page2, rdfsLabel, label3⟩, ⟨page2, broader, page3⟩, ⟨page1, reference, example1⟩,
   ⟨page1, rdfsLabel, label1⟩, ⟨page1, rdfsLabel, label2⟩, ⟨page1, subject, page2⟩,
   ⟨page4, broader, page3⟩]

/-! ## Examples 2, 3, 4: the default dictionary -/

/-- Examples 2 and 4 (images): the dictionary, subsets S-O, S, O, P in this order. -/
def ex2Layout : Layout :=
  { so := [page2], s := [page1, page4], o := [page3, example1, label1, label2, label3],
    p := [reference, rdfsLabel, broader, subject] }

/-- 3.3.2: the layout of Example 2 is one of the admissible mappings of Example 1. -/
theorem ex2_layout_wf : ex2Layout.check ex1 = true := by decide +kernel

/-- 3.3.2: the ID ranges: SO in [1, |SOG|] = [1,1], S in [|SOG|+1, |SG|] = [2,3], O in
[|SOG|+1, |OG|] = [2,6], P in [1, |PG|] = [1,4]. -/
theorem ex2_ranges :
    ex2Layout.subjectId page2 = some 1 ∧ ex2Layout.subjectId page1 = some 2 ∧
    ex2Layout.subjectId page4 = some 3 ∧ ex2Layout.objectId page2 = some 1 ∧
    ex2Layout.objectId page3 = some 2 ∧ ex2Layout.objectId label3 = some 6 ∧
    ex2Layout.predicateId subject = some 4 ∧
    ex2Layout.nSubjects = (subjectsOf ex1).length ∧
    ex2Layout.nObjects = (objectsOf ex1).length ∧
    ex2Layout.nPredicates = (predicatesOf ex1).length := by decide +kernel

/-- The inverse mappings agree. -/
theorem ex2_inverse :
    ex2Layout.subjectTerm 3 = some page4 ∧ ex2Layout.objectTerm 6 = some label3 ∧
    ex2Layout.objectTerm 1 = some page2 ∧ ex2Layout.predicateTerm 2 = some rdfsLabel ∧
    ex2Layout.subjectTerm 4 = none ∧ ex2Layout.subjectTerm 0 = none := by decide +kernel

/-- The separator `\2`. -/
def sep2 : Char := Char.ofNat 2

/-- Pieces joined by the separator. -/
def entries (l : List String) : List Char := l.flatMap (fun e => e.toList ++ [sep2])

/-- Example 3, transcribed with the blanks around the separators removed: it lists "Label1"@en
and "Label2"@en but not "Label3"@en. -/
def ex3Text : List Char :=
  entries ["<http://dbpedia.org/resource/page2>"] ++ [sep2] ++
  entries ["<http://dbpedia.org/resource/page1>", "<http://dbpedia.org/resource/page4>"] ++ [sep2] ++
  entries ["<http://dbpedia.org/resource/page3>", "<http://example.org/example1>",
           "\"Label1\"@en", "\"Label2\"@en"] ++ [sep2] ++
  entries ["<http://dbpedia.org/property/reference>",
           "<http://www.w3.org/2000/01/rdf-schema#label>",
           "<http://www.w3.org/2004/02/skos/core#broader>",
           "<http://www.w3.org/2004/02/skos/core#subject>"] ++ [sep2]

/-- Example 3 with the missing "Label3"@en restored (the image of Example 2 lists it as
object 6). -/
def ex3TextFixed : List Char :=
  entries ["<http://dbpedia.org/resource/page2>"] ++ [sep2] ++
  entries ["<http://dbpedia.org/resource/page1>", "<http://dbpedia.org/resource/page4>"] ++ [sep2] ++
  entries ["<http://dbpedia.org/resource/page3>", "<http://example.org/example1>",
           "\"Label1\"@en", "\"Label2\"@en", "\"Label3\"@en"] ++ [sep2] ++
  entries ["<http://dbpedia.org/property/reference>",
           "<http://www.w3.org/2000/01/rdf-schema#label>",
           "<http://www.w3.org/2004/02/skos/core#broader>",
           "<http://www.w3.org/2004/02/skos/core#subject>"] ++ [sep2]

/-- 3.3.2: the physical dictionary of Example 2 is Example 3 with "Label3"@en restored ... -/
theorem ex3_serialise : ex2Layout.serialise sep2 = ex3TextFixed := by decide +kernel

/-- ... and not Example 3 as printed (Observation: Example 3 drops "Label3"@en). -/
theorem ex3_as_printed_differs : ex2Layout.serialise sep2 ≠ ex3Text := by decide +kernel

/-- IRI operations for the examples: every IRI is taken as absolute. -/
def absOps : IriOps := { isAbsolute := fun _ => true, resolve := fun _ s => s }

/-- 3.3.2: reading the physical dictionary back gives the layout. -/
theorem ex3_parse : parseDictionary absOps {} ex3TextFixed = some ex2Layout := by decide +kernel

/-- Reading Example 3 as printed gives a dictionary with five objects, so object ID 6 of the
triples (Example 4) has no term. -/
theorem ex3_printed_parse :
    ((parseDictionary absOps {} ex3Text).map (·.nObjects)) = some 5 := by decide +kernel

/-! ## Example 4: the three triple codifications -/

/-- Example 4 (image), Plain Triples. -/
def ex4Plain : List IdTriple :=
  [⟨1, 2, 6⟩, ⟨1, 3, 2⟩, ⟨2, 1, 3⟩, ⟨2, 2, 4⟩, ⟨2, 2, 5⟩, ⟨2, 4, 1⟩, ⟨3, 3, 2⟩]

/-- 3.4: the ID replacement of Example 1 with the dictionary of Example 2 is Example 4's plain
triples. -/
theorem ex4_ids : toIdTriples ex2Layout ex1 = some ex4Plain := by decide +kernel

/-- 3.4.1: with 32-bit IDs (the default) the plain triples are read back. -/
theorem ex4_plain_roundtrip_32 :
    decodePlain (32, 32, 32) (encodePlain (32, 32, 32) ex4Plain) = some ex4Plain :=
  decodePlain_encodePlain _ _ (by decide) (by decide)

/-- 3.4.1: with `logBits` for all three roles: 2 bits for 3 subjects, 3 for 4 predicates, 3 for
6 objects; 8 bits per triple. -/
theorem ex4_plain_logbits :
    (PlainConfig.ofOptions [("$$IDCodificationBits", "logBits")]).widths 3 4 6 = (2, 3, 3) ∧
    (encodePlain (2, 3, 3) ex4Plain).length = 56 ∧
    decodePlain (2, 3, 3) (encodePlain (2, 3, 3) ex4Plain) = some ex4Plain := by decide +kernel

/-! ## Example 5: compact triples -/

/-- Example 5 (image), middle box: "1 2 6; 3 2 . 2 1 3; 2 4 5; 4 1 . 3 3 2 ." -/
theorem ex5_adjacency :
    adjacencyLists .SPO 3 ex4Plain =
      [(1, [(2, [6]), (3, [2])]), (2, [(1, [3]), (2, [4, 5]), (4, [1])]), (3, [(3, [2])])] := by
  decide

/-- Example 5 (image) and 3.4.3 text: "Predicates={2,3,0,1,2,4,0,3,0}" and
"Objects= {6,0,2,0,3,0,4,5,0,1,0,2.0}" (the last separator printed as `2.0`). -/
theorem ex5_streams :
    encodeCompact .SPO 3 ex4Plain =
      ([2, 3, 0, 1, 2, 4, 0, 3, 0], [6, 0, 2, 0, 3, 0, 4, 5, 0, 1, 0, 2, 0]) := by decide

theorem ex5_wf : compactWF 3 [2, 3, 0, 1, 2, 4, 0, 3, 0]
    [6, 0, 2, 0, 3, 0, 4, 5, 0, 1, 0, 2, 0] = true := by decide

theorem ex5_decode :
    decodeCompact .SPO [2, 3, 0, 1, 2, 4, 0, 3, 0] [6, 0, 2, 0, 3, 0, 4, 5, 0, 1, 0, 2, 0] =
      some ex4Plain := by decide

/-! ## Example 6: bitmap triples -/

def bt : List Bool → Bits := id

/-- 3.4.3: "Sp={2,3,1,2,4,3} and the bitsequence Bp={001000101} ... So={6,2,3,4,5,1,2} and
Bo={0101010010101}". -/
def ex6 : BitmapTriples :=
  { sp := [2, 3, 1, 2, 4, 3],
    bp := [false, false, true, false, false, false, true, false, true],
    so := [6, 2, 3, 4, 5, 1, 2],
    bo := [false, true, false, true, false, true, false, false, true, false, true, false,
           true] }

theorem ex6_bitmap : encodeBitmap .SPO 3 ex4Plain = ex6 := by decide

theorem ex6_from_streams :
    toBitmap [2, 3, 0, 1, 2, 4, 0, 3, 0] = (ex6.sp, ex6.bp) ∧
    toBitmap [6, 0, 2, 0, 3, 0, 4, 5, 0, 1, 0, 2, 0] = (ex6.so, ex6.bo) := by decide

/-- 3.4.3: "the second 1-bit in Bp marks the end of the predicate adjacency list for the
second subject (P2) ... a sequence of three 0-bit ... Thus, P2={1,2,4}." -/
theorem ex6_P2 : bitmapList ex6.sp ex6.bp 2 = [1, 2, 4] := by decide

/-- 3.4.3: "the fourth 1-bit in Bo refers the end of the object adjacency list for the fourth
predicate in Sp which is related to the second subject ... this adjacency list stores all
objects o in triples (2,2,o) ∈ G." -/
theorem ex6_O4 :
    bitmapList ex6.so ex6.bo 4 = [4, 5] ∧ ex6.sp[3]? = some 2 ∧
    (ex4Plain.filter (fun t => t.s = 2 ∧ t.p = 2)).map (·.o) = [4, 5] := by decide

theorem ex6_decode : decodeBitmap .SPO ex6 = some ex4Plain := by decide

/-! ## Full encoder / decoder on Example 1 -/

/-- Figure 2: encoding Example 1 with the default codifications (dictionaryPlain, Bitmap
Triples) and decoding it again gives the graph back. -/
theorem ex1_roundtrip_bitmap :
    ((hdtEncode .bitmap {} .SPO sep2 ex2Layout ex1).bind
      (hdtDecode absOps {} {} .SPO)) = some ex1 := by decide +kernel

theorem ex1_roundtrip_compact :
    ((hdtEncode .compact {} .SPO sep2 ex2Layout ex1).bind
      (hdtDecode absOps {} {} .SPO)) = some ex1 := by decide +kernel

theorem ex1_encoded_bitmap :
    hdtEncode .bitmap {} .SPO sep2 ex2Layout ex1 = some ⟨ex3TextFixed, .bitmap ex6⟩ := by
  decide +kernel

/-! ## Section 6: rank, select and Algorithm 1 on Example 6 -/

theorem ex6_rank_select :
    select true ex6.bp 1 = 3 ∧ select true ex6.bp 2 = 7 ∧ select true ex6.bp 3 = 9 ∧
    rank false ex6.bp 5 = 4 ∧ rank true ex6.bp 9 = 3 ∧ select false ex6.bo 4 = 7 := by decide

/-- Algorithm 1 as printed, on the triple (2,2,4) of Example 6: lines 1-3 give begin = 5,
end = 6, sizePs = 1, whereas P2 = {1,2,4} has three predicates; the run fails at the binary
search for p = 2. -/
theorem algorithm1_literal_size :
    select true ex6.bp (2 - 1) + 2 = 5 ∧ select true ex6.bp 2 - 1 = 6 ∧
    (select true ex6.bp 2 - 1) - (select true ex6.bp (2 - 1) + 2) = 1 ∧
    checkFindLiteral ex6 2 2 4 = none := by decide

/-- Algorithm 1 as printed finds none of the seven triples of Example 1 (Observation). -/
theorem algorithm1_literal_misses_all :
    ex4Plain.all (fun t => match checkFindLiteral ex6 t.s t.p t.o with
      | some r => !r.found
      | none => true) = true := by decide

/-- Algorithm 1 with the arithmetic of its explanation, on (2,2,4): pseq = 4 ("the fourth
predicate"), Osp = {4,5}, and o = 4 is found at position 1. -/
theorem algorithm1_fixed_example :
    checkFind ex6 2 2 4 = some ⟨4, [4, 5], some 1⟩ := by decide

/-- "This operation does not just find the required triple (s,p,o), but also the triples
(s,p,z) ∈ G": the corrected Check&Find agrees with membership for every ID triple in range. -/
theorem algorithm1_fixed_complete :
    ((List.range 3).all fun s => (List.range 4).all fun p => (List.range 6).all fun o =>
      (match checkFind ex6 (s + 1) (p + 1) (o + 1) with
       | some r => r.found
       | none => false) == ex4Plain.contains ⟨s + 1, p + 1, o + 1⟩) = true := by
  decide +kernel

/-- 6: other stream orders: the structure built in each of the six orders answers membership
of every triple of Example 1 and rejects some non-members. -/
theorem algorithm1_orders :
    [StreamsOrder.SPO, .SOP, .PSO, .POS, .OPS, .OSP].all (fun ord =>
      let b := encodeBitmap ord (ord.nFirst 3 4 6) ex4Plain
      ex4Plain.all (askHdtOrd ord b) &&
      !(askHdtOrd ord b ⟨1, 1, 1⟩) && !(askHdtOrd ord b ⟨3, 2, 2⟩) &&
      !(askHdtOrd ord b ⟨2, 2, 6⟩)) = true := by decide +kernel

theorem orders_roundtrip :
    [StreamsOrder.SPO, .SOP, .PSO, .POS, .OPS, .OSP].all (fun ord =>
      ((decodeBitmap ord (encodeBitmap ord (ord.nFirst 3 4 6) ex4Plain)).map
        (fun l => l.all ex4Plain.contains && ex4Plain.all l.contains)) == some true) = true := by
  decide +kernel

/-! ## Section 7: ASK and CONSTRUCT -/

/-- 7: ASK answered with Algorithm 1 agrees with the meaning of the three patterns. -/
theorem ask_agrees :
    ((List.range 4).all fun s => (List.range 5).all fun p => (List.range 7).all fun o =>
      askHdt ex6 (.spo s p o) == askSpec ex4Plain (.spo s p o) &&
      askHdt ex6 (.spVar s p) == askSpec ex4Plain (.spVar s p) &&
      askHdt ex6 (.sVarVar s) == askSpec ex4Plain (.sVarVar s)) = true := by
  decide +kernel

/-- 7: CONSTRUCT answered with Algorithm 1 agrees with the meaning. -/
theorem construct_agrees :
    ((List.range 4).all fun s => (List.range 5).all fun p =>
      constructHdt ex6 (.spVar s p) == constructSpec ex4Plain (.spVar s p) &&
      constructHdt ex6 (.sVarVar s) == constructSpec ex4Plain (.sVarVar s) &&
      constructHdt ex6 (.spo s p 4) == constructSpec ex4Plain (.spo s p 4)) = true := by
  decide +kernel

/-! ## Section 3.2: control information -/

/-- A Dictionary control information with options. -/
def ciDict : ControlInfo :=
  { version := 1, component := .dictionary, subpart := false,
    options := some [("codification", dictionaryPlain), ("$dictionarySeparator", "\\2")] }

theorem ciDict_roundtrip : ControlInfo.parse ciDict.toBits = some (ciDict, []) := by
  decide +kernel

/-- Without options: 32 bits of cookie, `0000` (version 1), `01` (Dictionary), `0`, `0`:
40 bits, and no `$END`. -/
def ciPlain : ControlInfo :=
  { version := 1, component := .triples, subpart := true, options := none }

theorem ciPlain_bits :
    ciPlain.toBits = cookieBits ++ [false, false, false, false, true, false, true, false] ∧
    ciPlain.toBits.length = 40 ∧
    ControlInfo.parse (ciPlain.toBits ++ [true, true]) = some (ciPlain, [true, true]) ∧
    isHdtStream ciPlain.toBits = true := by decide +kernel

/-- Version 10 needs two nibbles. -/
theorem ci_version10 :
    ControlInfo.parse ({ ciPlain with version := 10 }.toBits) =
      some ({ ciPlain with version := 10 }, []) := by decide +kernel

/-- A stream that does not begin with `$HDT` is refused. -/
theorem not_hdt : ControlInfo.parse (charsToBits ['$', 'R', 'D', 'F']) = none := by decide

theorem ciDict_wf : ciDict.WF (fun _ => true) := by
  refine ⟨by decide, by decide, ?_⟩
  intro os h
  simp only [ciDict, Option.some.injEq] at h
  subst h
  refine ⟨?_, ?_⟩
  · intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> decide
  · intro o ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr (Or.inr ⟨.dictionary, by decide, by decide⟩)

/-- 3.2.4 naming rules. -/
theorem naming_examples :
    validUserName .dictionary "$dictionarySeparator" = true ∧
    validUserName .dictionary "$$dictionarySeparator" = false ∧
    validUserName .triples "$$streamsOrder" = true ∧
    validUserName .triples "$streamsOrder" = false ∧
    validUserName .both "$$$x1" = true ∧
    validUserName .both "$$$" = false ∧
    validUserName .reserved "$a" = false := by decide

/-- 3.4.1 / 3.4.2 / 3.4.3: all Triples property names of the document follow the rule. -/
theorem triples_property_names :
    ["$$IDCodificationBits", "$$subjectCodificationBits", "$$predicateCodificationBits",
     "$$objectCodificationBits", "$$triplesSequence", "$$streamsOrder", "$$streamFunction",
     "$$bitmapFunction"].all (validUserName .triples) = true := by decide

/-- 3.2.4 default tables. -/
theorem defaults :
    effectiveCodification .dictionary none none none = some "http://purl.org/HDT/hdt#dictionaryPlain" ∧
    effectiveCodification .triples none none none = some "http://purl.org/HDT/hdt#triplesBitmap" ∧
    effectiveFormat .both none none none = some "multipart/mixed" ∧
    effectiveCodification .triples (some [("codification", "")]) none none =
      some "http://purl.org/HDT/hdt#triplesBitmap" ∧
    effectiveCodification .triples (some [("codification", triplesPlain)])
      (some [("codification", triplesCompact)]) none = some triplesPlain ∧
    hdtURI = "http://purl.org/HDT/hdt#hdt" := by decide

/-! ## Section 3.3.1: dictionary encoding -/

theorem entry_examples :
    parseEntry absOps {} "_:b19".toList = some (.blank "b19", false) ∧
    parseEntry absOps {} "a".toList = some (.iri rdfType, false) ∧
    parseEntry absOps {} "<=".toList = some (.iri logImplies, true) ∧
    parseEntry absOps {} "=>".toList = some (.iri logImplies, false) ∧
    parseEntry absOps {} "=".toList = some (.iri owlSameAs, false) ∧
    parseEntry absOps {} "42".toList = some (.literal "42" (.datatype xsdInteger), false) ∧
    parseEntry absOps {} "-4.5".toList = some (.literal "-4.5" (.datatype xsdDecimal), false) ∧
    parseEntry absOps {} "1.0e3".toList = some (.literal "1.0e3" (.datatype xsdDouble), false) ∧
    parseEntry absOps {} "true".toList = some (.literal "true" (.datatype xsdBoolean), false) ∧
    parseEntry absOps {} "\"Label1\"@en".toList = some (label1, false) ∧
    parseEntry absOps {} "< http://dbpedia.org/resource/page1 >".toList = some (page1, false)
    := by decide +kernel

/-- Prefixes from the user defined meta-data, and a relative URI against the base. -/
theorem prefix_example :
    let cfg := DictConfig.ofOptions [("$dictionaryPrefixLabel_1", "dbr"),
      ("$dictionaryPrefixURI_1", "http://dbpedia.org/resource/"),
      ("$dictionaryPrefixBaseURI", "http://dbpedia.org/resource/")]
    let ops : IriOps := { isAbsolute := fun s => s.startsWith "http:",
                          resolve := fun b s => b ++ s }
    parseEntry ops cfg "dbr:page1".toList = some (page1, false) ∧
    parseEntry ops cfg "<page1>".toList = some (page1, false) := by decide +kernel

theorem escape_examples :
    unescape "a\\tb\\\\c\\\"d".toList = some ['a', '\t', 'b', '\\', 'c', '"', 'd'] ∧
    unescape "x\\\ny".toList = some ['x', 'y'] ∧
    unescape "\\u0041".toList = some ['A'] ∧
    unescape "\\U0001F600".toList = some [Char.ofNat 0x1F600] ∧
    unescape "\\U00000041".toList = none ∧
    unescape "\\q".toList = none := by decide +kernel

/-- Long literals: rendered in the `"""` form and read back. -/
theorem long_literal :
    render (.literal "a\nb" .plain) = "\"\"\"a\nb\"\"\"".toList ∧
    parseEntry absOps {} "\"\"\"a\nb\"\"\"".toList = some (.literal "a\nb" .plain, false) := by
  decide +kernel

/-- Chunks are put back in `$dictionarySequence` order. -/
theorem chunks_example :
    reassembleChunks [([("$dictionarySequence", "2")], ['c', 'd']),
                      ([("$dictionarySequence", "1")], ['a', 'b'])] = some ['a', 'b', 'c', 'd'] := by
  decide

/-- 7: on Example 1's triples, in each of the six orders, every pattern of the answered shapes
agrees with the meaning of the pattern (`askHdtGen` = ASK, `constructHdtGen` = the matching
triples), and the other shapes are not answered. -/
theorem patterns_all_orders :
    [StreamsOrder.SPO, .SOP, .PSO, .POS, .OPS, .OSP].all (fun ord =>
      let b := encodeBitmap ord (ord.nFirst 3 4 6) ex4Plain
      let opt (n : Nat) : List (Option Nat) := none :: (List.range n).map (fun i => some (i + 1))
      (opt 3).all fun s => (opt 4).all fun p => (opt 6).all fun o =>
        let q : TPattern := ⟨s, p, o⟩
        match q.perm ord with
        | (some _, _, _) => (match q.perm ord with
            | (some _, none, some _) => askHdtGen ord b q == none
            | _ => askHdtGen ord b q == some (ex4Plain.any q.matches) &&
                   ((constructHdtGen ord b q).map (fun l => l.all q.matches && (ex4Plain.filter q.matches).all l.contains)
                     == some true))
        | _ => askHdtGen ord b q == none) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Hdt.Examples
