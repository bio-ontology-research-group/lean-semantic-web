import Owl2Verify.SemWeb.Full.Powder.Processor

/-!
# POWDER Description Resources: the document's examples, conformance and `describe(u)`

Expected values come from DR (the numbered examples and the processor responses of section 3)
and, for the content of a description, from FORMAL 5.
-/

namespace Owl2Verify.SemWeb.Full.Powder.ExamplesDR

open Owl2Verify.SemWeb.Full.Powder

def exV (s : String) : String := "http://example.org/vocab#" ++ s
def me : String := "http://authority.example.org/company.rdf#me"
def ipp : String := "http://processor.example/ipp"

/-- Lexicographic order on strings (for ISO dateTime values of equal shape). -/
def lexLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLt as bs else a < b

/-- Simple datatype and IRI tests for the examples. -/
def docParams : DocParams where
  isDateTime s := s.toList.length == 19 && s.toList[10]? == some 'T'
  isIri s := isInfixB "://".toList s.toList || "urn:".toList.isPrefixOf s.toList
  isClassOrProperty _ := false

/-- A processor with the simple parameters, the lenient engine and a fixed resolver. -/
def proc (resolve : String → Option (Doc × DescriptorSet)) (db : Bool) : ProcParams where
  cp := asciiParams
  eng := lenientEngine
  resolve := resolve
  ipp := ipp
  withDescribedby := db

def noResolve : String → Option (Doc × DescriptorSet) := fun _ => none

/-! ## Example 2-1 and the processor response of section 3 -/

def ex21 : Doc where
  attributions := [[.issuedby me, .issued "2007-12-14T00:00:00"]]
  items := [.dr {
    irisets := [[.list .include .hosts "example.com"]]
    descriptorsets := [{ items := [.prop (exV "color") (.plain "red" none),
      .prop (exV "shape") (.plain "square" none),
      .displaytext "Everything on example.com is red and square" none,
      .displayicon "http://authority.example.org/icon.png"] }] }]

def ex21Iri : String := "http://www.example.com/example2-1.xml"

/-- DR 2.9: Example 2-1 is a conformant POWDER document. -/
theorem example21_conformant : docViolations docParams ex21 = [] := by decide +kernel

/-- DR 3 / FORMAL 5: describe('http://www.example.com/') returns the property values and, by
FORMAL 5, the annotations of the descriptor set (`wdrs:text`, `wdrs:logo`), plus the optional
`wdrs:describedby` triple. -/
theorem example21_describe :
    describe (proc noResolve true) [(ex21Iri, ex21)] "http://www.example.com/" none ==
      ⟨[("http://www.example.com/", exV "color", .plain "red" none),
        ("http://www.example.com/", exV "shape", .plain "square" none),
        ("http://www.example.com/", wdrs "text", .plain "Everything on example.com is red and square" none),
        ("http://www.example.com/", wdrs "logo", .res "http://authority.example.org/icon.png"),
        ("http://www.example.com/", wdrs "describedby", .res ex21Iri)], []⟩ := by
  decide +kernel

/-- DR Example 3-1 shows only colour, shape and `describedby`: it omits the annotation triples
FORMAL 5 requires. -/
theorem example31_omits_annotations :
    ((describe (proc noResolve true) [(ex21Iri, ex21)] "http://www.example.com/" none).triples ==
      [("http://www.example.com/", exV "color", .plain "red" none),
       ("http://www.example.com/", exV "shape", .plain "square" none),
       ("http://www.example.com/", wdrs "describedby", .res ex21Iri)]) = false := by
  decide +kernel

/-- DR 3 Example 3-2: the 'not known' answer. -/
theorem example32_notknown :
    describe (proc noResolve true) [(ex21Iri, ex21)] "http://www.example.net/" none ==
      ⟨[("http://www.example.net/", wdrs "notknownto", .res ipp)], []⟩ := by
  decide +kernel

/-- A simple URL-encoder for the characters of the examples (XForms urlencoded is a
parameter). -/
def urlEnc (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == ':' then "%3A" else if c == '/' then "%2F" else if c == '#' then "%23"
    else if c == '&' then "%26" else if c == '?' then "%3F" else String.ofList [c])

/-- DR 3: "ipp?u=http%3A%2F%2Fwww.example.com%2F" and the request with `d`. -/
theorem request_iris :
    (requestIri urlEnc "ipp" "http://www.example.com/" none,
     requestIri urlEnc "ipp" "http://www.example.com/" (some "http://www.example.com/powder.xml#red")) =
    ("ipp?u=http%3A%2F%2Fwww.example.com%2F",
     "ipp?u=http%3A%2F%2Fwww.example.com%2F&d=http%3A%2F%2Fwww.example.com%2Fpowder.xml%23red") := by
  decide +kernel

/-! ## Examples 2-2 (additive DRs) and 2-6 (ordered list) -/

def ex22 : Doc where
  attributions := [[.issuedby me]]
  items := [
    .dr ⟨[[.list .include .hosts "example.com"]], [{ items := [.prop (exV "color") (.plain "red" none)] }], []⟩,
    .dr ⟨[[.list .include .hosts "example.com", .list .include .pathstartswith "/foo"]],
      [{ items := [.prop (exV "finish") (.res (exV "shiny"))] }], []⟩]

/-- DR 2.1 "IRIs on example.com where the path starts with /foo can be dereferenced to
resources that are BOTH red AND shiny". -/
theorem example22_additive :
    (describe (proc noResolve false) [("d", ex22)] "http://www.example.com/foo/a" none).triples ==
      [("http://www.example.com/foo/a", exV "color", .plain "red" none),
       ("http://www.example.com/foo/a", exV "finish", .res (exV "shiny"))] := by
  decide +kernel

def ex26 : Doc where
  attributions := [[.issuedby me, .issued "2007-12-14T00:00:00", .abouthosts "example.com"]]
  items := [.ol [
    ⟨[[.list .include .hosts "example.com", .list .include .pathstartswith "/foo"]],
      [{ items := [.prop (exV "color") (.plain "blue" none)] }], []⟩,
    ⟨[[.list .include .hosts "example.com"]], [{ items := [.prop (exV "color") (.plain "red" none)] }], []⟩]]

/-- DR 2.3: "The first DR in the list in example 2-6 covers resources on example.com with a path
starting with /foo and describes them as being blue. Any resource available from example.com
that does not have a path starting with /foo is described as being red"; other hosts are
filtered out by abouthosts. -/
theorem example26_first_match :
    ((["http://www.example.com/foo/a", "http://www.example.com/bar", "http://www.example.org/foo"].map fun u =>
       (describe (proc noResolve false) [("d", ex26)] u none).triples.map (·.2.2)) =
     [[.plain "blue" none], [.plain "red" none], [.res ipp]]) := by
  decide +kernel

/-- DR 2.3 / FORMAL 3.1: through POWDER-BASE the ordered list keeps its first-match answers. -/
theorem example26_base_same :
    ((["http://www.example.com/foo/a", "http://www.example.com/bar"].map fun u =>
       (describe (proc noResolve false) [("d", toBase asciiParams ex26)] u none).triples.map (·.2.2)) =
     [[.plain "blue" none], [.plain "red" none]]) := by
  decide +kernel

/-! ## Example 2-9: direct description by reference, abouthosts -/

def ex29 : Doc where
  attributions := [[.issuedby me, .abouthosts "example.org example.com"]]
  items := [.descriptorset { xmlId := some "red", items := [.prop (exV "color") (.plain "red" none)] },
            .descriptorset { xmlId := some "blue", items := [.prop (exV "color") (.plain "blue" none)] }]

def ex29Iri : String := "http://www.example.org/powder.xml"

/-- DR 2.5: the link `/powder.xml#red` from `http://www.example.org/page.html` gives "red"; the
same link from a page on another host gives nothing but the error (abouthosts: "the processor
MUST NOT apply the data in the document to that resource"); without `d` direct descriptions do
not apply (FORMAL 4.4). -/
theorem example29 :
    (describe (proc noResolve false) [(ex29Iri, ex29)] "http://www.example.org/page.html" (some (ex29Iri ++ "#red")) ==
       ⟨[("http://www.example.org/page.html", exV "color", .plain "red" none)], []⟩,
     describe (proc noResolve false) [(ex29Iri, ex29)] "http://www.other.net/page.html" (some (ex29Iri ++ "#red")) ==
       ⟨[], [(ex29Iri, 101)]⟩,
     describe (proc noResolve false) [(ex29Iri, ex29)] "http://www.example.org/page.html" none ==
       ⟨[("http://www.example.org/page.html", wdrs "notknownto", .res ipp)], []⟩) = (true, true, true) := by
  decide +kernel

/-! ## Example 2-10: descriptor sets in another document -/

def powder1 : Doc where
  attributions := [[.issuedby "http://education.example.org/company.rdf#me",
    .abouthosts "books.example.com archive.example.net"]]
  items := [.descriptorset { xmlId := some "ks1", items := [
      .displaytext "This material is suitable for UK National Curriculum Key Stage 1" none,
      .displayicon "http://education.example.org/ks1.png"] },
    .descriptorset { xmlId := some "ks2", items := [
      .displaytext "This material is suitable for UK National Curriculum Key Stage 2" none,
      .displayicon "http://education.example.org/ks2.png"] }]

def resolve1 (s : String) : Option (Doc × DescriptorSet) :=
  if s == "http://education.example.org/powder1.xml#ks1" then
    (powder1.topDescriptorSets.find? (·.xmlId == some "ks1")).map (powder1, ·)
  else if s == "http://education.example.org/powder1.xml#ks2" then
    (powder1.topDescriptorSets.find? (·.xmlId == some "ks2")).map (powder1, ·)
  else none

def powder2 : Doc where
  attributions := [[.issuedby "http://books.example.com/company.rdf#me", .issued "2008-03-03T00:00:00"]]
  items := [
    .dr ⟨[[.list .include .hosts "books.example.com", .list .include .pathstartswith "/robin/"]],
      [{ src := some "http://education.example.org/powder1.xml#ks1" }], []⟩,
    .dr ⟨[[.list .include .hosts "books.example.com", .list .include .pathstartswith "/starling/"]],
      [{ src := some "http://education.example.org/powder1.xml#ks2" }], []⟩]

/-- A third-party document that reuses ks1 for a host outside powder1's abouthosts. -/
def powder3 : Doc where
  attributions := [[.issuedby "http://shop.example.org/me"]]
  items := [.dr ⟨[[.list .include .hosts "shop.example.org"]],
    [{ src := some "http://education.example.org/powder1.xml#ks1" }], []⟩]

/-- DR 2.6 "Given powder2.xml, a POWDER Processor SHOULD use the descriptor sets defined in
powder1.xml"; "MUST take full account of the abouthosts element in powder1.xml" — error 101
(DR 3.1) when the referring DR's resource lies outside it. -/
theorem example210 :
    (describe (proc resolve1 false) [("p2", powder2)] "http://books.example.com/robin/b1" none ==
       ⟨[("http://books.example.com/robin/b1", wdrs "text",
           .plain "This material is suitable for UK National Curriculum Key Stage 1" none),
         ("http://books.example.com/robin/b1", wdrs "logo", .res "http://education.example.org/ks1.png")], []⟩,
     describe (proc resolve1 false) [("p3", powder3)] "http://shop.example.org/x" none ==
       ⟨[], [("p3", 101)]⟩,
     describe (proc noResolve false) [("p2", powder2)] "http://books.example.com/robin/b1" none ==
       ⟨[], [("p2", 100)]⟩) = (true, true, true) := by
  decide +kernel

/-! ## Example 2-14: include / node, tag sets -/

def ex214 : Doc where
  attributions := [[.issuedby me, .issued "2007-12-14T00:00:00"]]
  items := [
    .ol [⟨[[.list .include .hosts "movie.example.com", .list .include .pathstartswith "/after9pm"]],
           [{ includeRef := some "adult" }, { includeRef := some "trustmark" }], []⟩,
         ⟨[[.list .include .hosts "movie.example.com"]],
           [{ includeRef := some "allages" }, { includeRef := some "trustmark" }], []⟩],
    .descriptorset { node := some "adult", items := [.prop (exV "agemin") (.plain "18" none),
      .displaytext "Adults Only" none, .displayicon "http://authority.example.org/adult.png"] },
    .descriptorset { node := some "allages", items := [.prop (exV "agemin") (.plain "0" none),
      .displaytext "All Ages" none, .displayicon "http://authority.example.org/all.png"] },
    .descriptorset { node := some "trustmark", items := [.typeof "http://trust.example.org/vocab#trustedsite"] },
    .dr ⟨[[.list .include .hosts "movie.example.com", .list .include .pathstartswith "/latest"]], [],
      [⟨[.tag "New Releases", .tag "What's Hot", .seealso "http://cinema.example.com/nowplaying/"]⟩]⟩]

/-- Example 2-14 is conformant (the `include` attributes name `node` descriptor sets). -/
theorem example214_conformant : docViolations docParams ex214 = [] := by decide +kernel

/-- Example 2-14: `/after9pm` is adult and trusted; `/latest` is all-ages, trusted and tagged. -/
theorem example214_describe :
    ((describe (proc noResolve false) [("d", ex214)] "http://movie.example.com/after9pm/x" none).triples.map (·.2),
     (describe (proc noResolve false) [("d", ex214)] "http://movie.example.com/latest/y" none).triples.map (·.2)) ==
    ([(exV "agemin", .plain "18" none), (wdrs "text", .plain "Adults Only" none),
      (wdrs "logo", .res "http://authority.example.org/adult.png"),
      (rdfType, .res "http://trust.example.org/vocab#trustedsite")],
     [(exV "agemin", .plain "0" none), (wdrs "text", .plain "All Ages" none),
      (wdrs "logo", .res "http://authority.example.org/all.png"),
      (rdfType, .res "http://trust.example.org/vocab#trustedsite"),
      (wdrs "tag", .plain "New Releases" none), (wdrs "tag", .plain "What's Hot" none),
      (rdfsSeeAlso, .res "http://cinema.example.com/nowplaying/")]) := by
  decide +kernel

/-! ## Example 5-1: a certificate; temporal validity -/

def ex51 : Doc where
  attributions := [[.issuedby me, .issued "2007-12-14T00:00:00", .validfrom "2008-01-01T00:00:00",
    .validuntil "2008-12-31T23:59:59"]]
  items := [.dr ⟨[[.list .include .resources "http://www.example.com/powder.xml"]],
    [{ items := [.sha1sum "j6lwx3rvEPO0vKtMup4NbeVu8nk=", .certified "true",
      .displaytext "authority.example.org certifies that claims made by example.com are true. Valid throughout 2008." none,
      .displayicon "http://authority.example.org/icon.png"] }], []⟩]

theorem example51 :
    (docViolations docParams ex51,
     (describe (proc noResolve false) [("c", ex51)] "http://www.example.com/powder.xml" none).triples.take 2) ==
    ([], [("http://www.example.com/powder.xml", wdrs "sha1sum", .plain "j6lwx3rvEPO0vKtMup4NbeVu8nk=" none),
          ("http://www.example.com/powder.xml", wdrs "certified", .plain "true" none)]) := by
  decide +kernel

/-- Example 5-2: the resources constraint gives exactly the printed expression. -/
theorem example52_regex :
    irisetToBase asciiParams [.list .include .resources "http://www.example.com/powder.xml"] =
      [.regex .include "^(http\\:\\/\\/www\\.example\\.com\\/powder\\.xml)$"] := by
  decide +kernel

/-- DR 5.2 temporal validity: valid in mid-2008, not before 2008 or after it. -/
theorem example51_temporal :
    (["2008-06-01T00:00:00", "2007-12-31T00:00:00", "2009-01-01T00:00:00"].map fun t =>
      temporallyValid (fun a b => lexLt a.toList b.toList) t ex51) = [true, false, false] := by
  decide +kernel

/-! ## Conformance violations -/

def noAttr : Doc := ⟨[[]], [], []⟩
def tagInDs : Doc := ⟨[[.issuedby me]], [], [.dr ⟨[], [{ items := [.tag "x"] }], []⟩]⟩
def blankSha : Doc := ⟨[[.issuedby me]], [],
  [.dr ⟨[[.list .include .hosts "a"]], [{ items := [.prop (exV "p") (.blank "b"), .sha1sum "a", .sha1sum "b"] }], []⟩]⟩
def emptyOl : Doc := ⟨[[.issuedby me]], [], [.ol []]⟩

/-- DR 2.1 "Exactly one issuedby element MUST be included"; "A DR MUST contain ... iriset";
"MUST NOT ... tag" in a descriptor set (2.7); blank nodes not allowed (2.8.2 / 2.9); sha1sum at
most once (5.2); an `ol` needs DRs. -/
theorem violations :
    (docViolations docParams noAttr, docViolations docParams tagInDs,
     docViolations docParams blankSha, docViolations docParams emptyOl) ==
    ([.issuedbyCount], [.drWithoutIriset, .tagInDescriptorSet],
     [.blankNode, .sha1sumRepeated], [.olEmpty]) := by
  decide +kernel

/-- POWDER-BASE: the transform of Example 2-6 is a POWDER-BASE document, the original is not. -/
theorem base_form : (ex26.isBase, (toBase asciiParams ex26).isBase) = (false, true) := by decide +kernel

/-! ## Vocabulary, media types, errors -/

theorem media_types :
    (mediaTypePowder.optionalParams, Encoding.powderBase.mediaType.subtypeName,
     Encoding.powderS.mediaType.subtypeName) = (["charset"], "powder+xml", "powder-s+xml") := by
  decide +kernel

theorem error_types :
    (errorTypeOf 101, errorTypeOf 214, errorTypeOf 300) = (some .dataError, some .processingError, none) := by
  decide

/-- DR A.2 lists 21 terms. -/
theorem vocabulary_size : vocabularyA2.length = 21 := by decide

end Owl2Verify.SemWeb.Full.Powder.ExamplesDR
