/-
Microdata to RDF - Second Edition: the document's examples, checked by kernel evaluation. Expected
graphs are transcribed from the Turtle printed in the Note (blank-node labels free, compared up to
renaming). The `<> rdfa:usesVocabulary ...` triples printed in Examples 9 and 13 are left out: no
step of §6 generates them (see the Observations).
-/
import Owl2Verify.SemWeb.Full.HtmlRdfa.Microdata
import Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksHtml

namespace Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksMicrodata

open Owl2Verify.SemWeb.Full.HtmlRdfa Owl2Verify.SemWeb.Full.HtmlRdfa.Microdata
open Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksHtml (el bn ir lit schema)

def wrap (cs : List Node) : Node := el (hs% "html") [] [el (hs% "body") [] cs]

def md (env : Env) (addr : IRI) (cs : List Node) : Graph := toRdf env { root := wrap cs, address := addr }

def dflt : Env := {}
def docA : IRI := hs% "http://example.org/doc"

def hcard : IRI := hs% "http://microformats.org/profile/hcard"
def hc (n : String) : IRI := hcard ++ ['#'] ++ n.toList

/-! ### §3.1 Examples 2-5 (property URI generation) -/

def mdEx2 : List Node := [
  el (hs% "span") [hat% "itemscope" "", (hs% "itemtype", hcard)] [
    el (hs% "span") [hat% "itemprop" "n", hat% "itemscope" ""] [
      el (hs% "span") [hat% "itemprop" "given-name"] [htx% "\n      Princeton\n    "]]]]

/-- "Given the URI prefix http://microformats.org/profile/hcard, this would generate
http://microformats.org/profile/hcard#n and http://microformats.org/profile/hcard#given-name." -/
def chk_md_ex2 : Bool :=
  let ps := nub ((md dflt docA mdEx2).map (·.p))
  ps.length == 3 && [rdfType, hc "n", hc "given-name"].all ps.contains
theorem chk_md_ex2_holds : chk_md_ex2 = true := by decide +kernel

def personName (ty : String) : List Node := [
  el (hs% "div") [hat% "itemscope" "", (hs% "itemtype", ty.toList)] [el (hs% "h2") [hat% "itemprop" "name"] [htx% "Jeni"]]]

/-- Example 3: "this would generate http://schema.org/name. Note that if the itemtype were
http://schema.org/Person/Teacher, this would generate the same property URI." Example 4: "the URI
prefix is constructed by removing the last path segment, leaving the URI http://example.org/. The
resulting property URI would be http://example.org/title." -/
def chk_md_ex3_4 : Bool :=
  (md dflt docA (personName "http://schema.org/Person")).any (fun t => t.p == schema "name") &&
  (md dflt docA (personName "http://schema.org/Person/Teacher")).any (fun t => t.p == schema "name") &&
  (md dflt docA [el (hs% "div") [hat% "itemscope" "", hat% "itemtype" "http://example.org/Book"] [
      el (hs% "h2") [hat% "itemprop" "title"] [htx% "Just a Geek"]]]).any (fun t => t.p == hs% "http://example.org/title")
theorem chk_md_ex3_4_holds : chk_md_ex3_4 = true := by decide +kernel

/-- Example 5: "If the document is located at http://example/author, the name bar generates the
URI http://example/author#bar ... http://example/author#baz." -/
def chk_md_ex5 : Bool :=
  let g := md dflt (hs% "http://example/author") [
    el (hs% "div") [hat% "itemscope" ""] [
      el (hs% "p") [hat% "itemscope" "", hat% "itemprop" "bar"] [el (hs% "span") [hat% "itemprop" "baz"] [htx% "Baz"]]]]
  g.iso [⟨bn "a", hs% "http://example/author#bar", .res (bn "b")⟩,
         ⟨bn "b", hs% "http://example/author#baz", lit (hs% "Baz")⟩]
theorem chk_md_ex5_holds : chk_md_ex5 = true := by decide +kernel

/-! ### §4 Examples 7-9 (vocabulary expansion) -/

def foaf (n : String) : IRI := hs% "http://xmlns.com/foaf/0.1/" ++ n.toList

def mdEx7 : List Node := [
  el (hs% "div") [hat% "itemscope" "", hat% "itemtype" "http://schema.org/Person"] [
    el (hs% "link") [hat% "itemprop" "additionalType", hat% "href" "http://xmlns.com/foaf/0.1/Person"] [],
    el (hs% "a") [hat% "itemprop" "email http://xmlns.com/foaf/0.1/mbox", hat% "href" "mailto:mail@gmail.com"] [htx% "mail@gmail.com"]]]

/-- Example 9 without its `rdfa:usesVocabulary` triple. -/
def mdEx9 : Graph :=
  [⟨bn "p", rdfType, .res (ir (schema "Person"))⟩, ⟨bn "p", rdfType, .res (ir (foaf "Person"))⟩,
   ⟨bn "p", schema "additionalType", .res (ir (foaf "Person"))⟩,
   ⟨bn "p", schema "email", hiri% "mailto:mail@gmail.com"⟩,
   ⟨bn "p", foaf "mbox", hiri% "mailto:mail@gmail.com"⟩]

def chk_md_ex7 : Bool := (md dflt docA mdEx7).iso mdEx9
theorem chk_md_ex7_holds : chk_md_ex7 = true := by decide +kernel

/-! ### Appendix A Examples 10-11 (`itemprop-reverse`) -/

def chk_md_ex10 : Bool :=
  (md dflt docA [
    el (hs% "div") [hat% "itemscope" "", hat% "itemtype" "http://schema.org/Person"] [
      el (hs% "span") [hat% "itemprop" "name"] [htx% "William Shakespeare"],
      el (hs% "link") [hat% "itemprop-reverse" "creator", hat% "href" "http://www.freebase.com/m/0yq9mqd"] []]]).iso
  [⟨ir (hs% "http://www.freebase.com/m/0yq9mqd"), schema "creator", .res (bn "w")⟩,
   ⟨bn "w", rdfType, .res (ir (schema "Person"))⟩,
   ⟨bn "w", schema "name", lit (hs% "William Shakespeare")⟩]
theorem chk_md_ex10_holds : chk_md_ex10 = true := by decide +kernel

/-! ### Appendix C Examples 12-17 -/

def frbr (n : String) : IRI := hs% "http://purl.org/vocab/frbr/core#" ++ n.toList
def dct (n : String) : IRI := hs% "http://purl.org/dc/terms/" ++ n.toList

/-- "Assuming that registry contains a an entry for http://purl.org/vocab/frbr/core#". -/
def frbrEnv : Env := { registry := defaultRegistry ++ [{ uriPrefix := hs% "http://purl.org/vocab/frbr/core#" }] }

def mdEx12 : List Node := [
  el (hs% "dl") [hat% "itemscope" "", hat% "itemtype" "http://purl.org/vocab/frbr/core#Work",
      hat% "itemid" "http://books.example.com/works/45U8QJGZSQKDH8N", hat% "lang" "en"] [
    el (hs% "dt") [] [htx% "Title"],
    el (hs% "dd") [] [el (hs% "cite") [hat% "itemprop" "http://purl.org/dc/terms/title"] [htx% "Just a Geek"]],
    el (hs% "dt") [] [htx% "By"],
    el (hs% "dd") [] [el (hs% "span") [hat% "itemprop" "http://purl.org/dc/terms/creator"] [htx% "Wil Wheaton"]],
    el (hs% "dt") [] [htx% "Format"],
    el (hs% "dd") [hat% "itemprop" "http://purl.org/vocab/frbr/core#realization", hat% "itemscope" "",
        hat% "itemtype" "http://purl.org/vocab/frbr/core#Expression", hat% "itemid" "http://books.example.com/products/9780596007683.BOOK"] [
      el (hs% "link") [hat% "itemprop" "http://purl.org/dc/terms/type", hat% "href" "http://books.example.com/product-types/BOOK"] [],
      htx% "Print"],
    el (hs% "dd") [hat% "itemprop" "http://purl.org/vocab/frbr/core#realization", hat% "itemscope" "",
        hat% "itemtype" "http://purl.org/vocab/frbr/core#Expression", hat% "itemid" "http://books.example.com/products/9780596802189.EBOOK"] [
      el (hs% "link") [hat% "itemprop" "http://purl.org/dc/terms/type", hat% "href" "http://books.example.com/product-types/EBOOK"] [],
      htx% "Ebook"]]]

/-- Example 13 without its `rdfa:usesVocabulary` triple. -/
def mdEx13 : Graph :=
  let w := ir (hs% "http://books.example.com/works/45U8QJGZSQKDH8N")
  let b := ir (hs% "http://books.example.com/products/9780596007683.BOOK")
  let e := ir (hs% "http://books.example.com/products/9780596802189.EBOOK")
  [⟨w, rdfType, .res (ir (frbr "Work"))⟩,
   ⟨w, dct "creator", .lit (.plain (hs% "Wil Wheaton") (some (hs% "en")))⟩,
   ⟨w, dct "title", .lit (.plain (hs% "Just a Geek") (some (hs% "en")))⟩,
   ⟨w, frbr "realization", .res b⟩, ⟨w, frbr "realization", .res e⟩,
   ⟨b, rdfType, .res (ir (frbr "Expression"))⟩,
   ⟨b, dct "type", hiri% "http://books.example.com/product-types/BOOK"⟩,
   ⟨e, rdfType, .res (ir (frbr "Expression"))⟩,
   ⟨e, dct "type", hiri% "http://books.example.com/product-types/EBOOK"⟩]

def chk_md_ex12 : Bool := (md frbrEnv docA mdEx12).iso mdEx13
theorem chk_md_ex12_holds : chk_md_ex12 = true := by decide +kernel

def hcardPerson (name : String) : Node :=
  el (hs% "span") [hat% "itemscope" "", (hs% "itemtype", hcard), hat% "itemref" "home"] [
    el (hs% "span") [hat% "itemprop" "fn"] [
      el (hs% "span") [hat% "itemprop" "n", hat% "itemscope" ""] [
        el (hs% "span") [hat% "itemprop" "given-name"] [.text name.toList]]]]

def mdEx14 : List Node := [
  el (hs% "p") [] [
    htx% "\n Both\n ", hcardPerson "Princeton", htx% "\n and\n ", hcardPerson "Trekkie", htx% "\n live at\n ",
    el (hs% "span") [hat% "id" "home", hat% "itemprop" "adr", hat% "itemscope" ""] [
      htx% "\n   ", el (hs% "span") [hat% "itemprop" "street-address"] [htx% "Avenue Q"], htx% ".\n "]]]

/-- Example 15. -/
def mdEx15 : Graph :=
  [⟨bn "p1", rdfType, .res (ir hcard)⟩, ⟨bn "p1", hc "fn", lit (hs% "Princeton")⟩,
   ⟨bn "p1", hc "n", .res (bn "n1")⟩, ⟨bn "n1", hc "given-name", lit (hs% "Princeton")⟩,
   ⟨bn "p1", hc "adr", .res (bn "a")⟩,
   ⟨bn "p2", rdfType, .res (ir hcard)⟩, ⟨bn "p2", hc "fn", lit (hs% "Trekkie")⟩,
   ⟨bn "p2", hc "n", .res (bn "n2")⟩, ⟨bn "n2", hc "given-name", lit (hs% "Trekkie")⟩,
   ⟨bn "p2", hc "adr", .res (bn "a")⟩,
   ⟨bn "a", hc "street-address", lit (hs% "Avenue Q")⟩]

def chk_md_ex14 : Bool := (md dflt docA mdEx14).iso mdEx15
theorem chk_md_ex14_holds : chk_md_ex14 = true := by decide +kernel

def mo (n : String) : IRI := hs% "http://purl.org/ontology/mo/" ++ n.toList

def track (name artist url : String) : Node :=
  el (hs% "div") [hat% "itemprop" "tracks", hat% "itemscope" "", hat% "itemtype" "http://schema.org/MusicRecording"] [
    el (hs% "link") [hat% "itemprop" "additionalType", hat% "href" "http://purl.org/ontology/mo/MusicalManifestation"] [],
    el (hs% "span") [hat% "itemprop" "name"] [.text name.toList],
    el (hs% "span") [hat% "itemprop" "byArtist"] [.text artist.toList],
    el (hs% "link") [(hs% "href", url.toList), hat% "itemprop" "url"] []]

def mdEx16 : List Node := [
  el (hs% "div") [hat% "itemscope" "", hat% "itemtype" "http://schema.org/MusicPlaylist"] [
    el (hs% "span") [hat% "itemprop" "name"] [htx% "Classic Rock Playlist"],
    el (hs% "meta") [hat% "itemprop" "numTracks", hat% "content" "2"] [],
    el (hs% "p") [] [htx% "Including works by ", el (hs% "span") [hat% "itemprop" "byArtist"] [htx% "Lynard Skynard"],
      htx% " and ", el (hs% "span") [hat% "itemprop" "byArtist"] [htx% "AC/DC"]],
    track "Sweet Home Alabama" "Lynard Skynard" "sweet-home-alabama",
    track "Shook you all Night Long" "AC/DC" "shook-you-all-night-long"]]

def trackG (b name artist url : String) : Graph :=
  [⟨bn b, rdfType, .res (ir (schema "MusicRecording"))⟩, ⟨bn b, rdfType, .res (ir (mo "MusicalManifestation"))⟩,
   ⟨bn b, schema "additionalType", .res (ir (mo "MusicalManifestation"))⟩,
   ⟨bn b, schema "byArtist", lit artist.toList⟩, ⟨bn b, schema "name", lit name.toList⟩,
   ⟨bn b, schema "url", .res (ir (hs% "http://example.org/" ++ url.toList))⟩]

/-- Example 17 (relative IRIs resolved against `http://example.org/doc`). -/
def mdEx17 : Graph :=
  [⟨bn "l", rdfType, .res (ir (schema "MusicPlaylist"))⟩,
   ⟨bn "l", schema "name", lit (hs% "Classic Rock Playlist")⟩,
   ⟨bn "l", schema "byArtist", lit (hs% "Lynard Skynard")⟩, ⟨bn "l", schema "byArtist", lit (hs% "AC/DC")⟩,
   ⟨bn "l", schema "numTracks", lit (hs% "2")⟩,
   ⟨bn "l", schema "tracks", .res (bn "t1")⟩, ⟨bn "l", schema "tracks", .res (bn "t2")⟩] ++
  trackG "t1" "Sweet Home Alabama" "Lynard Skynard" "sweet-home-alabama" ++
  trackG "t2" "Shook you all Night Long" "AC/DC" "shook-you-all-night-long"

def chk_md_ex16 : Bool := (md dflt docA mdEx16).iso mdEx17
theorem chk_md_ex16_holds : chk_md_ex16 = true := by decide +kernel

/-! ### §6.1 property values, §3 registry, §6.3 step 7 -/

def oneProp (e : Node) : Graph :=
  md dflt docA [el (hs% "div") [hat% "itemscope" "", hat% "itemtype" "http://e.org/T"] [e]]

def valueOf (e : Node) : List Term := ((oneProp e).filter (fun t => t.p != rdfType)).map (·.o)

def chk_md_values : Bool :=
  valueOf (el (hs% "data") [hat% "itemprop" "v", hat% "value" "42"] []) == [typedLit (hs% "42") "integer"] &&
  valueOf (el (hs% "meter") [hat% "itemprop" "v", hat% "value" "0.5"] []) == [typedLit (hs% "0.5") "double"] &&
  valueOf (el (hs% "data") [hat% "itemprop" "v", hat% "value" "forty"] []) == [lit (hs% "forty")] &&
  valueOf (el (hs% "time") [hat% "itemprop" "v", hat% "datetime" "2011-11-18"] []) == [typedLit (hs% "2011-11-18") "date"] &&
  valueOf (el (hs% "time") [hat% "itemprop" "v", hat% "datetime" "14:54:39"] []) == [typedLit (hs% "14:54:39") "time"] &&
  valueOf (el (hs% "time") [hat% "itemprop" "v", hat% "datetime" "2011-11-18T14:54:39Z"] []) == [typedLit (hs% "2011-11-18T14:54:39Z") "dateTime"] &&
  valueOf (el (hs% "time") [hat% "itemprop" "v", hat% "datetime" "2011-11"] []) == [typedLit (hs% "2011-11") "gYearMonth"] &&
  valueOf (el (hs% "time") [hat% "itemprop" "v"] [htx% "2011"]) == [typedLit (hs% "2011") "gYear"] &&
  valueOf (el (hs% "time") [hat% "itemprop" "v", hat% "datetime" "P2DT3H"] []) == [typedLit (hs% "P2DT3H") "duration"] &&
  valueOf (el (hs% "time") [hat% "itemprop" "v", hat% "lang" "en", hat% "datetime" "today"] []) ==
    [.lit (.plain (hs% "today") (some (hs% "en")))] &&
  valueOf (el (hs% "meta") [hat% "itemprop" "v", hat% "lang" "de", hat% "content" "x"] []) ==
    [.lit (.plain (hs% "x") (some (hs% "de")))] &&
  valueOf (el (hs% "img") [hat% "itemprop" "v", hat% "src" "a.png"] []) == [hiri% "http://example.org/a.png"] &&
  -- an absolute `itemprop` name is used as is; otherwise appended to the vocabulary with '#'
  ((oneProp (el (hs% "span") [hat% "itemprop" "http://x.org/p v"] [htx% "1"])).map (·.p)) ==
    [rdfType, hs% "http://x.org/p", hs% "http://e.org/v"]
theorem chk_md_values_holds : chk_md_values = true := by decide +kernel

def chk_md_registry : Bool :=
  defaultRegistry.wf &&
  -- "A vocabulary URI is not allowed to be a prefix of another vocabulary URI."
  !Registry.noPrefixOverlap [{ uriPrefix := hs% "http://a/" }, { uriPrefix := hs% "http://a/b/" }] &&
  -- §5: no option gives the default registry
  registryFor none == defaultRegistry &&
  -- §3.1 vs §6.3 step 7 on a type with a fragment
  vocabFromType (hs% "http://purl.org/vocab/frbr/core#Work") == hs% "http://purl.org/vocab/frbr/core#" &&
  vocabFromPathLiteral (hs% "http://purl.org/vocab/frbr/core#Work") == hs% "http://purl.org/vocab/frbr/" &&
  vocabFromType (hs% "http://example.org/Book") == hs% "http://example.org/"
theorem chk_md_registry_holds : chk_md_registry = true := by decide +kernel

/-- Mutually referring items (`itemref` cycle): the algorithm as written does not terminate (each
pass through the cycle repeats the same triples, the subjects coming from memory); the model
stops by fuel and returns those triples. -/
def chk_md_cycle : Bool :=
  let g := md dflt docA [
    el (hs% "div") [hat% "itemscope" "", hat% "itemref" "x"] [],
    el (hs% "div") [hat% "id" "x", hat% "itemprop" "p", hat% "itemscope" "", hat% "itemref" "y"] [],
    el (hs% "div") [hat% "id" "y", hat% "itemprop" "q", hat% "itemscope" "", hat% "itemref" "x"] []]
  g.iso [⟨bn "t", hs% "http://example.org/doc#p", .res (bn "x")⟩,
         ⟨bn "x", hs% "http://example.org/doc#q", .res (bn "y")⟩,
         ⟨bn "y", hs% "http://example.org/doc#p", .res (bn "x")⟩]
theorem chk_md_cycle_holds : chk_md_cycle = true := by decide +kernel

end Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksMicrodata
