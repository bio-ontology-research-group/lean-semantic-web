import Owl2Verify.SemWeb.Full.Rdf12Syntax.Xml
import Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples

/-!
# RDF/XML 1.2: examples and tests as checks

The inputs are the files the document links as the input and output of its examples
("example09.rdf, output example09.nt", ...) and files of the RDF 1.2 XML test suite.  A script
read each input with an XML processor (the delegated step) and wrote its namespace-resolved
element tree below; the expected outputs are the linked N-Triples files, transcribed literally.
Language tags are compared case-insensitively (`Xml.normalize`): example09.nt writes `en-us`
for `xml:lang="en-US"`.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.XmlChecks

open Owl2Verify.SemWeb.Full.Rdf12Syntax
open Owl2Verify.SemWeb.Full.Rdf12Syntax.Xml

/-- The processor's graph is isomorphic to the graph of the expected N-Triples file. -/
def same (base : Text) (doc : Node) (out : Text) : Bool :=
  match Xml.parse (testX base) doc, NTriples.parse testParams out with
  | .ok g, .ok h => isoTriples (normalize g) (normalize h)
  | _, _ => false

/-- Example 9 (xml:lang with its:dir, 2.8): the element tree of the input file. -/
def ex9Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "version", cps! "1.2"⟩, ⟨cps! "http://www.w3.org/2005/11/its", cps! "version", cps! "2.0"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/vocab/show/218"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://www.w3.org/2000/01/rdf-schema#") (cps! "label") [] [
        .text (cps! "That Seventies Show")],
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/vocab/show/") (cps! "localName") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "lang", cps! "en"⟩] [
        .text (cps! "That Seventies Show")],
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/vocab/show/") (cps! "unrelatedName") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "lang", cps! "he"⟩, ⟨cps! "http://www.w3.org/2005/11/its", cps! "dir", cps! "rtl"⟩] [
        .text (cps! "HTML היא שפת סימון.")],
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/vocab/show/") (cps! "localName") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "lang", cps! "en-US"⟩, ⟨cps! "http://www.w3.org/2005/11/its", cps! "dir", cps! "ltr"⟩] [
        .text (cps! "That Seventies Show")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def ex9Base : Text := cps! "https://www.w3.org/TR/rdf12-xml/example09.rdf"

/-- The expected output file. -/
def ex9Out : Text := cps! "<http://example.org/vocab/show/218> <http://www.w3.org/2000/01/rdf-schema#label> \"That Seventies Show\" .\n<http://example.org/vocab/show/218> <http://example.org/vocab/show/localName> \"That Seventies Show\"@en .\n<http://example.org/vocab/show/218> <http://example.org/vocab/show/unrelatedName> \"HTML היא שפת סימון.\"@he--rtl .\n<http://example.org/vocab/show/218> <http://example.org/vocab/show/localName> \"That Seventies Show\"@en-us--ltr .\n"

/-- Example 22 (rdf:parseType="Triple", 2.19): the element tree of the input file. -/
def ex22Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "base", cps! "http://example.org/triples/"⟩, ⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "version", cps! "1.2"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "parseType", cps! "Triple"⟩] [
        .text (cps! "\n      "),
        .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/stuff/1.0/s"⟩] [
          .text (cps! "\n        "),
          .elem (cps! "http://example.org/stuff/1.0/") (cps! "p") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "resource", cps! "http://example.org/stuff/1.0/o"⟩] [],
          .text (cps! "\n      ")],
        .text (cps! "\n    ")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def ex22Base : Text := cps! "https://www.w3.org/TR/rdf12-xml/example22.rdf"

/-- The expected output file. -/
def ex22Out : Text := cps! "<http://example.org/> <http://example.org/stuff/1.0/prop> <<(<http://example.org/stuff/1.0/s> <http://example.org/stuff/1.0/p> <http://example.org/stuff/1.0/o>)>> .\n"

/-- Example 23 (rdf:annotation, 2.20): the element tree of the input file. -/
def ex23Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "base", cps! "http://example.org/triples/"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "annotation", cps! "http://example.org/triple1"⟩] [
        .text (cps! "blah")],
      .text (cps! "\n  ")],
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/triple1"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [] [
        .text (cps! "foo")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def ex23Base : Text := cps! "https://www.w3.org/TR/rdf12-xml/example23.rdf"

/-- The expected output file. -/
def ex23Out : Text := cps! "<http://example.org/> <http://example.org/stuff/1.0/prop> \"blah\" .\n<http://example.org/triple1> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example.org/> <http://example.org/stuff/1.0/prop> \"blah\")>> .\n<http://example.org/triple1> <http://example.org/stuff/1.0/prop> \"foo\" .\n"

/-- Example 24 (rdf:annotationNodeID, 2.20): the element tree of the input file. -/
def ex24Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "base", cps! "http://example.org/triples/"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "annotationNodeID", cps! "triple1"⟩] [
        .text (cps! "blah")],
      .text (cps! "\n  ")],
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "nodeID", cps! "triple1"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [] [
        .text (cps! "foo")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def ex24Base : Text := cps! "https://www.w3.org/TR/rdf12-xml/example24.rdf"

/-- The expected output file. -/
def ex24Out : Text := cps! "<http://example.org/> <http://example.org/stuff/1.0/prop> \"blah\" .\n_:triple1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<(<http://example.org/> <http://example.org/stuff/1.0/prop> \"blah\")>> .\n_:triple1 <http://example.org/stuff/1.0/prop> \"foo\" .\n"

/-- Example 19 (rdf:li, 2.16): the element tree of the input file. -/
def ex19Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Seq") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/favourite-fruit"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "li") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "resource", cps! "http://example.org/banana"⟩] [],
      .text (cps! "\n    "),
      .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "li") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "resource", cps! "http://example.org/apple"⟩] [],
      .text (cps! "\n    "),
      .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "li") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "resource", cps! "http://example.org/pear"⟩] [],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def ex19Base : Text := cps! "https://www.w3.org/TR/rdf12-xml/example19.rdf"

/-- The expected output file. -/
def ex19Out : Text := cps! "<http://example.org/favourite-fruit> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/1999/02/22-rdf-syntax-ns#Seq> .\n<http://example.org/favourite-fruit> <http://www.w3.org/1999/02/22-rdf-syntax-ns#_1> <http://example.org/banana> .\n<http://example.org/favourite-fruit> <http://www.w3.org/1999/02/22-rdf-syntax-ns#_2> <http://example.org/apple> .\n<http://example.org/favourite-fruit> <http://www.w3.org/1999/02/22-rdf-syntax-ns#_3> <http://example.org/pear> .\n"

/-- Example 20 (rdf:parseType="Collection", 2.17): the element tree of the input file. -/
def ex20Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/basket"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "hasFruit") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "parseType", cps! "Collection"⟩] [
        .text (cps! "\n      "),
        .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/banana"⟩] [],
        .text (cps! "\n      "),
        .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/apple"⟩] [],
        .text (cps! "\n      "),
        .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/pear"⟩] [],
        .text (cps! "\n    ")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def ex20Base : Text := cps! "https://www.w3.org/TR/rdf12-xml/example20.rdf"

/-- The expected output file. -/
def ex20Out : Text := cps! "_:genid1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> <http://example.org/banana> .\n_:genid2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> <http://example.org/apple> .\n_:genid1 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:genid2 .\n_:genid3 <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> <http://example.org/pear> .\n_:genid2 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:genid3 .\n_:genid3 <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> .\n<http://example.org/basket> <http://example.org/stuff/1.0/hasFruit> _:genid1 .\n"

/-- Example 21 (rdf:ID reification, 2.18): the element tree of the input file. -/
def ex21Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "base", cps! "http://example.org/triples/"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "ID", cps! "triple1"⟩] [
        .text (cps! "blah")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def ex21Base : Text := cps! "https://www.w3.org/TR/rdf12-xml/example21.rdf"

/-- The expected output file. -/
def ex21Out : Text := cps! "<http://example.org/> <http://example.org/stuff/1.0/prop> \"blah\" .\n<http://example.org/triples/#triple1> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/1999/02/22-rdf-syntax-ns#Statement> .\n<http://example.org/triples/#triple1> <http://www.w3.org/1999/02/22-rdf-syntax-ns#subject> <http://example.org/> .\n<http://example.org/triples/#triple1> <http://www.w3.org/1999/02/22-rdf-syntax-ns#predicate> <http://example.org/stuff/1.0/prop> .\n<http://example.org/triples/#triple1> <http://www.w3.org/1999/02/22-rdf-syntax-ns#object> \"blah\" .\n"

/-- test rdf12-xml-dir-02 (its:dir without rdf:version): the element tree of the input file. -/
def dir02Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/2005/11/its", cps! "version", cps! "2.0"⟩, ⟨cps! "http://www.w3.org/2005/11/its", cps! "dir", cps! "ltr"⟩, ⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "lang", cps! "en"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/joe"⟩, ⟨cps! "http://example.org/", cps! "name", cps! "bar"⟩] [],
    .text (cps! "\n")]

def dir02Base : Text := cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-xml/eval/rdf12-xml-dir-02.rdf"

/-- The expected output file. -/
def dir02Out : Text := cps! "<http://example.org/joe> <http://example.org/name> \"bar\"@en .\n"

/-- test rdf12-xml-tt-06 (recursive triple term): the element tree of the input file. -/
def tt06Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "base", cps! "http://example.org/triples/"⟩, ⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "version", cps! "1.2"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "parseType", cps! "Triple"⟩] [
        .text (cps! "\n      "),
        .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/stuff/1.0/s"⟩] [
          .text (cps! "\n        "),
          .elem (cps! "http://example.org/stuff/1.0/") (cps! "p") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "parseType", cps! "Triple"⟩] [
            .text (cps! "\n          "),
            .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/stuff/1.0/s2"⟩] [
              .text (cps! "\n            "),
              .elem (cps! "http://example.org/stuff/1.0/") (cps! "p2") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "resource", cps! "http://example.org/stuff/1.0/o2"⟩] [],
              .text (cps! "\n          ")],
            .text (cps! "\n        ")],
          .text (cps! "\n      ")],
        .text (cps! "\n    ")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def tt06Base : Text := cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-xml/eval/rdf12-xml-tt-06.rdf"

/-- The expected output file. -/
def tt06Out : Text := cps! "<http://example.org/> <http://example.org/stuff/1.0/prop> <<(<http://example.org/stuff/1.0/s> <http://example.org/stuff/1.0/p> <<(<http://example.org/stuff/1.0/s2> <http://example.org/stuff/1.0/p2> <http://example.org/stuff/1.0/o2>)>>)>> ."

/-- test rdf12-xml-an-reif-01 (rdf:ID and rdf:annotation): the element tree of the input file. -/
def anreifDoc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "base", cps! "http://example.org/triples/"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "ID", cps! "reif"⟩, ⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "annotation", cps! "http://example.org/triple1"⟩] [
        .text (cps! "blah")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def anreifBase : Text := cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-xml/eval/rdf12-xml-an-reif-01.rdf"

/-- The expected output file. -/
def anreifOut : Text := cps! "<http://example.org/> <http://example.org/stuff/1.0/prop> \"blah\" .\n<http://example.org/triple1> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example.org/> <http://example.org/stuff/1.0/prop> \"blah\" )>> .\n<http://example.org/triples/#reif> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/1999/02/22-rdf-syntax-ns#Statement> .\n<http://example.org/triples/#reif> <http://www.w3.org/1999/02/22-rdf-syntax-ns#subject> <http://example.org/> .\n<http://example.org/triples/#reif> <http://www.w3.org/1999/02/22-rdf-syntax-ns#predicate> <http://example.org/stuff/1.0/prop> .\n<http://example.org/triples/#reif> <http://www.w3.org/1999/02/22-rdf-syntax-ns#object> \"blah\" .\n"

/-- negative test rdf12-xml-tt-07 (triple term without predicate and object): the element tree of the input file. -/
def tt07Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "base", cps! "http://example.org/triples/"⟩, ⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "version", cps! "1.2"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "parseType", cps! "Triple"⟩] [
        .text (cps! "\n      "),
        .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/stuff/1.0/s"⟩] [
          .text (cps! "\n      ")],
        .text (cps! "\n    ")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def tt07Base : Text := cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-xml/eval/rdf12-xml-tt-07.rdf"

/-- negative test rdf12-xml-tt-08 (triple term with two objects): the element tree of the input file. -/
def tt08Doc : Node :=
  .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "RDF") [⟨cps! "http://www.w3.org/XML/1998/namespace", cps! "base", cps! "http://example.org/triples/"⟩, ⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "version", cps! "1.2"⟩] [
    .text (cps! "\n  "),
    .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/"⟩] [
      .text (cps! "\n    "),
      .elem (cps! "http://example.org/stuff/1.0/") (cps! "prop") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "parseType", cps! "Triple"⟩] [
        .text (cps! "\n      "),
        .elem (cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#") (cps! "Description") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "about", cps! "http://example.org/stuff/1.0/s"⟩] [
          .text (cps! "\n        "),
          .elem (cps! "http://example.org/stuff/1.0/") (cps! "p") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "resource", cps! "http://example.org/stuff/1.0/o1"⟩] [],
          .text (cps! "\n        "),
          .elem (cps! "http://example.org/stuff/1.0/") (cps! "p") [⟨cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#", cps! "resource", cps! "http://example.org/stuff/1.0/o2"⟩] [],
          .text (cps! "\n      ")],
        .text (cps! "\n    ")],
      .text (cps! "\n  ")],
    .text (cps! "\n")]

def tt08Base : Text := cps! "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-xml/eval/rdf12-xml-tt-08.rdf"

/-- The examples of 2.8, 2.16-2.20 give the output files the document links. -/
theorem xml_examples :
    same ex9Base ex9Doc ex9Out = true ∧ same ex22Base ex22Doc ex22Out = true ∧
    same ex23Base ex23Doc ex23Out = true ∧ same ex24Base ex24Doc ex24Out = true ∧
    same ex19Base ex19Doc ex19Out = true ∧ same ex20Base ex20Doc ex20Out = true ∧
    same ex21Base ex21Doc ex21Out = true := by
  decide +kernel

/-- Test-suite cases: direction without version, nested triple terms, `rdf:ID` with
`rdf:annotation`; the two negative triple-term tests are rejected (6.2.19: "MUST be an RDF graph
containing a single triple"). -/
theorem xml_tests :
    same dir02Base dir02Doc dir02Out = true ∧ same tt06Base tt06Doc tt06Out = true ∧
    same anreifBase anreifDoc anreifOut = true ∧
    conforms (testX tt07Base) tt07Doc = false ∧ conforms (testX tt08Base) tt08Doc = false := by
  decide +kernel

/-- 6.1 and 6.2.2 disagree on `coreSyntaxTerms` (Observation 12): with the production as printed
in 6.2.2, `rdf:annotation` is a property attribute IRI, so on a node element it would give an
ordinary literal triple. -/
theorem core_syntax_terms_disagree :
    coreSyntaxTerms.contains rdfAnnotation = true ∧ coreSyntaxTerms622.contains rdfAnnotation = false ∧
    propertyAttrIRI rdfAnnotation = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rdf12Syntax.XmlChecks
