import Owl2Verify.SemWeb.Full.OwlManchester.Examples

/-!
# OWL 2 Manchester Syntax: completion pass (December 2026)

Definitions and checks added in the completion pass (see the section "Completion pass
(December 2026)" of `audit/semweb/coverage/owl-manchester.md`):

* §2 "Documents ... are encoded in UTF-8 [RFC 3629]": parsing from octets (`decodeUTF8`,
  transcribed in `Lexical.lean`);
* the transcribed RFC 3987 `IRI` and RFC 4646 `langtag` productions, used inside documents;
* §2.2 "Each other prefix used in an ontology document must have exactly one prefix
  declaration", checked on exactly the used prefixes (`prefixUsable`, `fixedPrefixesKept`);
* checks for the corrections made after the review (`audit/semweb/newdefects/owl-syntax.md`):
  NOWLS-17 (single characters as names), NOWLS-19 (nested annotated lists have one parse),
  NOWLS-20 (re-declaring a fixed prefix with its own IRI).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-! ## §2 Documents as UTF-8 octets -/

/-- §2 "Documents in the Manchester OWL syntax ... consist of sequences of Unicode characters
[UNICODE] and are encoded in UTF-8 [RFC 3629]"; §5 "The encoding is always UTF-8": parse a
document given as octets.  Ill-formed UTF-8 is rejected. -/
def parseDocumentUTF8 (rd : Reading) (P : LexParams) (imports : Sig) (bytes : List Nat) :
    Option MDocument :=
  (decodeUTF8 bytes).bind (parseDocument rd P imports)

/-- Parse and translate a document given as UTF-8 octets. -/
def manchesterUTF8ToFSS (o : TOpts) (P : LexParams) (imports : Sig) (bytes : List Nat) :
    Option Ontology :=
  (decodeUTF8 bytes).bind (manchesterToFSS o P imports)

/-- A small document with non-ASCII names, encoded in UTF-8 (by `encodeUTF8`, RFC 3629 §3). -/
def utf8Doc : List Nat :=
  encodeUTF8 (omn! "Prefix: : <http://example.org/r#> Ontology: Class: Résumé SubClassOf: 日本語")

/-- The UTF-8 document decodes, parses and translates; the names keep their non-ASCII
characters.  A document with an ill-formed octet (a lone `0xFF`) is rejected. -/
theorem utf8_document :
    (manchesterUTF8ToFSS intOpts defaultLex {} utf8Doc).map Ontology.shows =
      some [omn! "Declaration(Class(:Résumé))", omn! "SubClassOf(:Résumé :日本語)"] ∧
    (parseDocumentUTF8 .intended defaultLex {} (utf8Doc ++ [0xFF])).isNone = true := by
  decide +kernel

/-- Observation 22: the Note does not say whether a document may start with a byte order mark.
RFC 3629 §6 decodes `EF BB BF` as U+FEFF, which is then the first character of the first word,
so a document with a BOM does not parse (it starts with the word U+FEFF `Prefix:`, not with
the keyword `Prefix:`). -/
theorem utf8_bom_rejected :
    (parseDocumentUTF8 .intended defaultLex {} ([0xEF, 0xBB, 0xBF] ++ utf8Doc)).isNone = true ∧
    (parseDocumentUTF8 .intended defaultLex {} utf8Doc).isSome = true := by
  decide +kernel

/-! ## RFC 3987 IRIs and BCP 47 language tags inside documents -/

/-- An ontology IRI with an IPv6 literal host and a literal with an RFC 4646 language tag with
script and region are accepted; a full IRI with a malformed percent-encoding and a
grandfathered language tag (`i-enochian`, not a `langtag`) make the document fail. -/
theorem delegated_terminals_in_documents :
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: <http://[2001:db8::7]/o> Individual: i Annotations: rdfs:label \"x\"@sr-Latn-CS")).map Ontology.shows =
      some [omn! "Declaration(NamedIndividual(:i))",
            omn! "AnnotationAssertion(rdfs:label :i \"x\"@sr-Latn-CS)"] ∧
    (parseDocument .intended defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: <http://a/%GZ>")).isNone = true ∧
    (parseDocument .intended defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Individual: i Annotations: rdfs:label \"x\"@i-enochian")).isNone = true := by
  decide +kernel

/-! ## §2.2 prefixes: exactly one declaration for each used prefix -/

/-- §2.2 "Each other prefix used in an ontology document must have exactly one prefix
declaration": a prefix declared twice makes the translation fail only when it is used; an
unused duplicate is allowed (before the completion pass every duplicate was rejected). -/
theorem prefix_used_once :
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: g: <http://a.example/> Prefix: g: <http://b.example/> Prefix: : <http://example.org/r#> Ontology: Class: A")).map Ontology.shows =
      some [omn! "Declaration(Class(:A))"] ∧
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: g: <http://a.example/> Prefix: g: <http://b.example/> Prefix: : <http://example.org/r#> Ontology: Class: g:A")).isNone = true ∧
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: : <http://example.org/r#> Prefix: : <http://example.org/s#> Ontology: Class: A")).isNone = true := by
  decide +kernel

/-- Review NOWLS-20: re-declaring a fixed prefix with its own IRI (as the OWL 2 Primer's
Manchester example does) does not change it and is allowed; declaring it with another IRI is
not. -/
theorem fixed_prefix_redeclared :
    fixedPrefixesKept [(omn! "owl:", omn! "http://www.w3.org/2002/07/owl#")] = true ∧
    fixedPrefixesKept [(omn! "xsd:", omn! "http://example.org/notxsd#")] = false ∧
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: owl: <http://www.w3.org/2002/07/owl#> Prefix: : <http://example.org/r#> Ontology: Class: A SubClassOf: owl:Thing")).map Ontology.shows =
      some [omn! "Declaration(Class(:A))", omn! "SubClassOf(:A owl:Thing)"] := by
  decide +kernel

/-! ## Review NOWLS-19: nested annotated lists have one parse -/

/-- Review NOWLS-19 (Observation 19 refuted): in `<NT>AnnotatedList` the annotations of an
element are followed by the element without a comma, so a comma after an annotation continues
the annotation list.  `Facts: Annotations: a "x" p v, q w` has exactly one parse (an annotated
fact `p v` and a fact `q w`), `Annotations: a "x", b "y" p v` puts both annotations on `p v`,
and the string of Observation 19, `Facts: Annotations: a "x", p v, q w`, has no parse at all. -/
theorem nested_annotations_unique :
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Individual: i Facts: Annotations: rdfs:comment \"x\" p v, q w")).map Ontology.shows =
      some [omn! "Declaration(NamedIndividual(:i))",
            omn! "ObjectPropertyAssertion(Annotation(rdfs:comment \"x\") :p :i :v)",
            omn! "ObjectPropertyAssertion(:q :i :w)"] ∧
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Individual: i Facts: Annotations: rdfs:comment \"x\", rdfs:label \"y\" p v")).map Ontology.shows =
      some [omn! "Declaration(NamedIndividual(:i))",
            omn! "ObjectPropertyAssertion(Annotation(rdfs:comment \"x\") Annotation(rdfs:label \"y\") :p :i :v)"] ∧
    (parseDocument .intended defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Individual: i Facts: Annotations: rdfs:comment \"x\", p v, q w")).isNone = true := by
  decide +kernel

/-! ## Review NOWLS-17: single characters as names -/

/-- Review NOWLS-17: names made of one character of the lexical productions are simple IRIs
(`Individual: 1`, `Class: e`), while a property named `o` cannot be written as a simple IRI
(the chain operator is a keyword), so `SubPropertyChain: p o q` stays unambiguous. -/
theorem single_character_names :
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: Class: e Individual: 1 Types: e")).map Ontology.shows =
      some [omn! "Declaration(Class(:e))", omn! "Declaration(NamedIndividual(:1))",
            omn! "ClassAssertion(:e :1)"] ∧
    (parseDocument .intended defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: ObjectProperty: o")).isNone = true ∧
    (manchesterToFSS intOpts defaultLex {} (omn! "Prefix: : <http://example.org/r#> Ontology: ObjectProperty: r SubPropertyChain: p o q")).map Ontology.shows =
      some [omn! "Declaration(ObjectProperty(:r))",
            omn! "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r)"] := by
  decide +kernel

/-! ## §1 descriptions on their own -/

/-- §1 "The Manchester OWL syntax is a user-friendly syntax for OWL 2 descriptions, but it can
also be used to write entire OWL 2 ontologies": a description is parsed on its own by
`parseDescription` (here with the abbreviated `owl:` prefix and a data restriction). -/
theorem description_on_its_own :
    descFSS intOpts ⟨.intended, [(omn! ":", rx [])], { dataProps := [rx (omn! "age")] }⟩
      (omn! "owl:Thing and age some integer[>= 18]") =
      some (omn! "ObjectIntersectionOf(owl:Thing DataSomeValuesFrom(:age DatatypeRestriction(xsd:integer xsd:minInclusive \"18\"^^xsd:integer)))") := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlManchester
