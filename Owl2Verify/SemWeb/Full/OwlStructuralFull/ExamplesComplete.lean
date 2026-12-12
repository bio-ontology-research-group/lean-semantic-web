import Owl2Verify.SemWeb.Full.OwlStructuralFull.Examples
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Examples11

/-!
# OWL 2 Structural Specification: validation of the completion pass

Part 11 of `Owl2Verify.SemWeb.Full.OwlStructuralFull` (completion pass, December 2026):

* the exact tokenizer `tokenizeStd` (§2.2 seven-step longest match with the terminals of §2.3,
  §2.4 and §13.1 as defined by SPARQL, BCP 47 and RFC 3987) on every example of §2.2;
* the §3.7 document parsed by `parseOntologyDocumentStd`;
* the minimum argument counts of the grammar enforced by the parser;
* the lexical productions on the examples of their own normative sources (RFC 4646 Appendix B,
  RFC 3987 / RFC 3986 §1.1.2, SPARQL 2008 §4.1.4);
* the complete decision procedures for the §11.2 property-hierarchy and anonymous-individual
  conditions on the §11.2 examples.
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull.ExamplesComplete

open Owl2Verify.SemWeb.Full.OwlStructuralFull

/-! ## §2.2 examples, exact tokenizer -/

/-- "should be processed as follows. The first match is for ... the quoted string ... Finally, the
comment regular expression is matched to characters #comment "abc"". -/
theorem std_tok_comment :
    tokenizeStd "\" #comment\\\" \" #comment \"abc\"" = some [.quoted " #comment\" "] := by
  decide +kernel

/-- `SubClassOf:ABC` "is parsed as abbreviated IRI with value SubClassOf:ABC"; `pref: ABC` "should
be rejected". -/
theorem std_tok_greedy :
    tokenizeStd "SubClassOf:ABC" = some [.pname "SubClassOf:ABC"] ∧
    tokenizeStd "pref: ABC" = none := by decide +kernel

/-- `10abc` is rejected (a nonNegativeInteger directly followed by letters is not separated by
whitespace and no terminal matches the whole); `"10" ^^ xsd:integer` and `"abc"@en` tokenize;
`"abc"@ en` is rejected. -/
theorem std_tok_literals :
    tokenizeStd "10abc" = none ∧
    tokenizeStd "\"10\" ^^ xsd:integer" = some [.quoted "10", .caret2, .pname "xsd:integer"] ∧
    tokenizeStd "\"abc\"@en" = some [.quoted "abc", .langTag "en"] ∧
    tokenizeStd "\"abc\"@ en" = none := by decide +kernel

/-- §2.2 says `<#comment>` "should be recognized as a full IRI with value #comment". But `fullIRI`
is "an IRI as defined in [RFC3987], enclosed in a pair of < (U+3C) and > (U+3E) characters",
and `#comment` is a relative reference, not an RFC 3987 IRI. The exact tokenizer rejects it
(Observation 17); the first-version tokenizer `tokenize` accepts it (`Examples.tok_iri_hash`). -/
theorem std_tok_iri_hash : tokenizeStd "<#comment>" = none ∧
    tokenizeStd "<http://a/#comment>" = some [.fullIRI "http://a/#comment"] := by decide +kernel

/-- Keywords, prefixed names and node IDs. -/
theorem std_tok_mixed :
    tokenizeStd "ClassAssertion(a:B _:x)" =
      some [.kw "ClassAssertion", .lparen, .pname "a:B", .nodeID "_:x", .rparen] := by
  decide +kernel

/-! ## §3.7 example document, exact parser -/

/-- The §3.7 document parses with the exact tokenizer to the same structure as with the first
version. -/
theorem std_parse_doc37 : parseOntologyDocumentStd Examples.doc37 = some
    ⟨[⟨":", ⟨"http://www.example.com/ontology1#"⟩⟩],
     ⟨some ⟨"http://www.example.com/ontology1"⟩, none, [⟨"http://www.example.com/ontology2"⟩],
      [.mk [] (rdfs "label") (.literal ⟨"An example@", rdfPlainLiteral⟩)],
      [.SubClassOf [] (.Class ⟨"http://www.example.com/ontology1#Child"⟩) (.Class owlThing)]⟩⟩ := by
  decide +kernel

/-- "Each IRI MUST be absolute": the exact parser rejects a relative ontology IRI. -/
theorem std_parse_relative : parseOntologyDocumentStd "Ontology( <o> )" = none ∧
    parseOntologyDocumentStd "Ontology( <http://a/o> )" =
      some ⟨[], ⟨some ⟨"http://a/o"⟩, none, [], [], []⟩⟩ := by decide +kernel

/-! ## §13 minimum argument counts -/

/-- `ObjectUnionOf := 'ObjectUnionOf' '(' ClassExpression ClassExpression { ClassExpression } ')'`
and `EquivalentClasses := ... ClassExpression ClassExpression { ClassExpression } ')'`: one
argument is rejected, two are accepted. -/
theorem parse_counts :
    parseOntologyDocumentStd
      "Prefix(a:=<http://a/>) Ontology( SubClassOf( ObjectUnionOf( a:A ) a:B ) )" = none ∧
    (parseOntologyDocumentStd
      "Prefix(a:=<http://a/>) Ontology( SubClassOf( ObjectUnionOf( a:A a:C ) a:B ) )").isSome
      = true ∧
    parseOntologyDocumentStd
      "Prefix(a:=<http://a/>) Ontology( EquivalentClasses( a:A ) )" = none ∧
    parseOntologyDocumentStd
      "Prefix(a:=<http://a/>) Ontology( DataPropertyRange( a:p DataOneOf( ) ) )" = none := by
  decide +kernel

/-! ## Lexical productions on the examples of their sources -/

/-- RFC 4646 Appendix B, "Examples of Language Tags": the 28 tags listed there that are
`langtag` forms are accepted. The two other valid tags of that list, "i-enochian" (grandfathered)
and "x-whatever" (private use), are rejected: §2.3 names the `langtag` production, not RFC 4646's
`Language-Tag = langtag / privateuse / grandfathered`, so read literally an OWL 2 `languageTag`
excludes them (Observation 21; see `languageTag_excludes_valid_tags`). -/
theorem rfc4646_examples :
    ["de", "fr", "ja", "zh-Hant", "zh-Hans", "sr-Cyrl", "sr-Latn", "zh-Hans-CN", "sr-Latn-CS",
     "sl-rozaj", "sl-nedis", "de-CH-1901", "sl-IT-nedis", "sl-Latn-IT-nedis", "de-DE", "en-US",
     "es-419", "de-CH-x-phonebk", "az-Arab-x-AZE-derbend", "zh-min", "zh-min-nan-Hant-CN",
     "qaa-Qaaa-QM-x-southern", "de-Qaaa", "sr-Latn-QM", "sr-Qaaa-CS", "en-US-u-islamCal",
     "zh-CN-a-myExt-x-private", "en-a-myExt-b-another"].all (fun s => matchLangtag s.toList)
      = true ∧
    matchLangtag "i-enochian".toList = false ∧ matchLangtag "x-whatever".toList = false := by
  decide

/-- RFC 4646 Appendix B, "Some Invalid Tags": "de-419-DE (two region tags)" and "a-DE" do not
match `langtag`; "ar-a-aaa-b-bbb-a-ccc (two extensions with same single-letter prefix)" matches
the ABNF production but is not well-formed (§2.2.9 "Check that singleton subtags that identify
extensions do not repeat"). §2.3 asks only for "matching the langtag production"
(Observation 18); `noRepeatedSingleton` is the extra well-formedness check. -/
def noRepeatedSingleton (s : String) : Bool :=
  let sings := ((splitSubtags s.toList).filter (fun t => t.length == 1)).takeWhile
    (fun t => t != ['x'] && t != ['X'])
  let low := sings.map (fun t => t.map Char.toLower)
  low.eraseDups.length == low.length

theorem rfc4646_invalid :
    matchLangtag "de-419-DE".toList = false ∧ matchLangtag "a-DE".toList = false ∧
    matchLangtag "ar-a-aaa-b-bbb-a-ccc".toList = true ∧
    noRepeatedSingleton "ar-a-aaa-b-bbb-a-ccc" = false ∧
    noRepeatedSingleton "en-a-myExt-b-another" = true := by decide

/-- RFC 4646 §2.1, `privateuse = ("x"/"X") 1*("-" (1*8alphanum))`, as a whole tag. -/
def matchPrivateuseTag (cs : List Char) : Bool :=
  (privateuseOptR (splitSubtags cs)).any (·.isEmpty)

/-- RFC 4646 §2.1, `grandfathered = 1*3ALPHA 1*2("-" (2*8alphanum))` (the ABNF production only;
§2.2.8 further requires the tag to be registered, which is not modelled here). -/
def matchGrandfatheredTag (cs : List Char) : Bool :=
  match splitSubtags cs with
  | t :: r => decide (1 ≤ t.length) && decide (t.length ≤ 3) && t.all isALPHA &&
      decide (1 ≤ r.length) && decide (r.length ≤ 2) && r.all isAlnum28
  | [] => false

/-- RFC 4646 §2.1, `Language-Tag = langtag / privateuse / grandfathered`. Not used by the OWL
model (§2.3 names `langtag`); stated only to compare the two (Observation 21). -/
def matchLanguageTag (cs : List Char) : Bool :=
  matchLangtag cs || matchPrivateuseTag cs || matchGrandfatheredTag cs

/-- Observation 21 (review XOWL-17): the two valid tags of RFC 4646 Appendix B that are not
`langtag` forms, "i-enochian" and "x-whatever", match BCP 47's `Language-Tag` but not the
`langtag` production that §2.3 names, so an OWL 2 `languageTag` read literally excludes them.
Every `langtag` example of Appendix B is also a `Language-Tag`. -/
theorem languageTag_excludes_valid_tags :
    matchLanguageTag "i-enochian".toList = true ∧ matchLangtag "i-enochian".toList = false ∧
    matchLanguageTag "x-whatever".toList = true ∧ matchLangtag "x-whatever".toList = false ∧
    matchLanguageTag "x".toList = false ∧
    ["de", "zh-Hant", "sl-Latn-IT-nedis", "es-419", "de-CH-x-phonebk",
     "zh-CN-a-myExt-x-private"].all (fun s => matchLanguageTag s.toList) = true := by
  decide

/-- RFC 3986 §1.1.2 example URIs (all IRIs), an IRI with a non-ASCII character, and two strings
that are not absolute IRIs. -/
theorem rfc3987_examples :
    ["ftp://ftp.is.co.za/rfc/rfc1808.txt", "http://www.ietf.org/rfc/rfc2396.txt",
     "ldap://[2001:db8::7]/c=GB?objectClass?one", "mailto:John.Doe@example.com",
     "news:comp.infosystems.www.servers.unix", "tel:+1-816-555-1212", "telnet://192.0.2.16:80/",
     "urn:oasis:names:specification:docbook:dtd:xml:4.1.2",
     "http://www.example.org/red%09rosé#red"].all (fun s => matchIRI s.toList) = true ∧
    matchIRI "//example.org/a".toList = false ∧ matchIRI "a b:c".toList = false := by
  decide +kernel

/-- SPARQL 2008 `PNAME_NS`, `PNAME_LN`, `BLANK_NODE_LABEL` on the forms used in the document. -/
theorem sparql_examples :
    matchPNAME_NS ":".toList = true ∧ matchPNAME_NS "owl:".toList = true ∧
    matchPNAME_LN "a:Person".toList = true ∧ matchPNAME_LN "xsd:integer".toList = true ∧
    matchPNAME_LN "a:.x".toList = false ∧
    matchBLANK_NODE_LABEL "_:a1".toList = true ∧ matchBLANK_NODE_LABEL "_:".toList = false := by
  decide

/-! ## §11.2 complete decisions on the document's examples -/

open Examples11 in
/-- Property hierarchy: the hasAunt example satisfies the condition, the cyclic one does not, the
hasSibling example does; decided by `propertyHierarchyB`, correct by
`propertyHierarchyB_correct`. -/
theorem hierarchy_decided :
    propertyHierarchyB .literal auntAx 10 = some true ∧
    propertyHierarchyB .literal cyclicAx 10 = some false ∧
    propertyHierarchyB .literal siblingAx 10 = some true := by decide

open Examples11 in
theorem cyclic_not_ok : ¬ PropertyHierarchyOK .literal cyclicAx := by
  rw [propertyHierarchyB_correct (b := false) (fuel := 10) (by decide)]; simp

open Examples11 in
/-- Anonymous individuals: the Francis example violates the literal reading of the third
condition and satisfies the per-named-individual reading; the cyclic and the double-edge
examples violate the forest condition. -/
theorem anon_decided :
    anonymousIndividualsB .literal francisAx 10 = some false ∧
    anonymousIndividualsB .perNamed francisAx 10 = some true ∧
    anonymousIndividualsB .perNamed
      [.ObjectPropertyAssertion [] (op "hasSibling") (an "b1") (an "b2"),
       .ObjectPropertyAssertion [] (op "hasSibling") (an "b2") (an "b3"),
       .ObjectPropertyAssertion [] (op "hasSibling") (an "b3") (an "b1")] 10 = some false ∧
    anonymousIndividualsB .perNamed
      [.ObjectPropertyAssertion [] (op "hasChild") (an "b1") (an "b2"),
       .ObjectPropertyAssertion [] (op "hasDaughter") (an "b1") (an "b2")] 10 = some false := by
  decide

open Examples11 in
theorem francis_restriction :
    ¬ AnonymousIndividualsRestriction .literal francisAx ∧
    AnonymousIndividualsRestriction .perNamed francisAx := by
  refine ⟨?_, ?_⟩
  · rw [anonymousIndividualsB_correct (b := false) (fuel := 10) (by decide)]; simp
  · rw [anonymousIndividualsB_correct (b := true) (fuel := 10) (by decide)]

open Examples11 in
/-- All §11.2 conditions at once, on the hasAunt example. -/
theorem aunt_global :
    globalRestrictionsB {} Examples.dmEx auntAx 10 = some true := by decide

end Owl2Verify.SemWeb.Full.OwlStructuralFull.ExamplesComplete
