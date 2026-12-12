import Owl2Verify.SemWeb.Full.OwlXml.Basic
import Owl2Verify.SemWeb.Full.OwlXml.Schema
import Owl2Verify.SemWeb.Full.OwlXml.Struct
import Owl2Verify.SemWeb.Full.OwlXml.Validate
import Owl2Verify.SemWeb.Full.OwlXml.Parse
import Owl2Verify.SemWeb.Full.OwlXml.Unparse
import Owl2Verify.SemWeb.Full.OwlXml.TextXml
import Owl2Verify.SemWeb.Full.OwlXml.Functional
import Owl2Verify.SemWeb.Full.OwlXml.Document
import Owl2Verify.SemWeb.Full.OwlXml.Examples1
import Owl2Verify.SemWeb.Full.OwlXml.Examples2
import Owl2Verify.SemWeb.Full.OwlXml.Examples3
import Owl2Verify.SemWeb.Full.OwlXml.Facts
import Owl2Verify.SemWeb.Full.OwlXml.Completion

/-!
# OWL 2 Web Ontology Language XML Serialization (Second Edition): complete Lean translation

W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-xml-serialization/ , with the
schema file https://www.w3.org/2009/09/owl2-xml.xsd .  Namespace
`Owl2Verify.SemWeb.Full.OwlXml`; coverage table in `audit/semweb/coverage/owl-xml.md`.

| file | content |
|---|---|
| `OwlXml/Basic.lean` | XSD pattern engine and the `PN_*` entities (3.4); XML trees; parameters (3.1) |
| `OwlXml/Schema.lean` | the schema of 3.4 as data (generated): 87 types, 17 groups, 76 elements, `xsd:unique`; content-model matcher |
| `OwlXml/Struct.lean` | the structural objects mirrored (defined locally) |
| `OwlXml/Validate.lean` | executable schema validator; prose constraints of 3.1 |
| `OwlXml/Parse.lean` | XML tree to structural ontology (resolution, expansion) |
| `OwlXml/Unparse.lean` | structural ontology to XML tree |
| `OwlXml/TextXml.lean` | XML parsing as a parameter; a small sample parser and serializer |
| `OwlXml/Functional.lean` | functional-style printer ("notational variant", Section 1) |
| `OwlXml/Document.lean` | Sections 3.2-3.3, 4, 5, 6, GRDDL (parameters), media type |
| `OwlXml/Examples{1,2,3}.lean` | validation: examples of the document, round trips, every constructor |
| `OwlXml/Facts.lean` | small general lemmas |
| `OwlXml/Completion.lean` | completion pass (Dec 2026): `xml:id` uniqueness, Section 5 subtype claim, second reading of 3.1, Syntax 5.7 literal forms |
-/
