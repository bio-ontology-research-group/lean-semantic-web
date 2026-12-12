import Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcExamples

/-!
  Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcChecks

  SHACL Compact Syntax: one check per production rule and per error clause, grammar-level
  rejections, the stated limit ("a subset of SHACL Core") and the IANA registration data.
  Expected graphs are written from the wording of the rules.
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
namespace Shaclc

/-- The graph under given parameters, or the empty graph on error. -/
def run' (P : Params) (s : String) : Graph :=
  match toRdf P s with
  | .ok g => g
  | .error _ => []

/-! ## One check per production rule (expected graphs written from the rule text) -/

def pre : String := "PREFIX ex: <http://example.com/ns#>\n"

/-- importsDecl without a base: "Report an error if baseURI has no value but imports is not
    empty." -/
theorem imports_without_base :
    isValidDoc dflt "IMPORTS <http://example.com/o>" = false := by decide +kernel

/-- With the parser's optional initial base the same document is valid, and the ontology triple
    uses that base (Observation 13). -/
theorem imports_initial_base :
    run' { dflt with initialBase := some "http://example.com/doc" } "IMPORTS <http://example.com/o>" =
      [tr (.iri "http://example.com/doc") (rdfT "type") (.iri (owlNs "Ontology")),
       tr (.iri "http://example.com/doc") (.iri (owlNs "imports")) (.iri "http://example.com/o")] := by
  decide +kernel

/-- An empty document gives the empty graph (no base, no imports). -/
theorem empty_doc : isValidDoc dflt "# nothing\n" = true ∧ run "# nothing\n" = [] := by
  decide +kernel

/-- baseDecl, and IRIREF resolution of a relative reference against ?baseURI (default
    resolver: concatenation). -/
theorem base_relative :
    run "BASE <http://example.com/>\nshape <S> {\n}" =
      [tr (.iri "http://example.com/S") (rdfT "type") (sh "NodeShape"),
       tr (.iri "http://example.com/") (rdfT "type") (.iri (owlNs "Ontology"))] := by decide +kernel

/-- iri: "Report an error if there is no matching prefix." -/
theorem missing_prefix : isValidDoc dflt "shape foo:S {\n}" = false := by decide +kernel

/-- prefixDecl: a later declaration of the same prefix replaces the earlier one. -/
theorem prefix_redeclared :
    run "PREFIX ex: <http://a/>\nPREFIX ex: <http://b/>\nshape ex:S {\n}" =
      [tr (.iri "http://b/S") (rdfT "type") (sh "NodeShape")] := by decide +kernel

/-- The initial prefix mapping has rdf, rdfs, sh and xsd. -/
theorem initial_prefixes :
    run "shape sh:S -> rdfs:Resource xsd:T rdf:L {\n}" =
      [tr (sh "S") (rdfT "type") (sh "NodeShape"),
       tr (sh "S") (sh "targetClass") (.iri (rdfsNs "Resource")),
       tr (sh "S") (sh "targetClass") (xsdT "T"),
       tr (sh "S") (sh "targetClass") (rdfT "L")] := by decide +kernel

/-- nodeOr with two nodeNots: an `sh:or` list of new blank nodes, each the context shape of one
    nodeNot. -/
theorem nodeOr_two :
    Iso (run (pre ++ "shape ex:S {\n  nodeKind=sh:IRI|nodeKind=sh:BlankNode .\n}"))
      [tr (ex "S") (rdfT "type") (sh "NodeShape"),
       tr (b "a") (sh "nodeKind") (sh "IRI"),
       tr (b "c") (sh "nodeKind") (sh "BlankNode"),
       tr (ex "S") (sh "or") (b "l1"),
       tr (b "l1") (rdfT "first") (b "a"), tr (b "l1") (rdfT "rest") (b "l2"),
       tr (b "l2") (rdfT "first") (b "c"), tr (b "l2") (rdfT "rest") (rdfT "nil")] :=
  ⟨tableMap [(0, "a"), (1, "c"), (2, "l1"), (3, "l2")], by decide +kernel⟩

/-- nodeNot with negation: `?shape sh:not ?not`, the nodeValue on ?not; nodeValue with an
    array value (an RDF list), and a node parameter with a literal. -/
theorem nodeNot_and_array :
    Iso (run (pre ++ "shape ex:S {\n  !class=ex:C in=[ex:a \"b\"] minLength=2 .\n}"))
      [tr (ex "S") (rdfT "type") (sh "NodeShape"),
       tr (ex "S") (sh "not") (b "n"),
       tr (b "n") (sh "class") (ex "C"),
       tr (ex "S") (sh "in") (b "l1"),
       tr (b "l1") (rdfT "first") (ex "a"), tr (b "l1") (rdfT "rest") (b "l2"),
       tr (b "l2") (rdfT "first") (strLit "b"), tr (b "l2") (rdfT "rest") (rdfT "nil"),
       tr (ex "S") (sh "minLength") (int "2")] :=
  ⟨tableMap [(0, "n"), (1, "l1"), (2, "l2")], by decide +kernel⟩

/-- An empty array is `rdf:nil`. -/
theorem empty_array :
    run (pre ++ "shape ex:S {\n  ignoredProperties=[] .\n}") =
      [tr (ex "S") (rdfT "type") (sh "NodeShape"),
       tr (ex "S") (sh "ignoredProperties") (rdfT "nil")] := by decide +kernel

/-- propertyCount: `[0..*]` gives no count triples, `[2..5]` both; a signed INTEGER `+0` is
    not the string "0" and is copied as written (Observation 11). -/
theorem counts :
    Iso (run (pre ++ "shape ex:S {\n  ex:p [0..*] .\n  ex:q [2..5] .\n  ex:r [+0..*] .\n}"))
      [tr (ex "S") (rdfT "type") (sh "NodeShape"),
       tr (ex "S") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "p"),
       tr (ex "S") (sh "property") (b "q"), tr (b "q") (sh "path") (ex "q"),
       tr (b "q") (sh "minCount") (int "2"), tr (b "q") (sh "maxCount") (int "5"),
       tr (ex "S") (sh "property") (b "r"), tr (b "r") (sh "path") (ex "r"),
       tr (b "r") (sh "minCount") (int "+0")] :=
  ⟨tableMap [(0, "p"), (1, "q"), (2, "r")], by decide +kernel⟩

/-- propertyType: SPARQL datatypes give `sh:datatype`, other IRIs `sh:class`; under the default
    list, `xsd:date` is not a SPARQL 1.1 operand type and becomes `sh:class` (Observation 12). -/
theorem propertyType_split :
    Iso (run (pre ++ "shape ex:S {\n  ex:p xsd:integer .\n  ex:q ex:C .\n  ex:r xsd:date .\n}"))
      [tr (ex "S") (rdfT "type") (sh "NodeShape"),
       tr (ex "S") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "p"),
       tr (b "p") (sh "datatype") (xsdT "integer"),
       tr (ex "S") (sh "property") (b "q"), tr (b "q") (sh "path") (ex "q"),
       tr (b "q") (sh "class") (ex "C"),
       tr (ex "S") (sh "property") (b "r"), tr (b "r") (sh "path") (ex "r"),
       tr (b "r") (sh "class") (xsdT "date")] :=
  ⟨tableMap [(0, "p"), (1, "q"), (2, "r")], by decide +kernel⟩

/-- shapeRef (`@ex:T` and `@<iri>`), nodeKind, propertyValue, a negated atom (propertyNot),
    and propertyOr with two atoms. -/
theorem property_atoms :
    Iso (run (pre ++ "shape ex:S {\n  ex:p @ex:T !Literal uniqueLang=true .\n  ex:q @<http://x/U>|IRI .\n}"))
      [tr (ex "S") (rdfT "type") (sh "NodeShape"),
       tr (ex "S") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "p"),
       tr (b "p") (sh "node") (ex "T"),
       tr (b "p") (sh "not") (b "n"), tr (b "n") (sh "nodeKind") (sh "Literal"),
       tr (b "p") (sh "uniqueLang") (.lit "true" (xsd "boolean") none),
       tr (ex "S") (sh "property") (b "q"), tr (b "q") (sh "path") (ex "q"),
       tr (b "a1") (sh "node") (.iri "http://x/U"),
       tr (b "a2") (sh "nodeKind") (sh "IRI"),
       tr (b "q") (sh "or") (b "l1"),
       tr (b "l1") (rdfT "first") (b "a1"), tr (b "l1") (rdfT "rest") (b "l2"),
       tr (b "l2") (rdfT "first") (b "a2"), tr (b "l2") (rdfT "rest") (rdfT "nil")] :=
  ⟨tableMap [(0, "p"), (1, "n"), (2, "q"), (3, "a1"), (4, "a2"), (5, "l1"), (6, "l2")],
   by decide +kernel⟩

/-- path, pathSequence, pathEltOrInverse, pathElt, pathPrimary:
    `ex:a|ex:b/^ex:c*` is an alternative of `ex:a` and the sequence (`ex:b`, inverse of
    zero-or-more `ex:c`); `(ex:d)+` is one-or-more of the grouped path; `ex:e?` zero-or-one. -/
theorem paths :
    Iso (run (pre ++ "shape ex:S {\n  ex:a|ex:b/^ex:c* .\n  (ex:d)+ .\n  ex:e? .\n}"))
      [tr (ex "S") (rdfT "type") (sh "NodeShape"),
       tr (ex "S") (sh "property") (b "p1"),
       tr (b "z") (sh "zeroOrMorePath") (ex "c"),
       tr (b "i") (sh "inversePath") (b "z"),
       tr (b "s1") (rdfT "first") (ex "b"), tr (b "s1") (rdfT "rest") (b "s2"),
       tr (b "s2") (rdfT "first") (b "i"), tr (b "s2") (rdfT "rest") (rdfT "nil"),
       tr (b "a1") (rdfT "first") (ex "a"), tr (b "a1") (rdfT "rest") (b "a2"),
       tr (b "a2") (rdfT "first") (b "s1"), tr (b "a2") (rdfT "rest") (rdfT "nil"),
       tr (b "alt") (sh "alternativePath") (b "a1"),
       tr (b "p1") (sh "path") (b "alt"),
       tr (ex "S") (sh "property") (b "p2"),
       tr (b "om") (sh "oneOrMorePath") (ex "d"),
       tr (b "p2") (sh "path") (b "om"),
       tr (ex "S") (sh "property") (b "p3"),
       tr (b "zo") (sh "zeroOrOnePath") (ex "e"),
       tr (b "p3") (sh "path") (b "zo")] :=
  ⟨tableMap [(0, "p1"), (1, "z"), (2, "i"), (3, "s1"), (4, "s2"), (5, "a1"), (6, "a2"),
             (7, "alt"), (8, "p2"), (9, "om"), (10, "p3"), (11, "zo")], by decide +kernel⟩

/-- Literals by Turtle's rules: language tag, datatype, decimal, double, long string. -/
theorem literals :
    Iso (run (pre ++ "shape ex:S {\n  hasValue=\"a\"@en in=[\"1\"^^xsd:int 1.5 1e3 '''x\ny'''] .\n}"))
      [tr (ex "S") (rdfT "type") (sh "NodeShape"),
       tr (ex "S") (sh "hasValue") (.lit "a" (rdfNs "langString") (some "en")),
       tr (b "l1") (rdfT "first") (.lit "1" (xsd "int") none),
       tr (b "l1") (rdfT "rest") (b "l2"),
       tr (b "l2") (rdfT "first") (.lit "1.5" (xsd "decimal") none),
       tr (b "l2") (rdfT "rest") (b "l3"),
       tr (b "l3") (rdfT "first") (.lit "1e3" (xsd "double") none),
       tr (b "l3") (rdfT "rest") (b "l4"),
       tr (b "l4") (rdfT "first") (strLit "x\ny"),
       tr (b "l4") (rdfT "rest") (rdfT "nil"),
       tr (ex "S") (sh "in") (b "l1")] :=
  ⟨tableMap [(0, "l1"), (1, "l2"), (2, "l3"), (3, "l4")], by decide +kernel⟩

/-- The ANTLR IRIREF excludes `=` (Observation 15): an IRI with a query string is rejected,
    the `\u003D` escape is accepted. -/
theorem iri_with_eq :
    isValidDoc dflt "shape <http://x/?a=b> {\n}" = false ∧
    run "shape <http://x/?a\\u003Db> {\n}" =
      [tr (.iri "http://x/?a=b") (rdfT "type") (sh "NodeShape")] := by decide +kernel

/-- A comment, and a repeated IMPORTS gives one owl:imports triple (?imports is a set). -/
theorem imports_set :
    run "BASE <http://e/>\nIMPORTS <http://o>\nIMPORTS <http://o> # again\n" =
      [tr (.iri "http://e/") (rdfT "type") (.iri (owlNs "Ontology")),
       tr (.iri "http://e/") (.iri (owlNs "imports")) (.iri "http://o")] := by decide +kernel

/-! ## Grammar-level rejections -/

/-- `targetClass` is not a node parameter: it can only be written with `->`. -/
theorem targetClass_not_param :
    isValidDoc dflt (pre ++ "shape ex:S {\n  targetClass=ex:C .\n}") = false := by decide +kernel

/-- `lessThan` is a property parameter but not a node parameter. -/
theorem lessThan_node_rejected :
    isValidDoc dflt (pre ++ "shape ex:S {\n  lessThan=ex:p .\n}") = false ∧
    isValidDoc dflt (pre ++ "shape ex:S {\n  ex:q lessThan=ex:p .\n}") = true := by decide +kernel

/-- Directives must come before shapes (`directive* (nodeShape|shapeClass)*`). -/
theorem directive_after_shape :
    isValidDoc dflt (pre ++ "shape ex:S {\n}\nPREFIX a: <http://a/>") = false := by decide +kernel

/-- Keywords are case-sensitive (ANTLR literals): `Shape` is not `shape`. -/
theorem keyword_case : isValidDoc dflt (pre ++ "Shape ex:S {\n}") = false := by decide +kernel

/-- `->` must be followed by at least one IRI (`'->' iri+`). -/
theorem target_plus : isValidDoc dflt (pre ++ "shape ex:S -> {\n}") = false := by decide +kernel

/-! ## The stated limit: "a Compact Syntax for a subset of SHACL Core" -/

/-- SHACL predicates the compact syntax cannot produce (none is in `predIris`, so by
    `toRdf_preds` no SHACLC document yields a triple with them): logical `sh:and`, `sh:xone`;
    non-validating `sh:name`, `sh:description`, `sh:order`, `sh:group`, `sh:defaultValue`;
    SHACL-SPARQL `sh:sparql`, `sh:select`, `sh:declare`, `sh:prefixes`; `sh:shapesGraph`;
    `sh:entailment`. -/
theorem not_expressible :
    ([shNs "and", shNs "xone", shNs "name", shNs "description", shNs "order", shNs "group",
      shNs "defaultValue", shNs "sparql", shNs "select", shNs "shapesGraph",
      shNs "entailment", shNs "declare", shNs "prefixes"].all
      fun i => !predIris.contains i) = true := by decide

/-- ... while the parameters the grammar names are producible. -/
theorem expressible_sample :
    ([shNs "qualifiedValueShape", shNs "lessThanOrEquals", shNs "targetObjectsOf",
      shNs "languageIn", shNs "closed"].all fun i => predIris.contains i) = true := by decide

/-- No SHACLC text produces `sh:and` (general theorem from `toRdf_preds`). -/
theorem no_sh_and (P : Params) (s : String) (g : Graph) (h : toRdf P s = .ok g) :
    ∀ t ∈ g, t.p ≠ .iri (shNs "and") := by
  intro t ht heq
  obtain ⟨i, hi, hp⟩ := toRdf_preds P s g h t ht
  rw [heq] at hp
  cases hp
  have : predIris.contains (shNs "and") = false := by decide
  simp at this
  exact this hi

/-- Property shapes are never named: the subject of every `sh:path` triple of the Person
    example is a new blank node. -/
theorem person_paths_blank :
    ((run personText).filter (fun t => t.p == .iri (shNs "path"))).all (·.s.isBlank) = true := by
  decide +kernel

/-! ## IANA Considerations (text/shaclc) -/

/-- The registration data of the IANA section. -/
structure MediaTypeReg where
  typeName : String
  subtypeName : String
  requiredParameters : List String
  encoding : String
  fileExtensions : List String
  macFileType : String
  changeController : String

def shaclcMediaType : MediaTypeReg where
  typeName := "text"
  subtypeName := "shaclc"
  requiredParameters := []
  encoding := "UTF-8"
  fileExtensions := [".shc", ".shaclc"]
  macFileType := "TEXT"
  changeController := "W3C SHACL Community Group"

/-- "the recommended file ending is .shaclc" (Introduction) is one of the registered
    extensions. -/
theorem recommended_ending_registered :
    shaclcMediaType.fileExtensions.contains ".shaclc" = true := by decide


end Shaclc
end Owl2Verify.SemWeb.Full.ShapeSyntax
