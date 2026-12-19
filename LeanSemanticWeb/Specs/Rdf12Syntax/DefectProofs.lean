import LeanSemanticWeb.Specs.Rdf12Syntax

/-!
# Defect statements for the RDF 1.2 concrete syntaxes (batch d5)

Each theorem is about the existing translation in `LeanSemanticWeb.Specs.Rdf12Syntax.*`.  Where a
statement needs a second reading of the text, or a transcription the module does not have, the
reading or helper is defined here and named in the doc comment of the theorem.
-/

namespace LeanSemanticWeb.Specs.Rdf12Syntax.DefectProofs

open LeanSemanticWeb.Specs.Rdf12Syntax

/-! ## RDF12-SYNTAX-O2: backward compatibility of N-Triples and N-Quads -/

/-- RDF12-SYNTAX-O2, N-Triples / N-Quads Appendix E: the 1.1 token `_:a:b` is a blank node label
in RDF 1.1 N-Triples and not in RDF 1.2, so the document `_:a:b <http://a/p> <http://a/o> .` is
not an RDF 1.2 N-Triples or N-Quads document, against "any document complying with the old
version complies with the new version".  Uses the module's `BLANK_NODE_LABEL_NT11` for the RDF 1.1
rule. -/
theorem rdf12_syntax_o2_bnode_colon_not_compatible :
    BLANK_NODE_LABEL_NT11.accepts (cps! "_:a:b") = true ∧
    BLANK_NODE_LABEL.accepts (cps! "_:a:b") = false ∧
    NTriples.conforms testParams (cps! "_:a:b <http://a/p> <http://a/o> .\n") = false ∧
    NTriples.conformsQuads testParams (cps! "_:a:b <http://a/p> <http://a/o> .\n") = false := by
  decide +kernel

/-! ## RDF12-SYNTAX-O5: canonical N-Quads white space -/

/-- RDF12-SYNTAX-O5 helper (second reading): canonical term form under the sentence of N-Quads 3
read literally, "White space MUST NOT be used except after subject, predicate, object, and
graphLabel": the terminal `<<(` is not followed by a space.  Everything else is the module's
`NTriples.canonTerm`. -/
def canonTermNQ (labels : List (Nat × Text)) : Term → Text
  | .tt s p o =>
      cps! "<<(" ++ canonTermNQ labels s ++ [0x20] ++ canonTermNQ labels p ++ [0x20] ++
        canonTermNQ labels o ++ cps! " )>>"
  | t => NTriples.canonTerm labels t

/-- One canonical N-Quads line under the literal reading (as `NTriples.canonQuad`, with
`canonTermNQ`). -/
def canonQuadNQ (labels : List (Nat × Text)) (q : Quad) : Text :=
  canonTermNQ labels q.t.s ++ [0x20] ++ canonTermNQ labels q.t.p ++ [0x20] ++
    canonTermNQ labels q.t.o ++ [0x20] ++
    (match q.g with | some g => canonTermNQ labels g ++ [0x20] | none => []) ++ [0x2E, 0x0A]

/-- Canonical N-Quads test under the literal reading: the document is its own canonicalization. -/
def isCanonicalNQ (P : Params) (d : Text) : Bool :=
  match NTriples.parseState P true d with
  | .ok (qs, st) =>
      (qs.flatMap (canonQuadNQ (st.bnodeLabels.map fun (l, n) => (n, l)))) == d
  | .error _ => false

/-- Document with a triple term, `<<(` followed by a space (the N-Triples form). -/
def ntqDocSpace : Text := cps! "<http://a/s> <http://a/p> <<( <http://a/x> <http://a/q> <http://a/y> )>> .\n"
/-- The same document with no space after `<<(`. -/
def ntqDocNoSpace : Text := cps! "<http://a/s> <http://a/p> <<(<http://a/x> <http://a/q> <http://a/y> )>> .\n"

/-- RDF12-SYNTAX-O5, N-Quads 3: both documents are N-Quads documents with the same graph, but the
module's canonical test (the N-Triples sentence, which lists `<<(`) accepts only the first, and
the N-Quads sentence read literally (no `<<(` in the list; N-Quads "extends Canonical N-Triples")
accepts only the second; the two readings of the one sentence disagree on a concrete input.  The
literal reading is the helper `isCanonicalNQ` defined in this file. -/
theorem rdf12_syntax_o5_canonical_nquads_ws :
    NTriples.conformsQuads testParams ntqDocSpace = true ∧
    NTriples.conformsQuads testParams ntqDocNoSpace = true ∧
    NTriples.isCanonical testParams true ntqDocSpace = true ∧
    NTriples.isCanonical testParams true ntqDocNoSpace = false ∧
    isCanonicalNQ testParams ntqDocSpace = false ∧
    isCanonicalNQ testParams ntqDocNoSpace = true := by
  decide +kernel

/-! ## RDF12-SYNTAX-O9: `"A"@version` -/

/-- RDF12-SYNTAX-O9 helper (second reading): Turtle grammar note 7 read literally, "the strings
'@prefix', '@base', and '@version' match the pattern for LANG_DIR": `LANG_DIR` is tried before the
keyword terminals, so on the tie `@version` is a language tag token.  The candidate list is the
module's, with the `LANG_DIR` entry put first. -/
def candidatesLangFirst (trig : Bool) : List (Re × (Text → TurtleSyntax.Tok)) :=
  (LANG_DIR, fun t => TurtleSyntax.Tok.langDir (t.drop 1)) :: TurtleSyntax.candidates trig

/-- Lexer using `candidatesLangFirst`. -/
def lexAuxLangFirst (trig : Bool) : Nat → Text → Except Err (List TurtleSyntax.Tok)
  | 0, _ => .error .internal
  | n + 1, s =>
      match TurtleSyntax.skipWsAux false s with
      | [] => .ok []
      | s' => match pickLongest (candidatesLangFirst trig) s' with
        | none => .error (.lexical s')
        | some (t, rest) => (lexAuxLangFirst trig n rest).map (t :: ·)

/-- Turtle syntax check under the `LANG_DIR`-first reading. -/
def parseTurtleLangFirst (d : Text) : Except Err (List TurtleSyntax.Statement) :=
  match lexAuxLangFirst false (d.length + 1) d with
  | .error e => .error e
  | .ok ts => match TurtleSyntax.pDoc (ts.length + 1) (ts.length + 1) ts with
    | some ss => .ok ss
    | none => .error .syntax

/-- RDF12-SYNTAX-O9, Turtle grammar note 7 against the change list: the pattern `LANG_DIR` does
match `@version` (note 7), yet the module, following "@version does not match LANG_DIR", rejects
`"A"@version` while the `LANG_DIR`-first reading accepts it as a literal with language `version`;
that reading, however, also breaks the directive `@version "1.2" .`.  The second reading is the
helper `parseTurtleLangFirst` defined in this file. -/
theorem rdf12_syntax_o9_at_version :
    LANG_DIR.accepts (cps! "@version") = true ∧
    (TurtleSyntax.parseTurtle (cps! "<http://a/s> <http://a/p> \"A\"@version .")).toBool = false ∧
    (parseTurtleLangFirst (cps! "<http://a/s> <http://a/p> \"A\"@version .")).toBool = true ∧
    (TurtleSyntax.parseTurtle (cps! "@version \"1.2\" .")).toBool = true ∧
    (parseTurtleLangFirst (cps! "@version \"1.2\" .")).toBool = false := by
  decide +kernel

/-! ## RDF12-SYNTAX-O11: number prose of Turtle 2.6.2 -/

open TurtleSyntax in
/-- Turtle 2.6.2, the three regular expressions for the mantissa, as printed:
`[+-]?[0-9]+\.[0-9]+`, `[+-]?\.[0-9]+` and `[+-]?[0-9]` (no `+` on the third). -/
def mantissaPrinted : List Re :=
  [seqs [sign, digits, .chr 0x2E, digits], seqs [sign, .chr 0x2E, digits],
   seqs [sign, .cls [rDigit]]]

/-- The mantissa of a double lexeme: the text before `e`/`E`. -/
def mantissaOf (t : Text) : Text := t.takeWhile fun c => c ≠ 0x65 ∧ c ≠ 0x45

/-- RDF12-SYNTAX-O11, Turtle 2.6.2: the grammar `DOUBLE` ([45]) accepts `1.e3` and `12e3`, but
the mantissa of neither (`1.` and `12`) matches any of the three printed expressions; the printed
third expression takes one digit only. -/
theorem rdf12_syntax_o11_mantissa_prose :
    TurtleSyntax.DOUBLE.accepts (cps! "1.e3") = true ∧
    TurtleSyntax.DOUBLE.accepts (cps! "12e3") = true ∧
    (mantissaPrinted.any fun r => r.accepts (mantissaOf (cps! "1.e3"))) = false ∧
    (mantissaPrinted.any fun r => r.accepts (mantissaOf (cps! "12e3"))) = false ∧
    (mantissaPrinted.any fun r => r.accepts (mantissaOf (cps! "1e3"))) = true := by
  decide +kernel

/-! ## RDF12-SYNTAX-O13: RDF Schema against RDF Semantics -/

/-- RDF12-SYNTAX-O13, RDF Schema 3.1-3.5 and 5.1/5.2: the ten statements of section 3 about the
five RDF datatypes (among them `rdf:dirLangString` and `rdf:JSON` as instances of `rdfs:Datatype`
and subclasses of `rdfs:Literal`) are none of the RDF axioms or RDFS axiomatic triples that the
module transcribes from RDF 1.2 Semantics (`Schema.rdfAxioms`, `Schema.rdfsAxioms`), so Schema
states more than Semantics axiomatises. -/
theorem rdf12_syntax_o13_schema_beyond_semantics :
    (Schema.schemaStatements.filter fun x => x.sec.take 2 == cps! "3.").length = 10 ∧
    (Schema.schemaStatements.filter fun x => x.sec.take 2 == cps! "3.").all
      (fun x => !(Schema.rdfAxioms.contains x.st || Schema.rdfsAxioms.contains x.st)) = true ∧
    Schema.schemaSet.contains ⟨cps! "rdf:JSON", cps! "rdfs:subClassOf", cps! "rdfs:Literal"⟩ = true ∧
    Schema.schemaSet.contains ⟨cps! "rdf:dirLangString", cps! "rdf:type", cps! "rdfs:Datatype"⟩ = true ∧
    Schema.rdfAxioms.any (fun x => x.s == cps! "rdf:JSON" || x.o == cps! "rdf:JSON") = false ∧
    Schema.rdfsAxioms.any (fun x => x.s == cps! "rdf:JSON" || x.o == cps! "rdf:JSON") = false := by
  decide +kernel


/-! ## RDF/XML helpers -/

open LeanSemanticWeb.Specs.Rdf12Syntax.Xml

/-- An RDF/XML element in the `rdf:` namespace. -/
def rdfE (name : Text) (as : List Attr) (kids : List Node) : Node := .elem rdfNs name as kids
/-- A namespaced attribute `rdf:name="v"`. -/
def rdfA (name v : Text) : Attr := ⟨rdfNs, name, v⟩
/-- An element of the example namespace `http://a/`. -/
def exE (name : Text) (as : List Attr) (kids : List Node) : Node := .elem (cps! "http://a/") name as kids

/-- `rdf:RDF` with one `rdf:Description rdf:about="http://a/s"` that has the property elements
`props`. -/
def descDoc (props : List Node) : Node :=
  rdfE (cps! "RDF") [] [rdfE (cps! "Description") [rdfA (cps! "about") (cps! "http://a/s")] props]

/-- The graph of a document under the test parameters (base `http://a/doc`), if it conforms. -/
def graphOf (doc : Node) : Option (List Triple) :=
  (Xml.parse (testX (cps! "http://a/doc")) doc).toOption

/-- Does the document's graph contain the triple? -/
def graphHas (doc : Node) (t : Triple) : Bool := (graphOf doc).any (·.contains t)

/-! ## RDF12-SYNTAX-O16: annotation attributes in 6.1 and 6.2.15 / 6.2.20 -/

/-- RDF12-SYNTAX-O16 helper: the attribute list of a property element production, transcribed as
(optional `rdf:ID`, optional `rdf:annotation | rdf:annotationNodeID`, fixed attributes); an
attribute IRI is allowed if the production names it. -/
def allowedAttrs (idOk annOk : Bool) (fixed : List Text) (names : List Text) : Bool :=
  names.all fun n =>
    (idOk && n == rdfID) || (annOk && (n == rdfAnnotation || n == rdfAnnotationNodeID)) ||
    fixed.contains n

/-- 6.1 summary: `resourcePropertyElt` has `attributes == set(idAttr?)`. -/
def resourceSummary61 : List Text → Bool := allowedAttrs true false []
/-- 6.2.15: `attributes == set(idAttr?, (annotationAttr | annotationNodeIDAttr)?)`. -/
def resourceProd6215 : List Text → Bool := allowedAttrs true true []
/-- 6.2.20 as printed: `attributes == set(idAttr?, parseCollection)`. -/
def collectionProd6220 : List Text → Bool := allowedAttrs true false [rdfParseType]

/-- A property element `ex:p` with an `rdf:annotation` attribute and one node element as content
(the shape of 6.2.15). -/
def annResourceDoc : Node :=
  descDoc [exE (cps! "p") [rdfA (cps! "annotation") (cps! "http://a/r")]
    [rdfE (cps! "Description") [rdfA (cps! "about") (cps! "http://a/o")] []]]

/-- The same with `rdf:parseType="Collection"` (the shape of 6.2.20). -/
def annCollectionDoc : Node :=
  descDoc [exE (cps! "p")
    [rdfA (cps! "annotation") (cps! "http://a/r"), rdfA (cps! "parseType") (cps! "Collection")]
    [rdfE (cps! "Description") [rdfA (cps! "about") (cps! "http://a/o")] []]]

/-- RDF12-SYNTAX-O16, RDF/XML 6.1 / 6.2.15 / 6.2.20: for a resource property element with
`rdf:annotation`, the 6.1 summary's attribute list forbids it and 6.2.15's allows it; for a
`parseType="Collection"` element, the production 6.2.20 as printed forbids `rdf:annotation` while
its prose gives the processing and the module (and tests `an-15`, `an-16`) accept it and emit the
`rdf:reifies` triple.  Uses the attribute-list helpers defined in this file. -/
theorem rdf12_syntax_o16_annotation_attrs :
    resourceSummary61 [rdfAnnotation] = false ∧ resourceProd6215 [rdfAnnotation] = true ∧
    collectionProd6220 [rdfAnnotation, rdfParseType] = false ∧
    graphHas annResourceDoc
      ⟨.iri (cps! "http://a/r"), .iri rdfReifies,
        .tt (.iri (cps! "http://a/s")) (.iri (cps! "http://a/p")) (.iri (cps! "http://a/o"))⟩ = true ∧
    (graphOf annCollectionDoc).isSome = true ∧
    (graphOf annCollectionDoc).any (·.any fun t => t.p == .iri rdfReifies) = true := by
  decide +kernel

/-! ## RDF12-SYNTAX-O17 and RDFXML-X1: accessors in 6.2.11 and 6.2.22 -/

/-- RDF12-SYNTAX-O17 helper: the accessors of an Element Event, transcribed from 5.1.2. -/
def elementEventAccessors : List String :=
  ["local-name", "namespace-name", "children", "parent", "base-iri", "attributes", "IRI",
   "li-counter", "language", "direction", "version", "its-version", "subject", "graph"]

/-- RDF12-SYNTAX-O17 helper: the accessors of an Attribute Event, transcribed from 5.1.4. -/
def attributeEventAccessors : List String :=
  ["local-name", "namespace-name", "string-value", "IRI", "rdf-term"]

/-- RDFXML-X1 and RDF12-SYNTAX-O17, RDF/XML 6.2.11: "If there is an attribute a in propertyAttr
with a.IRI == rdf:type then u:=iri(identifier:=e.rdf-term)": `e` is the node element, and an
Element Event has no `rdf-term` accessor (only an Attribute Event has one), so the sentence names
nothing; the attribute `a` is meant. -/
theorem rdfxml_x1_element_has_no_rdf_term :
    elementEventAccessors.contains "rdf-term" = false ∧
    attributeEventAccessors.contains "rdf-term" = true := by
  decide

/-- RDF12-SYNTAX-O17 helper (literal reading of 6.2.22): the object of the `rdf:type` triple is
`i.rdf-term`, where `i` is the `rdf:resource` attribute if present, else the `rdf:nodeID`
attribute; the `rdf-term` of an attribute is its value resolved against the base (5.1.4). -/
def typeObject622Literal (base : Text) (as : List Attr) : Option Text :=
  let find (n : Text) := (as.find? fun a => a.ns ++ a.name == rdfNs ++ n).map (·.value)
  ((find (cps! "resource")).orElse fun _ => find (cps! "nodeID")).map ((testParamsBase base).resolve base)

/-- An empty property element with `rdf:resource` and a property attribute `rdf:type`. -/
def emptyTypeDoc : Node :=
  descDoc [exE (cps! "p") [rdfA (cps! "resource") (cps! "http://a/r"), rdfA (cps! "type") (cps! "http://a/T")] []]

/-- RDF12-SYNTAX-O17, RDF/XML 6.2.22: "If a.IRI == rdf:type then u:=iri(identifier:=i.rdf-term)"
with `i` the `rdf:resource` or `rdf:nodeID` attribute.  Read literally, the type of the object
`http://a/r` would be `http://a/r` itself, and with neither attribute no `i` exists; the module
(reading `a`) gives `<http://a/r> rdf:type <http://a/T>`. -/
theorem rdf12_syntax_o17_type_attribute_622 :
    typeObject622Literal (cps! "http://a/doc")
      [rdfA (cps! "resource") (cps! "http://a/r"), rdfA (cps! "type") (cps! "http://a/T")]
        = some (cps! "http://a/r") ∧
    typeObject622Literal (cps! "http://a/doc") [rdfA (cps! "type") (cps! "http://a/T")] = none ∧
    graphHas emptyTypeDoc ⟨.iri (cps! "http://a/r"), .iri rdfType, .iri (cps! "http://a/T")⟩ = true ∧
    graphHas emptyTypeDoc ⟨.iri (cps! "http://a/r"), .iri rdfType, .iri (cps! "http://a/r")⟩ = false := by
  decide +kernel

/-- RDF12-SYNTAX-O17 helper (literal reading of 6.2.22 `rdf:ID`): "resolve(e, concat("#",
i.rdf-term))" with the attribute's `rdf-term` (5.1.4: the value resolved against the base). -/
def idIri622Literal (base v : Text) : Text :=
  (testParamsBase base).resolve base (0x23 :: (testParamsBase base).resolve base v)

/-- RDF12-SYNTAX-O17, RDF/XML 6.2.22: the `rdf:ID` IRI written with `i.rdf-term` instead of
`string-value` (as in 6.2.15-6.2.21) resolves the identifier twice and gives
`http://a/doc#http://a/x`, not `http://a/doc#x`.  The `resolve` is the module's test resolution
(`simpleResolve`); the reading is the helper `idIri622Literal`. -/
theorem rdf12_syntax_o17_id_resolved_twice :
    idIri622Literal (cps! "http://a/doc") (cps! "x") = cps! "http://a/doc#http://a/x" ∧
    (testParamsBase (cps! "http://a/doc")).resolve (cps! "http://a/doc") (0x23 :: cps! "x")
      = cps! "http://a/doc#x" := by
  decide +kernel

/-- RDF12-SYNTAX-O17, RDF/XML 6.2.27: `annotationNodeIDAttr` requires `rdf-term == bnodeid(rdf-id)`,
but the `rdf-term` of an attribute is an IRI (5.1.4, resolved against the base), never a blank node
(contrast `nodeIdAttr`, 6.2.24, which matches `string-value`).  Taking the attribute's `rdf-term`
as the module's `Term.iri`, no attribute value can satisfy the production. -/
theorem rdf12_syntax_o17_annotation_node_id_never_matches (base v : Text) (n : Nat) :
    Term.iri ((testParamsBase base).resolve base v) ≠ Term.bnode n := by
  intro h; cases h

/-! ## RDF12-SYNTAX-O18: "no substantive changes", and `rdf:langString` -/

/-- A property element with `rdf:parseType` of the given value around a node element with one
property. -/
def parseTypeDoc (pt : Text) : Node :=
  descDoc [exE (cps! "prop") [rdfA (cps! "parseType") pt]
    [rdfE (cps! "Description") [rdfA (cps! "about") (cps! "http://a/x")]
      [exE (cps! "q") [rdfA (cps! "resource") (cps! "http://a/y")] []]]]

/-- RDF12-SYNTAX-O18, RDF/XML Status: "There have been no substantive changes to this document".
RDF/XML 1.1 treated every `rdf:parseType` other than `Resource`, `Literal`, `Collection` as
`Literal`, so the document with `parseType="Triple"` was a valid 1.1 document whose object was an
XML literal.  In 1.2 (module) the same document gives a triple term, while the 1.2 reading of
another value (`Other`, which 6.2.21 treats as `Literal`, hence the 1.1 behaviour) still gives the
literal: the graph of an RDF/XML 1.1 document changed. -/
theorem rdf12_syntax_o18_parsetype_triple_changed :
    (graphOf (parseTypeDoc (cps! "Triple"))).any (·.any fun t => match t.o with
      | .tt _ _ _ => true | _ => false) = true ∧
    (graphOf (parseTypeDoc (cps! "Other"))).any (·.any fun t => match t.o with
      | .lit _ dt _ _ => dt == rdfXMLLiteral | _ => false) = true ∧
    graphOf (parseTypeDoc (cps! "Triple")) ≠ graphOf (parseTypeDoc (cps! "Other")) := by
  decide +kernel

/-- RDF12-SYNTAX-O18, RDF/XML 4.2: "Language-tagged strings get the datatype rdf:langString",
but a language-tagged string with a base direction gets `rdf:dirLangString` (5.1.9): the literal
built for language `en` and direction `ltr` is language-tagged and its datatype is not
`rdf:langString`. -/
theorem rdf12_syntax_o18_dir_lang_string :
    mkLit (cps! "x") (cps! "en") (cps! "ltr") =
      .lit (cps! "x") rdfDirLangString (some (cps! "en")) (some .ltr) ∧
    rdfDirLangString ≠ rdfLangString := by
  decide +kernel

/-! ## RDF12-SYNTAX-O19: TriG `\u` range -/

/-- A code point is in one of the inclusive ranges. -/
def inRanges (rs : List (Nat × Nat)) (c : Nat) : Bool := rs.any fun r => r.1 ≤ c && c ≤ r.2

/-- TriG 4.4 as printed for `\u hex hex hex hex`: "U+0000 to U+D7FF and U+E000 to U+D7FF". -/
def trigUPrinted : List (Nat × Nat) := [(0x0, 0xD7FF), (0xE000, 0xD7FF)]
/-- Turtle 6.4 for the same escape: "U+0000 to U+D7FF and U+E000 to U+FFFF". -/
def turtleU : List (Nat × Nat) := [(0x0, 0xD7FF), (0xE000, 0xFFFF)]

/-- RDF12-SYNTAX-O19, TriG 4.4: the second range as printed is empty, so read literally no
`\uE000`..`\uFFFF` escape is allowed in TriG although the same escape is allowed in Turtle and the
module's escape processing (the one TriG 4.4 shares with Turtle 6.4) accepts it.  (The other
typo of the entry, "is in the Turtle language" in grammar note 8, is prose and not stated.) -/
theorem rdf12_syntax_o19_trig_u_range :
    (∀ c, (0xE000 ≤ c ∧ c ≤ 0xD7FF) → False) ∧
    inRanges trigUPrinted 0xE000 = false ∧ inRanges trigUPrinted 0xFFFF = false ∧
    inRanges turtleU 0xE000 = true ∧ inRanges turtleU 0xFFFF = true ∧
    unescapeString (cps! "\\uE000") = some [0xE000] ∧
    unescapeString (cps! "\\uFFFF") = some [0xFFFF] := by
  refine ⟨fun c h => by omega, ?_⟩
  decide +kernel

end LeanSemanticWeb.Specs.Rdf12Syntax.DefectProofs
