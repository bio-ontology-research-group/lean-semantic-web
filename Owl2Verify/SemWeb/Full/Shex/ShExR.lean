import Owl2Verify.SemWeb.Full.Shex.Examples
import Owl2Verify.SemWeb.Full.Shex.ShExC
import Owl2Verify.SemWeb.Full.Shex.ShExJ

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExR

  Shape Expressions Language 2.1, Appendix B (non-normative): "ShEx Shape", Example 1 "ShExR
  Shape Expression Schema", the ShEx schema that describes the RDF form of a ShEx schema
  (the Shape Expression Vocabulary of `shex.jsonld`).

  The appendix is itself a ShExC document.  It is transcribed verbatim, cut into 38 pieces
  (`shexrPiece0`, the directives and `start`, and `shexrPiece1` .. `shexrPiece37`, one shape
  expression declaration each, with the comments and blank lines that follow it), so that
  `shexrText = String.join shexrPieces` is the appendix character for character.

  Modelling note (memory): evaluating the ShExC parser in the kernel on the whole
  5,000-character text exceeds the kernel's recursion depth and the machine's memory, so the
  parse is checked declaration by declaration: `shexr_header` shows what the directives
  declare, and `ShExRPieces*.lean` prove, for each declaration, that the parser with that
  BASE and those prefixes yields exactly the shape expression `shexrShapeK` written out here.
  `shexrSchemaT` assembles them.  That parsing the whole text gives the same schema as
  parsing the pieces (directives first, then each declaration in order) is what ShExC's
  sequential reading of directives means; it was confirmed by running the parser with `#eval`
  outside the kernel, but it is not a kernel-checked theorem here.

  Checks: the schema has the 37 shape expressions of the appendix, meets the structural
  requirements of Sec. 5.7, and, as a schema in the sense of Sec. 5, has correct typings for
  the RDF forms of two small ShEx schemas and rejects ill-formed variants (see the note
  before `g1`).
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExR

open ShExC

/-- Appendix B, Example 1, piece 0: the directives and `start`, verbatim. -/
def shexrPiece0 : String := r##"PREFIX sx: <http://www.w3.org/ns/shex#>
PREFIX xsd: <http://www.w3.org/2001/XMLSchema#>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
BASE <http://www.w3.org/ns/shex#>
start=@<Schema>

"##

/-- Appendix B, Example 1, piece 1: one shape expression declaration, verbatim. -/
def shexrPiece1 : String := r##"<Schema> CLOSED {
  a [sx:Schema] ;
  sx:imports @<IriList1Plus>? ;
  sx:startActs @<SemActList1Plus>? ;
  sx:start @<shapeExpr>?;
  sx:shapes @<shapeExpr>*
}

"##

/-- Appendix B, Example 1, piece 2: one shape expression declaration, verbatim. -/
def shexrPiece2 : String := r##"<shapeExpr> @<ShapeOr> OR @<ShapeAnd> OR @<ShapeNot> OR @<NodeConstraint> OR @<Shape> OR @<ShapeExternal>

"##

/-- Appendix B, Example 1, piece 3: one shape expression declaration, verbatim. -/
def shexrPiece3 : String := r##"<ShapeOr> CLOSED {
  a [sx:ShapeOr] ;
  sx:shapeExprs @<shapeExprList2Plus>
}

"##

/-- Appendix B, Example 1, piece 4: one shape expression declaration, verbatim. -/
def shexrPiece4 : String := r##"<ShapeAnd> CLOSED {
  a [sx:ShapeAnd] ;
  sx:shapeExprs @<shapeExprList2Plus>
}

"##

/-- Appendix B, Example 1, piece 5: one shape expression declaration, verbatim. -/
def shexrPiece5 : String := r##"<ShapeNot> CLOSED {
  a [sx:ShapeNot] ;
  sx:shapeExpr @<shapeExpr>
}

"##

/-- Appendix B, Example 1, piece 6: one shape expression declaration, verbatim. -/
def shexrPiece6 : String := r##"<NodeConstraint> CLOSED {
  a [sx:NodeConstraint] ;
  sx:nodeKind [sx:iri sx:bnode sx:literal sx:nonliteral]?;
  sx:datatype IRI ? ;
  &<xsFacets>  ;
  sx:values @<valueSetValueList1Plus>?
}

"##

/-- Appendix B, Example 1, piece 7: one shape expression declaration, verbatim. -/
def shexrPiece7 : String := r##"<Shape> CLOSED {
  a [sx:Shape] ;
  sx:closed [true false]? ;
  sx:extra IRI* ;
  sx:expression @<tripleExpression>? ;
  sx:semActs @<SemActList1Plus>? ;
  sx:annotation @<AnnotationList1Plus>? ;
}

"##

/-- Appendix B, Example 1, piece 8: one shape expression declaration, verbatim. -/
def shexrPiece8 : String := r##"<ShapeExternal> CLOSED {
  a [sx:ShapeExternal] ;
}

"##

/-- Appendix B, Example 1, piece 9: one shape expression declaration, verbatim. -/
def shexrPiece9 : String := r##"<SemAct> CLOSED {
  a [sx:SemAct] ;
  sx:name IRI ;
  sx:code xsd:string?
}

"##

/-- Appendix B, Example 1, piece 10: one shape expression declaration, verbatim. -/
def shexrPiece10 : String := r##"<Annotation> CLOSED {
  a [sx:Annotation] ;
  sx:predicate IRI ;
  sx:object @<objectValue>
}

"##

/-- Appendix B, Example 1, piece 11: one shape expression declaration, verbatim. -/
def shexrPiece11 : String := r##"#  <@stringFacet> OR <@numericFacet>
<facet_holder> { # hold labeled productions
  $<xsFacets> ( &<stringFacet> | &<numericFacet> )* ;
  $<stringFacet> (
      sx:length xsd:integer
    | sx:minlength xsd:integer
    | sx:maxlength xsd:integer
    | sx:pattern xsd:string ; sx:flags xsd:string?
  );
  $<numericFacet> (
      sx:mininclusive   @<numericLiteral>
    | sx:minexclusive   @<numericLiteral>
    | sx:maxinclusive   @<numericLiteral>
    | sx:maxexclusive   @<numericLiteral>
    | sx:totaldigits    xsd:integer
    | sx:fractiondigits xsd:integer
  )
}
"##

/-- Appendix B, Example 1, piece 12: one shape expression declaration, verbatim. -/
def shexrPiece12 : String := r##"<numericLiteral> xsd:integer OR xsd:decimal OR xsd:double

"##

/-- Appendix B, Example 1, piece 13: one shape expression declaration, verbatim. -/
def shexrPiece13 : String := r##"<valueSetValue> @<objectValue> OR @<IriStem> OR @<IriStemRange>
                               OR @<LiteralStem> OR @<LiteralStemRange>
                OR @<Language> OR @<LanguageStem> OR @<LanguageStemRange>
"##

/-- Appendix B, Example 1, piece 14: one shape expression declaration, verbatim. -/
def shexrPiece14 : String := r##"<objectValue> IRI OR LITERAL # rdf:langString breaks on Annotation.object
"##

/-- Appendix B, Example 1, piece 15: one shape expression declaration, verbatim. -/
def shexrPiece15 : String := r##"<Language> CLOSED { a [sx:Language]; sx:languageTag xsd:string }
"##

/-- Appendix B, Example 1, piece 16: one shape expression declaration, verbatim. -/
def shexrPiece16 : String := r##"<IriStem> CLOSED { a [sx:IriStem]; sx:stem xsd:string }
"##

/-- Appendix B, Example 1, piece 17: one shape expression declaration, verbatim. -/
def shexrPiece17 : String := r##"<IriStemRange> CLOSED {
  a [sx:IriStemRange];
  sx:stem xsd:string OR @<Wildcard>;
  sx:exclusion @<IriStemExclusionList1Plus>
}
"##

/-- Appendix B, Example 1, piece 18: one shape expression declaration, verbatim. -/
def shexrPiece18 : String := r##"<LiteralStem> CLOSED { a [sx:LiteralStem]; sx:stem xsd:string }
"##

/-- Appendix B, Example 1, piece 19: one shape expression declaration, verbatim. -/
def shexrPiece19 : String := r##"<LiteralStemRange> CLOSED {
  a [sx:LiteralStemRange];
  sx:stem xsd:string OR @<Wildcard>;
  sx:exclusion @<LiteralStemExclusionList1Plus>
}
"##

/-- Appendix B, Example 1, piece 20: one shape expression declaration, verbatim. -/
def shexrPiece20 : String := r##"<LanguageStem> CLOSED { a [sx:LanguageStem]; sx:stem xsd:string }
"##

/-- Appendix B, Example 1, piece 21: one shape expression declaration, verbatim. -/
def shexrPiece21 : String := r##"<LanguageStemRange> CLOSED {
  a [sx:LanguageStemRange];
  sx:stem xsd:string OR @<Wildcard>;
  sx:exclusion @<LanguageStemExclusionList1Plus>
}
"##

/-- Appendix B, Example 1, piece 22: one shape expression declaration, verbatim. -/
def shexrPiece22 : String := r##"<Wildcard> BNODE CLOSED {
  a [sx:Wildcard]
}

"##

/-- Appendix B, Example 1, piece 23: one shape expression declaration, verbatim. -/
def shexrPiece23 : String := r##"<tripleExpression> @<TripleConstraint> OR @<OneOf> OR @<EachOf> OR CLOSED {  }

"##

/-- Appendix B, Example 1, piece 24: one shape expression declaration, verbatim. -/
def shexrPiece24 : String := r##"<OneOf> CLOSED {
  a [sx:OneOf] ;
  sx:min xsd:integer? ;
  sx:max xsd:integer? ;
  sx:expressions @<tripleExpressionList2Plus> ;
  sx:semActs @<SemActList1Plus>? ;
  sx:annotation @<AnnotationList1Plus>?
}

"##

/-- Appendix B, Example 1, piece 25: one shape expression declaration, verbatim. -/
def shexrPiece25 : String := r##"<EachOf> CLOSED {
  a [sx:EachOf] ;
  sx:min xsd:integer? ;
  sx:max xsd:integer? ;
  sx:expressions @<tripleExpressionList2Plus> ;
  sx:semActs @<SemActList1Plus>? ;
  sx:annotation @<AnnotationList1Plus>?
}

"##

/-- Appendix B, Example 1, piece 26: one shape expression declaration, verbatim. -/
def shexrPiece26 : String := r##"<tripleExpressionList2Plus> CLOSED {
  rdf:first @<tripleExpression> ;
  rdf:rest @<tripleExpressionList1Plus>
}
"##

/-- Appendix B, Example 1, piece 27: one shape expression declaration, verbatim. -/
def shexrPiece27 : String := r##"<tripleExpressionList1Plus> CLOSED {
  rdf:first @<tripleExpression> ;
  rdf:rest  [rdf:nil] OR @<tripleExpressionList1Plus>
}

"##

/-- Appendix B, Example 1, piece 28: one shape expression declaration, verbatim. -/
def shexrPiece28 : String := r##"<TripleConstraint> CLOSED {
  a [sx:TripleConstraint] ;
  sx:inverse [true false]? ;
  sx:negated [true false]? ;
  sx:min xsd:integer? ;
  sx:max xsd:integer? ;
  sx:predicate IRI ;
  sx:valueExpr @<shapeExpr>? ;
  sx:semActs @<SemActList1Plus>? ;
  sx:annotation @<AnnotationList1Plus>?
}

"##

/-- Appendix B, Example 1, piece 29: one shape expression declaration, verbatim. -/
def shexrPiece29 : String := r##"<IriList1Plus> CLOSED {
  rdf:first IRI ;
  rdf:rest  [rdf:nil] OR @<IriList1Plus>
}

"##

/-- Appendix B, Example 1, piece 30: one shape expression declaration, verbatim. -/
def shexrPiece30 : String := r##"<SemActList1Plus> CLOSED {
  rdf:first @<SemAct> ;
  rdf:rest  [rdf:nil] OR @<SemActList1Plus>
}

"##

/-- Appendix B, Example 1, piece 31: one shape expression declaration, verbatim. -/
def shexrPiece31 : String := r##"<shapeExprList2Plus> CLOSED {
  rdf:first @<shapeExpr> ;
  rdf:rest  @<shapeExprList1Plus>
}
"##

/-- Appendix B, Example 1, piece 32: one shape expression declaration, verbatim. -/
def shexrPiece32 : String := r##"<shapeExprList1Plus> CLOSED {
  rdf:first @<shapeExpr> ;
  rdf:rest  [rdf:nil] OR @<shapeExprList1Plus>
}

"##

/-- Appendix B, Example 1, piece 33: one shape expression declaration, verbatim. -/
def shexrPiece33 : String := r##"<valueSetValueList1Plus> CLOSED {
  rdf:first @<valueSetValue> ;
  rdf:rest  [rdf:nil] OR @<valueSetValueList1Plus>
}

"##

/-- Appendix B, Example 1, piece 34: one shape expression declaration, verbatim. -/
def shexrPiece34 : String := r##"<AnnotationList1Plus> CLOSED {
  rdf:first @<Annotation> ;
  rdf:rest  [rdf:nil] OR @<AnnotationList1Plus>
}

"##

/-- Appendix B, Example 1, piece 35: one shape expression declaration, verbatim. -/
def shexrPiece35 : String := r##"<IriStemExclusionList1Plus> CLOSED {
  rdf:first IRI OR @<IriStem> ;
  rdf:rest  [rdf:nil] OR @<IriStemExclusionList1Plus>
}

"##

/-- Appendix B, Example 1, piece 36: one shape expression declaration, verbatim. -/
def shexrPiece36 : String := r##"<LiteralStemExclusionList1Plus> CLOSED {
  rdf:first xsd:string OR @<LiteralStem> ;
  rdf:rest  [rdf:nil] OR @<LiteralStemExclusionList1Plus>
}

"##

/-- Appendix B, Example 1, piece 37: one shape expression declaration, verbatim. -/
def shexrPiece37 : String := r##"<LanguageStemExclusionList1Plus> CLOSED {
  rdf:first xsd:string OR @<LanguageStem> ;
  rdf:rest  [rdf:nil] OR @<LanguageStemExclusionList1Plus>
}"##

/-- The 38 pieces in order. -/
def shexrPieces : List String :=
  [shexrPiece0, shexrPiece1, shexrPiece2, shexrPiece3, shexrPiece4, shexrPiece5, shexrPiece6, shexrPiece7, shexrPiece8, shexrPiece9, shexrPiece10, shexrPiece11, shexrPiece12, shexrPiece13, shexrPiece14, shexrPiece15, shexrPiece16, shexrPiece17, shexrPiece18, shexrPiece19, shexrPiece20, shexrPiece21, shexrPiece22, shexrPiece23, shexrPiece24, shexrPiece25, shexrPiece26, shexrPiece27, shexrPiece28, shexrPiece29, shexrPiece30, shexrPiece31, shexrPiece32, shexrPiece33, shexrPiece34, shexrPiece35, shexrPiece36, shexrPiece37]

/-- Appendix B, Example 1 "ShExR Shape Expression Schema", character for character. -/
def shexrText : String := String.join shexrPieces

/-- The BASE and the prefixes the directives of `shexrPiece0` declare (`shexr_header`). -/
def shexrBase : String := "http://www.w3.org/ns/shex#"
def shexrPrefixes : List (String × String) :=
  [("sx", "http://www.w3.org/ns/shex#"), ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#")]

/-- A declaration of the appendix read with the appendix's BASE and prefixes. -/
def parsePiece (src : String) : Option Schema := parseShExCWith (some shexrBase) shexrPrefixes src

/-- The piece `src` declares exactly the shape expression `se`. -/
def pieceDeclares (src : String) (se : ShapeExpr) : Bool :=
  match parsePiece src with
  | some s => Schema.beq s { shapes := [se] }
  | none => false

/-- The `start` of the appendix, `start=@<Schema>`: with `BASE <http://www.w3.org/ns/shex#>`,
    RFC 3986 resolves the relative reference `Schema` to `http://www.w3.org/ns/Schema`, not
    to `http://www.w3.org/ns/shex#Schema` (Observation 51). -/
def shexrStart : ShapeExpr := .ref (.iri "http://www.w3.org/ns/Schema")

/-- The shape expression declared by `shexrPiece1`. -/
def shexrShape1 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/Schema")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#Schema"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#imports" (some (.ref (.iri "http://www.w3.org/ns/IriList1Plus"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#startActs" (some (.ref (.iri "http://www.w3.org/ns/SemActList1Plus"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#start" (some (.ref (.iri "http://www.w3.org/ns/shapeExpr"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#shapes" (some (.ref (.iri "http://www.w3.org/ns/shapeExpr"))) (some 0) (some (-1)) [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece2`. -/
def shexrShape2 : ShapeExpr :=
  (.shapeOr (some (.iri "http://www.w3.org/ns/shapeExpr")) [(.ref (.iri "http://www.w3.org/ns/ShapeOr")), (.ref (.iri "http://www.w3.org/ns/ShapeAnd")), (.ref (.iri "http://www.w3.org/ns/ShapeNot")), (.ref (.iri "http://www.w3.org/ns/NodeConstraint")), (.ref (.iri "http://www.w3.org/ns/Shape")), (.ref (.iri "http://www.w3.org/ns/ShapeExternal"))])

/-- The shape expression declared by `shexrPiece3`. -/
def shexrShape3 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/ShapeOr")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#ShapeOr"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#shapeExprs" (some (.ref (.iri "http://www.w3.org/ns/shapeExprList2Plus"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece4`. -/
def shexrShape4 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/ShapeAnd")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#ShapeAnd"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#shapeExprs" (some (.ref (.iri "http://www.w3.org/ns/shapeExprList2Plus"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece5`. -/
def shexrShape5 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/ShapeNot")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#ShapeNot"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#shapeExpr" (some (.ref (.iri "http://www.w3.org/ns/shapeExpr"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece6`. -/
def shexrShape6 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/NodeConstraint")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#NodeConstraint"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#nodeKind" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#iri")), (.objectValue (.iri "http://www.w3.org/ns/shex#bnode")), (.objectValue (.iri "http://www.w3.org/ns/shex#literal")), (.objectValue (.iri "http://www.w3.org/ns/shex#nonliteral"))]) })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#datatype" (some (.nodeConstraint { id := none, nodeKind := (some .iri), datatype := none, xsFacets := [], values := none })) (some 0) none [] []), (.ref (.iri "http://www.w3.org/ns/xsFacets")), (.tripleConstraint none none "http://www.w3.org/ns/shex#values" (some (.ref (.iri "http://www.w3.org/ns/valueSetValueList1Plus"))) (some 0) none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece7`. -/
def shexrShape7 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/Shape")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#Shape"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#closed" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.literal { value := "true", language := none, type := (some "http://www.w3.org/2001/XMLSchema#boolean") })), (.objectValue (.literal { value := "false", language := none, type := (some "http://www.w3.org/2001/XMLSchema#boolean") }))]) })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#extra" (some (.nodeConstraint { id := none, nodeKind := (some .iri), datatype := none, xsFacets := [], values := none })) (some 0) (some (-1)) [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#expression" (some (.ref (.iri "http://www.w3.org/ns/tripleExpression"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#semActs" (some (.ref (.iri "http://www.w3.org/ns/SemActList1Plus"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#annotation" (some (.ref (.iri "http://www.w3.org/ns/AnnotationList1Plus"))) (some 0) none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece8`. -/
def shexrShape8 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/ShapeExternal")) (some true) [] (some (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#ShapeExternal"))]) })) none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece9`. -/
def shexrShape9 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/SemAct")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#SemAct"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#name" (some (.nodeConstraint { id := none, nodeKind := (some .iri), datatype := none, xsFacets := [], values := none })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#code" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none })) (some 0) none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece10`. -/
def shexrShape10 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/Annotation")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#Annotation"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#predicate" (some (.nodeConstraint { id := none, nodeKind := (some .iri), datatype := none, xsFacets := [], values := none })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#object" (some (.ref (.iri "http://www.w3.org/ns/objectValue"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece11`. -/
def shexrShape11 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/facet_holder")) none [] (some (.eachOf none [(.oneOf (some (.iri "http://www.w3.org/ns/xsFacets")) [(.ref (.iri "http://www.w3.org/ns/stringFacet")), (.ref (.iri "http://www.w3.org/ns/numericFacet"))] (some 0) (some (-1)) [] []), (.oneOf (some (.iri "http://www.w3.org/ns/stringFacet")) [(.tripleConstraint none none "http://www.w3.org/ns/shex#length" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#minlength" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#maxlength" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) none none [] []), (.eachOf none [(.tripleConstraint none none "http://www.w3.org/ns/shex#pattern" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#flags" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none })) (some 0) none [] [])] none none [] [])] none none [] []), (.oneOf (some (.iri "http://www.w3.org/ns/numericFacet")) [(.tripleConstraint none none "http://www.w3.org/ns/shex#mininclusive" (some (.ref (.iri "http://www.w3.org/ns/numericLiteral"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#minexclusive" (some (.ref (.iri "http://www.w3.org/ns/numericLiteral"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#maxinclusive" (some (.ref (.iri "http://www.w3.org/ns/numericLiteral"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#maxexclusive" (some (.ref (.iri "http://www.w3.org/ns/numericLiteral"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#totaldigits" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#fractiondigits" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) none none [] [])] none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece12`. -/
def shexrShape12 : ShapeExpr :=
  (.shapeOr (some (.iri "http://www.w3.org/ns/numericLiteral")) [(.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none }), (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#decimal"), xsFacets := [], values := none }), (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#double"), xsFacets := [], values := none })])

/-- The shape expression declared by `shexrPiece13`. -/
def shexrShape13 : ShapeExpr :=
  (.shapeOr (some (.iri "http://www.w3.org/ns/valueSetValue")) [(.ref (.iri "http://www.w3.org/ns/objectValue")), (.ref (.iri "http://www.w3.org/ns/IriStem")), (.ref (.iri "http://www.w3.org/ns/IriStemRange")), (.ref (.iri "http://www.w3.org/ns/LiteralStem")), (.ref (.iri "http://www.w3.org/ns/LiteralStemRange")), (.ref (.iri "http://www.w3.org/ns/Language")), (.ref (.iri "http://www.w3.org/ns/LanguageStem")), (.ref (.iri "http://www.w3.org/ns/LanguageStemRange"))])

/-- The shape expression declared by `shexrPiece14`. -/
def shexrShape14 : ShapeExpr :=
  (.shapeOr (some (.iri "http://www.w3.org/ns/objectValue")) [(.nodeConstraint { id := none, nodeKind := (some .iri), datatype := none, xsFacets := [], values := none }), (.nodeConstraint { id := none, nodeKind := (some .literal), datatype := none, xsFacets := [], values := none })])

/-- The shape expression declared by `shexrPiece15`. -/
def shexrShape15 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/Language")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#Language"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#languageTag" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none })) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece16`. -/
def shexrShape16 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/IriStem")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#IriStem"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#stem" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none })) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece17`. -/
def shexrShape17 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/IriStemRange")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#IriStemRange"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#stem" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none }), (.ref (.iri "http://www.w3.org/ns/Wildcard"))])) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#exclusion" (some (.ref (.iri "http://www.w3.org/ns/IriStemExclusionList1Plus"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece18`. -/
def shexrShape18 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/LiteralStem")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#LiteralStem"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#stem" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none })) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece19`. -/
def shexrShape19 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/LiteralStemRange")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#LiteralStemRange"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#stem" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none }), (.ref (.iri "http://www.w3.org/ns/Wildcard"))])) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#exclusion" (some (.ref (.iri "http://www.w3.org/ns/LiteralStemExclusionList1Plus"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece20`. -/
def shexrShape20 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/LanguageStem")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#LanguageStem"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#stem" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none })) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece21`. -/
def shexrShape21 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/LanguageStemRange")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#LanguageStemRange"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#stem" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none }), (.ref (.iri "http://www.w3.org/ns/Wildcard"))])) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#exclusion" (some (.ref (.iri "http://www.w3.org/ns/LanguageStemExclusionList1Plus"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece22`. -/
def shexrShape22 : ShapeExpr :=
  (.shapeAnd (some (.iri "http://www.w3.org/ns/Wildcard")) [(.nodeConstraint { id := none, nodeKind := (some .bnode), datatype := none, xsFacets := [], values := none }), (.shape (.mk none (some true) [] (some (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#Wildcard"))]) })) none none [] [])) [] []))])

/-- The shape expression declared by `shexrPiece23`. -/
def shexrShape23 : ShapeExpr :=
  (.shapeOr (some (.iri "http://www.w3.org/ns/tripleExpression")) [(.ref (.iri "http://www.w3.org/ns/TripleConstraint")), (.ref (.iri "http://www.w3.org/ns/OneOf")), (.ref (.iri "http://www.w3.org/ns/EachOf")), (.shape (.mk none (some true) [] none [] []))])

/-- The shape expression declared by `shexrPiece24`. -/
def shexrShape24 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/OneOf")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#OneOf"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#min" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#max" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#expressions" (some (.ref (.iri "http://www.w3.org/ns/tripleExpressionList2Plus"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#semActs" (some (.ref (.iri "http://www.w3.org/ns/SemActList1Plus"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#annotation" (some (.ref (.iri "http://www.w3.org/ns/AnnotationList1Plus"))) (some 0) none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece25`. -/
def shexrShape25 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/EachOf")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#EachOf"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#min" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#max" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#expressions" (some (.ref (.iri "http://www.w3.org/ns/tripleExpressionList2Plus"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#semActs" (some (.ref (.iri "http://www.w3.org/ns/SemActList1Plus"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#annotation" (some (.ref (.iri "http://www.w3.org/ns/AnnotationList1Plus"))) (some 0) none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece26`. -/
def shexrShape26 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/tripleExpressionList2Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.ref (.iri "http://www.w3.org/ns/tripleExpression"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.ref (.iri "http://www.w3.org/ns/tripleExpressionList1Plus"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece27`. -/
def shexrShape27 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/tripleExpressionList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.ref (.iri "http://www.w3.org/ns/tripleExpression"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/tripleExpressionList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece28`. -/
def shexrShape28 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/TripleConstraint")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/ns/shex#TripleConstraint"))]) })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#inverse" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.literal { value := "true", language := none, type := (some "http://www.w3.org/2001/XMLSchema#boolean") })), (.objectValue (.literal { value := "false", language := none, type := (some "http://www.w3.org/2001/XMLSchema#boolean") }))]) })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#negated" (some (.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.literal { value := "true", language := none, type := (some "http://www.w3.org/2001/XMLSchema#boolean") })), (.objectValue (.literal { value := "false", language := none, type := (some "http://www.w3.org/2001/XMLSchema#boolean") }))]) })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#min" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#max" (some (.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#integer"), xsFacets := [], values := none })) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#predicate" (some (.nodeConstraint { id := none, nodeKind := (some .iri), datatype := none, xsFacets := [], values := none })) none none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#valueExpr" (some (.ref (.iri "http://www.w3.org/ns/shapeExpr"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#semActs" (some (.ref (.iri "http://www.w3.org/ns/SemActList1Plus"))) (some 0) none [] []), (.tripleConstraint none none "http://www.w3.org/ns/shex#annotation" (some (.ref (.iri "http://www.w3.org/ns/AnnotationList1Plus"))) (some 0) none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece29`. -/
def shexrShape29 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/IriList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.nodeConstraint { id := none, nodeKind := (some .iri), datatype := none, xsFacets := [], values := none })) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/IriList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece30`. -/
def shexrShape30 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/SemActList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.ref (.iri "http://www.w3.org/ns/SemAct"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/SemActList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece31`. -/
def shexrShape31 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/shapeExprList2Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.ref (.iri "http://www.w3.org/ns/shapeExpr"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.ref (.iri "http://www.w3.org/ns/shapeExprList1Plus"))) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece32`. -/
def shexrShape32 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/shapeExprList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.ref (.iri "http://www.w3.org/ns/shapeExpr"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/shapeExprList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece33`. -/
def shexrShape33 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/valueSetValueList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.ref (.iri "http://www.w3.org/ns/valueSetValue"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/valueSetValueList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece34`. -/
def shexrShape34 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/AnnotationList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.ref (.iri "http://www.w3.org/ns/Annotation"))) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/AnnotationList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece35`. -/
def shexrShape35 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/IriStemExclusionList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := (some .iri), datatype := none, xsFacets := [], values := none }), (.ref (.iri "http://www.w3.org/ns/IriStem"))])) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/IriStemExclusionList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece36`. -/
def shexrShape36 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/LiteralStemExclusionList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none }), (.ref (.iri "http://www.w3.org/ns/LiteralStem"))])) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/LiteralStemExclusionList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The shape expression declared by `shexrPiece37`. -/
def shexrShape37 : ShapeExpr :=
  (.shape (.mk (some (.iri "http://www.w3.org/ns/LanguageStemExclusionList1Plus")) (some true) [] (some (.eachOf none [(.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#first" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := (some "http://www.w3.org/2001/XMLSchema#string"), xsFacets := [], values := none }), (.ref (.iri "http://www.w3.org/ns/LanguageStem"))])) none none [] []), (.tripleConstraint none none "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest" (some (.shapeOr none [(.nodeConstraint { id := none, nodeKind := none, datatype := none, xsFacets := [], values := (some [(.objectValue (.iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"))]) }), (.ref (.iri "http://www.w3.org/ns/LanguageStemExclusionList1Plus"))])) none none [] [])] none none [] [])) [] []))

/-- The 37 shape expressions of the appendix, in document order. -/
def shexrShapes : List ShapeExpr :=
  [shexrShape1, shexrShape2, shexrShape3, shexrShape4, shexrShape5, shexrShape6, shexrShape7, shexrShape8, shexrShape9, shexrShape10, shexrShape11, shexrShape12, shexrShape13, shexrShape14, shexrShape15, shexrShape16, shexrShape17, shexrShape18, shexrShape19, shexrShape20, shexrShape21, shexrShape22, shexrShape23, shexrShape24, shexrShape25, shexrShape26, shexrShape27, shexrShape28, shexrShape29, shexrShape30, shexrShape31, shexrShape32, shexrShape33, shexrShape34, shexrShape35, shexrShape36, shexrShape37]

/-- The appendix as a ShExJ schema. -/
def shexrSchemaT : Schema := { start := some shexrStart, shapes := shexrShapes }

/-- The appendix as a ShExJ schema (assembled from the declaration-by-declaration parse). -/
def shexrSchema : Option Schema := some shexrSchemaT

/-- The directives of the appendix: the three PREFIX declarations and the BASE that
    `shexrPrefixes` and `shexrBase` record, and `start=@<Schema>`, which resolves against the
    BASE to `shexrStart` (Observation 51). -/
theorem shexr_header :
    (match lex shexrPiece0 with
     | some toks => toks.take 11 ==
        [.kw "PREFIX", .pnameNs "sx", .iriref "http://www.w3.org/ns/shex#",
         .kw "PREFIX", .pnameNs "xsd", .iriref "http://www.w3.org/2001/XMLSchema#",
         .kw "PREFIX", .pnameNs "rdf", .iriref "http://www.w3.org/1999/02/22-rdf-syntax-ns#",
         .kw "BASE", .iriref "http://www.w3.org/ns/shex#"]
     | none => false) = true ∧
    (match parseShExC shexrPiece0 with
     | some s => Schema.beq s { start := some shexrStart }
     | none => false) = true := by
  decide +kernel

/-- The appendix gives 37 shape expressions, with the labels `<Schema>`, `<shapeExpr>`, ...
    `<LanguageStemExclusionList1Plus>` resolved against the BASE. -/
theorem shexr_parses : (shexrSchema.map (fun s => s.shapes.length)) = some 37 ∧
    shexrSchemaT.shapes.map ShapeExpr.id =
      (["Schema", "shapeExpr", "ShapeOr", "ShapeAnd", "ShapeNot", "NodeConstraint", "Shape",
        "ShapeExternal", "SemAct", "Annotation", "facet_holder", "numericLiteral",
        "valueSetValue", "objectValue", "Language", "IriStem", "IriStemRange", "LiteralStem",
        "LiteralStemRange", "LanguageStem", "LanguageStemRange", "Wildcard",
        "tripleExpression", "OneOf", "EachOf", "tripleExpressionList2Plus",
        "tripleExpressionList1Plus", "TripleConstraint", "IriList1Plus", "SemActList1Plus",
        "shapeExprList2Plus", "shapeExprList1Plus", "valueSetValueList1Plus",
        "AnnotationList1Plus", "IriStemExclusionList1Plus", "LiteralStemExclusionList1Plus",
        "LanguageStemExclusionList1Plus"].map (fun n => some (Label.iri ("http://www.w3.org/ns/" ++ n)))) := by
  decide +kernel

/-- The schema meets the structural requirements of Sec. 5.7 (references resolve, no
    reference cycles, negation requirement). -/
theorem shexr_requirements : (shexrSchema.map (fun s => schemaRequirements s 60)) = some true := by
  decide +kernel

/-- The `start` of the appendix is `@<http://www.w3.org/ns/Schema>` (Observation 51). -/
theorem shexr_start : (shexrSchema.bind (·.start)).isSome = true ∧
    (match shexrSchema.bind (·.start) with
     | some (.ref (.iri i)) => i == "http://www.w3.org/ns/Schema"
     | _ => false) = true := by
  decide +kernel


/-! ### The RDF form of small schemas against the appendix

Running the validator (`isValidB`, which computes completeTyping over every node and every
Shape of the 37 declarations) in the kernel on these graphs needs more memory than the
machine has, so the checks below work with typings directly.  A *correct typing*
(Sec. 5.2) that pairs `_:s` with `<Schema>` is exhibited for the RDF forms of two small
schemas; for ill-formed variants, matchesShape fails even under the universal typing (every
node of the graph paired with every Shape of the schema).  The appendix has no ShapeNot and
no EXTRA, so its dependency graph has no negative edge; that matchesShape is then monotone
in the typing (so that failure under the universal typing means failure under every typing,
and a correct typing is part of completeTyping) is the reading of 5.2 these checks rely on;
it is not proved here (see "Stated claims not proved"). -/

def sxIri (s : String) : IRI := "http://www.w3.org/ns/shex#" ++ s
def schemaLabel : Label := .iri "http://www.w3.org/ns/Schema"

/-- The Shape of a shape expression that is one. -/
def shapeOfExpr : ShapeExpr → Option Shape
  | .shape s => some s
  | _ => none

/-- The Shape `<Schema>`, `<ShapeNot>`, `<NodeConstraint>`, `<ShapeExternal>`. -/
def schemaShape : Shape := (shapeOfExpr shexrShape1).getD (.mk none none [] none [] [])
def shapeNotShape : Shape := (shapeOfExpr shexrShape5).getD (.mk none none [] none [] [])
def nodeConstraintShape : Shape := (shapeOfExpr shexrShape6).getD (.mk none none [] none [] [])
def shapeExternalShape : Shape := (shapeOfExpr shexrShape8).getD (.mk none none [] none [] [])

/-- The four Shapes used below are the declarations `<Schema>`, `<ShapeNot>`,
    `<NodeConstraint>` and `<ShapeExternal>` of the appendix (not the fallback). -/
theorem shexr_named_shapes :
    [shexrShape1, shexrShape5, shexrShape6, shexrShape8].map (fun e => (shapeOfExpr e).map Shape.id) =
      ["Schema", "ShapeNot", "NodeConstraint", "ShapeExternal"].map
        (fun n => some (some (Label.iri ("http://www.w3.org/ns/" ++ n)))) := by
  decide +kernel

/-- Every node of the graph paired with every Shape of the appendix. -/
def univTyping (g : Graph) : Typing :=
  (nodesOf g).flatMap (fun n => (Schema.allShapes shexrSchemaT).map (fun s => (n, s)))

/-- A schema with one ShapeExternal in RDF. -/
def g1 : Graph :=
  [⟨.bnode "s", rdf_type, .iri (sxIri "Schema")⟩, ⟨.bnode "s", sxIri "shapes", .iri "http://a/S"⟩,
   ⟨.iri "http://a/S", rdf_type, .iri (sxIri "ShapeExternal")⟩]

def t1 : Typing := [(.bnode "s", schemaShape), (.iri "http://a/S", shapeExternalShape)]

/-- `t1`, which types `_:s` with `<Schema>` and `<http://a/S>` with `<ShapeExternal>`, is a
    correct typing of `g1` (every pair satisfies matchesShape). -/
theorem g1_typing_correct : correctTypingB baseParams g1 shexrSchemaT 40 t1 = true := by
  decide +kernel

/-- `<Schema>` is CLOSED: with an unknown predicate on the schema node, `_:s` does not match
    `<Schema>` even under the universal typing. -/
theorem g1_closed :
    matchesShapeB baseParams (g1 ++ [⟨.bnode "s", sxIri "foo", .iri "http://a/x"⟩]) shexrSchemaT
      (univTyping (g1 ++ [⟨.bnode "s", sxIri "foo", .iri "http://a/x"⟩])) 40 (.bnode "s")
      schemaShape = false := by
  decide +kernel

/-- A shape of an unknown type: `<http://a/S>` matches none of the six Shapes that
    `<shapeExpr>` offers, under the universal typing. -/
theorem g_badtype :
    let g : Graph := [⟨.bnode "s", rdf_type, .iri (sxIri "Schema")⟩,
      ⟨.bnode "s", sxIri "shapes", .iri "http://a/S"⟩,
      ⟨.iri "http://a/S", rdf_type, .iri (sxIri "Foo")⟩]
    ([shexrShape3, shexrShape4, shexrShape5, shexrShape6, shexrShape7, shexrShape8].filterMap
      shapeOfExpr).all (fun s => !matchesShapeB baseParams g shexrSchemaT (univTyping g) 40
        (.iri "http://a/S") s) = true := by
  decide +kernel

/-- A ShapeNot of a NodeConstraint with a node kind (RDF form of `<S> NOT IRI`). -/
def g2 : Graph :=
  [⟨.bnode "s", rdf_type, .iri (sxIri "Schema")⟩, ⟨.bnode "s", sxIri "shapes", .iri "http://a/S"⟩,
   ⟨.iri "http://a/S", rdf_type, .iri (sxIri "ShapeNot")⟩,
   ⟨.iri "http://a/S", sxIri "shapeExpr", .bnode "n"⟩,
   ⟨.bnode "n", rdf_type, .iri (sxIri "NodeConstraint")⟩,
   ⟨.bnode "n", sxIri "nodeKind", .iri (sxIri "iri")⟩]

def t2 : Typing :=
  [(.bnode "s", schemaShape), (.iri "http://a/S", shapeNotShape), (.bnode "n", nodeConstraintShape)]

/-- `t2` is a correct typing of `g2`: the schema node, the ShapeNot and the nested
    NodeConstraint (which reaches `&<xsFacets>` in `<facet_holder>`) all match. -/
theorem g2_typing_correct : correctTypingB baseParams g2 shexrSchemaT 40 t2 = true := by
  decide +kernel

/-- A node kind outside the four allowed values: `_:n` does not match `<NodeConstraint>`,
    under the universal typing. -/
theorem g2_badkind :
    let g : Graph := g2.filter (fun t => t.p != sxIri "nodeKind") ++
      [⟨.bnode "n", sxIri "nodeKind", .iri (sxIri "blah")⟩]
    matchesShapeB baseParams g shexrSchemaT (univTyping g) 40 (.bnode "n")
      nodeConstraintShape = false := by
  decide +kernel

end ShExR

end Owl2Verify.SemWeb.Full.Shex
