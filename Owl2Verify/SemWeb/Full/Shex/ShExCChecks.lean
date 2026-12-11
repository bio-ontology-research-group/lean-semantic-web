import Owl2Verify.SemWeb.Full.Shex.ShExCExamplesE

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExCChecks

  Checks of the ShExC parser, one for the mapping rule of each production of Sec. 6 and one
  for each group of terminals, and the places where the printed grammar disagrees with the
  document's own examples (Observations 30-49).  Helpers (`exPre`, `agree`, `sch`) are in
  `ShExCExamples.lean`.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExCChecks

open ShExC ShExJ

/-! ## The productions of Sec. 6, one mapping check each

Each theorem parses a small ShExC text and compares the result with the ShExJ the mapping
rule of the document prescribes (written as JSON text, so the checks also exercise the
ShExJ reader).  `<http://a/..>` IRIs avoid the prefix machinery except where a prefix is the
point of the check. -/

/-- [1] shexDoc: the empty document and a document of directives only give the empty
    Schema. -/
theorem p1_empty : agree "" r##"{"type":"Schema"}"## = true ∧
    agree "PREFIX p: <http://a/> BASE <http://b/>" r##"{"type":"Schema"}"## = true := by
  decide +kernel

/-- [1], [7] startActions, [59] semanticActions, [60] codeDecl: "Semantic actions before the
    first shape expression declaration are startActs. After the first shape expression
    declaration, semantic actions are associated with the previous declaration." -/
theorem p1_startActs : agree
    r##"%<http://a/A>{ x %} %<http://a/B>% <http://a/S> { } %<http://a/C>{ y %}"##
    r##"{"type":"Schema","startActs":[{"type":"SemAct","name":"http://a/A","code":" x "},{"type":"SemAct","name":"http://a/B"}],"shapes":[{"type":"Shape","id":"http://a/S","semActs":[{"type":"SemAct","name":"http://a/C","code":" y "}]}]}"## = true := by
  decide +kernel

/-- [3] baseDecl, [18t] IRIREF: relative IRIs are resolved against the base (RFC 3986). -/
theorem p3_base : agree
    r##"BASE <http://a/b/c> <d> { } BASE <../e/> <f> { }"##
    (sch r##"{"type":"Shape","id":"http://a/b/d"},{"type":"Shape","id":"http://a/e/f"}"##) = true := by
  decide +kernel

/-- [4] prefixDecl and [140s] PNAME_NS: a prefix, also the empty one; a later declaration
    of the same prefix takes effect from there on. -/
theorem p4_prefix : agree
    r##"PREFIX p: <http://a/> p:S { } PREFIX : <http://b/> :T { } PREFIX p: <http://c/> p:U { }"##
    (sch r##"{"type":"Shape","id":"http://a/S"},{"type":"Shape","id":"http://b/T"},{"type":"Shape","id":"http://c/U"}"##) = true := by
  decide +kernel

/-- [4½] importDecl. -/
theorem p4h_import : agree
    r##"IMPORT <http://a/I1> IMPORT <http://a/I2> <http://a/S> { }"##
    r##"{"type":"Schema","imports":["http://a/I1","http://a/I2"],"shapes":[{"type":"Shape","id":"http://a/S"}]}"## = true := by
  decide +kernel

/-- [5] notStartAction, [6] start, [8] statement: `start` takes an inlineShapeExpression and
    may follow declarations; directives may be interleaved with declarations. -/
theorem p6_start : agree
    r##"<http://a/S> { } start = @<http://a/S> PREFIX p: <http://a/> p:T { }"##
    r##"{"type":"Schema","start":"http://a/S","shapes":[{"type":"Shape","id":"http://a/S"},{"type":"Shape","id":"http://a/T"}]}"## = true ∧
  agree "START = { }" r##"{"type":"Schema","start":{"type":"Shape"}}"## = true := by
  decide +kernel

/-- A second `start` has no counterpart in the Schema object and is rejected
    (Observation 49). -/
theorem p6_two_starts : parseShExC "start = @<http://a/S> start = @<http://a/T>" = none := by
  decide +kernel

/-- [9] shapeExprDecl: a label (IRI or blank node) and a shape expression, or EXTERNAL. -/
theorem p9_decl : agree
    r##"<http://a/S> EXTERNAL _:b1 { } _:b2 IRI"##
    (sch r##"{"type":"ShapeExternal","id":"http://a/S"},{"type":"Shape","id":"_:b1"},{"type":"NodeConstraint","id":"_:b2","nodeKind":"iri"}"##) = true := by
  decide +kernel

/-- [9]: the label has no place on a bare shape reference (Observation 36). -/
theorem p9_ref_decl : parseShExC "<http://a/S> @<http://a/T>" = none := by decide +kernel

/-- [10], [12] shapeOr: "the result is a ShapeOr object with shapeExprs containing the first
    shapeAnd followed by the ordered list from the second"; without `OR` the left shapeAnd. -/
theorem p12_or : agree
    r##"<http://a/S> IRI OR LITERAL OR BNODE"##
    (sch r##"{"type":"ShapeOr","id":"http://a/S","shapeExprs":[{"type":"NodeConstraint","nodeKind":"iri"},{"type":"NodeConstraint","nodeKind":"literal"},{"type":"NodeConstraint","nodeKind":"bnode"}]}"##) = true := by
  decide +kernel

/-- [14] shapeAnd binds tighter than shapeOr; [16] shapeNot binds tighter than AND. -/
theorem p14_and_not : agree
    r##"<http://a/S> IRI OR NOT LITERAL AND BNODE"##
    (sch r##"{"type":"ShapeOr","id":"http://a/S","shapeExprs":[{"type":"NodeConstraint","nodeKind":"iri"},{"type":"ShapeAnd","shapeExprs":[{"type":"ShapeNot","shapeExpr":{"type":"NodeConstraint","nodeKind":"literal"}},{"type":"NodeConstraint","nodeKind":"bnode"}]}]}"##) = true := by
  decide +kernel

/-- [11], [13], [15], [17] the inline variants (value expressions of triple constraints):
    OR, AND and NOT. -/
theorem p13_inline : agree
    r##"<http://a/S> { <http://a/p> IRI OR NOT LITERAL AND BNODE }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"TripleConstraint","predicate":"http://a/p","valueExpr":{"type":"ShapeOr","shapeExprs":[{"type":"NodeConstraint","nodeKind":"iri"},{"type":"ShapeAnd","shapeExprs":[{"type":"ShapeNot","shapeExpr":{"type":"NodeConstraint","nodeKind":"literal"}},{"type":"NodeConstraint","nodeKind":"bnode"}]}]}}}"##) = true := by
  decide +kernel

/-- [18], [20] shapeAtom: a node constraint with a shape reference or definition gives a
    ShapeAnd of the node constraint and the shapeOrRef, nc first, in either source order
    (Observation 37). -/
theorem p18_atoms : agree
    r##"<http://a/S> IRI @<http://a/T>"##
    (sch r##"{"type":"ShapeAnd","id":"http://a/S","shapeExprs":[{"type":"NodeConstraint","nodeKind":"iri"},"http://a/T"]}"##) = true ∧
  agree r##"<http://a/S> @<http://a/T> IRI"##
    (sch r##"{"type":"ShapeAnd","id":"http://a/S","shapeExprs":[{"type":"NodeConstraint","nodeKind":"iri"},"http://a/T"]}"##) = true ∧
  agree r##"<http://a/S> BNODE { }"##
    (sch r##"{"type":"ShapeAnd","id":"http://a/S","shapeExprs":[{"type":"NodeConstraint","nodeKind":"bnode"},{"type":"Shape"}]}"##) = true ∧
  agree r##"<http://a/S> { } IRI"##
    (sch r##"{"type":"ShapeAnd","id":"http://a/S","shapeExprs":[{"type":"NodeConstraint","nodeKind":"iri"},{"type":"Shape"}]}"##) = true := by
  decide +kernel

/-- [18]: "If the "(" shapeExpression ")" production matches, the result is the result of
    shapeExpression"; "If the "." production matches, the result is an empty shape". -/
theorem p18_paren_dot : agree
    r##"<http://a/S> (IRI OR LITERAL) AND ."##
    (sch r##"{"type":"ShapeAnd","id":"http://a/S","shapeExprs":[{"type":"ShapeOr","shapeExprs":[{"type":"NodeConstraint","nodeKind":"iri"},{"type":"NodeConstraint","nodeKind":"literal"}]},{"type":"Shape"}]}"##) = true := by
  decide +kernel

/-- [19] shapeAtomNoRef (referenced by no production, Observation 44): it accepts a shape
    definition with a node constraint, like [18]'s third alternative without the reference. -/
theorem p19_noref :
    (match lex "{ } IRI" with
     | some toks => (((shapeAtomNoRef 100).run { toks := toks }).map (fun r => r.2.toks.length))
     | none => none) = some 0 := by
  decide +kernel

/-- [21]-[23] shapeOrRef / shapeRef: the four spellings of a reference, `@<iri>`, `@p:l`,
    `@p:` (ATPNAME_NS) and `@_:b`. -/
theorem p23_refs : agree
    r##"<http://a/S> { <http://a/p1> @<http://a/T> ; <http://a/p2> @ex:T ; <http://a/p3> @ex: ; <http://a/p4> @_:b }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"EachOf","expressions":[{"type":"TripleConstraint","predicate":"http://a/p1","valueExpr":"http://a/T"},{"type":"TripleConstraint","predicate":"http://a/p2","valueExpr":"http://schema.example/#T"},{"type":"TripleConstraint","predicate":"http://a/p3","valueExpr":"http://schema.example/#"},{"type":"TripleConstraint","predicate":"http://a/p4","valueExpr":"_:b"}]}}"##) = true := by
  decide +kernel

/-- [24] litNodeConstraint: `LITERAL xsFacet*`, `datatype xsFacet*`, `valueSet xsFacet*`,
    `numericFacet+`. -/
theorem p24_lit : agree
    r##"<http://a/S> { <http://a/p1> LITERAL MINLENGTH 2 /x/ ; <http://a/p2> xsd:string LENGTH 3 ; <http://a/p3> [ex:a] MAXLENGTH 9 ; <http://a/p4> MININCLUSIVE 1 TOTALDIGITS 3 }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"EachOf","expressions":[{"type":"TripleConstraint","predicate":"http://a/p1","valueExpr":{"type":"NodeConstraint","nodeKind":"literal","minlength":2,"pattern":"x"}},{"type":"TripleConstraint","predicate":"http://a/p2","valueExpr":{"type":"NodeConstraint","datatype":"http://www.w3.org/2001/XMLSchema#string","length":3}},{"type":"TripleConstraint","predicate":"http://a/p3","valueExpr":{"type":"NodeConstraint","values":["http://schema.example/#a"],"maxlength":9}},{"type":"TripleConstraint","predicate":"http://a/p4","valueExpr":{"type":"NodeConstraint","mininclusive":1,"totaldigits":3}}]}}"##) = true := by
  decide +kernel

/-- [25], [26] nonLitNodeConstraint and nonLiteralKind: IRI, BNODE and NONLITERAL with
    string facets, and string facets alone. -/
theorem p25_nonlit : agree
    r##"<http://a/S> { <http://a/p1> IRI MINLENGTH 1 ; <http://a/p2> BNODE ; <http://a/p3> NONLITERAL /a/i ; <http://a/p4> LENGTH 4 MAXLENGTH 9 /b/s }"##
    (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"EachOf","expressions":[{"type":"TripleConstraint","predicate":"http://a/p1","valueExpr":{"type":"NodeConstraint","nodeKind":"iri","minlength":1}},{"type":"TripleConstraint","predicate":"http://a/p2","valueExpr":{"type":"NodeConstraint","nodeKind":"bnode"}},{"type":"TripleConstraint","predicate":"http://a/p3","valueExpr":{"type":"NodeConstraint","nodeKind":"nonliteral","pattern":"a","flags":"i"}},{"type":"TripleConstraint","predicate":"http://a/p4","valueExpr":{"type":"NodeConstraint","length":4,"maxlength":9,"pattern":"b","flags":"s"}}]}}"##) = true := by
  decide +kernel

/-- [27]-[32] the facets, all ten: LENGTH, MINLENGTH, MAXLENGTH, REGEXP, MININCLUSIVE,
    MINEXCLUSIVE, MAXINCLUSIVE, MAXEXCLUSIVE (INTEGER, DECIMAL and DOUBLE operands),
    TOTALDIGITS, FRACTIONDIGITS. -/
theorem p27_facets : agree
    r##"<http://a/S> LITERAL LENGTH 1 MINLENGTH 2 MAXLENGTH 3 /p/mi MININCLUSIVE 4 MINEXCLUSIVE 5.5 MAXINCLUSIVE 6e1 MAXEXCLUSIVE -7 TOTALDIGITS 8 FRACTIONDIGITS 9"##
    (sch r##"{"type":"NodeConstraint","id":"http://a/S","nodeKind":"literal","length":1,"minlength":2,"maxlength":3,"pattern":"p","flags":"mi","mininclusive":4,"minexclusive":5.5,"maxinclusive":6e1,"maxexclusive":-7,"totaldigits":8,"fractiondigits":9}"##) = true := by
  decide +kernel

/-- [33] shapeDefinition: CLOSED (once or more is true), several EXTRA sets merged, the
    triple expression, annotations and semantic actions. -/
theorem p33_shape : agree
    r##"<http://a/S> CLOSED EXTRA <http://a/p> <http://a/q> CLOSED EXTRA a <http://a/p> { <http://a/p> . } // <http://a/c> "x" %<http://a/A>%"##
    (sch r##"{"type":"Shape","id":"http://a/S","closed":true,"extra":["http://a/p","http://a/q","http://www.w3.org/1999/02/22-rdf-syntax-ns#type"],"expression":{"type":"TripleConstraint","predicate":"http://a/p"},"semActs":[{"type":"SemAct","name":"http://a/A"}],"annotations":[{"type":"Annotation","predicate":"http://a/c","object":{"value":"x"}}]}"##) = true := by
  decide +kernel

/-- [33], [34]: without CLOSED the `closed` member is absent; `{ }` has no expression. -/
theorem p33_open : agree r##"<http://a/S> { }"## (sch r##"{"type":"Shape","id":"http://a/S"}"##) = true := by
  decide +kernel

end ShExCChecks

end Owl2Verify.SemWeb.Full.Shex
