import Owl2Verify.SemWeb.Full.ShaclFull.Examples

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.ShaclShacl

  SHACL 2017, Appendix C "SHACL Shapes to Validate Shapes Graphs" (shsh:), transcribed in
  full as triples: the list shapes (shsh:ListShape, shsh:ListNodeShape), the path shapes
  (_:PathPath, shsh:PathShape, shsh:PathNodeShape, shsh:PathListWithAtLeast2Members), and
  (completion pass, December 2026) shsh:ShapeShape, shsh:NodeShapeShape,
  shsh:PropertyShapeShape, shsh:ShapesListShape, shsh:ShapesGraphShape,
  shsh:EntailmentShape and the sh:declare of the graph node shsh:.  Only the annotation
  triples (rdfs:label, rdfs:comment, rdfs:seeAlso), which no SHACL processor evaluates
  (2.3.2), are left out; blank nodes get explicit labels; the duplicated objects of
  sh:targetSubjectsOf in the Turtle text (sh:qualifiedValueShape and
  sh:qualifiedValueShapesDisjoint are each listed twice) are one triple each, as in any RDF
  graph.

  Running the transcribed part with the full validator checks the translation on the
  document's most intricate paths (a zero-or-more path over an alternative of sequences) and
  compares it with the direct path syntax rules.
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull.Examples

open Owl2Verify.SemWeb.Full.ShaclFull

def shsh (l : String) : Term := .iri ("http://www.w3.org/ns/shacl-shacl#" ++ l)

/-- shsh:ListShape and shsh:ListNodeShape. -/
def listShapes : Graph :=
  [ a (shsh "ListShape") (sh "NodeShape"), tr (shsh "ListShape") (sh "property") (b "lp"),
    tr (b "lp") (sh "path") (b "lpz"), tr (b "lpz") (sh "zeroOrMorePath") (rdf "rest"),
    tr (b "lp") (sh "hasValue") (rdf "nil"), tr (b "lp") (sh "node") (shsh "ListNodeShape"),
    a (shsh "ListNodeShape") (sh "NodeShape") ] ++
  withList (shsh "ListNodeShape") (sh "or") "lnor" [b "lnA", b "lnB"] ++
  [ tr (b "lnA") (sh "hasValue") (rdf "nil"),
    tr (b "lnA") (sh "property") (b "a1"), tr (b "a1") (sh "path") (rdf "first"), tr (b "a1") (sh "maxCount") (intLit 0),
    tr (b "lnA") (sh "property") (b "a2"), tr (b "a2") (sh "path") (rdf "rest"), tr (b "a2") (sh "maxCount") (intLit 0),
    tr (b "lnB") (sh "not") (b "bn"), tr (b "bn") (sh "hasValue") (rdf "nil"),
    tr (b "lnB") (sh "property") (b "b1"), tr (b "b1") (sh "path") (rdf "first"),
    tr (b "b1") (sh "maxCount") (intLit 1), tr (b "b1") (sh "minCount") (intLit 1),
    tr (b "lnB") (sh "property") (b "b2"), tr (b "b2") (sh "path") (rdf "rest"),
    tr (b "b2") (sh "maxCount") (intLit 1), tr (b "b2") (sh "minCount") (intLit 1) ]

/-- A blank node path shape of PathNodeShape's sh:xone list: blank node, closed, one value for
    the path predicate `q`. -/
def closedPathMember (m q : String) : Graph :=
  [ tr (b m) (sh "nodeKind") (sh "BlankNode"), tr (b m) (sh "closed") trueT,
    tr (b m) (sh "property") (b (m ++ "p")), tr (b (m ++ "p")) (sh "path") (sh q),
    tr (b (m ++ "p")) (sh "minCount") (intLit 1), tr (b (m ++ "p")) (sh "maxCount") (intLit 1) ]

/-- _:PathPath, shsh:PathShape, shsh:PathNodeShape, shsh:PathListWithAtLeast2Members. -/
def pathShapes : Graph :=
  -- _:PathPath sh:alternativePath ( ( [sh:zeroOrMorePath rdf:rest] rdf:first )
  --   ( sh:alternativePath [sh:zeroOrMorePath rdf:rest] rdf:first ) sh:inversePath
  --   sh:zeroOrMorePath sh:oneOrMorePath sh:zeroOrOnePath )
  withList (b "PathPath") (sh "alternativePath") "ppalt"
    [b "seq1_0", b "seq2_0", sh "inversePath", sh "zeroOrMorePath", sh "oneOrMorePath", sh "zeroOrOnePath"] ++
  (mkList "seq1_" [b "zr1", rdf "first"]).2 ++ [tr (b "zr1") (sh "zeroOrMorePath") (rdf "rest")] ++
  (mkList "seq2_" [sh "alternativePath", b "zr2", rdf "first"]).2 ++ [tr (b "zr2") (sh "zeroOrMorePath") (rdf "rest")] ++
  [ a (shsh "PathShape") (sh "NodeShape"), tr (shsh "PathShape") (sh "property") (b "pp"),
    tr (b "pp") (sh "path") (b "ppz"), tr (b "ppz") (sh "zeroOrMorePath") (b "PathPath"),
    tr (b "pp") (sh "node") (shsh "PathNodeShape") ] ++
  withList (shsh "PathNodeShape") (sh "xone") "pnx" [b "m1", b "m2", b "m3", b "m4", b "m5", b "m6", b "m7"] ++
  [ tr (b "m1") (sh "nodeKind") (sh "IRI"),
    tr (b "m2") (sh "nodeKind") (sh "BlankNode"), tr (b "m2") (sh "node") (shsh "PathListWithAtLeast2Members") ] ++
  closedPathMember "m3" "alternativePath" ++
  [ tr (b "m3p") (sh "node") (shsh "PathListWithAtLeast2Members") ] ++
  closedPathMember "m4" "inversePath" ++ closedPathMember "m5" "zeroOrMorePath" ++
  closedPathMember "m6" "oneOrMorePath" ++ closedPathMember "m7" "zeroOrOnePath" ++
  [ a (shsh "PathListWithAtLeast2Members") (sh "NodeShape"),
    tr (shsh "PathListWithAtLeast2Members") (sh "node") (shsh "ListShape"),
    tr (shsh "PathListWithAtLeast2Members") (sh "property") (b "l2"),
    tr (b "l2") (sh "path") (b "l2p"), tr (b "l2p") (sh "oneOrMorePath") (rdf "rest"),
    tr (b "l2") (sh "minCount") (intLit 2) ]

/-- Validate the path nodes `ps` of `G` with shsh:PathShape (data graph = `G`, as when a
    shapes graph is validated by SHACL-SHACL).  The path nodes are made objects of sh:path and
    targeted with sh:targetObjectsOf sh:path (a blank node may not be a value of
    sh:targetNode, rule targetNode-nodeKind). -/
def checkPaths (G : Graph) (ps : List Term) : Outcome ValidationReport :=
  validate P0 (G ++ ps.map (fun p => tr (ex "holder") (sh "path") p))
    (listShapes ++ pathShapes ++
     [tr (ex "T") (sh "targetObjectsOf") (sh "path"), tr (ex "T") (sh "node") (shsh "PathShape")])

/-- The transcribed SHACL-SHACL fragment is well-formed and not recursive. -/
theorem shaclShacl_wellFormed :
    wellFormed P0 (listShapes ++ pathShapes) = true ∧ hasRecursiveShape false (listShapes ++ pathShapes) = false := by
  decide +kernel

/-- shsh:ListShape accepts the list ( ex:a ex:b ) and rejects a list node with two
    rdf:first values. -/
theorem shaclShacl_lists :
    conformsOK (validate P0 (tr (ex "holder") (ex "list") (b "l0") :: (mkList "l" [ex "a", ex "b"]).2)
      (listShapes ++ [tr (ex "T") (sh "targetObjectsOf") (ex "list"), tr (ex "T") (sh "node") (shsh "ListShape")])) = true ∧
    conformsOK (validate P0 (tr (ex "holder") (ex "list") (b "l0") :: (mkList "l" [ex "a", ex "b"]).2 ++
        [tr (b "l0") (rdf "first") (ex "c")])
      (listShapes ++ [tr (ex "T") (sh "targetObjectsOf") (ex "list"), tr (ex "T") (sh "node") (shsh "ListShape")])) = false := by
  decide +kernel

/-- shsh:PathShape agrees with the path syntax rules of 2.3.1 on the document's example paths
    (accepted) and on a node with two path triples and a one-member list (rejected). -/
theorem shaclShacl_paths :
    conformsOK (checkPaths pathGraph [ex "parent", b "inv", b "sq0", b "tc0", b "alt"]) = true ∧
    conformsOK (checkPaths pathGraph [b "two"]) = false ∧
    conformsOK (checkPaths pathGraph [b "one0"]) = false := by decide +kernel

/-- Appendix C is a subset of the syntax rules: shsh:PathShape accepts the self-referencing
    path [ sh:inversePath _:loop ] that the rule path-non-recursive (2.3.1) rejects. -/
theorem shaclShacl_misses_path_recursion :
    conformsOK (checkPaths pathGraph [b "loop"]) = true ∧ wfPath pathGraph (b "loop") = false := by
  decide +kernel

/-! ## Completion pass: the rest of Appendix C -/

/-- The graph node shsh: with its sh:declare (5.2.1 prefix declaration), Appendix C lines
    "shsh: ... sh:declare [ sh:prefix "shsh" ; sh:namespace "http://www.w3.org/ns/shacl-shacl#" ]". -/
def shshHeader : Graph :=
  [ tr (.iri "http://www.w3.org/ns/shacl-shacl#") (sh "declare") (b "shdecl"),
    tr (b "shdecl") (sh "prefix") (strLit "shsh"),
    tr (b "shdecl") (sh "namespace") (strLit "http://www.w3.org/ns/shacl-shacl#") ]

/-- One `sh:property [ sh:path path ; ... ]` of shape `s`, blank node `id`. -/
def propOf (s : Term) (id : String) (path : Term) (cs : List (Term × Term)) : Graph :=
  tr s (sh "property") (b id) :: tr (b id) (sh "path") path :: cs.map (fun c => tr (b id) c.1 c.2)

/-- `ShapeShape` abbreviation. -/
def SS : Term := shsh "ShapeShape"

/-- The 37 distinct objects of sh:targetSubjectsOf of shsh:ShapeShape, in the order of the
    Turtle text ("sh:targetSubjectsOf sh:targetClass, sh:targetNode, sh:targetObjectsOf,
    sh:targetSubjectsOf ; sh:targetSubjectsOf sh:and, sh:class, ... sh:xone"). -/
def shapeShapeSubjectsOf : List String :=
  [ "targetClass", "targetNode", "targetObjectsOf", "targetSubjectsOf",
    "and", "class", "closed", "datatype", "disjoint", "equals", "flags", "hasValue",
    "ignoredProperties", "in", "languageIn", "lessThan", "lessThanOrEquals", "maxCount", "maxExclusive",
    "maxInclusive", "maxLength", "minCount", "minExclusive", "minInclusive", "minLength", "node", "nodeKind",
    "not", "or", "pattern", "property", "qualifiedMaxCount", "qualifiedMinCount", "qualifiedValueShape",
    "qualifiedValueShapesDisjoint", "uniqueLang", "xone" ]

/-- shsh:ShapeShape, targets and its first constraints (xone of node / property shape shape,
    target node kinds, implicit-targetClass-nodeKind). -/
def shapeShapeHead : Graph :=
  [ a SS (sh "NodeShape"),
    tr SS (sh "targetClass") (sh "NodeShape"), tr SS (sh "targetClass") (sh "PropertyShape") ] ++
  shapeShapeSubjectsOf.map (fun p => tr SS (sh "targetSubjectsOf") (sh p)) ++
  [ tr SS (sh "targetObjectsOf") (sh "node"),                  -- node-node
    tr SS (sh "targetObjectsOf") (sh "not"),                   -- not-node
    tr SS (sh "targetObjectsOf") (sh "property"),              -- property-node
    tr SS (sh "targetObjectsOf") (sh "qualifiedValueShape") ] ++ -- qualifiedValueShape-node
  withList SS (sh "xone") "ssx" [shsh "NodeShapeShape", shsh "PropertyShapeShape"] ++
  propOf SS "tN" (sh "targetNode") [(sh "nodeKind", sh "IRIOrLiteral")] ++        -- targetNode-nodeKind
  propOf SS "tC" (sh "targetClass") [(sh "nodeKind", sh "IRI")] ++                -- targetClass-nodeKind
  propOf SS "tS" (sh "targetSubjectsOf") [(sh "nodeKind", sh "IRI")] ++           -- targetSubjectsOf-nodeKind
  propOf SS "tO" (sh "targetObjectsOf") [(sh "nodeKind", sh "IRI")] ++            -- targetObjectsOf-nodeKind
  -- sh:or ( [ sh:not [ sh:class rdfs:Class ; sh:or ( [ sh:class sh:NodeShape ]
  --   [ sh:class sh:PropertyShape ] ) ] ] [ sh:nodeKind sh:IRI ] )   # implicit-targetClass-nodeKind
  withList SS (sh "or") "itor" [b "it1", b "it2"] ++
  [ tr (b "it1") (sh "not") (b "itn"), tr (b "itn") (sh "class") (rdfs "Class") ] ++
  withList (b "itn") (sh "or") "itnor" [b "itc1", b "itc2"] ++
  [ tr (b "itc1") (sh "class") (sh "NodeShape"), tr (b "itc2") (sh "class") (sh "PropertyShape"),
    tr (b "it2") (sh "nodeKind") (sh "IRI") ]

/-- The remaining property constraints of shsh:ShapeShape, in the order of the text. -/
def shapeShapeProps : Graph :=
  let i1 : Term := intLit 1
  let L : Term := shsh "ListShape"
  propOf SS "sev" (sh "severity") [(sh "maxCount", i1), (sh "nodeKind", sh "IRI")] ++
  propOf SS "msg" (sh "message") [] ++
    withList (b "msg") (sh "or") "msgor" [b "msgS", b "msgL"] ++
    [ tr (b "msgS") (sh "datatype") (.iri (xsd "string")), tr (b "msgL") (sh "datatype") (rdf "langString") ] ++
  propOf SS "dea" (sh "deactivated") [(sh "maxCount", i1)] ++
    withList (b "dea") (sh "in") "deain" [trueT, falseT] ++
  propOf SS "and" (sh "and") [(sh "node", L)] ++
  propOf SS "cls" (sh "class") [(sh "nodeKind", sh "IRI")] ++
  propOf SS "clo" (sh "closed") [(sh "datatype", .iri (xsd "boolean")), (sh "maxCount", i1)] ++
  propOf SS "ign" (sh "ignoredProperties") [(sh "node", L), (sh "maxCount", i1)] ++
  -- sh:path ( sh:ignoredProperties [ sh:zeroOrMorePath rdf:rest ] rdf:first )
  propOf SS "ignm" (b "ignp0") [(sh "nodeKind", sh "IRI")] ++
    (mkList "ignp" [sh "ignoredProperties", b "ignz", rdf "first"]).2 ++
    [ tr (b "ignz") (sh "zeroOrMorePath") (rdf "rest") ] ++
  propOf SS "dt" (sh "datatype") [(sh "nodeKind", sh "IRI"), (sh "maxCount", i1)] ++
  propOf SS "dis" (sh "disjoint") [(sh "nodeKind", sh "IRI")] ++
  propOf SS "eq" (sh "equals") [(sh "nodeKind", sh "IRI")] ++
  propOf SS "in" (sh "in") [(sh "maxCount", i1), (sh "node", L)] ++
  propOf SS "lin" (sh "languageIn") [(sh "maxCount", i1), (sh "node", L)] ++
  propOf SS "linm" (b "linp0") [(sh "datatype", .iri (xsd "string"))] ++
    (mkList "linp" [sh "languageIn", b "linz", rdf "first"]).2 ++
    [ tr (b "linz") (sh "zeroOrMorePath") (rdf "rest") ] ++
  propOf SS "lt" (sh "lessThan") [(sh "nodeKind", sh "IRI")] ++
  propOf SS "lte" (sh "lessThanOrEquals") [(sh "nodeKind", sh "IRI")] ++
  propOf SS "maxC" (sh "maxCount") [(sh "datatype", .iri (xsd "integer")), (sh "maxCount", i1)] ++
  propOf SS "maxE" (sh "maxExclusive") [(sh "maxCount", i1), (sh "nodeKind", sh "Literal")] ++
  propOf SS "maxI" (sh "maxInclusive") [(sh "maxCount", i1), (sh "nodeKind", sh "Literal")] ++
  propOf SS "maxL" (sh "maxLength") [(sh "datatype", .iri (xsd "integer")), (sh "maxCount", i1)] ++
  propOf SS "minC" (sh "minCount") [(sh "datatype", .iri (xsd "integer")), (sh "maxCount", i1)] ++
  propOf SS "minE" (sh "minExclusive") [(sh "maxCount", i1), (sh "nodeKind", sh "Literal")] ++
  propOf SS "minI" (sh "minInclusive") [(sh "maxCount", i1), (sh "nodeKind", sh "Literal")] ++
  propOf SS "minL" (sh "minLength") [(sh "datatype", .iri (xsd "integer")), (sh "maxCount", i1)] ++
  propOf SS "nk" (sh "nodeKind") [(sh "maxCount", i1)] ++
    withList (b "nk") (sh "in") "nkin" [sh "BlankNode", sh "IRI", sh "Literal", sh "BlankNodeOrIRI",
      sh "BlankNodeOrLiteral", sh "IRIOrLiteral"] ++
  propOf SS "or" (sh "or") [(sh "node", L)] ++
  propOf SS "pat" (sh "pattern") [(sh "datatype", .iri (xsd "string")), (sh "maxCount", i1)] ++
  propOf SS "fl" (sh "flags") [(sh "datatype", .iri (xsd "string")), (sh "maxCount", i1)] ++
  propOf SS "qmax" (sh "qualifiedMaxCount") [(sh "datatype", .iri (xsd "integer")), (sh "maxCount", i1)] ++
  propOf SS "qmin" (sh "qualifiedMinCount") [(sh "datatype", .iri (xsd "integer")), (sh "maxCount", i1)] ++
  propOf SS "qvs" (sh "qualifiedValueShape") [(sh "maxCount", i1)] ++
  propOf SS "qvsd" (sh "qualifiedValueShapesDisjoint") [(sh "datatype", .iri (xsd "boolean")), (sh "maxCount", i1)] ++
  propOf SS "ul" (sh "uniqueLang") [(sh "datatype", .iri (xsd "boolean")), (sh "maxCount", i1)] ++
  propOf SS "xo" (sh "xone") [(sh "node", L)]

/-- shsh:NodeShapeShape, shsh:PropertyShapeShape, shsh:ShapesListShape,
    shsh:ShapesGraphShape, shsh:EntailmentShape. -/
def otherShapes : Graph :=
  let NS := shsh "NodeShapeShape"
  let PS := shsh "PropertyShapeShape"
  let SL := shsh "ShapesListShape"
  let z : Term := intLit 0
  [ a NS (sh "NodeShape"), tr NS (sh "targetObjectsOf") (sh "node") ] ++   -- node-node
  propOf NS "n1" (sh "path") [(sh "maxCount", z)] ++                       -- NodeShape-path-maxCount
  propOf NS "n2" (sh "lessThan") [(sh "maxCount", z)] ++                   -- lessThan-scope
  propOf NS "n3" (sh "lessThanOrEquals") [(sh "maxCount", z)] ++           -- lessThanOrEquals-scope
  propOf NS "n4" (sh "maxCount") [(sh "maxCount", z)] ++                   -- maxCount-scope
  propOf NS "n5" (sh "minCount") [(sh "maxCount", z)] ++                   -- minCount-scope
  propOf NS "n6" (sh "qualifiedValueShape") [(sh "maxCount", z)] ++        -- qualifiedValueShape-scope
  propOf NS "n7" (sh "uniqueLang") [(sh "maxCount", z)] ++                 -- uniqueLang-scope
  [ a PS (sh "NodeShape"), tr PS (sh "targetObjectsOf") (sh "property") ] ++ -- property-node
  propOf PS "p1" (sh "path") [(sh "maxCount", intLit 1), (sh "minCount", intLit 1),
    (sh "node", shsh "PathShape")] ++                                      -- path-maxCount, PropertyShape-path-minCount, path-node
  [ a SL (sh "NodeShape"), tr SL (sh "targetObjectsOf") (sh "and"),       -- and-members-node
    tr SL (sh "targetObjectsOf") (sh "or"), tr SL (sh "targetObjectsOf") (sh "xone") ] ++
  -- sh:path ( [ sh:zeroOrMorePath rdf:rest ] rdf:first ) ; sh:node shsh:ShapeShape
  propOf SL "sl" (b "slp0") [(sh "node", SS)] ++
    (mkList "slp" [b "slz", rdf "first"]).2 ++ [ tr (b "slz") (sh "zeroOrMorePath") (rdf "rest") ] ++
  [ a (shsh "ShapesGraphShape") (sh "NodeShape"),
    tr (shsh "ShapesGraphShape") (sh "targetObjectsOf") (sh "shapesGraph"),
    tr (shsh "ShapesGraphShape") (sh "nodeKind") (sh "IRI"),              -- shapesGraph-nodeKind
    a (shsh "EntailmentShape") (sh "NodeShape"),
    tr (shsh "EntailmentShape") (sh "targetObjectsOf") (sh "entailment"),
    tr (shsh "EntailmentShape") (sh "nodeKind") (sh "IRI") ]               -- entailment-nodeKind

/-- The complete SHACL-SHACL shapes graph of Appendix C (annotations left out). -/
def shaclShaclGraph : Graph :=
  shshHeader ++ listShapes ++ shapeShapeHead ++ shapeShapeProps ++ otherShapes ++ pathShapes

/-- Validate a shapes graph `G` (as data graph) with SHACL-SHACL; the syntax check of the
    SHACL-SHACL graph itself is done once, in `shaclShaclFull_wellFormed`. -/
def shshValidate (G : Graph) : Outcome ValidationReport := validate P0 G shaclShaclGraph false


end Owl2Verify.SemWeb.Full.ShaclFull.Examples
