/-!
  Owl2Verify.SemWeb.Full.Shex.Syntax

  Shape Expressions Language 2.1, Final Community Group Report 8 October 2019
  (https://shex.io/shex-semantics/ = http://shex.io/shex-semantics-20191008/).

  Part 1 of the full translation: Sec. 2 (Notation: RDF terms, graph access), Sec. 3
  (Terminology: arcsOut, arcsIn, neigh, predicates), Sec. 5.1 and Appendix A (the ShExJ
  abstract syntax: Schema, shape expressions, node constraints with all facets, value sets,
  shapes, triple expressions, semantic actions, annotations), the well-formedness rules stated
  in prose (Sec. 2.2: ids only on top-level shape expressions; arity `{2,}`; nonempty `+`
  lists), and the ShapeMap of Sec. 2.5.

  Modelling notes
  * Strings (IRIs, lexical forms, blank node identifiers, language tags) are Lean `String`s.
    String operations that the kernel cannot evaluate (`String.startsWith`) are re-implemented
    on `List Char`; one `Char` is one Unicode code point, as Sec. 5.4.4 requires.
  * JSON lists marked `[X+]?` are modelled as `List X`, the empty list standing for "absent";
    the nonemptiness of present lists is part of `Schema.wf`.
  * Shape, triple and shape expressions form one mutual nested inductive.  `deriving BEq`
    does not give a kernel-reducible equality for it, so structural equality is written by
    hand (`ShapeExpr.beq` and friends).
-/

namespace Owl2Verify.SemWeb.Full.Shex

/-! ## Sec. 2 Notation: RDF terms, triples and graphs -/

/-- Sec. 2 / RDF 1.1: an IRI is represented by its IRI string. -/
abbrev IRI := String

/-- Well-known datatype IRIs used by the specification. -/
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
def xsd_string : IRI := "http://www.w3.org/2001/XMLSchema#string"
def xsd_integer : IRI := "http://www.w3.org/2001/XMLSchema#integer"
def xsd_decimal : IRI := "http://www.w3.org/2001/XMLSchema#decimal"
def xsd_date : IRI := "http://www.w3.org/2001/XMLSchema#date"
def xsd_dateTime : IRI := "http://www.w3.org/2001/XMLSchema#dateTime"
def xsd_byte : IRI := "http://www.w3.org/2001/XMLSchema#byte"
def rdf_langString : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"
def rdf_type : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

/-- Sec. 3 Terminology, "Node: one of IRI, blank node, Literal".  A literal has a lexical
    form, a datatype IRI and, for `rdf:langString`, a language tag (RDF 1.1 Concepts 3.3). -/
inductive Term where
  | iri (s : IRI)
  | bnode (id : String)
  | literal (lex : String) (datatype : IRI) (lang : Option String)
  deriving DecidableEq, Repr

/-- Sec. 2: a literal with datatype xsd:string (`{ "value": "abc" }`). -/
def Term.str (s : String) : Term := .literal s xsd_string none
/-- Sec. 2: a language-tagged string (`{ "value": ..., "language": ... }`). -/
def Term.langStr (s l : String) : Term := .literal s rdf_langString (some l)
/-- Sec. 2: a datatyped literal (`{ "value": ..., "datatype": ... }`). -/
def Term.typed (s : String) (dt : IRI) : Term := .literal s dt none

def Term.isIri : Term → Bool | .iri _ => true | _ => false
def Term.isBnode : Term → Bool | .bnode _ => true | _ => false
def Term.isLiteral : Term → Bool | .literal .. => true | _ => false

/-- Sec. 3: "Graph: a set of Triples of (subject, predicate, object)".  Predicates are IRIs. -/
structure Triple where
  s : Term
  p : IRI
  o : Term
  deriving DecidableEq, Repr

/-- A graph is a finite set of triples, represented by a list (intended duplicate-free). -/
abbrev Graph := List Triple

/-! ## Sec. 3 Terminology: graph access functions -/

/-- Duplicate removal on lists (core Lean has no `dedup`). -/
def dedupL {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedupL as else a :: dedupL as

/-- Sec. 3: "arcsOut(G, n) is the set of triples in a graph G with subject n." -/
def arcsOut (G : Graph) (n : Term) : List Triple := G.filter (fun t => t.s == n)
/-- Sec. 3: "predicatesOut(G, n) is the set of predicates in arcsOut(G, n)." -/
def predicatesOut (G : Graph) (n : Term) : List IRI := dedupL ((arcsOut G n).map (·.p))
/-- Sec. 3: "arcsIn(G, n) is the set of triples in a graph G with object n." -/
def arcsIn (G : Graph) (n : Term) : List Triple := G.filter (fun t => t.o == n)
/-- Sec. 3: "predicatesIn(G, n) is the set of predicates in arcsIn(G, n)." -/
def predicatesIn (G : Graph) (n : Term) : List IRI := dedupL ((arcsIn G n).map (·.p))
/-- Sec. 3: "neigh(G, n) = arcsOut(G, n) ∪ arcsIn(G, n)".  Set union: a triple `n p n` is
    both an arc out and an arc in and occurs once. -/
def neigh (G : Graph) (n : Term) : List Triple := G.filter (fun t => t.s == n || t.o == n)
/-- Sec. 3: "predicates(G, n) = predicatesOut(G, n) ∪ predicatesIn(G, n)". -/
def predicates (G : Graph) (n : Term) : List IRI := dedupL ((neigh G n).map (·.p))

/-- Sec. 5.2 "a typing is a set of pairs of the form (n, s) where n is a node in G": the
    nodes of a graph (subjects and objects; predicates are IRIs, not nodes, here). -/
def nodesOf (G : Graph) : List Term := dedupL (G.flatMap (fun t => [t.s, t.o]))

/-! ## Sec. 2.2, 5.1, Appendix A: ShExJ abstract syntax -/

/-- Sec. 2.2 "shapeExprLabel = IRIREF | BNODE", "tripleExprLabel = IRIREF | BNODE". -/
inductive Label where
  | iri (s : IRI)
  | bnode (id : String)
  deriving DecidableEq, Repr

/-- Sec. 5.8 "SemAct { name:IRIREF code:STRING? }". -/
structure SemAct where
  name : IRI
  code : Option String := none
  deriving DecidableEq, Repr

/-- Sec. 5.4 "ObjectLiteral { value:STRING language:STRING? type:STRING? }". -/
structure ObjectLiteral where
  value : String
  language : Option String := none
  type : Option String := none
  deriving DecidableEq, Repr

/-- Sec. 5.4 "objectValue = IRIREF | ObjectLiteral". -/
inductive ObjectValue where
  | iri (i : IRI)
  | literal (l : ObjectLiteral)
  deriving DecidableEq, Repr

/-- The RDF term denoted by an objectValue (Sec. 2: a literal without datatype or language is
    an xsd:string, one with a language is an rdf:langString). -/
def ObjectValue.toTerm : ObjectValue → Term
  | .iri i => .iri i
  | .literal l =>
    match l.language, l.type with
    | some lt, _ => .literal l.value rdf_langString (some lt)
    | none, some dt => .literal l.value dt none
    | none, none => .literal l.value xsd_string none

/-- Sec. 5.9 "Annotation { predicate:IRIREF object:objectValue }". -/
structure Annotation where
  predicate : IRI
  object : ObjectValue
  deriving DecidableEq, Repr

/-- Sec. 5.4 nodeKind: `"iri" | "bnode" | "nonliteral" | "literal"`. -/
inductive NodeKind where
  | iri | bnode | nonliteral | literal
  deriving DecidableEq, Repr

/-- Sec. 5.4 "numericLiteral = INTEGER | DECIMAL | DOUBLE".  INTEGER is a Lean `Int`;
    DECIMAL and DOUBLE keep their lexical form (their values are a parameter, Sec. 5.4.5). -/
inductive NumericLiteral where
  | integer (i : Int)
  | decimal (lex : String)
  | double (lex : String)
  deriving DecidableEq, Repr

/-- Sec. 5.4 "xsFacet = stringFacet | numericFacet", with
    "stringFacet = (length|minlength|maxlength):INTEGER | pattern:STRING flags:STRING?" and
    "numericFacet = (mininclusive|minexclusive|maxinclusive|maxexclusive):numericLiteral
     | (totaldigits|fractiondigits):INTEGER". -/
inductive XsFacet where
  | length (v : Int)
  | minlength (v : Int)
  | maxlength (v : Int)
  | pattern (pat : String) (flags : Option String)
  | mininclusive (v : NumericLiteral)
  | minexclusive (v : NumericLiteral)
  | maxinclusive (v : NumericLiteral)
  | maxexclusive (v : NumericLiteral)
  | totaldigits (v : Int)
  | fractiondigits (v : Int)
  deriving DecidableEq, Repr

/-- Sec. 5.4 "stem:(IRIREF | Wildcard)" etc.; "Wildcard { /* empty */ }". -/
inductive StemOrWildcard where
  | stem (s : String)
  | wildcard
  deriving DecidableEq, Repr

/-- Sec. 5.4 "exclusions:[IRIREF|IriStem +]" (and the literal and language analogues):
    an exclusion is a plain value or a stem. -/
inductive Exclusion where
  | value (s : String)
  | stem (s : String)
  deriving DecidableEq, Repr

/-- Sec. 5.4 "valueSetValue = objectValue | IriStem | IriStemRange | LiteralStem |
    LiteralStemRange | Language | LanguageStem | LanguageStemRange". -/
inductive ValueSetValue where
  | objectValue (v : ObjectValue)
  | iriStem (stem : IRI)
  | iriStemRange (stem : StemOrWildcard) (exclusions : List Exclusion)
  | literalStem (stem : String)
  | literalStemRange (stem : StemOrWildcard) (exclusions : List Exclusion)
  | language (languageTag : String)
  | languageStem (stem : String)
  | languageStemRange (stem : StemOrWildcard) (exclusions : List Exclusion)
  deriving DecidableEq, Repr

/-- Sec. 5.4 "NodeConstraint { id:shapeExprLabel? nodeKind:(...)? datatype:IRIREF? xsFacet*
    values:[valueSetValue+]? }". `values = none` is "absent"; `some []` is the empty value
    set allowed by Appendix A's `[valueSetValue]?`. -/
structure NodeConstraint where
  id : Option Label := none
  nodeKind : Option NodeKind := none
  datatype : Option IRI := none
  xsFacets : List XsFacet := []
  values : Option (List ValueSetValue) := none
  deriving DecidableEq, Repr

mutual
/-- Sec. 5.3.1 "shapeExpr = ShapeOr | ShapeAnd | ShapeNot | NodeConstraint | Shape |
    ShapeExternal | shapeExprRef". -/
inductive ShapeExpr where
  /-- "ShapeOr { id:shapeExprLabel? shapeExprs:[shapeExpr{2,}] }" -/
  | shapeOr (id : Option Label) (shapeExprs : List ShapeExpr)
  /-- "ShapeAnd { id:shapeExprLabel? shapeExprs:[shapeExpr{2,}] }" -/
  | shapeAnd (id : Option Label) (shapeExprs : List ShapeExpr)
  /-- "ShapeNot { id:shapeExprLabel? shapeExpr:shapeExpr }" -/
  | shapeNot (id : Option Label) (shapeExpr : ShapeExpr)
  | nodeConstraint (nc : NodeConstraint)
  | shape (s : Shape)
  /-- "ShapeExternal { id:shapeExprLabel? }" -/
  | shapeExternal (id : Option Label)
  /-- "shapeExprRef = shapeExprLabel" -/
  | ref (l : Label)
/-- Sec. 5.5.1 "Shape { id:shapeExprLabel? closed:BOOL? extra:[IRIREF+]? expression:tripleExpr?
    semActs:[SemAct+]? annotations:[Annotation+]? }". -/
inductive Shape where
  | mk (id : Option Label) (closed : Option Bool) (extra : List IRI)
      (expression : Option TripleExpr) (semActs : List SemAct) (annotations : List Annotation)
/-- Sec. 5.5.1 "tripleExpr = EachOf | OneOf | TripleConstraint | tripleExprRef". -/
inductive TripleExpr where
  /-- "EachOf { id:tripleExprLabel? expressions:[tripleExpr{2,}] min:INTEGER? max:INTEGER?
      semActs:[SemAct+]? annotations:[Annotation+]? }" -/
  | eachOf (id : Option Label) (expressions : List TripleExpr) (min max : Option Int)
      (semActs : List SemAct) (annotations : List Annotation)
  /-- "OneOf { ... }", same members as EachOf. -/
  | oneOf (id : Option Label) (expressions : List TripleExpr) (min max : Option Int)
      (semActs : List SemAct) (annotations : List Annotation)
  /-- "TripleConstraint { id:tripleExprLabel? inverse:BOOL? predicate:IRIREF
      valueExpr:shapeExpr? min:INTEGER? max:INTEGER? semActs:[SemAct+]?
      annotations:[Annotation+]? }" -/
  | tripleConstraint (id : Option Label) (inverse : Option Bool) (predicate : IRI)
      (valueExpr : Option ShapeExpr) (min max : Option Int)
      (semActs : List SemAct) (annotations : List Annotation)
  /-- "tripleExprRef = tripleExprLabel" -/
  | ref (l : Label)
end

/-- Sec. 5.1 "Schema { startActs:[SemAct+]? start:shapeExpr? imports:[IRI+]?
    shapes:[shapeExpr+]? }"; "shapes is a mapping from shape label to shape expression". -/
structure Schema where
  startActs : List SemAct := []
  start : Option ShapeExpr := none
  imports : List IRI := []
  shapes : List ShapeExpr := []

/-! ### Accessors -/

namespace Shape
def id : Shape → Option Label | .mk i .. => i
def closed : Shape → Option Bool | .mk _ c .. => c
def extra : Shape → List IRI | .mk _ _ e .. => e
def expression : Shape → Option TripleExpr | .mk _ _ _ e .. => e
def semActs : Shape → List SemAct | .mk _ _ _ _ s _ => s
def annotations : Shape → List Annotation | .mk _ _ _ _ _ a => a
end Shape

/-- The `id` member of a shape expression (Sec. 2.2). -/
def ShapeExpr.id : ShapeExpr → Option Label
  | .shapeOr i _ | .shapeAnd i _ | .shapeNot i _ | .shapeExternal i => i
  | .nodeConstraint nc => nc.id
  | .shape s => s.id
  | .ref _ => none

/-- The `id` member of a triple expression. -/
def TripleExpr.id : TripleExpr → Option Label
  | .eachOf i .. | .oneOf i .. | .tripleConstraint i .. => i
  | .ref _ => none

/-- `min` of a triple expression, defaulting to 1 (Sec. 5.5.2: cardinality "not equal to 1"). -/
def TripleExpr.minC : TripleExpr → Int
  | .eachOf _ _ m _ _ _ | .oneOf _ _ m _ _ _ | .tripleConstraint _ _ _ _ m _ _ _ => m.getD 1
  | .ref _ => 1
/-- `max` of a triple expression, defaulting to 1; "a max of -1 is treated as unbounded". -/
def TripleExpr.maxC : TripleExpr → Int
  | .eachOf _ _ _ m _ _ | .oneOf _ _ _ m _ _ | .tripleConstraint _ _ _ _ _ m _ _ => m.getD 1
  | .ref _ => 1
def TripleExpr.semActs : TripleExpr → List SemAct
  | .eachOf _ _ _ _ s _ | .oneOf _ _ _ _ s _ | .tripleConstraint _ _ _ _ _ _ s _ => s
  | .ref _ => []
def TripleExpr.annotations : TripleExpr → List Annotation
  | .eachOf _ _ _ _ _ a | .oneOf _ _ _ _ _ a | .tripleConstraint _ _ _ _ _ _ _ a => a
  | .ref _ => []

/-! ### Structural equality (hand-written; see module note) -/

mutual
def ShapeExpr.beq : ShapeExpr → ShapeExpr → Bool
  | .shapeOr i xs, .shapeOr j ys => i == j && ShapeExpr.beqL xs ys
  | .shapeAnd i xs, .shapeAnd j ys => i == j && ShapeExpr.beqL xs ys
  | .shapeNot i x, .shapeNot j y => i == j && ShapeExpr.beq x y
  | .nodeConstraint a, .nodeConstraint b => a == b
  | .shape a, .shape b => Shape.beq a b
  | .shapeExternal i, .shapeExternal j => i == j
  | .ref a, .ref b => a == b
  | _, _ => false
def ShapeExpr.beqL : List ShapeExpr → List ShapeExpr → Bool
  | [], [] => true
  | x :: xs, y :: ys => ShapeExpr.beq x y && ShapeExpr.beqL xs ys
  | _, _ => false
def ShapeExpr.beqO : Option ShapeExpr → Option ShapeExpr → Bool
  | none, none => true
  | some x, some y => ShapeExpr.beq x y
  | _, _ => false
def Shape.beq : Shape → Shape → Bool
  | .mk i c x e s a, .mk i' c' x' e' s' a' =>
    i == i' && c == c' && x == x' && TripleExpr.beqO e e' && s == s' && a == a'
def TripleExpr.beq : TripleExpr → TripleExpr → Bool
  | .eachOf i xs mi ma s a, .eachOf i' ys mi' ma' s' a' =>
    i == i' && TripleExpr.beqL xs ys && mi == mi' && ma == ma' && s == s' && a == a'
  | .oneOf i xs mi ma s a, .oneOf i' ys mi' ma' s' a' =>
    i == i' && TripleExpr.beqL xs ys && mi == mi' && ma == ma' && s == s' && a == a'
  | .tripleConstraint i inv p v mi ma s a, .tripleConstraint i' inv' p' v' mi' ma' s' a' =>
    i == i' && inv == inv' && p == p' && ShapeExpr.beqO v v' && mi == mi' && ma == ma' &&
      s == s' && a == a'
  | .ref a, .ref b => a == b
  | _, _ => false
def TripleExpr.beqL : List TripleExpr → List TripleExpr → Bool
  | [], [] => true
  | x :: xs, y :: ys => TripleExpr.beq x y && TripleExpr.beqL xs ys
  | _, _ => false
def TripleExpr.beqO : Option TripleExpr → Option TripleExpr → Bool
  | none, none => true
  | some x, some y => TripleExpr.beq x y
  | _, _ => false
end

instance : BEq Shape := ⟨Shape.beq⟩
instance : BEq ShapeExpr := ⟨ShapeExpr.beq⟩
instance : BEq TripleExpr := ⟨TripleExpr.beq⟩

/-- Duplicate removal by a Boolean equality. -/
def dedupB {α : Type} (eq : α → α → Bool) : List α → List α
  | [] => []
  | a :: as => if as.any (eq a) then dedupB eq as else a :: dedupB eq as

/-! ### Traversals (structural, used by the schema requirements) -/

mutual
/-- Every Shape occurring anywhere in a shape expression, including Shapes nested in value
    expressions of triple constraints (Sec. 5.2 "a Shape that appears in some shape
    expression in the shapes mapping"). -/
def ShapeExpr.allShapes : ShapeExpr → List Shape
  | .shapeOr _ xs | .shapeAnd _ xs => ShapeExpr.allShapesL xs
  | .shapeNot _ x => ShapeExpr.allShapes x
  | .nodeConstraint _ | .shapeExternal _ | .ref _ => []
  | .shape s => s :: Shape.allShapes s
def ShapeExpr.allShapesL : List ShapeExpr → List Shape
  | [] => []
  | x :: xs => ShapeExpr.allShapes x ++ ShapeExpr.allShapesL xs
def Shape.allShapes : Shape → List Shape
  | .mk _ _ _ none _ _ => []
  | .mk _ _ _ (some e) _ _ => TripleExpr.allShapes e
def TripleExpr.allShapes : TripleExpr → List Shape
  | .eachOf _ xs .. | .oneOf _ xs .. => TripleExpr.allShapesL xs
  | .tripleConstraint _ _ _ none .. | .ref _ => []
  | .tripleConstraint _ _ _ (some v) .. => ShapeExpr.allShapes v
def TripleExpr.allShapesL : List TripleExpr → List Shape
  | [] => []
  | x :: xs => TripleExpr.allShapes x ++ TripleExpr.allShapesL xs
end

mutual
/-- Every triple expression occurring anywhere in a shape expression (used to resolve
    tripleExprLabels, Sec. 5.7.3, and to find labelled triple expressions). -/
def ShapeExpr.allTripleExprs : ShapeExpr → List TripleExpr
  | .shapeOr _ xs | .shapeAnd _ xs => ShapeExpr.allTripleExprsL xs
  | .shapeNot _ x => ShapeExpr.allTripleExprs x
  | .nodeConstraint _ | .shapeExternal _ | .ref _ => []
  | .shape s => Shape.allTripleExprs s
def ShapeExpr.allTripleExprsL : List ShapeExpr → List TripleExpr
  | [] => []
  | x :: xs => ShapeExpr.allTripleExprs x ++ ShapeExpr.allTripleExprsL xs
def Shape.allTripleExprs : Shape → List TripleExpr
  | .mk _ _ _ none _ _ => []
  | .mk _ _ _ (some e) _ _ => TripleExpr.allTripleExprs e
def TripleExpr.allTripleExprs : TripleExpr → List TripleExpr
  | .eachOf i xs a b c d => .eachOf i xs a b c d :: TripleExpr.allTripleExprsL xs
  | .oneOf i xs a b c d => .oneOf i xs a b c d :: TripleExpr.allTripleExprsL xs
  | .tripleConstraint i inv p none a b c d => [.tripleConstraint i inv p none a b c d]
  | .tripleConstraint i inv p (some v) a b c d =>
    .tripleConstraint i inv p (some v) a b c d :: ShapeExpr.allTripleExprs v
  | .ref l => [.ref l]
def TripleExpr.allTripleExprsL : List TripleExpr → List TripleExpr
  | [] => []
  | x :: xs => TripleExpr.allTripleExprs x ++ TripleExpr.allTripleExprsL xs
end

mutual
/-- Every shape expression occurring anywhere (the expression itself and all nested ones,
    also inside Shapes); used for the "no nested id" rule of Sec. 2.2. -/
def ShapeExpr.allShapeExprs : ShapeExpr → List ShapeExpr
  | .shapeOr i xs => .shapeOr i xs :: ShapeExpr.allShapeExprsL xs
  | .shapeAnd i xs => .shapeAnd i xs :: ShapeExpr.allShapeExprsL xs
  | .shapeNot i x => .shapeNot i x :: ShapeExpr.allShapeExprs x
  | .nodeConstraint nc => [.nodeConstraint nc]
  | .shapeExternal i => [.shapeExternal i]
  | .ref l => [.ref l]
  | .shape s => .shape s :: Shape.allShapeExprs s
def ShapeExpr.allShapeExprsL : List ShapeExpr → List ShapeExpr
  | [] => []
  | x :: xs => ShapeExpr.allShapeExprs x ++ ShapeExpr.allShapeExprsL xs
def Shape.allShapeExprs : Shape → List ShapeExpr
  | .mk _ _ _ none _ _ => []
  | .mk _ _ _ (some e) _ _ => TripleExpr.allShapeExprs e
def TripleExpr.allShapeExprs : TripleExpr → List ShapeExpr
  | .eachOf _ xs .. | .oneOf _ xs .. => TripleExpr.allShapeExprsL xs
  | .tripleConstraint _ _ _ none .. | .ref _ => []
  | .tripleConstraint _ _ _ (some v) .. => ShapeExpr.allShapeExprs v
def TripleExpr.allShapeExprsL : List TripleExpr → List ShapeExpr
  | [] => []
  | x :: xs => TripleExpr.allShapeExprs x ++ TripleExpr.allShapeExprsL xs
end

/-- Nested shape expressions strictly below a top-level one (all but the root). -/
def ShapeExpr.nested (se : ShapeExpr) : List ShapeExpr := (ShapeExpr.allShapeExprs se).drop 1

/-! ## Well-formedness of a ShExJ structure (grammar arities and prose rules) -/

mutual
/-- Grammar restrictions not expressible by the inductive type: `shapeExprs:[shapeExpr{2,}]`,
    `expressions:[tripleExpr{2,}]`, and `[X+]` (a present list is nonempty) for `extra`,
    `semActs`, `annotations`, `exclusions`. -/
def ShapeExpr.arityOk : ShapeExpr → Bool
  | .shapeOr _ xs | .shapeAnd _ xs => decide (2 ≤ xs.length) && ShapeExpr.arityOkL xs
  | .shapeNot _ x => ShapeExpr.arityOk x
  | .nodeConstraint nc =>
    nc.values.all (fun vs => vs.all (fun
      | .iriStemRange _ ex | .literalStemRange _ ex | .languageStemRange _ ex => !ex.isEmpty
      | _ => true))
  | .shapeExternal _ | .ref _ => true
  | .shape s => Shape.arityOk s
def ShapeExpr.arityOkL : List ShapeExpr → Bool
  | [] => true
  | x :: xs => ShapeExpr.arityOk x && ShapeExpr.arityOkL xs
def Shape.arityOk : Shape → Bool
  | .mk _ _ _ none _ _ => true
  | .mk _ _ _ (some e) _ _ => TripleExpr.arityOk e
def TripleExpr.arityOk : TripleExpr → Bool
  | .eachOf _ xs .. | .oneOf _ xs .. => decide (2 ≤ xs.length) && TripleExpr.arityOkL xs
  | .tripleConstraint _ _ _ none .. | .ref _ => true
  | .tripleConstraint _ _ _ (some v) .. => ShapeExpr.arityOk v
def TripleExpr.arityOkL : List TripleExpr → Bool
  | [] => true
  | x :: xs => TripleExpr.arityOk x && TripleExpr.arityOkL xs
end

/-- Sec. 2.2: "every shapeExpr nested in a schema's shapes must have an id and no other
    shapeExpr may have an id."  Read as: every top-level member of `shapes` has an id, no
    nested shape expression (and the `start` expression, if not a reference) has one. -/
def Schema.idsOk (Sch : Schema) : Bool :=
  Sch.shapes.all (fun se => se.id.isSome && (se.nested.all (fun x => x.id.isNone))) &&
  Sch.start.all (fun se => (ShapeExpr.allShapeExprs se).all (fun x => x.id.isNone))

/-- Sec. 5.1 "shapes is a mapping from shape label to shape expression": labels are unique. -/
def Schema.labelsUnique (Sch : Schema) : Bool :=
  let ls := Sch.shapes.filterMap ShapeExpr.id
  (dedupL ls).length == ls.length

/-- Every labelled triple expression of a schema. -/
def Schema.allTripleExprs (Sch : Schema) : List TripleExpr :=
  ShapeExpr.allTripleExprsL Sch.shapes ++ (Sch.start.map ShapeExpr.allTripleExprs).getD []

/-- Triple expression labels are unique (needed for `tripleExprWithId` to be a function). -/
def Schema.tripleLabelsUnique (Sch : Schema) : Bool :=
  let ls := Sch.allTripleExprs.filterMap TripleExpr.id
  (dedupL ls).length == ls.length

/-- Well-formed ShExJ schema: the conjunction of the grammar arities and the prose rules
    of Sec. 2.2 and 5.1 (nonempty startActs/imports are vacuous for `[]`). -/
def Schema.wf (Sch : Schema) : Bool :=
  ShapeExpr.arityOkL Sch.shapes && (Sch.start.all ShapeExpr.arityOk) && Sch.idsOk &&
  Sch.labelsUnique && Sch.tripleLabelsUnique

/-! ## Appendix A Terminals (recognizers on code point lists) -/

namespace Terminal

def inRange (c : Char) (lo hi : Nat) : Bool := decide (lo ≤ c.toNat) && decide (c.toNat ≤ hi)

/-- "HEX : [0-9] | [A-F] | [a-f]" -/
def isHEX (c : Char) : Bool := inRange c 48 57 || inRange c 65 70 || inRange c 97 102

/-- "PN_CHARS_BASE : [A-Z] | [a-z] | [À-Ö] | [Ø-ö] | [ø-˿] |
    [Ͱ-ͽ] | [Ϳ-῿] | [‌-‍] | [⁰-↏] | [Ⰰ-⿯] |
    [、-퟿] | [豈-﷏] | [ﷰ-�] | [က0-F]" -/
def isPN_CHARS_BASE (c : Char) : Bool :=
  inRange c 65 90 || inRange c 97 122 || inRange c 0xC0 0xD6 || inRange c 0xD8 0xF6 ||
  inRange c 0xF8 0x2FF || inRange c 0x370 0x37D || inRange c 0x37F 0x1FFF ||
  inRange c 0x200C 0x200D || inRange c 0x2070 0x218F || inRange c 0x2C00 0x2FEF ||
  inRange c 0x3001 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFFD ||
  inRange c 0x10000 0xEFFFF

/-- "PN_CHARS_U : PN_CHARS_BASE | '_'" -/
def isPN_CHARS_U (c : Char) : Bool := isPN_CHARS_BASE c || c == '_'

/-- "PN_CHARS : PN_CHARS_U | '-' | [0-9] | '·' | [̀-ͯ] | [‿-⁀]" -/
def isPN_CHARS (c : Char) : Bool :=
  isPN_CHARS_U c || c == '-' || c.isDigit || c.toNat == 0xB7 || inRange c 0x300 0x36F ||
  inRange c 0x203F 0x2040

/-- "UCHAR : '\\u' HEX HEX HEX HEX | '\\U' HEX HEX HEX HEX HEX HEX HEX HEX" -/
def isUCHAR : List Char → Bool
  | ['\\', 'u', a, b, c, d] => [a, b, c, d].all isHEX
  | ['\\', 'U', a, b, c, d, e, f, g, h] => [a, b, c, d, e, f, g, h].all isHEX
  | _ => false

/-- "IRIREF : (PN_CHARS | '.' | ':' | '/' | '\\' | '#' | '@' | '%' | '&' | UCHAR)*" (UCHAR is
    covered by the single characters, all of which are allowed). -/
def isIRIREF (s : String) : Bool :=
  s.toList.all (fun c => isPN_CHARS c || ['.', ':', '/', '\\', '#', '@', '%', '&'].contains c)

/-- "BNODE : '_:' (PN_CHARS_U | [0-9]) ((PN_CHARS | '.')* PN_CHARS)?" -/
def isBNODE (s : String) : Bool :=
  match s.toList with
  | '_' :: ':' :: c :: rest =>
    (isPN_CHARS_U c || c.isDigit) &&
    (rest.isEmpty || (rest.all (fun x => isPN_CHARS x || x == '.') &&
      (rest.getLast?.map isPN_CHARS).getD false))
  | _ => false

/-- "BOOL : "true" | "false"" -/
def isBOOL (s : String) : Bool := s == "true" || s == "false"

def digits1 (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit
def dropSign : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

/-- "INTEGER : [+-]? [0-9] +" -/
def isINTEGER (s : String) : Bool := digits1 (dropSign s.toList)

/-- "DECIMAL : [+-]? [0-9]* '.' [0-9] +" -/
def isDECIMAL (s : String) : Bool :=
  let cs := dropSign s.toList
  let ip := cs.takeWhile Char.isDigit
  match cs.drop ip.length with
  | '.' :: fp => digits1 fp
  | _ => false

/-- "EXPONENT : [eE] [+-]? [0-9]+" -/
def isEXPONENT : List Char → Bool
  | 'e' :: cs | 'E' :: cs => digits1 (dropSign cs)
  | _ => false

/-- "DOUBLE : [+-]? ([0-9] + '.' [0-9]* EXPONENT | '.' [0-9]+ EXPONENT | [0-9]+ EXPONENT)" -/
def isDOUBLE (s : String) : Bool :=
  let cs := dropSign s.toList
  let ip := cs.takeWhile Char.isDigit
  let r := cs.drop ip.length
  match r with
  | '.' :: r' =>
    let fp := r'.takeWhile Char.isDigit
    let e := r'.drop fp.length
    (if ip.isEmpty then !fp.isEmpty else true) && isEXPONENT e
  | _ => !ip.isEmpty && isEXPONENT r

def isAlpha (c : Char) : Bool := inRange c 65 90 || inRange c 97 122
def isAlnum (c : Char) : Bool := isAlpha c || c.isDigit

/-- `('-'([a-zA-Z0-9])+)*`, with fuel (the length of the input suffices). -/
def subtags : Nat → List Char → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | f + 1, '-' :: cs =>
    let t := cs.takeWhile isAlnum
    !t.isEmpty && subtags f (cs.drop t.length)
  | _ + 1, _ :: _ => false

/-- "LANGTAG : ([a-zA-Z])+('-'([a-zA-Z0-9])+)*" -/
def isLANGTAG (s : String) : Bool :=
  let cs := s.toList
  let first := cs.takeWhile isAlpha
  !first.isEmpty && subtags cs.length (cs.drop first.length)

end Terminal

/-! ## Sec. 2.5 ShapeMaps -/

/-- ShapeMap shapeLabel: a shape expression label or START (shape-map spec). -/
inductive ShapeLabelSel where
  | label (l : Label)
  | start
  deriving DecidableEq, Repr

/-- Sec. 2.5 "a fixed ShapeMap": a list of RDFnode/shapeLabel pairs. -/
abbrev FixedShapeMap := List (Term × ShapeLabelSel)

/-- Sec. 2.5 result ShapeMap status: "pass" (conformant) or "fail" (nonconformant). -/
inductive Status where
  | pass | fail
  deriving DecidableEq, Repr

/-- Sec. 2.5 result ShapeMap row: node, shape, result and an informal reason. -/
structure ResultRow where
  node : Term
  shape : ShapeLabelSel
  result : Status
  reason : Option String := none
  deriving DecidableEq, Repr

/-- Sec. 2.5: a result ShapeMap. -/
abbrev ResultShapeMap := List ResultRow

end Owl2Verify.SemWeb.Full.Shex
