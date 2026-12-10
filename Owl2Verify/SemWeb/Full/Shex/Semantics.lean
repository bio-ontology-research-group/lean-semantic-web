import Owl2Verify.SemWeb.Full.Shex.Syntax

/-!
  Owl2Verify.SemWeb.Full.Shex.Semantics

  Part 2 of the ShEx 2.1 translation: parameters (Sec. 5.3.2 ShapeExternal, 5.4.3 datatypes,
  5.4.4 regular expressions, 5.4.5 numeric values, 5.8.1 semActsSatisfied), node constraints
  (Sec. 5.4: satisfies2 / nodeSatisfies for every kind, nodeIn, value sets with stems,
  ranges, wildcards and exclusions), label lookup and reference closures (Sec. 5.7.2, 5.7.3),
  atomic triple constraints (Sec. 5.7.4), `satisfies` (Sec. 5.3.2), `matches` (Sec. 5.5.2)
  both as the declarative `Prop` (existential over partitions) and as an executable search,
  and `matchesShape` (Sec. 5.5.2: matched / remainder / outs / matchables / unmatchables,
  CLOSED and EXTRA).

  Fuel.  Shape expression references and triple expression references are followed by
  lookup, and the schema requirements (Sec. 5.7.2, 5.7.3) forbid reference cycles, so the
  recursion is finite for valid schemas but not structurally.  Every function that follows a
  reference takes a `fuel : Nat` and fails (`false` / `False`) when it runs out.  Fuel
  larger than the number of labels of the schema plus one is always enough for schemas meeting
  the reference requirements (not proved here; see the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.Shex

/-! ## Small list and string helpers (kernel-reducible) -/

/-- `fn:starts-with(s, st)` on code point lists. -/
def startsWithL : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && startsWithL xs ys

/-- `fn:starts-with` on strings. -/
def startsWith (s st : String) : Bool := startsWithL s.toList st.toList

/-- ASCII lower-casing of a character (RFC 4647 matching is ASCII case-insensitive). -/
def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def lowerL (s : String) : List Char := s.toList.map lowerAscii

/-- All ways to split a list into a chosen part and the rest, keeping order (2^n pairs). -/
def splits2 {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => (splits2 xs).flatMap (fun ab => [(x :: ab.1, ab.2), (ab.1, x :: ab.2)])

/-- Insert `x` into each block of a partition in turn. -/
def insertEach {α : Type} (x : α) : List (List α) → List (List (List α))
  | [] => []
  | b :: bs => ((x :: b) :: bs) :: (insertEach x bs).map (b :: ·)

/-- All partitions of a list into nonempty blocks (Bell-number many). -/
def setPartitions {α : Type} : List α → List (List (List α))
  | [] => [[]]
  | x :: xs => (setPartitions xs).flatMap (fun P => ([x] :: P) :: insertEach x P)

/-- Iterate a function `k` times. -/
def iterateN {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | k + 1, a => iterateN f k (f a)

/-! ## Parameters -/

/-- SPARQL 1.1 Sec. 17.1 operand data types and the derived numeric types (as in the earlier
    SHACL audit, `Owl2Verify.SemWeb.Shacl.sparql11Types`). -/
def sparqlOperandDatatypes : List IRI :=
  ["integer", "decimal", "float", "double", "string", "boolean", "dateTime",
   "nonPositiveInteger", "negativeInteger", "long", "int", "short", "byte",
   "nonNegativeInteger", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte",
   "positiveInteger"].map (xsdNs ++ ·)

/-- Everything the specification delegates to other documents or to implementations.
    `ν` is the type of numeric values after XPath numeric type promotion. -/
structure Params (ν : Type) where
  /-- Sec. 5.8.1 "The evaluation semActsSatisfied on a list of SemActs returns success or
      failure. The evaluation of an individual SemAct is implementation-dependent." -/
  semActsSatisfied : List SemAct → Bool
  /-- Sec. 5.3.2 "se is a ShapeExternal and implementation-specific mechansims not defined in
      this specification indicate success" (indexed by the ShapeExternal's id). -/
  external : Option Label → Term → Bool
  /-- Sec. 5.4.4 "v is unescaped into a valid XPath 3.1 regular expression re and invoking
      fn:matches(lex, re) returns fn:true. If the flags parameter is present, it is passed as
      a third argument": `regexMatches pattern flags lex`, unescaping included. -/
  regexMatches : String → Option String → String → Bool
  /-- Sec. 5.4.3: the datatypes whose lexical forms are tested ("SPARQL operand data types",
      plus those a ShEx extension adds: "ShEx extensions MAY add support for other
      datatypes"). -/
  testedDatatype : IRI → Bool
  /-- Sec. 5.4.3 "an XML schema string with a value of the lexical form of n can be cast to
      the target type v per XPath Functions 3.1 section 19 Casting". -/
  validLexical : IRI → String → Bool
  /-- Sec. 5.4.5 "Let num be the numeric value of n" (`none`: not a numeric datatype, or an
      ill-typed literal). -/
  numValue : Term → Option ν
  /-- Value of a numericLiteral facet argument (INTEGER | DECIMAL | DOUBLE). -/
  litValue : NumericLiteral → Option ν
  /-- `<=` and `<` "evaluated after performing numeric type promotion". -/
  le : ν → ν → Bool
  lt : ν → ν → Bool
  /-- Sec. 5.4.5 "the number of digits in the XML Schema canonical form of the value of n";
      `none` for "values not derived from xsd:decimal". -/
  totalDigits : Term → Option Nat
  /-- Sec. 5.4.5 "the number of digits to the right of the decimal place in the XML Schema
      canonical form of the value of n, ignoring trailing zeros"; `none` as above. -/
  fractionDigits : Term → Option Nat

/-- What Sec. 5.4.3 assumes of the datatype parameter: "The lexical form ... of all
    datatypes required by SPARQL XPath Constructor Functions MUST be tested". -/
def Params.Assumptions {ν : Type} (P : Params ν) : Prop :=
  ∀ d ∈ sparqlOperandDatatypes, P.testedDatatype d = true

/-! ## Sec. 5.4 Node constraints -/

/-- Sec. 5.4.2 Node Kind Constraints: nodeSatisfies(n, v) for a nodeKind v. -/
def nodeKindSatisfies (n : Term) : NodeKind → Bool
  | .iri => n.isIri          -- "v = "iri" and n is an IRI."
  | .bnode => n.isBnode      -- "v = "bnode" and n is a blank node."
  | .literal => n.isLiteral  -- "v = "literal" and n is a Literal."
  | .nonliteral => n.isIri || n.isBnode  -- "v = "nonliteral" and n is an IRI or blank node."

/-- Sec. 5.4.3 Datatype Constraints: "n is an Literal with the datatype v and, if v is in the
    set of SPARQL operand data types, [the lexical form] can be cast to the target type v". -/
def datatypeSatisfies {ν : Type} (P : Params ν) (n : Term) (v : IRI) : Bool :=
  match n with
  | .literal lex dt _ => dt == v && (!P.testedDatatype v || P.validLexical v lex)
  | _ => false

/-- Sec. 5.4.4 "Let lex = the lexical form of the literal / the IRI string / the blank node
    identifier". -/
def lexOf : Term → String
  | .literal l _ _ => l
  | .iri s => s
  | .bnode b => b

/-- Sec. 5.4.4 "Let len = the number of unicode codepoints in lex". -/
def lenOf (n : Term) : Nat := (lexOf n).toList.length

/-- Sec. 5.4.4 string facets, as the examples require: length = len, minlength ≤ len,
    maxlength ≥ len (the text's own inequalities are reversed for minlength/maxlength, see
    `stringFacetLiteral` and Observation 1). -/
def stringFacetSatisfies {ν : Type} (P : Params ν) (n : Term) : XsFacet → Bool
  | .length v => v == (lenOf n : Int)
  | .minlength v => decide (v ≤ (lenOf n : Int))
  | .maxlength v => decide ((lenOf n : Int) ≤ v)
  | .pattern pat flags => P.regexMatches pat flags (lexOf n)
  | _ => true

/-- Sec. 5.4.4 transcribed word for word: "for "minlength" constraints, v >= len, for
    "maxlength" constraints, v <= len". -/
def stringFacetLiteral {ν : Type} (P : Params ν) (n : Term) : XsFacet → Bool
  | .minlength v => decide ((lenOf n : Int) ≤ v)
  | .maxlength v => decide (v ≤ (lenOf n : Int))
  | f => stringFacetSatisfies P n f

/-- Sec. 5.4.5 numeric facets, intended reading (totaldigits/fractiondigits bound the number
    of digits from above, as in XML Schema; the text's wording is reversed, Observation 2).
    "Numeric constraints on non-numeric values fail." -/
def numericFacetSatisfies {ν : Type} (P : Params ν) (n : Term) : XsFacet → Bool
  | .mininclusive v => match P.numValue n, P.litValue v with
    | some num, some w => P.le w num | _, _ => false        -- "v <= num"
  | .minexclusive v => match P.numValue n, P.litValue v with
    | some num, some w => P.lt w num | _, _ => false        -- "v < num"
  | .maxinclusive v => match P.numValue n, P.litValue v with
    | some num, some w => P.le num w | _, _ => false        -- "v >= num"
  | .maxexclusive v => match P.numValue n, P.litValue v with
    | some num, some w => P.lt num w | _, _ => false        -- "v > num"
  | .totaldigits v => match P.totalDigits n with
    | some d => decide ((d : Int) ≤ v) | none => false
  | .fractiondigits v => match P.fractionDigits n with
    | some d => decide ((d : Int) ≤ v) | none => false
  | _ => true

/-- Sec. 5.4.5 transcribed word for word: "for "totaldigits" constraints, v is less than or
    equals the number of digits ...", likewise for "fractiondigits". -/
def numericFacetLiteral {ν : Type} (P : Params ν) (n : Term) : XsFacet → Bool
  | .totaldigits v => match P.totalDigits n with
    | some d => decide (v ≤ (d : Int)) | none => false
  | .fractiondigits v => match P.fractionDigits n with
    | some d => decide (v ≤ (d : Int)) | none => false
  | f => numericFacetSatisfies P n f

/-- Sec. 5.4.1 "xsFacet = stringFacet | numericFacet": nodeSatisfies for one facet. -/
def xsFacetSatisfies {ν : Type} (P : Params ν) (n : Term) (f : XsFacet) : Bool :=
  match f with
  | .length _ | .minlength _ | .maxlength _ | .pattern _ _ => stringFacetSatisfies P n f
  | _ => numericFacetSatisfies P n f

/-- RFC 4647 Sec. 3.3.1 basic filtering: a basic language range matches a language tag if it
    equals the tag or is a prefix of it followed by "-" (ASCII case-insensitive); "*"
    matches every tag. -/
def basicFilter (range tag : String) : Bool :=
  range == "*" ||
  (let r := lowerL range; let t := lowerL tag
   r == t || startsWithL t (r ++ ['-']))

/-- The three stem families of Sec. 5.4.6 (IriStem, LiteralStem, LanguageStem). -/
inductive StemKind where
  | iri | literal | language
  deriving DecidableEq, Repr

/-- Sec. 5.4.6 nodeIn(n, s) for s a stem of the given kind:
    "s is a IriStem and n is an IRI and fn:starts-with(n, st)";
    "s is a LiteralStem and n is an RDF Literal with a lexical value l and fn:starts-with(l, st)";
    "s is a LanguageStem, n is a language-tagged string with a language tag l, ... and l
    matches st per the basic filtering scheme". -/
def nodeInStem (k : StemKind) (n : Term) (st : String) : Bool :=
  match k, n with
  | .iri, .iri s => startsWith s st
  | .literal, .literal l _ _ => startsWith l st
  | .language, .literal _ _ (some l) => basicFilter st l
  | _, _ => false

/-- Sec. 5.4.6 nodeIn(n, s) for an exclusion s: "n = s" for a plain exclusion value, the stem
    rule for a stem exclusion.  A plain value is compared as the spec's exclusion grammar
    allows: an IRIREF with the IRI, a STRING with the literal's lexical form, a LANGTAG with
    the language tag (Observation 4: "n = s" cannot hold literally for a LANGTAG). -/
def nodeInExclusion (k : StemKind) (n : Term) : Exclusion → Bool
  | .stem st => nodeInStem k n st
  | .value v =>
    match k, n with
    | .iri, .iri s => s == v
    | .literal, .literal l _ _ => l == v
    | .language, .literal _ _ (some l) => l == v
    | _, _ => false

/-- Sec. 5.4.6 "there is no x in excls such that nodeIn(n, excl)". -/
def notExcluded (k : StemKind) (n : Term) (excls : List Exclusion) : Bool :=
  !(excls.any (nodeInExclusion k n))

/-- Sec. 5.4.6 stem-range rule, intended reading: "vsv is a IriStemRange ... with stem st and
    exclusions excls and nodeIn(n, st) and there is no x in excls such that nodeIn(n, excl)",
    with nodeIn(n, st) taken as membership in the stem st; and the Wildcard rule "vsv is a
    Wildcard with exclusions excls and there is no x in excls such that nodeIn(n, excl)". -/
def stemRangeMatches (k : StemKind) (n : Term) (stem : StemOrWildcard)
    (excls : List Exclusion) : Bool :=
  match stem with
  | .stem st => nodeInStem k n st && notExcluded k n excls
  | .wildcard => notExcluded k n excls

/-- Sec. 5.4.6 "A term matches a valueSetValue if: ..." -/
def valueSetValueMatches (n : Term) : ValueSetValue → Bool
  | .objectValue v => n == v.toTerm                 -- "vsv is an objectValue and n = vsv."
  | .language lt =>                                 -- "n is a language-tagged string with a
    match n with                                    --  language tag l and l = lt."
    | .literal _ _ (some l) => l == lt
    | _ => false
  | .iriStem st => nodeInStem .iri n st
  | .literalStem st => nodeInStem .literal n st
  | .languageStem st => nodeInStem .language n st
  | .iriStemRange st ex => stemRangeMatches .iri n st ex
  | .literalStemRange st ex => stemRangeMatches .literal n st ex
  | .languageStemRange st ex => stemRangeMatches .language n st ex

/-- Sec. 5.4.6 stem-range rule transcribed word for word: "nodeIn(n, st)" where st is the
    stem *string*, so by the first nodeIn bullet "n = s" (equality with the stem itself).
    Only used to exhibit Observation 3. -/
def valueSetValueMatchesLiteral (n : Term) : ValueSetValue → Bool
  | .iriStemRange (.stem st) ex => n == .iri st && notExcluded .iri n ex
  | v => valueSetValueMatches n v

/-- Sec. 5.4.6 "nodeSatisfies(n, v) if n matches some valueSetValue vsv in v." -/
def valuesSatisfies (n : Term) (vs : List ValueSetValue) : Bool :=
  vs.any (valueSetValueMatches n)

/-- Sec. 5.4.1 "satisfies2(n, nc) if and only if for every nodeKind, datatype, xsFacet and
    values constraint value v present in nc nodeSatisfies(n, v)". -/
def satisfies2 {ν : Type} (P : Params ν) (n : Term) (nc : NodeConstraint) : Bool :=
  nc.nodeKind.all (nodeKindSatisfies n) &&
  nc.datatype.all (datatypeSatisfies P n) &&
  nc.xsFacets.all (xsFacetSatisfies P n) &&
  nc.values.all (valuesSatisfies n)

/-! ## Label lookup and reference closures (Sec. 5.7.2, 5.7.3) -/

/-- Sec. 5.7.2 "The function shapeExprWithId(shapeExprRef) returns the shape expression with
    an id of shapeExprRef." -/
def shapeExprWithId (Sch : Schema) (l : Label) : Option ShapeExpr :=
  Sch.shapes.find? (fun se => se.id == some l)

/-- Sec. 5.7.3 "The function tripleExprWithId(tripleExprRef) returns the triple expression
    with the id tripleExprRef." (searched among all triple expressions of the schema). -/
def tripleExprWithId (Sch : Schema) (l : Label) : Option TripleExpr :=
  Sch.allTripleExprs.find? (fun te => te.id == some l)

mutual
/-- Sec. 5.7.2 "sl appears as an atomic shapeExprRef in se": references occurring in the
    shape expression tree of se, not inside Shapes (a Shape's triple constraints are not
    part of the closure; otherwise the recursion example of Sec. 5.10.4 would be
    forbidden). -/
def ShapeExpr.directRefs : ShapeExpr → List Label
  | .shapeOr _ xs | .shapeAnd _ xs => ShapeExpr.directRefsL xs
  | .shapeNot _ x => ShapeExpr.directRefs x
  | .ref l => [l]
  | .nodeConstraint _ | .shape _ | .shapeExternal _ => []
def ShapeExpr.directRefsL : List ShapeExpr → List Label
  | [] => []
  | x :: xs => ShapeExpr.directRefs x ++ ShapeExpr.directRefsL xs
end

/-- One closure step: add the direct references of the definitions of the labels found. -/
def closeStep (direct : Label → List Label) (acc : List Label) : List Label :=
  dedupL (acc ++ acc.flatMap direct)

/-- Sec. 5.7.2 shapeExprRefClosure(se): "sl appears as an atomic shapeExprRef in se, or sl
    belongs to shapeExprRefClosure(shapeExprWithId(sl2)) for some sl2 that belongs to
    shapeExprRefClosure(se)".  Computed by `fuel` closure steps. -/
def shapeExprRefClosure (Sch : Schema) (fuel : Nat) (se : ShapeExpr) : List Label :=
  iterateN (closeStep (fun l => ((shapeExprWithId Sch l).map ShapeExpr.directRefs).getD []))
    fuel (dedupL se.directRefs)

mutual
/-- Sec. 5.7.3 "tl appears as an atomic tripleExprRef in te" (not inside value expressions). -/
def TripleExpr.directRefs : TripleExpr → List Label
  | .eachOf _ xs .. | .oneOf _ xs .. => TripleExpr.directRefsL xs
  | .tripleConstraint .. => []
  | .ref l => [l]
def TripleExpr.directRefsL : List TripleExpr → List Label
  | [] => []
  | x :: xs => TripleExpr.directRefs x ++ TripleExpr.directRefsL xs
end

/-- Sec. 5.7.3 tripleExprRefClosure(te), by `fuel` closure steps. -/
def tripleExprRefClosure (Sch : Schema) (fuel : Nat) (te : TripleExpr) : List Label :=
  iterateN (closeStep (fun l => ((tripleExprWithId Sch l).map TripleExpr.directRefs).getD []))
    fuel (dedupL te.directRefs)

mutual
/-- Sec. 5.7.4 "tc is an atomic TripleConstraint in te" (not inside value expressions). -/
def TripleExpr.directTCs : TripleExpr → List TripleExpr
  | .eachOf _ xs .. | .oneOf _ xs .. => TripleExpr.directTCsL xs
  | .tripleConstraint i inv p v mi ma s a => [.tripleConstraint i inv p v mi ma s a]
  | .ref _ => []
def TripleExpr.directTCsL : List TripleExpr → List TripleExpr
  | [] => []
  | x :: xs => TripleExpr.directTCs x ++ TripleExpr.directTCsL xs
end

/-- Sec. 5.7.4 atomicTripleConstraints(te): "tc is an atomic TripleConstraint in te, or [tc]
    is an atomic TripleConstraint in tripleExprWithId(tl) for some tripleExprLabel tl that
    belongs to tripleExprRefClosure(te)". -/
def atomicTripleConstraints (Sch : Schema) (fuel : Nat) (te : TripleExpr) : List TripleExpr :=
  te.directTCs ++
    (tripleExprRefClosure Sch fuel te).flatMap
      (fun l => ((tripleExprWithId Sch l).map TripleExpr.directTCs).getD [])

/-- Predicate of a triple constraint (`none` for the other triple expressions). -/
def TripleExpr.predicate? : TripleExpr → Option IRI
  | .tripleConstraint _ _ p .. => some p
  | _ => none

/-! ## Sec. 5.2 typings and Sec. 5.3.2 satisfies -/

/-- Sec. 5.2 "a typing is a set of pairs of the form (n, s) where n is a node in G and s is a
    Shape" (a finite list; Shapes are compared structurally). -/
abbrev Typing := List (Term × Shape)

/-- "(n, se) belongs to t". -/
def inTyping (t : Typing) (n : Term) (s : Shape) : Bool :=
  t.any (fun p => p.1 == n && Shape.beq p.2 s)

mutual
/-- One unfolding of Sec. 5.3.2 satisfies(n, se, G, Sch, t); `rec` is used for references. -/
def satStep {ν : Type} (P : Params ν) (Sch : Schema) (t : Typing)
    (rec : Term → ShapeExpr → Bool) (n : Term) : ShapeExpr → Bool
  /- "se is a NodeConstraint and satisfies2(n, se)" -/
  | .nodeConstraint nc => satisfies2 P n nc
  /- "se is a Shape and (n, se) belongs to t" -/
  | .shape s => inTyping t n s
  /- "se is a ShapeOr and there is some shape expression se2 in se.shapeExprs such that
     satisfies(n, se2, G, Sch, t)" -/
  | .shapeOr _ xs => satStepOr P Sch t rec n xs
  /- "se is a ShapeAnd and for every shape expression se2 in se.shapeExprs, satisfies(...)" -/
  | .shapeAnd _ xs => satStepAnd P Sch t rec n xs
  /- "se is a ShapeNot and for the shape expression se2 at se.shapeExpr, notSatisfies(...)" -/
  | .shapeNot _ x => !(satStep P Sch t rec n x)
  /- "se is a ShapeExternal and implementation-specific mechansims ... indicate success" -/
  | .shapeExternal i => P.external i n
  /- "se is a shapeExprRef and satisfies(n, se2, G, Sch, t) where se2 is the shape expression
     having se as id" -/
  | .ref l => match shapeExprWithId Sch l with
    | some se2 => rec n se2
    | none => false
def satStepOr {ν : Type} (P : Params ν) (Sch : Schema) (t : Typing)
    (rec : Term → ShapeExpr → Bool) (n : Term) : List ShapeExpr → Bool
  | [] => false
  | x :: xs => satStep P Sch t rec n x || satStepOr P Sch t rec n xs
def satStepAnd {ν : Type} (P : Params ν) (Sch : Schema) (t : Typing)
    (rec : Term → ShapeExpr → Bool) (n : Term) : List ShapeExpr → Bool
  | [] => true
  | x :: xs => satStep P Sch t rec n x && satStepAnd P Sch t rec n xs
end

/-- Sec. 5.3.2 satisfies(n, se, G, Sch, t), with `fuel` bounding the number of references
    followed.  (G is not needed: "testing if a node satisfies a node constraint does not
    require a graph or typing", and a Shape is looked up in the typing.) -/
def satisfies {ν : Type} (P : Params ν) (Sch : Schema) (t : Typing) :
    Nat → Term → ShapeExpr → Bool
  | 0 => fun _ _ => false
  | f + 1 => satStep P Sch t (satisfies P Sch t f)

/-- Sec. 5.3.2 notSatisfies(n, se, G, Sch, t). -/
def notSatisfies {ν : Type} (P : Params ν) (Sch : Schema) (t : Typing) (fuel : Nat)
    (n : Term) (se : ShapeExpr) : Bool :=
  !(satisfies P Sch t fuel n se)

/-! ## Sec. 5.5.2 matches -/

/-- Everything fixed while matching the neighbourhood of one focus node. -/
structure MCtx (ν : Type) where
  P : Params ν
  G : Graph
  Sch : Schema
  t : Typing
  fuel : Nat
  /-- the focus node n whose neighbourhood is matched -/
  focus : Term

/-- Sec. 5.5.2, TripleConstraint rule for a single triple t (without cardinality):
    "t's predicate equals expr's predicate. Let value be t's subject if inverse is true, else
    t's object. if inverse is true, t is in arcsIn, else t is in arcsOut. either expr has no
    valueExpr or satisfies(value, valueExpr, G, Sch, m)." -/
def tcMatchesTriple {ν : Type} (c : MCtx ν) (inverse : Option Bool) (p : IRI)
    (valueExpr : Option ShapeExpr) (tr : Triple) : Bool :=
  let inv := inverse == some true
  let value := if inv then tr.s else tr.o
  tr.p == p &&
  (if inv then (arcsIn c.G c.focus).contains tr else (arcsOut c.G c.focus).contains tr) &&
  (match valueExpr with
   | none => true
   | some ve => satisfies c.P c.Sch c.t c.fuel value ve)

/-- The single-triple rule applied to a triple constraint (false for other expressions). -/
def tcMatches {ν : Type} (c : MCtx ν) (tr : Triple) : TripleExpr → Bool
  | .tripleConstraint _ inv p v .. => tcMatchesTriple c inv p v tr
  | _ => false

/-- Sec. 5.5.2 cardinality rule, declarative: "expr has a cardinality of min and/or max not
    equal to 1, where a max of -1 is treated as unbounded, and T can be partitioned into k
    subsets T[1], T[2],…T[k] such that min ≤ k ≤ max and for each T[n], matches(T[n], expr,
    m) by the remaining rules".  Subsets may be empty (Observation 6). -/
def cardP (mi ma : Int) (base : List Triple → Prop) (T : List Triple) : Prop :=
  if mi = 1 ∧ ma = 1 then base T
  else ∃ parts : List (List Triple), parts.flatten.Perm T ∧
    mi ≤ (parts.length : Int) ∧ (ma = -1 ∨ (parts.length : Int) ≤ ma) ∧
    ∀ p ∈ parts, base p

mutual
/-- Sec. 5.5.2 matches(T, expr, m), declarative, one unfolding (`rec` for tripleExprRefs).
    The rules are applied in the spec's order: semActs, then cardinality, then the
    expression-specific rule. -/
def matchesStepP {ν : Type} (c : MCtx ν) (rec : TripleExpr → List Triple → Prop) :
    TripleExpr → List Triple → Prop
  /- "expr is an EachOf and there is some partition of T into T[1], T[2],… such that for
     every expression expr[1], expr[2],… in shapeExprs, matches(T[n], expr[n], m)." -/
  | .eachOf _ es mi ma sa _ => fun T =>
    c.P.semActsSatisfied sa = true ∧
    cardP (mi.getD 1) (ma.getD 1)
      (fun T' => ∃ parts : List (List Triple), parts.length = es.length ∧
        parts.flatten.Perm T' ∧ matchesEachP c rec es parts) T
  /- "expr is a OneOf and there is some shape expression se2 in shapeExprs such that
     matches(T, se2, m)." -/
  | .oneOf _ es mi ma sa _ => fun T =>
    c.P.semActsSatisfied sa = true ∧
    cardP (mi.getD 1) (ma.getD 1) (fun T' => matchesSomeP c rec es T') T
  /- "expr is a TripleConstraint and T is a set of one triple ..." -/
  | .tripleConstraint _ inv p v mi ma sa _ => fun T =>
    c.P.semActsSatisfied sa = true ∧
    cardP (mi.getD 1) (ma.getD 1)
      (fun T' => ∃ tr, T' = [tr] ∧ tcMatchesTriple c inv p v tr = true) T
  /- "expr is a tripleExprRef and [matches(T, tripleExprWithId(tripleExprRef), m)]"
     (the text's "satisfies(value, ..., G, Sch, Sch, m)" is garbled, Observation 7). -/
  | .ref l => fun T => match tripleExprWithId c.Sch l with
    | some te => rec te T
    | none => False
def matchesEachP {ν : Type} (c : MCtx ν) (rec : TripleExpr → List Triple → Prop) :
    List TripleExpr → List (List Triple) → Prop
  | [], [] => True
  | e :: es, p :: ps => matchesStepP c rec e p ∧ matchesEachP c rec es ps
  | _, _ => False
def matchesSomeP {ν : Type} (c : MCtx ν) (rec : TripleExpr → List Triple → Prop) :
    List TripleExpr → List Triple → Prop
  | [] => fun _ => False
  | e :: es => fun T => matchesStepP c rec e T ∨ matchesSomeP c rec es T
end

/-- Sec. 5.5.2 matches(T, expr, m), declarative, with fuel for triple expression references. -/
def matchesP {ν : Type} (c : MCtx ν) : Nat → TripleExpr → List Triple → Prop
  | 0 => fun _ _ => False
  | f + 1 => matchesStepP c (matchesP c f)

/-- Executable cardinality rule.  It searches partitions into nonempty blocks and pads with
    empty blocks when the base rule accepts the empty set (equivalent to `cardP`, whose
    blocks may be empty; equivalence not proved, checked on the examples). -/
def cardB (mi ma : Int) (base : List Triple → Bool) (T : List Triple) : Bool :=
  if mi = 1 ∧ ma = 1 then base T
  else (setPartitions T).any (fun parts =>
    let k : Int := parts.length
    (ma == -1 || decide (k ≤ ma)) && parts.all base &&
    (decide (mi ≤ k) || (base [] && (ma == -1 || decide (mi ≤ ma)))))

mutual
/-- Executable matches, one unfolding: search over partitions. -/
def matchesStepB {ν : Type} (c : MCtx ν) (rec : TripleExpr → List Triple → Bool) :
    TripleExpr → List Triple → Bool
  | .eachOf _ es mi ma sa _ => fun T =>
    c.P.semActsSatisfied sa && cardB (mi.getD 1) (ma.getD 1) (matchesEachB c rec es) T
  | .oneOf _ es mi ma sa _ => fun T =>
    c.P.semActsSatisfied sa && cardB (mi.getD 1) (ma.getD 1) (matchesSomeB c rec es) T
  | .tripleConstraint _ inv p v mi ma sa _ => fun T =>
    c.P.semActsSatisfied sa &&
    cardB (mi.getD 1) (ma.getD 1)
      (fun T' => match T' with
        | [tr] => tcMatchesTriple c inv p v tr
        | _ => false) T
  | .ref l => fun T => match tripleExprWithId c.Sch l with
    | some te => rec te T
    | none => false
/-- EachOf: distribute T over the subexpressions, each triple to exactly one of them. -/
def matchesEachB {ν : Type} (c : MCtx ν) (rec : TripleExpr → List Triple → Bool) :
    List TripleExpr → List Triple → Bool
  | [] => fun T => T.isEmpty
  | e :: es => fun T =>
    (splits2 T).any (fun ab => matchesStepB c rec e ab.1 && matchesEachB c rec es ab.2)
def matchesSomeB {ν : Type} (c : MCtx ν) (rec : TripleExpr → List Triple → Bool) :
    List TripleExpr → List Triple → Bool
  | [] => fun _ => false
  | e :: es => fun T => matchesStepB c rec e T || matchesSomeB c rec es T
end

/-- Executable matches(T, expr, m) with fuel for triple expression references. -/
def matchesB {ν : Type} (c : MCtx ν) : Nat → TripleExpr → List Triple → Bool
  | 0 => fun _ _ => false
  | f + 1 => matchesStepB c (matchesB c f)

/-! ## Sec. 5.5.2 matchesShape -/

/-- Sec. 5.5.2 "Let outs be the arcsOut in remainder: outs = remainder ∩ arcsOut(G, n)." -/
def outsOf (G : Graph) (n : Term) (remainder : List Triple) : List Triple :=
  remainder.filter (fun tr => (arcsOut G n).contains tr)

/-- Sec. 5.5.2 "Let matchables be the triples in outs whose predicate appears in a
    TripleConstraint in expression. If expression is absent, matchables = Ø."  "Appears in"
    is read through triple expression references (atomicTripleConstraints, Observation 8). -/
def matchablesOf (Sch : Schema) (fuel : Nat) (expression : Option TripleExpr)
    (outs : List Triple) : List Triple :=
  match expression with
  | none => []
  | some e =>
    let ps := (atomicTripleConstraints Sch fuel e).filterMap TripleExpr.predicate?
    outs.filter (fun tr => ps.contains tr.p)

/-- Sec. 5.5.2 "Let unmatchables be the triples in outs which are not in matchables." -/
def unmatchablesOf (outs matchables : List Triple) : List Triple :=
  outs.filter (fun tr => !matchables.contains tr)

/-- The three side conditions of matchesShape on a chosen remainder:
    "There is no triple in matchables which matches a TripleConstraint in expression.",
    "There is no triple in matchables whose predicate does not appear in extra.",
    "closed is false or unmatchables is empty." -/
def remainderOk {ν : Type} (c : MCtx ν) (S : Shape) (remainder : List Triple) : Bool :=
  let outs := outsOf c.G c.focus remainder
  let matchables := matchablesOf c.Sch c.fuel S.expression outs
  let unmatchables := unmatchablesOf outs matchables
  let tcs := match S.expression with
    | none => []
    | some e => atomicTripleConstraints c.Sch c.fuel e
  !(matchables.any (fun tr => tcs.any (tcMatches c tr))) &&
  matchables.all (fun tr => S.extra.contains tr.p) &&
  (S.closed != some true || unmatchables.isEmpty)

/-- The matching context for focus node n. -/
def mctx {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (t : Typing) (fuel : Nat)
    (n : Term) : MCtx ν := ⟨P, G, Sch, t, fuel, n⟩

/-- Sec. 5.5.2 matchesShape(n, S, G, Sch, m), declarative: "neigh(G, n) can be partitioned
    into two sets matched and remainder such that matches(matched, expression, m). If
    expression is absent, remainder = neigh(G, n)", and the side conditions hold. -/
def matchesShapeP {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (t : Typing)
    (fuel : Nat) (n : Term) (S : Shape) : Prop :=
  let c := mctx P G Sch t fuel n
  ∃ matched remainder : List Triple, (matched ++ remainder).Perm (neigh G n) ∧
    (match S.expression with
     | none => matched = []
     | some e => matchesP c fuel e matched) ∧
    remainderOk c S remainder = true

/-- Sec. 5.5.2 matchesShape, executable: try every split of neigh(G, n). -/
def matchesShapeB {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (t : Typing)
    (fuel : Nat) (n : Term) (S : Shape) : Bool :=
  let c := mctx P G Sch t fuel n
  match S.expression with
  | none => remainderOk c S (neigh G n)
  | some e => (splits2 (neigh G n)).any (fun ab => matchesB c fuel e ab.1 && remainderOk c S ab.2)

end Owl2Verify.SemWeb.Full.Shex
