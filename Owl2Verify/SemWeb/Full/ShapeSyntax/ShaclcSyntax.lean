import Owl2Verify.SemWeb.Full.ShapeSyntax.Lex

/-!
  Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcSyntax

  SHACL Compact Syntax (SHACL Community Group draft, publishDate 9 January 2018, editor's draft
  at https://w3c.github.io/shacl/shacl-compact-syntax/), section "Grammar and Production
  Rules": the ANTLR grammar `SHACLC` — every parser rule as an abstract-syntax type and a
  recursive-descent parser, every lexer rule as a scanner.

  Modelling notes
  * Tokenizing is ANTLR's: longest match, and among equal-length matches the rule listed first
    (implicit literal tokens such as `'IRI'` or `'..'` come before the named lexer rules).
    `PASS` and `COMMENT` are skipped.  Keywords are case-sensitive, as ANTLR literals are.
  * A word made of letters that is not a prefixed name must be one of the grammar's literal
    words (keywords, parameter names, node kinds); otherwise lexing fails (ANTLR would report
    a token recognition error).
  * The parser is LL with greedy loops, which is what ANTLR's adaptive prediction yields on
    this grammar: `path` takes every `|`/`/` it can, `constraint` is `nodeOr+` exactly when
    it starts with a node parameter or `!`.
  * Every parse function takes a fuel argument (structural recursion); the top-level parser
    gives it the number of tokens times four plus four, enough since every call that recurses
    consumes a token or descends one level of the four-level path / constraint nesting.
  * The abstract syntax keeps IRIs unresolved (IRIREF text or prefix + local part) and
    INTEGER counts as their lexical form: resolution and the derived literals are the job of
    the production rules (`ShaclcTranslate`).
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
namespace Shaclc

/-! ## Lexer rules -/

inductive Tok where
  /-- IRIREF (characters between `<` and `>`, UCHAR unescaped). -/
  | iriref (s : String)
  /-- PNAME_NS (prefix without `:`). -/
  | pnameNs (pre : String)
  /-- PNAME_LN (prefix, unescaped local part). -/
  | pnameLn (pre loc : String)
  /-- ATPNAME_NS. -/
  | atPnameNs (pre : String)
  /-- ATPNAME_LN. -/
  | atPnameLn (pre loc : String)
  /-- LANGTAG (characters after `@`). -/
  | langtag (s : String)
  /-- INTEGER, DECIMAL, DOUBLE (lexical form). -/
  | num (k : NumKind) (lex : String)
  /-- STRING_LITERAL1/2, STRING_LITERAL_LONG1/2 (unescaped lexical form). -/
  | str (lex : String)
  /-- A literal word of the grammar: `BASE`, `IMPORTS`, `PREFIX`, `shapeClass`, `shape`,
      `true`, `false`, node kinds, parameter names. -/
  | word (w : String)
  /-- A literal punctuation token: `{ } -> . | ! [ ] .. * = @ / ^ ? + ( ) ^^`. -/
  | punct (p : String)
  deriving DecidableEq, Repr, Inhabited

/-- nodeParam ([nodeParam]). -/
inductive NodeParam where
  | targetNode | targetObjectsOf | targetSubjectsOf
  | deactivated | severity | message
  | class_ | datatype | nodeKind
  | minExclusive | minInclusive | maxExclusive | maxInclusive
  | minLength | maxLength | pattern | flags | languageIn
  | equals | disjoint
  | closed | ignoredProperties | hasValue | in_
  deriving DecidableEq, Repr

def NodeParam.all : List NodeParam :=
  [.targetNode, .targetObjectsOf, .targetSubjectsOf, .deactivated, .severity, .message,
   .class_, .datatype, .nodeKind, .minExclusive, .minInclusive, .maxExclusive, .maxInclusive,
   .minLength, .maxLength, .pattern, .flags, .languageIn, .equals, .disjoint, .closed,
   .ignoredProperties, .hasValue, .in_]

/-- The text of the parameter as written in the grammar. -/
def NodeParam.name : NodeParam → String
  | .targetNode => "targetNode" | .targetObjectsOf => "targetObjectsOf"
  | .targetSubjectsOf => "targetSubjectsOf" | .deactivated => "deactivated"
  | .severity => "severity" | .message => "message" | .class_ => "class"
  | .datatype => "datatype" | .nodeKind => "nodeKind" | .minExclusive => "minExclusive"
  | .minInclusive => "minInclusive" | .maxExclusive => "maxExclusive"
  | .maxInclusive => "maxInclusive" | .minLength => "minLength" | .maxLength => "maxLength"
  | .pattern => "pattern" | .flags => "flags" | .languageIn => "languageIn"
  | .equals => "equals" | .disjoint => "disjoint" | .closed => "closed"
  | .ignoredProperties => "ignoredProperties" | .hasValue => "hasValue" | .in_ => "in"

theorem NodeParam.mem_all (p : NodeParam) : p ∈ NodeParam.all := by cases p <;> decide

/-- propertyParam ([propertyParam]). -/
inductive PropertyParam where
  | deactivated | severity | message
  | class_ | datatype | nodeKind
  | minExclusive | minInclusive | maxExclusive | maxInclusive
  | minLength | maxLength | pattern | flags | languageIn | uniqueLang
  | equals | disjoint | lessThan | lessThanOrEquals
  | qualifiedValueShape | qualifiedMinCount | qualifiedMaxCount | qualifiedValueShapesDisjoint
  | closed | ignoredProperties | hasValue | in_
  deriving DecidableEq, Repr

def PropertyParam.all : List PropertyParam :=
  [.deactivated, .severity, .message, .class_, .datatype, .nodeKind, .minExclusive,
   .minInclusive, .maxExclusive, .maxInclusive, .minLength, .maxLength, .pattern, .flags,
   .languageIn, .uniqueLang, .equals, .disjoint, .lessThan, .lessThanOrEquals,
   .qualifiedValueShape, .qualifiedMinCount, .qualifiedMaxCount,
   .qualifiedValueShapesDisjoint, .closed, .ignoredProperties, .hasValue, .in_]

def PropertyParam.name : PropertyParam → String
  | .deactivated => "deactivated" | .severity => "severity" | .message => "message"
  | .class_ => "class" | .datatype => "datatype" | .nodeKind => "nodeKind"
  | .minExclusive => "minExclusive" | .minInclusive => "minInclusive"
  | .maxExclusive => "maxExclusive" | .maxInclusive => "maxInclusive"
  | .minLength => "minLength" | .maxLength => "maxLength" | .pattern => "pattern"
  | .flags => "flags" | .languageIn => "languageIn" | .uniqueLang => "uniqueLang"
  | .equals => "equals" | .disjoint => "disjoint" | .lessThan => "lessThan"
  | .lessThanOrEquals => "lessThanOrEquals" | .qualifiedValueShape => "qualifiedValueShape"
  | .qualifiedMinCount => "qualifiedMinCount" | .qualifiedMaxCount => "qualifiedMaxCount"
  | .qualifiedValueShapesDisjoint => "qualifiedValueShapesDisjoint" | .closed => "closed"
  | .ignoredProperties => "ignoredProperties" | .hasValue => "hasValue" | .in_ => "in"

theorem PropertyParam.mem_all (p : PropertyParam) : p ∈ PropertyParam.all := by
  cases p <;> decide

/-- nodeKind ([nodeKind]). -/
inductive NodeKindKw where
  | blankNode | iri | literal | blankNodeOrIRI | blankNodeOrLiteral | iriOrLiteral
  deriving DecidableEq, Repr

def NodeKindKw.all : List NodeKindKw :=
  [.blankNode, .iri, .literal, .blankNodeOrIRI, .blankNodeOrLiteral, .iriOrLiteral]

def NodeKindKw.name : NodeKindKw → String
  | .blankNode => "BlankNode" | .iri => "IRI" | .literal => "Literal"
  | .blankNodeOrIRI => "BlankNodeOrIRI" | .blankNodeOrLiteral => "BlankNodeOrLiteral"
  | .iriOrLiteral => "IRIOrLiteral"

/-- Every literal word of the grammar. -/
def wordList : List String :=
  ["BASE", "IMPORTS", "PREFIX", "shapeClass", "shape", "true", "false"] ++
  NodeKindKw.all.map NodeKindKw.name ++ NodeParam.all.map NodeParam.name ++
  PropertyParam.all.map PropertyParam.name

/-- Scan a prefixed name `PN_PREFIX? ':' PN_LOCAL?` at the start of the input. -/
def scanPname (cs : Cs) : Option (Tok × Cs) :=
  let (pre, r) : Cs × Cs := match scanPnPrefix false cs with
    | some (p, r) => (p, r)
    | none => ([], cs)
  match r with
  | ':' :: r' =>
    match scanPnLocal false r' with
    | some (loc, r'') => some (.pnameLn (String.ofList pre) (String.ofList loc), r'')
    | none => some (.pnameNs (String.ofList pre), r')
  | _ => none

/-- One token at the start of the (whitespace-free) input. -/
def lexOne (cs : Cs) : Option (Tok × Cs) :=
  match cs with
  | [] => none
  | '<' :: r => do
    let (b, r') ← scanIriBody true (r.length + 1) r
    some (.iriref (String.ofList b), r')
  | '@' :: r =>
    match scanPname r with
    | some (.pnameLn p l, r') => some (.atPnameLn p l, r')
    | some (.pnameNs p, r') => some (.atPnameNs p, r')
    | _ => match scanLangtag r with
      | some (t, r') => some (.langtag (String.ofList t), r')
      | none => some (.punct "@", r)
  | '-' :: '>' :: r => some (.punct "->", r)
  | '^' :: '^' :: r => some (.punct "^^", r)
  | '.' :: '.' :: r => some (.punct "..", r)
  | c :: r =>
    if c == '"' || c == '\'' then do
      let (lex, r') ← scanString (c :: r)
      some (.str (String.ofList lex), r')
    else
      match (if isDigit c || c == '+' || c == '-' || c == '.' then scanNumber (c :: r) else none) with
      | some (k, lex, r') => some (.num k (String.ofList lex), r')
      | none =>
        if "{}.|![]*=/^?+()".toList.contains c then some (.punct (String.singleton c), r)
        else match scanPname (c :: r) with
          | some x => some x
          | none =>
            let (w, r') := spanAlpha (c :: r)
            let ws := String.ofList w
            if wordList.contains ws then some (.word ws, r') else none

def lexAux : Nat → Cs → Option (List Tok)
  | 0, _ => none
  | n + 1, cs =>
    match skipWs (cs.length + 1) cs with
    | [] => some []
    | cs' => do
      let (t, r) ← lexOne cs'
      let ts ← lexAux n r
      some (t :: ts)

/-- The token sequence of a SHACLC text, or `none` (token recognition error). -/
def lex (s : String) : Option (List Tok) :=
  let cs := s.toList
  lexAux (cs.length + 1) cs

/-! ## Parser rules as abstract syntax -/

/-- iri : IRIREF | prefixedName (unresolved). -/
inductive Iri where
  | ref (s : String)
  | pname (pre loc : String)
  deriving DecidableEq, Repr

/-- literal : rdfLiteral | numericLiteral | booleanLiteral. -/
inductive Lit where
  /-- rdfLiteral : string (LANGTAG | '^^' datatype)?. -/
  | rdf (lex : String) (lang : Option String) (dt : Option Iri)
  /-- numericLiteral : INTEGER | DECIMAL | DOUBLE. -/
  | num (k : NumKind) (lex : String)
  /-- booleanLiteral : KW_TRUE | KW_FALSE. -/
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- iriOrLiteral : iri | literal. -/
inductive IriOrLit where
  | iri (i : Iri)
  | lit (l : Lit)
  deriving DecidableEq, Repr

/-- iriOrLiteralOrArray : iriOrLiteral | array;  array : '[' iriOrLiteral* ']'. -/
inductive Value where
  | one (x : IriOrLit)
  | array (xs : List IriOrLit)
  deriving DecidableEq, Repr

/-- pathMod : '?' | '*' | '+'. -/
inductive PathMod where
  | opt | star | plus
  deriving DecidableEq, Repr

mutual
/-- pathPrimary : iri | '(' path ')'. -/
inductive PathPrimary where
  | iri (i : Iri)
  | group (alts : List PathSeq)
/-- pathEltOrInverse : pathElt | pathInverse pathElt;  pathElt : pathPrimary pathMod?. -/
inductive PathElt where
  | mk (inverse : Bool) (primary : PathPrimary) (mod : Option PathMod)
/-- pathSequence : pathEltOrInverse ('/' pathEltOrInverse)*. -/
inductive PathSeq where
  | mk (elts : List PathElt)
end

/-- path : pathAlternative;  pathAlternative : pathSequence ('|' pathSequence)*. -/
abbrev Path := List PathSeq

/-- nodeNot : negation? nodeValue;  nodeValue : nodeParam '=' iriOrLiteralOrArray. -/
structure NodeNot where
  neg : Bool
  param : NodeParam
  value : Value
  deriving DecidableEq, Repr

/-- nodeOr : nodeNot ('|' nodeNot)*. -/
abbrev NodeOr := List NodeNot

mutual
/-- constraint : (nodeOr+ | propertyShape) '.';
    propertyShape : path (propertyCount | propertyOr)*. -/
inductive Constraint where
  | nodeOrs (ors : List NodeOr)
  | property (path : Path) (items : List PropItem)
/-- propertyCount | propertyOr.
    propertyCount : '[' propertyMinCount '..' propertyMaxCount ']' (lexical forms; `none` for
    `*`); propertyOr : propertyNot ('|' propertyNot)*. -/
inductive PropItem where
  | count (min : String) (max : Option String)
  | or (nots : List PropNot)
/-- propertyNot : negation? propertyAtom. -/
inductive PropNot where
  | mk (neg : Bool) (atom : PropAtom)
/-- propertyAtom : propertyType | nodeKind | shapeRef | propertyValue | nodeShapeBody. -/
inductive PropAtom where
  | type (i : Iri)
  | nodeKind (k : NodeKindKw)
  | shapeRef (i : Iri)
  | value (p : PropertyParam) (v : Value)
  | body (cs : List Constraint)
end

/-- nodeShape : KW_SHAPE iri targetClass? nodeShapeBody;
    shapeClass : KW_SHAPE_CLASS iri nodeShapeBody;  targetClass : '->' iri+. -/
inductive ShapeDecl where
  | nodeShape (i : Iri) (targets : List Iri) (body : List Constraint)
  | shapeClass (i : Iri) (body : List Constraint)

/-- directive : baseDecl | importsDecl | prefixDecl (IRIREF text; prefix without ':'). -/
inductive Directive where
  | base (iri : String)
  | imports (iri : String)
  | prefix (pre : String) (iri : String)
  deriving DecidableEq, Repr

/-- shaclDoc : directive* (nodeShape|shapeClass)* EOF. -/
structure ShaclDoc where
  directives : List Directive
  shapes : List ShapeDecl

/-! ## Parser -/

abbrev P (α : Type) := List Tok → Option (α × List Tok)

/-- iri : IRIREF | prefixedName;  prefixedName : PNAME_LN | PNAME_NS. -/
def pIri : P Iri
  | .iriref s :: r => some (.ref s, r)
  | .pnameLn p l :: r => some (.pname p l, r)
  | .pnameNs p :: r => some (.pname p "", r)
  | _ => none

def startsIri : List Tok → Bool
  | .iriref _ :: _ | .pnameLn .. :: _ | .pnameNs _ :: _ => true
  | _ => false

/-- literal (with rdfLiteral, datatype, numericLiteral, booleanLiteral, string). -/
def pLiteral : P Lit
  | .str s :: .langtag t :: r => some (.rdf s (some t) none, r)
  | .str s :: .punct "^^" :: r => do let (d, r') ← pIri r; some (.rdf s none (some d), r')
  | .str s :: r => some (.rdf s none none, r)
  | .num k l :: r => some (.num k l, r)
  | .word "true" :: r => some (.bool true, r)
  | .word "false" :: r => some (.bool false, r)
  | _ => none

/-- iriOrLiteral : iri | literal. -/
def pIriOrLit (ts : List Tok) : Option (IriOrLit × List Tok) :=
  match pIri ts with
  | some (i, r) => some (.iri i, r)
  | none => do let (l, r) ← pLiteral ts; some (.lit l, r)

def pIriOrLitStar : Nat → P (List IriOrLit)
  | 0, _ => none
  | n + 1, ts =>
    match pIriOrLit ts with
    | some (x, r) => do let (xs, r') ← pIriOrLitStar n r; some (x :: xs, r')
    | none => some ([], ts)

/-- iriOrLiteralOrArray : iriOrLiteral | array;  array : '[' iriOrLiteral* ']'. -/
def pValue : P Value
  | .punct "[" :: r => do
    let (xs, r1) ← pIriOrLitStar (r.length + 1) r
    match r1 with
    | .punct "]" :: r2 => some (.array xs, r2)
    | _ => none
  | ts => do let (x, r) ← pIriOrLit ts; some (.one x, r)

def nodeParamOf (w : String) : Option NodeParam := NodeParam.all.find? (·.name == w)
def propertyParamOf (w : String) : Option PropertyParam := PropertyParam.all.find? (·.name == w)
def nodeKindOf (w : String) : Option NodeKindKw := NodeKindKw.all.find? (·.name == w)

/-- nodeNot : negation? nodeValue;  nodeValue : nodeParam '=' iriOrLiteralOrArray. -/
def pNodeNot (ts : List Tok) : Option (NodeNot × List Tok) :=
  let (neg, r) : Bool × List Tok := match ts with
    | .punct "!" :: r => (true, r)
    | _ => (false, ts)
  match r with
  | .word w :: .punct "=" :: r1 => do
    let p ← nodeParamOf w
    let (v, r2) ← pValue r1
    some ({ neg := neg, param := p, value := v }, r2)
  | _ => none

def pNodeNotMore : Nat → P (List NodeNot)
  | 0, _ => none
  | n + 1, .punct "|" :: r => do
    let (x, r1) ← pNodeNot r
    let (xs, r2) ← pNodeNotMore n r1
    some (x :: xs, r2)
  | _ + 1, ts => some ([], ts)

/-- nodeOr : nodeNot ('|' nodeNot)*. -/
def pNodeOr (ts : List Tok) : Option (NodeOr × List Tok) := do
  let (x, r) ← pNodeNot ts
  let (xs, r') ← pNodeNotMore (r.length + 1) r
  some (x :: xs, r')

def pNodeOrs : Nat → P (List NodeOr)
  | 0, _ => none
  | n + 1, ts =>
    match pNodeOr ts with
    | some (o, r) => do let (os, r') ← pNodeOrs n r; some (o :: os, r')
    | none => some ([], ts)

/-- Does a constraint start as `nodeOr+` (a node parameter, or `!`)? -/
def startsNodeOr : List Tok → Bool
  | .punct "!" :: _ => true
  | .word w :: .punct "=" :: _ => (nodeParamOf w).isSome
  | _ => false

def pMod : List Tok → Option PathMod × List Tok
  | .punct "?" :: r => (some .opt, r)
  | .punct "*" :: r => (some .star, r)
  | .punct "+" :: r => (some .plus, r)
  | ts => (none, ts)

def pCount (ts : List Tok) : Option (PropItem × List Tok) :=
  match ts with
  | .punct "[" :: .num .integer lo :: .punct ".." :: .num .integer hi :: .punct "]" :: r =>
    some (.count lo (some hi), r)
  | .punct "[" :: .num .integer lo :: .punct ".." :: .punct "*" :: .punct "]" :: r =>
    some (.count lo none, r)
  | _ => none

mutual
/-- path : pathAlternative;  pathAlternative : pathSequence ('|' pathSequence)*. -/
def pPath : Nat → P Path
  | 0, _ => none
  | n + 1, ts => do
    let (s, r) ← pSeq n ts
    let (ss, r') ← pSeqMore n r
    some (s :: ss, r')
def pSeqMore : Nat → P (List PathSeq)
  | 0, _ => none
  | n + 1, .punct "|" :: r => do
    let (s, r1) ← pSeq n r
    let (ss, r2) ← pSeqMore n r1
    some (s :: ss, r2)
  | _ + 1, ts => some ([], ts)
/-- pathSequence : pathEltOrInverse ('/' pathEltOrInverse)*. -/
def pSeq : Nat → P PathSeq
  | 0, _ => none
  | n + 1, ts => do
    let (e, r) ← pElt n ts
    let (es, r') ← pEltMore n r
    some (.mk (e :: es), r')
def pEltMore : Nat → P (List PathElt)
  | 0, _ => none
  | n + 1, .punct "/" :: r => do
    let (e, r1) ← pElt n r
    let (es, r2) ← pEltMore n r1
    some (e :: es, r2)
  | _ + 1, ts => some ([], ts)
/-- pathEltOrInverse : pathElt | pathInverse pathElt;  pathElt : pathPrimary pathMod?;
    pathInverse : '^'. -/
def pElt : Nat → P PathElt
  | 0, _ => none
  | n + 1, .punct "^" :: r => do
    let (p, r1) ← pPrimary n r
    let (m, r2) := pMod r1
    some (.mk true p m, r2)
  | n + 1, ts => do
    let (p, r1) ← pPrimary n ts
    let (m, r2) := pMod r1
    some (.mk false p m, r2)
/-- pathPrimary : iri | '(' path ')'. -/
def pPrimary : Nat → P PathPrimary
  | 0, _ => none
  | n + 1, .punct "(" :: r => do
    let (p, r1) ← pPath n r
    match r1 with
    | .punct ")" :: r2 => some (.group p, r2)
    | _ => none
  | _ + 1, ts => do let (i, r) ← pIri ts; some (.iri i, r)
end

mutual
/-- nodeShapeBody : '{' constraint* '}'. -/
def pBody : Nat → P (List Constraint)
  | 0, _ => none
  | n + 1, .punct "{" :: r => do
    let (cs, r1) ← pConstraints n r
    match r1 with
    | .punct "}" :: r2 => some (cs, r2)
    | _ => none
  | _ + 1, _ => none
def pConstraints : Nat → P (List Constraint)
  | 0, _ => none
  | _ + 1, .punct "}" :: r => some ([], .punct "}" :: r)
  | n + 1, ts => do
    let (c, r1) ← pConstraint n ts
    let (cs, r2) ← pConstraints n r1
    some (c :: cs, r2)
/-- constraint : (nodeOr+ | propertyShape) '.'. -/
def pConstraint : Nat → P Constraint
  | 0, _ => none
  | n + 1, ts =>
    if startsNodeOr ts then do
      let (o, r1) ← pNodeOr ts
      let (os, r2) ← pNodeOrs (r1.length + 1) r1
      match r2 with
      | .punct "." :: r3 => some (.nodeOrs (o :: os), r3)
      | _ => none
    else do
      let (p, r1) ← pPath n ts
      let (items, r2) ← pItems n r1
      match r2 with
      | .punct "." :: r3 => some (.property p items, r3)
      | _ => none
/-- (propertyCount | propertyOr)*. -/
def pItems : Nat → P (List PropItem)
  | 0, _ => none
  | n + 1, ts =>
    match pCount ts with
    | some (c, r) => do let (is, r') ← pItems n r; some (c :: is, r')
    | none =>
      match pPropOr n ts with
      | some (o, r) => do let (is, r') ← pItems n r; some (o :: is, r')
      | none => some ([], ts)
/-- propertyOr : propertyNot ('|' propertyNot)*. -/
def pPropOr : Nat → P PropItem
  | 0, _ => none
  | n + 1, ts => do
    let (x, r) ← pPropNot n ts
    let (xs, r') ← pPropNotMore n r
    some (.or (x :: xs), r')
def pPropNotMore : Nat → P (List PropNot)
  | 0, _ => none
  | n + 1, .punct "|" :: r => do
    let (x, r1) ← pPropNot n r
    let (xs, r2) ← pPropNotMore n r1
    some (x :: xs, r2)
  | _ + 1, ts => some ([], ts)
/-- propertyNot : negation? propertyAtom. -/
def pPropNot : Nat → P PropNot
  | 0, _ => none
  | n + 1, .punct "!" :: r => do let (a, r') ← pAtom n r; some (.mk true a, r')
  | n + 1, ts => do let (a, r') ← pAtom n ts; some (.mk false a, r')
/-- propertyAtom : propertyType | nodeKind | shapeRef | propertyValue | nodeShapeBody;
    propertyType : iri;  shapeRef : ATPNAME_LN | ATPNAME_NS | '@' IRIREF;
    propertyValue : propertyParam '=' iriOrLiteralOrArray. -/
def pAtom : Nat → P PropAtom
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .atPnameLn p l :: r => some (.shapeRef (.pname p l), r)
    | .atPnameNs p :: r => some (.shapeRef (.pname p ""), r)
    | .punct "@" :: .iriref s :: r => some (.shapeRef (.ref s), r)
    | .punct "{" :: _ => do let (cs, r) ← pBody n ts; some (.body cs, r)
    | .word w :: .punct "=" :: r =>
      match propertyParamOf w with
      | some p => do let (v, r') ← pValue r; some (.value p v, r')
      | none => none
    | .word w :: r =>
      match nodeKindOf w with
      | some k => some (.nodeKind k, r)
      | none => none
    | _ => do let (i, r) ← pIri ts; some (.type i, r)
end

/-- targetClass : '->' iri+. -/
def pIriPlus : Nat → P (List Iri)
  | 0, _ => none
  | n + 1, ts =>
    match pIri ts with
    | some (i, r) => do let (is, r') ← pIriPlus n r; some (i :: is, r')
    | none => some ([], ts)

/-- nodeShape | shapeClass. -/
def pShapeDecl (fuel : Nat) : P ShapeDecl
  | .word "shape" :: r => do
    let (i, r1) ← pIri r
    match r1 with
    | .punct "->" :: r2 => do
      let (ts, r3) ← pIriPlus (r2.length + 1) r2
      if ts.isEmpty then none else do
      let (b, r4) ← pBody fuel r3
      some (.nodeShape i ts b, r4)
    | _ => do
      let (b, r2) ← pBody fuel r1
      some (.nodeShape i [] b, r2)
  | .word "shapeClass" :: r => do
    let (i, r1) ← pIri r
    let (b, r2) ← pBody fuel r1
    some (.shapeClass i b, r2)
  | _ => none

/-- directive : baseDecl | importsDecl | prefixDecl. -/
def pDirective : P Directive
  | .word "BASE" :: .iriref s :: r => some (.base s, r)
  | .word "IMPORTS" :: .iriref s :: r => some (.imports s, r)
  | .word "PREFIX" :: .pnameNs p :: .iriref s :: r => some (.prefix p s, r)
  | _ => none

def pDirectives : Nat → P (List Directive)
  | 0, _ => none
  | n + 1, ts =>
    match pDirective ts with
    | some (d, r) => do let (ds, r') ← pDirectives n r; some (d :: ds, r')
    | none => some ([], ts)

def pShapes (fuel : Nat) : Nat → P (List ShapeDecl)
  | 0, _ => none
  | _ + 1, [] => some ([], [])
  | n + 1, ts => do
    let (s, r) ← pShapeDecl fuel ts
    let (ss, r') ← pShapes fuel n r
    some (s :: ss, r')

/-- shaclDoc : directive* (nodeShape|shapeClass)* EOF. -/
def parseTokens (ts : List Tok) : Option ShaclDoc := do
  let fuel := 4 * ts.length + 4
  let (ds, r) ← pDirectives (ts.length + 1) ts
  let (ss, r') ← pShapes fuel (r.length + 1) r
  if r'.isEmpty then some { directives := ds, shapes := ss } else none

/-- Parse a SHACLC text to its abstract syntax ("must be parseable against this grammar"). -/
def parse (s : String) : Option ShaclDoc := do
  let ts ← lex s
  parseTokens ts

end Shaclc
end Owl2Verify.SemWeb.Full.ShapeSyntax
