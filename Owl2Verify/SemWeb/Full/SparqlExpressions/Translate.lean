import Owl2Verify.SemWeb.Full.SparqlExpressions.SyntaxTop
import Owl2Verify.SemWeb.Full.SparqlExpressions.Functions
/-
  Connecting section 19 to section 17: the meaning of tokens and the translation of the
  expression productions of the grammar into the evaluable expression language `Expr`.
  IRI expansion (prefixes, BASE, RFC 3986 resolution: 19.5) is a parameter `res`.
  All call sites of the non-deterministic functions get site number 0 (modelling note).
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-- The expression language over the syntactic graph patterns of EXISTS. -/
abbrev SExpr := Expr GroupGraphPattern

def dropChars (n : Nat) (s : String) : String := String.ofList (s.toList.drop n)

/-- Variable name: `?x` and `$x` are the same variable ("VAR1" and "VAR2"). -/
def Var.name : Var → String
  | .var1 t => dropChars 1 t.text
  | .var2 t => dropChars 1 t.text

/-- Text of a string literal token and the length of its delimiters. -/
def StringLit.rawAndDelim : StringLit → String × Nat
  | .short1 t => (t.text, 1)
  | .short2 t => (t.text, 1)
  | .long1 t => (t.text, 3)
  | .long2 t => (t.text, 3)

/-- The string value of a string literal: delimiters removed, escapes of 19.7 interpreted
(an invalid escape leaves the text as it is; a well-formed token has none). -/
def StringLit.value (s : StringLit) : String :=
  let p := s.rawAndDelim
  let cs := p.1.toList
  let body := (cs.drop p.2).take (cs.length - 2 * p.2)
  String.ofList ((unescapeString (body.length + 1) body).getD body)

def NumericLiteralUnsigned.term : NumericLiteralUnsigned → Term
  | .integer t => .lit (.typed t.text xsdInteger)
  | .decimal t => .lit (.typed t.text xsdDecimal)
  | .double t => .lit (.typed t.text xsdDouble)
def NumericLiteralPositive.term : NumericLiteralPositive → Term
  | .integer t => .lit (.typed t.text xsdInteger)
  | .decimal t => .lit (.typed t.text xsdDecimal)
  | .double t => .lit (.typed t.text xsdDouble)
def NumericLiteralNegative.term : NumericLiteralNegative → Term
  | .integer t => .lit (.typed t.text xsdInteger)
  | .decimal t => .lit (.typed t.text xsdDecimal)
  | .double t => .lit (.typed t.text xsdDouble)
/-- The unsigned number of a signed literal (for the note on AdditiveExpression in 19.8). -/
def NumericLiteralPositive.unsignedTerm : NumericLiteralPositive → Term
  | .integer t => .lit (.typed (dropChars 1 t.text) xsdInteger)
  | .decimal t => .lit (.typed (dropChars 1 t.text) xsdDecimal)
  | .double t => .lit (.typed (dropChars 1 t.text) xsdDouble)
def NumericLiteralNegative.unsignedTerm : NumericLiteralNegative → Term
  | .integer t => .lit (.typed (dropChars 1 t.text) xsdInteger)
  | .decimal t => .lit (.typed (dropChars 1 t.text) xsdDecimal)
  | .double t => .lit (.typed (dropChars 1 t.text) xsdDouble)
def NumericLiteral.term : NumericLiteral → Term
  | .unsigned n => n.term | .positive n => n.term | .negative n => n.term
def BooleanLiteral.term : BooleanLiteral → Term
  | .kwTrue => boolTerm true | .kwFalse => boolTerm false

/-- RDF literal of the grammar: the language tag drops its `@`. -/
def RDFLiteral.term (res : Iri → String) : RDFLiteral → Term
  | .plain s => .lit (.plain s.value none)
  | .lang s l => .lit (.plain s.value (some (dropChars 1 l.text)))
  | .typed s dt => .lit (.typed s.value (res dt))

mutual
/-- [110] -/
def exprE (res : Iri → String) : Expression → SExpr
  | .mk e => orE res e
/-- [111] -/
def orE (res : Iri → String) : ConditionalOrExpression → SExpr
  | .mk f r => orRest res (andE res f) r
def orRest (res : Iri → String) (acc : SExpr) : List ConditionalAndExpression → SExpr
  | [] => acc
  | x :: xs => orRest res (.binary .or acc (andE res x)) xs
/-- [112] -/
def andE (res : Iri → String) : ConditionalAndExpression → SExpr
  | .mk f r => andRest res (vlE res f) r
def andRest (res : Iri → String) (acc : SExpr) : List ValueLogical → SExpr
  | [] => acc
  | x :: xs => andRest res (.binary .and acc (vlE res x)) xs
/-- [113] -/
def vlE (res : Iri → String) : ValueLogical → SExpr
  | .mk e => relE res e
/-- [114] -/
def relE (res : Iri → String) : RelationalExpression → SExpr
  | .mk l none => numE res l
  | .mk l (some t) =>
      match t with
      | .eq e => .binary .eq (numE res l) (numE res e)
      | .ne e => .binary .ne (numE res l) (numE res e)
      | .lt e => .binary .lt (numE res l) (numE res e)
      | .gt e => .binary .gt (numE res l) (numE res e)
      | .le e => .binary .le (numE res l) (numE res e)
      | .ge e => .binary .ge (numE res l) (numE res e)
      | .inList es => .inList false (numE res l) (elistE res es)
      | .notInList es => .inList true (numE res l) (elistE res es)
/-- [115] -/
def numE (res : Iri → String) : NumericExpression → SExpr
  | .mk e => addE res e
/-- [116], with the note of 19.8: a signed number "produce[s] an addition or subtraction of the
unsigned number"; the following `*`/`/` operands bind to the unsigned number. -/
def addE (res : Iri → String) : AdditiveExpression → SExpr
  | .mk f r => addRest res (mulE res f) r
def addRest (res : Iri → String) (acc : SExpr) : List AdditiveTail → SExpr
  | [] => acc
  | .plus e :: xs => addRest res (.binary .add acc (mulE res e)) xs
  | .minus e :: xs => addRest res (.binary .sub acc (mulE res e)) xs
  | .signedPositive n ops :: xs =>
      addRest res (.binary .add acc (mulOps res (.term n.unsignedTerm) ops)) xs
  | .signedNegative n ops :: xs =>
      addRest res (.binary .sub acc (mulOps res (.term n.unsignedTerm) ops)) xs
/-- [117] -/
def mulE (res : Iri → String) : MultiplicativeExpression → SExpr
  | .mk f r => mulOps res (unE res f) r
def mulOps (res : Iri → String) (acc : SExpr) : List MulOp → SExpr
  | [] => acc
  | .times e :: xs => mulOps res (.binary .mul acc (unE res e)) xs
  | .divide e :: xs => mulOps res (.binary .div acc (unE res e)) xs
/-- [118] -/
def unE (res : Iri → String) : UnaryExpression → SExpr
  | .not e => .unary .not (primE res e)
  | .plus e => .unary .uplus (primE res e)
  | .minus e => .unary .uminus (primE res e)
  | .primary e => primE res e
/-- [119] -/
def primE (res : Iri → String) : PrimaryExpression → SExpr
  | .bracketted e => brE res e
  | .builtInCall b => biE res b
  | .iriOrFunction f => iofE res f
  | .rdfLiteral l => .term (l.term res)
  | .numericLiteral n => .term n.term
  | .booleanLiteral b => .term b.term
  | .var v => .var v.name
/-- [120] -/
def brE (res : Iri → String) : BrackettedExpression → SExpr
  | .mk e => exprE res e
/-- [72] -/
def elistE (res : Iri → String) : ExpressionList → List SExpr
  | .nil _ => []
  | .list f r => exprE res f :: exprList res r
def exprList (res : Iri → String) : List Expression → List SExpr
  | [] => []
  | e :: r => exprE res e :: exprList res r
/-- [128] -/
def iofE (res : Iri → String) : IriOrFunction → SExpr
  | .mk i none => .term (.iri (res i))
  | .mk i (some a) => callE res i a
/-- [70] -/
def fcE (res : Iri → String) : FunctionCall → SExpr
  | .mk i a => callE res i a
/-- A call of an extension function; with DISTINCT it is a custom aggregate (19.8). -/
def callE (res : Iri → String) (i : Iri) : ArgList → SExpr
  | .nil _ => .ext (res i) []
  | .args false f r => .ext (res i) (exprE res f :: exprList res r)
  | .args true f r => .agg (.custom (res i)) true (exprE res f :: exprList res r) none
/-- [121] -/
def biE (res : Iri → String) : BuiltInCall → SExpr
  | .aggregate a => aggE res a
  | .str e => .call .str 0 [exprE res e]
  | .lang e => .call .lang 0 [exprE res e]
  | .langMatches a b => .call .langMatches 0 [exprE res a, exprE res b]
  | .datatype e => .call .datatype 0 [exprE res e]
  | .bound v => .bound v.name
  | .iri e => .call .iri 0 [exprE res e]
  | .uri e => .call .iri 0 [exprE res e]
  | .bnode e => .call .bnode 0 [exprE res e]
  | .bnodeNil _ => .call .bnode 0 []
  | .rand _ => .call .rand 0 []
  | .abs e => .call .abs 0 [exprE res e]
  | .ceil e => .call .ceil 0 [exprE res e]
  | .floor e => .call .floor 0 [exprE res e]
  | .round e => .call .round 0 [exprE res e]
  | .concat l => .call .concat 0 (elistE res l)
  | .substr s => substrE res s
  | .strlen e => .call .strlen 0 [exprE res e]
  | .replace r => replE res r
  | .ucase e => .call .ucase 0 [exprE res e]
  | .lcase e => .call .lcase 0 [exprE res e]
  | .encodeForUri e => .call .encodeForUri 0 [exprE res e]
  | .contains a b => .call .contains 0 [exprE res a, exprE res b]
  | .strstarts a b => .call .strstarts 0 [exprE res a, exprE res b]
  | .strends a b => .call .strends 0 [exprE res a, exprE res b]
  | .strbefore a b => .call .strbefore 0 [exprE res a, exprE res b]
  | .strafter a b => .call .strafter 0 [exprE res a, exprE res b]
  | .year e => .call .year 0 [exprE res e]
  | .month e => .call .month 0 [exprE res e]
  | .day e => .call .day 0 [exprE res e]
  | .hours e => .call .hours 0 [exprE res e]
  | .minutes e => .call .minutes 0 [exprE res e]
  | .seconds e => .call .seconds 0 [exprE res e]
  | .timezone e => .call .timezone 0 [exprE res e]
  | .tz e => .call .tz 0 [exprE res e]
  | .now _ => .call .now 0 []
  | .uuid _ => .call .uuid 0 []
  | .struuid _ => .call .struuid 0 []
  | .md5 e => .call .md5 0 [exprE res e]
  | .sha1 e => .call .sha1 0 [exprE res e]
  | .sha256 e => .call .sha256 0 [exprE res e]
  | .sha384 e => .call .sha384 0 [exprE res e]
  | .sha512 e => .call .sha512 0 [exprE res e]
  | .coalesce l => .coalesce (elistE res l)
  | .ifE c t e => .ifE (exprE res c) (exprE res t) (exprE res e)
  | .strlang a b => .call .strlang 0 [exprE res a, exprE res b]
  | .strdt a b => .call .strdt 0 [exprE res a, exprE res b]
  | .sameTerm a b => .sameTerm (exprE res a) (exprE res b)
  | .isIri e => .call .isIri 0 [exprE res e]
  | .isUri e => .call .isIri 0 [exprE res e]
  | .isBlank e => .call .isBlank 0 [exprE res e]
  | .isLiteral e => .call .isLiteral 0 [exprE res e]
  | .isNumeric e => .call .isNumeric 0 [exprE res e]
  | .regex r => regexE res r
  | .exists (.mk g) => .exists false g
  | .notExists (.mk g) => .exists true g
/-- [122] -/
def regexE (res : Iri → String) : RegexExpression → SExpr
  | .mk t p none => .call .regex 0 [exprE res t, exprE res p]
  | .mk t p (some f) => .call .regex 0 [exprE res t, exprE res p, exprE res f]
/-- [123] -/
def substrE (res : Iri → String) : SubstringExpression → SExpr
  | .mk s st none => .call .substr 0 [exprE res s, exprE res st]
  | .mk s st (some l) => .call .substr 0 [exprE res s, exprE res st, exprE res l]
/-- [124] -/
def replE (res : Iri → String) : StrReplaceExpression → SExpr
  | .mk a p r none => .call .replace 0 [exprE res a, exprE res p, exprE res r]
  | .mk a p r (some f) => .call .replace 0 [exprE res a, exprE res p, exprE res r, exprE res f]
/-- [127] -/
def aggE (res : Iri → String) : Aggregate → SExpr
  | .count d .star => .agg .count d [] none
  | .count d (.expr e) => .agg .count d [exprE res e] none
  | .sum d e => .agg .sum d [exprE res e] none
  | .min d e => .agg .min d [exprE res e] none
  | .max d e => .agg .max d [exprE res e] none
  | .avg d e => .agg .avg d [exprE res e] none
  | .sample d e => .agg .sample d [exprE res e] none
  | .groupConcat d e sep => .agg .groupConcat d [exprE res e] (sep.map StringLit.value)
end

/-- [69] Constraint -/
def constraintE (res : Iri → String) : Constraint → SExpr
  | .bracketted e => brE res e
  | .builtInCall b => biE res b
  | .functionCall f => fcE res f

end Owl2Verify.SemWeb.Full.SparqlExpressions
