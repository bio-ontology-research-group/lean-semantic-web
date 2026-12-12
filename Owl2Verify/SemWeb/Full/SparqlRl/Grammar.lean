import Owl2Verify.SemWeb.Full.SparqlRl.Ebnf
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Grammar

  SPARQL 1.2 RL, Section 7 "SPARQL-RL Grammar": every production [1]-[161] of 7.6 as data,
  with white space (7.2) and comments (7.3) as the skip expression, the grammar notes
  (case-insensitive keywords except `a`), the version labels (7.1), escape sequences (7.5),
  the allowed code points (7), the prologue processing for BASE and PREFIX (7.4, with IRI
  resolution as a parameter), and the media type (Appendix C).
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.Grammar
open Owl2Verify.SemWeb.Full.SparqlRl.Ebnf

/-! ## Notation for transcribing productions -/

/-- A quoted string; 7.6 note 2: "Keywords are case-insensitive except for 'a'". -/
def k (s : String) : GE := .lit s (s != "a")
def n (s : String) : GE := .nt s
def sq (l : List GE) : GE := GE.seqL l
def al (l : List GE) : GE := GE.altL l
def o (e : GE) : GE := .opt e
def st (e : GE) : GE := .star e
def pl (e : GE) : GE := .plus e
def c1 (c : Char) : GE := .cls [ch c]
def cs (l : List (Nat × Nat)) : GE := .cls l
def hx (a b : Nat) : Nat × Nat := (a, b)

def P (num name : String) (rhs : GE) : Production := { num := num, name := name, rhs := rhs }
def Tm (num name : String) (rhs : GE) : Production :=
  { num := num, name := name, rhs := rhs, terminal := true }

/-- `'K' '(' Expression ')'` and friends for [126]. -/
def call1 (kw : String) : GE := sq [k kw, k "(", n "Expression", k ")"]
def call2 (kw : String) : GE := sq [k kw, k "(", n "Expression", k ",", n "Expression", k ")"]
def call3 (kw : String) : GE :=
  sq [k kw, k "(", n "Expression", k ",", n "Expression", k ",", n "Expression", k ")"]

/-- The five alternatives `iri | RDFLiteral | NumericLiteral | BooleanLiteral | BlankNode`. -/
def termAlts : List GE := [n "iri", n "RDFLiteral", n "NumericLiteral", n "BooleanLiteral", n "BlankNode"]

/-! ## 7.6 Productions [1]-[126] -/

def prodsSyntax : List Production := [
  P "1" "RuleSet" (n "RuleOrDataBlock"),
  P "2" "RuleOrDataBlock" (sq [n "Prologue", o (sq [pl (n "RuleOrData"), st (sq [n "Prologue1", st (n "RuleOrData")])])]),
  P "3" "RuleOrData" (al [n "Rule", n "Data"]),
  P "4" "Prologue" (st (n "Prologue1")),
  P "5" "Prologue1" (al [n "BaseDecl", n "PrefixDecl", n "VersionDecl", n "ImportsDecl"]),
  P "6" "BaseDecl" (sq [k "BASE", n "IRIREF"]),
  P "7" "PrefixDecl" (sq [k "PREFIX", n "PNAME_NS", n "IRIREF"]),
  P "8" "VersionDecl" (sq [k "VERSION", n "VersionSpecifier"]),
  P "9" "VersionSpecifier" (al [n "STRING_LITERAL1", n "STRING_LITERAL2"]),
  P "10" "ImportsDecl" (sq [k "IMPORTS", n "iri"]),
  P "11" "Rule" (sq [k "RULE", o (n "iri"), n "HeadTemplate", k "WHERE", o (k "GROUND"), n "BodyPattern"]),
  P "12" "Data" (sq [k "DATA", k "{", o (n "DataTriplesBlock"), k "}"]),
  P "13" "HeadTemplate" (sq [k "{", o (n "HeadTemplateBlock"), k "}"]),
  P "14" "BodyPattern" (sq [k "{", o (n "BodyTriplesBlock"),
    st (sq [n "BodyNotTriples", o (k "."), o (n "BodyTriplesBlock")]), k "}"]),
  P "15" "BodyNotTriples" (al [n "Filter", n "Negation", n "Assignment", n "GroupAggregate"]),
  P "16" "Filter" (sq [k "FILTER", n "Constraint"]),
  P "17" "Constraint" (al [n "BrackettedExpression", n "BuiltInCall", n "FunctionCall"]),
  P "18" "Negation" (sq [k "NOT", o (k "GROUND"), k "{", n "NegationPattern", k "}"]),
  P "19" "NegationPattern" (sq [o (n "BodyTriplesBlock"),
    st (sq [n "NegationPatternNotTriples", o (k "."), o (n "BodyTriplesBlock")])]),
  P "20" "NegationPatternNotTriples" (n "Filter"),
  P "21" "Assignment" (sq [k "SET", k "(", n "Var", k ":=", n "Expression", k ")"]),
  P "22" "GroupAggregate" (sq [k "GROUP", o (sq [k "BY", n "ListVars"]), k "{", n "GroupPattern", k "}",
    al [n "ANON", sq [k "[", n "AggregationAssignments", k "]"]]]),
  P "23" "GroupPattern" (sq [o (n "BodyTriplesBlock"),
    st (sq [n "GroupPatternNotTriples", o (k "."), o (n "BodyTriplesBlock")])]),
  P "24" "GroupPatternNotTriples" (al [n "Filter", n "Assignment"]),
  P "25" "ListVars" (pl (n "Var")),
  P "26" "AggregationAssignments" (o (sq [n "AggregationAssignment", st (sq [k ",", n "AggregationAssignment"])])),
  P "27" "AggregationAssignment" (sq [n "Var", k ":=", n "AggregationFunction"]),
  P "28" "AggregationFunction" (al [sq [k "COUNT", k "(", o (k "DISTINCT"), n "VarOrStar", k ")"],
    sq [k "MIN", k "(", n "Var", k ")"], sq [k "MAX", k "(", n "Var", k ")"],
    sq [k "SUM", k "(", n "Var", k ")"]]),
  P "29" "VarOrStar" (al [n "Var", k "*"]),
  P "30" "DataTriplesBlock" (sq [n "TriplesSameSubjectData", o (sq [k ".", o (n "DataTriplesBlock")])]),
  P "31" "TriplesSameSubjectData" (al [sq [n "RDFTermData", n "PropertyListNotEmptyData"],
    sq [n "TriplesNodeData", n "PropertyListData"], n "ReifiedTripleBlockData"]),
  P "32" "PropertyListData" (o (n "PropertyListNotEmptyData")),
  P "33" "PropertyListNotEmptyData" (sq [n "VerbData", n "ObjectListData",
    st (sq [k ";", o (sq [n "VerbData", n "ObjectListData"])])]),
  P "34" "VerbData" (al [n "iri", k "a"]),
  P "35" "ObjectListData" (sq [n "ObjectData", st (sq [k ",", n "ObjectData"])]),
  P "36" "ObjectData" (sq [n "GraphNodeData", n "AnnotationData"]),
  P "37" "GraphNodeData" (al [n "RDFTermData", n "TriplesNodeData", n "ReifiedTripleData"]),
  P "38" "TriplesNodeData" (al [n "CollectionData", n "BlankNodePropertyListData"]),
  P "39" "BlankNodePropertyListData" (sq [k "[", n "PropertyListNotEmptyData", k "]"]),
  P "40" "CollectionData" (sq [k "(", pl (n "GraphNodeData"), k ")"]),
  P "41" "AnnotationData" (st (al [n "ReifierData", n "AnnotationBlockData"])),
  P "42" "AnnotationBlockData" (sq [k "{|", n "PropertyListNotEmptyData", k "|}"]),
  P "43" "ReifierData" (sq [k "~", o (n "ReifierIdData")]),
  P "44" "ReifierIdData" (al [n "iri", n "BlankNode"]),
  P "45" "ReifiedTripleBlockData" (sq [n "ReifiedTripleData", n "PropertyListData"]),
  P "46" "ReifiedTripleData" (sq [k "<<", n "ReifiedTripleSubjectData", n "VerbData",
    n "ReifiedTripleObjectData", o (n "ReifierData"), k ">>"]),
  P "47" "ReifiedTripleSubjectData" (al (termAlts ++ [n "ReifiedTripleData", n "TripleTermData"])),
  P "48" "ReifiedTripleObjectData" (al (termAlts ++ [n "ReifiedTripleData", n "TripleTermData"])),
  P "49" "TripleTermData" (sq [k "<<(", n "TripleTermSubjectData", n "VerbData",
    n "TripleTermObjectData", k ")>>"]),
  P "50" "TripleTermSubjectData" (al (termAlts ++ [n "TripleTermData"])),
  P "51" "TripleTermObjectData" (al (termAlts ++ [n "TripleTermData"])),
  P "52" "HeadTemplateBlock" (n "TriplesBlockTemplate"),
  P "53" "TriplesBlockTemplate" (sq [n "TriplesSameSubjectTemplate", o (sq [k ".", o (n "TriplesBlockTemplate")])]),
  P "54" "TriplesSameSubjectTemplate" (al [sq [n "VarOrRDFTerm", n "PropertyListNotEmptyTemplate"],
    sq [n "TriplesNodeTemplate", n "PropertyListTemplate"], n "ReifiedTripleBlockTemplate"]),
  P "55" "PropertyListTemplate" (o (n "PropertyListNotEmptyTemplate")),
  P "56" "PropertyListNotEmptyTemplate" (sq [n "Verb", n "ObjectListTemplate",
    st (sq [k ";", o (sq [n "Verb", n "ObjectListTemplate"])])]),
  P "57" "ObjectListTemplate" (sq [n "ObjectTemplate", st (sq [k ",", n "ObjectTemplate"])]),
  P "58" "ObjectTemplate" (sq [n "GraphNodeTemplate", n "AnnotationTemplate"]),
  P "59" "GraphNodeTemplate" (al [n "VarOrRDFTerm", n "TriplesNodeTemplate", n "ReifiedTriple"]),
  P "60" "TriplesNodeTemplate" (al [n "CollectionTemplate", n "BlankNodePropertyListTemplate"]),
  P "61" "BlankNodePropertyListTemplate" (sq [k "[", n "PropertyListNotEmptyTemplate", k "]"]),
  P "62" "CollectionTemplate" (sq [k "(", pl (n "GraphNodeTemplate"), k ")"]),
  P "63" "AnnotationTemplate" (st (al [n "Reifier", n "AnnotationBlockTemplate"])),
  P "64" "AnnotationBlockTemplate" (sq [k "{|", n "PropertyListNotEmptyTemplate", k "|}"]),
  P "65" "ReifiedTripleBlockTemplate" (sq [n "ReifiedTriple", n "PropertyListTemplate"]),
  P "66" "BodyTriplesBlock" (n "TriplesBlockPattern"),
  P "67" "TriplesBlockPattern" (sq [n "TriplesSameSubjectPattern", o (sq [k ".", o (n "TriplesBlockPattern")])]),
  P "68" "ReifiedTripleBlockPattern" (sq [n "ReifiedTriple", n "PropertyListPattern"]),
  P "69" "TriplesSameSubjectPattern" (al [sq [n "VarOrRDFTerm", n "PropertyListNotEmptyPattern"],
    sq [n "TriplesNodePattern", n "PropertyListPattern"], n "ReifiedTripleBlockPattern"]),
  P "70" "PropertyListPattern" (o (n "PropertyListNotEmptyPattern")),
  P "71" "PropertyListNotEmptyPattern" (sq [al [n "VerbPath", n "Var"], n "ObjectListPattern",
    st (sq [k ";", o (sq [al [n "VerbPath", n "Var"], n "ObjectListPattern"])])]),
  P "72" "ObjectListPattern" (sq [n "ObjectPattern", st (sq [k ",", n "ObjectPattern"])]),
  P "73" "ObjectPattern" (sq [n "GraphNodePattern", n "AnnotationPattern"]),
  P "74" "TriplesNodePattern" (al [n "CollectionPattern", n "BlankNodePropertyListPattern"]),
  P "75" "BlankNodePropertyListPattern" (sq [k "[", n "PropertyListNotEmptyPattern", k "]"]),
  P "76" "CollectionPattern" (sq [k "(", pl (n "GraphNodePattern"), k ")"]),
  P "77" "AnnotationPattern" (st (al [n "Reifier", n "AnnotationBlockPattern"])),
  P "78" "AnnotationBlockPattern" (sq [k "{|", n "PropertyListNotEmptyPattern", k "|}"]),
  P "79" "GraphNodePattern" (al [n "VarOrRDFTerm", n "TriplesNodePattern", n "ReifiedTriple"]),
  P "80" "Reifier" (sq [k "~", o (n "ReifierId")]),
  P "81" "ReifierId" (al [n "Var", n "iri", n "BlankNode"]),
  P "82" "ReifiedTriple" (sq [k "<<", n "ReifiedTripleSubject", n "Verb", n "ReifiedTripleObject",
    o (n "Reifier"), k ">>"]),
  P "83" "ReifiedTripleSubject" (al ([n "Var"] ++ termAlts ++ [n "ReifiedTriple", n "TripleTerm"])),
  P "84" "ReifiedTripleObject" (al ([n "Var"] ++ termAlts ++ [n "ReifiedTriple", n "TripleTerm"])),
  P "85" "TripleTerm" (sq [k "<<(", n "TripleTermSubject", n "Verb", n "TripleTermObject", k ")>>"]),
  P "86" "TripleTermSubject" (al ([n "Var"] ++ termAlts ++ [n "TripleTerm"])),
  P "87" "TripleTermObject" (al ([n "Var"] ++ termAlts ++ [n "TripleTerm"])),
  P "88" "Verb" (al [n "VarOrIri", k "a"]),
  P "89" "VerbPath" (n "Path"),
  P "90" "Path" (n "PathSequence"),
  P "91" "PathSequence" (sq [n "PathEltOrInverse", st (sq [k "/", n "PathEltOrInverse"])]),
  P "92" "PathEltOrInverse" (al [n "PathElt", sq [k "^", n "PathElt"]]),
  P "93" "PathElt" (al [n "iri", k "a", sq [k "(", n "Path", k ")"]]),
  P "94" "RDFTermData" (al (termAlts ++ [n "NIL", n "TripleTermData"])),
  P "95" "VarOrRDFTerm" (al ([n "Var"] ++ termAlts ++ [n "NIL", n "TripleTerm"])),
  P "96" "VarOrIri" (al [n "Var", n "iri"]),
  P "97" "Var" (al [n "VAR1", n "VAR2"]),
  P "98" "RDFLiteral" (sq [n "String", o (al [n "LANG_DIR", sq [k "^^", n "iri"]])]),
  P "99" "NumericLiteral" (al [n "NumericLiteralUnsigned", n "NumericLiteralPositive", n "NumericLiteralNegative"]),
  P "100" "NumericLiteralUnsigned" (al [n "INTEGER", n "DECIMAL", n "DOUBLE"]),
  P "101" "NumericLiteralPositive" (al [n "INTEGER_POSITIVE", n "DECIMAL_POSITIVE", n "DOUBLE_POSITIVE"]),
  P "102" "NumericLiteralNegative" (al [n "INTEGER_NEGATIVE", n "DECIMAL_NEGATIVE", n "DOUBLE_NEGATIVE"]),
  P "103" "BooleanLiteral" (al [k "true", k "false"]),
  P "104" "String" (al [n "STRING_LITERAL1", n "STRING_LITERAL2", n "STRING_LITERAL_LONG1", n "STRING_LITERAL_LONG2"]),
  P "105" "iri" (al [n "IRIREF", n "PrefixedName"]),
  P "106" "PrefixedName" (al [n "PNAME_LN", n "PNAME_NS"]),
  P "107" "BlankNode" (al [n "BLANK_NODE_LABEL", n "ANON"]),
  P "108" "Expression" (n "ConditionalOrExpression"),
  P "109" "ConditionalOrExpression" (sq [n "ConditionalAndExpression", st (sq [k "||", n "ConditionalAndExpression"])]),
  P "110" "ConditionalAndExpression" (sq [n "ValueLogical", st (sq [k "&&", n "ValueLogical"])]),
  P "111" "ValueLogical" (n "RelationalExpression"),
  P "112" "RelationalExpression" (sq [n "NumericExpression", o (al [
    sq [k "=", n "NumericExpression"], sq [k "!=", n "NumericExpression"],
    sq [k "<", n "NumericExpression"], sq [k ">", n "NumericExpression"],
    sq [k "<=", n "NumericExpression"], sq [k ">=", n "NumericExpression"],
    sq [k "IN", n "ExpressionList"], sq [k "NOT", k "IN", n "ExpressionList"]])]),
  P "113" "NumericExpression" (n "AdditiveExpression"),
  P "114" "AdditiveExpression" (sq [n "MultiplicativeExpression", st (al [
    sq [k "+", n "MultiplicativeExpression"], sq [k "-", n "MultiplicativeExpression"],
    sq [al [n "NumericLiteralPositive", n "NumericLiteralNegative"],
        st (al [sq [k "*", n "UnaryExpression"], sq [k "/", n "UnaryExpression"]])]])]),
  P "115" "MultiplicativeExpression" (sq [n "UnaryExpression",
    st (al [sq [k "*", n "UnaryExpression"], sq [k "/", n "UnaryExpression"]])]),
  P "116" "UnaryExpression" (al [sq [k "!", n "PrimaryExpression"], sq [k "+", n "PrimaryExpression"],
    sq [k "-", n "PrimaryExpression"], n "PrimaryExpression"]),
  P "117" "PrimaryExpression" (al [n "BrackettedExpression", n "BuiltInCall", n "iriOrFunction",
    n "RDFLiteral", n "NumericLiteral", n "BooleanLiteral", n "Var", n "ExprTripleTerm"]),
  P "118" "FunctionCall" (sq [n "iri", n "ArgList"]),
  P "119" "ArgList" (al [n "NIL", sq [k "(", n "Expression", st (sq [k ",", n "Expression"]), k ")"]]),
  P "120" "ExpressionList" (al [n "NIL", sq [k "(", n "Expression", st (sq [k ",", n "Expression"]), k ")"]]),
  P "121" "iriOrFunction" (sq [n "iri", o (n "ArgList")]),
  P "122" "ExprTripleTerm" (sq [k "<<(", n "ExprTripleTermSubject", n "Verb", n "ExprTripleTermObject", k ")>>"]),
  P "123" "ExprTripleTermSubject" (al [n "iri", n "RDFLiteral", n "NumericLiteral", n "BooleanLiteral", n "Var"]),
  P "124" "ExprTripleTermObject" (al [n "iri", n "RDFLiteral", n "NumericLiteral", n "BooleanLiteral", n "Var",
    n "ExprTripleTerm"]),
  P "125" "BrackettedExpression" (sq [k "(", n "Expression", k ")"]),
  P "126" "BuiltInCall" (al [call1 "STR", call1 "LANG", call2 "LANGMATCHES", call1 "LANGDIR",
    call1 "DATATYPE", call1 "IRI", call1 "URI",
    sq [k "BNODE", al [sq [k "(", n "Expression", k ")"], n "NIL"]],
    call1 "ABS", call1 "CEIL", call1 "FLOOR", call1 "ROUND", sq [k "CONCAT", n "ExpressionList"],
    sq [k "SUBSTR", k "(", n "Expression", k ",", n "Expression", o (sq [k ",", n "Expression"]), k ")"],
    call1 "STRLEN",
    sq [k "REPLACE", k "(", n "Expression", k ",", n "Expression", k ",", n "Expression",
      o (sq [k ",", n "Expression"]), k ")"],
    call1 "UCASE", call1 "LCASE", call1 "ENCODE_FOR_URI", call2 "CONTAINS", call2 "STRSTARTS",
    call2 "STRENDS", call2 "STRBEFORE", call2 "STRAFTER", call1 "YEAR", call1 "MONTH", call1 "DAY",
    call1 "HOURS", call1 "MINUTES", call1 "SECONDS", call1 "TIMEZONE", call1 "TZ",
    sq [k "NOW", n "NIL"], sq [k "UUID", n "NIL"], sq [k "STRUUID", n "NIL"],
    call3 "IF", call2 "STRLANG", call3 "STRLANGDIR", call2 "STRDT", call2 "sameTerm",
    call1 "isIRI", call1 "isURI", call1 "isBLANK", call1 "isLITERAL", call1 "isNUMERIC",
    call1 "hasLANG", call1 "hasLANGDIR",
    sq [k "REGEX", k "(", n "Expression", k ",", n "Expression", o (sq [k ",", n "Expression"]), k ")"],
    call1 "isTRIPLE", call3 "TRIPLE", call1 "SUBJECT", call1 "PREDICATE", call1 "OBJECT"])]

/-! ## 7.6 Productions for terminals [127]-[161] -/

def wsRanges : List (Nat × Nat) := [hx 0x20 0x20, hx 0x9 0x9, hx 0xD 0xD, hx 0xA 0xA]
def digit : GE := cs [rg '0' '9']

def prodsTerminals : List Production := [
  Tm "127" "IRIREF" (sq [c1 '<', st (al [.ncls [ch '<', ch '>', ch '"', ch '{', ch '}', ch '|', ch '^',
    ch '`', ch '\\', hx 0x00 0x20], n "UCHAR"]), c1 '>']),
  Tm "128" "PNAME_NS" (sq [o (n "PN_PREFIX"), c1 ':']),
  Tm "129" "PNAME_LN" (sq [n "PNAME_NS", n "PN_LOCAL"]),
  Tm "130" "BLANK_NODE_LABEL" (sq [k "_:", al [n "PN_CHARS_U", digit],
    o (sq [st (al [n "PN_CHARS", c1 '.']), n "PN_CHARS"])]),
  Tm "131" "VAR1" (sq [c1 '?', n "VARNAME"]),
  Tm "132" "VAR2" (sq [c1 '$', n "VARNAME"]),
  Tm "133" "LANG_DIR" (sq [c1 '@', pl (cs [rg 'a' 'z', rg 'A' 'Z']),
    st (sq [c1 '-', pl (cs [rg 'a' 'z', rg 'A' 'Z', rg '0' '9'])]),
    o (sq [k "--", pl (cs [rg 'a' 'z', rg 'A' 'Z'])])]),
  Tm "134" "INTEGER" (pl digit),
  Tm "135" "DECIMAL" (sq [st digit, c1 '.', pl digit]),
  Tm "136" "DOUBLE" (sq [al [sq [pl digit, o (sq [c1 '.', st digit])], sq [c1 '.', pl digit]],
    cs [ch 'e', ch 'E'], o (cs [ch '+', ch '-']), pl digit]),
  Tm "137" "INTEGER_POSITIVE" (sq [c1 '+', n "INTEGER"]),
  Tm "138" "DECIMAL_POSITIVE" (sq [c1 '+', n "DECIMAL"]),
  Tm "139" "DOUBLE_POSITIVE" (sq [c1 '+', n "DOUBLE"]),
  Tm "140" "INTEGER_NEGATIVE" (sq [c1 '-', n "INTEGER"]),
  Tm "141" "DECIMAL_NEGATIVE" (sq [c1 '-', n "DECIMAL"]),
  Tm "142" "DOUBLE_NEGATIVE" (sq [c1 '-', n "DOUBLE"]),
  Tm "143" "STRING_LITERAL1" (sq [c1 '\'', st (al [.ncls [hx 0x27 0x27, hx 0x5C 0x5C, hx 0xA 0xA, hx 0xD 0xD],
    n "ECHAR", n "UCHAR"]), c1 '\'']),
  Tm "144" "STRING_LITERAL2" (sq [c1 '"', st (al [.ncls [hx 0x22 0x22, hx 0x5C 0x5C, hx 0xA 0xA, hx 0xD 0xD],
    n "ECHAR", n "UCHAR"]), c1 '"']),
  Tm "145" "STRING_LITERAL_LONG1" (sq [k "'''", st (sq [o (al [k "'", k "''"]),
    al [.ncls [ch '\'', ch '\\'], n "ECHAR", n "UCHAR"]]), k "'''"]),
  Tm "146" "STRING_LITERAL_LONG2" (sq [k "\"\"\"", st (sq [o (al [k "\"", k "\"\""]),
    al [.ncls [ch '"', ch '\\'], n "ECHAR", n "UCHAR"]]), k "\"\"\""]),
  Tm "147" "ECHAR" (sq [c1 '\\', cs [ch 't', ch 'b', ch 'n', ch 'r', ch 'f', ch '\\', ch '"', ch '\'']]),
  Tm "148" "UCHAR" (al [sq [k "\\u", n "HEX", n "HEX", n "HEX", n "HEX"],
    sq [k "\\U", n "HEX", n "HEX", n "HEX", n "HEX", n "HEX", n "HEX", n "HEX", n "HEX"]]),
  Tm "149" "NIL" (sq [c1 '(', st (n "WS"), c1 ')']),
  Tm "150" "WS" (cs wsRanges),
  Tm "151" "ANON" (sq [c1 '[', st (n "WS"), c1 ']']),
  Tm "152" "PN_CHARS_BASE" (cs [rg 'A' 'Z', rg 'a' 'z', hx 0x00C0 0x00D6, hx 0x00D8 0x00F6,
    hx 0x00F8 0x02FF, hx 0x0370 0x037D, hx 0x037F 0x1FFF, hx 0x200C 0x200D, hx 0x2070 0x218F,
    hx 0x2C00 0x2FEF, hx 0x3001 0xD7FF, hx 0xF900 0xFDCF, hx 0xFDF0 0xFFFD, hx 0x10000 0xEFFFF]),
  Tm "153" "PN_CHARS_U" (al [n "PN_CHARS_BASE", c1 '_']),
  Tm "154" "VARNAME" (sq [al [n "PN_CHARS_U", digit],
    st (al [n "PN_CHARS_U", digit, cs [hx 0x00B7 0x00B7, hx 0x0300 0x036F, hx 0x203F 0x2040]])]),
  Tm "155" "PN_CHARS" (al [n "PN_CHARS_U", c1 '-', digit,
    cs [hx 0x00B7 0x00B7, hx 0x0300 0x036F, hx 0x203F 0x2040]]),
  Tm "156" "PN_PREFIX" (sq [n "PN_CHARS_BASE", o (sq [st (al [n "PN_CHARS", c1 '.']), n "PN_CHARS"])]),
  Tm "157" "PN_LOCAL" (sq [al [n "PN_CHARS_U", c1 ':', digit, n "PLX"],
    o (sq [st (al [n "PN_CHARS", c1 '.', c1 ':', n "PLX"]), al [n "PN_CHARS", c1 ':', n "PLX"]])]),
  Tm "158" "PLX" (al [n "PERCENT", n "PN_LOCAL_ESC"]),
  Tm "159" "PERCENT" (sq [c1 '%', n "HEX", n "HEX"]),
  Tm "160" "HEX" (cs [rg '0' '9', rg 'A' 'F', rg 'a' 'f']),
  Tm "161" "PN_LOCAL_ESC" (sq [c1 '\\', cs [ch '_', ch '~', ch '.', ch '-', ch '!', ch '$', ch '&',
    ch '\'', ch '(', ch ')', ch '*', ch '+', ch ',', ch ';', ch '=', ch '/', ch '?', ch '#', ch '@',
    ch '%']])]

/-- 7.2 white space and 7.3 comments: "Comments start with a # outside an IRIREF, STRING_LITERAL1,
    ... and continue to the end of line (marked by LF, or CR), or end of file ... Comments are
    treated as white space." -/
def skipGE : GE := al [cs wsRanges, sq [c1 '#', st (.ncls [hx 0xA 0xA, hx 0xD 0xD])]]

/-- The SPARQL-RL grammar; 7.6 note 1: "The entry point of the grammar is RuleSet." -/
def grammar : Grammar := { prods := prodsSyntax ++ prodsTerminals, start := "RuleSet", skip := skipGE }

/-- Section 2 "A conforming SPARQL-RL document is an RDF string ... that conforms to the grammar
    and additional constraints defined in 7.6 Grammar"; 7: "Only Unicode scalar values ... are
    allowed". -/
def isScalarValue (c : Char) : Bool := c.toNat ≤ 0xD7FF || (0xE000 ≤ c.toNat && c.toNat ≤ 0x10FFFF)

def ConformingDocument (s : String) : Prop :=
  (∀ c ∈ s.toList, isScalarValue c = true) ∧ Conforms grammar s.toList

/-- Every production number 1 .. 161 appears exactly once. -/
theorem production_numbers :
    (grammar.prods.map Production.num) = (List.range 161).map (fun i => toString (i + 1)) := by
  decide +kernel

/-! ## 7.1 Version announcement -/

/-- 7.1 Table "Version Labels". -/
def versionLabels : List String := ["1.2"]

/-- 7.1 "Each directive applies to the part of the document following the directive ... In the
    absence of a current VERSION directive, the version specified as part of the Media Type is
    considered": the version in force after a sequence of directives. -/
def currentVersion (mediaTypeVersion : Option String) (directives : List String) : Option String :=
  directives.getLast?.orElse (fun _ => mediaTypeVersion)

/-! ## 7.4 IRI references: BASE and PREFIX -/

/-- A prologue item ([5] Prologue1). -/
inductive PrologueItem where
  | base (iriref : String)
  | prefix (pname : String) (iriref : String)
  | version (label : String)
  | imports (iri : String)

/-- State while reading a prologue: In-Scope Base IRI and prefix map. -/
structure PrologueState where
  base : String
  prefixes : List (String × String)
  imports : List String := []

/-- 7.4: "Each BASE directive sets a new In-Scope Base URI, relative to the previous one";
    PREFIX IRIs are resolved against the current base. `resolve base ref` is RFC 3986 5.2
    (parameter). -/
def processPrologue (resolve : String → String → String) (st : PrologueState) :
    List PrologueItem → PrologueState
  | [] => st
  | .base r :: rest => processPrologue resolve { st with base := resolve st.base r } rest
  | .prefix p r :: rest =>
      processPrologue resolve { st with prefixes := (p, resolve st.base r) :: st.prefixes } rest
  | .version _ :: rest => processPrologue resolve st rest
  | .imports x :: rest => processPrologue resolve { st with imports := st.imports ++ [x] } rest

/-- A prefixed name `p:local` expands to the IRI of `p` followed by the local part. -/
def expandPName (st : PrologueState) (p local_ : String) : Option String :=
  (st.prefixes.lookup p).map (· ++ local_)

/-! ## 7.5 Escape sequences -/

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexNum (cs : List Char) : Option Nat :=
  cs.foldl (fun acc c => match acc, hexVal c with
    | some a, some d => some (a * 16 + d)
    | _, _ => none) (some 0)

/-- 7.5 "A numeric escape sequence MUST NOT produce a code point value in the range U+D800 to
    U+DFFF"; `\U` reaches at most U+10FFFF. -/
def numericEscapeOK (v : Nat) : Bool := (v < 0xD800 || 0xDFFF < v) && v ≤ 0x10FFFF

/-- 7.5 string escape table. -/
def stringEscape : Char → Option Char
  | 't' => some (Char.ofNat 0x9)
  | 'b' => some (Char.ofNat 0x8)
  | 'n' => some (Char.ofNat 0xA)
  | 'r' => some (Char.ofNat 0xD)
  | 'f' => some (Char.ofNat 0xC)
  | '"' => some '"'
  | '\'' => some '\''
  | '\\' => some '\\'
  | _ => none

/-- 7.5 reserved character escapes: `\` followed by one of `~.-!$&'()*+,;=/?#@%_`. -/
def reservedEscapeChars : List Char :=
  ['~', '.', '-', '!', '$', '&', '\'', '(', ')', '*', '+', ',', ';', '=', '/', '?', '#', '@', '%', '_']

/-- Contexts of 7.5's table "Context where each kind of escape sequence can be used". -/
inductive EscContext where
  | iri | localName | string
  deriving DecidableEq

/-- Decode escapes in a context, following the table: numeric escapes in IRIs and strings,
    string escapes in strings, reserved escapes in local names. `none` = not allowed or
    malformed. -/
def unescapeAux (ctx : EscContext) : Nat → List Char → Option (List Char)
  | 0, _ => none
  | _ + 1, [] => some []
  | fu + 1, '\\' :: 'u' :: a :: b :: c :: d :: rest =>
      if ctx = .localName then none else
      match hexNum [a, b, c, d] with
      | some v => if numericEscapeOK v then (unescapeAux ctx fu rest).map (Char.ofNat v :: ·) else none
      | none => none
  | fu + 1, '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
      if ctx = .localName then none else
      match hexNum [a, b, c, d, e, f, g, h] with
      | some v => if numericEscapeOK v then (unescapeAux ctx fu rest).map (Char.ofNat v :: ·) else none
      | none => none
  | fu + 1, '\\' :: x :: rest =>
      match ctx with
      | .string => match stringEscape x with
          | some y => (unescapeAux ctx fu rest).map (y :: ·)
          | none => none
      | .localName => if reservedEscapeChars.contains x then (unescapeAux ctx fu rest).map (x :: ·) else none
      | .iri => none
  | fu + 1, x :: rest => (unescapeAux ctx fu rest).map (x :: ·)

/-- Each step consumes at least one character, so the length is enough fuel. -/
def unescape (ctx : EscContext) (l : List Char) : Option (List Char) := unescapeAux ctx l.length l

/-! ## Appendix C: media type -/

def mediaType : String := "application/sparql-rl"
def fileExtension : String := ".srl"
def mediaTypeOptionalParams : List String := ["version", "profile"]

end Owl2Verify.SemWeb.Full.SparqlRl.Grammar
