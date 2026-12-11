import Owl2Verify.SemWeb.Full.SparqlExpressions.Lexical
/-
  SPARQL 1.1 Query Language, section 19.8 (part 3a): the keywords and punctuation of the grammar as an
  enumeration.  The grammar data and the token table use `Lit` instead of strings, because equality
  of enumeration constants is cheap while equality of strings is slow for the kernel.  `Lit.text` gives
  the spelling of the document, and `Lit.text_eq` checks it against `keywords` of `Lexical`.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Gram

/-- Quoted strings of the productions [1]-[138]: the 114 keywords of 19.8 (as listed in `keywords`),
including `a`, `true` and `false`, and the 26 punctuation tokens and operators. -/
inductive Lit where
  | BASE
  | PREFIX
  | SELECT
  | DISTINCT
  | REDUCED
  | AS
  | CONSTRUCT
  | WHERE
  | DESCRIBE
  | ASK
  | FROM
  | NAMED
  | GROUP
  | BY
  | HAVING
  | ORDER
  | ASC
  | DESC
  | LIMIT
  | OFFSET
  | VALUES
  | LOAD
  | SILENT
  | INTO
  | CLEAR
  | DROP
  | CREATE
  | ADD
  | TO
  | MOVE
  | COPY
  | INSERT_DATA
  | DELETE_DATA
  | DELETE_WHERE
  | WITH
  | DELETE
  | INSERT
  | USING
  | DEFAULT
  | GRAPH
  | ALL
  | OPTIONAL
  | SERVICE
  | BIND
  | UNDEF
  | MINUS
  | UNION
  | FILTER
  | kA
  | IN
  | NOT
  | STR
  | LANG
  | LANGMATCHES
  | DATATYPE
  | BOUND
  | IRI
  | URI
  | BNODE
  | RAND
  | ABS
  | CEIL
  | FLOOR
  | ROUND
  | CONCAT
  | STRLEN
  | UCASE
  | LCASE
  | ENCODE_FOR_URI
  | CONTAINS
  | STRSTARTS
  | STRENDS
  | STRBEFORE
  | STRAFTER
  | YEAR
  | MONTH
  | DAY
  | HOURS
  | MINUTES
  | SECONDS
  | TIMEZONE
  | TZ
  | NOW
  | UUID
  | STRUUID
  | MD5
  | SHA1
  | SHA256
  | SHA384
  | SHA512
  | COALESCE
  | IF
  | STRLANG
  | STRDT
  | sameTerm
  | isIRI
  | isURI
  | isBLANK
  | isLITERAL
  | isNUMERIC
  | REGEX
  | SUBSTR
  | REPLACE
  | EXISTS
  | COUNT
  | SUM
  | MIN
  | MAX
  | AVG
  | SAMPLE
  | GROUP_CONCAT
  | SEPARATOR
  | kTrue
  | kFalse
  | lparen
  | rparen
  | lbrace
  | rbrace
  | lbrack
  | rbrack
  | dot
  | comma
  | semi
  | star
  | slash
  | bar
  | caret
  | qmark
  | plus
  | bang
  | eq
  | lt
  | gt
  | andand
  | oror
  | ne
  | le
  | ge
  | hathat
  | minus
  deriving DecidableEq, Repr

def Lit.all : List Lit :=
  [.BASE, .PREFIX, .SELECT, .DISTINCT, .REDUCED, .AS, .CONSTRUCT, .WHERE, .DESCRIBE, .ASK, .FROM, .NAMED, .GROUP, .BY, .HAVING, .ORDER, .ASC, .DESC, .LIMIT, .OFFSET, .VALUES, .LOAD, .SILENT, .INTO, .CLEAR, .DROP, .CREATE, .ADD, .TO, .MOVE, .COPY, .INSERT_DATA, .DELETE_DATA, .DELETE_WHERE, .WITH, .DELETE, .INSERT, .USING, .DEFAULT, .GRAPH, .ALL, .OPTIONAL, .SERVICE, .BIND, .UNDEF, .MINUS, .UNION, .FILTER, .kA, .IN, .NOT, .STR, .LANG, .LANGMATCHES, .DATATYPE, .BOUND, .IRI, .URI, .BNODE, .RAND, .ABS, .CEIL, .FLOOR, .ROUND, .CONCAT, .STRLEN, .UCASE, .LCASE, .ENCODE_FOR_URI, .CONTAINS, .STRSTARTS, .STRENDS, .STRBEFORE, .STRAFTER, .YEAR, .MONTH, .DAY, .HOURS, .MINUTES, .SECONDS, .TIMEZONE, .TZ, .NOW, .UUID, .STRUUID, .MD5, .SHA1, .SHA256, .SHA384, .SHA512, .COALESCE, .IF, .STRLANG, .STRDT, .sameTerm, .isIRI, .isURI, .isBLANK, .isLITERAL, .isNUMERIC, .REGEX, .SUBSTR, .REPLACE, .EXISTS, .COUNT, .SUM, .MIN, .MAX, .AVG, .SAMPLE, .GROUP_CONCAT, .SEPARATOR, .kTrue, .kFalse, .lparen, .rparen, .lbrace, .rbrace, .lbrack, .rbrack, .dot, .comma, .semi, .star, .slash, .bar, .caret, .qmark, .plus, .bang, .eq, .lt, .gt, .andand, .oror, .ne, .le, .ge, .hathat, .minus]

/-- The spelling in the grammar. -/
def Lit.text : Lit → String
  | .BASE => "BASE"
  | .PREFIX => "PREFIX"
  | .SELECT => "SELECT"
  | .DISTINCT => "DISTINCT"
  | .REDUCED => "REDUCED"
  | .AS => "AS"
  | .CONSTRUCT => "CONSTRUCT"
  | .WHERE => "WHERE"
  | .DESCRIBE => "DESCRIBE"
  | .ASK => "ASK"
  | .FROM => "FROM"
  | .NAMED => "NAMED"
  | .GROUP => "GROUP"
  | .BY => "BY"
  | .HAVING => "HAVING"
  | .ORDER => "ORDER"
  | .ASC => "ASC"
  | .DESC => "DESC"
  | .LIMIT => "LIMIT"
  | .OFFSET => "OFFSET"
  | .VALUES => "VALUES"
  | .LOAD => "LOAD"
  | .SILENT => "SILENT"
  | .INTO => "INTO"
  | .CLEAR => "CLEAR"
  | .DROP => "DROP"
  | .CREATE => "CREATE"
  | .ADD => "ADD"
  | .TO => "TO"
  | .MOVE => "MOVE"
  | .COPY => "COPY"
  | .INSERT_DATA => "INSERT DATA"
  | .DELETE_DATA => "DELETE DATA"
  | .DELETE_WHERE => "DELETE WHERE"
  | .WITH => "WITH"
  | .DELETE => "DELETE"
  | .INSERT => "INSERT"
  | .USING => "USING"
  | .DEFAULT => "DEFAULT"
  | .GRAPH => "GRAPH"
  | .ALL => "ALL"
  | .OPTIONAL => "OPTIONAL"
  | .SERVICE => "SERVICE"
  | .BIND => "BIND"
  | .UNDEF => "UNDEF"
  | .MINUS => "MINUS"
  | .UNION => "UNION"
  | .FILTER => "FILTER"
  | .kA => "a"
  | .IN => "IN"
  | .NOT => "NOT"
  | .STR => "STR"
  | .LANG => "LANG"
  | .LANGMATCHES => "LANGMATCHES"
  | .DATATYPE => "DATATYPE"
  | .BOUND => "BOUND"
  | .IRI => "IRI"
  | .URI => "URI"
  | .BNODE => "BNODE"
  | .RAND => "RAND"
  | .ABS => "ABS"
  | .CEIL => "CEIL"
  | .FLOOR => "FLOOR"
  | .ROUND => "ROUND"
  | .CONCAT => "CONCAT"
  | .STRLEN => "STRLEN"
  | .UCASE => "UCASE"
  | .LCASE => "LCASE"
  | .ENCODE_FOR_URI => "ENCODE_FOR_URI"
  | .CONTAINS => "CONTAINS"
  | .STRSTARTS => "STRSTARTS"
  | .STRENDS => "STRENDS"
  | .STRBEFORE => "STRBEFORE"
  | .STRAFTER => "STRAFTER"
  | .YEAR => "YEAR"
  | .MONTH => "MONTH"
  | .DAY => "DAY"
  | .HOURS => "HOURS"
  | .MINUTES => "MINUTES"
  | .SECONDS => "SECONDS"
  | .TIMEZONE => "TIMEZONE"
  | .TZ => "TZ"
  | .NOW => "NOW"
  | .UUID => "UUID"
  | .STRUUID => "STRUUID"
  | .MD5 => "MD5"
  | .SHA1 => "SHA1"
  | .SHA256 => "SHA256"
  | .SHA384 => "SHA384"
  | .SHA512 => "SHA512"
  | .COALESCE => "COALESCE"
  | .IF => "IF"
  | .STRLANG => "STRLANG"
  | .STRDT => "STRDT"
  | .sameTerm => "sameTerm"
  | .isIRI => "isIRI"
  | .isURI => "isURI"
  | .isBLANK => "isBLANK"
  | .isLITERAL => "isLITERAL"
  | .isNUMERIC => "isNUMERIC"
  | .REGEX => "REGEX"
  | .SUBSTR => "SUBSTR"
  | .REPLACE => "REPLACE"
  | .EXISTS => "EXISTS"
  | .COUNT => "COUNT"
  | .SUM => "SUM"
  | .MIN => "MIN"
  | .MAX => "MAX"
  | .AVG => "AVG"
  | .SAMPLE => "SAMPLE"
  | .GROUP_CONCAT => "GROUP_CONCAT"
  | .SEPARATOR => "SEPARATOR"
  | .kTrue => "true"
  | .kFalse => "false"
  | .lparen => "("
  | .rparen => ")"
  | .lbrace => "{"
  | .rbrace => "}"
  | .lbrack => "["
  | .rbrack => "]"
  | .dot => "."
  | .comma => ","
  | .semi => ";"
  | .star => "*"
  | .slash => "/"
  | .bar => "|"
  | .caret => "^"
  | .qmark => "?"
  | .plus => "+"
  | .bang => "!"
  | .eq => "="
  | .lt => "<"
  | .gt => ">"
  | .andand => "&&"
  | .oror => "||"
  | .ne => "!="
  | .le => "<="
  | .ge => ">="
  | .hathat => "^^"
  | .minus => "-"

/-- The words of the spelling as code points, upper-cased (`a` is not: it is case sensitive); used by
the tokenizer. -/
def Lit.words : Lit → List (List Nat)
  | .BASE => [[66, 65, 83, 69]]
  | .PREFIX => [[80, 82, 69, 70, 73, 88]]
  | .SELECT => [[83, 69, 76, 69, 67, 84]]
  | .DISTINCT => [[68, 73, 83, 84, 73, 78, 67, 84]]
  | .REDUCED => [[82, 69, 68, 85, 67, 69, 68]]
  | .AS => [[65, 83]]
  | .CONSTRUCT => [[67, 79, 78, 83, 84, 82, 85, 67, 84]]
  | .WHERE => [[87, 72, 69, 82, 69]]
  | .DESCRIBE => [[68, 69, 83, 67, 82, 73, 66, 69]]
  | .ASK => [[65, 83, 75]]
  | .FROM => [[70, 82, 79, 77]]
  | .NAMED => [[78, 65, 77, 69, 68]]
  | .GROUP => [[71, 82, 79, 85, 80]]
  | .BY => [[66, 89]]
  | .HAVING => [[72, 65, 86, 73, 78, 71]]
  | .ORDER => [[79, 82, 68, 69, 82]]
  | .ASC => [[65, 83, 67]]
  | .DESC => [[68, 69, 83, 67]]
  | .LIMIT => [[76, 73, 77, 73, 84]]
  | .OFFSET => [[79, 70, 70, 83, 69, 84]]
  | .VALUES => [[86, 65, 76, 85, 69, 83]]
  | .LOAD => [[76, 79, 65, 68]]
  | .SILENT => [[83, 73, 76, 69, 78, 84]]
  | .INTO => [[73, 78, 84, 79]]
  | .CLEAR => [[67, 76, 69, 65, 82]]
  | .DROP => [[68, 82, 79, 80]]
  | .CREATE => [[67, 82, 69, 65, 84, 69]]
  | .ADD => [[65, 68, 68]]
  | .TO => [[84, 79]]
  | .MOVE => [[77, 79, 86, 69]]
  | .COPY => [[67, 79, 80, 89]]
  | .INSERT_DATA => [[73, 78, 83, 69, 82, 84], [68, 65, 84, 65]]
  | .DELETE_DATA => [[68, 69, 76, 69, 84, 69], [68, 65, 84, 65]]
  | .DELETE_WHERE => [[68, 69, 76, 69, 84, 69], [87, 72, 69, 82, 69]]
  | .WITH => [[87, 73, 84, 72]]
  | .DELETE => [[68, 69, 76, 69, 84, 69]]
  | .INSERT => [[73, 78, 83, 69, 82, 84]]
  | .USING => [[85, 83, 73, 78, 71]]
  | .DEFAULT => [[68, 69, 70, 65, 85, 76, 84]]
  | .GRAPH => [[71, 82, 65, 80, 72]]
  | .ALL => [[65, 76, 76]]
  | .OPTIONAL => [[79, 80, 84, 73, 79, 78, 65, 76]]
  | .SERVICE => [[83, 69, 82, 86, 73, 67, 69]]
  | .BIND => [[66, 73, 78, 68]]
  | .UNDEF => [[85, 78, 68, 69, 70]]
  | .MINUS => [[77, 73, 78, 85, 83]]
  | .UNION => [[85, 78, 73, 79, 78]]
  | .FILTER => [[70, 73, 76, 84, 69, 82]]
  | .kA => [[97]]
  | .IN => [[73, 78]]
  | .NOT => [[78, 79, 84]]
  | .STR => [[83, 84, 82]]
  | .LANG => [[76, 65, 78, 71]]
  | .LANGMATCHES => [[76, 65, 78, 71, 77, 65, 84, 67, 72, 69, 83]]
  | .DATATYPE => [[68, 65, 84, 65, 84, 89, 80, 69]]
  | .BOUND => [[66, 79, 85, 78, 68]]
  | .IRI => [[73, 82, 73]]
  | .URI => [[85, 82, 73]]
  | .BNODE => [[66, 78, 79, 68, 69]]
  | .RAND => [[82, 65, 78, 68]]
  | .ABS => [[65, 66, 83]]
  | .CEIL => [[67, 69, 73, 76]]
  | .FLOOR => [[70, 76, 79, 79, 82]]
  | .ROUND => [[82, 79, 85, 78, 68]]
  | .CONCAT => [[67, 79, 78, 67, 65, 84]]
  | .STRLEN => [[83, 84, 82, 76, 69, 78]]
  | .UCASE => [[85, 67, 65, 83, 69]]
  | .LCASE => [[76, 67, 65, 83, 69]]
  | .ENCODE_FOR_URI => [[69, 78, 67, 79, 68, 69, 95, 70, 79, 82, 95, 85, 82, 73]]
  | .CONTAINS => [[67, 79, 78, 84, 65, 73, 78, 83]]
  | .STRSTARTS => [[83, 84, 82, 83, 84, 65, 82, 84, 83]]
  | .STRENDS => [[83, 84, 82, 69, 78, 68, 83]]
  | .STRBEFORE => [[83, 84, 82, 66, 69, 70, 79, 82, 69]]
  | .STRAFTER => [[83, 84, 82, 65, 70, 84, 69, 82]]
  | .YEAR => [[89, 69, 65, 82]]
  | .MONTH => [[77, 79, 78, 84, 72]]
  | .DAY => [[68, 65, 89]]
  | .HOURS => [[72, 79, 85, 82, 83]]
  | .MINUTES => [[77, 73, 78, 85, 84, 69, 83]]
  | .SECONDS => [[83, 69, 67, 79, 78, 68, 83]]
  | .TIMEZONE => [[84, 73, 77, 69, 90, 79, 78, 69]]
  | .TZ => [[84, 90]]
  | .NOW => [[78, 79, 87]]
  | .UUID => [[85, 85, 73, 68]]
  | .STRUUID => [[83, 84, 82, 85, 85, 73, 68]]
  | .MD5 => [[77, 68, 53]]
  | .SHA1 => [[83, 72, 65, 49]]
  | .SHA256 => [[83, 72, 65, 50, 53, 54]]
  | .SHA384 => [[83, 72, 65, 51, 56, 52]]
  | .SHA512 => [[83, 72, 65, 53, 49, 50]]
  | .COALESCE => [[67, 79, 65, 76, 69, 83, 67, 69]]
  | .IF => [[73, 70]]
  | .STRLANG => [[83, 84, 82, 76, 65, 78, 71]]
  | .STRDT => [[83, 84, 82, 68, 84]]
  | .sameTerm => [[83, 65, 77, 69, 84, 69, 82, 77]]
  | .isIRI => [[73, 83, 73, 82, 73]]
  | .isURI => [[73, 83, 85, 82, 73]]
  | .isBLANK => [[73, 83, 66, 76, 65, 78, 75]]
  | .isLITERAL => [[73, 83, 76, 73, 84, 69, 82, 65, 76]]
  | .isNUMERIC => [[73, 83, 78, 85, 77, 69, 82, 73, 67]]
  | .REGEX => [[82, 69, 71, 69, 88]]
  | .SUBSTR => [[83, 85, 66, 83, 84, 82]]
  | .REPLACE => [[82, 69, 80, 76, 65, 67, 69]]
  | .EXISTS => [[69, 88, 73, 83, 84, 83]]
  | .COUNT => [[67, 79, 85, 78, 84]]
  | .SUM => [[83, 85, 77]]
  | .MIN => [[77, 73, 78]]
  | .MAX => [[77, 65, 88]]
  | .AVG => [[65, 86, 71]]
  | .SAMPLE => [[83, 65, 77, 80, 76, 69]]
  | .GROUP_CONCAT => [[71, 82, 79, 85, 80, 95, 67, 79, 78, 67, 65, 84]]
  | .SEPARATOR => [[83, 69, 80, 65, 82, 65, 84, 79, 82]]
  | .kTrue => [[84, 82, 85, 69]]
  | .kFalse => [[70, 65, 76, 83, 69]]
  | .lparen => [[40]]
  | .rparen => [[41]]
  | .lbrace => [[123]]
  | .rbrace => [[125]]
  | .lbrack => [[91]]
  | .rbrack => [[93]]
  | .dot => [[46]]
  | .comma => [[44]]
  | .semi => [[59]]
  | .star => [[42]]
  | .slash => [[47]]
  | .bar => [[124]]
  | .caret => [[94]]
  | .qmark => [[63]]
  | .plus => [[43]]
  | .bang => [[33]]
  | .eq => [[61]]
  | .lt => [[60]]
  | .gt => [[62]]
  | .andand => [[38, 38]]
  | .oror => [[124, 124]]
  | .ne => [[33, 61]]
  | .le => [[60, 61]]
  | .ge => [[62, 61]]
  | .hathat => [[94, 94]]
  | .minus => [[45]]

/-- Keywords are compared case-insensitively except `a`. -/
def Lit.caseSens : Lit → Bool
  | .kA => true
  | _ => false

/-- The spellings are exactly the keyword list of `Lexical` followed by the punctuation. -/
theorem Lit.text_eq : Lit.all.map Lit.text = keywords ++ ["(", ")", "{", "}", "[", "]", ".", ",", ";", "*", "/", "|", "^", "?", "+", "!", "=", "<", ">", "&&", "||", "!=", "<=", ">=", "^^", "-"] := by decide +kernel

/-- The code point lists agree with the spelling. -/
theorem Lit.words_eq :
    Lit.all.all (fun l => l.words == (l.text.toList.splitOn ' ').map (fun w => w.map (fun c =>
      if l.caseSens then c.toNat else if inR c 0x61 0x7A then c.toNat - 32 else c.toNat))) = true := by
  decide +kernel

end Gram
end Owl2Verify.SemWeb.Full.SparqlExpressions
