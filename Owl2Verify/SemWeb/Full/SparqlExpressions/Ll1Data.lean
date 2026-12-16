import Owl2Verify.SemWeb.Full.SparqlExpressions.Ll1
/-!
  SPARQL 1.1, 19.8: the nullable, FIRST and FOLLOW data of the grammar [1]-[138] (generated from the
  fixpoint iteration in `Ll1`, then checked there by `closedData`), and the LL(1) theorem.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Gram

def nuData : List NT := [NT.UpdateUnit, NT.Prologue, NT.SolutionModifier, NT.ValuesClause, NT.Update, NT.Quads, NT.GroupGraphPatternSub, NT.PropertyList, NT.PropertyListPath]

def firstData : Fmap :=
  [(NT.QueryUnit, [Sym.lit Lit.BASE, Sym.lit Lit.PREFIX, Sym.lit Lit.SELECT, Sym.lit Lit.CONSTRUCT, Sym.lit Lit.DESCRIBE, Sym.lit Lit.ASK]),
  (NT.Query, [Sym.lit Lit.BASE, Sym.lit Lit.PREFIX, Sym.lit Lit.SELECT, Sym.lit Lit.CONSTRUCT, Sym.lit Lit.DESCRIBE, Sym.lit Lit.ASK]),
  (NT.UpdateUnit, [Sym.lit Lit.BASE, Sym.lit Lit.PREFIX, Sym.lit Lit.LOAD, Sym.lit Lit.CLEAR, Sym.lit Lit.DROP, Sym.lit Lit.ADD, Sym.lit Lit.MOVE, Sym.lit Lit.COPY, Sym.lit Lit.CREATE, Sym.lit Lit.INSERT_DATA, Sym.lit Lit.DELETE_DATA, Sym.lit Lit.DELETE_WHERE, Sym.lit Lit.WITH, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT]),
  (NT.Prologue, [Sym.lit Lit.BASE, Sym.lit Lit.PREFIX]),
  (NT.BaseDecl, [Sym.lit Lit.BASE]),
  (NT.PrefixDecl, [Sym.lit Lit.PREFIX]),
  (NT.SelectQuery, [Sym.lit Lit.SELECT]),
  (NT.SubSelect, [Sym.lit Lit.SELECT]),
  (NT.SelectClause, [Sym.lit Lit.SELECT]),
  (NT.ConstructQuery, [Sym.lit Lit.CONSTRUCT]),
  (NT.DescribeQuery, [Sym.lit Lit.DESCRIBE]),
  (NT.AskQuery, [Sym.lit Lit.ASK]),
  (NT.DatasetClause, [Sym.lit Lit.FROM]),
  (NT.DefaultGraphClause, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.NamedGraphClause, [Sym.lit Lit.NAMED]),
  (NT.SourceSelector, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.WhereClause, [Sym.lit Lit.WHERE, Sym.lit Lit.lbrace]),
  (NT.SolutionModifier, [Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET]),
  (NT.GroupClause, [Sym.lit Lit.GROUP]),
  (NT.GroupCondition, [Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.lparen, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.HavingClause, [Sym.lit Lit.HAVING]),
  (NT.HavingCondition, [Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.OrderClause, [Sym.lit Lit.ORDER]),
  (NT.OrderCondition, [Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.LimitOffsetClauses, [Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET]),
  (NT.LimitClause, [Sym.lit Lit.LIMIT]),
  (NT.OffsetClause, [Sym.lit Lit.OFFSET]),
  (NT.ValuesClause, [Sym.lit Lit.VALUES]),
  (NT.Update, [Sym.lit Lit.BASE, Sym.lit Lit.PREFIX, Sym.lit Lit.LOAD, Sym.lit Lit.CLEAR, Sym.lit Lit.DROP, Sym.lit Lit.ADD, Sym.lit Lit.MOVE, Sym.lit Lit.COPY, Sym.lit Lit.CREATE, Sym.lit Lit.INSERT_DATA, Sym.lit Lit.DELETE_DATA, Sym.lit Lit.DELETE_WHERE, Sym.lit Lit.WITH, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT]),
  (NT.Update1, [Sym.lit Lit.LOAD, Sym.lit Lit.CLEAR, Sym.lit Lit.DROP, Sym.lit Lit.ADD, Sym.lit Lit.MOVE, Sym.lit Lit.COPY, Sym.lit Lit.CREATE, Sym.lit Lit.INSERT_DATA, Sym.lit Lit.DELETE_DATA, Sym.lit Lit.DELETE_WHERE, Sym.lit Lit.WITH, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT]),
  (NT.Load, [Sym.lit Lit.LOAD]),
  (NT.Clear, [Sym.lit Lit.CLEAR]),
  (NT.Drop, [Sym.lit Lit.DROP]),
  (NT.Create, [Sym.lit Lit.CREATE]),
  (NT.Add, [Sym.lit Lit.ADD]),
  (NT.Move, [Sym.lit Lit.MOVE]),
  (NT.Copy, [Sym.lit Lit.COPY]),
  (NT.InsertData, [Sym.lit Lit.INSERT_DATA]),
  (NT.DeleteData, [Sym.lit Lit.DELETE_DATA]),
  (NT.DeleteWhere, [Sym.lit Lit.DELETE_WHERE]),
  (NT.Modify, [Sym.lit Lit.WITH, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT]),
  (NT.DeleteClause, [Sym.lit Lit.DELETE]),
  (NT.InsertClause, [Sym.lit Lit.INSERT]),
  (NT.UsingClause, [Sym.lit Lit.USING]),
  (NT.GraphOrDefault, [Sym.lit Lit.DEFAULT, Sym.lit Lit.GRAPH, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.GraphRef, [Sym.lit Lit.GRAPH]),
  (NT.GraphRefAll, [Sym.lit Lit.GRAPH, Sym.lit Lit.DEFAULT, Sym.lit Lit.NAMED, Sym.lit Lit.ALL]),
  (NT.QuadPattern, [Sym.lit Lit.lbrace]),
  (NT.QuadData, [Sym.lit Lit.lbrace]),
  (NT.Quads, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.GRAPH]),
  (NT.QuadsNotTriples, [Sym.lit Lit.GRAPH]),
  (NT.TriplesTemplate, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.GroupGraphPattern, [Sym.lit Lit.lbrace]),
  (NT.GroupGraphPatternSub, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES]),
  (NT.TriplesBlock, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.GraphPatternNotTriples, [Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES]),
  (NT.OptionalGraphPattern, [Sym.lit Lit.OPTIONAL]),
  (NT.GraphGraphPattern, [Sym.lit Lit.GRAPH]),
  (NT.ServiceGraphPattern, [Sym.lit Lit.SERVICE]),
  (NT.Bind, [Sym.lit Lit.BIND]),
  (NT.InlineData, [Sym.lit Lit.VALUES]),
  (NT.DataBlock, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen]),
  (NT.InlineDataOneVar, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.InlineDataFull, [Sym.tk TokenKind.NIL, Sym.lit Lit.lparen]),
  (NT.DataBlockValue, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.lit Lit.UNDEF]),
  (NT.MinusGraphPattern, [Sym.lit Lit.MINUS]),
  (NT.GroupOrUnionGraphPattern, [Sym.lit Lit.lbrace]),
  (NT.Filter, [Sym.lit Lit.FILTER]),
  (NT.Constraint, [Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.FunctionCall, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.ArgList, [Sym.tk TokenKind.NIL, Sym.lit Lit.lparen]),
  (NT.ExpressionList, [Sym.tk TokenKind.NIL, Sym.lit Lit.lparen]),
  (NT.ConstructTemplate, [Sym.lit Lit.lbrace]),
  (NT.ConstructTriples, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.TriplesSameSubject, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.PropertyList, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA]),
  (NT.PropertyListNotEmpty, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA]),
  (NT.Verb, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA]),
  (NT.ObjectList, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.Object, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.TriplesSameSubjectPath, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.PropertyListPath, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen, Sym.lit Lit.caret, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.PropertyListPathNotEmpty, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen, Sym.lit Lit.caret, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.VerbPath, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen, Sym.lit Lit.caret]),
  (NT.VerbSimple, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.ObjectListPath, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.ObjectPath, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.Path, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen, Sym.lit Lit.caret]),
  (NT.PathAlternative, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen, Sym.lit Lit.caret]),
  (NT.PathSequence, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen, Sym.lit Lit.caret]),
  (NT.PathElt, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen]),
  (NT.PathEltOrInverse, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen, Sym.lit Lit.caret]),
  (NT.PathMod, [Sym.lit Lit.qmark, Sym.lit Lit.star, Sym.lit Lit.plus]),
  (NT.PathPrimary, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.lparen]),
  (NT.PathNegatedPropertySet, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.caret, Sym.lit Lit.lparen]),
  (NT.PathOneInPropertySet, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.kA, Sym.lit Lit.caret]),
  (NT.Integer, [Sym.tk TokenKind.INTEGER]),
  (NT.TriplesNode, [Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.BlankNodePropertyList, [Sym.lit Lit.lbrack]),
  (NT.TriplesNodePath, [Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.BlankNodePropertyListPath, [Sym.lit Lit.lbrack]),
  (NT.Collection, [Sym.lit Lit.lparen]),
  (NT.CollectionPath, [Sym.lit Lit.lparen]),
  (NT.GraphNode, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.GraphNodePath, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.VarOrTerm, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL]),
  (NT.VarOrIri, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.Var, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.GraphTerm, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL]),
  (NT.Expression, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.ConditionalOrExpression, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.ConditionalAndExpression, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.ValueLogical, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.RelationalExpression, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.NumericExpression, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.AdditiveExpression, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.MultiplicativeExpression, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.UnaryExpression, [Sym.lit Lit.bang, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.PrimaryExpression, [Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2]),
  (NT.BrackettedExpression, [Sym.lit Lit.lparen]),
  (NT.BuiltInCall, [Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT]),
  (NT.RegexExpression, [Sym.lit Lit.REGEX]),
  (NT.SubstringExpression, [Sym.lit Lit.SUBSTR]),
  (NT.StrReplaceExpression, [Sym.lit Lit.REPLACE]),
  (NT.ExistsFunc, [Sym.lit Lit.EXISTS]),
  (NT.NotExistsFunc, [Sym.lit Lit.NOT]),
  (NT.Aggregate, [Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT]),
  (NT.iriOrFunction, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.RDFLiteral, [Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2]),
  (NT.NumericLiteral, [Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE]),
  (NT.NumericLiteralUnsigned, [Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE]),
  (NT.NumericLiteralPositive, [Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE]),
  (NT.NumericLiteralNegative, [Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE]),
  (NT.BooleanLiteral, [Sym.lit Lit.kTrue, Sym.lit Lit.kFalse]),
  (NT.String, [Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2]),
  (NT.iri, [Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.PrefixedName, [Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS]),
  (NT.BlankNode, [Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON])]

def followData : Fmap :=
  [(NT.QueryUnit, [Sym.eof]),
  (NT.Query, [Sym.eof]),
  (NT.UpdateUnit, [Sym.eof]),
  (NT.Prologue, [Sym.lit Lit.SELECT, Sym.lit Lit.CONSTRUCT, Sym.lit Lit.DESCRIBE, Sym.lit Lit.ASK, Sym.lit Lit.LOAD, Sym.lit Lit.CLEAR, Sym.lit Lit.DROP, Sym.lit Lit.ADD, Sym.lit Lit.MOVE, Sym.lit Lit.COPY, Sym.lit Lit.CREATE, Sym.lit Lit.INSERT_DATA, Sym.lit Lit.DELETE_DATA, Sym.lit Lit.DELETE_WHERE, Sym.lit Lit.WITH, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT, Sym.eof]),
  (NT.BaseDecl, [Sym.lit Lit.BASE, Sym.lit Lit.PREFIX, Sym.lit Lit.SELECT, Sym.lit Lit.CONSTRUCT, Sym.lit Lit.DESCRIBE, Sym.lit Lit.ASK, Sym.lit Lit.LOAD, Sym.lit Lit.CLEAR, Sym.lit Lit.DROP, Sym.lit Lit.ADD, Sym.lit Lit.MOVE, Sym.lit Lit.COPY, Sym.lit Lit.CREATE, Sym.lit Lit.INSERT_DATA, Sym.lit Lit.DELETE_DATA, Sym.lit Lit.DELETE_WHERE, Sym.lit Lit.WITH, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT, Sym.eof]),
  (NT.PrefixDecl, [Sym.lit Lit.BASE, Sym.lit Lit.PREFIX, Sym.lit Lit.SELECT, Sym.lit Lit.CONSTRUCT, Sym.lit Lit.DESCRIBE, Sym.lit Lit.ASK, Sym.lit Lit.LOAD, Sym.lit Lit.CLEAR, Sym.lit Lit.DROP, Sym.lit Lit.ADD, Sym.lit Lit.MOVE, Sym.lit Lit.COPY, Sym.lit Lit.CREATE, Sym.lit Lit.INSERT_DATA, Sym.lit Lit.DELETE_DATA, Sym.lit Lit.DELETE_WHERE, Sym.lit Lit.WITH, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT, Sym.eof]),
  (NT.SelectQuery, [Sym.lit Lit.VALUES, Sym.eof]),
  (NT.SubSelect, [Sym.lit Lit.rbrace]),
  (NT.SelectClause, [Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.lbrace]),
  (NT.ConstructQuery, [Sym.lit Lit.VALUES, Sym.eof]),
  (NT.DescribeQuery, [Sym.lit Lit.VALUES, Sym.eof]),
  (NT.AskQuery, [Sym.lit Lit.VALUES, Sym.eof]),
  (NT.DatasetClause, [Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.VALUES, Sym.eof, Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.lbrace]),
  (NT.DefaultGraphClause, [Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.VALUES, Sym.eof, Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.lbrace]),
  (NT.NamedGraphClause, [Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.VALUES, Sym.eof, Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.lbrace]),
  (NT.SourceSelector, [Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.VALUES, Sym.eof, Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.lbrace]),
  (NT.WhereClause, [Sym.lit Lit.rbrace, Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.SolutionModifier, [Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.GroupClause, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.GroupCondition, [Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.lparen, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.HavingClause, [Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.HavingCondition, [Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.OrderClause, [Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.OrderCondition, [Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.lparen, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.LimitOffsetClauses, [Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.LimitClause, [Sym.lit Lit.OFFSET, Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.OffsetClause, [Sym.lit Lit.LIMIT, Sym.lit Lit.rbrace, Sym.lit Lit.VALUES, Sym.eof]),
  (NT.ValuesClause, [Sym.eof, Sym.lit Lit.rbrace]),
  (NT.Update, [Sym.eof]),
  (NT.Update1, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Load, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Clear, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Drop, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Create, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Add, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Move, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Copy, [Sym.lit Lit.semi, Sym.eof]),
  (NT.InsertData, [Sym.lit Lit.semi, Sym.eof]),
  (NT.DeleteData, [Sym.lit Lit.semi, Sym.eof]),
  (NT.DeleteWhere, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Modify, [Sym.lit Lit.semi, Sym.eof]),
  (NT.DeleteClause, [Sym.lit Lit.INSERT, Sym.lit Lit.USING, Sym.lit Lit.WHERE]),
  (NT.InsertClause, [Sym.lit Lit.USING, Sym.lit Lit.WHERE]),
  (NT.UsingClause, [Sym.lit Lit.USING, Sym.lit Lit.WHERE]),
  (NT.GraphOrDefault, [Sym.lit Lit.TO, Sym.lit Lit.semi, Sym.eof]),
  (NT.GraphRef, [Sym.lit Lit.semi, Sym.eof]),
  (NT.GraphRefAll, [Sym.lit Lit.semi, Sym.eof]),
  (NT.QuadPattern, [Sym.lit Lit.semi, Sym.eof, Sym.lit Lit.INSERT, Sym.lit Lit.USING, Sym.lit Lit.WHERE]),
  (NT.QuadData, [Sym.lit Lit.semi, Sym.eof]),
  (NT.Quads, [Sym.lit Lit.rbrace]),
  (NT.QuadsNotTriples, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.GRAPH, Sym.lit Lit.rbrace]),
  (NT.TriplesTemplate, [Sym.lit Lit.GRAPH, Sym.lit Lit.rbrace]),
  (NT.GroupGraphPattern, [Sym.lit Lit.GROUP, Sym.lit Lit.UNION, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.GroupGraphPatternSub, [Sym.lit Lit.rbrace]),
  (NT.TriplesBlock, [Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES]),
  (NT.GraphPatternNotTriples, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.OptionalGraphPattern, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.GraphGraphPattern, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.ServiceGraphPattern, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.Bind, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.InlineData, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.DataBlock, [Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.InlineDataOneVar, [Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.InlineDataFull, [Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.DataBlockValue, [Sym.lit Lit.rbrace, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.lit Lit.UNDEF, Sym.lit Lit.rparen]),
  (NT.MinusGraphPattern, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.GroupOrUnionGraphPattern, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.Filter, [Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.Constraint, [Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.FunctionCall, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.NOT, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace]),
  (NT.ArgList, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.ExpressionList, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.ConstructTemplate, [Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.lbrace]),
  (NT.ConstructTriples, [Sym.lit Lit.rbrace]),
  (NT.TriplesSameSubject, [Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace]),
  (NT.PropertyList, [Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace]),
  (NT.PropertyListNotEmpty, [Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.rbrack]),
  (NT.Verb, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.ObjectList, [Sym.lit Lit.semi, Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.rbrack]),
  (NT.Object, [Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.rbrack]),
  (NT.TriplesSameSubjectPath, [Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES]),
  (NT.PropertyListPath, [Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES]),
  (NT.PropertyListPathNotEmpty, [Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack]),
  (NT.VerbPath, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.VerbSimple, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.ObjectListPath, [Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack]),
  (NT.ObjectPath, [Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack]),
  (NT.Path, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.PathAlternative, [Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.PathSequence, [Sym.lit Lit.bar, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.PathElt, [Sym.lit Lit.slash, Sym.lit Lit.bar, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.PathEltOrInverse, [Sym.lit Lit.slash, Sym.lit Lit.bar, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.PathMod, [Sym.lit Lit.slash, Sym.lit Lit.bar, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.PathPrimary, [Sym.lit Lit.qmark, Sym.lit Lit.star, Sym.lit Lit.plus, Sym.lit Lit.slash, Sym.lit Lit.bar, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.PathNegatedPropertySet, [Sym.lit Lit.qmark, Sym.lit Lit.star, Sym.lit Lit.plus, Sym.lit Lit.slash, Sym.lit Lit.bar, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.PathOneInPropertySet, [Sym.lit Lit.qmark, Sym.lit Lit.star, Sym.lit Lit.plus, Sym.lit Lit.slash, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.bar, Sym.lit Lit.rparen]),
  (NT.Integer, []),
  (NT.TriplesNode, [Sym.lit Lit.kA, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.BlankNodePropertyList, [Sym.lit Lit.kA, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.TriplesNodePath, [Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.BlankNodePropertyListPath, [Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.Collection, [Sym.lit Lit.kA, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.CollectionPath, [Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.GraphNode, [Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.GRAPH, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.GraphNodePath, [Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.VarOrTerm, [Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.VarOrIri, [Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.VALUES, Sym.eof, Sym.lit Lit.lbrace, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack]),
  (NT.Var, [Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.rbrack, Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.lit Lit.VALUES, Sym.eof, Sym.lit Lit.lbrace, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.GraphTerm, [Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen]),
  (NT.Expression, [Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.ConditionalOrExpression, [Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.ConditionalAndExpression, [Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.ValueLogical, [Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.RelationalExpression, [Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.NumericExpression, [Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.AdditiveExpression, [Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.MultiplicativeExpression, [Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.UnaryExpression, [Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.PrimaryExpression, [Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.BrackettedExpression, [Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.BuiltInCall, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.RegexExpression, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.SubstringExpression, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.StrReplaceExpression, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.ExistsFunc, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.NotExistsFunc, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.Aggregate, [Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.ASC, Sym.lit Lit.DESC, Sym.lit Lit.COUNT, Sym.lit Lit.SUM, Sym.lit Lit.MIN, Sym.lit Lit.MAX, Sym.lit Lit.AVG, Sym.lit Lit.SAMPLE, Sym.lit Lit.GROUP_CONCAT, Sym.lit Lit.STR, Sym.lit Lit.LANG, Sym.lit Lit.LANGMATCHES, Sym.lit Lit.DATATYPE, Sym.lit Lit.BOUND, Sym.lit Lit.IRI, Sym.lit Lit.URI, Sym.lit Lit.BNODE, Sym.lit Lit.RAND, Sym.lit Lit.ABS, Sym.lit Lit.CEIL, Sym.lit Lit.FLOOR, Sym.lit Lit.ROUND, Sym.lit Lit.CONCAT, Sym.lit Lit.SUBSTR, Sym.lit Lit.STRLEN, Sym.lit Lit.REPLACE, Sym.lit Lit.UCASE, Sym.lit Lit.LCASE, Sym.lit Lit.ENCODE_FOR_URI, Sym.lit Lit.CONTAINS, Sym.lit Lit.STRSTARTS, Sym.lit Lit.STRENDS, Sym.lit Lit.STRBEFORE, Sym.lit Lit.STRAFTER, Sym.lit Lit.YEAR, Sym.lit Lit.MONTH, Sym.lit Lit.DAY, Sym.lit Lit.HOURS, Sym.lit Lit.MINUTES, Sym.lit Lit.SECONDS, Sym.lit Lit.TIMEZONE, Sym.lit Lit.TZ, Sym.lit Lit.NOW, Sym.lit Lit.UUID, Sym.lit Lit.STRUUID, Sym.lit Lit.MD5, Sym.lit Lit.SHA1, Sym.lit Lit.SHA256, Sym.lit Lit.SHA384, Sym.lit Lit.SHA512, Sym.lit Lit.COALESCE, Sym.lit Lit.IF, Sym.lit Lit.STRLANG, Sym.lit Lit.STRDT, Sym.lit Lit.sameTerm, Sym.lit Lit.isIRI, Sym.lit Lit.isURI, Sym.lit Lit.isBLANK, Sym.lit Lit.isLITERAL, Sym.lit Lit.isNUMERIC, Sym.lit Lit.REGEX, Sym.lit Lit.EXISTS, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.dot, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrace, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.iriOrFunction, [Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.RDFLiteral, [Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.NumericLiteral, [Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.NumericLiteralUnsigned, [Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.NumericLiteralPositive, [Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.NumericLiteralNegative, [Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.BooleanLiteral, [Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.String, [Sym.tk TokenKind.LANGTAG, Sym.lit Lit.hathat, Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.iri, [Sym.lit Lit.INTO, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT, Sym.lit Lit.USING, Sym.lit Lit.TO, Sym.lit Lit.qmark, Sym.lit Lit.bar, Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.PrefixedName, [Sym.lit Lit.INTO, Sym.lit Lit.DELETE, Sym.lit Lit.INSERT, Sym.lit Lit.USING, Sym.lit Lit.TO, Sym.lit Lit.qmark, Sym.lit Lit.bar, Sym.lit Lit.FROM, Sym.lit Lit.WHERE, Sym.lit Lit.GROUP, Sym.lit Lit.HAVING, Sym.lit Lit.ORDER, Sym.lit Lit.LIMIT, Sym.lit Lit.OFFSET, Sym.eof, Sym.lit Lit.UNDEF, Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.star, Sym.lit Lit.slash, Sym.lit Lit.plus, Sym.lit Lit.minus, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.eq, Sym.lit Lit.ne, Sym.lit Lit.lt, Sym.lit Lit.gt, Sym.lit Lit.le, Sym.lit Lit.ge, Sym.lit Lit.IN, Sym.lit Lit.NOT, Sym.lit Lit.andand, Sym.lit Lit.oror, Sym.lit Lit.AS, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.rparen]),
  (NT.BlankNode, [Sym.lit Lit.kA, Sym.lit Lit.bang, Sym.lit Lit.caret, Sym.lit Lit.comma, Sym.lit Lit.semi, Sym.lit Lit.dot, Sym.lit Lit.rbrace, Sym.lit Lit.lbrace, Sym.lit Lit.OPTIONAL, Sym.lit Lit.MINUS, Sym.lit Lit.GRAPH, Sym.lit Lit.SERVICE, Sym.lit Lit.FILTER, Sym.lit Lit.BIND, Sym.lit Lit.VALUES, Sym.lit Lit.rbrack, Sym.tk TokenKind.VAR1, Sym.tk TokenKind.VAR2, Sym.tk TokenKind.IRIREF, Sym.tk TokenKind.PNAME_LN, Sym.tk TokenKind.PNAME_NS, Sym.tk
  TokenKind.STRING_LITERAL1, Sym.tk
  TokenKind.STRING_LITERAL2, Sym.tk
  TokenKind.STRING_LITERAL_LONG1, Sym.tk
  TokenKind.STRING_LITERAL_LONG2, Sym.tk TokenKind.INTEGER, Sym.tk TokenKind.DECIMAL, Sym.tk TokenKind.DOUBLE, Sym.tk
  TokenKind.INTEGER_POSITIVE, Sym.tk
  TokenKind.DECIMAL_POSITIVE, Sym.tk
  TokenKind.DOUBLE_POSITIVE, Sym.tk
  TokenKind.INTEGER_NEGATIVE, Sym.tk
  TokenKind.DECIMAL_NEGATIVE, Sym.tk
  TokenKind.DOUBLE_NEGATIVE, Sym.lit Lit.kTrue, Sym.lit Lit.kFalse, Sym.tk
  TokenKind.BLANK_NODE_LABEL, Sym.tk TokenKind.ANON, Sym.tk TokenKind.NIL, Sym.lit Lit.lparen, Sym.lit Lit.lbrack, Sym.lit Lit.rparen])]


/-- The data are closed under the defining equations, so they contain the exact nullable, FIRST and
    FOLLOW sets. -/
theorem data_closed : closedData nuData firstData followData = true := by decide +kernel

/-- 19.8: "The SPARQL grammar is LL(1) when the rules with uppercased names are used as terminals."
    With the quoted strings and the productions [139]-[173] as terminals, no choice of any production
    of [1]-[138] has two ways to continue on the same next terminal. -/
theorem grammar_ll1 : ll1ConflictsWith nuData firstData followData = [] := by decide +kernel

/-- The check detects conflicts: `SELECT | SELECT` has one, `SELECT | ASK` none, and
    `SELECT* SELECT` one. -/
theorem ll1_detects :
    (conflicts nuData firstData (G.alt (G.lit Lit.SELECT) (G.lit Lit.SELECT)) []).length = 1 ∧
    (conflicts nuData firstData (G.alt (G.lit Lit.SELECT) (G.lit Lit.ASK)) []).length = 0 ∧
    (conflicts nuData firstData (G.seq (G.star (G.lit Lit.SELECT)) (G.lit Lit.SELECT)) []).length = 1 := by
  decide +kernel

end Gram
end Owl2Verify.SemWeb.Full.SparqlExpressions
