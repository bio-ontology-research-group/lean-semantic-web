import Owl2Verify.SemWeb.Full.SparqlQueryForms.Harness

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesSyntax

  The examples of section 4 (SPARQL Syntax) and section 19 (request strings, escapes, white
  space, comments, IRI references, blank node labels, grammar notes), plus a sample of the
  reference resolution examples of RFC 3986 section 5.4 to validate the implementation of
  the "basic algorithm in section 5.2" that 4.1.1.2 selects.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesSyntax

open Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## 4.1.1 IRIs -/

/-- The subject of the first triple pattern of a query. -/
def firstSubject (q : Str) : Option TV := (whereTriples q).head?.map (·.1)

/-- 4.1.1.2 "The following fragments are some of the different ways to write the same IRI:
<http://example.org/book/book1>; BASE <http://example.org/book/> <book1>;
PREFIX book: <http://example.org/book/> book:book1". -/
example : firstSubject k!"SELECT * { <http://example.org/book/book1> ?p ?o }" =
    some (.term (.iri k!"http://example.org/book/book1")) := by decide +kernel
example : firstSubject k!"BASE <http://example.org/book/> SELECT * { <book1> ?p ?o }" =
    some (.term (.iri k!"http://example.org/book/book1")) := by decide +kernel
example : firstSubject k!"PREFIX book: <http://example.org/book/> SELECT * { book:book1 ?p ?o }" =
    some (.term (.iri k!"http://example.org/book/book1")) := by decide +kernel

/-- 4.1.1.1 "SPARQL local names also allow the non-alphanumeric characters allowed in IRIs
via backslash character escapes (e.g. ns:id\=123)"; "Note that SPARQL local names allow
leading digits". -/
example : firstSubject k!"PREFIX ns: <http://ex/> SELECT * { ns:id\\=123 ?p ?o }" =
    some (.term (.iri k!"http://ex/id=123")) := by decide +kernel
example : firstSubject k!"PREFIX ns: <http://ex/> SELECT * { ns:123 ?p ?o }" =
    some (.term (.iri k!"http://ex/123")) := by decide +kernel

/-- 4.1.1.1 "The prefix label or the local part may be empty." -/
example : firstSubject k!"PREFIX : <http://ex/a> SELECT * { : ?p ?o }" =
    some (.term (.iri k!"http://ex/a")) := by decide +kernel

/-- An undeclared prefix is an error. -/
example : isErr (parseQuery k!"SELECT * { ns:x ?p ?o }") = true := by decide +kernel

/-- 4.1.1: RDF URI references with the excluded characters are not IRIs. -/
example : isSparqlIRIChars k!"http://ex/a b" = false := by decide +kernel
example : isSparqlIRIChars k!"http://ex/a{b}" = false := by decide +kernel
example : isSparqlIRIChars k!"http://example.org/book/book1" = true := by decide +kernel

/-! ### RFC 3986 section 5.4 reference resolution examples (base "http://a/b/c/d;p?q") -/

def rfcBase : Str := k!"http://a/b/c/d;p?q"

/-- 5.4.1 Normal Examples. -/
example : resolveRef rfcBase k!"g:h" = k!"g:h" := by decide +kernel
example : resolveRef rfcBase k!"g" = k!"http://a/b/c/g" := by decide +kernel
example : resolveRef rfcBase k!"./g" = k!"http://a/b/c/g" := by decide +kernel
example : resolveRef rfcBase k!"g/" = k!"http://a/b/c/g/" := by decide +kernel
example : resolveRef rfcBase k!"/g" = k!"http://a/g" := by decide +kernel
example : resolveRef rfcBase k!"//g" = k!"http://g" := by decide +kernel
example : resolveRef rfcBase k!"?y" = k!"http://a/b/c/d;p?y" := by decide +kernel
example : resolveRef rfcBase k!"g?y" = k!"http://a/b/c/g?y" := by decide +kernel
example : resolveRef rfcBase k!"#s" = k!"http://a/b/c/d;p?q#s" := by decide +kernel
example : resolveRef rfcBase k!"g#s" = k!"http://a/b/c/g#s" := by decide +kernel
example : resolveRef rfcBase k!"g?y#s" = k!"http://a/b/c/g?y#s" := by decide +kernel
example : resolveRef rfcBase k!";x" = k!"http://a/b/c/;x" := by decide +kernel
example : resolveRef rfcBase k!"" = k!"http://a/b/c/d;p?q" := by decide +kernel
example : resolveRef rfcBase k!"." = k!"http://a/b/c/" := by decide +kernel
example : resolveRef rfcBase k!"./" = k!"http://a/b/c/" := by decide +kernel
example : resolveRef rfcBase k!".." = k!"http://a/b/" := by decide +kernel
example : resolveRef rfcBase k!"../g" = k!"http://a/b/g" := by decide +kernel
example : resolveRef rfcBase k!"../.." = k!"http://a/" := by decide +kernel
example : resolveRef rfcBase k!"../../g" = k!"http://a/g" := by decide +kernel

/-- 5.4.2 Abnormal Examples (a sample). -/
example : resolveRef rfcBase k!"../../../g" = k!"http://a/g" := by decide +kernel
example : resolveRef rfcBase k!"/./g" = k!"http://a/g" := by decide +kernel
example : resolveRef rfcBase k!"/../g" = k!"http://a/g" := by decide +kernel
example : resolveRef rfcBase k!"g." = k!"http://a/b/c/g." := by decide +kernel
example : resolveRef rfcBase k!"./../g" = k!"http://a/b/g" := by decide +kernel
example : resolveRef rfcBase k!"g/./h" = k!"http://a/b/c/g/h" := by decide +kernel
example : resolveRef rfcBase k!"g/../h" = k!"http://a/b/c/h" := by decide +kernel

/-- 4.1.1.2 the base IRI comes from BASE, else the encapsulating entity, else the retrieval
URI, else the default. -/
example : determineBase none (some k!"http://enc/") (some k!"http://ret/") k!"http://def/" =
    k!"http://enc/" := by decide +kernel
example : determineBase none none none k!"http://def/" = k!"http://def/" := by decide +kernel

/-! ## 4.1.2 Literals -/

/-- The object of the first triple of `?s ?p LIT` (with prefix appNS declared). -/
def litOf (lit : Str) : Option TV :=
  (whereTriples (k!"PREFIX appNS: <http://example.org/app#> SELECT * { ?s ?p " ++ lit ++
    k!" }")).head?.map (·.2.2)

def L (lex : Str) (dt : Option Str) (lang : Option Str) : Option TV :=
  some (.term (.lit ⟨lex, dt, lang⟩))

/-- 4.1.2 "Examples of literal syntax in SPARQL include": each one. -/
example : litOf k!"\"chat\"" = L k!"chat" none none := by decide +kernel
example : litOf k!"'chat'@fr" = L k!"chat" none (some k!"fr") := by decide +kernel
example : litOf k!"\"xyz\"^^<http://example.org/ns/userDatatype>" =
    L k!"xyz" (some k!"http://example.org/ns/userDatatype") none := by decide +kernel
example : litOf k!"\"abc\"^^appNS:appDataType" =
    L k!"abc" (some k!"http://example.org/app#appDataType") none := by decide +kernel
example : litOf k!"'''The librarian said, \"Perhaps you would enjoy 'War and Peace'.\"'''" =
    L k!"The librarian said, \"Perhaps you would enjoy 'War and Peace'.\"" none none := by
  decide +kernel
/-- "1, which is the same as "1"^^xsd:integer" -/
example : litOf k!"1" = litOf k!"\"1\"^^<http://www.w3.org/2001/XMLSchema#integer>" := by
  decide +kernel
/-- "1.3, which is the same as "1.3"^^xsd:decimal" -/
example : litOf k!"1.3" = litOf k!"\"1.3\"^^<http://www.w3.org/2001/XMLSchema#decimal>" := by
  decide +kernel
/-- "1.300, which is the same as "1.300"^^xsd:decimal" -/
example : litOf k!"1.300" = litOf k!"\"1.300\"^^<http://www.w3.org/2001/XMLSchema#decimal>" := by
  decide +kernel
/-- "1.0e6, which is the same as "1.0e6"^^xsd:double" -/
example : litOf k!"1.0e6" = litOf k!"\"1.0e6\"^^<http://www.w3.org/2001/XMLSchema#double>" := by
  decide +kernel
/-- "true, which is the same as "true"^^xsd:boolean" -/
example : litOf k!"true" = litOf k!"\"true\"^^<http://www.w3.org/2001/XMLSchema#boolean>" := by
  decide +kernel
/-- "false, which is the same as "false"^^xsd:boolean" -/
example : litOf k!"false" = litOf k!"\"false\"^^<http://www.w3.org/2001/XMLSchema#boolean>" := by
  decide +kernel
/-- 4.1.2 + 19.8 note 1: the keyword TRUE (case-insensitive) is a BooleanLiteral token whose
"lexical value of the token" is "TRUE", not a valid xsd:boolean lexical form (see
Observations). -/
example : litOf k!"TRUE" = L k!"TRUE" (some xsdBoolean) none := by decide +kernel
/-- Signed numbers keep their sign in the lexical form. -/
example : litOf k!"-5" = L k!"-5" (some xsdInteger) none := by decide +kernel

/-! ## 4.1.3 Query variables -/

/-- 4.1.3 "In a query, $abc and ?abc identify the same variable." -/
example : whereTriples k!"SELECT * { $abc ?p ?abc }" =
    [(.var k!"abc", .var k!"p", .var k!"abc")] := by decide +kernel

/-! ## 4.1.4 Blank nodes -/

/-- "[ :p "v" ] ." allocates a unique blank node label and is equivalent to "_:b57 :p "v" ." -/
example : ptIsoBy [(ab 0, qb k!"b57")] (pat4 k!"[ :p \"v\" ] .") (pat4 k!"_:b57 :p \"v\" .") = true := by
  decide +kernel
/-- "[] :p "v" ." is the same. -/
example : ptIsoBy [(ab 0, qb k!"b57")] (pat4 k!"[] :p \"v\" .") (pat4 k!"_:b57 :p \"v\" .") = true := by
  decide +kernel
/-- "[ :p "v" ] :q "w" ." is equivalent to the two triples "_:b57 :p "v" . _:b57 :q "w" ." -/
example : ptIsoBy [(ab 0, qb k!"b57")] (pat4 k!"[ :p \"v\" ] :q \"w\" .")
    (pat4 k!"_:b57 :p \"v\" . _:b57 :q \"w\" .") = true := by decide +kernel
/-- ":x :q [ :p "v" ] ." is equivalent to ":x :q _:b57 . _:b57 :p "v" ." -/
example : ptIsoBy [(ab 0, qb k!"b57")] (pat4 k!":x :q [ :p \"v\" ] .")
    (pat4 k!":x  :q _:b57 . _:b57 :p \"v\" .") = true := by decide +kernel
/-- "[ foaf:name ?name ; foaf:mbox <mailto:alice@example.org> ]" is "the same as writing the
following basic graph pattern for some uniquely allocated blank node label, "b18"". -/
example : ptIsoBy [(ab 0, qb k!"b18")]
    (pat4 k!"[ foaf:name  ?name ; foaf:mbox  <mailto:alice@example.org> ]")
    (pat4 k!"_:b18  foaf:name  ?name .  _:b18  foaf:mbox  <mailto:alice@example.org> .") = true := by
  decide +kernel
/-- 4.1.4 "A unique blank node will be used": two [] give two different blank nodes. -/
example : (match pat4 k!"[] :p [] ." with
    | [(s, _, o)] => s != o
    | _ => false) = true := by decide +kernel

/-! ## 4.2 Triple patterns -/

/-- 4.2 "The following examples express the same query" (three queries, same algebra). -/
example : algebraOf k!"PREFIX  dc: <http://purl.org/dc/elements/1.1/>
SELECT  ?title
WHERE   { <http://example.org/book/book1> dc:title ?title }" = algebraOf k!"PREFIX  dc: <http://purl.org/dc/elements/1.1/>
PREFIX  : <http://example.org/book/>

SELECT  $title
WHERE   { :book1  dc:title  $title }" := by decide +kernel
example : algebraOf k!"PREFIX  dc: <http://purl.org/dc/elements/1.1/>
SELECT  ?title
WHERE   { <http://example.org/book/book1> dc:title ?title }" = algebraOf k!"BASE    <http://example.org/book/>
PREFIX  dc: <http://purl.org/dc/elements/1.1/>

SELECT  $title
WHERE   { <book1>  dc:title  ?title }" := by decide +kernel

/-- 4.2.1 Predicate-object lists: "?x foaf:name ?name ; foaf:mbox ?mbox ." is the same as the
two triple patterns. -/
example : pat4 k!"?x  foaf:name  ?name ; foaf:mbox  ?mbox ." =
    pat4 k!"?x  foaf:name  ?name .  ?x  foaf:mbox  ?mbox ." := by decide +kernel
/-- 4.2.2 Object lists. -/
example : pat4 k!"?x foaf:nick  \"Alice\" , \"Alice_\" ." =
    pat4 k!"?x  foaf:nick  \"Alice\" .  ?x  foaf:nick  \"Alice_\" ." := by decide +kernel
/-- 4.2.2 "Object lists can be combined with predicate-object lists". -/
example : pat4 k!"?x  foaf:name ?name ; foaf:nick  \"Alice\" , \"Alice_\" ." =
    pat4 k!"?x  foaf:name  ?name .  ?x  foaf:nick  \"Alice\" .  ?x  foaf:nick  \"Alice_\" ." := by
  decide +kernel

/-- 4.2.3 "(1 ?x 3 4) :p "w" ." is syntactic sugar for the printed triples with b0..b3. -/
example : ptIsoBy [(ab 0, qb k!"b0"), (ab 1, qb k!"b1"), (ab 2, qb k!"b2"), (ab 3, qb k!"b3")]
    (pat4 k!"(1 ?x 3 4) :p \"w\" .")
    (pat4 k!"_:b0  rdf:first  1 ;
          rdf:rest   _:b1 .
    _:b1  rdf:first  ?x ;
          rdf:rest   _:b2 .
    _:b2  rdf:first  3 ;
          rdf:rest   _:b3 .
    _:b3  rdf:first  4 ;
          rdf:rest   rdf:nil .
    _:b0  :p         \"w\" .") = true := by decide +kernel

/-- 4.2.3 nested collections: "(1 [:p :q] ( 2 ) ) ." is syntactic sugar for the printed
triples with b0..b4 (the allocation order of the expansion matches the printed labels). -/
example : ptIsoBy [(ab 0, qb k!"b0"), (ab 1, qb k!"b1"), (ab 2, qb k!"b2"), (ab 3, qb k!"b3"),
      (ab 4, qb k!"b4")]
    (pat4 k!"(1 [:p :q] ( 2 ) ) .")
    (pat4 k!"_:b0  rdf:first  1 ;
          rdf:rest   _:b1 .
    _:b1  rdf:first  _:b2 .
    _:b2  :p         :q .
    _:b1  rdf:rest   _:b3 .
    _:b3  rdf:first  _:b4 .
    _:b4  rdf:first  2 ;
          rdf:rest   rdf:nil .
    _:b3  rdf:rest   rdf:nil .") = true := by decide +kernel

/-- 4.2.3 "The form "()" is an alternative for the IRI
http://www.w3.org/1999/02/22-rdf-syntax-ns#nil." -/
example : pat4 k!":x :p () ." = pat4 k!":x :p rdf:nil ." := by decide +kernel

/-- 4.2.4 "?x a :Class1 . [ a :appClass ] :p "v" ." is syntactic sugar for the printed
triples. -/
example : ptIsoBy [(ab 0, qb k!"b0")] (pat4 k!"?x  a  :Class1 .  [ a :appClass ] :p \"v\" .")
    (pat4 k!"?x    rdf:type  :Class1 .  _:b0  rdf:type  :appClass .  _:b0  :p        \"v\" .") = true := by
  decide +kernel
/-- 4.2.4 "This keyword is case-sensitive.": "A" is not the keyword a. -/
example : isErr (parseQuery k!"SELECT * { ?x A ?c }") = true := by decide +kernel

/-! ## 19.1-19.4 Request strings, escapes, white space, comments -/

/-- 19.2 "<ab\u00E9xy>  # Codepoint 00E9 is Latin small e with acute - é". -/
example : (tokenize k!"<ab\\u00E9xy>").toOption = some [⟨.IRIREF, ['<', 'a', 'b', 'é', 'x', 'y', '>']⟩] := by
  decide +kernel
/-- 19.2 "\u03B1:a  # Codepoint x03B1 is Greek small alpha - α". -/
example : (kinds <$> tokenize k!"\\u03B1:a").toOption = some [.PNAME_LN] := by decide +kernel
example : (tokenize k!"\\u03B1:a").toOption = some [⟨.PNAME_LN, ['α', ':', 'a']⟩] := by decide +kernel
/-- 19.2 "a\u003Ab  # a:b -- codepoint x3A is colon": the escape becomes a ':' with
significance in the grammar. -/
example : (tokenize k!"a\\u003Ab").toOption = some [⟨.PNAME_LN, k!"a:b"⟩] := by decide +kernel
/-- 19.2 \U with eight hex digits. -/
example : (tokenize k!"\"\\U0001F600\"").toOption = some [⟨.STRING_LITERAL2, ['"', Char.ofNat 0x1F600, '"']⟩] := by
  decide +kernel
/-- 19.2 "the variable "?x\u0020y" is not legal (\u0020 is a space and is not permitted in a
variable name)": after escape processing the input is "?x y", which does not tokenize as one
variable (the "y" is not a token). -/
example : isErr (tokenize k!"?x\\u0020y") = true := by decide +kernel

/-- 19.2 escapes are processed before parsing, also inside strings: the request text
"\\u0041" (a backslash, then \u0041) becomes "\A", an illegal string escape; a string
cannot contain the characters \u0041 literally (see Observations). -/
example : isErr (tokenize ['"', '\\', '\\', 'u', '0', '0', '4', '1', '"']) = true := by decide +kernel

/-- 19.3 "?a<?b&&?c>?d is the token sequence variable '?a', an IRI '<?b&&?c>', and variable
'?d', not a expression involving the operator '&&'". -/
example : (tokenize k!"?a<?b&&?c>?d").toOption =
    some [⟨.VAR1, k!"?a"⟩, ⟨.IRIREF, k!"<?b&&?c>"⟩, ⟨.VAR1, k!"?d"⟩] := by decide +kernel

/-- 19.3 "White space is significant in strings. Otherwise, white space is ignored between
tokens." -/
example : (tokenize k!"SELECT  *\n\t{ }").toOption = (tokenize k!"SELECT * { }").toOption := by
  decide +kernel
example : (tokenize k!"\"a b\"").toOption = some [⟨.STRING_LITERAL2, k!"\"a b\""⟩] := by decide +kernel

/-- 19.4 comments are white space; a '#' inside an IRI or a string is not a comment; a
comment may end at the end of file. -/
example : (tokenize k!"SELECT * # a comment\n{ }").toOption = (tokenize k!"SELECT * { }").toOption := by
  decide +kernel
example : (kinds <$> tokenize k!"<http://ex/#frag> \"#x\" # trailing").toOption =
    some [.IRIREF, .STRING_LITERAL2] := by decide +kernel
example : (tokenize k!"SELECT * { } # comment\r?x").toOption =
    (tokenize k!"SELECT * { } ?x").toOption := by decide +kernel

/-! ## 19.5 IRI references, BASE, PREFIX -/

/-- A toy instance of the RFC 3987 parameter: no excluded characters and at most one '#'
(enough for the example of 19.5). -/
def toyIsIRIRef (s : Str) : Bool := isSparqlIRIChars s && (s.filter (· == '#')).length ≤ 1

/-- 19.5 "the IRIREF <abc#def> may occur in a SPARQL query string, but the IRIREF <abc##def>
must not." -/
example : iriRefsOK toyIsIRIRef k!"SELECT * { <abc#def> ?p ?o }" = true := by decide +kernel
example : iriRefsOK toyIsIRIRef k!"SELECT * { <abc##def> ?p ?o }" = false := by decide +kernel

/-- 19.5 "Base IRIs declared with the BASE keyword must be absolute IRIs." -/
example : (baseAbsoluteOK <$> parseQuery k!"BASE <http://ex/> SELECT * {}").toOption = some true := by
  decide +kernel
example : (baseAbsoluteOK <$> parseQuery k!"BASE <http://ex/> BASE <sub/> SELECT * {}").toOption =
    some false := by decide +kernel

/-- 19.5 "A prefix declared with the PREFIX keyword may not be re-declared in the same
query." -/
example : (prefixNotRedeclaredOK <$> parseQuery k!"PREFIX a: <http://a/> PREFIX b: <http://b/> SELECT * {}").toOption =
    some true := by decide +kernel
example : (prefixNotRedeclaredOK <$> parseQuery k!"PREFIX a: <http://a/> PREFIX a: <http://b/> SELECT * {}").toOption =
    some false := by decide +kernel

/-! ## 19.6 Blank node labels; 5.1.1 -/

/-- 19.6 / 5.1.1: the same label in two basic graph patterns is not allowed. -/
example : (bnodeLabelsOK <$> parseQuery k!"SELECT * { _:a <p:p> ?x . { _:a <p:q> ?y } }").toOption =
    some false := by decide +kernel
/-- The same label within one basic graph pattern is fine, also across a FILTER (5.1: "A
sequence of triple patterns, with optional filters, comprises a single basic graph
pattern"). -/
example : (bnodeLabelsOK <$> parseQuery k!"SELECT * { _:a <p:p> ?x . FILTER(?x) _:a <p:q> ?y }").toOption =
    some true := by decide +kernel
/-- "Any other graph pattern terminates a basic graph pattern": an OPTIONAL in between
makes two basic graph patterns. -/
example : (bnodeLabelsOK <$> parseQuery k!"SELECT * { _:a <p:p> ?x OPTIONAL { ?x <p:r> ?z } _:a <p:q> ?y }").toOption =
    some false := by decide +kernel

/-! ## 19.7 Escape sequences in strings -/

/-- 19.7 examples: "abc\n", "xy\rz", 'xy\tz'. -/
example : litOf k!"\"abc\\n\"" = L ['a', 'b', 'c', '\n'] none none := by decide +kernel
example : litOf k!"\"xy\\rz\"" = L ['x', 'y', '\r', 'z'] none none := by decide +kernel
example : litOf k!"'xy\\tz'" = L ['x', 'y', '\t', 'z'] none none := by decide +kernel
/-- All eight escapes. -/
example : unescapeString k!"\\t\\n\\r\\b\\f\\\"\\'\\\\" =
    some ['\t', '\n', '\r', Char.ofNat 8, Char.ofNat 12, '"', '\'', '\\'] := by decide +kernel
/-- 19.8 note 2 "Escape sequences are case sensitive.": \N is not an escape. -/
example : isErr (tokenize k!"\"a\\Nb\"") = true := by decide +kernel

/-! ## 19.8 Grammar notes -/

/-- Note 1: keywords are case-insensitive. -/
example : algebraOf k!"select * where { ?s ?p ?o } limit 1" =
    algebraOf k!"SELECT * WHERE { ?s ?p ?o } LIMIT 1" := by decide +kernel
/-- Note 3: longest match: "DESCRIBE" is not "DESC" followed by "RIBE"; "<=" is one token. -/
example : (kinds <$> tokenize k!"DESCRIBE <=").toOption =
    some [.kw k!"DESCRIBE", .punct k!"<="] := by decide +kernel
/-- Note 5: "There are two entry points into the grammar: QueryUnit for SPARQL queries,
and UpdateUnit for SPARQL Update requests." An update request is not a QueryUnit. -/
example : isErr (parseQuery k!"INSERT DATA { <a:a> <a:b> <a:c> }") = true := by decide +kernel
/-- Note 6: "?x -1" is the subtraction of the unsigned number, the same as "?x - 1". -/
example : algebraOf k!"SELECT (?x -1 AS ?y) { ?x ?p ?o }" =
    algebraOf k!"SELECT (?x - 1 AS ?y) { ?x ?p ?o }" := by decide +kernel
/-- Note 6 with a multiplicative tail: "?x -1 * 2" is ?x - (1 * 2). -/
example : algebraOf k!"SELECT (?x -1 * 2 AS ?y) { ?x ?p ?o }" =
    algebraOf k!"SELECT (?x - (1 * 2) AS ?y) { ?x ?p ?o }" := by decide +kernel
/-- Note 7: "The tokens INSERT DATA, DELETE DATA, DELETE WHERE allow any amount of white space
between the words." -/
example : (kinds <$> tokenize k!"INSERT   DATA delete\n where").toOption =
    some [.kw k!"INSERT DATA", .kw k!"DELETE WHERE"] := by decide +kernel
/-- Note 11: VALUES arity. -/
example : (valuesArityOK <$> parseQuery k!"SELECT * { VALUES (?x ?y) { (1 2) (3 UNDEF) } }").toOption =
    some true := by decide +kernel
example : (valuesArityOK <$> parseQuery k!"SELECT * { VALUES (?x ?y) { (1) } }").toOption =
    some false := by decide +kernel
/-- Note 12: "Variables introduced by AS in a SELECT clause must not already be in-scope." -/
example : ((fun q => q.levels.all selectAsOK) <$> parseQuery k!"SELECT (1 AS ?x) { ?x ?p ?o }").toOption =
    some false := by decide +kernel
example : ((fun q => q.levels.all selectAsOK) <$> parseQuery k!"SELECT (1 AS ?z) { ?x ?p ?o }").toOption =
    some true := by decide +kernel
/-- 18.2.4.4 the corresponding translation step raises the syntax error. -/
example : isErr (parseQuery k!"SELECT (1 AS ?x) { ?x ?p ?o }" >>= translateQuery) = true := by
  decide +kernel
/-- Note 14: "Aggregate functions may only be used in SELECT, HAVING and ORDER BY clauses." -/
example : (aggPlacementOK <$> parseQuery k!"SELECT * { ?x ?p ?o FILTER(COUNT(?x) > 1) }").toOption =
    some false := by decide +kernel
example : (aggPlacementOK <$> parseQuery k!"SELECT (COUNT(?x) AS ?c) { ?x ?p ?o } HAVING (COUNT(?x) > 1)").toOption =
    some true := by decide +kernel
/-- Note 15: "Only custom aggregate functions use the DISTINCT keyword in a function call." -/
example : (distinctCallOK (· == k!"http://ex/agg") <$>
    parseQuery k!"SELECT (<http://ex/agg>(DISTINCT ?x) AS ?a) { ?x ?p ?o }").toOption = some true := by
  decide +kernel
example : (distinctCallOK (· == k!"http://ex/agg") <$>
    parseQuery k!"SELECT (<http://ex/f>(DISTINCT ?x) AS ?a) { ?x ?p ?o }").toOption = some false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesSyntax
