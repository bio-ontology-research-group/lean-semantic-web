import Owl2Verify.SemWeb.Full.Sparql12.Terms

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Results

  The changes in the SPARQL 1.2 results formats:
  * SPARQL 1.2 Query Results JSON Format (W3C Working Draft 10 December 2026): 1.1 / 3.1.3
    version announcement, 3.2.2 encoding of RDF terms with "its:dir" and "triple";
  * SPARQL 1.2 Query Results XML Format (W3C Working Draft 10 December 2026): 1.1 / 2.1 version,
    2.1 the its namespace, 2.3.1 literal with its:dir, triple element;
  * SPARQL 1.2 Query Results CSV and TSV Formats (W3C Working Draft 19 November 2026): 3.2 and
    4.2 serialisation of directional literals and triple terms (recursive, with RFC 4180
    quoting applied recursively in CSV).
  JSON and XML are modelled as small trees (no character-level JSON/XML syntax: parameters of
  RFC 8259 / XML 1.0).  CSV and TSV are character-level.
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## JSON format -/

/-- A JSON value (only the shapes used). -/
inductive Json where
  | str (s : String)
  | bool (b : Bool)
  | obj (kvs : List (String × Json))
  | arr (l : List Json)
  deriving Repr

def Json.get? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj kvs => kvs.lookup k
  | _ => none

def Json.str? : Json → Option String
  | .str s => some s
  | _ => none

/-- JSON 3.2.2 Encoding RDF terms: IRI, literal (no datatype for xsd:string), literal with
"xml:lang", literal with "xml:lang" and "its:dir", literal with "datatype", blank node, and
"Triple term, with subject S, predicate P, and object O: {"type": "triple", "value":
{"subject": "S", "predicate": "P", "object": "O"}}" where "The subject, predicate, and object
of a triple term are encoded using the same format, recursively." -/
def termJson : Term → Json
  | .iri i => .obj [("type", .str "uri"), ("value", .str i.val)]
  | .bnode b => .obj [("type", .str "bnode"), ("value", .str b)]
  | .lit l =>
      match l.lang, l.dir with
      | some t, some d =>
          .obj [("type", .str "literal"), ("value", .str l.lex), ("xml:lang", .str t),
            ("its:dir", .str d.toText)]
      | some t, none => .obj [("type", .str "literal"), ("value", .str l.lex), ("xml:lang", .str t)]
      | none, _ =>
          if l.dt = xsdString then .obj [("type", .str "literal"), ("value", .str l.lex)]
          else .obj [("type", .str "literal"), ("value", .str l.lex), ("datatype", .str l.dt.val)]
  | .tt s p o => .obj [("type", .str "triple"),
      ("value", .obj [("subject", termJson s), ("predicate", termJson p), ("object", termJson o)])]

/-- Decoding (the inverse reading of the table; a literal with an explicit "datatype" of
xsd:string, as in example 5.2, is accepted). -/
def jsonTerm : Nat → Json → Option Term
  | 0, _ => none
  | f + 1, j => do
    let ty ← (j.get? "type").bind Json.str?
    match ty with
    | "uri" => do let v ← (j.get? "value").bind Json.str?; pure (.iri ⟨v⟩)
    | "bnode" => do let v ← (j.get? "value").bind Json.str?; pure (.bnode v)
    | "literal" => do
        let v ← (j.get? "value").bind Json.str?
        match (j.get? "xml:lang").bind Json.str?, (j.get? "its:dir").bind Json.str?,
            (j.get? "datatype").bind Json.str? with
        | some t, some d, _ => do let bd ← BaseDir.ofText? d; pure (.lit (.dirLangStr v t bd))
        | some t, none, _ => pure (.lit (.langStr v t))
        | none, _, some d => pure (.lit (.typed v ⟨d⟩))
        | none, _, none => pure (.lit (.str v))
    | "triple" => do
        let v ← j.get? "value"
        let s ← (v.get? "subject").bind (jsonTerm f)
        let p ← (v.get? "predicate").bind (jsonTerm f)
        let o ← (v.get? "object").bind (jsonTerm f)
        pure (.tt s p o)
    | _ => none

/-- JSON 3.1 "head" with "vars", optional "link" and, new, optional "version" (3.1.3); 3.2.1
"bindings": one object per solution, "A variable does not appear in an array element if it is
not bound". -/
def selectJson (vars : List Var) (sols : List Mu) (version : Option String) : Json :=
  .obj [("head", .obj ([("vars", .arr (vars.map fun v => .str v.name))] ++
            (match version with | some v => [("version", .str v)] | none => []))),
        ("results", .obj [("bindings", .arr (sols.map fun μ =>
            .obj (μ.map fun (v, t) => (v.name, termJson t))))])]

/-- JSON 4: ASK results; 4.1 "head" lists only "link" (no "version" member is defined for boolean
results, Observation 14). -/
def askJson (b : Bool) : Json := .obj [("head", .obj []), ("boolean", .bool b)]

/-! ## XML format -/

inductive Xml where
  | elem (name : String) (attrs : List (String × String)) (children : List Xml)
  | text (s : String)
  deriving Repr

def itsNS : String := "http://www.w3.org/2005/11/its"
def srNS : String := "http://www.w3.org/2005/sparql-results#"

/-- XML 2.3.1 binding values: uri, literal, literal xml:lang, literal xml:lang its:dir, literal
datatype, bnode, and "Triple Term ... <triple><subject>S</subject><predicate>P</predicate>
<object>O</object></triple>" where "S, P, and O in Triple Terms are encoded recursively, using
the same format, without the enclosing <binding> tag". -/
def termXml : Term → Xml
  | .iri i => .elem "uri" [] [.text i.val]
  | .bnode b => .elem "bnode" [] [.text b]
  | .lit l =>
      match l.lang, l.dir with
      | some t, some d => .elem "literal" [("xml:lang", t), ("its:dir", d.toText)] [.text l.lex]
      | some t, none => .elem "literal" [("xml:lang", t)] [.text l.lex]
      | none, _ =>
          if l.dt = xsdString then .elem "literal" [] [.text l.lex]
          else .elem "literal" [("datatype", l.dt.val)] [.text l.lex]
  | .tt s p o => .elem "triple" []
      [.elem "subject" [] [termXml s], .elem "predicate" [] [termXml p],
       .elem "object" [] [termXml o]]

def Term.hasDir : Term → Bool
  | .lit l => l.dir.isSome
  | .tt s p o => s.hasDir || p.hasDir || o.hasDir
  | _ => false

/-- XML 2.1: the document element; with its namespace and its:version="2.0" unless "no literals
with base direction appear in the results" (then "may be simplified"); "The optional version
attribute MAY be used on the sparql element" (1.1 says a "version child element",
Observation 15). -/
def selectXml (vars : List Var) (sols : List Mu) (version : Option String) : Xml :=
  let needIts := sols.any fun μ => μ.any fun (_, t) => t.hasDir
  .elem "sparql"
    ([("xmlns", srNS)] ++ (if needIts then [("xmlns:its", itsNS), ("its:version", "2.0")] else []) ++
      (match version with | some v => [("version", v)] | none => []))
    [.elem "head" [] (vars.map fun v => .elem "variable" [("name", v.name)] []),
     .elem "results" [] (sols.map fun μ => .elem "result" []
        (μ.map fun (v, t) => .elem "binding" [("name", v.name)] [termXml t]))]

/-! ## CSV format (3.2) -/

def needsQuote (cs : List Char) : Bool := cs.any fun c => c == '"' || c == ',' || c == '\n' || c == '\r'

/-- RFC 4180 quoting: "Fields are delimited by a pair of quotation marks ... Inline " is written
using a pair of quotation marks """. -/
def quoteCsv (cs : List Char) : List Char :=
  '"' :: (cs.flatMap fun c => if c == '"' then ['"', '"'] else [c]) ++ ['"']

def csvField (cs : List Char) : List Char := if needsQuote cs then quoteCsv cs else cs

/-- CSV 3.2 term text: IRIs "by a string of the characters of the IRI"; literals "by their
lexical value alone, without any language tag, base direction, or datatype"; blank nodes
"_:label"; triple terms "<<( subject predicate object )>>" with single spaces, components
"recursively serialized", and "If the object is a literal, then it MUST be encapsulated within a
pair of quotation marks" (with the quoting mechanism "applied recursively", i.e. RFC 4180
quoting of the inner literal). -/
def csvTerm : Term → List Char
  | .iri i => i.val.toList
  | .lit l => l.lex.toList
  | .bnode b => "_:".toList ++ b.toList
  | .tt s p o =>
      "<<( ".toList ++ csvTerm s ++ [' '] ++ csvTerm p ++ [' '] ++
        (match o with
         | .lit l => quoteCsv l.lex.toList
         | _ => csvTerm o) ++ " )>>".toList

/-- CSV 3.1: header of variable names "without leading question marks ?, separated by commas";
one line per solution, an empty field for an unbound variable; CRLF line ends (2.). -/
def csvTable (vars : List Var) (sols : List Mu) : String :=
  let line (fs : List (List Char)) : List Char := List.intercalate [','] fs ++ ['\r', '\n']
  String.ofList (line (vars.map fun v => csvField v.name.toList) ++
    sols.flatMap fun μ => line (vars.map fun v => match μ.lookup v with
      | some t => csvField (csvTerm t)
      | none => []))

/-- RFC 4180 field decoding (to compare fields that are quoted although they need not be). -/
def unquoteCsv (cs : List Char) : List Char :=
  match cs with
  | '"' :: r =>
      let body := r.dropLast
      let rec go : List Char → List Char
        | '"' :: '"' :: t => '"' :: go t
        | c :: t => c :: go t
        | [] => []
      go body
  | _ => cs

/-! ## TSV format (4.2) -/

/-- TSV 4.2: "Tab, newline, and carriage return characters ... are encoded in strings as \t, \n
and \r"; the double quote and backslash are escaped as in Turtle (example 4.3
"String-with-dquote\""). The long (triple-quoted) forms are never produced. -/
def tsvEscape (cs : List Char) : List Char :=
  cs.flatMap fun c =>
    if c == '\t' then ['\\', 't'] else if c == '\n' then ['\\', 'n']
    else if c == '\r' then ['\\', 'r'] else if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\'] else [c]

def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Turtle INTEGER `[+-]? [0-9]+`, DECIMAL `[+-]? [0-9]* '.' [0-9]+` and DOUBLE
`[+-]? ([0-9]+ '.' [0-9]* EXPONENT | '.' [0-9]+ EXPONENT | [0-9]+ EXPONENT)` with
EXPONENT `[eE] [+-]? [0-9]+` (RDF 1.2 Turtle, the productions of the abbreviated numbers). -/
def dropSign : List Char → List Char
  | '+' :: r => r
  | '-' :: r => r
  | r => r

def isDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all isDigitC

def isTurtleExponent : List Char → Bool
  | e :: r => (e == 'e' || e == 'E') && isDigits (dropSign r)
  | [] => false

def isTurtleInteger (s : String) : Bool := isDigits (dropSign s.toList)

def isTurtleDecimal (s : String) : Bool :=
  let cs := dropSign s.toList
  let a := cs.takeWhile isDigitC
  match cs.drop a.length with
  | '.' :: r => isDigits r
  | _ => false

def isTurtleDouble (s : String) : Bool :=
  let cs := dropSign s.toList
  let a := cs.takeWhile isDigitC
  match cs.drop a.length with
  | '.' :: r =>
      let b := r.takeWhile isDigitC
      (!a.isEmpty && isTurtleExponent (r.drop b.length)) || (a.isEmpty && !b.isEmpty && isTurtleExponent (r.drop b.length))
  | r => !a.isEmpty && isTurtleExponent r

/-- The literal is an XSD integer, decimal or double whose lexical form is that of the Turtle
abbreviation of its datatype. -/
def isAbbrevNumber (l : Literal) : Bool :=
  (l.dt = xsdInteger && isTurtleInteger l.lex) || (l.dt = xsdDecimal && isTurtleDecimal l.lex) ||
  (l.dt = xsdDouble && isTurtleDouble l.lex)

/-- "The abbreviated forms for numbers (XSD integers, decimals, and doubles) SHOULD be used":
a literal of these datatypes is written in the abbreviated form whenever its lexical form is
that of the Turtle production. -/
def tsvTerm : Term → List Char
  | .iri i => '<' :: i.val.toList ++ ['>']
  | .bnode b => "_:".toList ++ b.toList
  | .lit l =>
      let q := '"' :: tsvEscape l.lex.toList ++ ['"']
      match l.lang, l.dir with
      | some t, some d => q ++ '@' :: t.toList ++ "--".toList ++ d.toText.toList
      | some t, none => q ++ '@' :: t.toList
      | none, _ =>
          if l.dt = xsdString then q
          else if isAbbrevNumber l then l.lex.toList
          else q ++ "^^<".toList ++ l.dt.val.toList ++ ['>']
  | .tt s p o =>
      "<<( ".toList ++ tsvTerm s ++ [' '] ++ tsvTerm p ++ [' '] ++ tsvTerm o ++ " )>>".toList

/-- TSV 4.1: header "?x<TAB>?y", rows of terms separated by tabs, LF line ends. -/
def tsvTable (vars : List Var) (sols : List Mu) : String :=
  let line (fs : List (List Char)) : List Char := List.intercalate ['\t'] fs ++ ['\n']
  String.ofList (line (vars.map fun v => '?' :: v.name.toList) ++
    sols.flatMap fun μ => line (vars.map fun v => match μ.lookup v with
      | some t => tsvTerm t
      | none => []))

/-! ## Checks against the documents' examples -/

def exI (n : String) : Term := .iri ⟨"http://example/" ++ n⟩

/-- CSV 3.4, third data row: the triple term with a literal object containing quotes, exactly
as printed: "<<( http://example/carol http://example/says ""Hello world, my name is
""""Alice""""."" )>>". -/
example : csvField (csvTerm (.tt (exI "carol") (exI "says")
      (.lit (.str "Hello world, my name is \"Alice\".")))) =
    "\"<<( http://example/carol http://example/says \"\"Hello world, my name is \"\"\"\"Alice\"\"\"\".\"\" )>>\"".toList := by
  decide

/-- CSV 3.4, first data row, triple column: printed unquoted. -/
example : csvField (csvTerm (.tt (exI "alice") (exI "knows") (exI "bob"))) =
    "<<( http://example/alice http://example/knows http://example/bob )>>".toList := by decide

/-- CSV 3.4 prints the x field as "Alice" (quoted); our serialisation leaves it unquoted; both
decode to the same field value. -/
example : unquoteCsv "\"Alice\"".toList = csvField (csvTerm (.lit (.str "Alice"))) := by decide

/-- CSV 3.3: a directional literal is written as its lexical form only
("_:b1,String-with-lang-dir"); a literal with a quote is quoted ("String-with-dquote"""). -/
example : csvTable [⟨"x"⟩, ⟨"literal"⟩]
    [[(⟨"literal"⟩, .lit (.str "String-with-dquote\"")), (⟨"x"⟩, exI "x")],
     [(⟨"literal"⟩, .lit (.dirLangStr "String-with-lang-dir" "en" .ltr)), (⟨"x"⟩, .bnode "b1")]] =
    "x,literal\r\nhttp://example/x,\"String-with-dquote\"\"\"\r\n_:b1,String-with-lang-dir\r\n" := by
  decide

/-- TSV 4.3 / 4.4 rows. -/
example : tsvTerm (.lit (.dirLangStr "String-with-lang-dir" "en" .ltr)) =
    "\"String-with-lang-dir\"@en--ltr".toList := by decide
example : tsvTerm (.lit (.typed "123" xsdInteger)) = "123".toList := by decide
/-- Decimals and doubles are abbreviated too; a lexical form outside the Turtle production is
written with the datatype. -/
theorem tsv_numbers :
    tsvTerm (.lit (.typed "-1.5" xsdDecimal)) = "-1.5".toList ∧
    tsvTerm (.lit (.typed "1.5E3" xsdDouble)) = "1.5E3".toList ∧
    tsvTerm (.lit (.typed ".5e-3" xsdDouble)) = ".5e-3".toList ∧
    tsvTerm (.lit (.typed "12e3" xsdDouble)) = "12e3".toList ∧
    tsvTerm (.lit (.typed "+7" xsdInteger)) = "+7".toList ∧
    tsvTerm (.lit (.typed "1.5" xsdDouble)) =
      "\"1.5\"^^<http://www.w3.org/2001/XMLSchema#double>".toList ∧
    tsvTerm (.lit (.typed "5." xsdDecimal)) =
      "\"5.\"^^<http://www.w3.org/2001/XMLSchema#decimal>".toList := by decide
example : tsvTerm (.tt (.iri ⟨"http://example/carol"⟩) (.iri ⟨"http://example/says"⟩)
      (.lit (.str "Hello world, my name is \"Alice\"."))) =
    "<<( <http://example/carol> <http://example/says> \"Hello world, my name is \\\"Alice\\\".\" )>>".toList := by
  decide
example : tsvTable [⟨"x"⟩, ⟨"literal"⟩] [[(⟨"literal"⟩, .lit (.str "Missing 'x'"))]] =
    "?x\t?literal\n\t\"Missing 'x'\"\n" := by decide

/-- JSON 5.2: the triple-term binding of the example, and decoding it back. -/
def aliceTT : Term := .tt (.iri ⟨"http://example.org/alice"⟩) (.iri ⟨"http://example.org/name"⟩)
  (.lit (.str "Alice"))

example : termJson aliceTT = .obj [("type", .str "triple"), ("value", .obj [
    ("subject", .obj [("type", .str "uri"), ("value", .str "http://example.org/alice")]),
    ("predicate", .obj [("type", .str "uri"), ("value", .str "http://example.org/name")]),
    ("object", .obj [("type", .str "literal"), ("value", .str "Alice")])])] := rfl

/-- Example 5.2 writes the object with an explicit xsd:string datatype; it decodes to the same
term. -/
example : jsonTerm 5 (.obj [("type", .str "triple"), ("value", .obj [
    ("subject", .obj [("type", .str "uri"), ("value", .str "http://example.org/alice")]),
    ("predicate", .obj [("type", .str "uri"), ("value", .str "http://example.org/name")]),
    ("object", .obj [("type", .str "literal"), ("value", .str "Alice"),
      ("datatype", .str "http://www.w3.org/2001/XMLSchema#string")])])]) = some aliceTT := by
  decide

example : jsonTerm 5 (termJson (.lit (.dirLangStr "قطة" "ar" .rtl))) =
    some (.lit (.dirLangStr "قطة" "ar" .rtl)) := by decide

/-- JSON 3.1.3: "version" : "1.2" in the head. -/
example : (selectJson [⟨"x"⟩] [] (some "1.2")).get? "head" =
    some (.obj [("vars", .arr [.str "x"]), ("version", .str "1.2")]) := rfl

/-- XML 2.3.1, the triple-term example binding. -/
example : termXml aliceTT = .elem "triple" []
    [.elem "subject" [] [.elem "uri" [] [.text "http://example.org/alice"]],
     .elem "predicate" [] [.elem "uri" [] [.text "http://example.org/name"]],
     .elem "object" [] [.elem "literal" [] [.text "Alice"]]] := rfl

/-- XML 2.3.1, the directional literal of the "قطة" example. -/
example : termXml (.lit (.dirLangStr "قطة" "ar" .rtl)) =
    .elem "literal" [("xml:lang", "ar"), ("its:dir", "rtl")] [.text "قطة"] := rfl

end Owl2Verify.SemWeb.Full.Sparql12
