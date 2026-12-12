import Owl2Verify.SemWeb.Full.SparqlRl.Ebnf
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Grammar

  LD Patch, Section 6 "Concrete Syntax": every production listed there, as data, using the
  EBNF model of `SparqlRl.Ebnf`; the productions borrowed from SPARQL 1.1 Query ("s") and
  Turtle ("t") are transcribed as printed in LD Patch. Quoted strings are matched
  case-sensitively (the document has no note on case, Observation 14); white space is `WS`
  ([161s]); LD Patch does not mention comments, so none are skipped (Observation 14).
  Appendix B: media type.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Grammar
open Owl2Verify.SemWeb.Full.SparqlRl.Ebnf

def k (s : String) : GE := .lit s false
def n (s : String) : GE := .nt s
def sq (l : List GE) : GE := GE.seqL l
def al (l : List GE) : GE := GE.altL l
def o (e : GE) : GE := .opt e
def st (e : GE) : GE := .star e
def pl (e : GE) : GE := .plus e
def c1 (c : Char) : GE := .cls [ch c]
def cs (l : List (Nat × Nat)) : GE := .cls l
def hx (a b : Nat) : Nat × Nat := (a, b)
def digit : GE := cs [rg '0' '9']
def P (num name : String) (rhs : GE) : Production := { num := num, name := name, rhs := rhs }
def Tm (num name : String) (rhs : GE) : Production :=
  { num := num, name := name, rhs := rhs, terminal := true }
def wsRanges : List (Nat × Nat) := [hx 0x20 0x20, hx 0x9 0x9, hx 0xD 0xD, hx 0xA 0xA]

def prods : List Production := [
  P "1" "ldpatch" (sq [n "prologue", st (n "statement")]),
  P "2" "prologue" (st (n "prefixID")),
  P "3" "statement" (al [n "bind", n "add", n "addNew", n "delete", n "deleteExisting", n "cut", n "updateList"]),
  P "4" "bind" (sq [al [k "Bind", k "B"], n "VAR1", n "value", o (n "path"), k "."]),
  P "5" "add" (sq [al [k "Add", k "A"], k "{", n "graph", k "}", k "."]),
  P "6" "addNew" (sq [al [k "AddNew", k "AN"], k "{", n "graph", k "}", k "."]),
  P "7" "delete" (sq [al [k "Delete", k "D"], k "{", n "graph", k "}", k "."]),
  P "8" "deleteExisting" (sq [al [k "DeleteExisting", k "DE"], k "{", n "graph", k "}", k "."]),
  P "9" "cut" (sq [al [k "Cut", k "C"], n "VAR1", k "."]),
  P "10" "updateList" (sq [al [k "UpdateList", k "UL"], n "varOrIRI", n "predicate", n "slice",
    n "collection", k "."]),
  P "11" "varOrIRI" (al [n "iri", n "VAR1"]),
  P "12" "value" (al [n "iri", n "literal", n "VAR1"]),
  P "13" "path" (st (al [sq [k "/", n "step"], n "constraint"])),
  P "14" "step" (al [sq [k "^", n "iri"], n "iri", n "INDEX"]),
  P "15" "constraint" (al [sq [k "[", n "path", o (sq [k "=", n "value"]), k "]"], k "!"]),
  P "16" "slice" (sq [o (n "INDEX"), k "..", o (n "INDEX")]),
  Tm "17" "INDEX" (sq [o (c1 '-'), pl digit]),
  Tm "143s" "VAR1" (sq [c1 '?', n "VARNAME"]),
  Tm "166s" "VARNAME" (sq [al [n "PN_CHARS_U", digit],
    st (al [n "PN_CHARS_U", digit, cs [hx 0x00B7 0x00B7, hx 0x0300 0x036F, hx 0x203F 0x2040]])]),
  P "4t" "prefixID" (sq [k "@prefix", n "PNAME_NS", n "IRIREF", k "."]),
  P "18" "graph" (sq [n "triples", st (sq [k ".", n "triples"]), o (k ".")]),
  P "6t" "triples" (al [sq [n "subject", n "predicateObjectList"],
    sq [n "blankNodePropertyList", o (n "predicateObjectList")]]),
  P "7t" "predicateObjectList" (sq [n "verb", n "objectList", st (sq [k ";", o (sq [n "verb", n "objectList"])])]),
  P "8t" "objectList" (sq [n "object", st (sq [k ",", n "object"])]),
  P "9t" "verb" (al [n "predicate", k "a"]),
  P "10t*" "subject" (al [n "iri", n "BlankNode", n "collection", n "VAR1"]),
  P "11t" "predicate" (n "iri"),
  P "12t*" "object" (al [n "iri", n "BlankNode", n "collection", n "blankNodePropertyList", n "literal", n "VAR1"]),
  P "13t" "literal" (al [n "RDFLiteral", n "NumericLiteral", n "BooleanLiteral"]),
  P "14t" "blankNodePropertyList" (sq [k "[", n "predicateObjectList", k "]"]),
  P "15t" "collection" (sq [k "(", st (n "object"), k ")"]),
  P "16t" "NumericLiteral" (al [n "INTEGER", n "DECIMAL", n "DOUBLE"]),
  P "128s" "RDFLiteral" (sq [n "String", o (al [n "LANGTAG", sq [k "^^", n "iri"]])]),
  P "133s" "BooleanLiteral" (al [k "true", k "false"]),
  P "17" "String" (al [n "STRING_LITERAL_QUOTE", n "STRING_LITERAL_SINGLE_QUOTE",
    n "STRING_LITERAL_LONG_SINGLE_QUOTE", n "STRING_LITERAL_LONG_QUOTE"]),
  P "135s" "iri" (al [n "IRIREF", n "PrefixedName"]),
  P "136s" "PrefixedName" (al [n "PNAME_LN", n "PNAME_NS"]),
  P "137s" "BlankNode" (al [n "BLANK_NODE_LABEL", n "ANON"]),
  Tm "18" "IRIREF" (sq [c1 '<', st (al [.ncls [hx 0x00 0x20, ch '<', ch '>', ch '"', ch '{', ch '}',
    ch '|', ch '^', ch '`', ch '\\'], n "UCHAR"]), c1 '>']),
  Tm "139s" "PNAME_NS" (sq [o (n "PN_PREFIX"), c1 ':']),
  Tm "140s" "PNAME_LN" (sq [n "PNAME_NS", n "PN_LOCAL"]),
  Tm "141s" "BLANK_NODE_LABEL" (sq [k "_:", al [n "PN_CHARS_U", digit],
    o (sq [st (al [n "PN_CHARS", c1 '.']), n "PN_CHARS"])]),
  Tm "144s" "LANGTAG" (sq [c1 '@', pl (cs [rg 'a' 'z', rg 'A' 'Z']),
    st (sq [c1 '-', pl (cs [rg 'a' 'z', rg 'A' 'Z', rg '0' '9'])])]),
  Tm "19" "INTEGER" (sq [o (cs [ch '+', ch '-']), pl digit]),
  Tm "20" "DECIMAL" (sq [o (cs [ch '+', ch '-']), st digit, c1 '.', pl digit]),
  Tm "21" "DOUBLE" (sq [o (cs [ch '+', ch '-']), al [sq [pl digit, c1 '.', st digit, n "EXPONENT"],
    sq [c1 '.', pl digit, n "EXPONENT"], sq [pl digit, n "EXPONENT"]]]),
  Tm "154s" "EXPONENT" (sq [cs [ch 'e', ch 'E'], o (cs [ch '+', ch '-']), pl digit]),
  Tm "22" "STRING_LITERAL_QUOTE" (sq [c1 '"', st (al [.ncls [hx 0x22 0x22, hx 0x5C 0x5C, hx 0xA 0xA,
    hx 0xD 0xD], n "ECHAR", n "UCHAR"]), c1 '"']),
  Tm "23" "STRING_LITERAL_SINGLE_QUOTE" (sq [c1 '\'', st (al [.ncls [hx 0x27 0x27, hx 0x5C 0x5C,
    hx 0xA 0xA, hx 0xD 0xD], n "ECHAR", n "UCHAR"]), c1 '\'']),
  Tm "24" "STRING_LITERAL_LONG_SINGLE_QUOTE" (sq [k "'''", st (sq [o (al [k "'", k "''"]),
    al [.ncls [ch '\'', ch '\\'], n "ECHAR", n "UCHAR"]]), k "'''"]),
  Tm "25" "STRING_LITERAL_LONG_QUOTE" (sq [k "\"\"\"", st (sq [o (al [k "\"", k "\"\""]),
    al [.ncls [ch '"', ch '\\'], n "ECHAR", n "UCHAR"]]), k "\"\"\""]),
  Tm "26" "UCHAR" (al [sq [k "\\u", n "HEX", n "HEX", n "HEX", n "HEX"],
    sq [k "\\U", n "HEX", n "HEX", n "HEX", n "HEX", n "HEX", n "HEX", n "HEX", n "HEX"]]),
  Tm "159s" "ECHAR" (sq [c1 '\\', cs [ch 't', ch 'b', ch 'n', ch 'r', ch 'f', ch '"', ch '\'', ch '\\']]),
  Tm "161s" "WS" (cs wsRanges),
  Tm "162s" "ANON" (sq [c1 '[', st (n "WS"), c1 ']']),
  Tm "163s" "PN_CHARS_BASE" (cs [rg 'A' 'Z', rg 'a' 'z', hx 0x00C0 0x00D6, hx 0x00D8 0x00F6,
    hx 0x00F8 0x02FF, hx 0x0370 0x037D, hx 0x037F 0x1FFF, hx 0x200C 0x200D, hx 0x2070 0x218F,
    hx 0x2C00 0x2FEF, hx 0x3001 0xD7FF, hx 0xF900 0xFDCF, hx 0xFDF0 0xFFFD, hx 0x10000 0xEFFFF]),
  Tm "164s" "PN_CHARS_U" (al [n "PN_CHARS_BASE", c1 '_']),
  Tm "166s" "PN_CHARS" (al [n "PN_CHARS_U", c1 '-', digit,
    cs [hx 0x00B7 0x00B7, hx 0x0300 0x036F, hx 0x203F 0x2040]]),
  Tm "167s" "PN_PREFIX" (sq [n "PN_CHARS_BASE", o (sq [st (al [n "PN_CHARS", c1 '.']), n "PN_CHARS"])]),
  Tm "168s" "PN_LOCAL" (sq [al [n "PN_CHARS_U", c1 ':', digit, n "PLX"],
    o (sq [st (al [n "PN_CHARS", c1 '.', c1 ':', n "PLX"]), al [n "PN_CHARS", c1 ':', n "PLX"]])]),
  Tm "169s" "PLX" (al [n "PERCENT", n "PN_LOCAL_ESC"]),
  Tm "170s" "PERCENT" (sq [c1 '%', n "HEX", n "HEX"]),
  Tm "171s" "HEX" (cs [rg '0' '9', rg 'A' 'F', rg 'a' 'f']),
  Tm "172s" "PN_LOCAL_ESC" (sq [c1 '\\', cs [ch '_', ch '~', ch '.', ch '-', ch '!', ch '$', ch '&',
    ch '\'', ch '(', ch ')', ch '*', ch '+', ch ',', ch ';', ch '=', ch '/', ch '?', ch '#', ch '@',
    ch '%']])]

/-- "A conforming LD Patch document is a Unicode string that conforms to the grammar defined in
    the Concrete Syntax section." -/
def grammar : Grammar := { prods := prods, start := "ldpatch", skip := cs wsRanges }

def ConformingDocument (s : String) : Prop := Conforms grammar s.toList

/-- The production labels printed in Section 6, in order; three labels occur twice
    (`[17]`, `[18]`, `[166s]`, Observation 16). -/
theorem labels :
    prods.map Production.num = ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12",
      "13", "14", "15", "16", "17", "143s", "166s", "4t", "18", "6t", "7t", "8t", "9t", "10t*",
      "11t", "12t*", "13t", "14t", "15t", "16t", "128s", "133s", "17", "135s", "136s", "137s",
      "18", "139s", "140s", "141s", "144s", "19", "20", "21", "154s", "22", "23", "24", "25",
      "26", "159s", "161s", "162s", "163s", "164s", "166s", "167s", "168s", "169s", "170s",
      "171s", "172s"] := by
  decide +kernel

/-- Section 3: "The IRI that identifies the LD Patch format". -/
def formatIRI : String := "http://www.w3.org/ns/formats/LD_Patch"

/-- Appendix B: media type, recommended extension, Macintosh file type. -/
def mediaType : String := "text/ldpatch"
def fileExtension : String := ".ldp"
def macFileType : String := "TEXT"

end Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Grammar
