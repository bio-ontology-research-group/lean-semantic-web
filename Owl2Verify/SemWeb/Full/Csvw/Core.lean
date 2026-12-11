/-!
  Owl2Verify.SemWeb.Full.Csvw.Core

  Shared ground for the Lean translation of the CSV on the Web Recommendations
  (W3C Recommendations, 17 December 2015):
  * character-list helpers (all structurally recursive, so that worked examples can be
    checked by `decide` / `rfl` in the kernel);
  * decimal numbers (`Dec`), used for JSON numbers and for cell values;
  * JSON values (`Json`, RFC 7159), defined locally;
  * RDF terms, triples and graphs (`Term`, `Triple`), defined locally;
  * the namespaces of the documents and the prefixes / terms of the CSVW JSON-LD context
    (`http://www.w3.org/ns/csvw.jsonld`, fetched 11 Dec 2026);
  * the explicit parameters (`Params`): everything the documents delegate to other
    specifications (RFC 3986 resolution and normalisation, RFC 6570 URI templates, ECMAScript
    regular expressions, BCP 47, HTTP retrieval, percent-encoding, UAX 35 number patterns),
    together with sample instances used only by the examples.

  No other module of the library is imported (other agents edit them concurrently).
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-! ## Character-list helpers -/

/-- UTF-8 decoding of a byte list (structural).  MODELLING NOTE: Lean's `String` is a UTF-8
    byte array and `String.toList` is defined by well-founded recursion over byte positions,
    which the kernel cannot evaluate on strings of a few hundred characters within memory;
    `chars` decodes the bytes directly and is used everywhere instead.  On valid UTF-8 (every
    `String`) it agrees with `String.toList` (checked on examples below, not proved). -/
def utf8Decode : List UInt8 → List Char
  | [] => []
  | b :: bs =>
    let n := b.toNat
    if n < 0x80 then Char.ofNat n :: utf8Decode bs
    else if n < 0xE0 then match bs with
      | c :: r => Char.ofNat ((n - 0xC0) * 64 + (c.toNat - 0x80)) :: utf8Decode r
      | [] => []
    else if n < 0xF0 then match bs with
      | c :: d :: r => Char.ofNat ((n - 0xE0) * 4096 + (c.toNat - 0x80) * 64 + (d.toNat - 0x80)) :: utf8Decode r
      | _ => []
    else match bs with
      | c :: d :: e :: r =>
        Char.ofNat ((n - 0xF0) * 262144 + (c.toNat - 0x80) * 4096 + (d.toNat - 0x80) * 64 + (e.toNat - 0x80)) :: utf8Decode r
      | _ => []

/-- The characters of a string (kernel-friendly `String.toList`). -/
def chars (s : String) : List Char := utf8Decode s.toByteArray.data.toList

/-- Number of characters. -/
def slen (s : String) : Nat := (chars s).length

example : chars "Chocó ‰" = ['C', 'h', 'o', 'c', 'ó', ' ', '‰'] := by decide +kernel
example : chars "a,b" = "a,b".toList := by decide +kernel


/-- Model 7.5 [9] `WS ::= [#x20#x09]`; for trimming we also treat CR and LF as whitespace
    (MODELLING NOTE: the documents say "whitespace" without defining it; we use the XML
    whitespace set #x20, #x9, #xD, #xA). -/
def isWs (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r' || c = '\n'

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- `p` is a prefix of `l`. -/
def startsWithL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a = b && startsWithL as bs

/-- Remove the prefix `p` from `l` if present. -/
def dropPrefixL : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then dropPrefixL as bs else none

def dropWhileWs : List Char → List Char
  | [] => []
  | c :: cs => if isWs c then dropWhileWs cs else c :: cs

def trimStartL (l : List Char) : List Char := dropWhileWs l
def trimEndL (l : List Char) : List Char := (dropWhileWs l.reverse).reverse
def trimL (l : List Char) : List Char := trimEndL (trimStartL l)

def trimS (s : String) : String := String.ofList (trimL (chars s))

/-- Split `l` at every occurrence of the non-empty separator `sep`, with fuel `l.length + 1`.
    An empty separator yields `[l]`. -/
def splitOnLAux (sep : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, acc, rest => [acc.reverse ++ rest]
  | fuel + 1, acc, rest =>
    match rest with
    | [] => [acc.reverse]
    | c :: cs =>
      match dropPrefixL sep rest with
      | some after => if sep.isEmpty then [acc.reverse ++ rest]
                      else acc.reverse :: splitOnLAux sep fuel [] after
      | none => splitOnLAux sep fuel (c :: acc) cs

def splitOnL (sep l : List Char) : List (List Char) := splitOnLAux sep (l.length + 1) [] l

def splitOnS (s sep : String) : List String :=
  (splitOnL (chars sep) (chars s)).map String.ofList

def joinL (sep : List Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinL sep xs

def joinS (sep : String) (xs : List String) : String :=
  String.ofList (joinL (chars sep) (xs.map chars))

/-- Count occurrences of `sep` (non-empty) in `l`. -/
def containsL (sep l : List Char) : Bool := (splitOnL sep l).length > 1

def containsS (s sub : String) : Bool := containsL (chars sub) (chars s)

def startsWithS (s p : String) : Bool := startsWithL (chars p) (chars s)

/-- Natural number from a list of decimal digits. -/
def digitsToNat (l : List Char) : Nat := l.foldl (fun n c => 10 * n + digitVal c) 0

/-- Decimal digits of a natural number (no leading zeros; `0` gives "0"). -/
def natDigitsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := Char.ofNat (n % 10 + 48) :: acc
    if n < 10 then acc' else natDigitsAux fuel (n / 10) acc'

def natToDigits (n : Nat) : List Char := natDigitsAux (n + 1) n []

def natToStr (n : Nat) : String := String.ofList (natToDigits n)

def intToStr (i : Int) : String :=
  match i with
  | .ofNat n => natToStr n
  | .negSucc n => "-" ++ natToStr (n + 1)

/-- Pad on the left with `0` to length `k`. -/
def padZero (k : Nat) (l : List Char) : List Char := List.replicate (k - l.length) '0' ++ l

def allL (p : Char → Bool) : List Char → Bool
  | [] => true
  | c :: cs => p c && allL p cs

/-- Lookup in an association list. -/
def lookupS {α : Type} (k : String) : List (String × α) → Option α
  | [] => none
  | (k', v) :: r => if k = k' then some v else lookupS k r

def eraseKey {α : Type} (k : String) : List (String × α) → List (String × α)
  | [] => []
  | (k', v) :: r => if k = k' then eraseKey k r else (k', v) :: eraseKey k r

/-- Set a key (replacing the first binding, or appending). -/
def setKey {α : Type} (k : String) (v : α) : List (String × α) → List (String × α)
  | [] => [(k, v)]
  | (k', v') :: r => if k = k' then (k, v) :: r else (k', v') :: setKey k v r

def dedupS : List String → List String
  | [] => []
  | x :: xs => let r := dedupS xs; if r.contains x then x :: r.erase x else x :: r

/-- Pair each element with its 1-based position. -/
def enum1 {α : Type} (l : List α) : List (Nat × α) := (List.range l.length).map (· + 1) |>.zip l

/-! ## Decimal numbers

A decimal number `m × 10^e`.  Used for JSON numbers (RFC 7159 numbers written in decimal
notation are exactly the finite decimals) and for numeric cell values. -/

structure Dec where
  mant : Int
  exp : Int
  deriving DecidableEq, Repr, Inhabited

def pow10 (n : Nat) : Nat := 10 ^ n

/-- Scale both to the smaller exponent and compare. -/
def Dec.cmp (a b : Dec) : Ordering :=
  let e := min a.exp b.exp
  let ma := a.mant * (pow10 (a.exp - e).toNat : Int)
  let mb := b.mant * (pow10 (b.exp - e).toNat : Int)
  compare ma mb

def Dec.lt (a b : Dec) : Bool := a.cmp b == .lt
def Dec.le (a b : Dec) : Bool := a.cmp b != .gt

/-- Remove trailing zeros of the mantissa (fuel: the number of digits). -/
def Dec.normAux : Nat → Int → Int → Dec
  | 0, m, e => ⟨m, e⟩
  | f + 1, m, e => if m ≠ 0 ∧ m % 10 = 0 then Dec.normAux f (m / 10) (e + 1) else ⟨m, e⟩

def Dec.norm (d : Dec) : Dec := Dec.normAux (natToDigits d.mant.natAbs).length d.mant d.exp

def Dec.isInt (d : Dec) : Bool := d.norm.exp ≥ 0

def Dec.ofInt (i : Int) : Dec := ⟨i, 0⟩

/-- Integer value when the number is integral. -/
def Dec.toInt? (d : Dec) : Option Int :=
  let n := d.norm
  if n.exp ≥ 0 then some (n.mant * (pow10 n.exp.toNat : Int)) else none

/-- XSD 1.1 canonical representation of an integer. -/
def intCanon (i : Int) : String := intToStr i

/-- XSD 1.1 canonical representation of a decimal (`decimalCanonicalMap`): integral values
    without a decimal point, other values with the minimal number of fractional digits. -/
def Dec.canonDecimal (d : Dec) : String :=
  let n := d.norm
  if n.exp ≥ 0 then intCanon (n.mant * (pow10 n.exp.toNat : Int))
  else
    let k := (-n.exp).toNat
    let ds := padZero (k + 1) (natToDigits n.mant.natAbs)
    let ip := ds.take (ds.length - k)
    let fp := ds.drop (ds.length - k)
    (if n.mant < 0 then "-" else "") ++ String.ofList ip ++ "." ++ String.ofList fp

/-- XSD 1.1 canonical representation of a (finite) double: one non-zero digit before the
    decimal point, at least one after, `E`, exponent (`0.0E0` for zero). -/
def Dec.canonDouble (d : Dec) : String :=
  let n := d.norm
  if n.mant = 0 then "0.0E0" else
  let ds := natToDigits n.mant.natAbs
  let e := n.exp + (ds.length : Int) - 1
  let first := ds.take 1
  let rest := ds.drop 1
  let rest := if rest.isEmpty then ['0'] else rest
  (if n.mant < 0 then "-" else "") ++ String.ofList first ++ "." ++ String.ofList rest ++ "E" ++ intToStr e

/-! ## JSON values (RFC 7159) -/

inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Dec)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr, Inhabited

mutual
/-- Structural equality on JSON values (object members compared in order). -/
def Json.beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr xs, .arr ys => Json.beqList xs ys
  | .obj xs, .obj ys => Json.beqObj xs ys
  | _, _ => false
def Json.beqList : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => Json.beq x y && Json.beqList xs ys
  | _, _ => false
def Json.beqObj : List (String × Json) → List (String × Json) → Bool
  | [], [] => true
  | (k, x) :: xs, (k', y) :: ys => k == k' && Json.beq x y && Json.beqObj xs ys
  | _, _ => false
end

instance : BEq Json := ⟨Json.beq⟩

def Json.get? (j : Json) (k : String) : Option Json :=
  match j with
  | .obj kvs => lookupS k kvs
  | _ => none

def Json.has (j : Json) (k : String) : Bool := (j.get? k).isSome

def Json.keys (j : Json) : List String :=
  match j with
  | .obj kvs => kvs.map Prod.fst
  | _ => []

def Json.str? : Json → Option String
  | .str s => some s
  | _ => none

def Json.members : Json → List (String × Json)
  | .obj kvs => kvs
  | _ => []

def Json.set (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs => .obj (setKey k v kvs)
  | _ => j

def Json.erase (j : Json) (k : String) : Json :=
  match j with
  | .obj kvs => .obj (eraseKey k kvs)
  | _ => j

def Json.isObj : Json → Bool
  | .obj _ => true
  | _ => false

def Json.isArr : Json → Bool
  | .arr _ => true
  | _ => false

def Json.int (i : Int) : Json := .num ⟨i, 0⟩

/-! ## RDF terms and graphs (RDF 1.1 Concepts), defined locally -/

inductive Term where
  | iri (s : String)
  | bnode (n : Nat)
  | lit (lex : String) (dt : String) (lang : Option String)
  deriving DecidableEq, Repr, Inhabited

structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr, Inhabited

abbrev Graph := List Triple

/-- Graph equality up to order and duplicates (no blank-node renaming). -/
def sameTriples (g h : Graph) : Bool := g.all (h.contains ·) && h.all (g.contains ·)

/-! ## Namespaces (Model §2, Metadata §2, csv2rdf §2) -/

def nsCsvw : String := "http://www.w3.org/ns/csvw#"
def nsRdf : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def nsRdfs : String := "http://www.w3.org/2000/01/rdf-schema#"
def nsXsd : String := "http://www.w3.org/2001/XMLSchema#"
def nsDc : String := "http://purl.org/dc/terms/"
def nsSchema : String := "http://schema.org/"

def rdfType : Term := .iri (nsRdf ++ "type")
def rdfFirst : Term := .iri (nsRdf ++ "first")
def rdfRest : Term := .iri (nsRdf ++ "rest")
def rdfNil : Term := .iri (nsRdf ++ "nil")
def xsdString : String := nsXsd ++ "string"
def rdfLangString : String := nsRdf ++ "langString"

/-- Metadata §5.8.1: "The prefixes that are recognized are those defined for [rdfa-core]
    within the RDFa 1.1 Initial Context and other prefixes defined within [csvw-context]".
    The 41 prefixes of `http://www.w3.org/ns/csvw.jsonld` (fetched 11 Dec 2026; saved as
    `src/csvw-context.jsonld`). -/
def csvwPrefixes : List (String × String) :=
  [("as", "https://www.w3.org/ns/activitystreams#"), ("cc", "http://creativecommons.org/ns#"),
   ("csvw", "http://www.w3.org/ns/csvw#"), ("ctag", "http://commontag.org/ns#"),
   ("dc", "http://purl.org/dc/terms/"), ("dc11", "http://purl.org/dc/elements/1.1/"),
   ("dcat", "http://www.w3.org/ns/dcat#"), ("dcterms", "http://purl.org/dc/terms/"),
   ("dctypes", "http://purl.org/dc/dcmitype/"), ("dqv", "http://www.w3.org/ns/dqv#"),
   ("duv", "https://www.w3.org/TR/vocab-duv#"), ("foaf", "http://xmlns.com/foaf/0.1/"),
   ("gr", "http://purl.org/goodrelations/v1#"), ("grddl", "http://www.w3.org/2003/g/data-view#"),
   ("ical", "http://www.w3.org/2002/12/cal/icaltzd#"), ("ldp", "http://www.w3.org/ns/ldp#"),
   ("ma", "http://www.w3.org/ns/ma-ont#"), ("oa", "http://www.w3.org/ns/oa#"),
   ("og", "http://ogp.me/ns#"), ("org", "http://www.w3.org/ns/org#"),
   ("owl", "http://www.w3.org/2002/07/owl#"), ("prov", "http://www.w3.org/ns/prov#"),
   ("qb", "http://purl.org/linked-data/cube#"), ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfa", "http://www.w3.org/ns/rdfa#"), ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("rev", "http://purl.org/stuff/rev#"), ("rif", "http://www.w3.org/2007/rif#"),
   ("rr", "http://www.w3.org/ns/r2rml#"), ("schema", "http://schema.org/"),
   ("sd", "http://www.w3.org/ns/sparql-service-description#"), ("sioc", "http://rdfs.org/sioc/ns#"),
   ("skos", "http://www.w3.org/2004/02/skos/core#"), ("skosxl", "http://www.w3.org/2008/05/skos-xl#"),
   ("v", "http://rdf.data-vocabulary.org/#"), ("vcard", "http://www.w3.org/2006/vcard/ns#"),
   ("void", "http://rdfs.org/ns/void#"), ("wdr", "http://www.w3.org/2007/05/powder#"),
   ("wrds", "http://www.w3.org/2007/05/powder-s#"), ("xhv", "http://www.w3.org/1999/xhtml/vocab#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#")]

/-- Non-prefix terms of the CSVW context that map to IRIs (classes, datatype aliases and the
    few renamed properties), from `src/csvw-context.jsonld`.  The CSVW vocabulary properties
    themselves map to `csvw:<name>` (see `termIri`). -/
def csvwTerms : List (String × String) :=
  [("xml", nsRdf ++ "XMLLiteral"), ("html", nsRdf ++ "HTML"), ("json", nsCsvw ++ "JSON"),
   ("any", nsXsd ++ "anyAtomicType"), ("binary", nsXsd ++ "base64Binary"),
   ("datetime", nsXsd ++ "dateTime"), ("number", nsXsd ++ "double"),
   ("describedby", "http://www.w3.org/2007/05/powder-s#describedby"),
   ("license", "http://www.w3.org/1999/xhtml/vocab#license"),
   ("role", "http://www.w3.org/1999/xhtml/vocab#role"),
   ("maximum", nsCsvw ++ "maxInclusive"), ("minimum", nsCsvw ++ "minInclusive"),
   ("Cell", nsCsvw ++ "Cell"), ("Column", nsCsvw ++ "Column"), ("Datatype", nsCsvw ++ "Datatype"),
   ("Dialect", nsCsvw ++ "Dialect"), ("Direction", nsCsvw ++ "Direction"),
   ("ForeignKey", nsCsvw ++ "ForeignKey"), ("NumericFormat", nsCsvw ++ "NumericFormat"),
   ("Row", nsCsvw ++ "Row"), ("Schema", nsCsvw ++ "Schema"), ("Table", nsCsvw ++ "Table"),
   ("TableGroup", nsCsvw ++ "TableGroup"), ("TableReference", nsCsvw ++ "TableReference"),
   ("Transformation", nsCsvw ++ "Transformation"), ("JSON", nsCsvw ++ "JSON"),
   ("uriTemplate", nsCsvw ++ "uriTemplate"), ("notes", nsCsvw ++ "note")]

/-- Split a string at the first `:`. -/
def splitColon (s : String) : Option (String × String) :=
  match splitOnL [':'] (chars s) with
  | p :: rest@(_ :: _) => some (String.ofList p, String.ofList (joinL [':'] rest))
  | _ => none

/-- Metadata §5.8.1 "Prefixed names can be expanded to provide a URI, by replacing the
    prefix and following colon with the URI that the prefix is associated with."  A string
    whose part before `:` is not a known prefix is left unchanged (it is then an absolute URL
    or not a URL at all). -/
def expandPrefixed (s : String) : String :=
  match splitColon s with
  | some (p, rest) =>
    if startsWithS rest "//" then s else
    match lookupS p csvwPrefixes with
    | some ns => ns ++ rest
    | none => s
  | none => s

/-- Expansion of a term of the CSVW context (csv2rdf §6 step 1: "replacing a term with the URI
    from the term definition in [csvw-context]"), else of a prefixed name. -/
def expandTerm (s : String) : String :=
  match lookupS s csvwTerms with
  | some u => u
  | none => if (splitColon s).isSome then expandPrefixed s else s

/-- An absolute URL in the sense used here: it has a scheme, i.e. a `:` preceded by a
    non-empty run of letters, digits, `+`, `-`, `.` starting with a letter.  (Simplified
    check of RFC 3986 §4.3.) -/
def isAbsoluteUrl (s : String) : Bool :=
  match splitColon s with
  | some (sch, _) =>
    match (chars sch) with
    | c :: cs => c.isAlpha && allL (fun d => d.isAlphanum || d = '+' || d = '-' || d = '.') cs
    | [] => false
  | none => false

/-! ## Explicit parameters (delegated specifications) -/

/-- A value given to a URI template variable (Metadata §5.1.3): null, a single canonical
    representation, or a list of them. -/
inductive TVal where
  | null
  | one (s : String)
  | many (xs : List String)
  deriving DecidableEq, Repr, Inhabited

/-- Everything the documents delegate to other specifications.  No property is assumed
    beyond what is stated in the field comments. -/
structure Params where
  /-- RFC 3986 §5 reference resolution: `resolve base ref`. -/
  resolve : String → String → String
  /-- Model §6.3: RFC 3986 syntax-based and scheme-based normalisation of a URL. -/
  normalizeUrl : String → String
  /-- RFC 6570 expansion of a template with the given variable bindings. -/
  expandTemplate : String → List (String × TVal) → String
  /-- ECMAScript regular expressions: `none` if the pattern is not a valid regular
      expression, otherwise whether the whole string matches. -/
  regexMatch : String → String → Option Bool
  /-- BCP 47 well-formedness of a language tag. -/
  isLangTag : String → Bool
  /-- HTTP retrieval of a JSON document (Model §5, Metadata §6 step 4); `none` if not found. -/
  fetchJson : String → Option Json
  /-- Percent-encoding as needed for RFC 3986 (Metadata §5.6 `titles`). -/
  percentEncode : String → String
  /-- URI decoding (Metadata §5.1.3 `_name`, csv2json §4.3). -/
  percentDecode : String → String
  /-- UAX 35 number format patterns (Model §6.4.2): given pattern, decimalChar and groupChar,
      `none` if the pattern is invalid or not recognised, otherwise a parser from strings to
      decimal values (`none` = does not match the pattern). -/
  numberPattern : String → String → String → Option (String → Option Dec)

/-! ### Sample instances (used only by the examples) -/

/-- Strip the fragment of a URL. -/
def stripFragment (s : String) : String :=
  match splitOnL ['#'] (chars s) with
  | p :: _ => String.ofList p
  | [] => s

/-- Scheme and authority (`http://host`) of an absolute URL with an authority. -/
def schemeAuthority (s : String) : String :=
  match splitOnL ['/'] (chars s) with
  | sch :: [] :: host :: _ => String.ofList (sch ++ ['/', '/'] ++ host)
  | _ => s

/-- Everything up to and including the last `/` of the path (query and fragment dropped). -/
def baseDir (s : String) : String :=
  let noq := (splitOnL ['?'] (chars (stripFragment s))).headD []
  let parts := splitOnL ['/'] noq
  String.ofList (joinL ['/'] (parts.take (parts.length - 1)) ++ ['/'])

/-- SAMPLE instance of RFC 3986 resolution: absolute references are kept; `//`, `/`, `?`,
    `#` and relative-path references are handled; dot segments are NOT removed.  Not a full
    implementation of RFC 3986 §5.2. -/
def resolveSimple (base ref : String) : String :=
  if isAbsoluteUrl ref then ref
  else if ref.isEmpty then stripFragment base
  else if startsWithS ref "//" then
    (match splitColon base with | some (sch, _) => sch ++ ":" ++ ref | none => ref)
  else if startsWithS ref "/" then schemeAuthority base ++ ref
  else if startsWithS ref "#" then stripFragment base ++ ref
  else if startsWithS ref "?" then String.ofList ((splitOnL ['?'] (chars (stripFragment base))).headD []) ++ ref
  else baseDir base ++ ref

/-- Upper-case hexadecimal digit. -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- UTF-8 bytes of a character. -/
def utf8Bytes (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

def pctByte (b : Nat) : List Char := ['%', hexDigit (b / 16), hexDigit (b % 16)]

/-- RFC 3986 §2.3 unreserved characters. -/
def isUnreserved (c : Char) : Bool := c.isAlphanum && c.toNat < 128 || c = '-' || c = '.' || c = '_' || c = '~'

/-- RFC 3986 §2.2 reserved characters. -/
def isReserved (c : Char) : Bool := (chars ":/?#[]@!$&'()*+,;=").contains c

/-- Percent-encode every character not allowed by `keep`. -/
def pctEncodeL (keep : Char → Bool) : List Char → List Char
  | [] => []
  | c :: cs => (if keep c then [c] else (utf8Bytes c).flatMap pctByte) ++ pctEncodeL keep cs

def pctEncodeUnreserved (s : String) : String := String.ofList (pctEncodeL isUnreserved (chars s))

def hexVal (c : Char) : Option Nat :=
  if isDigit c then some (digitVal c)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else none

/-- SAMPLE percent-decoding: ASCII escapes only (multi-byte escapes are left as is). -/
def pctDecodeL : List Char → List Char
  | '%' :: a :: b :: rest =>
    match hexVal a, hexVal b with
    | some x, some y => if x * 16 + y < 128 then Char.ofNat (x * 16 + y) :: pctDecodeL rest
                        else '%' :: a :: b :: pctDecodeL rest
    | _, _ => '%' :: pctDecodeL (a :: b :: rest)
  | c :: rest => c :: pctDecodeL rest
  | [] => []

/-- SAMPLE instance of RFC 6570 expansion, levels 1 to 3 without prefix/explode modifiers:
    operators none, `+`, `#`, `.`, `/`, `;`, `?`, `&`; list values are joined with `,`;
    an undefined (null) variable or empty list is skipped as in RFC 6570 §3.2.1. -/
def expandVarList (op : Char) (vars : List (List Char)) (env : List (String × TVal)) : List Char :=
  let allowR := op = '+' || op = '#'
  let enc : String → List Char := fun s =>
    if allowR then pctEncodeL (fun c => isUnreserved c || isReserved c) (chars s)
    else pctEncodeL isUnreserved (chars s)
  let first : List Char := if op = '+' || op = ' ' then [] else if op = '#' then ['#']
    else if op = '.' then ['.'] else if op = '/' then ['/'] else if op = ';' then [';']
    else if op = '?' then ['?'] else ['&']
  let sep : List Char := if op = '.' then ['.'] else if op = '/' then ['/']
    else if op = ';' then [';'] else if op = '?' || op = '&' then ['&'] else [',']
  let named := op = ';' || op = '?' || op = '&'
  let parts : List (List Char) := vars.filterMap fun v =>
    match lookupS (String.ofList v) env with
    | none | some .null => none
    | some (.one s) =>
      some (if named then v ++ (if s.isEmpty && op = ';' then [] else ['=']) ++ enc s else enc s)
    | some (.many []) => none
    | some (.many xs) =>
      let body := joinL [','] (xs.map enc)
      some (if named then v ++ ['='] ++ body else body)
  if parts.isEmpty then [] else first ++ joinL sep parts

def expandTemplateAux : Nat → List Char → List (String × TVal) → List Char
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | f + 1, '{' :: rest, env =>
    match splitOnL ['}'] rest with
    | inner :: after@(_ :: _) =>
      let afterL := joinL ['}'] after
      let (op, names) := match inner with
        | c :: cs => if (chars "+#./;?&").contains c then (c, cs) else (' ', inner)
        | [] => (' ', [])
      expandVarList op (splitOnL [','] names) env ++ expandTemplateAux f afterL env
    | _ => '{' :: expandTemplateAux f rest env
  | f + 1, c :: rest, env => c :: expandTemplateAux f rest env

def expandTemplateSimple (t : String) (env : List (String × TVal)) : String :=
  String.ofList (expandTemplateAux (slen t + 1) (chars t) env)

/-- SAMPLE language-tag check: non-empty alphanumeric subtags of length 1 to 8 separated by
    `-`, the first alphabetic (a simplification of the BCP 47 `Language-Tag` grammar). -/
def isLangTagSimple (s : String) : Bool :=
  let subtags := splitOnL ['-'] (chars s)
  match subtags with
  | first :: _ =>
    !first.isEmpty && allL Char.isAlpha first &&
    subtags.all (fun t => 1 ≤ t.length && t.length ≤ 8 && allL (fun c => c.isAlphanum && c.toNat < 128) t)
  | [] => false

/-- Sample parameters: simplified resolution, identity normalisation, the RFC 6570 subset,
    no regular expressions (every pattern is treated as unsupported), no network, and no UAX 35
    number patterns (every pattern is treated as not recognised). -/
def sampleParams : Params where
  resolve := resolveSimple
  normalizeUrl := id
  expandTemplate := expandTemplateSimple
  regexMatch := fun _ _ => none
  isLangTag := isLangTagSimple
  fetchJson := fun _ => none
  percentEncode := pctEncodeUnreserved
  percentDecode := fun s => String.ofList (pctDecodeL (chars s))
  numberPattern := fun _ _ _ => none

/-! ### Checks of the helpers -/

example : splitOnS "a,b,,c" "," = ["a", "b", "", "c"] := by decide +kernel
example : trimS "  x y \t" = "x y" := by decide +kernel
example : expandPrefixed "dc:title" = "http://purl.org/dc/terms/title" := by decide +kernel
example : expandPrefixed "http://example.org/x" = "http://example.org/x" := by decide +kernel
example : resolveSimple "http://example.org/tree-ops.csv" "#gid-1" = "http://example.org/tree-ops.csv#gid-1" := by decide +kernel
example : resolveSimple "http://example.org/south-west/devon.csv" "csvm.json" = "http://example.org/south-west/csvm.json" := by decide +kernel
example : resolveSimple "http://example.org/south-west/devon.csv" "/csvm?file=x" = "http://example.org/csvm?file=x" := by decide +kernel
example : (Dec.mk 25 (-1)).canonDecimal = "2.5" := by decide +kernel
example : (Dec.mk 50 (-1)).canonDecimal = "5" := by decide +kernel
example : (Dec.mk 1 6).canonDouble = "1.0E6" := by decide +kernel
example : (Dec.mk (-25) (-2)).canonDouble = "-2.5E-1" := by decide +kernel
/-- Metadata §5.1.3 Example 9: "http://example.org/tree/ADDISON%20AV/1". -/
example : expandTemplateSimple "http://example.org/tree/{on_street}/{GID}"
    [("on_street", .one "ADDISON AV"), ("GID", .one "1")] = "http://example.org/tree/ADDISON%20AV/1" := by decide +kernel
/-- Metadata §5.1.3: "if on_street were null and GID were 3 ... http://example.org/tree//3". -/
example : expandTemplateSimple "http://example.org/tree/{on_street}/{GID}"
    [("on_street", .null), ("GID", .one "3")] = "http://example.org/tree//3" := by decide +kernel
/-- Metadata §5.1.3: list value "https://duckduckgo.com/?q=table,data,conversion". -/
example : expandTemplateSimple "https://duckduckgo.com/?q={keywords}"
    [("keywords", .many ["table", "data", "conversion"])] = "https://duckduckgo.com/?q=table,data,conversion" := by decide +kernel
/-- Metadata §5.1.3: empty sequence "https://duckduckgo.com/?q=". -/
example : expandTemplateSimple "https://duckduckgo.com/?q={keywords}"
    [("keywords", .many [])] = "https://duckduckgo.com/?q=" := by decide +kernel
/-- Model §5.3 Example 5: `{+url}.json` and `/csvm?file={url}.json`. -/
example : expandTemplateSimple "{+url}.json" [("url", .one "http://example.org/south-west/devon.csv")]
    = "http://example.org/south-west/devon.csv.json" := by decide +kernel

end Owl2Verify.SemWeb.Full.Csvw
