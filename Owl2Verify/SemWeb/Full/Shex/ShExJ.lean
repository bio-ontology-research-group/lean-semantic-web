import Owl2Verify.SemWeb.Full.Shex.ShExC

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExJ

  Shape Expressions Language 2.1, Sec. 4 and Appendix A: ShExJ as JSON text.

  The abstract syntax of `Syntax.lean` is the tree the grammar of Appendix A describes; this
  file adds the other half of "A ShExJ document is a JSON-LD document which uses a proscribed
  structure": a JSON value type and an RFC 8259 JSON parser (`parseJson`), a decoder from
  JSON to the abstract syntax that enforces the grammar of Appendix A member by member
  (`decodeSchema`), and an encoder with a JSON printer (`encodeSchema`, `Json.render`), so
  that a schema survives the round trip text -> JSON -> schema -> JSON -> text.

  Modelling notes
  * JSON-LD processing is not modelled (Sec. 4 "interpreting JSON as JSON-LD"): the optional
    `@context` member is accepted only with the value `http://www.w3.org/ns/shex.jsonld`
    and is otherwise ignored, as "In the absence of a top-level @context, ShEx Processors
    MUST act as if a @context property is present with the value ...".
  * The decoder is strict: a member that Appendix A does not list for an object, a repeated
    member name, a wrong `type`, an empty array where the grammar writes `[X+]`, or a
    value of the wrong JSON kind all make the document invalid (`none`).
  * Numbers keep their lexical form; `INTEGER` members must be JSON integers, a
    numericLiteral is an INTEGER, DECIMAL or DOUBLE by the shape of its lexical form.
  * All recursions are structural on the JSON size or on fuel.
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExJ

open Terminal

/-! ## JSON values -/

/-- RFC 8259 values.  Numbers keep their lexical form. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (lex : String)
  | str (s : String)
  | arr (xs : List Json)
  | obj (ms : List (String × Json))

mutual
/-- The number of nodes of a JSON value. -/
def Json.size : Json → Nat
  | .arr xs => 1 + Json.sizeL xs
  | .obj ms => 1 + Json.sizeM ms
  | _ => 1
def Json.sizeL : List Json → Nat
  | [] => 0
  | x :: xs => Json.size x + Json.sizeL xs
def Json.sizeM : List (String × Json) → Nat
  | [] => 0
  | (_, v) :: ms => 1 + Json.size v + Json.sizeM ms
end

/-! ## Printing JSON -/

/-- RFC 8259 Sec. 7 string escaping. -/
def escapeChar (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c.toNat < 0x20 then
    let h := c.toNat
    let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    "\\u00" ++ String.singleton (d (h / 16)) ++ String.singleton (d (h % 16))
  else String.singleton c

def quote (s : String) : String := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

mutual
/-- Compact JSON text. -/
def Json.render : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num s => s
  | .str s => quote s
  | .arr xs => "[" ++ Json.renderL xs ++ "]"
  | .obj ms => "{" ++ Json.renderM ms ++ "}"
def Json.renderL : List Json → String
  | [] => ""
  | [x] => Json.render x
  | x :: xs => Json.render x ++ "," ++ Json.renderL xs
def Json.renderM : List (String × Json) → String
  | [] => ""
  | [(k, v)] => quote k ++ ":" ++ Json.render v
  | (k, v) :: ms => quote k ++ ":" ++ Json.render v ++ "," ++ Json.renderM ms
end

/-! ## Parsing JSON (RFC 8259) -/

abbrev Cs := List Char

def jsonWs (cs : Cs) : Cs := cs.dropWhile (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')

/-- The four hexadecimal digits of a `\uXXXX` escape. -/
def hex4 : Cs → Option (Nat × Cs)
  | a :: b :: c :: d :: r => do
    let h1 ← ShExC.hexVal a
    let h2 ← ShExC.hexVal b
    let h3 ← ShExC.hexVal c
    let h4 ← ShExC.hexVal d
    some (((h1 * 16 + h2) * 16 + h3) * 16 + h4, r)
  | _ => none

/-- RFC 8259 Sec. 7: the body of a string after its opening quote.  `\uXXXX` escapes of a
    surrogate pair combine into one code point; an unpaired surrogate is rejected. -/
def scanJsonString : Nat → Cs → Option (Cs × Cs)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, '"' :: r => some ([], r)
  | f + 1, '\\' :: e :: r =>
    let simple (ch : Char) : Option (Cs × Cs) := do
      let (a, b) ← scanJsonString f r
      some (ch :: a, b)
    if e == '"' then simple '"'
    else if e == '\\' then simple '\\'
    else if e == '/' then simple '/'
    else if e == 'b' then simple (Char.ofNat 8)
    else if e == 'f' then simple (Char.ofNat 12)
    else if e == 'n' then simple '\n'
    else if e == 'r' then simple '\r'
    else if e == 't' then simple '\t'
    else if e == 'u' then do
      let (hi, r1) ← hex4 r
      if hi < 0xD800 || 0xDFFF < hi then do
        let (a, b) ← scanJsonString f r1
        some (Char.ofNat hi :: a, b)
      else if hi < 0xDC00 then
        match r1 with
        | '\\' :: 'u' :: r2 => do
          let (lo, r3) ← hex4 r2
          if 0xDC00 ≤ lo && lo ≤ 0xDFFF then do
            let (a, b) ← scanJsonString f r3
            some (Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)) :: a, b)
          else none
        | _ => none
      else none
    else none
  | _ + 1, ['\\'] => none
  | f + 1, c :: r =>
    if c.toNat < 0x20 then none
    else do
      let (a, b) ← scanJsonString f r
      some (c :: a, b)

/-- RFC 8259 Sec. 6: `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?`. -/
def scanJsonNumber (cs : Cs) : Option (Cs × Cs) :=
  let (sgn, r) :=
    match cs with
    | '-' :: r' => (['-'], r')
    | _ => ([], cs)
  let intPart : Option (Cs × Cs) :=
    match r with
    | '0' :: r' => some (['0'], r')
    | c :: _ =>
      if c.isDigit then
        let ds := r.takeWhile Char.isDigit
        some (ds, r.drop ds.length)
      else none
    | [] => none
  match intPart with
  | none => none
  | some (ip, r1) =>
    let (fp, r2) : Cs × Cs :=
      match r1 with
      | '.' :: r' =>
        let ds := r'.takeWhile Char.isDigit
        if ds.isEmpty then (['!'], r1) else ('.' :: ds, r'.drop ds.length)
      | _ => ([], r1)
    if fp == ['!'] then none
    else
      match r2 with
      | e :: r' =>
        if e == 'e' || e == 'E' then
          let (sg, r'') : Cs × Cs :=
            match r' with
            | '+' :: t => (['+'], t)
            | '-' :: t => (['-'], t)
            | _ => ([], r')
          let ds := r''.takeWhile Char.isDigit
          if ds.isEmpty then none else some (sgn ++ ip ++ fp ++ e :: sg ++ ds, r''.drop ds.length)
        else some (sgn ++ ip ++ fp, r2)
      | [] => some (sgn ++ ip ++ fp, [])

mutual
/-- RFC 8259 Sec. 2: a value (the fuel is the input length). -/
def jsonValue : Nat → Cs → Option (Json × Cs)
  | 0, _ => none
  | f + 1, cs =>
    match jsonWs cs with
    | '{' :: r =>
      match jsonWs r with
      | '}' :: r' => some (.obj [], r')
      | r1 => jsonMembers f [] r1
    | '[' :: r =>
      match jsonWs r with
      | ']' :: r' => some (.arr [], r')
      | r1 => jsonElems f [] r1
    | '"' :: r => do
      let (a, b) ← scanJsonString (r.length + 1) r
      some (.str (String.ofList a), b)
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
    | r1 => do
      let (n, b) ← scanJsonNumber r1
      some (.num (String.ofList n), b)
/-- The elements of an array, after `[` (or `,`), in reverse. -/
def jsonElems : Nat → List Json → Cs → Option (Json × Cs)
  | 0, _, _ => none
  | f + 1, acc, cs => do
    let (v, r) ← jsonValue f cs
    match jsonWs r with
    | ',' :: r' => jsonElems f (v :: acc) r'
    | ']' :: r' => some (.arr (v :: acc).reverse, r')
    | _ => none
/-- The members of an object, after `{` (or `,`), in reverse. -/
def jsonMembers : Nat → List (String × Json) → Cs → Option (Json × Cs)
  | 0, _, _ => none
  | f + 1, acc, cs =>
    match jsonWs cs with
    | '"' :: r => do
      let (k, r1) ← scanJsonString (r.length + 1) r
      match jsonWs r1 with
      | ':' :: r2 => do
        let (v, r3) ← jsonValue f r2
        match jsonWs r3 with
        | ',' :: r' => jsonMembers f ((String.ofList k, v) :: acc) r'
        | '}' :: r' => some (.obj ((String.ofList k, v) :: acc).reverse, r')
        | _ => none
      | _ => none
    | _ => none
end

/-- Sec. 4 / RFC 8259: parse a JSON text (one value, surrounded by white space). -/
def parseJson (s : String) : Option Json :=
  let cs := s.toList
  match jsonValue (cs.length + 1) cs with
  | some (v, r) => if (jsonWs r).isEmpty then some v else none
  | none => none

/-! ## Decoding: JSON to the ShExJ abstract syntax (Appendix A) -/

def getM (ms : List (String × Json)) (k : String) : Option Json :=
  (ms.find? (fun p => p.1 == k)).map (·.2)

/-- All member names belong to the allowed list and no name occurs twice. -/
def keysOk (ms : List (String × Json)) (allowed : List String) : Bool :=
  ms.all (fun p => allowed.contains p.1) && (dedupL (ms.map (·.1))).length == ms.length

def typeOf (ms : List (String × Json)) : Option String :=
  match getM ms "type" with
  | some (.str t) => some t
  | _ => none

/-- "shapeExprLabel = IRIREF | BNODE": a string starting with `_:` is a blank node label. -/
def decLabel : Json → Option Label
  | .str s =>
    match s.toList with
    | '_' :: ':' :: r => some (Label.bnode (String.ofList r))
    | _ => some (Label.iri s)
  | _ => none

def decStr : Json → Option String
  | .str s => some s
  | _ => none

def decBool : Json → Option Bool
  | .bool b => some b
  | _ => none

/-- "INTEGER": a JSON integer. -/
def decInt : Json → Option Int
  | .num s =>
    match s.toList with
    | '-' :: r => if Terminal.digits1 r then some (-(ShExC.natOfDigits r : Int)) else none
    | r => if Terminal.digits1 r then some (ShExC.natOfDigits r : Int) else none
  | _ => none

/-- "numericLiteral = INTEGER | DECIMAL | DOUBLE", told apart by the shape of the number. -/
def decNumeric : Json → Option NumericLiteral
  | .num s =>
    if s.toList.contains 'e' || s.toList.contains 'E' then some (.double s)
    else if s.toList.contains '.' then some (.decimal s)
    else (fun i => NumericLiteral.integer i) <$> decInt (.num s)
  | _ => none

/-- `[X+]`: a nonempty array of decodable values. -/
def decList1 {α : Type} (f : Json → Option α) : Json → Option (List α)
  | .arr xs => if xs.isEmpty then none else xs.mapM f
  | _ => none

/-- `[X]`: a possibly empty array. -/
def decList0 {α : Type} (f : Json → Option α) : Json → Option (List α)
  | .arr xs => xs.mapM f
  | _ => none

/-- Optional member, absent allowed. -/
def optM {α : Type} (ms : List (String × Json)) (k : String) (f : Json → Option α) :
    Option (Option α) :=
  match getM ms k with
  | none => some none
  | some j => (f j).map some

/-- "ObjectLiteral { value:STRING language:STRING? type:STRING? }" and "objectValue =
    IRIREF | ObjectLiteral". -/
def decObjectValue : Json → Option ObjectValue
  | .str s => some (.iri s)
  | .obj ms =>
    if keysOk ms ["value", "language", "type"] then do
      let v ← getM ms "value" >>= decStr
      let l ← optM ms "language" decStr
      let t ← optM ms "type" decStr
      some (.literal { value := v, language := l, type := t })
    else none
  | _ => none

/-- "SemAct { name:IRIREF code:STRING? }". -/
def decSemAct : Json → Option SemAct
  | .obj ms =>
    if keysOk ms ["type", "name", "code"] && typeOf ms == some "SemAct" then do
      let n ← getM ms "name" >>= decStr
      let c ← optM ms "code" decStr
      some { name := n, code := c }
    else none
  | _ => none

/-- "Annotation { predicate:IRI object:objectValue }". -/
def decAnnotation : Json → Option Annotation
  | .obj ms =>
    if keysOk ms ["type", "predicate", "object"] && typeOf ms == some "Annotation" then do
      let p ← getM ms "predicate" >>= decStr
      let o ← getM ms "object" >>= decObjectValue
      some { predicate := p, object := o }
    else none
  | _ => none

/-- "stem:(IRIREF | Wildcard)". -/
def decStemOrWildcard : Json → Option StemOrWildcard
  | .str s => some (.stem s)
  | .obj ms =>
    if keysOk ms ["type"] && typeOf ms == some "Wildcard" then some .wildcard else none
  | _ => none

/-- "exclusions:[IRIREF|IriStem +]" (and the literal and language analogues): a plain
    string or a stem object of the given type. -/
def decExclusion (stemType : String) : Json → Option Exclusion
  | .str s => some (.value s)
  | .obj ms =>
    if keysOk ms ["type", "stem"] && typeOf ms == some stemType then do
      let s ← getM ms "stem" >>= decStr
      some (.stem s)
    else none
  | _ => none

/-- "valueSetValue = objectValue | IriStem | IriStemRange | LiteralStem | LiteralStemRange |
    Language | LanguageStem | LanguageStemRange". -/
def decValueSetValue : Json → Option ValueSetValue
  | .str s => some (.objectValue (.iri s))
  | .obj ms =>
    match typeOf ms with
    | none => decObjectValue (.obj ms) >>= fun v => some (.objectValue v)
    | some t =>
      if t == "IriStem" && keysOk ms ["type", "stem"] then
        (getM ms "stem" >>= decStr).map .iriStem
      else if t == "LiteralStem" && keysOk ms ["type", "stem"] then
        (getM ms "stem" >>= decStr).map .literalStem
      else if t == "LanguageStem" && keysOk ms ["type", "stem"] then
        (getM ms "stem" >>= decStr).map .languageStem
      else if t == "Language" && keysOk ms ["type", "languageTag"] then
        (getM ms "languageTag" >>= decStr).map .language
      else if t == "IriStemRange" && keysOk ms ["type", "stem", "exclusions"] then do
        let s ← getM ms "stem" >>= decStemOrWildcard
        let ex ← getM ms "exclusions" >>= decList1 (decExclusion "IriStem")
        some (.iriStemRange s ex)
      else if t == "LiteralStemRange" && keysOk ms ["type", "stem", "exclusions"] then do
        let s ← getM ms "stem" >>= decStemOrWildcard
        let ex ← getM ms "exclusions" >>= decList1 (decExclusion "LiteralStem")
        some (.literalStemRange s ex)
      else if t == "LanguageStemRange" && keysOk ms ["type", "stem", "exclusions"] then do
        let s ← getM ms "stem" >>= decStemOrWildcard
        let ex ← getM ms "exclusions" >>= decList1 (decExclusion "LanguageStem")
        some (.languageStemRange s ex)
      else
        -- "type" is the datatype member of an ObjectLiteral
        decObjectValue (.obj ms) >>= fun v => some (.objectValue v)
  | _ => none

def decNodeKind : Json → Option NodeKind
  | .str "iri" => some .iri
  | .str "bnode" => some .bnode
  | .str "nonliteral" => some .nonliteral
  | .str "literal" => some .literal
  | _ => none

/-- The facet members of a NodeConstraint, in the order of the grammar. -/
def facetKeys : List String :=
  ["length", "minlength", "maxlength", "pattern", "flags", "mininclusive", "minexclusive",
   "maxinclusive", "maxexclusive", "totaldigits", "fractiondigits"]

/-- The `xsFacet*` of a NodeConstraint: `pattern` and `flags` form one facet; `flags`
    without `pattern` is invalid. -/
def decFacets (ms : List (String × Json)) : Option (List XsFacet) := do
  let len ← optM ms "length" decInt
  let minl ← optM ms "minlength" decInt
  let maxl ← optM ms "maxlength" decInt
  let pat ← optM ms "pattern" decStr
  let fl ← optM ms "flags" decStr
  let mini ← optM ms "mininclusive" decNumeric
  let mine ← optM ms "minexclusive" decNumeric
  let maxi ← optM ms "maxinclusive" decNumeric
  let maxe ← optM ms "maxexclusive" decNumeric
  let td ← optM ms "totaldigits" decInt
  let fd ← optM ms "fractiondigits" decInt
  if fl.isSome && pat.isNone then none
  else
    some ((len.map XsFacet.length).toList ++ (minl.map XsFacet.minlength).toList ++
      (maxl.map XsFacet.maxlength).toList ++ (pat.map (fun p => XsFacet.pattern p fl)).toList ++
      (mini.map XsFacet.mininclusive).toList ++ (mine.map XsFacet.minexclusive).toList ++
      (maxi.map XsFacet.maxinclusive).toList ++ (maxe.map XsFacet.maxexclusive).toList ++
      (td.map XsFacet.totaldigits).toList ++ (fd.map XsFacet.fractiondigits).toList)

/-- "NodeConstraint { id:shapeExprLabel? nodeKind:(...)? datatype:IRIREF? xsFacet*
    values:[valueSetValue]? }". -/
def decNodeConstraint (ms : List (String × Json)) : Option NodeConstraint :=
  if keysOk ms (["type", "id", "nodeKind", "datatype", "values"] ++ facetKeys) then do
    let id ← optM ms "id" decLabel
    let nk ← optM ms "nodeKind" decNodeKind
    let dt ← optM ms "datatype" decStr
    let fs ← decFacets ms
    let vs ← optM ms "values" (decList0 decValueSetValue)
    some { id := id, nodeKind := nk, datatype := dt, xsFacets := fs, values := vs }
  else none

/-- A `[X+]?` member as a list (absent = empty). -/
def listM {α : Type} (ms : List (String × Json)) (k : String) (f : Json → Option α) :
    Option (List α) :=
  match getM ms k with
  | none => some []
  | some j => decList1 f j

mutual
/-- "shapeExpr = ShapeOr | ShapeAnd | ShapeNot | NodeConstraint | Shape | ShapeExternal |
    shapeExprRef"; the fuel is twice the JSON size. -/
def decShapeExpr : Nat → Json → Option ShapeExpr
  | 0, _ => none
  | _ + 1, .str s => (fun l => ShapeExpr.ref l) <$> decLabel (.str s)
  | n + 1, .obj ms =>
    match typeOf ms with
    | some "ShapeOr" =>
      if keysOk ms ["type", "id", "shapeExprs"] then do
        let id ← optM ms "id" decLabel
        let xs ← getM ms "shapeExprs" >>= decList1 (decShapeExpr n)
        if xs.length < 2 then none else some (.shapeOr id xs)
      else none
    | some "ShapeAnd" =>
      if keysOk ms ["type", "id", "shapeExprs"] then do
        let id ← optM ms "id" decLabel
        let xs ← getM ms "shapeExprs" >>= decList1 (decShapeExpr n)
        if xs.length < 2 then none else some (.shapeAnd id xs)
      else none
    | some "ShapeNot" =>
      if keysOk ms ["type", "id", "shapeExpr"] then do
        let id ← optM ms "id" decLabel
        let x ← getM ms "shapeExpr" >>= decShapeExpr n
        some (.shapeNot id x)
      else none
    | some "NodeConstraint" => (fun nc => ShapeExpr.nodeConstraint nc) <$> decNodeConstraint ms
    | some "Shape" => (fun s => ShapeExpr.shape s) <$> decShape n ms
    | some "ShapeExternal" =>
      if keysOk ms ["type", "id"] then do
        let id ← optM ms "id" decLabel
        some (.shapeExternal id)
      else none
    | _ => none
  | _, _ => none

/-- "Shape { id:shapeExprLabel? closed:BOOL? extra:[IRIREF]? expression:tripleExpr?
    semActs:[SemAct+]? annotations:[Annotation+]? }". -/
def decShape : Nat → List (String × Json) → Option Shape
  | 0, _ => none
  | n + 1, ms =>
    if keysOk ms ["type", "id", "closed", "extra", "expression", "semActs", "annotations"] then do
      let id ← optM ms "id" decLabel
      let cl ← optM ms "closed" decBool
      let ex ← match getM ms "extra" with
        | none => some []
        | some j => decList0 decStr j
      let e ← optM ms "expression" (decTripleExpr n)
      let sa ← listM ms "semActs" decSemAct
      let an ← listM ms "annotations" decAnnotation
      some (.mk id cl ex e sa an)
    else none

/-- "tripleExpr = EachOf | OneOf | TripleConstraint | tripleExprRef". -/
def decTripleExpr : Nat → Json → Option TripleExpr
  | 0, _ => none
  | _ + 1, .str s => (fun l => TripleExpr.ref l) <$> decLabel (.str s)
  | n + 1, .obj ms =>
    match typeOf ms with
    | some "EachOf" =>
      if keysOk ms ["type", "id", "expressions", "min", "max", "semActs", "annotations"] then do
        let id ← optM ms "id" decLabel
        let xs ← getM ms "expressions" >>= decList1 (decTripleExpr n)
        let mi ← optM ms "min" decInt
        let ma ← optM ms "max" decInt
        let sa ← listM ms "semActs" decSemAct
        let an ← listM ms "annotations" decAnnotation
        if xs.length < 2 then none else some (.eachOf id xs mi ma sa an)
      else none
    | some "OneOf" =>
      if keysOk ms ["type", "id", "expressions", "min", "max", "semActs", "annotations"] then do
        let id ← optM ms "id" decLabel
        let xs ← getM ms "expressions" >>= decList1 (decTripleExpr n)
        let mi ← optM ms "min" decInt
        let ma ← optM ms "max" decInt
        let sa ← listM ms "semActs" decSemAct
        let an ← listM ms "annotations" decAnnotation
        if xs.length < 2 then none else some (.oneOf id xs mi ma sa an)
      else none
    | some "TripleConstraint" =>
      if keysOk ms ["type", "id", "inverse", "predicate", "valueExpr", "min", "max", "semActs",
          "annotations"] then do
        let id ← optM ms "id" decLabel
        let inv ← optM ms "inverse" decBool
        let p ← getM ms "predicate" >>= decStr
        let ve ← optM ms "valueExpr" (decShapeExpr n)
        let mi ← optM ms "min" decInt
        let ma ← optM ms "max" decInt
        let sa ← listM ms "semActs" decSemAct
        let an ← listM ms "annotations" decAnnotation
        some (.tripleConstraint id inv p ve mi ma sa an)
      else none
    | _ => none
  | _, _ => none
end

/-- The `@context` of Appendix A. -/
def shexContext : String := "http://www.w3.org/ns/shex.jsonld"

/-- Appendix A: "Schema { "@context": ... startActs:[SemAct+]? start:shapeExpr?
    imports:[IRIREF]? shapes:[shapeExpr+]? }": decode a JSON value as a ShExJ schema. -/
def decodeSchema (j : Json) : Option Schema :=
  match j with
  | .obj ms =>
    if keysOk ms ["@context", "type", "startActs", "start", "imports", "shapes"]
        && typeOf ms == some "Schema" then do
      let ctx ← optM ms "@context" decStr
      if ctx.any (· != shexContext) then none
      else do
        let fuel := 2 * j.size + 2
        let sa ← listM ms "startActs" decSemAct
        let st ← optM ms "start" (decShapeExpr fuel)
        let im ← match getM ms "imports" with
          | none => some []
          | some i => decList0 decStr i
        let sh ← listM ms "shapes" (decShapeExpr fuel)
        some { startActs := sa, start := st, imports := im, shapes := sh }
    else none
  | _ => none

/-- Sec. 4: a ShExJ document (text) as a schema. -/
def parseShExJ (s : String) : Option Schema := parseJson s >>= decodeSchema

/-! ## Encoding: the abstract syntax as ShExJ -/

def encLabel : Label → Json
  | .iri s => .str s
  | .bnode b => .str ("_:" ++ b)

def withType (t : String) (ms : List (String × Json)) : Json := .obj (("type", .str t) :: ms)

def idM : Option Label → List (String × Json)
  | none => []
  | some l => [("id", encLabel l)]

def encObjectValue : ObjectValue → Json
  | .iri i => .str i
  | .literal l =>
    .obj ([("value", .str l.value)] ++ (match l.language with | some t => [("language", .str t)] | none => []) ++
      (match l.type with | some t => [("type", .str t)] | none => []))

def encSemAct (a : SemAct) : Json :=
  withType "SemAct" ([("name", .str a.name)] ++ (match a.code with | some c => [("code", .str c)] | none => []))

def encAnnotation (a : Annotation) : Json :=
  withType "Annotation" [("predicate", .str a.predicate), ("object", encObjectValue a.object)]

def encNumeric : NumericLiteral → Json
  | .integer i => .num (toString i)
  | .decimal s => .num s
  | .double s => .num s

def encStem : StemOrWildcard → Json
  | .stem s => .str s
  | .wildcard => withType "Wildcard" []

def encExclusion (stemType : String) : Exclusion → Json
  | .value s => .str s
  | .stem s => withType stemType [("stem", .str s)]

def encValueSetValue : ValueSetValue → Json
  | .objectValue v => encObjectValue v
  | .iriStem s => withType "IriStem" [("stem", .str s)]
  | .iriStemRange s ex =>
    withType "IriStemRange" [("stem", encStem s), ("exclusions", .arr (ex.map (encExclusion "IriStem")))]
  | .literalStem s => withType "LiteralStem" [("stem", .str s)]
  | .literalStemRange s ex =>
    withType "LiteralStemRange"
      [("stem", encStem s), ("exclusions", .arr (ex.map (encExclusion "LiteralStem")))]
  | .language t => withType "Language" [("languageTag", .str t)]
  | .languageStem s => withType "LanguageStem" [("stem", .str s)]
  | .languageStemRange s ex =>
    -- Sec. 6 [55]: `'@' '~'` with no languageExclusion is printed by the document as
    -- `LanguageStemRange { stem: "" }`, without an `exclusions` member (Observation 43).
    if ex.isEmpty then withType "LanguageStemRange" [("stem", encStem s)]
    else withType "LanguageStemRange"
      [("stem", encStem s), ("exclusions", .arr (ex.map (encExclusion "LanguageStem")))]

def encNodeKind : NodeKind → Json
  | .iri => .str "iri"
  | .bnode => .str "bnode"
  | .nonliteral => .str "nonliteral"
  | .literal => .str "literal"

def encFacet : XsFacet → List (String × Json)
  | .length v => [("length", .num (toString v))]
  | .minlength v => [("minlength", .num (toString v))]
  | .maxlength v => [("maxlength", .num (toString v))]
  | .pattern p fl => ("pattern", .str p) :: (match fl with | some f => [("flags", .str f)] | none => [])
  | .mininclusive v => [("mininclusive", encNumeric v)]
  | .minexclusive v => [("minexclusive", encNumeric v)]
  | .maxinclusive v => [("maxinclusive", encNumeric v)]
  | .maxexclusive v => [("maxexclusive", encNumeric v)]
  | .totaldigits v => [("totaldigits", .num (toString v))]
  | .fractiondigits v => [("fractiondigits", .num (toString v))]

def encNodeConstraint (nc : NodeConstraint) : Json :=
  withType "NodeConstraint"
    (idM nc.id ++ (match nc.nodeKind with | some k => [("nodeKind", encNodeKind k)] | none => []) ++
     (match nc.datatype with | some d => [("datatype", .str d)] | none => []) ++
     (nc.xsFacets.map encFacet).flatten ++
     (match nc.values with | some vs => [("values", .arr (vs.map encValueSetValue))] | none => []))

def listJ {α : Type} (k : String) (f : α → Json) : List α → List (String × Json)
  | [] => []
  | xs => [(k, .arr (xs.map f))]

def intJ (k : String) : Option Int → List (String × Json)
  | some i => [(k, .num (toString i))]
  | none => []

mutual
def encShapeExpr : ShapeExpr → Json
  | .shapeOr id xs => withType "ShapeOr" (idM id ++ [("shapeExprs", .arr (encShapeExprL xs))])
  | .shapeAnd id xs => withType "ShapeAnd" (idM id ++ [("shapeExprs", .arr (encShapeExprL xs))])
  | .shapeNot id x => withType "ShapeNot" (idM id ++ [("shapeExpr", encShapeExpr x)])
  | .nodeConstraint nc => encNodeConstraint nc
  | .shape s => encShape s
  | .shapeExternal id => withType "ShapeExternal" (idM id)
  | .ref l => encLabel l
def encShapeExprL : List ShapeExpr → List Json
  | [] => []
  | x :: xs => encShapeExpr x :: encShapeExprL xs
def encShape : Shape → Json
  | .mk id cl ex e sa an =>
    withType "Shape"
      (idM id ++ (match cl with | some b => [("closed", .bool b)] | none => []) ++
       (match ex with | [] => [] | _ => [("extra", .arr (ex.map Json.str))]) ++
       (match e with | some t => [("expression", encTripleExpr t)] | none => []) ++
       listJ "semActs" encSemAct sa ++ listJ "annotations" encAnnotation an)
def encTripleExpr : TripleExpr → Json
  | .eachOf id xs mi ma sa an =>
    withType "EachOf"
      (idM id ++ [("expressions", .arr (encTripleExprL xs))] ++ intJ "min" mi ++ intJ "max" ma ++
       listJ "semActs" encSemAct sa ++ listJ "annotations" encAnnotation an)
  | .oneOf id xs mi ma sa an =>
    withType "OneOf"
      (idM id ++ [("expressions", .arr (encTripleExprL xs))] ++ intJ "min" mi ++ intJ "max" ma ++
       listJ "semActs" encSemAct sa ++ listJ "annotations" encAnnotation an)
  | .tripleConstraint id inv p ve mi ma sa an =>
    withType "TripleConstraint"
      (idM id ++ (match inv with | some b => [("inverse", .bool b)] | none => []) ++
       [("predicate", .str p)] ++
       (match ve with | some v => [("valueExpr", encShapeExpr v)] | none => []) ++
       intJ "min" mi ++ intJ "max" ma ++ listJ "semActs" encSemAct sa ++
       listJ "annotations" encAnnotation an)
  | .ref l => encLabel l
def encTripleExprL : List TripleExpr → List Json
  | [] => []
  | x :: xs => encTripleExpr x :: encTripleExprL xs
end

/-- Appendix A: a schema as a ShExJ JSON value. -/
def encodeSchema (s : Schema) : Json :=
  withType "Schema"
    ([("@context", .str shexContext)] ++ listJ "startActs" encSemAct s.startActs ++
     (match s.start with | some e => [("start", encShapeExpr e)] | none => []) ++
     (match s.imports with | [] => [] | is => [("imports", .arr (is.map Json.str))]) ++
     (match s.shapes with | [] => [] | ss => [("shapes", .arr (encShapeExprL ss))]))

/-- A schema as ShExJ text. -/
def Schema.toShExJ (s : Schema) : String := (encodeSchema s).render


/-! ## JSON-LD processing (Sec. 4, Appendix A): the delegated part -/

/-- The JSON-LD 1.0 [JSON-LD] processing that Sec. 4 delegates: `valid` says whether a JSON
value is a valid JSON-LD document; `interpret` is "Interpreting JSON as JSON-LD" (JSON-LD
Section 4.8) turning a plain JSON document into a JSON-LD document; `toRdf` is the RDF
interpretation of a JSON-LD document (expansion with the `@context`, then the RDF conversion). -/
structure JsonLdProcessor where
  valid : Json → Bool
  interpret : Json → Json
  toRdf : Json → Graph

/-- Appendix A "In the absense of a top-level @context, ShEx Processors MUST act as if a
@context property is present with the value http://www.w3.org/ns/shex.jsonld": the document with
that context added when it has none. -/
def withShexContext (j : Json) : Json :=
  match j with
  | .obj ms =>
    if ms.any (fun m => m.1 == "@context") then j
    else .obj (("@context", .str shexContext) :: ms)
  | _ => j

/-- Sec. 4 "A ShExJ document complies with this specification if it is a valid JSON-LD document
[JSON-LD], and conforms to the ShExJ syntax, as described in § A": the JSON-LD validity is
`JsonLdProcessor.valid`, the syntax is `decodeSchema` (strict, Appendix A). -/
def ShExJDocument (jl : JsonLdProcessor) (j : Json) : Bool :=
  jl.valid (withShexContext j) && (decodeSchema j).isSome

/-- Sec. 4 "JSON documents can be interpreted as ShExJ by following the normative statements in
Section 4.8 Interpreting JSON as JSON-LD in [JSON-LD]". -/
def interpretedAsShExJ (jl : JsonLdProcessor) (j : Json) : Bool :=
  ShExJDocument jl (jl.interpret j)

/-- RDF 1.1 Concepts 3.6: renaming of blank nodes in a term. -/
def _root_.Owl2Verify.SemWeb.Full.Shex.Term.renameB (f : String → String) : Term → Term
  | .bnode b => .bnode (f b)
  | t => t

def _root_.Owl2Verify.SemWeb.Full.Shex.Triple.renameB (f : String → String) (t : Triple) : Triple :=
  ⟨t.s.renameB f, t.p, t.o.renameB f⟩

/-- RDF 1.1 Concepts section 3.6 "Graph Comparison": graphs are isomorphic when a bijection
between their blank nodes (here `f` with inverse `f'`) maps the triples of each onto the triples
of the other. -/
def GraphIso (g h : Graph) : Prop :=
  ∃ f f' : String → String, (∀ b, f' (f b) = b) ∧ (∀ b, f (f' b) = b) ∧
    (∀ t, t ∈ g → t.renameB f ∈ h) ∧ (∀ u, u ∈ h → u.renameB f' ∈ g)

theorem _root_.Owl2Verify.SemWeb.Full.Shex.Term.renameB_id (t : Term) : t.renameB id = t := by cases t <;> rfl

theorem _root_.Owl2Verify.SemWeb.Full.Shex.Triple.renameB_id (t : Triple) : t.renameB id = t := by
  cases t; simp [Triple.renameB, Term.renameB_id]

theorem GraphIso.refl (g : Graph) : GraphIso g g :=
  ⟨id, id, fun _ => rfl, fun _ => rfl,
    fun t h => by rw [Triple.renameB_id]; exact h,
    fun t h => by rw [Triple.renameB_id]; exact h⟩

/-- Sec. 4 "Other RDF documents comply with this specification, if they are graph isomorphic
[rdf11-concepts] to the RDF interpretation of some ShExJ document". -/
def RdfDocumentComplies (jl : JsonLdProcessor) (g : Graph) : Prop :=
  ∃ j, ShExJDocument jl j = true ∧ GraphIso g (jl.toRdf (withShexContext j))

/-- A ShExJ document that omits the `@context` is read as the document with it. -/
theorem context_absent_as_present :
    (decodeSchema (withShexContext (.obj [("type", .str "Schema")]))).isSome =
      (decodeSchema (.obj [("type", .str "Schema")])).isSome := by
  decide +kernel

/-- A document whose `@context` has another value is not a ShExJ document of Appendix A. -/
theorem other_context_rejected :
    (decodeSchema (.obj [("@context", .str "http://example.org/other"),
      ("type", .str "Schema")])).isSome = false := by
  decide +kernel

/-- Any RDF graph complies when the processor reads the minimal ShExJ document as that graph. -/
theorem rdfDocumentComplies_example (jl : JsonLdProcessor) (g : Graph)
    (h1 : jl.valid (withShexContext (.obj [("type", .str "Schema")])) = true)
    (h2 : jl.toRdf (withShexContext (.obj [("type", .str "Schema")])) = g) :
    RdfDocumentComplies jl g := by
  refine ⟨.obj [("type", .str "Schema")], ?_, ?_⟩
  · simp [ShExJDocument, h1]; decide +kernel
  · rw [h2]; exact GraphIso.refl g

end ShExJ

end Owl2Verify.SemWeb.Full.Shex
