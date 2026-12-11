/-
JSON-LD 1.1 API, Part 5: the RDF dataset interfaces (§9.2), §8.6 Data Round Tripping (number
formatting), §8.2 Object to RDF Conversion, §8.3 List to RDF Conversion, §8.1 Deserialize
JSON-LD to RDF Algorithm, and the toRdf() method of §9.1.
-/
import Owl2Verify.SemWeb.Full.JsonLdRdf.Flatten

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-! ## Vocabulary IRIs used by §8 -/

/-- `rdf:` namespace. -/
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
/-- `xsd:` namespace. -/
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
/-- rdf:type -/
def rdfType : String := rdfNs ++ "type"
/-- rdf:first -/
def rdfFirst : String := rdfNs ++ "first"
/-- rdf:rest -/
def rdfRest : String := rdfNs ++ "rest"
/-- rdf:nil -/
def rdfNil : String := rdfNs ++ "nil"
/-- rdf:List -/
def rdfList : String := rdfNs ++ "List"
/-- rdf:JSON -/
def rdfJSON : String := rdfNs ++ "JSON"
/-- rdf:langString -/
def rdfLangString : String := rdfNs ++ "langString"
/-- rdf:value -/
def rdfValue : String := rdfNs ++ "value"
/-- rdf:language -/
def rdfLanguage : String := rdfNs ++ "language"
/-- rdf:direction -/
def rdfDirectionIri : String := rdfNs ++ "direction"
/-- xsd:string -/
def xsdString : String := xsdNs ++ "string"
/-- xsd:boolean -/
def xsdBoolean : String := xsdNs ++ "boolean"
/-- xsd:integer -/
def xsdInteger : String := xsdNs ++ "integer"
/-- xsd:double -/
def xsdDouble : String := xsdNs ++ "double"
/-- §8.2 step 13.2: "https://www.w3.org/ns/i18n#". -/
def i18nBase : String := "https://www.w3.org/ns/i18n#"

/-! ## §9.2 RDF Dataset Interfaces -/

/-- §9.2 `interface RdfLiteral { value; datatype; language? }`. -/
structure RdfLiteral where
  value : String
  datatype : String
  language : Option String := none
deriving Repr, DecidableEq, Inhabited

/-- §9.2 `RdfLiteral`: "datatype: ... If the value is rdf:langString, language MUST be
specified. language: ... If this value is specified, datatype MUST be rdf:langString." -/
def RdfLiteral.wellFormed (l : RdfLiteral) : Bool :=
  (l.datatype == "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString") == l.language.isSome

/-- §9.2 `RdfTriple._object`: "(USVString or RdfLiteral)" — an IRI or blank node identifier,
or a literal. -/
inductive RdfObject where
  | node (s : String)
  | literal (l : RdfLiteral)
deriving Repr, DecidableEq, Inhabited

/-- §9.2 `interface RdfTriple { subject; predicate; _object }`. -/
structure RdfTriple where
  subject : String
  predicate : String
  object : RdfObject
deriving Repr, DecidableEq, Inhabited

/-- §9.2 `interface RdfGraph`: "composed of zero or more RdfTriple instances". -/
abbrev RdfGraph := List RdfTriple

/-- §9.2 `RdfGraph.add(triple)`. An RDF graph is a set, so a triple already present is not
added again. -/
def RdfGraph.add (g : RdfGraph) (t : RdfTriple) : RdfGraph :=
  if g.contains t then g else g ++ [t]

/-- §9.2 `interface RdfDataset { defaultGraph; add(graphName, graph); iterable }`. -/
structure RdfDataset where
  defaultGraph : RdfGraph := []
  namedGraphs : List (String × RdfGraph) := []
deriving Repr, Inhabited, DecidableEq

/-- §9.2 `RdfDataset.add(graphName, graph)`. -/
def RdfDataset.add (ds : RdfDataset) (graphName : String) (graph : RdfGraph) : RdfDataset :=
  { ds with namedGraphs := ds.namedGraphs ++ [(graphName, graph)] }

/-- §8.1 well-formedness of an IRI or blank node identifier. -/
def RdfParams.wfNode (P : RdfParams) (s : String) : Bool :=
  if isBlankNodeId s then P.isWellFormedBNode s else P.isWellFormedIri s

/-! ## §8.6 Data Round Tripping: number formatting on exact decimals -/

/-- Number of decimal digits of a natural number. -/
def numDigits (n : Nat) : Nat := (natToDigits n).length

/-- §8.6 "The canonical lexical form of an integer ... is a finite-length sequence of decimal
digits (0-9) with an optional leading minus sign; leading zeros are prohibited" (on the integer
part of the decimal). -/
def canonicalIntegerDecimal (n : JNum) : String := intToStr n.toInt

/-- §8.6 "The canonical lexical form of a double ... consists of a mantissa followed by the
character E, followed by an exponent. ... there is a single digit which is non-zero to the left
of the decimal point and at least a single digit to the right of the decimal point unless the
value being represented is zero. The canonical representation for zero is 0.0E0. ... the
mantissa is rounded to 15 digits after the decimal point."
Computed exactly on the decimal (ties rounded away from zero, as `toExponential`); the prior
rounding of a JSON number to an IEEE double is not performed. -/
def canonicalDoubleDecimal (n : JNum) : String :=
  if n.mantissa == 0 then "0.0E0" else
  let neg := n.mantissa < 0
  let m := n.mantissa.natAbs
  let k := numDigits m
  let e : Int := n.exponent + (k : Int) - 1
  let (q, e) :=
    if k > 16 then
      let d := pow10 (k - 16)
      let q0 := m / d
      let q1 := if 2 * (m % d) ≥ d then q0 + 1 else q0
      if q1 == pow10 16 then (pow10 15, e + 1) else (q1, e)
    else (m, e)
  let ds := natToDigits q
  let first := ds.headD '0'
  let rest := ((ds.drop 1).reverse.dropWhile (· == '0')).reverse
  let rest := if rest.isEmpty then ['0'] else rest
  (if neg then "-" else "") ++ String.ofList (first :: '.' :: rest) ++ "E" ++ intToStr e

/-- Decimal digit. -/
def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Value of a digit string. -/
def digitsToNat (ds : List Char) : Nat := ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

/-- Optional sign. -/
def parseSign : List Char → Int × List Char
  | '-' :: r => (-1, r)
  | '+' :: r => (1, r)
  | r => (1, r)

/-- [XMLSCHEMA11-2] lexical spaces of xsd:integer (`allowFracExp = false`:
`(\+|-)?[0-9]+`) and of the finite numerals of xsd:double (`allowFracExp = true`:
`(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)([Ee](\+|-)?[0-9]+)?`); `INF`, `-INF`, `NaN` have no JSON
number and give `none`. -/
def parseDecimalLexical (allowFracExp : Bool) (s : String) : Option JNum :=
  let (sign, cs) := parseSign s.toList
  let intDs := cs.takeWhile isDigitC
  let cs := cs.dropWhile isDigitC
  if !allowFracExp then
    if intDs.isEmpty || !cs.isEmpty then none else some ⟨sign * digitsToNat intDs, 0⟩
  else
    let (fracDs, cs) := match cs with
      | '.' :: r => (r.takeWhile isDigitC, r.dropWhile isDigitC)
      | r => ([], r)
    if intDs.isEmpty && fracDs.isEmpty then none else
    let (expv, ok, cs) : Int × Bool × List Char := match cs with
      | c :: r =>
        if c == 'e' || c == 'E' then
          let (es, r) := parseSign r
          let eds := r.takeWhile isDigitC
          if eds.isEmpty then (0, false, r) else (es * digitsToNat eds, true, r.dropWhile isDigitC)
        else (0, true, c :: r)
      | [] => (0, true, [])
    if !ok || !cs.isEmpty then none
    else some ⟨sign * digitsToNat (intDs ++ fracDs), expv - (fracDs.length : Int)⟩

/-- The number formatting of §8.6 evaluated on exact decimals (no IEEE rounding). -/
def decimalNumberFormatting : NumberFormatting where
  toDoubleLexical := canonicalDoubleDecimal
  toIntegerLexical := canonicalIntegerDecimal
  lexicalToNumber := fun dt s =>
    if dt == xsdInteger then parseDecimalLexical false s
    else if dt == xsdDouble then parseDecimalLexical true s
    else none

/-! ## §8.2 Object to RDF Conversion and §8.3 List to RDF Conversion -/

mutual
/-- §8.2.2 Object to RDF Conversion. "The algorithm takes as two arguments item which MUST be
either a value object, list object, or node object and list triples, which is an empty array."
Returns the resource (or null) together with the extended list triples and the blank node
issuer (blank nodes are generated in step 13.3.1 and by List Conversion). A value object whose
value is still not a string after steps 8–12 (not valid in expanded form) gives null. -/
def objectToRdfF (P : RdfParams) (rdfDirection : Option RdfDirection) :
    Nat → JValue → List RdfTriple → IdentifierIssuer →
    Except JsonLdError (Option RdfObject × List RdfTriple × IdentifierIssuer)
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, item, listTriples, g =>
    -- 1. / 2. node object
    if item.isNodeObject then
      match item.getStr? "@id" with
      | some id => if P.wfNode id then .ok (some (.node id), listTriples, g)
        else .ok (none, listTriples, g)
      | none => .ok (none, listTriples, g)
    -- 3. list object
    else if item.has "@list" then do
      let (head, lt, g) ← listToRdfF P rdfDirection fuel
        ((item.get? "@list").getD (.arr [])).asArray listTriples g
      return (some head, lt, g)
    -- 4. value object
    else do
      let value0 := (item.get? "@value").getD .null
      -- 5.
      let datatype0 := item.getStr? "@type"
      -- 6.
      if let some d := datatype0 then
        if !(P.isWellFormedIri d || d == "@json") then return (none, listTriples, g)
      -- 7.
      if let some l := item.getStr? "@language" then
        if !P.isWellFormedLang l then return (none, listTriples, g)
      -- 8.
      let (value, datatype) : JValue × Option String ←
        if datatype0 == some "@json" then
          match P.canonicalJson value0 with
          | .ok s => pure (.str s, some rdfJSON)
          | .error e => throw (JsonLdError.delegated e)
        else pure (value0, datatype0)
      let (value, datatype) : JValue × Option String :=
        match value with
        -- 9.
        | .bool b => (.str (if b then "true" else "false"), datatype.getD xsdBoolean)
        | .num n =>
          -- 10.
          if n.hasNonZeroFraction || n.absGe1e21 || datatype == some xsdDouble then
            (.str (P.numFmt.toDoubleLexical n), datatype.getD xsdDouble)
          -- 11.
          else (.str (P.numFmt.toIntegerLexical n), datatype.getD xsdInteger)
        -- 12.
        | v => (v, some (datatype.getD
            (if item.has "@language" then rdfLangString else xsdString)))
      let some lex := value.asStr? | return (none, listTriples, g)
      let dt := datatype.getD xsdString
      -- 13.
      if item.has "@direction" && rdfDirection.isSome then
        -- 13.1
        let language := toLower ((item.getStr? "@language").getD "")
        let dir := (item.getStr? "@direction").getD ""
        match rdfDirection with
        -- 13.2
        | some .i18nDatatype =>
          return (some (.literal { value := lex, datatype := i18nBase ++ language ++ "_" ++ dir }),
            listTriples, g)
        -- 13.3 compound-literal. The objects of the rdf:value, rdf:language and
        -- rdf:direction triples are "the value of @value in item", "language" and "the value of
        -- @direction in item": JSON strings, written as xsd:string literals (the only RDF term
        -- a string can be; Observation 11).
        | _ =>
          let (b, g) := g.fresh
          let lt := listTriples ++
            [⟨b, rdfValue, .literal { value := lex, datatype := xsdString }⟩]
          let lt := if item.has "@language" then
              lt ++ [⟨b, rdfLanguage, .literal { value := language, datatype := xsdString }⟩]
            else lt
          let lt := lt ++ [⟨b, rdfDirectionIri, .literal { value := dir, datatype := xsdString }⟩]
          return (some (.node b), lt, g)
      -- 14. / 15.
      else
        let lit : RdfLiteral := { value := lex, datatype := dt, language := item.getStr? "@language" }
        return (some (.literal lit), listTriples, g)

/-- §8.3.2 List to RDF Conversion. "The algorithm takes two inputs: an array list and an empty
array list triples used for returning the generated triples."
1. If list is empty, return rdf:nil.
2. Otherwise, create an array bnodes composed of a newly generated blank node identifier for
   each entry in list.
3. For each pair of subject from bnodes and item from list: (embedded triples; rdf:first unless
   object is null; rdf:rest to the next bnode or rdf:nil; append embedded triples).
4. Return the first blank node from bnodes or rdf:nil if bnodes is empty. -/
def listToRdfF (P : RdfParams) (rdfDirection : Option RdfDirection) :
    Nat → List JValue → List RdfTriple → IdentifierIssuer →
    Except JsonLdError (RdfObject × List RdfTriple × IdentifierIssuer)
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, list, listTriples, g => do
    -- 1.
    if list.isEmpty then return (.node rdfNil, listTriples, g)
    -- 2.
    let (bnodes, g) := list.foldl (fun (acc : List String × IdentifierIssuer) _ =>
      let (b, g) := acc.2.fresh
      (acc.1 ++ [b], g)) ([], g)
    let rests := bnodes.drop 1 ++ [rdfNil]
    -- 3.
    let (lt, g) ← (List.zip bnodes (List.zip list rests)).foldlM
      (fun (acc : List RdfTriple × IdentifierIssuer) p => do
        let subject := p.1
        let item := p.2.1
        let rest := p.2.2
        -- 3.1 / 3.2
        let (obj, embedded, g) ← objectToRdfF P rdfDirection fuel item [] acc.2
        -- 3.3
        let lt := match obj with
          | some o => acc.1 ++ [⟨subject, rdfFirst, o⟩]
          | none => acc.1
        -- 3.4 / 3.5
        let lt := lt ++ [⟨subject, rdfRest, .node rest⟩] ++ embedded
        return (lt, g)) (listTriples, g)
    -- 4.
    return (.node (bnodes.headD rdfNil), lt, g)
end

/-- Fuel for Object/List to RDF Conversion: one call per nesting level. -/
def objectToRdf (P : RdfParams) (rdfDirection : Option RdfDirection) (item : JValue)
    (listTriples : List RdfTriple) (g : IdentifierIssuer) :
    Except JsonLdError (Option RdfObject × List RdfTriple × IdentifierIssuer) :=
  objectToRdfF P rdfDirection (2 * item.depth + 2) item listTriples g

/-! ## §8.1 Deserialize JSON-LD to RDF Algorithm -/

/-- §8.1.2 step 1.3.2 for one property and its values of node `subject`. -/
def deserializeProperty (P : RdfParams) (options : JsonLdOptions) (subject : String)
    (acc : RdfGraph × IdentifierIssuer) (pv : String × JValue) :
    Except JsonLdError (RdfGraph × IdentifierIssuer) := do
  let (triples, g) := acc
  let property := pv.1
  let values := pv.2.asArray
  -- 1.3.2.1 @type
  if property == "@type" then
    return (values.foldl (fun ts t => match t with
      | .str ty => if P.wfNode ty then ts.add ⟨subject, rdfType, .node ty⟩ else ts
      | _ => ts) triples, g)
  -- 1.3.2.2 keyword
  else if isKeyword property then return (triples, g)
  -- 1.3.2.3 blank node property
  else if isBlankNodeId property && !options.produceGeneralizedRdf then return (triples, g)
  -- 1.3.2.4
  else if !P.wfNode property then return (triples, g)
  -- 1.3.2.5
  else
    values.foldlM (fun (acc : RdfGraph × IdentifierIssuer) item => do
      -- 1.3.2.5.1 / 1.3.2.5.2
      let (obj, listTriples, g) ← objectToRdf P options.rdfDirection item [] acc.2
      let triples := match obj with
        | some o => acc.1.add ⟨subject, property, o⟩
        | none => acc.1
      -- 1.3.2.5.3
      return (listTriples.foldl RdfGraph.add triples, g)) (triples, g)

/-- §8.1.2 Deserialize JSON-LD to RDF Algorithm. "The algorithm takes a map node map, which is
the result of the Node Map Generation algorithm and an RDF dataset dataset into which new graphs
and triples are added. It also takes two optional input variables produceGeneralizedRdf and
rdfDirection." (Both taken from `options`.) The blank node issuer continues the one used by
Node Map Generation.

Step 1.1 ("If graph name is not well-formed, continue with the next graph name-graph pair"):
the node map key `@default` is neither an IRI nor a blank node identifier, so read literally
the step drops the default graph. With `literalStep1_1 := false` (the default, the reading of
every implementation and of step 1.2) the check is not applied to `@default`; with
`literalStep1_1 := true` it is applied as written (Observation 1; review NJLD-27). -/
def deserializeJsonLdToRdf (P : RdfParams) (options : JsonLdOptions) (nodeMap : NodeMap)
    (dataset : RdfDataset) (g : IdentifierIssuer) (literalStep1_1 : Bool := false) :
    Except JsonLdError (RdfDataset × IdentifierIssuer) :=
  -- 1. ordered by graph name
  (sortByKey nodeMap).foldlM (fun (acc : RdfDataset × IdentifierIssuer) gp => do
    let (ds, g) := acc
    let graphName := gp.1
    -- 1.1
    if (literalStep1_1 || graphName != "@default") && !P.wfNode graphName then return (ds, g)
    -- 1.2
    let triples0 : RdfGraph := if graphName == "@default" then ds.defaultGraph else []
    -- 1.3 ordered by subject
    let (triples, g) ← (sortByKey gp.2.asMap).foldlM
      (fun (acc : RdfGraph × IdentifierIssuer) sn => do
        let subject := sn.1
        -- 1.3.1
        if !P.wfNode subject then return acc
        -- 1.3.2 ordered by property
        (sortByKey sn.2.asMap).foldlM (deserializeProperty P options subject) acc) (triples0, g)
    if graphName == "@default" then return ({ ds with defaultGraph := triples }, g)
    else return (ds.add graphName triples, g)) (dataset, g)

/-- §9.1 `toRdf()`, steps 2–6. Expansion is the parameter `expand`.
2. Set expanded input to the result of using the expand() method ...
3. Create a new RdfDataset dataset.
4. Create a new map node map.
5. Invoke the Node Map Generation algorithm, passing expanded input as element and node map.
6. Invoke the Deserialize JSON-LD to RDF Algorithm passing node map, dataset, and the
   produceGeneralizedRdf flag from options. -/
def toRdfApi (P : RdfParams) (expand : JValue → Except JsonLdError JValue) (input : JValue)
    (options : JsonLdOptions) : Except JsonLdError RdfDataset := do
  let expandedInput ← expand input
  let dataset : RdfDataset := {}
  let st ← nodeMapGeneration expandedInput { nodeMap := [], issuer := {} }
  let (dataset, _) ← deserializeJsonLdToRdf P options st.nodeMap dataset st.issuer
  return dataset

end Owl2Verify.SemWeb.Full.JsonLdRdf
