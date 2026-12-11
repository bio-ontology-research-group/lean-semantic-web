import Owl2Verify.SemWeb.Full.R2rml.Core

/-!
  Owl2Verify.SemWeb.Full.R2rml.Mapping

  R2RML translation, part 2 of 5: the abstract mapping (§4, §5, §6, §7, §8, §9),
  string templates (§7.3), term types (§7.4), language tags and datatypes (§7.5, §7.6),
  inverse expressions (§7.7), and the generated RDF term of a term map (§11.2).
-/

namespace Owl2Verify.SemWeb.Full.R2rml

/-! ## §5 Logical tables -/

/-- §5 "A logical table is either a SQL base table or view, or an R2RML view." -/
inductive LogicalTable where
  /-- §5.1 represented by a resource with exactly one `rr:tableName` -/
  | baseTableOrView (tableName : String)
  /-- §5.2 represented by a resource with exactly one `rr:sqlQuery`; zero or more
      `rr:sqlVersion` -/
  | r2rmlView (sqlQuery : String) (sqlVersions : List String)
  deriving DecidableEq, Repr

/-- §5.1 / §5.2 "Every logical table has an effective SQL query": `SELECT * FROM {table}`
    for a base table or view, the value of `rr:sqlQuery` for an R2RML view. -/
def LogicalTable.effectiveSqlQuery : LogicalTable → SqlQuery
  | .baseTableOrView t => .selectStarFrom t
  | .r2rmlView q _ => .text q

/-! ## §7 Term maps -/

/-- §7 "A term map MUST be exactly one of the following: a constant-valued term map, a
    column-valued term map, a template-valued term map."  (Exactly-one is guaranteed by the
    sum type; the graph reader checks it on mapping graphs.) -/
inductive TermMapValue where
  | constant (t : Term)      -- §7.1 rr:constant
  | column (c : String)      -- §7.2 rr:column
  | template (t : String)    -- §7.3 rr:template
  deriving DecidableEq, Repr

/-- §7 term map with its optional properties: rr:termType (§7.4), rr:language (§7.5),
    rr:datatype (§7.6), rr:inverseExpression (§7.7).  Each has at most one value (B.2
    cardinality 0…1), which `Option` enforces.  `termType` keeps the IRI as written. -/
structure TermMap where
  value : TermMapValue
  termType : Option String := none
  language : Option String := none
  datatype : Option String := none
  inverseExpression : Option String := none
  deriving DecidableEq, Repr

/-- §7 "several kinds of term maps, depending on where in the mapping they occur: subject
    maps, predicate maps, object maps and graph maps." -/
inductive Position where
  | subject | predicate | object | graph
  deriving DecidableEq, Repr

/-- §6.1, §6.2, §9: a subject map is a term map with class IRIs and graph maps. -/
structure SubjectMap where
  tm : TermMap
  classes : List String := []
  graphMaps : List TermMap := []
  deriving DecidableEq, Repr

/-- §8 "A join condition is represented by a resource that has exactly one value for each of
    the following two properties: rr:child ... rr:parent". -/
structure JoinCondition where
  child : String
  parent : String
  deriving DecidableEq, Repr

/-- §8 referencing object map: exactly one rr:parentTriplesMap (a node naming a triples map
    of the mapping), zero or more rr:joinCondition. -/
structure RefObjectMap where
  parentTriplesMap : Term
  joinConditions : List JoinCondition := []
  deriving DecidableEq, Repr

/-- §6.3 "One or more object maps or referencing object maps". -/
inductive ObjectMapOrRef where
  | objectMap (tm : TermMap)
  | refObjectMap (r : RefObjectMap)
  deriving DecidableEq, Repr

/-- §6.3 predicate-object map: one or more predicate maps, one or more object maps or
    referencing object maps; §9 zero or more graph maps. -/
structure PredicateObjectMap where
  predicateMaps : List TermMap
  objectMaps : List ObjectMapOrRef
  graphMaps : List TermMap := []
  deriving DecidableEq, Repr

/-- §6 triples map: exactly one logical table, exactly one subject map, zero or more
    predicate-object maps.  `node` is the resource representing the triples map (used by
    rr:parentTriplesMap). -/
structure TriplesMap where
  node : Term
  logicalTable : LogicalTable
  subjectMap : SubjectMap
  predicateObjectMaps : List PredicateObjectMap := []
  deriving DecidableEq, Repr

/-- §4 "An R2RML mapping ... is a structure that consists of one or more triples maps." -/
structure Mapping where
  triplesMaps : List TriplesMap
  deriving DecidableEq, Repr

def Mapping.find? (m : Mapping) (n : Term) : Option TriplesMap :=
  m.triplesMaps.find? (fun tm => tm.node == n)

/-! ## §7.3 String templates -/

/-- Segments of a parsed string template: literal text, or a column reference (the string
    between a pair of unescaped curly braces, with escapes removed). -/
inductive TSeg where
  | lit (s : String)
  | col (name : String)
  deriving DecidableEq, Repr

def flushLit (cur : String) : List TSeg := if cur = "" then [] else [.lit cur]

/-- §7.3 template syntax: "Pairs of unescaped curly braces MUST enclose valid column names.
    Curly braces that do not enclose column names MUST be escaped by a backslash character
    (“\”). This also applies to curly braces within column names. Backslash characters (“\”)
    MUST be escaped by preceding them with another backslash character, yielding “\\”. This
    also applies to backslashes within column names."  Returns `none` on a syntax violation
    (unbalanced or nested unescaped brace, lone backslash).  The flag says whether we are
    inside braces. -/
def parseTemplateAux : List Char → Bool → String → List TSeg → Option (List TSeg)
  | [], false, cur, acc => some (acc ++ flushLit cur)
  | [], true, _, _ => none
  | '\\' :: c :: rest, m, cur, acc =>
    if c = '{' ∨ c = '}' ∨ c = '\\' then parseTemplateAux rest m (cur.push c) acc else none
  | ['\\'], _, _, _ => none
  | '{' :: rest, false, cur, acc => parseTemplateAux rest true "" (acc ++ flushLit cur)
  | '{' :: _, true, _, _ => none
  | '}' :: rest, true, cur, acc => parseTemplateAux rest false "" (acc ++ [.col cur])
  | '}' :: _, false, _, _ => none
  | c :: rest, m, cur, acc => parseTemplateAux rest m (cur.push c) acc

def parseTemplate (t : String) : Option (List TSeg) := parseTemplateAux t.toList false "" []

/-- Column names enclosed in unescaped braces. -/
def TSeg.cols (segs : List TSeg) : List String :=
  segs.filterMap fun | .col c => some c | .lit _ => none

/-- §7.3 "The value of the rr:template property MUST be a valid string template": syntax
    and "Pairs of unescaped curly braces MUST enclose valid column names". -/
def isValidTemplate (C : IdentClasses) (t : String) : Bool :=
  match parseTemplate t with
  | some segs => (TSeg.cols segs).all (isValidIdent C)
  | none => false

/-- §7.3 "There SHOULD be at least one pair of unescaped curly braces." -/
def templateHasBraces (t : String) : Bool :=
  match parseTemplate t with
  | some segs => !(TSeg.cols segs).isEmpty
  | none => false

/-- §7.3 "If a template contains multiple pairs of unescaped curly braces, then any pair
    SHOULD be separated from the next one by a safe separator. This is any character or
    string that does not occur anywhere in any of the data values of either referenced
    column; or in the IRI-safe versions of the data values, if the term type is rr:IRI."
    Checked against given data: for each pair of consecutive column references, the literal
    text between them is non-empty and occurs in no (rendered) value of either column.
    `valuesOf c` lists the string forms of column `c`'s data values (already IRI-safe when
    the term type is rr:IRI). -/
def safeSeparatorsOk (segs : List TSeg) (valuesOf : String → List String) : Bool :=
  let rec go : List TSeg → Bool
    | .col a :: .lit sep :: .col b :: rest =>
      sep != "" && !((valuesOf a ++ valuesOf b).any fun v => strContains v sep) &&
        go (.col b :: rest)
    | .col _ :: .col _ :: _ => false
    | _ :: rest => go rest
    | [] => true
  go segs

/-! ## §7.4 Term types -/

/-- §7.4 term types rr:IRI, rr:BlankNode, rr:Literal. -/
inductive TermType where
  | IRI | BlankNode | Literal
  deriving DecidableEq, Repr

def TermType.iri : TermType → String
  | .IRI => rr "IRI" | .BlankNode => rr "BlankNode" | .Literal => rr "Literal"

def TermType.ofIRI? (s : String) : Option TermType :=
  if s = rr "IRI" then some .IRI
  else if s = rr "BlankNode" then some .BlankNode
  else if s = rr "Literal" then some .Literal
  else none

/-- §7.4 allowed values of rr:termType: subject map rr:IRI or rr:BlankNode; predicate map
    rr:IRI; object map rr:IRI, rr:BlankNode, or rr:Literal; graph map rr:IRI. -/
def allowedTermTypes : Position → List TermType
  | .subject => [.IRI, .BlankNode]
  | .predicate => [.IRI]
  | .object => [.IRI, .BlankNode, .Literal]
  | .graph => [.IRI]

def TermMap.isConstant (tm : TermMap) : Bool :=
  match tm.value with | .constant _ => true | _ => false
def TermMap.isColumn (tm : TermMap) : Bool :=
  match tm.value with | .column _ => true | _ => false
def TermMap.isTemplate (tm : TermMap) : Bool :=
  match tm.value with | .template _ => true | _ => false

/-- §7.4 "If the term map has an optional rr:termType property, then its term type is the
    value of that property. ... If the term map does not have a rr:termType property, then its
    term type is: rr:Literal, if it is an object map and at least one of the following
    conditions is true: It is a column-based term map. It has a rr:language property ... It
    has a rr:datatype property ...; rr:IRI, otherwise."  "Constant-valued term maps are not
    considered as having a term type" (`none`).  An explicit value that is not one of the
    three term types yields `some (.error iri)`. -/
def TermMap.termTypeOf (pos : Position) (tm : TermMap) : Option (Except String TermType) :=
  if tm.isConstant then none
  else match tm.termType with
    | some t => some (match TermType.ofIRI? t with | some tt => .ok tt | none => .error t)
    | none =>
      if pos = .object ∧ (tm.isColumn ∨ tm.language.isSome ∨ tm.datatype.isSome)
      then some (.ok .Literal) else some (.ok .IRI)

/-- The term type of the term map at position `pos` is `tt`. -/
def TermMap.hasTermType (pos : Position) (tm : TermMap) (tt : TermType) : Bool :=
  match tm.termTypeOf pos with
  | some (.ok t) => t == tt
  | _ => false

/-- §7.6 "A datatypeable term map is a term map with a term type of rr:Literal that does not
    have a specified language tag." -/
def TermMap.isDatatypeable (pos : Position) (tm : TermMap) : Bool :=
  tm.hasTermType pos .Literal && tm.language.isNone

/-! ## §7 referenced columns -/

/-- §7.1 "The referenced columns of a constant-valued term map is the empty set." §7.2 "...
    of a column-valued term map is the singleton set containing the value of the term map's
    rr:column property." §7.3 "... of a template-valued term map is the set of column names
    enclosed in unescaped curly braces in the template string." -/
def TermMap.referencedColumns (tm : TermMap) : List String :=
  match tm.value with
  | .constant _ => []
  | .column c => [c]
  | .template t => match parseTemplate t with | some s => TSeg.cols s | none => []

/-! ## §11.2 The generated RDF term of a term map -/

/-- §11.2 "The result of that function can be: Empty – if any of the referenced columns of the
    term map has a NULL value, An RDF term – the common case, A data error."  `undefined`
    covers cases the specification leaves undefined (INTERVAL, cast to string undefined) and
    violations of MUSTs on the mapping (unknown column, invalid template). -/
inductive Gen where
  | empty
  | term (t : Term)
  | dataError (e : DataError)
  | undefined (u : Undef)
  deriving DecidableEq, Repr

/-- All parameters of term generation: SQL value conversions, XSD lexical spaces,
    identifier rules, IRI-safe encoding, IRI syntax, and §4 base IRI. -/
structure TermEnv (V : Type) where
  vals : SqlValueEnv V
  xsdEnv : XsdEnv
  idents : IdentClasses
  iriSafeFn : String → String := iriSafe
  syntaxEnv : SyntaxEnv
  baseIRI : String

/-- The value a term map's generation rules are applied to: an SQL data value (column
    value, §7.2) or a string (template value, §7.3, whose implicit SQL datatype is CHARACTER
    VARYING by §7.6). -/
inductive TValue (V : Type) where
  | sql (v : V)
  | str (s : String)

variable {V : Type}

/-- §7.6 "The implicit SQL datatype of a datatypeable term map is CHARACTER VARYING if the
    term map is a template-valued term map; otherwise, it is the SQL datatype of the
    respective column in the logical table row." -/
def implicitSqlDatatype (E : TermEnv V) : TValue V → SqlType
  | .sql v => E.vals.typeOf v
  | .str _ => .characterVarying

def TValue.naturalLiteral (E : TermEnv V) : TValue V → Except Undef Term
  | .sql v => naturalRdfLiteral E.vals v
  | .str s => .ok (.plain s none)   -- §10.2 step 2 for a CHARACTER VARYING value

def TValue.naturalLex (E : TermEnv V) : TValue V → Except Undef String
  | .sql v => naturalRdfLexicalForm E.vals v
  | .str s => .ok s

/-- §11.2 "The term generation rules, applied to a value" (the non-NULL branches; NULL is
    handled by the callers, step 1 "If value is NULL, then no RDF term is generated"). -/
def termGenerationRules (E : TermEnv V) (pos : Position) (tm : TermMap) (val : TValue V) : Gen :=
  match tm.termTypeOf pos with
  | none => .undefined (.notATerm "constant-valued term map has no term type")
  | some (.error t) => .undefined (.invalidTermType t)
  -- step 2: term type rr:IRI
  | some (.ok .IRI) =>
    match val.naturalLex E with
    | .error u => .undefined u
    | .ok v =>
      if E.syntaxEnv.isAbsoluteIRI v then .term (.iri v)
      else
        let w := E.baseIRI ++ v
        if E.syntaxEnv.isAbsoluteIRI w then .term (.iri w)
        else .dataError (.invalidIRI w)
  -- step 3: rr:BlankNode, "a blank node that is unique to the natural RDF lexical form"
  | some (.ok .BlankNode) =>
    match val.naturalLex E with
    | .error u => .undefined u
    | .ok v => .term (.bnode v)
  -- step 4: rr:Literal
  | some (.ok .Literal) =>
    match tm.language with
    | some lang =>
      match val.naturalLex E with
      | .error u => .undefined u
      | .ok v => .term (.plain v (some lang))
    | none =>
      match tm.datatype with
      | some dt =>
        if some dt ≠ E.vals.naturalRdfDatatypeE (implicitSqlDatatype E val) then
          match datatypeOverrideLiteral E.xsdEnv (val.naturalLex E) dt with
          | .error u => .undefined u
          | .ok (.error e) => .dataError e
          | .ok (.ok t) => .term t
        else
          match val.naturalLiteral E with
          | .error u => .undefined u
          | .ok t => .term t
      | none =>
        match val.naturalLiteral E with
        | .error u => .undefined u
        | .ok t => .term t

/-- §7.3 "The template value of the term map for a given logical table row is determined as
    follows: Let result be the template string. For each pair of unescaped curly braces in
    result: Let value be the data value of the column ...; If value is NULL, then return NULL;
    Let value be the natural RDF lexical form corresponding to value; If the term type is
    rr:IRI, then replace the pair of curly braces with an IRI-safe version of value;
    otherwise, replace the pair of curly braces with value. Return result."
    Result: `.ok none` = NULL. -/
def templateValueSegs (E : TermEnv V) (isIRI : Bool) (row : Row V) :
    List TSeg → Except Undef (Option String)
  | [] => .ok (some "")
  | .lit s :: rest => (fun r => (s ++ ·) <$> r) <$> templateValueSegs E isIRI row rest
  | .col c :: rest =>
    match row.get E.idents c with
    | none => .error (.unknownColumn c)
    | some none => .ok none
    | some (some v) =>
      match naturalRdfLexicalForm E.vals v with
      | .error u => .error u
      | .ok lex =>
        let piece := if isIRI then E.iriSafeFn lex else lex
        (fun r => (piece ++ ·) <$> r) <$> templateValueSegs E isIRI row rest

def templateValue (E : TermEnv V) (pos : Position) (tm : TermMap) (t : String) (row : Row V) :
    Except Undef (Option String) :=
  match parseTemplate t with
  | none => .error (.invalidTemplate t)
  | some segs => templateValueSegs E (tm.hasTermType pos .IRI) row segs

/-- §7.2 "The column value of the term map is the data value of that column in a given
    logical table row." -/
def columnValue (E : TermEnv V) (c : String) (row : Row V) : Option (Option V) :=
  row.get E.idents c

/-- §11.2 "The generated RDF term of a term map for a given logical table row is determined
    as follows: If the term map is a constant-valued term map, then the generated RDF term is
    the term map's constant value. If the term map is a column-valued term map, then the
    generated RDF term is determined by applying the term generation rules to its column
    value. If the term map is a template-valued term map, then ... to its template value." -/
def generatedRdfTerm (E : TermEnv V) (pos : Position) (tm : TermMap) (row : Row V) : Gen :=
  match tm.value with
  | .constant t => .term t
  | .column c =>
    match columnValue E c row with
    | none => .undefined (.unknownColumn c)
    | some none => .empty
    | some (some v) => termGenerationRules E pos tm (.sql v)
  | .template t =>
    match templateValue E pos tm t row with
    | .error u => .undefined u
    | .ok none => .empty
    | .ok (some s) => termGenerationRules E pos tm (.str s)

/-- §11.2 "Empty – if any of the referenced columns of the term map has a NULL value". -/
theorem generated_empty_of_null_column (E : TermEnv V) (pos : Position) (tm : TermMap)
    (row : Row V) (c : String) (hv : tm.value = .column c) (hn : row.get E.idents c = some none) :
    generatedRdfTerm E pos tm row = .empty := by
  simp [generatedRdfTerm, hv, columnValue, hn]

/-- §7.1 "A constant-valued term map is a term map that ignores the logical table row and
    always generates the same RDF term." -/
theorem constant_ignores_row (E : TermEnv V) (pos : Position) (t : Term) (tm : TermMap)
    (hv : tm.value = .constant t) (r1 r2 : Row V) :
    generatedRdfTerm E pos tm r1 = generatedRdfTerm E pos tm r2 := by
  simp [generatedRdfTerm, hv]

/-! ## §7.7 Inverse expressions -/

/-- §7.7 "Every pair of unescaped curly braces in the inverse expression is a column reference
    in an inverse expression." (An inverse expression is a string template.) -/
def inverseColumnRefs (e : String) : Option (List String) := TSeg.cols <$> parseTemplate e

/-- §7.7 "let instantiation(r) be the result of replacing each column reference c in the
    inverse expression with: the quoted and escaped data value of column c in r, if c is a
    referenced column in the term map; the column name of column c, otherwise".  NULL is
    rendered as the `<null specification>` `NULL`. -/
def instantiation (E : TermEnv V) (tm : TermMap) (e : String) (r : Row V) : Option String :=
  match parseTemplate e with
  | none => none
  | some segs =>
    let refd := tm.referencedColumns
    some (String.join (segs.map fun
      | .lit s => s
      | .col c =>
        if refd.any (identEq E.idents c) then
          match r.get E.idents c with
          | some (some v) => E.vals.quoteAndEscape v
          | _ => "NULL"
        else c))

/-- §7.7 "let same-term(r) be the set of logical table rows in t that are the result of
    executing the following SQL query over the SQL connection:
    `SELECT * FROM ({query}) AS tmp WHERE {expr}`". -/
def sameTermQuery (E : TermEnv V) (t : LogicalTable) (tm : TermMap) (e : String) (r : Row V) :
    Option SqlQuery :=
  (fun x => SqlQuery.selectWhere t.effectiveSqlQuery x) <$> instantiation E tm e r

/-- §7.7 "An inverse expression MUST satisfy the following condition: ... For every logical
    table row r in t whose generated RDF term g is not NULL, same-term(r) MUST be exactly the
    set of logical table rows in t whose generated RDF term is also g."  Rows are compared
    by their value lists, as sets. -/
def InverseExpressionHolds [DecidableEq V] (E : TermEnv V) (conn : SqlConnection V)
    (pos : Position) (t : LogicalTable) (tm : TermMap) (e : String) : Prop :=
  ∀ rs, conn.exec t.effectiveSqlQuery = .ok rs →
  ∀ r ∈ rs.toRows, ∀ g, generatedRdfTerm E pos tm r = .term g →
    ∃ q, sameTermQuery E t tm e r = some q ∧
    ∃ st, conn.exec q = .ok st ∧
      ∀ vals, vals ∈ st.rows ↔
        (vals ∈ rs.rows ∧ generatedRdfTerm E pos tm ⟨rs.columns, vals⟩ = .term g)

end Owl2Verify.SemWeb.Full.R2rml
