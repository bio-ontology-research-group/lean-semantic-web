/-!
  Owl2Verify.SemWeb.Full.R2rml.Core

  Complete Lean translation of "R2RML: RDB to RDF Mapping Language", W3C Recommendation
  27 September 2012 (https://www.w3.org/TR/r2rml/), part 1 of 5:

  * Appendix A / §7 RDF terms, triples, graphs and datasets (as R2RML uses them: RDF 2004
    Concepts plain and typed literals, SPARQL datasets);
  * §1.1, §4.1, Appendix B: the R2RML vocabulary (classes, properties, other terms) as data;
  * §4: execution environment (SQL connection, base IRI) as PARAMETERS;
  * §5: SQL identifiers, column names, schema-qualified names, effective SQL queries;
  * §10: natural mapping of SQL values, datatype-override mapping, ill-typed literals;
  * §7.3: IRI-safe version of a string (a parameter, with an RFC 3987 instance).

  SQL query evaluation, SQL datatype conversion (cast to string, choice of lexical forms,
  XSD lexical spaces) and IRI validity are parameters.  Nothing is an axiom.
-/

namespace Owl2Verify.SemWeb.Full.R2rml

/-! ## List-based string helpers (kernel-reducible) -/

def strStartsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList
def strEndsWith (s p : String) : Bool := p.toList.reverse.isPrefixOf s.toList.reverse
/-- Does `sub` occur in `s`? -/
def strContains (s sub : String) : Bool :=
  let rec go : List Char → Bool
    | [] => sub.toList.isEmpty
    | c :: cs => sub.toList.isPrefixOf (c :: cs) || go cs
  go s.toList
/-- Split a character list at every occurrence of `sep`. -/
def splitChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitChar sep cs with
    | [] => [[c]]
    | hd :: tl => if c = sep then [] :: hd :: tl else (c :: hd) :: tl

/-! ## Appendix A. RDF terminology (RDF Concepts 2004, SPARQL 2008) -/

/-- §7 "An RDF term is either an IRI, or a blank node, or a literal."  Literals follow RDF
    Concepts 2004 (the [RDF] reference of R2RML): a *plain literal* has a lexical form and an
    optional language tag, a *typed literal* has a lexical form and a datatype IRI.
    A blank node is represented by its blank node identifier (see `Dataset` for scoping). -/
inductive Term where
  | iri (s : String)
  | bnode (label : String)
  | plain (lex : String) (lang : Option String)
  | typed (lex : String) (dt : String)
  deriving DecidableEq, Repr, Inhabited

namespace Term
def isIRI : Term → Bool | .iri _ => true | _ => false
def isBNode : Term → Bool | .bnode _ => true | _ => false
def isLiteral : Term → Bool | .plain _ _ => true | .typed _ _ => true | _ => false
/-- Lexical form of a literal (Appendix A "lexical form"). -/
def lexicalForm? : Term → Option String
  | .plain l _ => some l | .typed l _ => some l | _ => none
end Term

/-- Appendix A "RDF triple". -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- Appendix A "RDF graph": a set of triples, represented by a duplicate-free list
    (§11.1 "RDF graphs cannot contain duplicate RDF triples"). -/
abbrev Graph := List Triple

/-- Insert a triple into a graph, set semantics (§11.1 note: "Placing multiple equal triples
    into the same graph has the same effect as placing it into the graph only once"). -/
def Graph.insert (g : Graph) (t : Triple) : Graph := if t ∈ g then g else g ++ [t]

theorem Graph.insert_idem (g : Graph) (t : Triple) : (g.insert t).insert t = g.insert t := by
  unfold Graph.insert
  by_cases h : t ∈ g
  · simp [h]
  · simp [h]

theorem Graph.mem_insert (g : Graph) (t u : Triple) : u ∈ g.insert t ↔ u ∈ g ∨ u = t := by
  unfold Graph.insert
  by_cases h : t ∈ g
  · simp only [h, ite_true]
    constructor
    · intro hu; exact Or.inl hu
    · intro hu; cases hu with
      | inl hu => exact hu
      | inr hu => subst hu; exact h
  · simp [h]

/-- Appendix A (SPARQL) "RDF dataset": one default graph and named graphs (IRI, graph).
    §9.1 Scope of blank nodes: a blank node identifier inside graph `g` denotes a blank node
    that is local to `g`; the same identifier in two graphs denotes two distinct blank nodes.
    Keeping graphs as separate triple lists realises this scoping. -/
structure Dataset where
  dflt : Graph
  named : List (String × Graph)
  deriving Repr

def Dataset.empty : Dataset := ⟨[], []⟩

/-- Add a triple to the named graph `n`, creating it first if absent (§11.1 "If the output
    dataset does not contain a named graph with that IRI, create it first"). -/
def addNamed : List (String × Graph) → String → Triple → List (String × Graph)
  | [], n, t => [(n, [t])]
  | (m, g) :: rest, n, t => if m = n then (m, g.insert t) :: rest else (m, g) :: addNamed rest n t

def Dataset.addDefault (d : Dataset) (t : Triple) : Dataset := { d with dflt := d.dflt.insert t }
def Dataset.addToNamed (d : Dataset) (n : String) (t : Triple) : Dataset :=
  { d with named := addNamed d.named n t }

/-- Every named graph of the dataset is non-empty. -/
def Dataset.NoEmptyNamed (d : Dataset) : Prop := ∀ p ∈ d.named, p.2 ≠ []

theorem Graph.insert_ne_nil (g : Graph) (t : Triple) : g.insert t ≠ [] := by
  unfold Graph.insert
  by_cases h : t ∈ g
  · simp only [h, ite_true]; intro hg; subst hg; simp at h
  · simp [h]

theorem addNamed_noEmpty (l : List (String × Graph)) (n : String) (t : Triple)
    (h : ∀ p ∈ l, p.2 ≠ []) : ∀ p ∈ addNamed l n t, p.2 ≠ [] := by
  induction l with
  | nil => intro p hp; simp [addNamed] at hp; subst hp; simp
  | cons hd tl ih =>
    intro p hp
    unfold addNamed at hp
    by_cases hm : hd.1 = n
    · simp only [hm, ite_true, List.mem_cons] at hp
      cases hp with
      | inl hp => subst hp; exact Graph.insert_ne_nil _ _
      | inr hp => exact h p (List.mem_cons_of_mem _ hp)
    · simp only [hm, ite_false, List.mem_cons] at hp
      cases hp with
      | inl hp => subst hp; exact h hd (List.mem_cons_self ..)
      | inr hp => exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hp

/-! ## §1.1 Namespaces, §4.1 and Appendix B: the R2RML vocabulary -/

def rrNs : String := "http://www.w3.org/ns/r2rml#"
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNs : String := "http://www.w3.org/2000/01/rdf-schema#"
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
def rr (l : String) : String := rrNs ++ l
def xsd (l : String) : String := xsdNs ++ l
def rdfType : String := rdfNs ++ "type"

/-- §4.1 / B.1 "R2RML classes" (12 classes). -/
inductive RrClass where
  | TriplesMap | LogicalTable | R2RMLView | BaseTableOrView | TermMap | SubjectMap
  | PredicateMap | ObjectMap | GraphMap | PredicateObjectMap | RefObjectMap | Join
  deriving DecidableEq, Repr

def RrClass.all : List RrClass :=
  [.TriplesMap, .LogicalTable, .R2RMLView, .BaseTableOrView, .TermMap, .SubjectMap,
   .PredicateMap, .ObjectMap, .GraphMap, .PredicateObjectMap, .RefObjectMap, .Join]

def RrClass.localName : RrClass → String
  | .TriplesMap => "TriplesMap" | .LogicalTable => "LogicalTable" | .R2RMLView => "R2RMLView"
  | .BaseTableOrView => "BaseTableOrView" | .TermMap => "TermMap" | .SubjectMap => "SubjectMap"
  | .PredicateMap => "PredicateMap" | .ObjectMap => "ObjectMap" | .GraphMap => "GraphMap"
  | .PredicateObjectMap => "PredicateObjectMap" | .RefObjectMap => "RefObjectMap"
  | .Join => "Join"

def RrClass.iri (c : RrClass) : String := rr c.localName

/-- §4.1 subclass statements: "rr:LogicalTable ... has two subclasses: rr:R2RMLView ...
    rr:BaseTableOrView"; "rr:TermMap ... has four subclasses: rr:SubjectMap, rr:PredicateMap,
    rr:ObjectMap, rr:GraphMap". Pairs (sub, super). -/
def subClassAxioms : List (RrClass × RrClass) :=
  [(.R2RMLView, .LogicalTable), (.BaseTableOrView, .LogicalTable),
   (.SubjectMap, .TermMap), (.PredicateMap, .TermMap), (.ObjectMap, .TermMap),
   (.GraphMap, .TermMap)]

/-- B.2 property table: "Property | Represents | Context | Cardinality" (25 properties).
    `max = none` is ∞; `dep = true` is the "!" mark ("cardinality ... may depend on the
    presence or absence of other properties").  The rows rr:graphMap, rr:objectMap,
    rr:predicateMap and rr:subjectMap have empty Context/Cardinality cells in the
    published table; they are recorded with `context = ""` and cardinality `none`. -/
structure RrProperty where
  localName : String
  represents : String
  context : String
  card : Option (Nat × Option Nat × Bool)
  deriving DecidableEq, Repr

def RrProperty.iri (p : RrProperty) : String := rr p.localName

def rrProperties : List RrProperty :=
  [ ⟨"child", "child column", "join condition", some (1, some 1, false)⟩,
    ⟨"class", "class IRI", "subject map", some (0, none, false)⟩,
    ⟨"column", "column name", "column-valued term map", some (1, some 1, false)⟩,
    ⟨"datatype", "specified datatype", "term map", some (0, some 1, true)⟩,
    ⟨"constant", "constant value", "constant-valued term map", some (1, some 1, false)⟩,
    ⟨"graph", "constant shortcut property", "subject map, predicate-object map",
      some (0, none, false)⟩,
    ⟨"graphMap", "graph map", "", none⟩,
    ⟨"inverseExpression", "inverse expression", "term map", some (0, some 1, true)⟩,
    ⟨"joinCondition", "join condition", "referencing object map", some (0, none, false)⟩,
    ⟨"language", "specified language tag", "term map", some (0, some 1, true)⟩,
    ⟨"logicalTable", "logical table", "triples map", some (1, some 1, false)⟩,
    ⟨"object", "constant shortcut property", "predicate-object map", some (1, none, false)⟩,
    ⟨"objectMap", "object map, referencing object map", "", none⟩,
    ⟨"parent", "parent column", "join condition", some (1, some 1, false)⟩,
    ⟨"parentTriplesMap", "parent triples map", "referencing object map",
      some (1, some 1, false)⟩,
    ⟨"predicate", "constant shortcut property", "predicate-object map",
      some (1, none, false)⟩,
    ⟨"predicateMap", "predicate map", "", none⟩,
    ⟨"predicateObjectMap", "predicate-object map", "triples map", some (0, none, false)⟩,
    ⟨"sqlQuery", "SQL query", "R2RML view", some (1, some 1, false)⟩,
    ⟨"sqlVersion", "SQL version identifier", "R2RML view", some (0, none, false)⟩,
    ⟨"subject", "constant shortcut property", "triples map", some (0, some 1, false)⟩,
    ⟨"subjectMap", "subject map", "", none⟩,
    ⟨"tableName", "table or view name", "SQL base table or view", some (1, some 1, false)⟩,
    ⟨"template", "string template", "template-valued term map", some (1, some 1, false)⟩,
    ⟨"termType", "term type", "term map", some (0, some 1, true)⟩ ]

/-- B.3 "Other Terms": (term, denotes, used with property). -/
def rrOtherTerms : List (String × String × String) :=
  [("defaultGraph", "default graph", "graph"), ("SQL2008", "Core SQL 2008", "sqlVersion"),
   ("IRI", "IRI", "termType"), ("BlankNode", "blank node", "termType"),
   ("Literal", "literal", "termType")]

/-- §4.1 "The R2RML vocabulary is the set of IRIs defined in this specification that start
    with the rr: namespace IRI": classes, properties and other terms. -/
def rrVocabulary : List String :=
  RrClass.all.map RrClass.iri ++ rrProperties.map RrProperty.iri ++
  rrOtherTerms.map (fun x => rr x.1)

theorem rrVocabulary_size : rrVocabulary.length = 12 + 25 + 5 := by decide

/-! ## §4 Execution environment (PARAMETERS) and §5 SQL -/

/-- §10.2 SQL datatypes: the predefined Core SQL 2008 types named in §10.2, plus `other` for
    vendor-specific / user-defined types (which fall back on "cast to string"). -/
inductive SqlType where
  | character | characterVarying | characterLargeObject
  | nationalCharacter | nationalCharacterVarying | nationalCharacterLargeObject
  | binary | binaryVarying | binaryLargeObject
  | numeric | decimal | smallint | integer | bigint
  | float | real | doublePrecision | boolean | date | time | timestamp | interval
  | other (name : String)
  deriving DecidableEq, Repr

/-- §10.2 step 2 "character string type (in Core SQL 2008: CHARACTER, CHARACTER VARYING,
    CHARACTER LARGE OBJECT, NATIONAL CHARACTER, NATIONAL CHARACTER VARYING, NATIONAL
    CHARACTER LARGE OBJECT)". -/
def SqlType.isCharacterString : SqlType → Bool
  | .character | .characterVarying | .characterLargeObject
  | .nationalCharacter | .nationalCharacterVarying | .nationalCharacterLargeObject => true
  | _ => false

/-- §10.2 natural-mapping table, one row per SQL datatype: `none` = not listed in the table,
    `some none` = listed with RDF datatype "undefined" (INTERVAL), `some (some dt)` = listed
    with RDF datatype `dt`.  The informative "lexical transformation" column is realised
    by the `lexicalForm` parameter of `SqlValueEnv`. -/
def naturalTableRow : SqlType → Option (Option String)
  | .binary | .binaryVarying | .binaryLargeObject => some (some (xsd "hexBinary"))
  | .numeric | .decimal => some (some (xsd "decimal"))
  | .smallint | .integer | .bigint => some (some (xsd "integer"))
  | .float | .real | .doublePrecision => some (some (xsd "double"))
  | .boolean => some (some (xsd "boolean"))
  | .date => some (some (xsd "date"))
  | .time => some (some (xsd "time"))
  | .timestamp => some (some (xsd "dateTime"))
  | .interval => some none
  | _ => none

/-- §10.2 "The natural RDF datatype corresponding to a SQL datatype is the value of the RDF
    datatype column in the row corresponding to the SQL datatype in the table above."
    `none` when the type has no row or the row says "undefined". -/
def naturalRdfDatatype (dt : SqlType) : Option String := (naturalTableRow dt).getD none

/-- The RDF datatypes of the §10.2 table (used by §10.3 "validatable RDF datatypes"). -/
def naturalTableDatatypes : List String :=
  [xsd "hexBinary", xsd "decimal", xsd "integer", xsd "double", xsd "boolean", xsd "date",
   xsd "time", xsd "dateTime"]

/-- PARAMETER: SQL data values and the implementation-dependent conversions of §10.
    `V` is the carrier of non-NULL SQL data values (NULL is `none : Option V`).
    * `typeOf`: §10.2 step 1 "Let dt be the SQL datatype of the SQL data value".
    * `castToString`: §10.2 "Cast to string is an implementation-dependent function that
      maps SQL data values to equivalent Unicode strings. It is undefined for ..." (`none` =
      undefined).  For character-string values it is the value itself (hypothesis
      `CharIsString` below).
    * `lexicalForm`: for values whose type is listed in the table, the lexical form the
      implementation chooses ("may be any lexical form that represents the same value").
    * `canonicalLexical`: the XSD canonical lexical representation of the value.
    * `sameValue`: equality of values in the value space of the target RDF datatype.
    * `quoteAndEscape`: §7.7 "quoted and escaped data value" (an SQL `<literal>`). -/
structure SqlValueEnv (V : Type) where
  typeOf : V → SqlType
  castToString : V → Option String
  lexicalForm : V → String
  canonicalLexical : V → String
  sameValue : V → V → Bool
  quoteAndEscape : V → String
  /-- §10.2 "R2RML extensions that handle vendor-specific or user-defined datatypes beyond
      those of Core SQL 2008 are expected to behave as if the table above contained additional
      rows that associate the SQL datatypes with appropriate RDF-compatible datatypes".
      PARAMETER: the RDF datatype of an extension row for a SQL datatype that has no row in
      the §10.2 table (`none` = no extension row; default: no extensions). -/
  extensionRow : SqlType → Option String := fun _ => none

namespace SqlValueEnv
variable {V : Type} (E : SqlValueEnv V)

/-- The §10.2 table extended by the extension rows: a Core SQL 2008 row wins; character
    string types never get an extension row (step 2 handles them first). -/
def tableRow (dt : SqlType) : Option (Option String) :=
  match naturalTableRow dt with
  | some r => some r
  | none => if dt.isCharacterString then none else (E.extensionRow dt).map some

/-- §10.2 natural RDF datatype in the presence of extension rows. -/
def naturalRdfDatatypeE (dt : SqlType) : Option String := (E.tableRow dt).getD none

/-- Without extension rows, `naturalRdfDatatypeE` is the table's `naturalRdfDatatype`. -/
theorem naturalRdfDatatypeE_noExt (h : ∀ t, E.extensionRow t = none) (dt : SqlType) :
    E.naturalRdfDatatypeE dt = naturalRdfDatatype dt := by
  unfold naturalRdfDatatypeE tableRow naturalRdfDatatype
  cases hr : naturalTableRow dt with
  | some r => rfl
  | none => simp [h]

/-- §10.2 hypothesis "the choice MUST be made so that given a target RDF datatype and value,
    the same lexical form is chosen consistently". -/
def Consistent : Prop :=
  ∀ v w, E.naturalRdfDatatypeE (E.typeOf v) = E.naturalRdfDatatypeE (E.typeOf w) →
    (E.naturalRdfDatatypeE (E.typeOf v)).isSome → E.sameValue v w = true →
    E.lexicalForm v = E.lexicalForm w

/-- §10.2 "The canonical lexical representation [XMLSCHEMA2] MAY be chosen"; §10.2 natural
    RDF lexical form "SHOULD be chosen" canonical. -/
def ChoosesCanonical : Prop := ∀ v, E.lexicalForm v = E.canonicalLexical v

/-- Assumption implicit in §10.2 step 2: for a character-string value, cast to string is
    defined and returns "the SQL data value". -/
def CharIsString : Prop := ∀ v, (E.typeOf v).isCharacterString = true → (E.castToString v).isSome
end SqlValueEnv

/-- Reasons for which §10 leaves a result undefined (not data errors in the sense of §4.3). -/
inductive Undef where
  | intervalUndefined          -- §10.2 table: INTERVAL "undefined"
  | castUndefined (t : SqlType) -- §10.2 "It is undefined for the following kinds ..."
  | unknownColumn (c : String) -- a column name that does not exist in the row (MUST in §6)
  | invalidTemplate (t : String)
  | invalidTermType (t : String)
  | notATerm (why : String)
  | sql (msg : String)
  deriving DecidableEq, Repr

/-- §4.3 "Data errors": the two listed conditions. -/
inductive DataError where
  | invalidIRI (s : String)            -- "A term map with term type rr:IRI results in the
                                       --  generation of an invalid IRI."
  | illTyped (lex : String) (dt : String) -- "... produces an ill-typed literal"
  deriving DecidableEq, Repr

/-- §10.2 "The natural RDF literal corresponding to a SQL data value", parametrised by the
    lexical-form choice `lex` (so that the canonical variant can share the steps). -/
def naturalRdfLiteralWith {V : Type} (E : SqlValueEnv V) (lex : V → String) (v : V) :
    Except Undef Term :=
  -- step 1
  let dt := E.typeOf v
  -- step 2: character string type → plain literal, lexical form = the SQL data value
  if dt.isCharacterString then
    match E.castToString v with
    | some s => .ok (.plain s none)
    | none => .error (.castUndefined dt)
  else
    -- step 3: listed in the table (or in an extension row, §10.2 last paragraph)
    match E.tableRow dt with
    | some (some rdfDt) => .ok (.typed (lex v) rdfDt)
    | some none => .error .intervalUndefined
    -- step 4: otherwise, plain literal of the value cast to string
    | none =>
      match E.castToString v with
      | some s => .ok (.plain s none)
      | none => .error (.castUndefined dt)

/-- Review correction (NRDB-O9): binary types have a row in the §10.2 table (xsd:hexBinary),
    so the "cast to string ... undefined for ... binary types" clause is never reached for
    them: the natural RDF literal of a binary value is always defined. -/
theorem naturalRdfLiteralWith_binary {V : Type} (E : SqlValueEnv V) (lex : V → String) (v : V)
    (h : E.typeOf v = .binary ∨ E.typeOf v = .binaryVarying ∨ E.typeOf v = .binaryLargeObject) :
    naturalRdfLiteralWith E lex v = .ok (.typed (lex v) (xsd "hexBinary")) := by
  rcases h with h | h | h <;>
    simp [naturalRdfLiteralWith, h, SqlType.isCharacterString, SqlValueEnv.tableRow, naturalTableRow]

/-- §10.2 natural RDF literal (implementation's lexical-form choice). -/
def naturalRdfLiteral {V : Type} (E : SqlValueEnv V) (v : V) : Except Undef Term :=
  naturalRdfLiteralWith E E.lexicalForm v

def lexOf : Except Undef Term → Except Undef String
  | .ok t => match t.lexicalForm? with
    | some l => .ok l
    | none => .error (.notATerm "natural RDF literal is not a literal")
  | .error e => .error e

/-- §10.2 "The natural RDF lexical form corresponding to a SQL data value is the lexical form
    of its corresponding natural RDF literal" (the SHOULD-canonical constraint is the
    `ChoosesCanonical` hypothesis). -/
def naturalRdfLexicalForm {V : Type} (E : SqlValueEnv V) (v : V) : Except Undef String :=
  lexOf (naturalRdfLiteral E v)

/-- §10.2 "The canonical RDF lexical form ... the canonical lexical representation MUST be
    chosen." -/
def canonicalRdfLexicalForm {V : Type} (E : SqlValueEnv V) (v : V) : Except Undef String :=
  lexOf (naturalRdfLiteralWith E E.canonicalLexical v)

theorem natural_eq_canonical_of_choosesCanonical {V : Type} (E : SqlValueEnv V)
    (h : E.ChoosesCanonical) (v : V) : naturalRdfLexicalForm E v = canonicalRdfLexicalForm E v := by
  have : E.lexicalForm = E.canonicalLexical := funext h
  simp [naturalRdfLexicalForm, canonicalRdfLexicalForm, naturalRdfLiteral, this]

/-- PARAMETER (§10.3, XSD): "validatable RDF datatypes" and XSD lexical spaces. -/
structure XsdEnv where
  validatable : String → Bool
  inLexicalSpace : String → String → Bool   -- datatype IRI → lexical form → member?

/-- §10.3 hypothesis "The set of validatable RDF datatypes includes all datatypes in the RDF
    datatype column of the table of natural datatype mappings". -/
def XsdEnv.IncludesTable (X : XsdEnv) : Prop := ∀ d ∈ naturalTableDatatypes, X.validatable d = true

/-- §10.3 "A typed literal is ill-typed in R2RML if its datatype IRI denotes a validatable RDF
    datatype and its lexical form is not in the lexical space of the RDF datatype". -/
def XsdEnv.illTyped (X : XsdEnv) (lex dt : String) : Bool :=
  X.validatable dt && !X.inLexicalSpace dt lex

/-- §10.3 "The datatype-override RDF literal corresponding to a SQL data value v and a
    datatype IRI dt, is a typed literal whose lexical form is the natural RDF lexical form
    corresponding to v, and whose datatype IRI is dt. If the typed literal is ill-typed, then
    a data error is raised."  Result: `.ok (.ok t)` a literal, `.ok (.error e)` a data error,
    `.error u` undefined. -/
def datatypeOverrideLiteral (X : XsdEnv) (lex : Except Undef String) (dt : String) :
    Except Undef (Except DataError Term) :=
  match lex with
  | .error u => .error u
  | .ok l => if X.illTyped l dt then .ok (.error (.illTyped l dt)) else .ok (.ok (.typed l dt))

/-! ### §5 SQL identifiers, column names, schema-qualified names -/

/-- PARAMETER: the Unicode character classes of the informative identifier summary in §5
    ("upper-case letter, lower-case letter, title-case letter, modifier letter, other letter,
    or letter number" for the first character; additionally "nonspacing mark, spacing
    combining mark, decimal number, connector punctuation, and formatting code"), and the
    case folding used for case-insensitive regular identifiers. -/
structure IdentClasses where
  isStart : Char → Bool
  isPart : Char → Bool
  toUpper : Char → Char
  /-- PARAMETER: the reserved words of [SQL2] (`<reserved word>`), given in upper case.  A
      `<regular identifier>` must not be a reserved word ([SQL2] 5.2 syntax rule); the list
      is part of ISO/IEC 9075-2, which is not freely available, so it is a parameter
      (default: no reserved words). -/
  isReserved : String → Bool := fun _ => false

/-- ASCII instance: letters start; letters, digits and `_` (connector punctuation) continue. -/
def asciiIdentClasses : IdentClasses :=
  { isStart := Char.isAlpha, isPart := fun c => c.isAlphanum || c == '_', toUpper := Char.toUpper }

/-- §5 "SQL identifiers can be delimited identifiers (with double quotes), or regular
    identifiers." -/
inductive SqlIdent where
  | regular (s : String)
  | delimited (body : String)
  deriving DecidableEq, Repr

/-- Body of a delimited identifier: "A double-quote character inside a delimited identifier
    is escaped by appending a second double-quote character." -/
def unescapeDelimited : List Char → Option (List Char)
  | [] => some []
  | '"' :: '"' :: rest => ('"' :: ·) <$> unescapeDelimited rest
  | '"' :: _ => none
  | c :: rest => (c :: ·) <$> unescapeDelimited rest

/-- §5 SQL identifier syntax (informative summary of `<identifier>` in [SQL2]), plus the
    [SQL2] rule that a regular identifier is not a reserved word (compared in upper case;
    the word list is the parameter `C.isReserved`). -/
def parseIdent (C : IdentClasses) (s : String) : Option SqlIdent :=
  match s.toList with
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: inner => (fun b => SqlIdent.delimited (String.ofList b)) <$> unescapeDelimited inner.reverse
    | _ => none
  | c :: rest =>
    if C.isStart c && rest.all C.isPart && !C.isReserved (String.ofList (s.toList.map C.toUpper))
    then some (.regular s) else none
  | [] => none

/-- §5 "Regular identifiers are case-insensitive.  Delimited identifiers are case-sensitive."
    and "all-upper-case delimited and undelimited identifiers are equivalent": a regular
    identifier is compared via its upper-case form, a delimited one via its body. -/
def SqlIdent.normal (C : IdentClasses) : SqlIdent → String
  | .regular s => String.ofList (s.toList.map C.toUpper)
  | .delimited b => b

/-- §5 "A column name ... MUST be a valid SQL identifier". -/
def isValidIdent (C : IdentClasses) (s : String) : Bool := (parseIdent C s).isSome

/-- §5 "When comparing identifiers for equality, the comparison rules of [SQL2] MUST be used"
    (as summarised informatively in §5). Invalid identifiers are never equal. -/
def identEq (C : IdentClasses) (a b : String) : Bool :=
  match parseIdent C a, parseIdent C b with
  | some x, some y => x.normal C == y.normal C
  | _, _ => false

/-- Split a string on `.` outside double quotes (dots may occur inside delimited
    identifiers). -/
def splitDots : List Char → Bool → List Char → List String → List String
  | [], _, cur, acc => acc ++ [String.ofList cur.reverse]
  | '"' :: rest, q, cur, acc => splitDots rest (!q) ('"' :: cur) acc
  | '.' :: rest, false, cur, acc => splitDots rest false [] (acc ++ [String.ofList cur.reverse])
  | c :: rest, q, cur, acc => splitDots rest q (c :: cur) acc

/-- §5.1 "A schema-qualified name is a sequence of one, two or three valid SQL identifiers,
    separated by the dot character". Returns (catalog?, schema?, table). -/
def parseSchemaQualified (C : IdentClasses) (s : String) :
    Option (Option String × Option String × String) :=
  let parts := splitDots s.toList false [] []
  if parts.all (isValidIdent C) then
    match parts with
    | [t] => some (none, none, t)
    | [sc, t] => some (none, some sc, t)
    | [ca, sc, t] => some (some ca, some sc, t)
    | _ => none
  else none

/-- §5.1 "If no catalog or schema is specified, then the default catalog and default schema
    of the SQL connection are assumed." -/
def resolveSchemaQualified (defaultCatalog defaultSchema : String)
    (q : Option String × Option String × String) : String × String × String :=
  (q.1.getD defaultCatalog, q.2.1.getD defaultSchema, q.2.2)

/-! ### SQL queries and the SQL connection (PARAMETER) -/

/-- The SQL query strings R2RML builds, kept as syntax so that a connection can be given
    by an evaluator; `render` produces the exact text of the specification. -/
inductive SqlQuery where
  /-- §5.1 effective SQL query of a SQL base table or view: `SELECT * FROM {table}` -/
  | selectStarFrom (table : String)
  /-- §5.2 effective SQL query of an R2RML view: the value of `rr:sqlQuery` -/
  | text (q : String)
  /-- §8 joint SQL query without join condition: `SELECT * FROM ({child-query}) AS tmp` -/
  | selectFromTmp (child : SqlQuery)
  /-- §8 joint SQL query with join conditions -/
  | joint (child parent : SqlQuery) (conds : List (String × String))
  /-- §7.7 `SELECT * FROM ({query}) AS tmp WHERE {expr}` -/
  | selectWhere (q : SqlQuery) (expr : String)
  deriving DecidableEq, Repr

/-- The SQL text of a query, exactly as the specification spells it.  §8: "WHERE
    child.{child-column1}=parent.{parent-column1} AND child.{child-column2}=... AND ...".
    White space and line breaks are normalised to single spaces. -/
def SqlQuery.render : SqlQuery → String
  | .selectStarFrom t => "SELECT * FROM " ++ t
  | .text q => q
  | .selectFromTmp c => "SELECT * FROM (" ++ c.render ++ ") AS tmp"
  | .joint c p conds =>
    "SELECT * FROM (" ++ c.render ++ ") AS child, (" ++ p.render ++ ") AS parent WHERE " ++
      " AND ".intercalate (conds.map fun (a, b) => "child." ++ a ++ "=parent." ++ b)
  | .selectWhere q e => "SELECT * FROM (" ++ q.render ++ ") AS tmp WHERE " ++ e

/-- A tabular SQL query result: column names (as SQL identifiers) and rows. -/
structure ResultSet (V : Type) where
  columns : List String
  rows : List (List (Option V))
  deriving Repr

/-- PARAMETER §4 "A SQL connection to the input database ... configured with a default
    catalog and default schema".  `exec` evaluates a query; how the connection is
    established is out of scope (§4). -/
structure SqlConnection (V : Type) where
  exec : SqlQuery → Except String (ResultSet V)
  defaultCatalog : String
  defaultSchema : String

/-- §5 "A logical table row is a row in a logical table": its column names and values. -/
structure Row (V : Type) where
  columns : List String
  values : List (Option V)
  deriving Repr

/-- Data value of the column named `c` in a row (lookup by SQL identifier equality).
    `none` = no such column; `some none` = NULL. -/
def Row.get {V : Type} (C : IdentClasses) (r : Row V) (c : String) : Option (Option V) :=
  match (r.columns.zip r.values).find? (fun p => identEq C c p.1) with
  | some p => some p.2
  | none => none

/-- §11.1 "the logical table row derived by taking the first n columns of row". -/
def Row.take {V : Type} (r : Row V) (n : Nat) : Row V := ⟨r.columns.take n, r.values.take n⟩
/-- §11.1 "taking all but the first n columns of row". -/
def Row.drop {V : Type} (r : Row V) (n : Nat) : Row V := ⟨r.columns.drop n, r.values.drop n⟩

def ResultSet.toRows {V : Type} (rs : ResultSet V) : List (Row V) :=
  rs.rows.map fun vs => ⟨rs.columns, vs⟩

/-- §5.2 "The result of the query execution MUST NOT have duplicate column names." -/
def noDuplicateColumns (C : IdentClasses) : List String → Bool
  | [] => true
  | c :: cs => !cs.any (identEq C c) && noDuplicateColumns C cs

/-! ### §7.3 IRI-safe version of a string (PARAMETER with an RFC 3987 instance) -/

/-- RFC 3987 `ucschar` (saved copy of RFC 3987, §2.2). -/
def isUcschar (n : Nat) : Bool :=
  (0xA0 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
  (n ≥ 0x10000 && n ≤ 0xEFFFD && n % 0x10000 ≤ 0xFFFD &&
    !(n / 0x10000 == 0xE && n % 0x10000 < 0x1000))

/-- RFC 3987 `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`. -/
def isIunreserved (c : Char) : Bool :=
  (c.isAlpha && c.toNat < 128) || (c.isDigit) || c == '-' || c == '.' || c == '_' || c == '~' ||
  isUcschar c.toNat

def hexUpper (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- RFC 3986 percent-encoding of one octet (upper-case hex digits). -/
def pctOctet (b : UInt8) : String :=
  "%" ++ (hexUpper (b.toNat / 16)).toString ++ (hexUpper (b.toNat % 16)).toString

/-- §7.3 "The IRI-safe version of a string is obtained by applying the following
    transformation to any character that is not in the iunreserved production in [RFC3987]:
    Convert the character to a sequence of one or more octets using UTF-8 [RFC3629];
    Percent-encode each octet [RFC3986]". -/
def iriSafe (s : String) : String :=
  String.join (s.toList.map fun c =>
    if isIunreserved c then c.toString
    else String.join ((String.utf8EncodeChar c).map pctOctet))

/-! ### PARAMETER: IRI validity, language tags -/

/-- PARAMETER: RFC 3987 syntax checks (§4 "valid IRI", §11.2 "valid absolute IRI") and
    BCP 47 language-tag validity (§7.5).  IRI parsing is not transcribed. -/
structure SyntaxEnv where
  isValidIRI : String → Bool
  isAbsoluteIRI : String → Bool
  isLanguageTag : String → Bool

/-- An approximate instance used in the examples: an absolute IRI is a `scheme ":"` prefix
    (RFC 3986 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`) followed by characters
    none of which is a space, control, `<>"{}|\^\``.  This is NOT RFC 3987; it only serves
    the worked examples. -/
def approxAbsoluteIRI (s : String) : Bool :=
  let forbidden : Char → Bool := fun c =>
    c.toNat ≤ 0x20 || c == '<' || c == '>' || c == '"' || c == '{' || c == '}' || c == '|' ||
    c == '\\' || c == '^' || c == '`'
  match splitChar ':' s.toList with
  | sch :: _ :: _ =>
    match sch with
    | c :: cs => c.isAlpha && cs.all (fun d => d.isAlphanum || d == '+' || d == '-' || d == '.')
        && !s.toList.any forbidden
    | [] => false
  | _ => false

/-- Approximate BCP 47 check: 1–8 letters, then `-`-separated 1–8 alphanumerics. -/
def approxLanguageTag (s : String) : Bool :=
  match splitChar '-' s.toList with
  | first :: rest => first.length ≥ 1 && first.length ≤ 8 && first.all Char.isAlpha &&
      rest.all (fun p => p.length ≥ 1 && p.length ≤ 8 && p.all Char.isAlphanum)
  | [] => false

def approxSyntax : SyntaxEnv := ⟨approxAbsoluteIRI, approxAbsoluteIRI, approxLanguageTag⟩

/-- §4 "The base IRI MUST be a valid IRI. It SHOULD NOT contain question mark (“?”) or hash
    (“#”) characters and SHOULD end in a slash (“/”) character." (MUST, SHOULD) -/
def baseIRIMust (S : SyntaxEnv) (b : String) : Bool := S.isValidIRI b
def baseIRIShould (b : String) : Bool :=
  !b.toList.contains '?' && !b.toList.contains '#' && strEndsWith b "/"

/-- §4 sufficient conditions under which concatenation and RFC 3986 §5.2 resolution agree:
    base has no `?`/`#`, ends in `/`; relative IRI does not start with `/` and has no `.` or
    `..` path segments.  RFC 3986 §5.2 resolution is transcribed in `R2rml/Resolve.lean`;
    the equivalence is checked there on cases, not proved in general. -/
def concatEqualsResolution (b rel : String) : Bool :=
  baseIRIShould b && !strStartsWith rel "/" &&
  !(splitChar '/' rel.toList).any (fun seg => seg == ['.'] || seg == ['.', '.'])

end Owl2Verify.SemWeb.Full.R2rml
