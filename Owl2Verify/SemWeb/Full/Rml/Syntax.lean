import Owl2Verify.SemWeb.Full.Rml.Rdf

/-!
  Owl2Verify.SemWeb.Full.Rml.Syntax

  Part 2: the abstract syntax of RML mappings (what a mapping graph denotes after reading,
  `Graph.lean`), for RML-Core together with the extension points of RML-IO (logical sources and
  targets), RML-CC (gather maps), RML-FNML (function executions, conditions) and RML-star (star
  maps, asserted / non-asserted triples maps); and the execution environment, whose delegated
  parts (reference formulations, natural mappings, RFC 3987 / RFC 3986 / BCP 47 syntax, XSD
  lexical spaces, FnO function implementations) are PARAMETERS.

  Each RML-Core construct is a structure whose fields are exactly the properties the
  specification lists for it.  The extension fields are documented with their module; the
  predicate `TermMap.IsCore` (in `Eval.lean`) singles out pure RML-Core term maps.
-/

namespace Owl2Verify.SemWeb.Full.Rml

/-! ## RML-IO §3 Logical sources and sources -/

/-- RML-IO §3.3 `rml:root`: "rml:CurrentWorkingDirectory ... rml:MappingDirectory ... A string
    Literal: a string describing an absolute path". -/
inductive Root where
  | currentWorkingDirectory
  | mappingDirectory
  | absolute (p : String)
  deriving DecidableEq, Repr

/-- RML-IO §3.2.3 / §4.2.4 encodings: "rml:UTF-8", "rml:UTF-16"; "NOT limited to the listed". -/
inductive Encoding where
  | utf8 | utf16 | other (iri : String)
  deriving DecidableEq, Repr

/-- RML-IO §3.2.2 / §4.2.3 compression formats; "NOT limited to the listed". -/
inductive Compression where
  | none | gzip | zip | tarxz | targz | other (iri : String)
  deriving DecidableEq, Repr

/-- RML-IO §3.2 access description of a Source: the `rml:FilePath` description defined in RML-IO
    §3.3 (`rml:root` optional, `rml:path`), or any other access description (D2RQ database,
    DCAT distribution, SD service, CSVW table, ...): its class IRI and its property values. -/
inductive Access where
  | filePath (root : Option Root) (path : String)
  | other (cls : String) (props : List (String × Term))
  deriving DecidableEq, Repr

/-- RML-IO §3.2 "A Source MUST have ... zero or one rml:encoding ... zero or more rml:null ...
    zero or one rml:compression". -/
structure Source where
  access : Access
  encoding : Option Encoding := none
  nulls : List String := []
  compression : Option Compression := none
  deriving DecidableEq, Repr

/-- RML-IO §3.1.1 reference formulations; `rml:XPath` "with optionally the definition of XML
    namespaces" (`rml:namespacePrefix`, `rml:namespaceURL`). -/
inductive RefFormulation where
  | csv | jsonPath | xpath (namespaces : List (String × String)) | sql2008Query | sql2008Table
  | other (iri : String)
  deriving DecidableEq, Repr

/-- RML-Core §5 iterable / abstract logical source with RML-IO §3.1 logical source:
    "zero or one rml:referenceFormulation", "zero or one rml:iterator" (Core §5), "exactly one
    source (rml:source)" (IO §3.1).  The structure holds exactly the *effective properties* of a
    logical source (Core §9.2): labels and the node name are not represented, so structural
    equality is effective equality (Core Example 17). -/
structure LogicalSource where
  source : Source
  referenceFormulation : Option RefFormulation := none
  iterator : Option String := none
  deriving DecidableEq, Repr

/-! ## RML-IO §4 Logical targets -/

/-- RML-IO §4.2.2 `rml:Mode`. -/
inductive Mode where
  | read | readWrite | write | writeRead | append | appendRead
  deriving DecidableEq, Repr

/-- RML-IO §4.2 Target ("MAY contain" serialization, mode, compression, encoding).  The access
    description reuses `Access` (§4.2.5 "rml:FilePath re-used from the Logical Source"). -/
structure Target where
  access : Access
  mode : Option Mode := none
  compression : Option Compression := none
  encoding : Option Encoding := none
  deriving DecidableEq, Repr

/-- RML-IO §4.1 Logical Target: "rml:target MUST specify how to access the target through an
    rml:Target"; `rml:serialization` (table: domain rml:LogicalTarget, Observation 14). -/
structure LogicalTarget where
  target : Target
  serialization : Option String := none
  deriving DecidableEq, Repr

/-! ## RML-Core §7–§9 with the extension points of CC, FNML and star -/

/-- RML-Core §8.4 term types (with `rml:UnsafeIRI` §8.3.1 note and `rml:UnsafeURI` §12.2). -/
inductive TermType where
  | iri | uri | unsafeIri | unsafeUri | blankNode | literal
  deriving DecidableEq, Repr

/-- RML-CC §5.2.3 range of `rml:gatherAs`: "rdf:Seq, rdf:Bag, rdf:Alt, rdf:List". -/
inductive GatherAs where
  | list | bag | seq | alt
  deriving DecidableEq, Repr

/-- RML-CC §5.2.2 / §5.3 strategies `rml:append` (default) and `rml:cartesianProduct`. -/
inductive Strategy where
  | append | cartesianProduct
  deriving DecidableEq, Repr

mutual
/-- RML-Core §7.1 expression map / §8 term map.  Fields:
    * `expr` — the expression property (`rml:constant` | `rml:reference` | `rml:template`
      (Core §7.1), `rml:functionExecution` with return map (FNML §3, §4.1), `rml:quotedTriplesMap`
      (star §4), or none (blank-node term maps without expression, Core §8.4.2; unnamed gather
      maps, CC §6.2));
    * `termType` — `rml:termType` (Core §8.4), 0 or 1;
    * `languageMap`, `datatypeMap` — Core §8.5, §8.6 ("0 or 1 datatype map or 0 or 1 language
      map", Core §8);
    * `condition` — FNML §4.2 `rml:condition`, 0 or 1;
    * `gather` — CC §5.1.1 gather map properties (`rml:gather`, `rml:gatherAs`,
      `rml:strategy`, `rml:allowEmptyListAndContainer`);
    * `targets` — IO §6 `rml:logicalTarget` values (names of logical targets). -/
inductive TermMap where
  | mk (expr : Expr) (termType : Option TermType) (languageMap : Option TermMap)
       (datatypeMap : Option TermMap) (condition : Option TermMap) (gather : Option Gather)
       (targets : List String)

/-- The expression of an expression map. -/
inductive Expr where
  | none
  | constant (t : Term)
  | reference (r : String)
  | template (t : String)
  /-- FNML §4.1: exactly one `rml:functionExecution`, zero or one `rml:returnMap`. -/
  | function (fe : FunctionExecution) (returnMap : Option TermMap)
  /-- star §4: `rml:quotedTriplesMap` (name of a triples map) and §5 join conditions. -/
  | quoted (triplesMap : String) (joins : List JoinCondition)

/-- FNML §4.3: "exactly one Function Map", "zero or more Input properties"; §4.3.1 an execution
    "can be identified by an IRI" (`name = some iri`) "or a blank node" (`none`). -/
inductive FunctionExecution where
  | mk (name : Option String) (functionMap : TermMap) (inputs : List Input)

/-- FNML §4.4: "exactly one Parameter Map", "exactly one input value map". -/
inductive Input where
  | mk (parameterMap : TermMap) (inputValueMap : TermMap)

/-- RML-Core §9.2 join condition: "exactly one value for each of" `rml:childMap`,
    `rml:parentMap` (expression maps). -/
inductive JoinCondition where
  | mk (childMap : TermMap) (parentMap : TermMap)

/-- CC §5.1.1: exactly one `rml:gather` (non-empty list of term maps, CC §5.2.1, which may be
    gather maps or — CC §7.3 — referencing object maps), exactly one `rml:gatherAs`, zero or one
    `rml:strategy` (default append), `rml:allowEmptyListAndContainer` (default false). -/
inductive Gather where
  | mk (members : List GatherMember) (gatherAs : GatherAs) (strategy : Strategy)
       (allowEmpty : Bool)

inductive GatherMember where
  | termMap (tm : TermMap)
  | refObjectMap (parentTriplesMap : String) (joins : List JoinCondition)
end

namespace TermMap
def expr : TermMap → Expr | .mk e .. => e
def termType : TermMap → Option TermType | .mk _ tt .. => tt
def languageMap : TermMap → Option TermMap | .mk _ _ l .. => l
def datatypeMap : TermMap → Option TermMap | .mk _ _ _ d .. => d
def condition : TermMap → Option TermMap | .mk _ _ _ _ c .. => c
def gather : TermMap → Option Gather | .mk _ _ _ _ _ g _ => g
def targets : TermMap → List String | .mk _ _ _ _ _ _ ts => ts

/-- Smart constructors for the examples. -/
def ofExpr (e : Expr) : TermMap := .mk e none none none none none []
def const (t : Term) : TermMap := ofExpr (.constant t)
def constIRI (s : String) : TermMap := const (.iri s)
def ref (r : String) : TermMap := ofExpr (.reference r)
def tpl (s : String) : TermMap := ofExpr (.template s)
def blank : TermMap := .mk .none (some .blankNode) none none none none []
def withTermType (tm : TermMap) (tt : TermType) : TermMap :=
  match tm with | .mk e _ l d c g ts => .mk e (some tt) l d c g ts
def withLanguageMap (tm : TermMap) (l : TermMap) : TermMap :=
  match tm with | .mk e tt _ d c g ts => .mk e tt (some l) d c g ts
def withDatatypeMap (tm : TermMap) (d : TermMap) : TermMap :=
  match tm with | .mk e tt l _ c g ts => .mk e tt l (some d) c g ts
def withCondition (tm : TermMap) (c : TermMap) : TermMap :=
  match tm with | .mk e tt l d _ g ts => .mk e tt l d (some c) g ts
def withGather (tm : TermMap) (g : Gather) : TermMap :=
  match tm with | .mk e tt l d c _ ts => .mk e tt l d c (some g) ts
def withTargets (tm : TermMap) (ts : List String) : TermMap :=
  match tm with | .mk e tt l d c g _ => .mk e tt l d c g ts
end TermMap

/-- RML-Core §6.1, §6.2, §10: a subject map is a term map with zero or more class IRIs
    (`rml:class`, "MUST be IRIs") and zero or more graph maps. -/
structure SubjectMap where
  tm : TermMap
  classes : List String := []
  graphMaps : List TermMap := []

/-- RML-Core §6.3: object maps are term maps or referencing object maps (§9.1: exactly one
    `rml:parentTriplesMap`, join conditions). -/
inductive ObjectMap where
  | term (tm : TermMap)
  | ref (parentTriplesMap : String) (joins : List JoinCondition)

/-- RML-Core §6.3 predicate-object map: "One or more predicate maps", "One or more object maps
    or referencing object maps"; §10 zero or more graph maps. -/
structure PredicateObjectMap where
  predicateMaps : List TermMap
  objectMaps : List ObjectMap
  graphMaps : List TermMap := []

/-- RML-star §3: a triples map can be a plain `rml:TriplesMap`, an `rml:AssertedTriplesMap` or an
    `rml:NonAssertedTriplesMap`. -/
inductive Assertion where
  | plain | asserted | nonAsserted
  deriving DecidableEq, Repr

/-- RML-Core §6 triples map: "zero or one logical source", "exactly one subject map", "zero or
    more predicate-object map"; §4.1.1 base IRI "defined within the mapping document for each
    Triples Map" (`rml:baseIRI`, Example 5).  `name` is the node naming the triples map (needed
    for `rml:parentTriplesMap` and `rml:quotedTriplesMap` references). -/
structure TriplesMap where
  name : String
  logicalSource : Option LogicalSource := none
  baseIRI : Option String := none
  subjectMap : SubjectMap
  predicateObjectMaps : List PredicateObjectMap := []
  assertion : Assertion := .plain

/-- RML-Core §3.1 "An RML mapping ... consists of one or more triples maps", plus the logical
    targets it declares (IO §6), by name. -/
structure Mapping where
  triplesMaps : List TriplesMap
  logicalTargets : List (String × LogicalTarget) := []

def Mapping.find? (m : Mapping) (n : String) : Option TriplesMap :=
  m.triplesMaps.find? (·.name = n)

/-! ## The execution environment (RML-Core §4.1) and its PARAMETERS -/

/-- PARAMETER (RML-Core §11, delegated to the RML-IO-Registry): the natural mapping of source
    values `V` of a data format.
    * `isNull` — "null, empty or missing value (each data format defines it in RML-IO-Registry)"
      (§12.2); RML-IO §3.2 `rml:null` adds further strings (see `Env.nullStrings`);
    * `lexical` — the natural RDF lexical form (cast to string, §11.1; implementations SHOULD
      apply the XSD canonical mapping);
    * `datatype` — the natural RDF datatype IRI (§11.1);
    * `ofString` — a template value or function string as a value;
    * `ofTerm` — an RDF term used as a value (constant expressions in join conditions, FnO
      `rml:inputValue` constants, FNML §4.4);
    * `toTerm` — RDF term a function result denotes, when the function returns an IRI/literal;
    * `sameValue` — the equality used by join conditions (§9.2);
    * `asBool` — the `xsd:boolean` reading of a value (FNML §4.2 "MUST return an xsd:boolean"). -/
structure DataModel (V : Type) where
  isNull : V → Bool
  lexical : V → String
  datatype : V → String
  ofString : String → V
  ofTerm : Term → V
  sameValue : V → V → Bool
  asBool : V → Option Bool

/-- Assumptions RML-Core makes of the natural mapping of strings. -/
structure DataModel.Lawful {V : Type} (dm : DataModel V) : Prop where
  lexical_ofString : ∀ s, dm.lexical (dm.ofString s) = s
  datatype_ofString : ∀ s, dm.datatype (dm.ofString s) = xsd "string"
  ofString_notNull : ∀ s, dm.isNull (dm.ofString s) = false

/-- PARAMETER: syntax checks the specifications delegate.
    * `isAbsIRI` — "valid absolute IRI [RFC3987]" (§12.2);
    * `isAbsURI` — "valid absolute URI [RFC3986]" (§12.2);
    * `isIRI` — "valid IRI" (§4.1.1 base IRI);
    * `isLangTag` — "well-formed according to [BCP47]" (§8.5);
    * `validatable` — §11.2 "The set of validatable RDF datatypes includes all datatypes in the
      RDF datatype column of Table 1 ... MAY include implementation-defined additional";
    * `inLexicalSpace dt lex` — XSD lexical spaces [XMLSCHEMA11-2]. -/
structure SyntaxEnv where
  isAbsIRI : String → Bool
  isAbsURI : String → Bool
  isIRI : String → Bool
  isLangTag : String → Bool
  validatable : String → Bool
  inLexicalSpace : String → String → Bool

/-- §11.2: the RDF datatype column of Table 1 (§11.3). -/
def table1Datatypes : List String :=
  ["hexBinary", "decimal", "integer", "double", "boolean", "date", "time", "dateTime"].map xsd

/-- The §11.2 requirement on `validatable`: it includes every Table 1 datatype. -/
def SyntaxEnv.ValidatableOk (S : SyntaxEnv) : Prop := ∀ dt ∈ table1Datatypes, S.validatable dt = true

/-- FnO declaration of a function (FNML §5.1): `fno:expects` parameter list and `fno:returns`
    output list. -/
structure FnDecl where
  expects : List String
  returns : List String
  deriving DecidableEq, Repr

/-- The execution environment.  `I` is the type of logical iterations, `V` of source values.
    * `iterations` — PARAMETER: "the set of logical iterations obtained by evaluating the
      logical source of the Triples Map using its declared reference formulation" (Core §12.1);
      access, decompression, decoding and iteration are delegated to RML-IO and its registry;
    * `noSource` — the one logical iteration used by a triples map without logical source (Core
      §6 note: all term maps "produce values irrespective of a logical source");
    * `eval` — PARAMETER: evaluation of a reference expression on a logical iteration under a
      reference formulation (Core §7.1.2), `none` if the expression is not valid;
    * `baseIRI` — the execution-environment base IRI (§4.1, §4.1.1);
    * `fnDecls`, `fnImpl` — PARAMETER: FnO declarations and implementations (FNML §5);
    * `nullStrings` — RML-IO §3.2 `rml:null` values of the logical source's Source. -/
structure Env (I V : Type) where
  dm : DataModel V
  syn : SyntaxEnv
  iterations : LogicalSource → List I
  noSource : I
  eval : Option RefFormulation → I → String → Option (List V)
  baseIRI : Option String := none
  fnDecls : String → Option FnDecl := fun _ => none
  fnImpl : String → List (String × V) → Option (List (String × V)) := fun _ _ => none

end Owl2Verify.SemWeb.Full.Rml
