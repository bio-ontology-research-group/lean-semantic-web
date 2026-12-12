import Owl2Verify.SemWeb.Full.ProvN.Parser

/-!
  Owl2Verify.SemWeb.Full.ProvN.Abstract

  PROV-N (W3C Recommendation 30 April 2013): from concrete syntax to the abstract PROV-DM
  statements, following the "constituent ↦ non-terminal" tables that follow every production
  of §3, and the prose requirements of PROV-N that the grammar does not express:
  * §2.4/§2.5: omitted optionals and the marker `-` mean "not available"; an omitted attribute
    list and `[]` are equivalent (Examples 8, 9, 10);
  * §3.7.5 Table 2: the "at least one of ... MUST be present" rules;
  * §3.2.2-§3.6.1: Revision, Quotation, PrimarySource, Person, Organization, SoftwareAgent,
    Plan, Bundle, Collection, EmptyCollection are expressed by `prov:type` values;
  * §3.7.1/§3.7.4/§3.4.1: prefix declarations, scoping, mapping of qualified names to IRIs;
  * §5: the predicate of an extensibility expression has a non-empty prefix;
  * §3.7.3: convenience notations are sugar for typed literals;
  * Table 1 and erratum n-1: predeclared prefixes `prov` and `xsd`;
  * §6: media type registration.

  The PROV-DM statement types are re-typed here (copied in spirit from
  `Owl2Verify/SemWeb/Full/Prov/Dm.lean`, not imported, as the brief requires).
-/

namespace Owl2Verify.SemWeb.Full.ProvN

/-! ## Table 1, namespaces -/

/-- Table 1 "prov | http://www.w3.org/ns/prov#". -/
def provNamespace : String := "http://www.w3.org/ns/prov#"

/-- Table 1 as published: "xsd | http://www.w3.org/2000/10/XMLSchema#". -/
def xsdNamespaceAsPublished : String := "http://www.w3.org/2000/10/XMLSchema#"

/-- Erratum n-1 ("wrong namespace for xsd"): the xsd namespace is
http://www.w3.org/2001/XMLSchema#.  This corrected value is the one used below. -/
def xsdNamespace : String := "http://www.w3.org/2001/XMLSchema#"

/-- Shorthands for names in the `prov` and `xsd` namespaces. -/
def provQ (l : String) : QName := ⟨some "prov", l⟩
def xsdQ (l : String) : QName := ⟨some "xsd", l⟩

/-- Rendering of a qualified name as written (`p:l` or `l`). -/
def QName.render (q : QName) : String :=
  match q.pfx with
  | some p => p ++ ":" ++ q.localPart
  | none => q.localPart

/-! ## Values (§3.7.3) -/

/-- A PROV-DM value: lexical form, datatype, optional language tag. -/
structure Value where
  lexical : String
  datatype : QName
  lang : Option String
deriving DecidableEq, Repr

/-- §3.7.3 "The non terminals STRING_LITERAL, INT_LITERAL, and QUALIFIED_NAME_LITERAL are
syntactic sugar for quoted strings with datatype xsd:string, xsd:int, and prov:QUALIFIED_NAME
respectively."  A language-tagged STRING_LITERAL keeps datatype xsd:string and its tag. -/
def Literal.toValue : Literal → Value
  | .typed s dt => ⟨s, dt, none⟩
  | .str s l => ⟨s, xsdQ "string", l⟩
  | .int i => ⟨i, xsdQ "int", none⟩
  | .qnLit q => ⟨q.render, provQ "QUALIFIED_NAME", none⟩

/-- An attribute-value pair of PROV-DM. -/
abbrev Attrs := List (QName × Value)

/-- §2.5 "Lack of attributes can be equivalently expressed by omitting the list, or by using an
empty list": both map to `[]`. -/
def attrsOf : OptionalAttributeValuePairs → Attrs
  | none => []
  | some ps => ps.map (fun p => (p.attr, p.value.toValue))

/-- §2.4 the marker `-` "indicate[s] that a particular term is not available". -/
def IdOrMarker.toOption : IdOrMarker → Option QName
  | .id q => some q
  | .marker => none

/-- Time or marker to an optional time. -/
def TimeOrMarker.toOption : TimeOrMarker → Option String
  | .time t => some t
  | .marker => none

/-- [10] optionalIdentifier: absent or `-` both mean "no identifier" (Example 9). -/
def optId : OptionalIdentifier → Option QName
  | none => none
  | some x => x.toOption

/-! ## The PROV-DM statements (abstract syntax) -/

/-- The PROV-DM types and relations, with the constituents listed in the PROV-N mapping
tables (§3.1.1-§3.6.2): optional constituents are `Option`, attributes a list. -/
inductive Stmt where
  | entity (id : QName) (attrs : Attrs)
  | activity (id : QName) (startTime endTime : Option String) (attrs : Attrs)
  | generation (id : Option QName) (entity : QName) (activity : Option QName)
      (time : Option String) (attrs : Attrs)
  | usage (id : Option QName) (activity : QName) (entity : Option QName)
      (time : Option String) (attrs : Attrs)
  | communication (id : Option QName) (informed informant : QName) (attrs : Attrs)
  | start (id : Option QName) (activity : QName) (trigger starter : Option QName)
      (time : Option String) (attrs : Attrs)
  | «end» (id : Option QName) (activity : QName) (trigger ender : Option QName)
      (time : Option String) (attrs : Attrs)
  | invalidation (id : Option QName) (entity : QName) (activity : Option QName)
      (time : Option String) (attrs : Attrs)
  | derivation (id : Option QName) (generatedEntity usedEntity : QName)
      (activity generation usage : Option QName) (attrs : Attrs)
  | agent (id : QName) (attrs : Attrs)
  | attribution (id : Option QName) (entity agent : QName) (attrs : Attrs)
  | association (id : Option QName) (activity : QName) (agent plan : Option QName)
      (attrs : Attrs)
  | delegation (id : Option QName) (delegate responsible : QName) (activity : Option QName)
      (attrs : Attrs)
  | influence (id : Option QName) (influencee influencer : QName) (attrs : Attrs)
  | alternate (alternate1 alternate2 : QName)
  | specialization (specificEntity generalEntity : QName)
  | membership (collection entity : QName)
deriving DecidableEq, Repr

/-- Unzip an optional pair. -/
def unzip2 {α β : Type} : Option (α × β) → Option α × Option β
  | none => (none, none)
  | some (a, b) => (some a, some b)

/-- The mapping tables of §3 ("how each constituent of a PROV-DM X maps to a PROV-N syntax
element"), constituent by constituent.  Extensibility expressions have no PROV-DM counterpart
("As PROV provides no definition for these expressions, PROV compliant implementations MAY
ignore these expressions", §5): `none`. -/
def Expression.toStmt : Expression → Option Stmt
  | .entity id a => some (.entity id (attrsOf a))
  | .activity id t a =>
      let (st, et) := unzip2 t
      some (.activity id (st.bind TimeOrMarker.toOption) (et.bind TimeOrMarker.toOption) (attrsOf a))
  | .generation oid e r a =>
      let (x, t) := unzip2 r
      some (.generation (optId oid) e (x.bind IdOrMarker.toOption) (t.bind TimeOrMarker.toOption)
        (attrsOf a))
  | .usage oid act r a =>
      let (x, t) := unzip2 r
      some (.usage (optId oid) act (x.bind IdOrMarker.toOption) (t.bind TimeOrMarker.toOption)
        (attrsOf a))
  | .start oid act r a =>
      let (e, rest) := unzip2 r
      let (s, t) := unzip2 rest
      some (.start (optId oid) act (e.bind IdOrMarker.toOption) (s.bind IdOrMarker.toOption)
        (t.bind TimeOrMarker.toOption) (attrsOf a))
  | .end oid act r a =>
      let (e, rest) := unzip2 r
      let (s, t) := unzip2 rest
      some (.end (optId oid) act (e.bind IdOrMarker.toOption) (s.bind IdOrMarker.toOption)
        (t.bind TimeOrMarker.toOption) (attrsOf a))
  | .invalidation oid e r a =>
      let (x, t) := unzip2 r
      some (.invalidation (optId oid) e (x.bind IdOrMarker.toOption)
        (t.bind TimeOrMarker.toOption) (attrsOf a))
  | .communication oid a2 a1 a => some (.communication (optId oid) a2 a1 (attrsOf a))
  | .agent id a => some (.agent id (attrsOf a))
  | .association oid act r a =>
      let (ag, pl) := unzip2 r
      some (.association (optId oid) act (ag.bind IdOrMarker.toOption)
        (pl.bind IdOrMarker.toOption) (attrsOf a))
  | .attribution oid e ag a => some (.attribution (optId oid) e ag (attrsOf a))
  | .delegation oid ag2 ag1 r a =>
      some (.delegation (optId oid) ag2 ag1 (r.bind IdOrMarker.toOption) (attrsOf a))
  | .derivation oid e2 e1 r a =>
      let (x, rest) := unzip2 r
      let (g, u) := unzip2 rest
      some (.derivation (optId oid) e2 e1 (x.bind IdOrMarker.toOption)
        (g.bind IdOrMarker.toOption) (u.bind IdOrMarker.toOption) (attrsOf a))
  | .influence oid e2 e1 a => some (.influence (optId oid) e2 e1 (attrsOf a))
  | .alternate x y => some (.alternate x y)
  | .specialization x y => some (.specialization x y)
  | .membership x y => some (.membership x y)
  | .extensibility _ => none

/-- Parse one expression straight to PROV-DM. -/
def parseStmt (s : String) : Option Stmt := (parseExpression s).bind Expression.toStmt

/-- Parse a sequence of expressions to PROV-DM statements (extensibility expressions are
dropped, as §5 permits). -/
def parseStmts (s : String) : Option (List Stmt) :=
  (parseExpressions s).map (fun es => es.filterMap Expression.toStmt)

/-! ## §3.7.5 Table 2: additional semantic rules -/

/-- The attribute list counts as present when non-empty (§2.5: an empty list is equivalent to
an omitted one). -/
def present (a : Attrs) : Bool := !a.isEmpty

/-- §3.7.5 Table 2, one row per production:
* Generation: "At least one of id, activity, time, and attributes MUST be present."
* Usage: "At least one of id, entity, time, and attributes MUST be present"
* Start: "At least one of id, trigger, starter, time, and attributes MUST be present"
* End: "At least one of id, trigger, ender, time, and attributes MUST be present"
* Invalidation: "At least one of id, activity, time, and attributes MUST be present"
* Association: "At least one of id, agent, plan, and attributes MUST be present"
All other statements are unconstrained. -/
def Stmt.table2Ok : Stmt → Bool
  | .generation id _ a t ats => id.isSome || a.isSome || t.isSome || present ats
  | .usage id _ e t ats => id.isSome || e.isSome || t.isSome || present ats
  | .start id _ tr st t ats => id.isSome || tr.isSome || st.isSome || t.isSome || present ats
  | .end id _ tr en t ats => id.isSome || tr.isSome || en.isSome || t.isSome || present ats
  | .invalidation id _ a t ats => id.isSome || a.isSome || t.isSome || present ats
  | .association id _ ag pl ats => id.isSome || ag.isSome || pl.isSome || present ats
  | _ => true

/-! ## Reserved attributes and type values (§3.7.2, §3.7.3.1) -/

/-- §3.7.2 "The reserved attributes in the PROV namespace are the following": prov:label,
prov:location, prov:role, prov:type, prov:value. -/
def reservedAttributes : List QName :=
  ["label", "location", "role", "type", "value"].map provQ

/-- §3.7.3.1 "The reserved type values in the PROV namespace are the following": prov:Bundle,
prov:Collection, prov:EmptyCollection, prov:Organization, prov:Person, prov:Plan,
prov:PrimarySource, prov:Quotation, prov:Revision, prov:SoftwareAgent. -/
def reservedTypeValues : List QName :=
  ["Bundle", "Collection", "EmptyCollection", "Organization", "Person", "Plan",
   "PrimarySource", "Quotation", "Revision", "SoftwareAgent"].map provQ

/-- The attributes of a statement. -/
def Stmt.attrs : Stmt → Attrs
  | .entity _ a | .activity _ _ _ a | .generation _ _ _ _ a | .usage _ _ _ _ a
  | .communication _ _ _ a | .start _ _ _ _ _ a | .end _ _ _ _ _ a | .invalidation _ _ _ _ a
  | .derivation _ _ _ _ _ _ a | .agent _ a | .attribution _ _ _ a | .association _ _ _ _ a
  | .delegation _ _ _ _ a | .influence _ _ _ a => a
  | .alternate _ _ | .specialization _ _ | .membership _ _ => []

/-- `prov:type='prov:T'`: the attribute prov:type with a QUALIFIED_NAME value `prov:T`
(the convenience form of §3.2.2: "'prov:Revision' is convenienceNotation to denote a
QUALIFIED_NAME literal"). -/
def Stmt.hasProvType (s : Stmt) (t : String) : Bool :=
  s.attrs.any (fun (k, v) => k == provQ "type" && v == (Literal.qnLit (provQ t)).toValue)

/-- §3.2.2 "a Revision MUST be expressed as a derivationExpression with attribute
prov:type='prov:Revision'". -/
def Stmt.isRevision : Stmt → Bool
  | s@(.derivation ..) => s.hasProvType "Revision"
  | _ => false

/-- §3.2.3 Quotation: derivation with prov:type='prov:Quotation'. -/
def Stmt.isQuotation : Stmt → Bool
  | s@(.derivation ..) => s.hasProvType "Quotation"
  | _ => false

/-- §3.2.4 PrimarySource: "a PrimarySource MUST be expressed as a derivationExpression with
attribute prov:type='prov:Primary-Source'" (the text's spelling; the list of §3.7.3.1 and
Example 22 use prov:PrimarySource; see Observations).  The parameter selects the spelling. -/
def Stmt.isPrimarySource (spelling : String := "PrimarySource") : Stmt → Bool
  | s@(.derivation ..) => s.hasProvType spelling
  | _ => false

/-- §3.3.1 Person / Organization / SoftwareAgent: agentExpression with the prov:type. -/
def Stmt.isAgentOfType (t : String) : Stmt → Bool
  | s@(.agent ..) => s.hasProvType t
  | _ => false

/-- §3.3.3 Plan, §3.4.2 Bundle, §3.6.1 Collection / EmptyCollection: entityExpression with
the prov:type. -/
def Stmt.isEntityOfType (t : String) : Stmt → Bool
  | s@(.entity ..) => s.hasProvType t
  | _ => false

/-! ## Qualified names occurring in syntax trees -/

/-- The qualified names of a literal (datatype, or the name inside a QUALIFIED_NAME_LITERAL). -/
def Literal.qnames : Literal → List QName
  | .typed _ dt => [dt]
  | .qnLit q => [q]
  | _ => []

/-- The qualified names of an optional attribute list. -/
def attrsQNames : OptionalAttributeValuePairs → List QName
  | none => []
  | some ps => ps.flatMap (fun p => p.attr :: p.value.qnames)

/-- Qualified name of an identifier-or-marker. -/
def IdOrMarker.qnames : IdOrMarker → List QName
  | .id q => [q]
  | .marker => []

/-- Qualified name of an optional identifier. -/
def optIdQNames : OptionalIdentifier → List QName
  | none => []
  | some x => x.qnames

mutual
/-- Qualified names in an extensibility argument (recursively). -/
def ExtArg.qnames : ExtArg → List QName
  | .idm x => x.qnames
  | .lit l => l.qnames
  | .time _ => []
  | .expr q oid args ats => q :: optIdQNames oid ++ extArgsQNames args ++ attrsQNames ats
  | .braceTuple args => extArgsQNames args
  | .parenTuple args => extArgsQNames args
/-- Qualified names in a list of extensibility arguments. -/
def extArgsQNames : List ExtArg → List QName
  | [] => []
  | a :: as => a.qnames ++ extArgsQNames as
end

/-- Qualified names in an optional pair group. -/
def optPairQNames : Option (IdOrMarker × IdOrMarker) → List QName
  | none => []
  | some (x, y) => x.qnames ++ y.qnames

/-- All qualified names written in an expression (identifiers, attributes, datatypes,
qualified-name literals, extensibility predicates). -/
def Expression.qnames : Expression → List QName
  | .entity id a | .agent id a => id :: attrsQNames a
  | .activity id _ a => id :: attrsQNames a
  | .generation oid e r a | .invalidation oid e r a | .usage oid e r a =>
      optIdQNames oid ++ e :: (match r with | some (x, _) => x.qnames | none => []) ++ attrsQNames a
  | .start oid x r a | .end oid x r a =>
      optIdQNames oid ++ x :: (match r with | some (e, s, _) => e.qnames ++ s.qnames | none => [])
        ++ attrsQNames a
  | .communication oid x y a | .attribution oid x y a | .influence oid x y a =>
      optIdQNames oid ++ [x, y] ++ attrsQNames a
  | .association oid x r a => optIdQNames oid ++ x :: optPairQNames r ++ attrsQNames a
  | .delegation oid x y r a =>
      optIdQNames oid ++ [x, y] ++ (match r with | some z => z.qnames | none => []) ++ attrsQNames a
  | .derivation oid x y r a =>
      optIdQNames oid ++ [x, y] ++
        (match r with | some (p, g, u) => p.qnames ++ g.qnames ++ u.qnames | none => []) ++
        attrsQNames a
  | .alternate x y | .specialization x y | .membership x y => [x, y]
  | .extensibility e => e.name :: optIdQNames e.oid ++ extArgsQNames e.args ++ attrsQNames e.attrs

/-- §5 "the predicate MUST be a qualifiedName with a non-empty prefix". -/
def Expression.extPrefixOk : Expression → Bool
  | .extensibility e => e.name.pfx.isSome
  | _ => true

/-- The PROV-N prose requirements on a single expression: the predicate of an extensibility
expression is prefixed (§5) and the Table 2 rules hold (§3.7.5). -/
def Expression.wf (e : Expression) : Bool :=
  e.extPrefixOk && (match e.toStmt with | some s => s.table2Ok | none => true)

/-! ## Namespaces (§3.7.1, §3.7.4, §3.4.1) -/

/-- A namespace environment: bindings of a prefix (`none` for the default namespace) to an
IRI; the first binding wins. -/
abbrev Env := List (Option String × String)

/-- Bindings introduced by namespace declarations. -/
def NamespaceDeclaration.binding : NamespaceDeclaration → Option String × String
  | .pfx p i => (some p, i)
  | .default i => (none, i)

/-- The bindings of an optional set of declarations. -/
def declsEnv : Option NamespaceDeclarations → Env
  | none => []
  | some ds => ds.map NamespaceDeclaration.binding

/-- Table 1: the prefixes `prov` and `xsd` are bound without declaration (with the corrected
xsd namespace of erratum n-1).  The text "the prefix MUST refer to a namespace declared in a
namespace declaration" together with "MUST NOT declare prefixes prov and xsd" leaves no other
reading (see Observations). -/
def predeclared : Env := [(some "prov", provNamespace), (some "xsd", xsdNamespace)]

/-- §3.7.4 "The scope of a prefix-namespace declaration directly occurring in a document is the
document including the bundles it contains but excluding those bundles that re-declare this
prefix." -/
def documentEnv (d : Document) : Env := declsEnv d.namespaces ++ predeclared

/-- §3.7.4 "The scope of a prefix-namespace declaration directly occurring in a bundle is the
bundle itself"; §3.4.1 "Each identifier occurring in a bundle, including the bundle identifier
itself, MUST be interpreted with respect to the namespace declarations of that bundle, or if
the identifier's prefix is not declared in the bundle, with respect to the namespace
declarations in the document." -/
def bundleEnv (d : Document) (b : Bundle) : Env := declsEnv b.namespaces ++ documentEnv d

/-- Lookup of a prefix (`none` = default namespace). -/
def Env.lookup (env : Env) (p : Option String) : Option String :=
  (env.find? (fun (k, _) => k == p)).map (·.2)

/-- §3.7.1: the IRI of a qualified name: "concatenating the namespace denoted [by] its
PN_PREFIX to the local name PN_LOCAL, whose \-escaped characters have been unescaped"; "In the
absence of prefix, the qualified name belongs to the default namespace."  `none` if the prefix
(or the default namespace) is not declared. -/
def QName.toIRI (env : Env) (q : QName) : Option String :=
  (env.lookup q.pfx).map (· ++ String.ofList (unescapeLocal q.localPart.toList))

/-- §3.7.1 "If a prefix occurs in a qualified name, the prefix MUST refer to a namespace
declared in a namespace declaration"; an unprefixed name needs a default namespace. -/
def QName.resolves (env : Env) (q : QName) : Bool := (q.toIRI env).isSome

/-- The prefixes declared by a set of declarations (`none` for `default`). -/
def NamespaceDeclarations.prefixes (ds : NamespaceDeclarations) : List (Option String) :=
  ds.map (·.binding.1)

/-- No duplicates in a list. -/
def nodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a :: as => !as.contains a && nodupB as

/-- §3.7.4 "A set of namespace declarations namespaceDeclarations MUST NOT re-declare the same
prefix." and "A namespace declaration namespaceDeclaration MUST NOT declare prefixes prov and
xsd". -/
def NamespaceDeclarations.wf (ds : NamespaceDeclarations) : Bool :=
  nodupB ds.prefixes && !ds.prefixes.contains (some "prov") && !ds.prefixes.contains (some "xsd")

/-- Optional declarations are well formed. -/
def optDeclsWf : Option NamespaceDeclarations → Bool
  | none => true
  | some ds => ds.wf

/-- A bundle is well formed in its document: its declarations obey §3.7.4, every qualified
name in it (including the bundle identifier) resolves in the bundle scope, and every
expression obeys §3.7.5 and §5. -/
def Bundle.wf (d : Document) (b : Bundle) : Bool :=
  optDeclsWf b.namespaces && (b.id.resolves (bundleEnv d b)) &&
  b.expressions.all (fun e => e.wf && (e.qnames.all (QName.resolves (bundleEnv d b))))

/-- A document satisfies every prose MUST of PROV-N that is about syntax: well-formed
declarations, resolvable qualified names, Table 2 rules, prefixed extensibility predicates. -/
def Document.wf (d : Document) : Bool :=
  optDeclsWf d.namespaces &&
  d.expressions.all (fun e => e.wf && (e.qnames.all (QName.resolves (documentEnv d)))) &&
  d.bundles.all (Bundle.wf d)

/-- A PROV-N document text is acceptable: it matches [1] and satisfies `Document.wf`. -/
def acceptDocument (s : String) : Bool :=
  match parseDocument s with
  | some d => d.wf
  | none => false

/-! ## The abstract document -/

/-- A PROV-DM bundle: identifier and descriptions (§3.4.1 mapping table: id ↦ identifier,
descriptions ↦ expression, namespaceDeclaration ↦ namespaceDeclarations). -/
structure DMBundle where
  id : QName
  env : Env
  descriptions : List Stmt
deriving DecidableEq, Repr

/-- A PROV-DM document: environment, toplevel descriptions, bundles. -/
structure DMDocument where
  env : Env
  descriptions : List Stmt
  bundles : List DMBundle
deriving DecidableEq, Repr

/-- From the syntax tree of a document to the abstract document (extensibility expressions
are ignored, §5 "MAY ignore"). -/
def Document.toDM (d : Document) : DMDocument :=
  ⟨documentEnv d, d.expressions.filterMap Expression.toStmt,
   d.bundles.map (fun b => ⟨b.id, bundleEnv d b, b.expressions.filterMap Expression.toStmt⟩)⟩

/-! ## §5 Extensibility conformance, §1.2 normative sections -/

/-- §5 "PROV-N compliant parsers MUST be able to parse expressions matching the
extensibilityExpression production": a recogniser `accepts` is compliant when it accepts every
string matching [49]. -/
def CompliantForExtensibility (accepts : String → Bool) : Prop :=
  ∀ s, ((decodeUEscapes s.toList).bind (runAll extensibilityExpression)).isSome → accepts s = true

/-- §1.2 "all sections of this document are normative, except Appendix A, Appendix B, and
Appendix C.2"; "Text in boxes labeled 'Example' is informative"; "the separate file grouping
all productions for convenience of programmers ... is informative". -/
def informativeParts : List String :=
  ["Appendix A", "Appendix B", "Appendix C.2", "Examples", "grammar.txt"]

/-! ## §6 Media type -/

/-- §6 media type registration, as data. -/
structure MediaType where
  typeName : String
  subtypeName : String
  requiredCharset : String
  fileExtension : String
  macFileType : String
  magic : String
deriving DecidableEq, Repr

/-- §6 "The media type of PROV-N is text/provenance-notation. The content encoding of PROV-N
content is UTF-8."; "charset — the value of charset MUST always be UTF-8"; File extension
".provn"; Macintosh file type "TEXT"; magic: "the strings 'document' near the beginning". -/
def provnMediaType : MediaType :=
  ⟨"text", "provenance-notation", "UTF-8", ".provn", "TEXT", "document"⟩

/-- A media type parameter list is acceptable for PROV-N: a charset parameter, if given, is
UTF-8 (case-insensitively, as for charset names). -/
def charsetOk (params : List (String × String)) : Bool :=
  params.all (fun (k, v) => k.toLower != "charset" || v.toUpper == "UTF-8")

/-- §6 "There are no constructs in the PROV-N Syntax to change the Base IRI": no production
mentions a base; the keywords of the grammar are exactly the following. -/
def keywords : List String :=
  ["document", "endDocument", "bundle", "endBundle", "prefix", "default", "entity", "activity",
   "wasGeneratedBy", "used", "wasInformedBy", "wasStartedBy", "wasEndedBy", "wasInvalidatedBy",
   "wasDerivedFrom", "agent", "wasAttributedTo", "wasAssociatedWith", "actedOnBehalfOf",
   "wasInfluencedBy", "alternateOf", "specializationOf", "hadMember"]

theorem no_base_keyword : !keywords.contains "base" && !keywords.contains "BASE" = true := by
  decide

end Owl2Verify.SemWeb.Full.ProvN
