import Owl2Verify.SemWeb.Full.ProvN.Lexical

/-!
  Owl2Verify.SemWeb.Full.ProvN.Syntax

  PROV-N (W3C Recommendation 30 April 2013): the concrete syntax trees of every nonterminal
  production [1]-[51], one constructor or field per grammar symbol, so that the tree records
  exactly what was written (optional groups, `-` markers, an empty versus an absent attribute
  list).  The parser is in `ProvN/Parser.lean`, the mapping to PROV-DM in `ProvN/Abstract.lean`.
-/

namespace Owl2Verify.SemWeb.Full.ProvN

/-- PROV-N [11] identifierOrMarker ::= ( identifier | "-" ), and likewise [33]-[37]
(eIdentifierOrMarker, aIdentifierOrMarker, agIdentifierOrMarker, gIdentifierOrMarker,
uIdentifierOrMarker), which differ only in the role of the identifier. -/
inductive IdOrMarker where
  | id (q : QName)
  | marker
deriving DecidableEq, Repr

/-- PROV-N [8] timeOrMarker ::= ( time | "-" ); [44] time ::= DATETIME (the lexical form). -/
inductive TimeOrMarker where
  | time (t : String)
  | marker
deriving DecidableEq, Repr

/-- PROV-N [40] literal ::= typedLiteral | convenienceNotation;
[41] typedLiteral ::= STRING_LITERAL "%%" datatype; [42] datatype ::= QUALIFIED_NAME;
[43] convenienceNotation ::= STRING_LITERAL (LANGTAG)? | INT_LITERAL | QUALIFIED_NAME_LITERAL;
[61] QUALIFIED_NAME_LITERAL ::= "'" QUALIFIED_NAME "'".
String contents are stored with ECHAR escapes decoded. -/
inductive Literal where
  | typed (s : String) (datatype : QName)
  | str (s : String) (langTag : Option String)
  | int (lexical : String)
  | qnLit (q : QName)
deriving DecidableEq, Repr

/-- PROV-N [6] attributeValuePair ::= attribute "=" literal; [39] attribute ::= QUALIFIED_NAME -/
structure AttributeValuePair where
  attr : QName
  value : Literal
deriving DecidableEq, Repr

/-- PROV-N [4] optionalAttributeValuePairs ::= ( "," "[" attributeValuePairs "]" )? and
[5] attributeValuePairs ::= ( | attributeValuePair ( "," attributeValuePair )* ).
`none` = the group is absent; `some []` = `, []`. -/
abbrev OptionalAttributeValuePairs := Option (List AttributeValuePair)

/-- PROV-N [10] optionalIdentifier ::= ( identifierOrMarker ";" )?  (`none` = absent). -/
abbrev OptionalIdentifier := Option IdOrMarker

/-- PROV-N [50] extensibilityArgument ::= ( identifierOrMarker | literal | time |
extensibilityExpression | extensibilityTuple ), with [51] extensibilityTuple ::= "{" arg ( ","
arg )* "}" | "(" arg ( "," arg )* ")" as the two tuple constructors, and [49]
extensibilityExpression ::= QUALIFIED_NAME "(" optionalIdentifier extensibilityArgument ( ","
extensibilityArgument )* optionalAttributeValuePairs ")" as `expr`. -/
inductive ExtArg where
  | idm (x : IdOrMarker)
  | lit (l : Literal)
  | time (t : String)
  | expr (name : QName) (oid : OptionalIdentifier) (args : List ExtArg)
      (attrs : OptionalAttributeValuePairs)
  | braceTuple (args : List ExtArg)
  | parenTuple (args : List ExtArg)
deriving Repr

/-- PROV-N [49] extensibilityExpression (top level). -/
structure ExtensibilityExpression where
  name : QName
  oid : OptionalIdentifier
  args : List ExtArg
  attrs : OptionalAttributeValuePairs
deriving Repr

/-- PROV-N [2] expression, one constructor per alternative, in the order of [2]; the fields
follow the right-hand side of the corresponding production:
* [3] entityExpression ::= "entity" "(" identifier optionalAttributeValuePairs ")"
* [7] activityExpression ::= "activity" "(" identifier ( "," timeOrMarker "," timeOrMarker )?
  optionalAttributeValuePairs ")"
* [9] generationExpression ::= "wasGeneratedBy" "(" optionalIdentifier eIdentifier ( ","
  aIdentifierOrMarker "," timeOrMarker )? optionalAttributeValuePairs ")"
* [12] usageExpression ::= "used" "(" optionalIdentifier aIdentifier ( "," eIdentifierOrMarker
  "," timeOrMarker )? optionalAttributeValuePairs ")"
* [14] startExpression ::= "wasStartedBy" "(" optionalIdentifier aIdentifier ( ","
  eIdentifierOrMarker "," aIdentifierOrMarker "," timeOrMarker )? optionalAttributeValuePairs ")"
* [15] endExpression: as [14] with "wasEndedBy"
* [16] invalidationExpression ::= "wasInvalidatedBy" "(" optionalIdentifier eIdentifier ( ","
  aIdentifierOrMarker "," timeOrMarker )? optionalAttributeValuePairs ")"
* [13] communicationExpression ::= "wasInformedBy" "(" optionalIdentifier aIdentifier ","
  aIdentifier optionalAttributeValuePairs ")"
* [18] agentExpression ::= "agent" "(" identifier optionalAttributeValuePairs ")"
* [20] associationExpression ::= "wasAssociatedWith" "(" optionalIdentifier aIdentifier ( ","
  agIdentifierOrMarker "," eIdentifierOrMarker )? optionalAttributeValuePairs ")"
* [19] attributionExpression ::= "wasAttributedTo" "(" optionalIdentifier eIdentifier ","
  agIdentifier optionalAttributeValuePairs ")"
* [21] delegationExpression ::= "actedOnBehalfOf" "(" optionalIdentifier agIdentifier ","
  agIdentifier ( "," aIdentifierOrMarker )? optionalAttributeValuePairs ")"
* [17] derivationExpression ::= "wasDerivedFrom" "(" optionalIdentifier eIdentifier ","
  eIdentifier ( "," aIdentifierOrMarker "," gIdentifierOrMarker "," uIdentifierOrMarker )?
  optionalAttributeValuePairs ")"
* [22] influenceExpression ::= "wasInfluencedBy" "(" optionalIdentifier eIdentifier ","
  eIdentifier optionalAttributeValuePairs ")"
* [24] alternateExpression ::= "alternateOf" "(" eIdentifier "," eIdentifier ")"
* [25] specializationExpression ::= "specializationOf" "(" eIdentifier "," eIdentifier ")"
* [26] membershipExpression ::= "hadMember" "(" cIdentifier "," eIdentifier ")"
* [49] extensibilityExpression
The role-specific identifier nonterminals [27]-[32] (eIdentifier ... cIdentifier ::=
identifier) are all `QName`. -/
inductive Expression where
  | entity (id : QName) (attrs : OptionalAttributeValuePairs)
  | activity (id : QName) (times : Option (TimeOrMarker × TimeOrMarker))
      (attrs : OptionalAttributeValuePairs)
  | generation (oid : OptionalIdentifier) (entity : QName)
      (rest : Option (IdOrMarker × TimeOrMarker)) (attrs : OptionalAttributeValuePairs)
  | usage (oid : OptionalIdentifier) (activity : QName)
      (rest : Option (IdOrMarker × TimeOrMarker)) (attrs : OptionalAttributeValuePairs)
  | start (oid : OptionalIdentifier) (activity : QName)
      (rest : Option (IdOrMarker × IdOrMarker × TimeOrMarker)) (attrs : OptionalAttributeValuePairs)
  | «end» (oid : OptionalIdentifier) (activity : QName)
      (rest : Option (IdOrMarker × IdOrMarker × TimeOrMarker)) (attrs : OptionalAttributeValuePairs)
  | invalidation (oid : OptionalIdentifier) (entity : QName)
      (rest : Option (IdOrMarker × TimeOrMarker)) (attrs : OptionalAttributeValuePairs)
  | communication (oid : OptionalIdentifier) (informed informant : QName)
      (attrs : OptionalAttributeValuePairs)
  | agent (id : QName) (attrs : OptionalAttributeValuePairs)
  | association (oid : OptionalIdentifier) (activity : QName)
      (rest : Option (IdOrMarker × IdOrMarker)) (attrs : OptionalAttributeValuePairs)
  | attribution (oid : OptionalIdentifier) (entity agent : QName)
      (attrs : OptionalAttributeValuePairs)
  | delegation (oid : OptionalIdentifier) (delegate responsible : QName)
      (rest : Option IdOrMarker) (attrs : OptionalAttributeValuePairs)
  | derivation (oid : OptionalIdentifier) (generatedEntity usedEntity : QName)
      (rest : Option (IdOrMarker × IdOrMarker × IdOrMarker)) (attrs : OptionalAttributeValuePairs)
  | influence (oid : OptionalIdentifier) (influencee influencer : QName)
      (attrs : OptionalAttributeValuePairs)
  | alternate (alternate1 alternate2 : QName)
  | specialization (specificEntity generalEntity : QName)
  | membership (collection entity : QName)
  | extensibility (x : ExtensibilityExpression)
deriving Repr

/-- PROV-N [46] namespaceDeclaration ::= "prefix" PN_PREFIX namespace ([48] namespace ::=
IRI_REF) and [47] defaultNamespaceDeclaration ::= "default" IRI_REF.  IRIs without the angle
brackets. -/
inductive NamespaceDeclaration where
  | pfx (prefix_ : String) (iri : String)
  | default (iri : String)
deriving DecidableEq, Repr

/-- PROV-N [45] namespaceDeclarations ::= ( defaultNamespaceDeclaration | namespaceDeclaration )
(namespaceDeclaration)* : the declarations in order.  `NamespaceDeclarations.shapeOk` states the
shape [45] imposes (non-empty, a default declaration only in first position); the parser only
produces lists of that shape. -/
abbrev NamespaceDeclarations := List NamespaceDeclaration

/-- The shape of [45]: at least one declaration, and `default` only first. -/
def NamespaceDeclarations.shapeOk : NamespaceDeclarations → Bool
  | [] => false
  | _ :: rest => rest.all (fun d => match d with | .pfx _ _ => true | .default _ => false)

/-- PROV-N [23] bundle ::= "bundle" identifier (namespaceDeclarations)? (expression)*
"endBundle" -/
structure Bundle where
  id : QName
  namespaces : Option NamespaceDeclarations
  expressions : List Expression
deriving Repr

/-- PROV-N [1] document ::= "document" (namespaceDeclarations)? (expression)* (bundle)*
"endDocument" -/
structure Document where
  namespaces : Option NamespaceDeclarations
  expressions : List Expression
  bundles : List Bundle
deriving Repr

/-! ## Inventory of the productions -/

/-- The nonterminal and terminal productions of PROV-N, numbered as in the document ([59] is
absent from the normative text; [63], [64] only appear in the informative grammar file). -/
def productionNames : List (Nat × String) :=
  [(1, "document"), (2, "expression"), (3, "entityExpression"),
   (4, "optionalAttributeValuePairs"), (5, "attributeValuePairs"), (6, "attributeValuePair"),
   (7, "activityExpression"), (8, "timeOrMarker"), (9, "generationExpression"),
   (10, "optionalIdentifier"), (11, "identifierOrMarker"), (12, "usageExpression"),
   (13, "communicationExpression"), (14, "startExpression"), (15, "endExpression"),
   (16, "invalidationExpression"), (17, "derivationExpression"), (18, "agentExpression"),
   (19, "attributionExpression"), (20, "associationExpression"), (21, "delegationExpression"),
   (22, "influenceExpression"), (23, "bundle"), (24, "alternateExpression"),
   (25, "specializationExpression"), (26, "membershipExpression"), (27, "eIdentifier"),
   (28, "aIdentifier"), (29, "agIdentifier"), (30, "gIdentifier"), (31, "uIdentifier"),
   (32, "cIdentifier"), (33, "eIdentifierOrMarker"), (34, "aIdentifierOrMarker"),
   (35, "agIdentifierOrMarker"), (36, "gIdentifierOrMarker"), (37, "uIdentifierOrMarker"),
   (38, "identifier"), (39, "attribute"), (40, "literal"), (41, "typedLiteral"),
   (42, "datatype"), (43, "convenienceNotation"), (44, "time"), (45, "namespaceDeclarations"),
   (46, "namespaceDeclaration"), (47, "defaultNamespaceDeclaration"), (48, "namespace"),
   (49, "extensibilityExpression"), (50, "extensibilityArgument"), (51, "extensibilityTuple"),
   (52, "QUALIFIED_NAME"), (53, "PN_LOCAL"), (54, "PN_CHARS_OTHERS"), (55, "PN_CHARS_ESC"),
   (56, "PERCENT"), (57, "HEX"), (58, "STRING_LITERAL"), (60, "INT_LITERAL"),
   (61, "QUALIFIED_NAME_LITERAL"), (62, "DIGIT")]

/-- The normative text has 61 numbered productions, [1]-[62] without [59]. -/
theorem productionNames_count : productionNames.length = 61 ∧
    (productionNames.map (·.1)) = (List.range 63).filter (fun n => n ≠ 0 ∧ n ≠ 59) := by decide

end Owl2Verify.SemWeb.Full.ProvN
