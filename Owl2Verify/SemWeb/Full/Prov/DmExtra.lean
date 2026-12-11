import Owl2Verify.SemWeb.Full.Prov.Dm
import Owl2Verify.SemWeb.Full.Prov.ConstraintsRules
/-!
  Owl2Verify.SemWeb.Full.Prov.DmExtra

  Completion pass (December 2026) for PROV-DM: the tables that the first pass left out or
  merged (Table 1 of §1.4, Table 2 of §2.1, Table 5 of §5), the value examples of §5.7.3, and the
  lexical grammar of qualified names that PROV-DM delegates to PROV-N ("see
  prov:QUALIFIED_NAME [PROV-N]", §5.7.3), transcribed from PROV-N (W3C Recommendation
  30 April 2013, productions [52]-[57]) and, for the productions PROV-N borrows, from SPARQL 1.0
  (W3C Recommendation 15 January 2008, productions [95], [96], [98], [99]).
-/

namespace Owl2Verify.SemWeb.Full.Prov.Dm

/-! ## §1.4 Table 1 (non-normative): prefixes and namespaces -/

/-- PROV-DM §1.4 Table 1 "Prefix and Namespaces used in this specification", as printed:
prov, xsd, rdf. -/
def table1Namespaces : List NamespaceDecl :=
  [ ⟨"prov", "http://www.w3.org/ns/prov#"⟩,
    ⟨"xsd", "http://www.w3.org/2000/10/XMLSchema#"⟩,
    ⟨"rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"⟩ ]

/-- Erratum dm-1 ("wrong namespace for xsd ... http://www.w3.org/2000/10/XMLSchema# →
http://www.w3.org/2001/XMLSchema#"): Table 1 with the erratum applied. -/
def table1NamespacesErrata : List NamespaceDecl :=
  table1Namespaces.map (fun d => if d.pfx == "xsd" then ⟨"xsd", "http://www.w3.org/2001/XMLSchema#"⟩ else d)

/-- Table 1's prov row is the PROV namespace of §5.7.4; its xsd row is the one erratum dm-1
corrects. -/
theorem table1_prov_row_and_erratum :
    (Namespaces.mk table1Namespaces none).lookup "prov" = some provNamespaceIRI ∧
    (Namespaces.mk table1Namespaces none).lookup "xsd" ≠
      (Namespaces.mk table1NamespacesErrata none).lookup "xsd" ∧
    (xsdDateTime.toIRI ⟨table1NamespacesErrata, none⟩) =
      some "http://www.w3.org/2001/XMLSchema#dateTime" := by decide

/-! ## §2.1 Table 2 (non-normative): core concepts to types and relations -/

/-- Table 2 "Mapping of PROV core concepts to types and relations", second column. -/
inductive TypeOrRelation where
  | type | relation
deriving DecidableEq, Repr

/-- A Table 2 row: concept, "PROV-DM types or relations", Name (as in Figure 1), overview
section. -/
structure Table2Row where
  concept : Concept
  kind : TypeOrRelation
  name : String
  overview : String
deriving DecidableEq, Repr

/-- Table 2, every row. -/
def table2 : List Table2Row :=
  [ ⟨.entity, .type, "Entity", "2.1.1"⟩,
    ⟨.activity, .type, "Activity", "2.1.1"⟩,
    ⟨.agent, .type, "Agent", "2.1.3"⟩,
    ⟨.generation, .relation, "WasGeneratedBy", "2.1.1"⟩,
    ⟨.usage, .relation, "Used", "2.1.1"⟩,
    ⟨.communication, .relation, "WasInformedBy", "2.1.1"⟩,
    ⟨.derivation, .relation, "WasDerivedFrom", "2.1.2"⟩,
    ⟨.attribution, .relation, "WasAttributedTo", "2.1.3"⟩,
    ⟨.association, .relation, "WasAssociatedWith", "2.1.3"⟩,
    ⟨.delegation, .relation, "ActedOnBehalfOf", "2.1.3"⟩ ]

/-- Lower-case the first character (Figure 1 names relations `WasGeneratedBy`; PROV-N and
PROV-O write `wasGeneratedBy`). -/
def decapitalize (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toLower :: cs)

/-- Table 2 lists exactly the core structures (the bold entries of Table 6, `Concept.isCore`),
the three types are the concepts of PROV-N `entity`, `activity`, `agent`, and every Name agrees
with the PROV-O name of Table 10 (relations lower-cased in their first letter). -/
theorem table2_is_core_and_agrees_table10 :
    table2.all (fun r => r.concept.isCore) = true ∧ table2.length = 10 ∧
    (Concept.all.filter Concept.isCore).all (fun c => table2.any (·.concept == c)) = true ∧
    table2.all (fun r => (r.kind == .type) == [Concept.entity, .activity, .agent].contains r.concept)
      = true ∧
    table2.all (fun r => match table10.find? (·.concept == r.concept) with
      | some t => t.provO.head? == some (if r.kind == .type then r.name else decapitalize r.name)
      | none => false) = true := by decide

/-! ## §5 Table 5 (normative, in §5): secondary optional elements of relations -/

/-- A Table 5 cell entry: the subject kind, the kind of the secondary object, the relation, and
the name of the optional element (in parentheses in the table). -/
structure Table5Row where
  subject : ObjKind
  secondary : ObjKind
  rel : Concept
  element : String
deriving DecidableEq, Repr

/-- Table 5 "Secondary optional elements in PROV-DM Relations", every non-empty cell:
Entity/Activity: WasDerivedFrom (activity); Activity/Entity: WasAssociatedWith (plan);
Activity/Activity: WasStartedBy (starter), WasEndedBy (ender); Agent/Activity:
ActedOnBehalfOf (activity).  All other cells are "—". -/
def table5 : List Table5Row :=
  [ ⟨.entity, .activity, .derivation, "activity"⟩,
    ⟨.activity, .entity, .association, "plan"⟩,
    ⟨.activity, .activity, .start, "starter"⟩,
    ⟨.activity, .activity, .end, "ender"⟩,
    ⟨.agent, .activity, .delegation, "activity"⟩ ]

/-- The optional secondary element named in Table 5, read off a description: `some id` when the
element is present.  (One accessor per Table 5 entry, on the §5 structures.) -/
def Statement.table5Element : Statement → Option (Option Identifier)
  | .derivation x => some x.activity
  | .association x => some x.plan
  | .start x => some x.starter
  | .end x => some x.ender
  | .delegation x => some x.activity
  | _ => none

/-- Position of the Table 5 element in the expanded PROV-CONSTRAINTS statement (identifier at
position 0): wasDerivedFrom(id;e2,e1,a,...) 3, wasAssociatedWith(id;a,ag,pl) 3,
wasStartedBy(id;a2,e,a1,t) 3, wasEndedBy(id;a2,e,a1,t) 3, actedOnBehalfOf(id;ag2,ag1,a) 3. -/
def Concept.constraintRel? : Concept → Option Constraints.Rel
  | .derivation => some .wasDerivedFrom
  | .association => some .wasAssociatedWith
  | .start => some .wasStartedBy
  | .end => some .wasEndedBy
  | .delegation => some .actedOnBehalfOf
  | _ => none

def ObjKind.ptype : ObjKind → Constraints.PType
  | .entity => .entity | .activity => .activity | .agent => .agent

/-- Table 5 agrees with Table 4 (the subject column is the subject kind of the relation in
Table 4) and with PROV-CONSTRAINTS Table 1 (the secondary object has the type that the typing
table assigns to argument 3 of the expanded statement). -/
theorem table5_agrees_table4_and_constraints_table1 :
    table5.all (fun r => table4.any (fun t => t.rel == r.rel && t.subject == r.subject)) = true ∧
    table5.all (fun r => match r.rel.constraintRel? with
      | some cr => Constraints.table1.any (fun (r', i, ts) => r' == cr && i == 3 &&
          ts.contains r.secondary.ptype)
      | none => false) = true := by decide

/-- Every relation of Table 5 has its secondary element as an optional field (a description
without it is well formed): checked on PROV-DM Example 37 (association with a plan) and
Example 30 (derivation with an activity). -/
theorem table5_elements_on_examples :
    Statement.table5Element Examples.ex37 = some (some (Examples.ex "wf")) ∧
    Statement.table5Element Examples.ex30 = some (some ⟨none, "a"⟩) ∧
    Statement.table5Element Examples.ex43 = none := by decide

/-! ## §5.7.3 Value: Example 54 -/

/-- Example 54: "the string "abc", the integer number 1, and the IRI "http://example.org/foo"";
"a value of type prov:QUALIFIED_NAME ... "ex:value" %% prov:QUALIFIED_NAME.  Alternatively, the
same value can be expressed using the following convenience notation. 'ex:value'". -/
theorem example54_values :
    Value.str "abc" = ⟨"abc", qn "xsd" "string", none⟩ ∧
    Value.typed "1" (qn "xsd" "integer") ≠ Value.typed "1" (qn "xsd" "string") ∧
    Value.qname (qn "ex" "value") = Value.typed "ex:value" provQualifiedNameDT := by decide

end Owl2Verify.SemWeb.Full.Prov.Dm

/-! ## PROV-N qualified names (delegated by PROV-DM §5.7.3/§5.7.5) -/

namespace Owl2Verify.SemWeb.Full.Prov.ProvN

open Owl2Verify.SemWeb.Full.Prov.Dm

/-- `c` lies in the code point range `[lo-hi]`. -/
def inRange (lo hi : Nat) (c : Char) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

/-- Decimal digit `[0-9]`. -/
def isDigit (c : Char) : Bool := inRange 0x30 0x39 c

/-- SPARQL [95] PN_CHARS_BASE ::= [A-Z] | [a-z] | [#x00C0-#x00D6] | [#x00D8-#x00F6] |
[#x00F8-#x02FF] | [#x0370-#x037D] | [#x037F-#x1FFF] | [#x200C-#x200D] | [#x2070-#x218F] |
[#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] | [#x10000-#xEFFFF] -/
def pnCharsBase (c : Char) : Bool :=
  inRange 0x41 0x5A c || inRange 0x61 0x7A c || inRange 0xC0 0xD6 c || inRange 0xD8 0xF6 c ||
  inRange 0xF8 0x2FF c || inRange 0x370 0x37D c || inRange 0x37F 0x1FFF c ||
  inRange 0x200C 0x200D c || inRange 0x2070 0x218F c || inRange 0x2C00 0x2FEF c ||
  inRange 0x3001 0xD7FF c || inRange 0xF900 0xFDCF c || inRange 0xFDF0 0xFFFD c ||
  inRange 0x10000 0xEFFFF c

/-- SPARQL [96] PN_CHARS_U ::= PN_CHARS_BASE | '_' -/
def pnCharsU (c : Char) : Bool := pnCharsBase c || c == '_'

/-- SPARQL [98] PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] |
[#x203F-#x2040] -/
def pnChars (c : Char) : Bool :=
  pnCharsU c || c == '-' || isDigit c || c.toNat == 0xB7 || inRange 0x300 0x36F c ||
  inRange 0x203F 0x2040 c

/-- SPARQL [99] PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS|'.')* PN_CHARS)? -/
def isPNPrefix (s : List Char) : Bool :=
  match s with
  | [] => false
  | c :: rest => pnCharsBase c &&
      (rest.isEmpty || ((rest.dropLast.all (fun d => pnChars d || d == '.')) &&
        rest.getLast?.all pnChars))

/-- PROV-N [57] HEX ::= [0-9] | [A-F] | [a-f] -/
def isHex (c : Char) : Bool := isDigit c || inRange 0x41 0x46 c || inRange 0x61 0x66 c

/-- PROV-N [55] PN_CHARS_ESC ::= "\" ( "=" | "'" | "(" | ")" | "," | "-" | ":" | ";" | "[" | "]"
| "." ): the characters that may follow the backslash. -/
def escChars : List Char := ['=', '\'', '(', ')', ',', '-', ':', ';', '[', ']', '.']

/-- A lexical unit of a local name: one character, a PROV-N [56] PERCENT `"%" HEX HEX`, or a
PROV-N [55] PN_CHARS_ESC `"\" c`. -/
inductive LUnit where
  | ch (c : Char)
  | pct (h1 h2 : Char)
  | esc (c : Char)
deriving DecidableEq, Repr

/-- Split a local part into units.  `%` and `\` are not characters of any other production, so
the split is unique; `none` when a `%` is not followed by two HEX or a `\` is not followed by an
escapable character. -/
def tokenize : List Char → Option (List LUnit)
  | [] => some []
  | '%' :: h1 :: h2 :: rest =>
      if isHex h1 && isHex h2 then (tokenize rest).map (LUnit.pct h1 h2 :: ·) else none
  | '%' :: _ => none
  | '\\' :: c :: rest => if escChars.contains c then (tokenize rest).map (LUnit.esc c :: ·) else none
  | '\\' :: [] => none
  | c :: rest => (tokenize rest).map (LUnit.ch c :: ·)

/-- PROV-N [54] PN_CHARS_OTHERS ::= "/" | "@" | "~" | "&" | "+" | "*" | "?" | "#" | "$" | "!" |
PERCENT | PN_CHARS_ESC -/
def LUnit.isOthers : LUnit → Bool
  | .ch c => ['/', '@', '~', '&', '+', '*', '?', '#', '$', '!'].contains c
  | .pct _ _ => true
  | .esc _ => true

/-- First unit of PN_LOCAL: `PN_CHARS_U | [0-9] | PN_CHARS_OTHERS`. -/
def LUnit.isFirst (u : LUnit) : Bool :=
  u.isOthers || match u with | .ch c => pnCharsU c || isDigit c | _ => false

/-- Inner unit of PN_LOCAL: `PN_CHARS | "." | PN_CHARS_OTHERS`. -/
def LUnit.isMiddle (u : LUnit) : Bool :=
  u.isOthers || match u with | .ch c => pnChars c || c == '.' | _ => false

/-- Last unit of PN_LOCAL: `PN_CHARS | PN_CHARS_OTHERS`. -/
def LUnit.isLast (u : LUnit) : Bool :=
  u.isOthers || match u with | .ch c => pnChars c | _ => false

/-- PROV-N [53] PN_LOCAL ::= ( PN_CHARS_U | [0-9] | PN_CHARS_OTHERS ) ( ( PN_CHARS | "." |
PN_CHARS_OTHERS )* ( PN_CHARS | PN_CHARS_OTHERS ) )? -/
def isPNLocal (s : List Char) : Bool :=
  match tokenize s with
  | some (u :: rest) => u.isFirst &&
      (rest.isEmpty || (rest.dropLast.all LUnit.isMiddle && rest.getLast?.all LUnit.isLast))
  | _ => false

/-- Positions of `:` in a character list. -/
def colonPositions (s : List Char) : List Nat :=
  (List.range s.length).filter (fun i => s[i]? == some ':')

/-- PROV-N [52] QUALIFIED_NAME ::= ( PN_PREFIX ":" )? PN_LOCAL | PN_PREFIX ":" -/
def isQualifiedName (s : String) : Bool :=
  let cs := s.toList
  isPNLocal cs || (colonPositions cs).any (fun i =>
    isPNPrefix (cs.take i) && (cs.drop (i + 1) == [] || isPNLocal (cs.drop (i + 1))))

/-- Read a PROV-N qualified name into the PROV-DM structure: without a prefix when the whole
string is a PN_LOCAL (a PN_LOCAL has no unescaped `:`), otherwise split at the first `:`
(a PN_PREFIX has no `:`). -/
def parseQualifiedName (s : String) : Option QualifiedName :=
  let cs := s.toList
  if isPNLocal cs then some ⟨none, s⟩
  else match colonPositions cs with
    | i :: _ =>
      if isPNPrefix (cs.take i) && (cs.drop (i + 1) == [] || isPNLocal (cs.drop (i + 1)))
      then some ⟨some (String.ofList (cs.take i)), String.ofList (cs.drop (i + 1))⟩
      else none
    | [] => none

/-- PROV-N §3.7.5: "A PROV-N qualified name QUALIFIED_NAME can be mapped to a valid IRI by
concatenating the namespace denoted [by] its PN_PREFIX to the local name PN_LOCAL, whose
\-escaped characters have been unescaped by dropping the character '\' (backslash)". -/
def unescapeLocal (s : String) : String := String.ofList (s.toList.filter (· != '\\'))

/-- The IRI of a PROV-N qualified name (PROV-DM §5.7.5 plus PROV-N's unescaping). -/
def toIRI (env : Namespaces) (s : String) : Option String :=
  (parseQualifiedName s).bind (fun q => QualifiedName.toIRI env ⟨q.pfx, unescapeLocal q.localName⟩)

/-- PROV-N Example 35: `bbc:`, `bbc:news/`, `bbc:news/world-asia-17507976`, `bbcNews:` are
qualified names. -/
theorem provn_example35 :
    ["bbc:", "bbc:news/", "bbc:news/world-asia-17507976", "bbcNews:"].all isQualifiedName = true
    := by decide

/-- PROV-N Example 36, with its stated IRIs (`default <http://example.org/2/>`,
`prefix ex <http://example.org/1/>`). -/
def env36 : Namespaces := ⟨[⟨"ex", "http://example.org/1/"⟩], some "http://example.org/2/"⟩

theorem provn_example36 :
    toIRI env36 "ex:a" = some "http://example.org/1/a" ∧
    toIRI env36 "ex:a/" = some "http://example.org/1/a/" ∧
    toIRI env36 "ex:a/b" = some "http://example.org/1/a/b" ∧
    toIRI env36 "b" = some "http://example.org/2/b" ∧
    toIRI env36 "ex:1234" = some "http://example.org/1/1234" ∧
    toIRI env36 "4567" = some "http://example.org/2/4567" ∧
    toIRI env36 "c/" = some "http://example.org/2/c/" ∧
    toIRI env36 "ex:/" = some "http://example.org/1//" := by decide

/-- PROV-N Example 37 (\-escaped characters), with its stated IRIs (`prefix ex
<http://example.org/>`, `default <http://example.org/default>`). -/
def env37 : Namespaces := ⟨[⟨"ex", "http://example.org/"⟩], some "http://example.org/default"⟩

theorem provn_example37 :
    toIRI env37 "ex:foo?a\\=1" = some "http://example.org/foo?a=1" ∧
    toIRI env37 "ex:\\-" = some "http://example.org/-" ∧
    toIRI env37 "ex:?fred\\=fish%20soup" = some "http://example.org/?fred=fish%20soup" ∧
    toIRI env37 "\\-" = some "http://example.org/default-" := by decide

/-- PROV-N §3.7.5: the delimiters `=`, `'`, `(`, `)`, `,`, `:`, `;`, `"`, `[`, `]` "are not
allowed in local parts" unescaped; a local part may not start or end with `.`; `%` must be
followed by two HEX. -/
theorem provn_rejects :
    ["ex:a=b", "ex:a(b", "ex:a,b", "ex:a;b", "ex:a\"b", "ex:a[b", "ex:a'b", "ex:a:b",
     "ex:.a", "ex:a.", "ex:a%2", "ex:a%zz", "ex:a\\b", "1ex:a", ""].all
      (fun s => !isQualifiedName s) = true ∧
    ["ex:a.b", "ex:a\\:b", "ex:_x", "ex:é", "ex:%41", "a\\:b"].all isQualifiedName = true := by
  decide

/-- The qualified names of the PROV-DM examples are PROV-N qualified names (Example 17
`tr:WD-prov-dm-20111215`, Example 43 `ex:bbcNews2012-03-23` and `bbc:news/`, Example 31
identifiers). -/
theorem dm_example_names_lexical :
    ["tr:WD-prov-dm-20111215", "ex:bbcNews2012-03-23", "bbc:news/", "ex:The-Painter",
     "prov:QUALIFIED_NAME", "xsd:dateTime"].all isQualifiedName = true := by decide

end Owl2Verify.SemWeb.Full.Prov.ProvN
