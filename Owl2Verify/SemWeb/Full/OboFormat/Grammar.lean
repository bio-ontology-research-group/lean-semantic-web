import Owl2Verify.SemWeb.Full.OboFormat.Base

/-!
# OBO Flat File Format 1.4: the BNF grammar as an exact recogniser (§2, §3)

All productions live in the namespace `Gram` (so that their names, e.g. `Qualifier`, `Xref`,
do not clash with the abstract syntax).

Every production of §2 and §3 is a value of type `R`, a relation between positions: given the set
of positions (remaining suffixes of the input, with their lengths) where the production may start, it returns the
set of positions where it may end.  Alternatives, repetition and complementation are
interpreted exactly as in Table 1 (§2.1):

* `seq` is concatenation, `alt` is `|`, `opt` is `[ ]`, `star` is `{ }`;
* `minus a b` is complementation `( A - B )`: the strings of `A` that are not strings of `B`,
  taken between the same two positions (so it works for both the character-level use
  `( OBOChar - DblQuote )` and the string-level uses `NonCanonical-Prefixed-ID` and
  `SynonymType-ID`).

So `accepts p t` holds exactly when `t` is in the language of `p` (all parses are explored; no
ordered choice).  `star` stops after `max length + 2` rounds: every round adds a new end
position or adds nothing, and there are at most `length + 1` positions (fuel, modelling note).

Nonterminals used but not defined in the document (Observation 5) are given definitions here,
each marked in its doc comment; three of them (`IRI`, `filepath`, `ISO-8601-DateTime`) belong to
other specifications and are parameters (`LexParams`).

The productions follow `Reading.printed` literally; `Reading.repaired` adds the white space the
printed productions omit between two adjacent values (Observation 6), reads `import-Tag IRI |
filepath` as `import-Tag ( IRI | filepath )` (Observation 7), and uses `is_obsolete` for the
printed `is-obsolete` (Observation 8).
-/

namespace Owl2Verify.SemWeb.Full.OboFormat.Gram

/-- A position: the remaining suffix of the input, with its length cached (positions of one
input are equal exactly when their lengths are). -/
abbrev Pos := Nat × Text

/-- A set of positions. -/
abbrev St := List Pos

/-- A production, as a relation from start positions to end positions. -/
abbrev R := St → St

/-- Add a position unless one of the same length (hence the same suffix) is present. -/
def addPos (s : Pos) (l : St) : St := if l.any (fun r => r.1 == s.1) then l else s :: l

/-- Union of position sets. -/
def unionPos : St → St → St
  | [], l => l
  | s :: ss, l => unionPos ss (addPos s l)

/-- The empty string. -/
def eps : R := fun st => st

/-- The empty language (used for nonterminals with no definition in the printed reading). -/
def fail : R := fun _ => []

/-- A single character satisfying `p`. -/
def tok (p : Nat → Bool) : R :=
  fun st => st.filterMap fun s => match s with
    | (n, c :: r) => if p c then some (n - 1, r) else none
    | (_, []) => none

/-- A terminal string. -/
def lit (t : Text) : R := fun st => st.filterMap fun (n, s) => (dropPrefix? t s).map fun r => (n - t.length, r)

/-- Concatenation. -/
def seq (a b : R) : R := fun st => b (a st)

/-- Alternative `|`. -/
def alt (a b : R) : R := fun st => unionPos (a st) (unionPos (b st) [])

/-- Alternative over a list of productions. -/
def alts : List R → R
  | [] => fail
  | [a] => a
  | a :: as => alt a (alts as)

/-- Concatenation of a list of productions. -/
def seqs : List R → R
  | [] => eps
  | a :: as => seq a (seqs as)

/-- `[ a ]`. -/
def opt (a : R) : R := alt eps a

/-- Rounds of `{ a }`: `front` holds the positions reached in the last round, `acc` all
positions reached so far. -/
def starAux (a : R) : Nat → St → St → St
  | 0, _, acc => acc
  | n + 1, front, acc =>
    let nxt := (a front).filter fun r => !acc.any (fun s => s.1 == r.1)
    let nxt := unionPos nxt []
    if nxt.isEmpty then acc else starAux a n nxt (unionPos nxt acc)

/-- `{ a }`: zero or more repetitions. -/
def star (a : R) : R :=
  fun st => starAux a ((st.map (·.1)).foldl max 0 + 2) (unionPos st []) (unionPos st [])

/-- One or more repetitions `a { a }`. -/
def plus (a : R) : R := seq a (star a)

/-- Complementation `( A - B )`, between the same two positions. -/
def minus (a b : R) : R :=
  fun st => st.flatMap fun s =>
    let bs := b [s]
    (a [s]).filter fun r => !bs.any (fun q => q.1 == r.1)

/-- Does the production derive the whole text? -/
def accepts (p : R) (t : Text) : Bool := (p [(t.length, t)]).any (·.1 == 0)

/-- Parameters for nonterminals defined by other specifications (Observation 5). -/
structure LexParams where
  /-- `IRI` (RFC 3987), on a candidate token. -/
  iri : Text → Bool
  /-- `filepath` (operating-system dependent). -/
  filepath : Text → Bool
  /-- `ISO-8601-DateTime` (ISO 8601). -/
  isoDateTime : Text → Bool

/-- All non-empty prefixes `w` of the white-space-free part of `s` with `p w`, as end positions.
Used for the parameter nonterminals, whose strings never contain white space or new lines. -/
def tokSat (p : Text → Bool) : R :=
  fun st => st.flatMap fun (n, s) =>
    let k := (s.takeWhile fun c => !isWhiteSpaceChar c && !isNewlineChar c).length
    ((List.range k).map (· + 1)).filterMap fun j => if p (s.take j) then some (n - j, s.drop j) else none

/-! ## §2.2 Characters -/

/-- §2.2.0 `Alpha-Char`. -/
def AlphaChar : R := tok isAlphaChar
/-- §2.2.0 `Digit`. -/
def Digit : R := tok isDigit
/-- §2.2.1 `WhiteSpaceChar ::= ' ' | \t | U+0020 | U+0009`. -/
def WhiteSpaceChar : R := tok isWhiteSpaceChar
/-- §2.2.1 `ws ::= WhiteSpaceChar { WhiteSpaceChar }`. -/
def ws : R := plus WhiteSpaceChar
/-- §2.2.1 `NewlineChar ::= \r | \n | U+000A | U+000C | U+000D` (also spelled `NewLineChar`). -/
def NewlineChar : R := tok isNewlineChar
/-- §2.2.1 `nl ::= [ws] NewLineChar`. -/
def nl : R := seq (opt ws) NewlineChar
/-- §2.2.1 `nl* ::= { nl }`. -/
def nlStar : R := star nl
/-- §2.2.2 `UniCodeChar ::= any Unicode character`. -/
def UniCodeChar : R := tok fun _ => true
/-- §2.2.2 `OBOChar ::= '\:' | '\"' | '\!' | '\' Alpha-Char | ( UniCodeChar - (NewLineChar | '\') )`. -/
def OBOChar : R :=
  alts [lit (obo! "\\:"), lit (obo! "\\\""), lit (obo! "\\!"), seq (lit [cBackslash]) AlphaChar,
    minus UniCodeChar (alt NewlineChar (lit [cBackslash]))]
/-- §2.2.2 `NonWsChar ::= ( OBOChar - WhiteSpaceChar - NewlineChar )`. -/
def NonWsChar : R := minus (minus OBOChar WhiteSpaceChar) NewlineChar
/-- `DblQuote` (used in §2.4, not defined; the character `"`). -/
def DblQuote : R := lit [cQuote]

/-! ## §2.1 meta-productions -/

/-- §2.1 `<T>-Tag ::= '<T>:' [ws]`. -/
def TagP (t : Text) : R := seq (lit (t ++ [cColon])) (opt ws)

/-- §2.4 `QuotedString ::= DblQuote { ( OBOChar - DblQuote ) } DblQuote`. -/
def QuotedString : R := seqs [DblQuote, star (minus OBOChar DblQuote), DblQuote]
/-- §2.4 `UnquotedString ::= { OBOChar }`. -/
def UnquotedString : R := star OBOChar

/-- §2.1 `<T>-TVP ::= '<T>:' [ws] UnquotedString`. -/
def TVP (t : Text) : R := seq (TagP t) UnquotedString
/-- §2.1 `<T>-BT ::= '<T>:' [ws] ( 'true' | 'false' )`. -/
def BT (t : Text) : R := seq (TagP t) (alt (lit (obo! "true")) (lit (obo! "false")))
/-- §2.1 `<NT>List ::= [<NT> {',' ws <NT> }]`. -/
def ListP (a : R) : R := opt (seq a (star (seqs [lit [cComma], ws, a])))

/-! ## §2.5 Identifiers -/

/-- §2.5 `URL-as-ID ::= ( 'http:' | 'https:' ) { NonWsChar }`. -/
def URLasID : R := seq (alt (lit (obo! "http:")) (lit (obo! "https:"))) (star NonWsChar)
/-- §2.5 `Unprefixed-ID ::= { ( NonWsChar - ':' ) }` (may be empty, Observation 9). -/
def UnprefixedID : R := star (minus NonWsChar (lit [cColon]))
/-- §2.5 `Canonical-IDPrefix ::= Alpha-Char { ( '_' | Alpha-Char ) }`. -/
def CanonicalIDPrefix : R := seq AlphaChar (star (alt (lit [cUnderscore]) AlphaChar))
/-- §2.5 `Canonical-LocalID ::= { Digit }`. -/
def CanonicalLocalID : R := star Digit
/-- §2.5 `Canonical-Prefixed-ID ::= Canonical-IDPrefix ':' Canonical-LocalID`. -/
def CanonicalPrefixedID : R := seqs [CanonicalIDPrefix, lit [cColon], CanonicalLocalID]
/-- §2.5 `Any-IDPrefix ::= { ( NonWsChar - ':' ) }`. -/
def AnyIDPrefix : R := star (minus NonWsChar (lit [cColon]))
/-- §2.5 `Any-LocalID ::= { NonWsChar }`. -/
def AnyLocalID : R := star NonWsChar
/-- §2.5 `NonCanonical-Prefixed-ID ::= ( Any-IDPrefix ':' Any-LocalID ) - Canonical-Prefixed-ID`. -/
def NonCanonicalPrefixedID : R := minus (seqs [AnyIDPrefix, lit [cColon], AnyLocalID]) CanonicalPrefixedID
/-- §2.5 `Prefixed-ID ::= Canonical-Prefixed-ID | NonCanonical-Prefixed-ID`. -/
def PrefixedID : R := alt CanonicalPrefixedID NonCanonicalPrefixedID
/-- §2.5 `ID ::= Prefixed-ID | Unprefixed-ID | URL-as-ID`. -/
def ID : R := alts [PrefixedID, UnprefixedID, URLasID]
/-- §2.5 `Class-ID ::= ID`. -/
def ClassID : R := ID
/-- §2.5 `Rel-ID ::= ID`. -/
def RelID : R := ID
/-- `Relation-ID` (used in §3, not defined; read as `Rel-ID`). -/
def RelationID : R := ID
/-- §2.5 `Instance-ID ::= ID`. -/
def InstanceID : R := ID
/-- §2.5 `Person-ID ::= ID`. -/
def PersonID : R := ID
/-- §2.5 `Subset-ID ::= ID`. -/
def SubsetID : R := ID
/-- §2.5 `SynonymType-ID ::= ID - ( '[' { UniCodeChar } )`. -/
def SynonymTypeID : R := minus ID (seq (lit [cLBrack]) (star UniCodeChar))

/-! ## §2.3 Line termination, §2.6 Xrefs -/

/-- §2.3 `Qualifier ::= Rel-ID '=' QuotedString`. -/
def Qualifier : R := seqs [RelID, lit [cEq], QuotedString]
/-- §2.3 `QualifierList ::= Qualifier {',' ws Qualifier }` (the explicit production; the §2.1
remark reads it as possibly empty, Observation 10). -/
def QualifierList : R := seq Qualifier (star (seqs [lit [cComma], ws, Qualifier]))
/-- §2.3 `QualifierBlock ::= '{' QualifierList '}'`. -/
def QualifierBlock : R := seqs [lit [cLBrace], QualifierList, lit [cRBrace]]
/-- §2.3 `HiddenComment ::= '!' { ( UniCodeChar - NewlineChar ) }`. -/
def HiddenComment : R := seq (lit [cBang]) (star (minus UniCodeChar NewlineChar))
/-- §2.3 `EOL ::= {WhiteSpaceChar} [ QualifierBlock ] {WhiteSpaceChar} [ HiddenComment ]
{WhiteSpaceChar} NewLineChar`. -/
def EOL : R :=
  seqs [star WhiteSpaceChar, opt QualifierBlock, star WhiteSpaceChar, opt HiddenComment,
    star WhiteSpaceChar, NewlineChar]

/-- §2.6 `Xref ::= ID [ ws QuotedString ]`. -/
def Xref : R := seq ID (opt (seq ws QuotedString))
/-- §2.6 `XrefChar ::= (NonWsChar - ',' - ']')`. -/
def XrefChar : R := minus (minus NonWsChar (lit [cComma])) (lit [cRBrack])
/-- §2.6 `XrefListItem ::= XrefChar { XrefChar } [ ws QuotedString ]`. -/
def XrefListItem : R := seqs [XrefChar, star XrefChar, opt (seq ws QuotedString)]
/-- §2.6 `XrefList ::= '[' [ XrefListItem { ',' ws XrefListItem } ] [ ws ] ']'`. -/
def XrefList : R :=
  seqs [lit [cLBrack], opt (seq XrefListItem (star (seqs [lit [cComma], ws, XrefListItem]))),
    opt ws, lit [cRBrack]]

/-- §3.5 `SynonymScope ::= 'EXACT' | 'BROAD' | 'NARROW' | 'RELATED'`. -/
def SynonymScope : R :=
  alts [lit (obo! "EXACT"), lit (obo! "BROAD"), lit (obo! "NARROW"), lit (obo! "RELATED")]

/-! ## Nonterminals used in §3 without a definition (Observation 5) -/

/-- `DD:MM:YYYY` (header `date`): two digits, colon, two digits, colon, four digits. -/
def DDMMYYYY : R := seqs [Digit, Digit, lit [cColon], Digit, Digit, lit [cColon], Digit, Digit, Digit, Digit]
/-- `hh:mm` (header `date`). -/
def HHMM : R := seqs [Digit, Digit, lit [cColon], Digit, Digit]
/-- `IRI` (RFC 3987): parameter. -/
def IRIP (P : LexParams) : R := tokSat P.iri
/-- `filepath`: parameter. -/
def Filepath (P : LexParams) : R := tokSat P.filepath
/-- `ISO-8601-DateTime`: parameter. -/
def ISODateTime (P : LexParams) : R := tokSat P.isoDateTime
/-- `OBONamespace`: read as `ID`. -/
def OBONamespace : R := ID
/-- `IDPrefix`: read as `Any-IDPrefix`. -/
def IDPrefix : R := AnyIDPrefix
/-- `XSD-Type`: read as `ID` (e.g. `xsd:string`). -/
def XSDType : R := ID

/-- The header tags with their own alternative in `header-clause` (§3.2). -/
def reservedHeaderTags : List Text :=
  [obo! "format-version", obo! "data-version", obo! "date", obo! "saved-by",
   obo! "auto-generated-by", obo! "import", obo! "subsetdef", obo! "synonymtypedef",
   obo! "default-namespace", obo! "idspace", obo! "treat-xrefs-as-equivalent",
   obo! "treat-xrefs-as-genus-differentia", obo! "treat-xrefs-as-reverse-genus-differentia",
   obo! "treat-xrefs-as-relationship", obo! "treat-xrefs-as-is_a",
   obo! "treat-xrefs-as-has-subclass", obo! "property_value", obo! "remark", obo! "ontology",
   obo! "owl-axioms"]

/-- `UnreservedToken` (§3.2, not defined): a non-empty sequence of `NonWsChar` without `:`
that is not one of the reserved header tags. -/
def UnreservedToken : R :=
  minus (plus (minus NonWsChar (lit [cColon]))) (alts (reservedHeaderTags.map lit))

/-- White space where `Reading.repaired` inserts it between two adjacent values
(Observation 6); nothing in the printed reading. -/
def wsR : Reading → R
  | .printed => eps
  | .repaired => ws

/-! ## §3.2 Header -/

/-- §3.2 `header-clause`.  The `property_value` alternative is printed
`property_value-Tag Relation-ID ( QuotedString XSD-Type | ID ) {WhiteSpaceChar} [ QualifierBlock ]
{WhiteSpaceChar} [ HiddenComment ]`. -/
def headerClause (rd : Reading) (P : LexParams) : R :=
  alts [
    TVP (obo! "format-version"),
    TVP (obo! "data-version"),
    seqs [TagP (obo! "date"), DDMMYYYY, ws, HHMM],
    TVP (obo! "saved-by"),
    TVP (obo! "auto-generated-by"),
    (match rd with
     | .printed => alt (seq (TagP (obo! "import")) (IRIP P)) (Filepath P)
     | .repaired => seq (TagP (obo! "import")) (alt (IRIP P) (Filepath P))),
    seqs [TagP (obo! "subsetdef"), SubsetID, ws, QuotedString],
    seqs [TagP (obo! "synonymtypedef"), SynonymTypeID, ws, QuotedString,
      opt (seq (wsR rd) SynonymScope)],
    seq (TagP (obo! "default-namespace")) OBONamespace,
    seqs [TagP (obo! "idspace"), IDPrefix, ws, IRIP P, opt (seq ws QuotedString)],
    seq (TagP (obo! "treat-xrefs-as-equivalent")) IDPrefix,
    seqs [TagP (obo! "treat-xrefs-as-genus-differentia"), IDPrefix, ws, RelID, ws, ClassID],
    seqs [TagP (obo! "treat-xrefs-as-reverse-genus-differentia"), IDPrefix, ws, RelID, ws, ClassID],
    seqs [TagP (obo! "treat-xrefs-as-relationship"), IDPrefix, wsR rd, RelID],
    seq (TagP (obo! "treat-xrefs-as-is_a")) IDPrefix,
    seq (TagP (obo! "treat-xrefs-as-has-subclass")) IDPrefix,
    seqs [TagP (obo! "property_value"), RelationID, wsR rd,
      alt (seqs [QuotedString, wsR rd, XSDType]) ID,
      star WhiteSpaceChar, opt QualifierBlock, star WhiteSpaceChar, opt HiddenComment],
    TVP (obo! "remark"),
    TVP (obo! "ontology"),
    TVP (obo! "owl-axioms"),
    seqs [UnreservedToken, lit [cColon], opt ws, UnquotedString]]

/-- §3.2 `header-frame ::= { header-clause nl* }`. -/
def headerFrame (rd : Reading) (P : LexParams) : R := star (seq (headerClause rd P) nlStar)

/-! ## §3.3-§3.5 Frames -/

/-- `property_value-Tag Relation-ID ws ( QuotedString ws XSD-Type | ID )` (the Term and Typedef
form, §3.3, §3.4). -/
def propertyValueClause : R :=
  seqs [TagP (obo! "property_value"), RelationID, ws, alt (seqs [QuotedString, ws, XSDType]) ID]

/-- Clauses shared by the three frame types (§3.3-§3.5), except `synonym`. -/
def commonClauses : List R :=
  [BT (obo! "is_anonymous"), TVP (obo! "name"), seq (TagP (obo! "namespace")) OBONamespace,
   seq (TagP (obo! "alt_id")) ID, seqs [TagP (obo! "def"), QuotedString, ws, XrefList],
   TVP (obo! "comment"), seq (TagP (obo! "subset")) SubsetID, seq (TagP (obo! "xref")) Xref]

/-- `synonym-Tag QuotedString ws SynonymScope [ ws SynonymType-ID ] XrefList` (Term, as printed
without white space before `XrefList`) or with `ws XrefList` (Typedef, Instance). -/
def synonymClause (wsBefore : Bool) : R :=
  seqs [TagP (obo! "synonym"), QuotedString, ws, SynonymScope, opt (seq ws SynonymTypeID),
    if wsBefore then ws else eps, XrefList]

/-- The tag spelled `is-obsolete` in the printed Typedef and Instance productions. -/
def obsoleteTag : Reading → Text
  | .printed => obo! "is-obsolete"
  | .repaired => obo! "is_obsolete"

/-- §3.3 `term-frame-clause`.  In the repaired reading the `synonym` clause also takes
`ws XrefList` (Observation 6). -/
def termFrameClause (rd : Reading) (P : LexParams) : R :=
  alts (commonClauses ++ [
    synonymClause (rd == .repaired),
    BT (obo! "builtin"),
    propertyValueClause,
    seq (TagP (obo! "is_a")) ClassID,
    seq (TagP (obo! "intersection_of")) ClassID,
    seqs [TagP (obo! "intersection_of"), RelationID, ws, ClassID],
    seq (TagP (obo! "union_of")) ClassID,
    seq (TagP (obo! "equivalent_to")) ClassID,
    seq (TagP (obo! "disjoint_from")) ClassID,
    seqs [TagP (obo! "relationship"), RelationID, ws, ClassID],
    BT (obo! "is_obsolete"),
    seq (TagP (obo! "replaced_by")) ClassID,
    seq (TagP (obo! "consider")) ID,
    TVP (obo! "created_by"),
    seq (TagP (obo! "creation_date")) (ISODateTime P)])

/-- §3.4 `typedef-frame-clause`. -/
def typedefFrameClause (rd : Reading) (P : LexParams) : R :=
  alts (commonClauses ++ [
    synonymClause true,
    propertyValueClause,
    seq (TagP (obo! "domain")) ClassID,
    seq (TagP (obo! "range")) ClassID,
    BT (obo! "builtin"),
    seqs [TagP (obo! "holds_over_chain"), RelationID, ws, RelationID],
    BT (obo! "is_anti_symmetric"), BT (obo! "is_cyclic"), BT (obo! "is_reflexive"),
    BT (obo! "is_symmetric"), BT (obo! "is_transitive"), BT (obo! "is_functional"),
    BT (obo! "is_inverse_functional"),
    seq (TagP (obo! "is_a")) RelID,
    seq (TagP (obo! "intersection_of")) RelID,
    seq (TagP (obo! "union_of")) RelID,
    seq (TagP (obo! "equivalent_to")) RelID,
    seq (TagP (obo! "disjoint_from")) RelID,
    seq (TagP (obo! "inverse_of")) RelID,
    seq (TagP (obo! "transitive_over")) RelationID,
    seqs [TagP (obo! "equivalent_to_chain"), RelationID, ws, RelationID],
    seq (TagP (obo! "disjoint_over")) RelID,
    seqs [TagP (obo! "relationship"), RelID, wsR rd, RelID],
    BT (obsoleteTag rd),
    seq (TagP (obo! "replaced_by")) RelID,
    seq (TagP (obo! "consider")) ID,
    TVP (obo! "created_by"),
    seq (TagP (obo! "creation_date")) (ISODateTime P),
    seqs [TagP (obo! "expand_assertion_to"), QuotedString, ws, XrefList],
    seqs [TagP (obo! "expand_expression_to"), QuotedString, ws, XrefList],
    BT (obo! "is_metadata_tag"),
    BT (obo! "is_class_level")])

/-- `PropertyValueTagValue` (§3.5, not defined): empty in the printed reading; the Term form of
`property_value` in the repaired reading. -/
def PropertyValueTagValue : Reading → R
  | .printed => fail
  | .repaired => propertyValueClause

/-- §3.5 `instance-frame-clause`.  The printed `property_value-Tag Relation-ID ID` has no white
space between the two values (Observation 6). -/
def instanceFrameClause (rd : Reading) (P : LexParams) : R :=
  alts (commonClauses ++ [
    synonymClause true,
    seqs [TagP (obo! "property_value"), RelationID, wsR rd, ID],
    seq (TagP (obo! "instance_of")) ClassID,
    PropertyValueTagValue rd,
    seqs [TagP (obo! "relationship"), RelID, ws, ID],
    TVP (obo! "created_by"),
    seq (TagP (obo! "creation_date")) (ISODateTime P),
    BT (obsoleteTag rd),
    seq (TagP (obo! "replaced_by")) InstanceID,
    seq (TagP (obo! "consider")) ID])

/-- §3.3 `term-frame ::= nl* '[Term]' nl id-Tag Class-ID EOL { term-frame-clause EOL }`. -/
def termFrame (rd : Reading) (P : LexParams) : R :=
  seqs [nlStar, lit (obo! "[Term]"), nl, TagP (obo! "id"), ClassID, EOL,
    star (seq (termFrameClause rd P) EOL)]

/-- §3.4 `typedef-frame ::= [ nl ] '[Typedef]' nl id-Tag Relation-ID EOL { typedef-frame-clause EOL }`. -/
def typedefFrame (rd : Reading) (P : LexParams) : R :=
  seqs [opt nl, lit (obo! "[Typedef]"), nl, TagP (obo! "id"), RelationID, EOL,
    star (seq (typedefFrameClause rd P) EOL)]

/-- §3.5 `instance-frame ::= [ nl ] '[Instance]' nl id-Tag Instance-ID EOL { instance-frame-clause EOL }`. -/
def instanceFrame (rd : Reading) (P : LexParams) : R :=
  seqs [opt nl, lit (obo! "[Instance]"), nl, TagP (obo! "id"), InstanceID, EOL,
    star (seq (instanceFrameClause rd P) EOL)]

/-- §3.1 `entity-frame ::= term-frame | typedef-frame | instance-frame`. -/
def entityFrame (rd : Reading) (P : LexParams) : R :=
  alts [termFrame rd P, typedefFrame rd P, instanceFrame rd P]

/-- §3.1 `OBO-Doc := header-frame { entity-frame } nl*`. -/
def oboDoc (rd : Reading) (P : LexParams) : R :=
  seqs [headerFrame rd P, star (entityFrame rd P), nlStar]

/-- The recogniser: is the text an OBO document (§3.1)? -/
def isOboDoc (rd : Reading) (P : LexParams) (t : Text) : Bool := accepts (oboDoc rd P) t

/-! ## Default instances of the parameters -/

/-- A scheme: `ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` (RFC 3986 §3.1). -/
def isScheme (t : Text) : Bool :=
  match t with
  | [] => false
  | c :: r => isAlphaChar c && r.all fun d => isAlphaChar d || isDigit d || d == 43 || d == 45 || d == 46

/-- Default `IRI` test (simplified RFC 3987: a scheme, a colon and at least one more character). -/
def defaultIri (t : Text) : Bool :=
  match splitAt1 cColon t with
  | some (s, rest) => isScheme s && !rest.isEmpty
  | none => false

/-- `n` digits. -/
def digitsN (n : Nat) (t : Text) : Bool := t.length == n && t.all isDigit

/-- Default `ISO-8601-DateTime` test: the extended calendar date `YYYY-MM-DD`, optionally followed
by `T` and `hh:mm` or `hh:mm:ss` (with optional decimal fraction), optionally followed by `Z` or
`+hh:mm` / `-hh:mm`.  (Simplified ISO 8601; the guide's example is `2009-04-13T01:32:36Z`.) -/
def defaultIsoDateTime (t : Text) : Bool :=
  let isDate (d : Text) : Bool :=
    match splitOn 45 d with
    | [y, m, dd] => digitsN 4 y && digitsN 2 m && digitsN 2 dd
    | _ => false
  let isClock (c : Text) : Bool :=
    match splitOn cColon c with
    | [h, m] => digitsN 2 h && digitsN 2 m
    | [h, m, s] =>
      digitsN 2 h && digitsN 2 m &&
        (match splitOn 46 s with
         | [s1] => digitsN 2 s1
         | [s1, f] => digitsN 2 s1 && !f.isEmpty && f.all isDigit
         | _ => false)
    | _ => false
  let isZone (z : Text) : Bool :=
    z == obo! "Z" ||
      (match z with
       | c :: r => (c == 43 || c == 45) && isClock r && r.length == 5
       | [] => false)
  let isTime (s : Text) : Bool :=
    if s.getLast? == some 90 then isClock s.dropLast
    else
      let n := s.length
      if n ≥ 6 && (s.drop (n - 6)).head? ∈ [some 43, some 45] then
        isClock (s.take (n - 6)) && isZone (s.drop (n - 6))
      else isClock s
  match splitAt1 84 t with
  | some (d, tm) => isDate d && isTime tm
  | none => isDate t

/-- Default parameters: simplified IRI test, any non-empty file path, simplified ISO 8601. -/
def defaultLex : LexParams where
  iri := defaultIri
  filepath := fun t => !t.isEmpty
  isoDateTime := defaultIsoDateTime

/-! ## Checks of single productions -/

/-- Identifier categories (§2.5): `GO:0005634` is canonical; `ZFIN:ZDB-ANAT-010921-563` and
`UM-BBD:pathway` are non-canonical; `part_of` is unprefixed; `http://x.org/a` is a URL and also
non-canonical prefixed (Observation 11); the empty string is an unprefixed ID (Observation 9). -/
example :
    accepts CanonicalPrefixedID (obo! "GO:0005634") = true ∧
    accepts NonCanonicalPrefixedID (obo! "GO:0005634") = false ∧
    accepts NonCanonicalPrefixedID (obo! "ZFIN:ZDB-ANAT-010921-563") = true ∧
    accepts NonCanonicalPrefixedID (obo! "UM-BBD:pathway") = true ∧
    accepts UnprefixedID (obo! "part_of") = true ∧
    accepts PrefixedID (obo! "part_of") = false ∧
    accepts URLasID (obo! "http://x.org/a") = true ∧
    accepts NonCanonicalPrefixedID (obo! "http://x.org/a") = true ∧
    accepts ID [] = true := by decide +kernel

/-- §2.2.2 escapes: `\:`, `\"`, `\!`, `\n` are `OBOChar`s; `\\` and `\,` are not
(Observation 12); a raw new line is not. -/
example :
    accepts OBOChar (obo! "\\:") = true ∧ accepts OBOChar (obo! "\\\"") = true ∧
    accepts OBOChar (obo! "\\n") = true ∧ accepts OBOChar (obo! "\\\\") = false ∧
    accepts OBOChar (obo! "\\,") = false ∧ accepts OBOChar [10] = false := by decide +kernel

/-- §2.1 Table 1 example `[ ws SynonymType-ID ]`, §2.3 qualifier blocks and §2.6 xref lists.
`{a="1",b="2"}` is accepted, but only as ONE qualifier whose `Rel-ID` is `a="1",b`
(`NonWsChar` includes `=`, `"` and `,`; Observation 13). -/
example :
    accepts (opt (seq ws SynonymTypeID)) (obo! " UK_SPELLING") = true ∧
    accepts (opt (seq ws SynonymTypeID)) (obo! " [x]") = false ∧
    accepts QualifierBlock (obo! "{gci_relation=\"part_of\", gci_filler=\"NCBITaxon:7955\"}") = true ∧
    accepts QualifierBlock (obo! "{a=\"1\",b=\"2\"}") = true ∧
    accepts QualifierBlock (obo! "{}") = false ∧
    accepts XrefList (obo! "[GOC:dph, GOC:mah, ISBN:0815316194]") = true ∧
    accepts XrefList (obo! "[]") = true ∧
    accepts XrefList (obo! "[UM-BBD:pathway \"\", http://umbbd.ahc.umn.edu/cam/cam_map.html \"\"]") = true ∧
    accepts EOL (obo! " {minCardinality=\"2\"} ! CDS\n") = true ∧
    accepts EOL (obo! " {minCardinality=2} ! CDS\n") = false := by decide +kernel

end Owl2Verify.SemWeb.Full.OboFormat.Gram
