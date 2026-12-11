import Owl2Verify.SemWeb.Full.XsdDatatypes.Regex
import Owl2Verify.SemWeb.Full.XsdDatatypes.Numerals

/-!
# XSD 1.1 Part 2 — string-like datatypes (3.3.1, 3.3.17–3.3.19, 3.4.1–3.4.12) and lists (2.4.1.2)

The XML `Char`, `NameStartChar` and `NameChar` productions come from the `UnicodeParams`
parameter of the regex module (3.3.1.1: "It is ·implementation-defined· whether an
implementation of this specification supports the Char production from [XML], or that from
[XML 1.0], or both"). The derived string types are given by the conditions the prose states and,
where the facets give one, by their pattern, which are checked against each other on examples.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-! ## Lists (2.4.1.2) -/

/-- 2.4.1.2 "The ·lexical space· of a ·list· datatype is a set of ·literals· each of which is a
space-separated sequence of ·literals· of the ·item type·"; whiteSpace is fixed to collapse, so
the literal is collapsed and split at spaces. -/
def listItems (s : Str) : List Str := splitSpaces (wsCollapse s)

/-- 2.4.1.2 the lexical mapping of a list datatype: map each item with the item type's lexical
mapping; fail if one item fails. -/
def listLexicalMap {V : Type} (item : Str → Option V) (s : Str) : Option (List V) :=
  (listItems s).mapM item

/-- 2.4.1.2 "Lists are identical if and only if they have the same length and their items are
pairwise identical; they are equal if and only if they have the same length and their items are
pairwise equal." -/
def listEqual {V : Type} (eq : V → V → Bool) : List V → List V → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listEqual eq as bs
  | _, _ => false

/-- A list datatype built from an item datatype given by functions (lists are not ordered:
F.1 "ordered = false" for list datatypes). -/
def listDatatype {V : Type} (itemVS : V → Bool) (itemLex : Str → Option V) (itemEq : V → V → Bool)
    (itemCanon : Option (V → Option Str)) : Datatype (List V) :=
  Datatype.ofFunctions (fun l => l.all itemVS) (fun s => (listLexicalMap itemLex s).isSome)
    (listLexicalMap itemLex) (listEqual itemEq)
    (fun a b => if listEqual itemEq a b then some .eq else none)
    (itemCanon.map fun c l => (l.mapM c).map fun items => (items.intersperse [' ']).flatten)

/-! ## string (3.3.1) -/

/-- 3.3.1 string over the XML `Char` production of the parameter: "Equality for string is
identity. No order is prescribed." -/
def stringDatatype (U : UnicodeParams) : Datatype Str :=
  Datatype.ofFunctions (fun s => s.all U.isXmlChar) (stringRep U.isXmlChar)
    (fun s => if stringRep U.isXmlChar s then some (stringLexicalMap s) else none)
    (fun a b => a == b) (fun a b => if a = b then some .eq else none)
    (some fun s => some (stringCanonicalMap s))

/-- 2.4.1.2 listOfString example: the element content
"this is not list item 1 / this is not list item 2 / this is not list item 3" (three lines) "is
not a ·list· of ·length· 3; rather, it is a ·list· of ·length· 18". -/
theorem listOfString_length_18 :
    (listLexicalMap (fun s => some s)
      "\nthis is not list item 1\nthis is not list item 2\nthis is not list item 3\n".toList).map
        List.length = some 18 := by
  decide +kernel

/-- 2.4.1.2 example `<cerealSizes xsi:type='sizes'> 8 10.5 12 </cerealSizes>` (a list of decimal). -/
theorem cerealSizes_example :
    listLexicalMap decimalLexicalMap " 8 10.5 12 ".toList = some [8, (21 : Rat) / 2, 12] := by
  decide +kernel

/-! ## normalizedString, token (3.4.1, 3.4.2) -/

/-- 3.4.1 "the set of strings that do not contain the carriage return (#xD), line feed (#xA)
nor tab (#x9) characters". -/
def isNormalizedString (s : Str) : Bool := s.all fun c => c != '\r' && c != '\n' && c != '\t'

/-- Whether a string contains two consecutive spaces. -/
def hasDoubleSpace : Str → Bool
  | ' ' :: ' ' :: _ => true
  | _ :: cs => hasDoubleSpace cs
  | [] => false

/-- 3.4.2 "... that have no leading or trailing spaces (#x20) and that have no internal
sequences of two or more spaces". -/
def isToken (s : Str) : Bool :=
  isNormalizedString s && s.head? != some ' ' && s.getLast? != some ' ' &&
    !(hasDoubleSpace s)

/-- The value spaces are exactly the fixed points of the whiteSpace normalisation on samples:
normalizedString = strings unchanged by 'replace', token = strings unchanged by 'collapse'. -/
theorem whitespace_value_spaces_sample :
    (["", "a", " a", "a b", "a  b", "a\tb", " ", "a ", "\n", "x y z"].all fun s =>
      (isNormalizedString s.toList == (wsReplace s.toList == s.toList)) &&
      (isToken s.toList == (wsCollapse s.toList == s.toList))) = true := by
  decide +kernel

/-- 4.3.6 whiteSpace processing examples: replace and collapse. -/
theorem whitespace_processing_examples :
    applyWhiteSpace .replace "a\tb\nc".toList = "a b c".toList ∧
    applyWhiteSpace .collapse "  a\t\tb \n c  ".toList = "a b c".toList ∧
    applyWhiteSpace .preserve " a\t".toList = " a\t".toList := by
  decide +kernel

/-! ## Name-like types (3.4.3–3.4.12), via patterns -/

/-- 3.4.3 language: "the set of all strings that conform to the pattern
[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*". -/
def isLanguage (U : UnicodeParams) (s : Str) : Bool :=
  regexMatches U "[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*" s

/-- 3.4.4 NMTOKEN: pattern '\c+' ("the set of tokens that ·match· the Nmtoken production in
[XML]"). -/
def isNMTOKEN (U : UnicodeParams) (s : Str) : Bool := regexMatches U "\\c+" s

/-- 3.4.6 Name: pattern '\i\c*'. -/
def isName (U : UnicodeParams) (s : Str) : Bool := regexMatches U "\\i\\c*" s

/-- 3.4.7 NCName: pattern '\i\c* ∩ [\i-[:]][\c-[:]]*'. The '∩' is not part of the regular
expression language of Appendix G; it is read as the intersection of the two languages
(Observation). -/
def isNCName (U : UnicodeParams) (s : Str) : Bool :=
  regexMatches U "\\i\\c*" s && regexMatches U "[\\i-[:]][\\c-[:]]*" s

/-- 3.4.8 ID, 3.4.9 IDREF, 3.4.11 ENTITY: the NCName pattern (the uniqueness of IDs, the
reference targets and the declared unparsed entities are host-language constraints outside
this specification). -/
def isID (U : UnicodeParams) := isNCName U
/-- 3.4.9 IDREF. -/
def isIDREF (U : UnicodeParams) := isNCName U
/-- 3.4.11 ENTITY. -/
def isENTITY (U : UnicodeParams) := isNCName U

/-- 3.4.5 NMTOKENS: "the set of finite, non-zero-length sequences of ·NMTOKEN·s" (minLength = 1). -/
def nmtokensLexicalMap (U : UnicodeParams) (s : Str) : Option (List Str) :=
  match listLexicalMap (fun t => if isNMTOKEN U t then some t else none) s with
  | some (x :: xs) => some (x :: xs)
  | _ => none
/-- 3.4.10 IDREFS: non-empty list of IDREF. -/
def idrefsLexicalMap (U : UnicodeParams) (s : Str) : Option (List Str) :=
  match listLexicalMap (fun t => if isIDREF U t then some t else none) s with
  | some (x :: xs) => some (x :: xs)
  | _ => none
/-- 3.4.12 ENTITIES: non-empty list of ENTITY. -/
def entitiesLexicalMap (U : UnicodeParams) (s : Str) : Option (List Str) :=
  match listLexicalMap (fun t => if isENTITY U t then some t else none) s with
  | some (x :: xs) => some (x :: xs)
  | _ => none

/-- Examples for the name-like types with the ASCII test parameters, including the 3.4.3 note
"The literals 'MN' and 'mn' (for Mongolian) therefore correspond to distinct values" and "The
empty string is not a member of the ·value space· of language". -/
theorem name_types_examples :
    isLanguage asciiParams "en-US".toList = true ∧ isLanguage asciiParams "MN".toList = true ∧
    ("MN".toList != "mn".toList) = true ∧
    isLanguage asciiParams "".toList = false ∧ isLanguage asciiParams "toolongtag".toList = false ∧
    isLanguage asciiParams "en-".toList = false ∧
    isNMTOKEN asciiParams "1abc".toList = true ∧ isName asciiParams "1abc".toList = false ∧
    isName asciiParams "a:b".toList = true ∧ isNCName asciiParams "a:b".toList = false ∧
    isNCName asciiParams "_a-b.c".toList = true ∧
    nmtokensLexicalMap asciiParams " a  b ".toList = some ["a".toList, "b".toList] ∧
    nmtokensLexicalMap asciiParams "  ".toList = none := by
  decide +kernel

/-! ## anyURI, QName, NOTATION (3.3.17–3.3.19) -/

/-- 3.3.17 anyURI: "The value space of anyURI is the set of finite-length sequences of zero or
more characters ... that ·match· the Char production from [XML]"; lexical space likewise; the
mapping is the identity (the RFC 3987 conditions are only "should"). -/
def anyURIDatatype (U : UnicodeParams) : Datatype Str :=
  Datatype.ofFunctions (fun s => s.all U.isXmlChar) (fun s => s.all U.isXmlChar)
    (fun s => if s.all U.isXmlChar then some s else none)
    (fun a b => a == b) (fun a b => if a = b then some .eq else none) (some fun s => some s)

/-- 3.3.18 "The ·value space· of QName is the set of tuples {namespace name, local part}, where
namespace name is an anyURI and local part is an NCName" (namespace name absent for no
namespace). -/
structure QNameValue where
  namespaceName : Option Str
  localPart : Str
  deriving DecidableEq, Repr

/-- 3.3.18 "The mapping from lexical space to value space for a particular QName ·literal·
depends on the namespace bindings in scope where the literal occurs": the context is a
parameter (prefix bindings, the default namespace, and the host language's choice for
unqualified names). -/
structure NamespaceContext where
  lookupPrefix : Str → Option Str
  defaultNamespace : Option Str
  /-- "If the host language does not specify otherwise, unqualified names are bound to the
  default namespace." -/
  unqualifiedUseDefault : Bool := true

/-- 3.3.18 QName lexical space (the QName production of Namespaces in XML: `PrefixedName |
UnprefixedName`, `PrefixedName ::= Prefix ':' LocalPart`, all parts NCNames) and lexical mapping
in a namespace context. An unbound prefix has no value. -/
def qnameLexicalMap (U : UnicodeParams) (ctx : NamespaceContext) (s : Str) : Option QNameValue :=
  match splitAtChar ':' s with
  | some (pfx, loc) =>
    if isNCName U pfx && isNCName U loc then
      (ctx.lookupPrefix pfx).map fun ns => ⟨some ns, loc⟩
    else none
  | none =>
    if isNCName U s then some ⟨if ctx.unqualifiedUseDefault then ctx.defaultNamespace else none, s⟩
    else none

/-- 3.3.18 QName: "no ·canonical representation· is defined for QName". Not ordered. -/
def qnameDatatype (U : UnicodeParams) (ctx : NamespaceContext) : Datatype QNameValue :=
  Datatype.ofFunctions (fun q => isNCName U q.localPart) (fun s => (qnameLexicalMap U ctx s).isSome)
    (qnameLexicalMap U ctx) (fun a b => a == b) (fun a b => if a = b then some .eq else none) none

/-- 3.3.19 NOTATION: "The ·value space· of NOTATION is the set of QNames of notations declared in
the current schema"; the declared notations are a parameter. Lexical mapping as for QName;
"this specification defines no ·canonical representation· for NOTATION values". -/
def notationDatatype (U : UnicodeParams) (ctx : NamespaceContext) (declared : QNameValue → Bool) :
    Datatype QNameValue :=
  Datatype.ofFunctions declared
    (fun s => match qnameLexicalMap U ctx s with | some q => declared q | none => false)
    (fun s => match qnameLexicalMap U ctx s with
      | some q => if declared q then some q else none | none => none)
    (fun a b => a == b) (fun a b => if a = b then some .eq else none) none

/-- QName mapping examples in a small context. -/
theorem qname_examples :
    let ctx : NamespaceContext := ⟨fun p => if p == "xs".toList then some "http://www.w3.org/2001/XMLSchema".toList else none,
      some "urn:d".toList, true⟩
    qnameLexicalMap asciiParams ctx "xs:integer".toList = some ⟨some "http://www.w3.org/2001/XMLSchema".toList, "integer".toList⟩ ∧
    qnameLexicalMap asciiParams ctx "foo".toList = some ⟨some "urn:d".toList, "foo".toList⟩ ∧
    qnameLexicalMap asciiParams ctx "zz:foo".toList = none ∧
    qnameLexicalMap asciiParams ctx "a:b:c".toList = none := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
