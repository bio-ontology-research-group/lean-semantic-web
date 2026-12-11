import Owl2Verify.SemWeb.Full.XsdDatatypes.Values

/-!
# XSD 1.1 Part 2 — Simple Type Definitions and facets (section 4)

* 4.1.1 the Simple Type Definition component; a schema is a finite map from names to
  definitions (type references are names);
* 4.1.2 the {final} mapping, the {facets} mapping for restriction / list / union;
* 4.1.4 Facet Valid and Datatype Valid (executable, with fuel over the type hierarchy);
* 4.1.5 the applicable-facets table;
* 4.2 the fundamental facets computed from a definition (4.2.1.1, 4.2.2.1, 4.2.3.1, 4.2.4.1);
* 4.3 every constraining facet: its validation rule and its schema component constraints.

Parameters: the Unicode database (`UnicodeParams`, for patterns and names), the namespace
context of QName literals, the set of declared notations, and an XPath 2.0 evaluator for
assertions (`XPathEval`: the test, the XDM representation of the value, result or dynamic error).
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-! ## 4.3 constraining facet components -/

/-- 4.3.14.1 explicitTimezone {value}: "One of {required, prohibited, optional}". -/
inductive ExplicitTimezone where
  | required | prohibited | optional
  deriving DecidableEq, Repr

/-- 4.3 the constraining facets, each with its {value} and (where it has one) {fixed}.
4.3.4 pattern {value} is "A non-empty set of ·regular expression·s" (here a list of regex
literals); 4.3.5 enumeration {value} is a set of values; 4.3.13 assertions {value} is a sequence
of Assertion components (here their {test} XPath expressions). -/
inductive Facet where
  | length (n : Nat) (fixed : Bool)
  | minLength (n : Nat) (fixed : Bool)
  | maxLength (n : Nat) (fixed : Bool)
  | pattern (regexes : List String)
  | enumeration (values : List SimpleValue)
  | whiteSpace (w : WhiteSpace) (fixed : Bool)
  | maxInclusive (v : AtomicValue) (fixed : Bool)
  | maxExclusive (v : AtomicValue) (fixed : Bool)
  | minExclusive (v : AtomicValue) (fixed : Bool)
  | minInclusive (v : AtomicValue) (fixed : Bool)
  | totalDigits (n : Nat) (fixed : Bool)
  | fractionDigits (n : Nat) (fixed : Bool)
  | assertions (tests : List String)
  | explicitTimezone (v : ExplicitTimezone) (fixed : Bool)
  deriving DecidableEq, Repr

/-- The kinds of constraining facet, for the applicable-facets table. -/
inductive FacetKind where
  | length | minLength | maxLength | pattern | enumeration | whiteSpace | maxInclusive
  | maxExclusive | minExclusive | minInclusive | totalDigits | fractionDigits | assertions
  | explicitTimezone
  deriving DecidableEq, Repr

/-- The kind of a facet. -/
def Facet.kind : Facet → FacetKind
  | .length .. => .length | .minLength .. => .minLength | .maxLength .. => .maxLength
  | .pattern .. => .pattern | .enumeration .. => .enumeration | .whiteSpace .. => .whiteSpace
  | .maxInclusive .. => .maxInclusive | .maxExclusive .. => .maxExclusive
  | .minExclusive .. => .minExclusive | .minInclusive .. => .minInclusive
  | .totalDigits .. => .totalDigits | .fractionDigits .. => .fractionDigits
  | .assertions .. => .assertions | .explicitTimezone .. => .explicitTimezone

/-- The facet with {fixed} cleared (to compare {value}s only). -/
def Facet.unfix : Facet → Facet
  | .length n _ => .length n false | .minLength n _ => .minLength n false
  | .maxLength n _ => .maxLength n false | .whiteSpace w _ => .whiteSpace w false
  | .maxInclusive v _ => .maxInclusive v false | .maxExclusive v _ => .maxExclusive v false
  | .minExclusive v _ => .minExclusive v false | .minInclusive v _ => .minInclusive v false
  | .totalDigits n _ => .totalDigits n false | .fractionDigits n _ => .fractionDigits n false
  | .explicitTimezone v _ => .explicitTimezone v false
  | f => f

/-- Whether the facet is {fixed}. -/
def Facet.fixed : Facet → Bool
  | .length _ f | .minLength _ f | .maxLength _ f | .whiteSpace _ f | .maxInclusive _ f
  | .maxExclusive _ f | .minExclusive _ f | .minInclusive _ f | .totalDigits _ f
  | .fractionDigits _ f | .explicitTimezone _ f => f
  | _ => false

/-- 4.3 "This specification defines just one ·pre-lexical· facet: whiteSpace", "just one
·lexical· facet: pattern"; the others are ·value-based·. -/
def FacetKind.isValueBased (k : FacetKind) : Bool := k != .whiteSpace && k != .pattern

/-! ## 4.1.1 the Simple Type Definition component -/

/-- 4.1.1 {variety}: "One of {atomic, list, union}" (absent for anySimpleType). -/
inductive Variety where
  | atomic | list | union
  deriving DecidableEq, Repr

/-- 4.1.1 {final}: "A subset of {restriction, extension, list, union}". -/
inductive DerivationMethod where
  | restriction | extension | list | union
  deriving DecidableEq, Repr

/-- 4.1.1 the Simple Type Definition schema component (without {annotations} and {context},
which do not take part in datatype validation). Type references are by name in a `Schema`;
{base type definition} is `none` only for anySimpleType, whose base anyType is a complex type.
{fundamental facets} is computed (`fundamentalFacets`), not stored. -/
structure STD where
  name : String
  targetNamespace : Option String := some "http://www.w3.org/2001/XMLSchema"
  final : List DerivationMethod := []
  base : Option String
  facets : List Facet := []
  variety : Option Variety
  primitive : Option Primitive := none
  itemType : Option String := none
  memberTypes : List String := []
  deriving Repr

/-- A schema: the simple type definitions it contains, looked up by name. -/
abbrev Schema := List STD

/-- Look up a definition by name. -/
def Schema.lookup (S : Schema) (n : String) : Option STD := S.find? (·.name == n)

/-- 4.1.2 {final}: "1 If ·FS· is the empty string, then the empty set; 2 If ·FS· is '#all', then
{restriction, extension, list, union}; 3 otherwise ... include restriction if 'restriction' is
in that list, and similarly for extension, list and union." -/
def finalOf (FS : Str) : List DerivationMethod :=
  if FS.isEmpty then []
  else if FS == "#all".toList then [.restriction, .extension, .list, .union]
  else
    let items := splitSpaces FS
    [(DerivationMethod.restriction, "restriction"), (.extension, "extension"), (.list, "list"),
      (.union, "union")].filterMap fun (m, w) => if items.contains w.toList then some m else none

/-! ## 4.1.5 applicable facets -/

/-- 4.1.5 Schema Component Constraint: Applicable Facets — "If {variety} is list, then the
applicable facets are assertions, length, minLength, maxLength, pattern, enumeration, and
whiteSpace. If {variety} is union, then the applicable facets are pattern, enumeration, and
assertions." and the table for atomic types by {primitive type definition}. -/
def applicableFacets : Option Variety → Option Primitive → List FacetKind
  | none, _ => []
  | some .list, _ => [.assertions, .length, .minLength, .maxLength, .pattern, .enumeration, .whiteSpace]
  | some .union, _ => [.pattern, .enumeration, .assertions]
  | some .atomic, none => []
  | some .atomic, some p =>
    let ordered := [FacetKind.pattern, .enumeration, .whiteSpace, .maxInclusive, .maxExclusive,
      .minInclusive, .minExclusive, .assertions]
    let lengthy := [FacetKind.length, .minLength, .maxLength, .pattern, .enumeration, .whiteSpace, .assertions]
    match p with
    | .string | .hexBinary | .base64Binary | .anyURI | .QName | .NOTATION => lengthy
    | .boolean => [.pattern, .whiteSpace, .assertions]
    | .float | .double | .duration => ordered
    | .decimal => [.totalDigits, .fractionDigits] ++ ordered
    | .dt _ => ordered ++ [.explicitTimezone]

/-! ## Parameters of validation -/

/-- An XPath 2.0 evaluator for assertions (4.3.13, delegated to [XPath 2.0]): given the {test}
and the XDM representation of the value (bound to $value), the result of fn:boolean, or `none`
for a dynamic or type error. -/
abbrev XPathEval := String → List AtomicValue → Option Bool

/-- Everything datatype validation depends on beyond the schema. -/
structure ValidationEnv where
  unicode : UnicodeParams
  namespaces : NamespaceContext
  declaredNotations : QNameValue → Bool
  xpath : XPathEval

/-! ## Primitive lexical mappings (2.1 of Datatype Valid) -/

/-- The lexical mapping of each primitive (3.3), returning `none` off its lexical space. -/
def Primitive.lexicalMap (E : ValidationEnv) : Primitive → Str → Option AtomicValue
  | .string, s => if stringRep E.unicode.isXmlChar s then some (.string s) else none
  | .boolean, s => if booleanRep s then some (.boolean (booleanLexicalMap s)) else none
  | .decimal, s => (decimalLexicalMap s).map .decimal
  | .float, s => (floatLexicalMap s).map .float
  | .double, s => (doubleLexicalMap s).map .double
  | .duration, s => if durationLexicalRep s then some (.duration (durationMap s)) else none
  | .dt k, s => (k.lexicalMap s).map (.dt k)
  | .hexBinary, s => if hexBinaryRep s then some (.hexBinary (hexBinaryMap s)) else none
  | .base64Binary, s => if base64BinaryRep s then some (.base64Binary (base64BinaryMap s)) else none
  | .anyURI, s => if s.all E.unicode.isXmlChar then some (.anyURI s) else none
  | .QName, s => (qnameLexicalMap E.unicode E.namespaces s).map .qname
  | .NOTATION, s => match qnameLexicalMap E.unicode E.namespaces s with
    | some q => if E.declaredNotations q then some (.notation q) else none
    | none => none

/-- The canonical mapping of each primitive (none for QName and NOTATION: 3.3.18 "no
·canonical representation· is defined for QName"). -/
def AtomicValue.canonical : AtomicValue → Option Str
  | .string s => some s
  | .boolean b => some (booleanCanonicalMap b)
  | .decimal q => some (decimalCanonicalMap q)
  | .float f => some (floatCanonicalMap f)
  | .double f => some (doubleCanonicalMap f)
  | .duration d => some (durationCanonicalMap d)
  | .dt k v => some (k.canonicalMap v)
  | .hexBinary o => some (hexBinaryCanonical o)
  | .base64Binary o => some (base64BinaryCanonical o)
  | .anyURI s => some s
  | .qname _ | .notation _ => none
  | .untyped s => some s

/-! ## 4.3 facet validation rules -/

/-- 4.3.1.3 / 4.3.2.3 / 4.3.3.3 the length of a value: "1.1 if {primitive type definition} is
string or anyURI ... measured in characters"; "1.2 ... hexBinary or base64Binary ... in octets";
"1.3 if {primitive type definition} is QName or NOTATION, then any {value} is facet-valid"
(`none`); "2 ... list ... measured in list items". -/
def valueLength : SimpleValue → Option Nat
  | .list xs => some xs.length
  | .atom (.string s) | .atom (.anyURI s) => some s.length
  | .atom (.hexBinary o) | .atom (.base64Binary o) => some o.length
  | _ => none

/-- 4.3.11.3 Validation Rule: totalDigits Valid — "v is a decimal value equal to i / 10^n, for
some integers i and n, with | i | < 10^t and 0 ≤ n ≤ t" (the least n is the decimal scale). -/
def totalDigitsValid (t : Nat) (v : Rat) : Bool :=
  isDecimalNumber v && decimalScale v ≤ t && rabs v * pow10 (decimalScale v) < pow10 t

/-- 4.3.12.3 Validation Rule: fractionDigits Valid — "that value is equal to i / 10^n for integer
i and n, with 0 ≤ n ≤ {value}". -/
def fractionDigitsValid (f : Nat) (v : Rat) : Bool := isDecimalNumber v && decimalScale v ≤ f

/-- 4.3.14.3 Validation Rule: explicitOffset Valid (applied to every date/time value; the rule
says "A dateTime value V", Observation). -/
def explicitTimezoneValid (e : ExplicitTimezone) (v : DT7) : Bool :=
  match e with
  | .required => v.timezoneOffset.isSome
  | .prohibited => v.timezoneOffset.isNone
  | .optional => true

/-- The atomic value of a simple value for the order facets (a one-item list is its item). -/
def SimpleValue.asAtom : SimpleValue → Option AtomicValue
  | .atom a => some a
  | .list [a] => some a
  | _ => none

/-- 4.1.4 Validation Rule: Facet Valid for one value-based facet ("the value is facet-valid with
respect to the particular ·constraining facet· as specified below"); `xdm` is the XDM
representation of the value for assertions (`none` if it has none, 4.3.13 rule 1.5). -/
def facetValid (E : ValidationEnv) (xdm : Option (List AtomicValue)) (V : SimpleValue) : Facet → Bool
  | .length n _ => match valueLength V with | some l => l == n | none => true
  | .minLength n _ => match valueLength V with | some l => n ≤ l | none => true
  | .maxLength n _ => match valueLength V with | some l => l ≤ n | none => true
  -- 4.3.5.4 "the value is equal or identical to one of the values specified in {value}"
  | .enumeration vs => vs.any fun w => V.equal w || V.identical w
  -- 4.3.7.3 – 4.3.10.3 "according to the datatype's order relation"
  | .maxInclusive b _ => match V.asAtom with
    | some a => a.compare b == some .lt || a.compare b == some .eq | none => false
  | .maxExclusive b _ => match V.asAtom with | some a => a.compare b == some .lt | none => false
  | .minExclusive b _ => match V.asAtom with | some a => a.compare b == some .gt | none => false
  | .minInclusive b _ => match V.asAtom with
    | some a => a.compare b == some .gt || a.compare b == some .eq | none => false
  | .totalDigits t _ => match V with | .atom (.decimal q) => totalDigitsValid t q | _ => false
  | .fractionDigits f _ => match V with | .atom (.decimal q) => fractionDigitsValid f q | _ => false
  -- 4.3.13.3 "the {test} property of each Assertion ... evaluates to true ... without raising any
  -- dynamic error or type error"; "If V has no ·XDM representation· under T ... V is not
  -- facet-valid"
  | .assertions tests => match xdm with
    | some x => tests.all fun t => E.xpath t x == some true
    | none => tests.isEmpty
  | .explicitTimezone e _ => match V with | .atom (.dt _ v) => explicitTimezoneValid e v | _ => true
  | .pattern _ | .whiteSpace .. => true

/-- 4.3.4.4 Validation Rule: pattern valid — "for each ·regular expression· in its {value}, the
·literal· is among the set of character sequences denoted by the ·regular expression·". -/
def patternValid (U : UnicodeParams) (regexes : List String) (L : Str) : Bool :=
  regexes.all fun r => regexMatches U r L

/-! ## 4.1.4 Datatype Valid -/

/-- The whiteSpace facet value of a definition (none: no normalisation). -/
def STD.whiteSpace (T : STD) : Option WhiteSpace :=
  T.facets.findSome? fun f => match f with | .whiteSpace w _ => some w | _ => none

/-- The result of validating a literal: the value and the XDM representation used for
assertions (4.3.13 clauses 1–4). -/
structure Validated where
  value : SimpleValue
  xdm : List AtomicValue

mutual
/-- 4.1.4 Validation Rule: Datatype Valid. "a ·literal· L is datatype-valid with respect to a
Simple Type Definition T if and only if either T corresponds to a ·special· datatype or all of the
following are true: 1 If there is a pattern in {facets}, then L is pattern valid ... 2.1 If the
{variety} of T is ·atomic·, then L is in the ·lexical space· of the {primitive type definition}
... 2.2 If the {variety} of T is ·list·, then each space-delimited substring of L is Datatype
Valid with respect to the {item type definition} ... 2.3 If the {variety} of T is ·union·, then L
is Datatype Valid with respect to at least one member ... Let B be the ·active basic member· ...
3 V ... is Facet Valid with respect to each member of the {facets} of T which is a ·value-based·
... facet." The literal is assumed already whitespace-normalised for T (pre-lexical facets "do
not take part in checking Datatype Valid"); union members normalise with their own whiteSpace
("In the case of unions the ·pre-lexical· facets to use are those associated with B").
Fuel bounds the depth of the type hierarchy. -/
def datatypeValid (E : ValidationEnv) (S : Schema) : Nat → STD → Str → Option Validated
  | 0, _, _ => none
  | f + 1, T, L =>
    match T.variety, T.primitive with
    | none, _ => some ⟨.atom (.untyped L), [.untyped L]⟩            -- anySimpleType
    | some .atomic, none => some ⟨.atom (.untyped L), [.untyped L]⟩  -- anyAtomicType
    | v, p =>
      let pats := T.facets.flatMap fun x => match x with | .pattern rs => rs | _ => []
      if !patternValid E.unicode pats L then none else
      let r : Option Validated := match v, p with
        | some .atomic, some prim => (prim.lexicalMap E L).map fun a => ⟨.atom a, [a]⟩
        | some .list, _ =>
          match T.itemType.bind S.lookup with
          | some I =>
            match listValid E S f I (splitSpaces L) with
            | some (vs, xs) => some ⟨.list vs, xs⟩
            | none => none
          | none => none
        | some .union, _ => unionValid E S f (T.memberTypes.filterMap S.lookup) L
        | _, _ => none
      match r with
      | none => none
      | some res =>
        if T.facets.all fun x => !x.kind.isValueBased || facetValid E (some res.xdm) res.value x
        then some res else none
/-- 2.2 of Datatype Valid: every item of a list. -/
def listValid (E : ValidationEnv) (S : Schema) : Nat → STD → List Str → Option (List AtomicValue × List AtomicValue)
  | 0, _, _ => none
  | _ + 1, _, [] => some ([], [])
  | f + 1, I, x :: xs =>
    match datatypeValid E S f I x, listValid E S f I xs with
    | some ⟨.atom a, ax⟩, some (vs, xx) => some (a :: vs, ax ++ xx)
    | _, _ => none
/-- 2.3 of Datatype Valid: the first member, in order, which accepts the literal (2.4.1.3 "the
first of its members in order which accepts the instance as valid is the active member type").
Each member first applies its own whiteSpace facet. -/
def unionValid (E : ValidationEnv) (S : Schema) : Nat → List STD → Str → Option Validated
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | f + 1, M :: Ms, L =>
    let L' := match M.whiteSpace with | some w => applyWhiteSpace w L | none => L
    match datatypeValid E S f M L' with
    | some r => some r
    | none => unionValid E S f Ms L
end

/-- Datatype validation of an unnormalised literal: apply T's whiteSpace (the ·pre-lexical·
facet, "the whiteSpace facet is applied first"), then Datatype Valid; fuel 64. -/
def validateLiteral (E : ValidationEnv) (S : Schema) (T : STD) (L : Str) : Option SimpleValue :=
  let L' := match T.whiteSpace with | some w => applyWhiteSpace w L | none => L
  (datatypeValid E S 64 T L').map (·.value)

/-! ## 4.2 fundamental facets -/

/-- 4.2.1 ordered: "It takes the values total, partial, and false". -/
inductive Ordered where
  | false_ | partial_ | total
  deriving DecidableEq, Repr

/-- 4.2.3 cardinality: "One of {finite, countably infinite}". -/
inductive Cardinality where
  | finite | countablyInfinite
  deriving DecidableEq, Repr

/-- The four fundamental facets of a definition. -/
structure FundamentalFacets where
  ordered : Ordered
  bounded : Bool
  cardinality : Cardinality
  numeric : Bool
  deriving DecidableEq, Repr

/-- F.1 the fundamental facets of the 19 primitives (rows of the table). -/
def Primitive.fundamentalFacets : Primitive → FundamentalFacets
  | .string => ⟨.false_, false, .countablyInfinite, false⟩
  | .boolean => ⟨.false_, false, .finite, false⟩
  | .float => ⟨.partial_, true, .finite, true⟩
  | .double => ⟨.partial_, true, .finite, true⟩
  | .decimal => ⟨.total, false, .countablyInfinite, true⟩
  | .duration => ⟨.partial_, false, .countablyInfinite, false⟩
  | .dt _ => ⟨.partial_, false, .countablyInfinite, false⟩
  | .hexBinary | .base64Binary | .anyURI | .QName | .NOTATION => ⟨.false_, false, .countablyInfinite, false⟩

/-- Whether the facets contain one of the given kinds. -/
def hasKind (fs : List Facet) (ks : List FacetKind) : Bool := fs.any fun f => ks.contains f.kind

/-- The basic (non-union) members of a union, with fuel. -/
def basicMembers (S : Schema) : Nat → STD → List STD
  | 0, _ => []
  | f + 1, T =>
    if T.variety == some .union then (T.memberTypes.filterMap S.lookup).flatMap (basicMembers S f)
    else [T]

/-- Whether a definition is primitive: atomic and its own {primitive type definition}, i.e. its
base is anyAtomicType (4.1.6 "{base type definition} anyAtomicType Definition"). -/
def STD.isPrimitive (T : STD) : Bool := T.variety == some .atomic && T.base == some "anyAtomicType" && T.primitive.isSome

mutual
/-- 4.2.1.1 / 4.2.2.1 / 4.2.3.1 / 4.2.4.1 the fundamental facets of a definition, computed from
{variety}, {facets}, {base type definition} and {member type definitions}. -/
def fundamentalFacets (S : Schema) : Nat → STD → Option FundamentalFacets
  | 0, _ => none
  | f + 1, T =>
    match T.variety with
    | none => none  -- anySimpleType: "{fundamental facets} The empty set"
    | some .atomic =>
      match T.primitive with
      | none => none  -- anyAtomicType
      | some p =>
        if T.isPrimitive then some p.fundamentalFacets else
        match T.base.bind S.lookup with
        | none => none
        | some B =>
          match fundamentalFacets S f B with
          | none => none
          | some bf =>
            let fs := T.facets
            let hasMin := hasKind fs [.minInclusive, .minExclusive]
            let hasMax := hasKind fs [.maxInclusive, .maxExclusive]
            let dateLike := match p with
              | .dt .date | .dt .gYearMonth | .dt .gYear | .dt .gMonthDay | .dt .gDay | .dt .gMonth => true
              | _ => false
            let finite := bf.cardinality == .finite || hasKind fs [.length, .maxLength, .totalDigits] ||
              (hasMin && hasMax && (hasKind fs [.fractionDigits] || dateLike))
            some ⟨bf.ordered, hasMin && hasMax, if finite then .finite else .countablyInfinite, bf.numeric⟩
    | some .list =>
      let itemFinite := match T.itemType.bind S.lookup with
        | some I => (fundamentalFacets S f I).map (·.cardinality) == some .finite
        | none => false
      let lenOK := hasKind T.facets [.length] || (hasKind T.facets [.minLength] && hasKind T.facets [.maxLength])
      some ⟨.false_, false, if lenOK && itemFinite then .finite else .countablyInfinite, false⟩
    | some .union =>
      let members := T.memberTypes.filterMap S.lookup
      let mffs := members.filterMap (fundamentalFacets S f)
      let basics := basicMembers S f T
      let prims := basics.map (·.primitive)
      let samePrim := basics.all (·.variety == some .atomic) &&
        (match prims with | p :: ps => p.isSome && ps.all (· == p) | [] => false)
      let ordered :=
        if samePrim then (match prims with
          | some p :: _ => p.fundamentalFacets.ordered | _ => .partial_)
        else if mffs.all (·.ordered == .false_) then .false_ else .partial_
      some ⟨ordered, mffs.all (·.bounded) && samePrim,
        if mffs.all (·.cardinality == .finite) then .finite else .countablyInfinite,
        mffs.all (·.numeric)⟩
end

/-! ## 4.3 schema component constraints on a restriction step -/

/-- Look up the facet of a kind. -/
def findFacet (fs : List Facet) (k : FacetKind) : Option Facet := fs.find? (·.kind == k)

/-- The numeric value of a length-like facet. -/
def Facet.natValue : Facet → Option Nat
  | .length n _ | .minLength n _ | .maxLength n _ | .totalDigits n _ | .fractionDigits n _ => some n
  | _ => none

/-- The value of an order facet. -/
def Facet.boundValue : Facet → Option AtomicValue
  | .maxInclusive v _ | .maxExclusive v _ | .minExclusive v _ | .minInclusive v _ => some v
  | _ => none

/-- The whiteSpace facet ordering of 4.3.6.4. -/
def whiteSpaceRestrictionError (child parent : WhiteSpace) : Bool :=
  -- "1 {value} is replace or preserve and the {value} of the parent whiteSpace is collapse
  --  2 {value} is preserve and the {value} of the parent whiteSpace is replace"
  ((child == .replace || child == .preserve) && parent == .collapse) ||
  (child == .preserve && parent == .replace)

/-- Order helpers on facet values. -/
def vLt (a b : AtomicValue) : Bool := a.compare b == some .lt
/-- `a ≤ b` in the datatype's order. -/
def vLe (a b : AtomicValue) : Bool := a.compare b == some .lt || a.compare b == some .eq

/-- The errors of a restriction: `base` is the {base type definition}'s {facets}, `step` the
facets specified in this derivation step, `fs` the resulting {facets}. One string per violated
constraint of 4.3.1.4 – 4.3.14.4 (each named as in the specification). -/
def restrictionErrors (base step fs : List Facet) : List String :=
  let get (k : FacetKind) (l : List Facet) := findFacet l k
  let nat (k : FacetKind) (l : List Facet) := (get k l).bind Facet.natValue
  let bnd (k : FacetKind) (l : List Facet) := (get k l).bind Facet.boundValue
  let check (b : Bool) (msg : String) : List String := if b then [msg] else []
  -- fixed facets: "types for which the current type is the {base type definition} must not
  -- specify a value ... other than {value}"
  (base.filter (·.fixed)).flatMap (fun pf =>
      match get pf.kind step with
      | some cf => check (cf.unfix != pf.unfix) "fixed facet changed"
      | none => []) ++
  -- 4.3.1.4 length and minLength or maxLength (clauses 1.1 and 2.1; clauses 1.2 and 2.2 about
  -- the derivation history are not checked here)
  (match nat .length fs, nat .minLength fs with
   | some l, some m => check (decide (m > l)) "length and minLength or maxLength" | _, _ => []) ++
  (match nat .length fs, nat .maxLength fs with
   | some l, some m => check (decide (l > m)) "length and minLength or maxLength" | _, _ => []) ++
  -- length valid restriction
  (match nat .length base, nat .length step with
   | some p, some c => check (c != p) "length valid restriction" | _, _ => []) ++
  -- 4.3.2.4 minLength <= maxLength; minLength valid restriction
  (match nat .minLength fs, nat .maxLength fs with
   | some a, some b => check (decide (a > b)) "minLength <= maxLength" | _, _ => []) ++
  (match nat .minLength base, nat .minLength step with
   | some p, some c => check (decide (c < p)) "minLength valid restriction" | _, _ => []) ++
  -- 4.3.3.4 maxLength valid restriction
  (match nat .maxLength base, nat .maxLength step with
   | some p, some c => check (decide (c > p)) "maxLength valid restriction" | _, _ => []) ++
  -- 4.3.6.4 whiteSpace valid restriction
  (match get .whiteSpace base, get .whiteSpace step with
   | some (.whiteSpace p _), some (.whiteSpace c _) => check (whiteSpaceRestrictionError c p) "whiteSpace valid restriction"
   | _, _ => []) ++
  -- 4.3.7.4 minInclusive <= maxInclusive; maxInclusive valid restriction
  (match bnd .minInclusive fs, bnd .maxInclusive fs with
   | some a, some b => check (vLt b a) "minInclusive <= maxInclusive" | _, _ => []) ++
  (match bnd .maxInclusive step with
   | some v =>
     (match bnd .maxInclusive base with | some p => check (vLt p v) "maxInclusive valid restriction 1" | none => []) ++
     (match bnd .maxExclusive base with | some p => check (vLe p v) "maxInclusive valid restriction 2" | none => []) ++
     (match bnd .minInclusive base with | some p => check (vLt v p) "maxInclusive valid restriction 3" | none => []) ++
     (match bnd .minExclusive base with | some p => check (vLe v p) "maxInclusive valid restriction 4" | none => [])
   | none => []) ++
  -- 4.3.8.4 maxInclusive and maxExclusive; minExclusive <= maxExclusive; maxExclusive valid restriction
  check (hasKind step [.maxInclusive] && hasKind step [.maxExclusive]) "maxInclusive and maxExclusive" ++
  (match bnd .minExclusive fs, bnd .maxExclusive fs with
   | some a, some b => check (vLt b a) "minExclusive <= maxExclusive" | _, _ => []) ++
  (match bnd .maxExclusive step with
   | some v =>
     (match bnd .maxExclusive base with | some p => check (vLt p v) "maxExclusive valid restriction 1" | none => []) ++
     (match bnd .maxInclusive base with | some p => check (vLt p v) "maxExclusive valid restriction 2" | none => []) ++
     (match bnd .minInclusive base with | some p => check (vLe v p) "maxExclusive valid restriction 3" | none => []) ++
     (match bnd .minExclusive base with | some p => check (vLe v p) "maxExclusive valid restriction 4" | none => [])
   | none => []) ++
  -- 4.3.9.4 minInclusive and minExclusive; minExclusive < maxInclusive; minExclusive valid restriction
  check (hasKind step [.minInclusive] && hasKind step [.minExclusive]) "minInclusive and minExclusive" ++
  (match bnd .minExclusive fs, bnd .maxInclusive fs with
   | some a, some b => check (vLe b a) "minExclusive < maxInclusive" | _, _ => []) ++
  (match bnd .minExclusive step with
   | some v =>
     (match bnd .minExclusive base with | some p => check (vLt v p) "minExclusive valid restriction 1" | none => []) ++
     (match bnd .minInclusive base with | some p => check (vLt v p) "minExclusive valid restriction 2" | none => []) ++
     (match bnd .maxInclusive base with | some p => check (vLe p v) "minExclusive valid restriction 3" | none => []) ++
     (match bnd .maxExclusive base with | some p => check (vLe p v) "minExclusive valid restriction 4" | none => [])
   | none => []) ++
  -- 4.3.10.4 minInclusive < maxExclusive; minInclusive valid restriction
  (match bnd .minInclusive fs, bnd .maxExclusive fs with
   | some a, some b => check (vLe b a) "minInclusive < maxExclusive" | _, _ => []) ++
  (match bnd .minInclusive step with
   | some v =>
     (match bnd .minInclusive base with | some p => check (vLt v p) "minInclusive valid restriction 1" | none => []) ++
     (match bnd .maxInclusive base with | some p => check (vLt p v) "minInclusive valid restriction 2" | none => []) ++
     (match bnd .minExclusive base with | some p => check (vLe v p) "minInclusive valid restriction 3" | none => []) ++
     (match bnd .maxExclusive base with | some p => check (vLe p v) "minInclusive valid restriction 4" | none => [])
   | none => []) ++
  -- 4.3.11.4 totalDigits valid restriction
  (match nat .totalDigits base, nat .totalDigits step with
   | some p, some c => check (decide (c > p)) "totalDigits valid restriction" | _, _ => []) ++
  -- 4.3.12.4 fractionDigits less than or equal to totalDigits; fractionDigits valid restriction
  (match nat .fractionDigits fs, nat .totalDigits fs with
   | some a, some b => check (decide (a > b)) "fractionDigits less than or equal to totalDigits" | _, _ => []) ++
  (match nat .fractionDigits base, nat .fractionDigits step with
   | some p, some c => check (decide (c > p)) "fractionDigits valid restriction" | _, _ => []) ++
  -- 4.3.14.4 timezone valid restriction
  (match get .explicitTimezone base, get .explicitTimezone step with
   | some (.explicitTimezone p _), some (.explicitTimezone c _) =>
     check (p != .optional && c != p) "timezone valid restriction"
   | _, _ => [])

/-- 4.1.2 {facets} for the <restriction> alternative: "the set of Constraining Facet components
obtained by overlaying the {facets} of the {base type definition} with the set of Constraining
Facet components corresponding to those [children] of <restriction> which specify facets".
The overlay rule itself is in Part 1 (Simple Type Restriction (Facets)); modelling choice: a
facet of the step replaces the base facet of the same kind, except that pattern values and
assertions accumulate (4.3.4.5 "any member of the {value} of the pattern facet on the {base type
definition} ... also a member"; 4.3.13.4 "a prefix of the {value}"). -/
def overlayFacets (base step : List Facet) : List Facet :=
  let kept := base.filter fun b => match b with
    | .pattern _ | .assertions _ => true
    | _ => !(step.any (·.kind == b.kind))
  let merged := kept.map fun b => match b with
    | .pattern ps => .pattern (ps ++ step.flatMap fun s => match s with | .pattern qs => qs | _ => [])
    | .assertions ts => .assertions (ts ++ step.flatMap fun s => match s with | .assertions us => us | _ => [])
    | x => x
  let added := step.filter fun s => match s with
    | .pattern _ => !(base.any (·.kind == .pattern))
    | .assertions _ => !(base.any (·.kind == .assertions))
    | _ => true
  merged ++ added

/-- A restriction step: the new definition and the errors of its facets (4.1.5 applicability, and
the 4.3 constraints). Also checks that {final} of the base does not contain restriction. -/
def restrictSTD (B : STD) (name : String) (step : List Facet) : STD × List String :=
  let fs := overlayFacets B.facets step
  let T : STD :=
    { name, base := some B.name, facets := fs, variety := B.variety,
      primitive := B.primitive, itemType := B.itemType, memberTypes := B.memberTypes }
  let applicable := applicableFacets B.variety B.primitive
  let errs := (step.filter fun f => !applicable.contains f.kind).map (fun _ => "Applicable Facets") ++
    (if B.final.contains .restriction then ["final"] else []) ++
    restrictionErrors B.facets step fs
  (T, errs)

/-- 4.1.2 {facets} for the <list> alternative: "a set with one member, a whiteSpace facet with
{value} = collapse and {fixed} = true". -/
def listSTD (name item : String) : STD :=
  { name, base := some "anySimpleType", variety := some .list, itemType := some item,
    facets := [.whiteSpace .collapse true] }

/-- 4.1.2 {facets} for the <union> alternative: "otherwise the empty set". -/
def unionSTD (name : String) (members : List String) : STD :=
  { name, base := some "anySimpleType", variety := some .union, memberTypes := members }

/-! ## Validation of the facet rules -/

/-- 4.3.11 / 4.3.12: totalDigits 3 admits 999 and 9.99 but not 1000 or 0.0001; fractionDigits 2
admits 1.25 but not 1.255. -/
theorem digits_facets_examples :
    totalDigitsValid 3 999 = true ∧ totalDigitsValid 3 ((999 : Rat) / 100) = true ∧
    totalDigitsValid 3 1000 = false ∧ totalDigitsValid 3 ((1 : Rat) / 10000) = false ∧
    totalDigitsValid 3 ((1 : Rat) / 100) = true ∧
    fractionDigitsValid 2 ((5 : Rat) / 4) = true ∧ fractionDigitsValid 2 ((251 : Rat) / 200) = false := by
  decide +kernel

/-- 4.3.6.4 whiteSpace valid restriction: collapse can only be kept; replace can become
collapse; preserve can become anything. The note "In order of increasing restrictiveness, the
legal values for the whiteSpace facet are preserve, collapse, and replace" disagrees with the
rule, under which the order is preserve, replace, collapse (Observation). -/
theorem whiteSpace_restriction_order :
    whiteSpaceRestrictionError .replace .collapse = true ∧
    whiteSpaceRestrictionError .preserve .collapse = true ∧
    whiteSpaceRestrictionError .preserve .replace = true ∧
    whiteSpaceRestrictionError .collapse .replace = false ∧
    whiteSpaceRestrictionError .replace .preserve = false ∧
    whiteSpaceRestrictionError .collapse .preserve = false := by
  decide +kernel

/-- 4.1.2 {final} mapping. -/
theorem final_mapping_examples :
    finalOf [] = [] ∧ finalOf "#all".toList = [.restriction, .extension, .list, .union] ∧
    finalOf "list union".toList = [.list, .union] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XsdDatatypes
