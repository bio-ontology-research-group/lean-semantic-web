import Owl2Verify.SemWeb.Full.XsdDatatypes.Builtins

/-!
# XSD 1.1 Part 2 — schema component constraints not covered by `Facets` (completion pass)

* 2.4.1.3 ·transitive membership·, ·intervening unions·, and the rule that "The ·transitive
  membership· of a ·union· must not contain the ·union· itself, nor any datatype ·derived· or
  ·constructed· from the ·union·";
* 4.1.1 the constraints stated in prose on the properties of a Simple Type Definition;
* 4.3.1.4 clauses 1.2 and 2.2 of "length and minLength or maxLength" (derivation history);
* 4.3.4.3 "Pattern value", 4.3.4.5 "Valid restriction of pattern", 4.3.13.4 "Valid restriction
  of assertions" as explicit checks (for "born-binary" components);
* 4.3.5.5 "enumeration valid restriction" (a `Prop`, with a sound executable check);
* 3.3.19 "enumeration facet value required for NOTATION";
* 4.3.13.3 ·nearest built-in datatype· and the dynamic types of the ·XDM representation·;
* G.4.2.4 the user option of treating unrecognised block names as errors (and the warning).
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-! ## 2.4.1.3 transitive membership and intervening unions -/

/-- 2.4.1.3 "The transitive membership of a ·union· is the set of its own ·member types·, and the
·member types· of its members, and so on" (fuel bounds the depth; with a cycle the fuel runs out
after repeating members, which is enough to detect the cycle). -/
def transitiveMembership (S : Schema) : Nat → STD → List STD
  | 0, _ => []
  | f + 1, U =>
    let ms := U.memberTypes.filterMap S.lookup
    ms ++ ms.flatMap (transitiveMembership S f)

/-- 2.4.1.3 the ·basic members·: "Those members of the ·transitive membership· of a ·union·
datatype U which are themselves not ·union· datatypes". -/
def basicMembersTM (S : Schema) (f : Nat) (U : STD) : List STD :=
  (transitiveMembership S f U).filter (·.variety != some .union)

/-- 2.4.1.3 ·intervening unions·: every sequence of ·union· datatypes "such that the first is one of
the ·member types· of U, each is one of the ·member types· of its predecessor in the sequence, and M
is one of the ·member types· of the last in the sequence"; "When M is one of the ·member types· of
U, the set of intervening unions is the empty set" (the empty sequence). -/
def interveningUnions (S : Schema) : Nat → STD → String → List (List String)
  | 0, _, _ => []
  | f + 1, U, m =>
    U.memberTypes.flatMap fun n =>
      (if n == m then [[]] else []) ++
      match S.lookup n with
      | some N => if N.variety == some .union then (interveningUnions S f N m).map (n :: ·) else []
      | none => []

/-- The definitions a definition refers to: its {base type definition}, {item type definition}
and {member type definitions}. -/
def STD.directDependencies (T : STD) : List String :=
  T.base.toList ++ T.itemType.toList ++ T.memberTypes

/-- "·derived· or ·constructed· from": `a` reaches `b` through base, item and member links. -/
def dependsOn (S : Schema) : Nat → String → String → Bool
  | 0, _, _ => false
  | f + 1, a, b =>
    match S.lookup a with
    | none => false
    | some A => A.directDependencies.any fun d => d == b || dependsOn S f d b

/-- 2.4.1.3 "The ·transitive membership· of a ·union· must not contain the ·union· itself, nor any
datatype ·derived· or ·constructed· from the ·union·." Fuel: the size of the schema plus one. -/
def unionCycleError (S : Schema) (U : STD) : Bool :=
  U.variety == some .union &&
  (transitiveMembership S (S.length + 1) U).any fun M =>
    M.name == U.name || dependsOn S (S.length + 1) M.name U.name

/-! ## 4.1.1 constraints on the properties of a Simple Type Definition -/

/-- The two ·special· definitions. -/
def isSpecialName (n : String) : Bool := n == "anySimpleType" || n == "anyAtomicType"

/-- 4.1.1, the constraints stated with the properties (one message per violated sentence):
{base type definition} "Required" (anyType, outside this model, for anySimpleType);
{variety} "Required for all Simple Type Definitions except ·anySimpleType·";
{primitive type definition} "With one exception, required if {variety} is atomic, otherwise must
be absent. The exception is ·anyAtomicType·";
{item type definition} "Required if {variety} is list, otherwise must be absent", and "must be a
primitive or ordinary simple type definition with {variety} = atomic, or an ordinary simple type
definition with {variety} = union whose basic members are all atomic";
{member type definitions} "Must be present (but may be empty) if {variety} is union, otherwise must
be absent" and "must not contain any special type definitions";
"If {variety} is ·atomic· then the {variety} of {base type definition} must be ·atomic·, unless the
{base type definition} is anySimpleType". (In this model an absent {member type definitions} is
the empty list, so "present but empty" and "absent" cannot be told apart.) -/
def STD.componentErrors (S : Schema) (T : STD) : List String :=
  let check (b : Bool) (m : String) : List String := if b then [m] else []
  let fuel := S.length + 1
  check (T.name != "anySimpleType" && (T.base.bind S.lookup).isNone) "{base type definition} required" ++
  check (T.name != "anySimpleType" && T.variety.isNone) "{variety} required" ++
  check (T.variety == some .atomic && T.name != "anyAtomicType" && T.primitive.isNone)
    "{primitive type definition} required" ++
  check (T.variety != some .atomic && T.primitive.isSome) "{primitive type definition} must be absent" ++
  check ((T.variety == some .list) != T.itemType.isSome) "{item type definition} iff list" ++
  (match T.variety, T.itemType.bind S.lookup with
   | some .list, some I =>
     check (isSpecialName I.name) "item type is special" ++
     check (I.variety == some .list) "item type is a list" ++
     check (I.variety == some .union &&
       (basicMembersTM S fuel I).any (·.variety != some .atomic)) "item type has non-atomic basic members"
   | some .list, none => ["item type unresolved"]
   | _, _ => []) ++
  check (T.variety != some .union && !T.memberTypes.isEmpty) "{member type definitions} must be absent" ++
  check (T.memberTypes.any isSpecialName) "member types contain a special type definition" ++
  check (T.memberTypes.any fun n => (S.lookup n).isNone) "member type unresolved" ++
  check (T.variety == some .atomic && T.base != some "anySimpleType" &&
    ((T.base.bind S.lookup).map (·.variety) != some (some .atomic))) "base of atomic is atomic"

/-- 4.1.1 "Except for anonymous Simple Type Definitions (those with no {name}), Simple Type
Definitions must be uniquely identified within a schema" (anonymous definitions carry generated
names in this model, so all names must be distinct). -/
def Schema.namesUnique (S : Schema) : Bool := decide (S.map (·.name)).Nodup

/-- The component constraints (4.1.1 and the 2.4.1.3 cycle rule) of the definitions `Ts` of
schema `S`, with the definition's name. -/
def Schema.componentErrorsFor (S : Schema) (Ts : List STD) : List (String × String) :=
  Ts.flatMap fun T =>
    (T.componentErrors S).map (T.name, ·) ++
    (if unionCycleError S T then [(T.name, "union transitive membership contains the union")] else [])

/-- All component constraints of a schema: unique names, and 4.1.1 and 2.4.1.3 for every
definition. -/
def Schema.componentErrors (S : Schema) : List (String × String) :=
  (if S.namesUnique then [] else [("schema", "names not unique")]) ++ S.componentErrorsFor S

/-! ## 4.3.1.4 length and minLength or maxLength, clauses 1.2 and 2.2 -/

/-- The definitions from which `T` is derived by one or more ·restriction· steps: the chain of
{base type definition}s, stopping where a list or union is ·constructed· from anySimpleType
(that step is construction, not restriction). -/
def restrictionAncestors (S : Schema) : Nat → STD → List STD
  | 0, _ => []
  | f + 1, T =>
    match T.base.bind S.lookup with
    | none => []
    | some B =>
      if B.name == "anySimpleType" && (T.variety == some .list || T.variety == some .union) then []
      else B :: restrictionAncestors S f B

/-- 4.3.1.4 "If length is a member of {facets} then 1 It is an error for minLength to be a member
of {facets} unless 1.1 the {value} of minLength <= the {value} of length and 1.2 there is some type
definition from which this one is derived by one or more ·restriction· steps in which minLength has
the same {value} and length is not specified. 2 ... maxLength ... 2.1 the {value} of length <= the
{value} of maxLength and 2.2 ... maxLength has the same {value} and length is not specified."
Clauses 1.1 and 2.1 are in `restrictionErrors`; this function checks 1.2 and 2.2. -/
def lengthHistoryErrors (S : Schema) (T : STD) : List String :=
  let nat (k : FacetKind) (l : List Facet) := (findFacet l k).bind Facet.natValue
  let anc := restrictionAncestors S (S.length + 1) T
  let clause (k : FacetKind) (msg : String) : List String :=
    match nat .length T.facets, nat k T.facets with
    | some _, some v =>
      if anc.any (fun A => nat k A.facets == some v && (nat .length A.facets).isNone) then [] else [msg]
    | _, _ => []
  clause .minLength "length and minLength or maxLength 1.2" ++
  clause .maxLength "length and minLength or maxLength 2.2"

/-! ## 4.3.4.3, 4.3.4.5, 4.3.13.4, G.4.2.4: patterns and assertions -/

/-- The block names used in a character class escape. -/
def CharClassEsc.blockNames : CharClassEsc → List Str
  | .cat (.block n) => [n]
  | .compl (.block n) => [n]
  | _ => []

/-- The block names used in a character group part. -/
def CharGroupPart.blockNames : CharGroupPart → List Str
  | .esc e => e.blockNames
  | _ => []

/-- The block names used in a character group. -/
def CharGroup.blockNames : CharGroup → List Str
  | .pos ps => ps.flatMap CharGroupPart.blockNames
  | .neg ps => ps.flatMap CharGroupPart.blockNames
  | .subtract g h => g.blockNames ++ h.blockNames

/-- The block names used in a character class. -/
def CharClass.blockNames : CharClass → List Str
  | .esc e => e.blockNames
  | .expr g => g.blockNames
  | _ => []

mutual
/-- The block names (·normalized block names·, the part after 'Is') used in a regular expression. -/
def RegExp.blockNames : RegExp → List Str
  | .branch b => b.blockNames
  | .alt b r => b.blockNames ++ r.blockNames
/-- The block names used in a branch. -/
def Branch.blockNames : Branch → List Str
  | .nil => []
  | .cons p b => p.blockNames ++ b.blockNames
/-- The block names used in a piece. -/
def Piece.blockNames : Piece → List Str
  | .mk a _ => a.blockNames
/-- The block names used in an atom. -/
def Atom.blockNames : Atom → List Str
  | .normalChar _ => []
  | .charClass c => c.blockNames
  | .paren r => r.blockNames
end

/-- G.4.2.4 "Processors should issue a warning if they encounter a regular expression using a
block name they do not recognize": the unrecognised block names of a regular expression. -/
def unrecognizedBlockNames (U : UnicodeParams) (r : RegExp) : List Str :=
  r.blockNames.filter fun n => !U.isKnownBlock n

/-- 4.3.4.3 Schema Representation Constraint: Pattern value — "The actual value of the value
[attribute] must be a ·regular expression· as defined in Regular Expressions (§G)"; and G.4.2.4
"Processors may ·at user option· treat unrecognized block names as ·errors· in the schema"
(`unknownBlocksAreErrors` is that user option, H.1). -/
def patternValueErrors (U : UnicodeParams) (unknownBlocksAreErrors : Bool) (pat : Str) : List String :=
  match parseRegex pat with
  | none => ["Pattern value"]
  | some r =>
    if unknownBlocksAreErrors && !(unrecognizedBlockNames U r).isEmpty then ["unrecognized block name"]
    else []

/-- The regular expressions of the pattern facets in a facet set. -/
def patternValues (fs : List Facet) : List String :=
  fs.flatMap fun f => match f with | .pattern rs => rs | _ => []

/-- The assertions of the assertions facets in a facet set. -/
def assertionValues (fs : List Facet) : List String :=
  fs.flatMap fun f => match f with | .assertions ts => ts | _ => []

/-- 4.3.4.5 Schema Component Constraint: Valid restriction of pattern — "It is an ·error· if
there is any member of the {value} of the pattern facet on the {base type definition} which is not
also a member of the {value}". -/
def patternRestrictionValid (base fs : List Facet) : Bool :=
  (patternValues base).all (patternValues fs).contains

/-- 4.3.13.4 Schema Component Constraint: Valid restriction of assertions — "The {value} of the
assertions facet on the {base type definition} must be a prefix of the {value}". -/
def assertionsRestrictionValid (base fs : List Facet) : Bool :=
  (assertionValues base).isPrefixOf (assertionValues fs)

/-! ## 4.3.5.5 enumeration valid restriction -/

/-- Join literals with single spaces (the canonical literal of a list, 2.4.1.2). -/
def joinSpaces : List Str → Str
  | [] => []
  | [x] => x
  | x :: xs => x ++ ' ' :: joinSpaces xs

/-- The canonical literal of a simple value: an atom's canonical representation; for a list, "the
·canonical representation· of each item, separated by single spaces" (2.4.1.2). None for QName and
NOTATION values. -/
def SimpleValue.canonicalLiteral : SimpleValue → Option Str
  | .atom a => a.canonical
  | .list xs => (xs.mapM AtomicValue.canonical).map joinSpaces

/-- 4.3.5.5 Schema Component Constraint: enumeration valid restriction — "It is an ·error· if any
member of {value} is not in the ·value space· of {base type definition}". A value is in the value
space of `B` if some ·literal· is datatype-valid for `B` and maps to it. -/
def enumerationValidRestriction (E : ValidationEnv) (S : Schema) (B : STD) (vs : List SimpleValue) : Prop :=
  ∀ v ∈ vs, ∃ L : Str, (datatypeValid E S 64 B L).map (·.value) = some v

/-- A sound executable check for 4.3.5.5: the canonical literal of each value is datatype-valid
for `B` and maps back to it. (It can fail for a value whose canonical form is excluded by a
pattern of `B` although another literal of it is allowed; then it reports an error the
specification does not.) -/
def enumerationRestrictionCheck (E : ValidationEnv) (S : Schema) (B : STD) (vs : List SimpleValue) : Bool :=
  vs.all fun v => match v.canonicalLiteral with
    | some L => (datatypeValid E S 64 B L).map (·.value) == some v
    | none => false

/-- The executable check is sound for 4.3.5.5. -/
theorem enumerationRestrictionCheck_sound (E : ValidationEnv) (S : Schema) (B : STD) (vs : List SimpleValue)
    (h : enumerationRestrictionCheck E S B vs = true) : enumerationValidRestriction E S B vs := by
  intro v hv
  have h1 := List.all_eq_true.mp h v hv
  cases hc : v.canonicalLiteral with
  | none => simp [hc] at h1
  | some L =>
    simp only [hc] at h1
    exact ⟨L, by simpa using h1⟩

/-! ## 3.3.19 enumeration facet value required for NOTATION -/

/-- 3.3.19 Schema Component Constraint: enumeration facet value required for NOTATION — "It is
(with one exception) an ·error· for NOTATION to be used directly to validate a literal as described
in Datatype Valid (§4.1.4): only datatypes ·derived· from NOTATION by specifying a value for
·enumeration· can be used to validate literals." -/
def notationDirectUseError (T : STD) : Bool :=
  T.variety == some .atomic && T.primitive == some Primitive.NOTATION && !hasKind T.facets [.enumeration]

/-- Datatype validation that refuses a NOTATION type without enumeration (3.3.19). The exception
("the ·literals· used to enumerate the allowed values may be ... validated directly against
NOTATION") is `validateLiteral` itself. -/
def validateLiteralChecked (E : ValidationEnv) (S : Schema) (T : STD) (L : Str) : Option SimpleValue :=
  if notationDirectUseError T then none else validateLiteral E S T L

/-! ## 4.3.13.3 nearest built-in datatype, dynamic types of the XDM representation -/

/-- 4.3.13.3 "the nearest built-in datatype to T is the first ·built-in· datatype encountered in
following the chain of links connecting each datatype to its ·base type·. If T is a ·built-in·
datatype, then the nearest built-in datatype of T is T itself". -/
def nearestBuiltin (S : Schema) : Nat → STD → Option String
  | 0, _ => none
  | f + 1, T =>
    if builtinNames.contains T.name then some T.name
    else (T.base.bind S.lookup).bind (nearestBuiltin S f)

mutual
/-- 4.3.13.3 the dynamic types of the ·XDM representation· of the value of literal `L` under `T`:
"1 If T = ·xs:anySimpleType· or ·xs:anyAtomicType· then ... the dynamic type of X is
xs:untypedAtomic. 2 If T . {variety} = atomic, then let T2 be the ·nearest built-in datatype· to
T. If V is a member of the ·value space· of T2, then ... the dynamic type of X is T2" (a value
validated against T is always in the value space of T2, since T restricts T2, so the "Otherwise"
branch does not arise here); "3 ... list ... each atomic value being the ·XDM representation· of
the corresponding item in the list V under T . {item type definition}. 4 ... union ... under the
·active basic member·". `L` is the whitespace-normalised literal. -/
def xdmDynamicTypes (E : ValidationEnv) (S : Schema) : Nat → STD → Str → Option (List String)
  | 0, _, _ => none
  | f + 1, T, L =>
    if isSpecialName T.name then some ["untypedAtomic"] else
    match T.variety with
    | some .atomic => (nearestBuiltin S (f + 1) T).map ([·])
    | some .list =>
      match T.itemType.bind S.lookup with
      | some I => xdmListTypes E S f I (splitSpaces L)
      | none => none
    | some .union => xdmUnionTypes E S f (T.memberTypes.filterMap S.lookup) L
    | none => some ["untypedAtomic"]
/-- Clause 3 for each list item. -/
def xdmListTypes (E : ValidationEnv) (S : Schema) : Nat → STD → List Str → Option (List String)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | f + 1, I, x :: xs =>
    match xdmDynamicTypes E S f I x, xdmListTypes E S f I xs with
    | some a, some b => some (a ++ b)
    | _, _ => none
/-- Clause 4: the first member (after its own whiteSpace) that accepts the literal. -/
def xdmUnionTypes (E : ValidationEnv) (S : Schema) : Nat → List STD → Str → Option (List String)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | f + 1, M :: Ms, L =>
    let L' := match M.whiteSpace with | some w => applyWhiteSpace w L | none => L
    if (datatypeValid E S 64 M L').isSome then xdmDynamicTypes E S f M L'
    else xdmUnionTypes E S f Ms L
end

end Owl2Verify.SemWeb.Full.XsdDatatypes
