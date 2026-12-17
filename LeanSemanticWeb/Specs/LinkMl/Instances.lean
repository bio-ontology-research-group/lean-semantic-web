/-!
  LeanSemanticWeb.Specs.LinkMl.Instances

  LinkML specification (draft, `linkml-model` site version "latest", fetched 12 December 2026),
  Part 1 (Introduction: the BNF list meta-production) and Part 2 (LinkML Instances: the abstract
  functional instance syntax, atomic values, identity conditions, the instance accessor syntax).

  All string processing is done on character lists by structural recursion, so that `decide`
  can evaluate the specification's examples. Instances have no derived `DecidableEq` (core Lean
  cannot derive it for this nested type); equality checks use the Boolean `Instance.beq`.

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.LinkMl

/-! ## Character-list helpers -/

/-- Membership of a string in a list, by structural recursion. -/
def memS (x : String) : List String → Bool
  | [] => false
  | y :: ys => x == y || memS x ys

/-- No duplicates in a list of strings. -/
def nodupS : List String → Bool
  | [] => true
  | x :: xs => !memS x xs && nodupS xs

/-- Drop white space (space, tab, line feed, carriage return). -/
def skipWs : List Char → List Char
  | c :: cs => if c == ' ' || c == '\n' || c == '\t' || c == '\r' then skipWs cs else c :: cs
  | [] => []

/-- Split off the longest prefix whose characters satisfy `p`. -/
def spanC (p : Char → Bool) : List Char → List Char × List Char
  | c :: cs => if p c then (c :: (spanC p cs).1, (spanC p cs).2) else ([], c :: cs)
  | [] => ([], [])

/-- `pre` is a prefix of `l`; returns the remainder. -/
def dropPre : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | a :: as, b :: bs => if a == b then dropPre as bs else none

/-- Join with a separator. -/
def joinSep (sep : List Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinSep sep xs

/-! ## Part 1: the list meta-production -/

/-- Part 1, "BNF": the meta-production `<NT>List ::= [ <NT> { ',' <NT>List } ]`, as a
derivability relation on token lists, given derivability `NT` for the nonterminal. -/
inductive NTList {τ : Type} (NT : List τ → Prop) (comma : τ) : List τ → Prop
  | empty : NTList NT comma []
  | cons (x : List τ) (rest : List (List τ)) :
      NT x → (∀ r ∈ rest, NTList NT comma r) →
      NTList NT comma (x ++ rest.flatMap (fun r => comma :: r))

/-- The meta-production, read literally, derives a list with an empty element between two
commas (`a,,b`), because the inner `<NT>List` may be empty (Observation 1). -/
theorem ntlist_allows_empty_element :
    NTList (fun x => x = ['a'] ∨ x = ['b']) ',' ['a', ',', ',', 'b'] := by
  have hb : NTList (fun x => x = ['a'] ∨ x = ['b']) ',' ['b'] :=
    NTList.cons ['b'] [] (Or.inr rfl) (by intro r hr; cases hr)
  exact NTList.cons ['a'] [[], ['b']] (Or.inl rfl) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h
    · subst h; exact NTList.empty
    · subst h; exact hb)

/-- ... and a trailing comma (`a,`). -/
theorem ntlist_allows_trailing_comma :
    NTList (fun x => x = ['a']) ',' ['a', ','] :=
  NTList.cons ['a'] [[]] rfl (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact NTList.empty)

/-! ## Part 2: Definition names -/

/-- Code point of `c` lies in `[lo, hi]`. -/
def inRng (c : Char) (lo hi : Nat) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

/-- SPARQL 1.0 [95] `PN_CHARS_BASE` (cited by Part 2 for ElementName). -/
def pnCharsBase (c : Char) : Bool :=
  inRng c 0x41 0x5A || inRng c 0x61 0x7A || inRng c 0xC0 0xD6 || inRng c 0xD8 0xF6 ||
  inRng c 0xF8 0x2FF || inRng c 0x370 0x37D || inRng c 0x37F 0x1FFF ||
  inRng c 0x200C 0x200D || inRng c 0x2070 0x218F || inRng c 0x2C00 0x2FEF ||
  inRng c 0x3001 0xD7FF || inRng c 0xF900 0xFDCF || inRng c 0xFDF0 0xFFFD ||
  inRng c 0x10000 0xEFFFF

/-- SPARQL 1.0 [96] `PN_CHARS_U ::= PN_CHARS_BASE | '_'`. -/
def pnCharsU (c : Char) : Bool := pnCharsBase c || c == '_'

/-- SPARQL 1.0 [98] `PN_CHARS`. -/
def pnChars (c : Char) : Bool :=
  pnCharsU c || c == '-' || inRng c 0x30 0x39 || c.toNat == 0xB7 ||
  inRng c 0x300 0x36F || inRng c 0x203F 0x2040

/-- Tail of `PN_LOCAL`: `((PN_CHARS|'.')* PN_CHARS)?`. -/
def pnLocalTail : List Char → Bool
  | [] => true
  | [c] => pnChars c
  | c :: cs => (pnChars c || c == '.') && pnLocalTail cs

/-- SPARQL 1.0 [100] `PN_LOCAL ::= ( PN_CHARS_U | [0-9] ) ((PN_CHARS|'.')* PN_CHARS)?`. -/
def pnLocal : List Char → Bool
  | [] => false
  | c :: cs => (pnCharsU c || inRng c 0x30 0x39) && pnLocalTail cs

/-- The keyword terminals of the instance syntax: `None`, `True`, `False`. -/
def keywords : List String := ["None", "True", "False"]

/-- Part 2, "Definition Types and Names": **ElementName** := "a finite sequence of characters
matching the PN_LOCAL production of SPARQL and not matching any of the keyword terminals". -/
def isElementName (s : String) : Bool := pnLocal s.toList && !memS s keywords

example : isElementName "Person" = true := by decide +kernel
example : isElementName "date_of_birth" = true := by decide +kernel
example : isElementName "None" = false := by decide +kernel
example : isElementName "Medical History" = false := by decide +kernel
example : isElementName "i.height" = true := by decide  -- '.' is a PN_LOCAL character

/-- The four definition types whose names Part 2 distinguishes. -/
inductive DefKind | classDef | typeDef | enumDef | slotDef
deriving DecidableEq, Repr

/-- Part 2: "Names MUST NOT be shared across definition types": a list of (kind, name) pairs
satisfies this if no name occurs with two different kinds. -/
def namesNotShared (ns : List (DefKind × String)) : Bool :=
  ns.all fun a => ns.all fun b => !(a.2 == b.2) || a.1 == b.1

/-! ## Part 2: Atomic values -/

/-- Which **NumberValue** production a number was written in. -/
inductive NumKind | float | decimal | integer
deriving DecidableEq, Repr

/-- A number `m × 10^e`, with the production it was written in. Lexical details that do not
change the value (a leading `+`, the case of `e`/`f`) are not kept. -/
structure Num where
  kind : NumKind
  m : Int
  e : Int
deriving DecidableEq, Repr

/-- Part 2, "Atomic Values": **AtomicValue** := **QuotedString** | **NumberValue** |
**BooleanValue**. -/
inductive AtomicValue
  | str (s : String)
  | num (n : Num)
  | bool (b : Bool)
deriving DecidableEq, Repr

/-- Scale `m × 10^e` to exponent `k ≤ e`. -/
def Num.scaled (n : Num) (k : Int) : Int := n.m * 10 ^ (n.e - k).toNat

/-- Numeric order on numbers (by value, ignoring the production). -/
def Num.lt (a b : Num) : Bool :=
  let k := min a.e b.e
  decide (a.scaled k < b.scaled k)

/-- Numeric equality by value. -/
def Num.veq (a b : Num) : Bool :=
  let k := min a.e b.e
  a.scaled k == b.scaled k

/-! ### The lexical grammar of numbers, strings and Booleans -/

/-- **Digit** ::= **Zero** | **NonZero**. -/
def isDigitC (c : Char) : Bool := inRng c 0x30 0x39

/-- **Digits** ::= **Digit** { **Digit** }. -/
def isDigits : List Char → Bool
  | [] => false
  | [c] => isDigitC c
  | c :: cs => isDigitC c && isDigits cs

/-- **PositiveInteger** ::= **NonZero** { **Digit** }. -/
def isPositiveInteger : List Char → Bool
  | [] => false
  | c :: cs => inRng c 0x31 0x39 && cs.all isDigitC

/-- **NonNegativeInteger** ::= **Zero** | **PositiveInteger**. -/
def isNonNegativeInteger (cs : List Char) : Bool := cs == ['0'] || isPositiveInteger cs

/-- Optional sign `['+' | '-']`. -/
def dropSign : List Char → Int × List Char
  | '+' :: cs => (1, cs)
  | '-' :: cs => (-1, cs)
  | cs => (1, cs)

/-- **IntegerValue** ::= ['+' | '-'] **Digits**. -/
def isIntegerValue (cs : List Char) : Bool := isDigits (dropSign cs).2

/-- Split at the first `.`. -/
def splitDot : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => if c == '.' then some ([], cs) else
      match splitDot cs with
      | some (a, b) => some (c :: a, b)
      | none => none

/-- **DecimalValue** ::= ['+' | '-'] **Digits** '.' **Digits**. -/
def isDecimalValue (cs : List Char) : Bool :=
  match splitDot (dropSign cs).2 with
  | some (a, b) => isDigits a && isDigits b
  | none => false

/-- **Exponent** ::= ('e' | 'E') ['+' | '-'] **Digits**. -/
def isExponent : List Char → Bool
  | c :: cs => (c == 'e' || c == 'E') && isDigits (dropSign cs).2
  | [] => false

/-- Split at the first `e`/`E`. -/
def splitExp : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if c == 'e' || c == 'E' then ([], c :: cs) else
      (c :: (splitExp cs).1, (splitExp cs).2)

/-- The body of a floating point value (after the sign, before the suffix):
`Digits ['.' Digits] [Exponent] | '.' Digits [Exponent]`. -/
def isFloatBody (cs : List Char) : Bool :=
  let (mant, ex) := splitExp cs
  (ex.isEmpty || isExponent ex) &&
  match splitDot mant with
  | none => isDigits mant
  | some ([], b) => isDigits b
  | some (a, b) => isDigits a && isDigits b

/-- **FloatingPointValue** ::= [ '+' | '-'] ( **Digits** ['.'**Digits**] [ **Exponent** ] |
'.' **Digits** [ **Exponent** ]) ( 'f' | 'F' ). -/
def isFloatingPointValue (cs : List Char) : Bool :=
  match cs.reverse with
  | c :: rb => (c == 'f' || c == 'F') && isFloatBody (dropSign rb.reverse).2
  | [] => false

/-- **BooleanValue** ::= 'True' | 'False'. -/
def isBooleanValue (cs : List Char) : Bool := cs == "True".toList || cs == "False".toList

/-- **StringValue**: a sequence in which `"` and `\` occur only in the pairs `\"` and `\\`. -/
def isStringValue : List Char → Bool
  | [] => true
  | '\\' :: '"' :: cs => isStringValue cs
  | '\\' :: '\\' :: cs => isStringValue cs
  | '\\' :: _ => false
  | '"' :: _ => false
  | _ :: cs => isStringValue cs

example : isDecimalValue "180.2".toList = true := by decide +kernel
example : isIntegerValue "5".toList = true := by decide +kernel
example : isDecimalValue "5".toList = false := by decide +kernel
example : isFloatingPointValue "1.5e3f".toList = true := by decide +kernel
example : isFloatingPointValue ".5F".toList = true := by decide +kernel
example : isFloatingPointValue "1.5".toList = false := by decide +kernel
example : isNonNegativeInteger "0".toList = true := by decide +kernel
example : isNonNegativeInteger "01".toList = false := by decide +kernel
example : isStringValue "a\\\"b".toList = true := by decide +kernel
example : isStringValue "a\"b".toList = false := by decide +kernel

/-- Value of a digit string. -/
def digitsVal (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => digitsVal (acc * 10 + (c.toNat - 48)) cs

/-- Value of an exponent (after `e`/`E`). -/
def expVal (cs : List Char) : Int :=
  let (s, ds) := dropSign cs
  s * (digitsVal 0 ds : Int)

/-- Read a **NumberValue** lexeme: float (with suffix), decimal or integer, as the grammar
says; `none` if the lexeme matches none of them. -/
def readNumber (cs : List Char) : Option Num :=
  if isFloatingPointValue cs then
    let (s, body) := dropSign (cs.reverse.drop 1).reverse
    let (mant, ex) := splitExp body
    let e0 : Int := match ex with | _ :: r => expVal r | [] => 0
    match splitDot mant with
    | some (a, b) => some ⟨.float, s * (digitsVal 0 (a ++ b) : Int), e0 - (b.length : Int)⟩
    | none => some ⟨.float, s * (digitsVal 0 mant : Int), e0⟩
  else if isDecimalValue cs then
    let (s, body) := dropSign cs
    match splitDot body with
    | some (a, b) => some ⟨.decimal, s * (digitsVal 0 (a ++ b) : Int), -(b.length : Int)⟩
    | none => none
  else if isIntegerValue cs then
    let (s, body) := dropSign cs
    some ⟨.integer, s * (digitsVal 0 body : Int), 0⟩
  else none

example : readNumber "180.2".toList = some ⟨.decimal, 1802, -1⟩ := by decide +kernel
example : readNumber "-1.5e2f".toList = some ⟨.float, -15, 1⟩ := by decide +kernel
example : readNumber "23".toList = some ⟨.integer, 23, 0⟩ := by decide +kernel

/-! ## Part 2: Instances -/

/-- Part 2, "Instances": **Instance** := **None** | **InstanceOfClass** | **AtomicInstance** |
**CollectionInstance**, with **AtomicInstance** := **InstanceOfType** | **InstanceOfEnum** |
**InstanceOfReference**.

* `obj C as`: **InstanceOfClass** := **ClassDefinitionName** '(' <**Assignment**>List ')',
  **Assignment** := **SlotDefinitionName** '=' **Instance**;
* `typ T v`: **InstanceOfType** := **TypeDefinitionName** '^' **AtomicValue**;
* `enum E pv`: **InstanceOfEnum** := **EnumDefinitionName** '[' **PermissibleValue** ']';
* `ref C r`: **InstanceOfReference** := **ClassDefinitionName** '&' **ObjectReference**;
* `coll xs`: **CollectionInstance** := '[' <**Instance**>List ']';
* `none`: **None** := 'None'. -/
inductive Instance
  | none
  | obj (cls : String) (as : List (String × Instance))
  | typ (t : String) (v : AtomicValue)
  | enum (e : String) (pv : AtomicValue)
  | ref (c : String) (r : AtomicValue)
  | coll (xs : List Instance)
deriving Repr, Inhabited

namespace Instance

mutual
/-- Syntactic equality of instances (Boolean). -/
def beq : Instance → Instance → Bool
  | .none, .none => true
  | .obj c as, .obj d bs => c == d && beqA as bs
  | .typ t v, .typ u w => t == u && v == w
  | .enum t v, .enum u w => t == u && v == w
  | .ref t v, .ref u w => t == u && v == w
  | .coll xs, .coll ys => beqL xs ys
  | _, _ => false
/-- Syntactic equality of assignment lists. -/
def beqA : List (String × Instance) → List (String × Instance) → Bool
  | [], [] => true
  | (s, i) :: r, (t, j) :: q => s == t && beq i j && beqA r q
  | _, _ => false
/-- Syntactic equality of instance lists. -/
def beqL : List Instance → List Instance → Bool
  | [], [] => true
  | i :: r, j :: q => beq i j && beqL r q
  | _, _ => false
end

instance : BEq Instance := ⟨beq⟩

/-- Boolean equality on optional instances. -/
def beqO : Option Instance → Option Instance → Bool
  | some a, some b => beq a b
  | Option.none, Option.none => true
  | _, _ => false

/-- Look up an assignment by slot name. -/
def lookupA (s : String) : List (String × Instance) → Option Instance
  | [] => Option.none
  | (t, v) :: r => if s == t then some v else lookupA s r

mutual
/-- Part 2: "No SlotDefinitionName can appear twice in any set of Assignments (i.e.
SlotDefinitionName is a key)", at every depth. -/
def wf : Instance → Bool
  | .obj _ as => nodupS (as.map Prod.fst) && wfA as
  | .coll xs => wfL xs
  | _ => true
/-- Well-formedness of the values of an assignment list. -/
def wfA : List (String × Instance) → Bool
  | [] => true
  | (_, i) :: r => wf i && wfA r
/-- Well-formedness of a list of instances. -/
def wfL : List Instance → Bool
  | [] => true
  | i :: r => wf i && wfL r
end

mutual
/-- Part 2, "Identity conditions": "prior to comparison, the representation is first
*normalized* and all assignments whose value is `None` are removed" (at every depth). -/
def normalize : Instance → Instance
  | .obj c as => .obj c (normA as)
  | .coll xs => .coll (normL xs)
  | i => i
/-- Normalization of an assignment list. -/
def normA : List (String × Instance) → List (String × Instance)
  | [] => []
  | (s, i) :: r => match i with
    | .none => normA r
    | _ => (s, normalize i) :: normA r
/-- Normalization of a list of instances (collection members are kept, `None` included). -/
def normL : List Instance → List Instance
  | [] => []
  | i :: r => normalize i :: normL r
end

mutual
/-- Identity of normalized instances, Part 2 table "Identity conditions":
`None`/`None`; `T^v`/`T^v`; `C&v`/`C&v`; `E[v]`/`E[v]`; class instances (same class, all
assignments matched regardless of order); collections (`i1=j1`, ..., `iN=jN`).

For class instances the matching partner of an assignment is the one with the same slot name
(names are keys, see `wf`), plus a check that both sides have the same slot names; this is
the specification's two-way matching under the assumption that the instances are
well-formed. -/
def identN : Instance → Instance → Bool
  | .none, .none => true
  | .typ t v, .typ u w => t == u && v == w
  | .ref t v, .ref u w => t == u && v == w
  | .enum t v, .enum u w => t == u && v == w
  | .obj c as, .obj d bs =>
      c == d && (as.map Prod.fst).all (memS · (bs.map Prod.fst)) &&
      (bs.map Prod.fst).all (memS · (as.map Prod.fst)) && identA as bs
  | .coll xs, .coll ys => identL xs ys
  | _, _ => false
/-- Every assignment `s=v` of the first list has a partner `s=w` in `bs` with `v` identical
to `w` ("Assignment identity conditions"). -/
def identA : List (String × Instance) → List (String × Instance) → Bool
  | [], _ => true
  | (s, v) :: r, bs =>
      (match lookupA s bs with
       | some w => identN v w
       | Option.none => false) && identA r bs
/-- Pairwise identity of collection members. -/
def identL : List Instance → List Instance → Bool
  | [], [] => true
  | i :: r, j :: q => identN i j && identL r q
  | _, _ => false
end

/-- Part 2: two instances are identical if their normalized forms satisfy the identity table. -/
def ident (i j : Instance) : Bool := identN i.normalize j.normalize

end Instance

open Instance

/-! ### Examples of Part 2 -/

/-- Part 2: `Person(address=None)` and `Person()` are equivalent. -/
example : ident (.obj "Person" [("address", .none)]) (.obj "Person" []) = true := by decide +kernel

/-- Identity "regardless of order". -/
example : ident (.obj "P" [("a", .typ "Integer" (.num ⟨.integer, 1, 0⟩)), ("b", .none),
    ("c", .typ "String" (.str "x"))])
  (.obj "P" [("c", .typ "String" (.str "x")), ("a", .typ "Integer" (.num ⟨.integer, 1, 0⟩))])
  = true := by decide +kernel

example : ident (.coll [.typ "String" (.str "A")]) (.coll [.typ "String" (.str "B")]) = false :=
  by decide +kernel

/-- Part 2: "Two slot value assignments are identical if either (1) either is None (b) slot and
value match". Read literally, clause (1) makes `a=None` identical to `b=5`; after
normalization no `None` assignment is left, so the model never uses clause (1)
(Observation 5). -/
def assignmentIdentLiteral (a b : String × Instance) : Bool :=
  (match a.2 with | .none => true | _ => false) ||
  (match b.2 with | .none => true | _ => false) || (a.1 == b.1 && ident a.2 b.2)

example : assignmentIdentLiteral ("a", .none) ("b", .typ "Integer" (.num ⟨.integer, 5, 0⟩))
    = true := by decide +kernel

/-! ## Rendering in functional syntax -/

/-- Characters of a natural number in decimal. -/
def natChars (n : Nat) : List Char := (Nat.repr n).toList

/-- Characters of an integer. -/
def intChars (i : Int) : List Char :=
  if i < 0 then '-' :: natChars i.natAbs else natChars i.natAbs

/-- Render a number in the production it was read from. -/
def Num.render (n : Num) : List Char :=
  match n.kind with
  | .integer => intChars (n.m * 10 ^ n.e.toNat)
  | .decimal =>
      let k := (-n.e).toNat
      let ds := natChars n.m.natAbs
      let ds := List.replicate (k + 1 - ds.length) '0' ++ ds
      (if n.m < 0 then ['-'] else []) ++ ds.take (ds.length - k) ++ ['.'] ++ ds.drop (ds.length - k)
  | .float => intChars n.m ++ ['e'] ++ intChars n.e ++ ['f']

/-- Escape `"` and `\` in a string value. -/
def escapeStr : List Char → List Char
  | [] => []
  | '"' :: cs => '\\' :: '"' :: escapeStr cs
  | '\\' :: cs => '\\' :: '\\' :: escapeStr cs
  | c :: cs => c :: escapeStr cs

/-- Render an atomic value. -/
def AtomicValue.render : AtomicValue → List Char
  | .str s => '"' :: escapeStr s.toList ++ ['"']
  | .num n => n.render
  | .bool true => "True".toList
  | .bool false => "False".toList

mutual
/-- Render an instance in the functional syntax of Part 2. -/
def Instance.render : Instance → List Char
  | .none => "None".toList
  | .obj c as => c.toList ++ ['('] ++ renderA as ++ [')']
  | .typ t v => t.toList ++ ['^'] ++ v.render
  | .enum e v => e.toList ++ ['['] ++ v.render ++ [']']
  | .ref c v => c.toList ++ ['&'] ++ v.render
  | .coll xs => ['['] ++ renderL xs ++ [']']
/-- Render an assignment list, comma separated. -/
def renderA : List (String × Instance) → List Char
  | [] => []
  | [(s, i)] => s.toList ++ ['='] ++ i.render
  | (s, i) :: r => s.toList ++ ['='] ++ i.render ++ [',', ' '] ++ renderA r
/-- Render a list of instances, comma separated. -/
def renderL : List Instance → List Char
  | [] => []
  | [i] => i.render
  | i :: r => i.render ++ [',', ' '] ++ renderL r
end

/-! ## Parsing the functional syntax -/

/-- Read the body of a quoted string after the opening `"`, up to the closing `"`. -/
def readStrBody : List Char → Option (List Char × List Char)
  | [] => Option.none
  | '"' :: cs => some ([], cs)
  | '\\' :: c :: cs =>
      if c == '"' || c == '\\' then
        match readStrBody cs with
        | some (a, b) => some (c :: a, b)
        | Option.none => Option.none
      else Option.none
  | c :: cs => match readStrBody cs with
    | some (a, b) => some (c :: a, b)
    | Option.none => Option.none

/-- A character that may occur in a number lexeme. -/
def numLexC (c : Char) : Bool :=
  isDigitC c || c == '+' || c == '-' || c == '.' || c == 'e' || c == 'E' || c == 'f' || c == 'F'

/-- A name character for the parser: `PN_CHARS` or `.` (the tail of `PN_LOCAL`). -/
def nameC (c : Char) : Bool := pnChars c || c == '.'

/-- Parse an **AtomicValue**. -/
def parseAtomic (cs : List Char) : Option (AtomicValue × List Char) :=
  match skipWs cs with
  | '"' :: r => match readStrBody r with
    | some (s, rest) => some (.str (String.ofList s), rest)
    | Option.none => Option.none
  | r =>
    match dropPre "True".toList r with
    | some rest => if (rest.head?.map nameC).getD false then Option.none else some (.bool true, rest)
    | Option.none =>
      match dropPre "False".toList r with
      | some rest => if (rest.head?.map nameC).getD false then Option.none else some (.bool false, rest)
      | Option.none =>
        let (lex, rest) := spanC numLexC r
        match readNumber lex with
        | some n => some (.num n, rest)
        | Option.none => Option.none

/-- Parse an element name. -/
def parseName (cs : List Char) : Option (String × List Char) :=
  let (n, rest) := spanC nameC (skipWs cs)
  if isElementName (String.ofList n) then some (String.ofList n, rest) else Option.none

mutual
/-- Parse an **Instance** (fuel bounds the nesting depth and list lengths). -/
def parseInst : Nat → List Char → Option (Instance × List Char)
  | 0, _ => Option.none
  | fuel + 1, cs =>
    match skipWs cs with
    | '[' :: r => match parseInstList fuel r with
      | some (xs, rest) => some (.coll xs, rest)
      | Option.none => Option.none
    | r =>
      match dropPre "None".toList r with
      | some rest =>
          if (rest.head?.map nameC).getD false then parseNamed fuel r else some (.none, rest)
      | Option.none => parseNamed fuel r
/-- Parse an instance that starts with a definition name. -/
def parseNamed : Nat → List Char → Option (Instance × List Char)
  | 0, _ => Option.none
  | fuel + 1, cs =>
    match parseName cs with
    | Option.none => Option.none
    | some (n, rest) =>
      match skipWs rest with
      | '(' :: r => match parseAssignList fuel r with
        | some (as, rest') => some (.obj n as, rest')
        | Option.none => Option.none
      | '^' :: r => match parseAtomic r with
        | some (v, rest') => some (.typ n v, rest')
        | Option.none => Option.none
      | '&' :: r => match parseAtomic r with
        | some (v, rest') => some (.ref n v, rest')
        | Option.none => Option.none
      | '[' :: r => match parseAtomic r with
        | some (v, rest') => match skipWs rest' with
          | ']' :: rest'' => some (.enum n v, rest'')
          | _ => Option.none
        | Option.none => Option.none
      | _ => Option.none
/-- Parse `<Instance>List ']'` (the meta-production of Part 1: empty elements and a trailing
comma are accepted after a first element). -/
def parseInstList : Nat → List Char → Option (List Instance × List Char)
  | 0, _ => Option.none
  | fuel + 1, cs =>
    match skipWs cs with
    | ']' :: rest => some ([], rest)
    | ',' :: r => parseInstList fuel r
    | r => match parseInst fuel r with
      | Option.none => Option.none
      | some (i, rest) => match skipWs rest with
        | ']' :: rest' => some ([i], rest')
        | ',' :: rest' => match parseInstList fuel rest' with
          | some (xs, rest'') => some (i :: xs, rest'')
          | Option.none => Option.none
        | _ => Option.none
/-- Parse `<Assignment>List ')'`. -/
def parseAssignList : Nat → List Char → Option (List (String × Instance) × List Char)
  | 0, _ => Option.none
  | fuel + 1, cs =>
    match skipWs cs with
    | ')' :: rest => some ([], rest)
    | ',' :: r => parseAssignList fuel r
    | r => match parseName r with
      | Option.none => Option.none
      | some (s, rest) => match skipWs rest with
        | '=' :: r' => match parseInst fuel r' with
          | Option.none => Option.none
          | some (i, rest') => match skipWs rest' with
            | ')' :: rest'' => some ([(s, i)], rest'')
            | ',' :: rest'' => match parseAssignList fuel rest'' with
              | some (as, rest''') => some ((s, i) :: as, rest''')
              | Option.none => Option.none
            | _ => Option.none
        | _ => Option.none
end

/-- Parse a whole string as one instance. -/
def parse (s : String) : Option Instance :=
  match parseInst (4 * s.length + 8) s.toList with
  | some (i, rest) => if skipWs rest == [] then some i else Option.none
  | Option.none => Option.none

/-! ### The examples of Part 2 -/

/-- Shorthand for a string atomic value. -/
abbrev sv (s : String) : AtomicValue := .str s
/-- Shorthand for an integer atomic value. -/
abbrev iv (i : Int) : AtomicValue := .num ⟨.integer, i, 0⟩

example : beqO (parse "Integer^23") (some (.typ "Integer" (iv 23))) = true := by decide +kernel
example : beqO (parse "Integer^\"ABC\"") (some (.typ "Integer" (sv "ABC"))) = true := by decide +kernel
example : beqO (parse "PhoneNumber^\"+1 800 555 0100\"")
    (some (.typ "PhoneNumber" (sv "+1 800 555 0100"))) = true := by decide +kernel
example : beqO (parse "Person&\"SSN:456\"") (some (.ref "Person" (sv "SSN:456"))) = true := by
  decide +kernel
example : beqO (parse "[String^\"A\", String^\"B\", Integer^5]")
    (some (.coll [.typ "String" (sv "A"), .typ "String" (sv "B"), .typ "Integer" (iv 5)])) = true :=
  by decide +kernel
example : beqO (parse "[]") (some (.coll [])) = true := by decide +kernel
example : beqO (parse "Person(address=None)") (some (.obj "Person" [("address", .none)])) = true :=
  by decide +kernel
example : beqO (parse "Person()") (some (.obj "Person" [])) = true := by decide +kernel
example : beqO (parse "[Integer^5, None]") (some (.coll [.typ "Integer" (iv 5), .none])) = true :=
  by decide +kernel
/-- The atomic value examples: `180.2` decimal, `5` integer, `"Alex"`, `True`. -/
example : (parseAtomic "180.2".toList).map Prod.fst = some (.num ⟨.decimal, 1802, -1⟩) := by decide +kernel
example : (parseAtomic "True".toList).map Prod.fst = some (.bool true) := by decide +kernel
example : (parseAtomic "\"2023-01-01\"".toList).map Prod.fst = some (.str "2023-01-01") := by
  decide +kernel

/-- The "Combined Example" of Part 2, as printed in the specification (no comma between
`value=Decimal^170.2` and `unit=UnitCode["cm"]`). -/
def combinedText : String :=
  "Person(\n  id=String^\"SSN:123\",\n  name=String^\"Alex\",\n  aliases=[String^\"Alexandra\"],\n  address=None,\n  phone=PhoneNumber^\"+1 800 555 0100\",\n  height=\n    Measurement(value=Decimal^170.2\n                unit=UnitCode[\"cm\"]),\n  relationships=[\n    FamilialRelationship(\n      type=RelationshipType[\"SIBLING_OF\"],\n      related_to=Person&\"SSN:456\"\n    )\n  ]\n)"

/-- The combined example with the missing comma inserted. -/
def combinedTextFixed : String :=
  "Person(\n  id=String^\"SSN:123\",\n  name=String^\"Alex\",\n  aliases=[String^\"Alexandra\"],\n  address=None,\n  phone=PhoneNumber^\"+1 800 555 0100\",\n  height=\n    Measurement(value=Decimal^170.2,\n                unit=UnitCode[\"cm\"]),\n  relationships=[\n    FamilialRelationship(\n      type=RelationshipType[\"SIBLING_OF\"],\n      related_to=Person&\"SSN:456\"\n    )\n  ]\n)"

/-- The combined example as an instance. -/
def combinedExample : Instance :=
  .obj "Person" [
    ("id", .typ "String" (sv "SSN:123")),
    ("name", .typ "String" (sv "Alex")),
    ("aliases", .coll [.typ "String" (sv "Alexandra")]),
    ("address", .none),
    ("phone", .typ "PhoneNumber" (sv "+1 800 555 0100")),
    ("height", .obj "Measurement" [("value", .typ "Decimal" (.num ⟨.decimal, 1702, -1⟩)),
                                   ("unit", .enum "UnitCode" (sv "cm"))]),
    ("relationships", .coll [.obj "FamilialRelationship" [
        ("type", .enum "RelationshipType" (sv "SIBLING_OF")),
        ("related_to", .ref "Person" (sv "SSN:456"))]])]

/-- The combined example as printed does not parse (Observation 3). -/
theorem combined_as_printed_fails : (parse combinedText).isNone = true := by decide +kernel

/-- With the comma inserted it parses to `combinedExample`. -/
theorem combined_fixed_parses : beqO (parse combinedTextFixed) (some combinedExample) = true := by
  decide +kernel

theorem combined_wf : combinedExample.wf = true := by decide +kernel

/-- Rendering and parsing agree on the combined example. -/
theorem combined_render_parse :
    beqO (parse (String.ofList combinedExample.render)) (some combinedExample) = true := by decide +kernel

/-! ## Part 2: Instance accessor syntax -/

/-- **PathComponent** := '.' **SlotDefinitionName** | '[' **Identifier** ']',
**Identifier** := **AtomicValue**. -/
inductive PathComponent
  | slot (s : String)
  | key (k : AtomicValue)
deriving DecidableEq, Repr

/-- **Path** := **VariableName** [ **PathComponent** ]. The grammar's square brackets mean
"zero or one", the prose says "zero or more"; the prose is followed (Observation 6). -/
structure Path where
  var : String
  comps : List PathComponent
deriving DecidableEq, Repr

/-- The atomic value of an atomic instance. -/
def atomOf : Instance → Option AtomicValue
  | .typ _ v => some v
  | .enum _ v => some v
  | .ref _ v => some v
  | _ => Option.none

/-- Find the first member of a list satisfying `p`. -/
def findI (p : Instance → Bool) : List Instance → Option Instance
  | [] => Option.none
  | x :: xs => if p x then some x else findI p xs

/-- One step of path interpretation, Part 2: for `.s` the current instance must be an
**InstanceOfClass** and the value is that of the assignment for `s` (`None` when absent, since
an absent assignment equals one to `None`); for `[key]` it must be a collection and the value
is "the member of that list that has a slot with the role of *identifier* whose value is
`<key>`". Which slot of a class has the identifier role is given by the schema, here the
parameter `idSlot`. -/
def stepPath (idSlot : String → Option String) : Instance → PathComponent → Option Instance
  | .obj _ as, .slot s => some ((lookupA s as).getD .none)
  | .coll xs, .key k =>
      findI (fun x => match x with
        | .obj c as => match idSlot c with
          | some s => (match lookupA s as with
              | some v => atomOf v == some k
              | Option.none => false)
          | Option.none => false
        | _ => false) xs
  | _, _ => Option.none

/-- Interpretation of a path, Part 2 steps 1-2 (variable resolution by `env`). -/
def evalPath (env : String → Option Instance) (idSlot : String → Option String) (p : Path) :
    Option Instance :=
  p.comps.foldl (fun acc c => acc.bind (fun i => stepPath idSlot i c)) (env p.var)

/-- The positional reading of `[n]` used by the specification's fourth example. -/
def stepPathIndex : Instance → PathComponent → Option Instance
  | .coll xs, .key (.num ⟨.integer, n, 0⟩) => if n < 0 then Option.none else xs[n.toNat]?
  | i, c => stepPath (fun _ => Option.none) i c

/-- Paths under the positional reading. -/
def evalPathIndex (env : String → Option Instance) (p : Path) : Option Instance :=
  p.comps.foldl (fun acc c => acc.bind (fun i => stepPathIndex i c)) (env p.var)

/-- Parse a path `v.s1.s2[k]...`. In a path, a name ends at `.`, although `.` is a PN_LOCAL
character (Observation 7). -/
def parsePathComps : Nat → List Char → Option (List PathComponent)
  | 0, _ => Option.none
  | _ + 1, [] => some []
  | fuel + 1, '.' :: cs =>
      let (n, rest) := spanC pnChars cs
      if n.isEmpty then Option.none else
        (parsePathComps fuel rest).map (PathComponent.slot (String.ofList n) :: ·)
  | fuel + 1, '[' :: cs => match parseAtomic cs with
    | some (k, ']' :: rest) => (parsePathComps fuel rest).map (PathComponent.key k :: ·)
    | _ => Option.none
  | _ + 1, _ => Option.none

/-- Parse a path. -/
def parsePath (s : String) : Option Path :=
  let (v, rest) := spanC pnChars s.toList
  if v.isEmpty then Option.none else
    (parsePathComps (rest.length + 1) rest).map (Path.mk (String.ofList v))

/-- Environment of the examples: `i` is the combined example. -/
def envI : String → Option Instance := fun v => if v == "i" then some combinedExample else
  Option.none

/-- Identifier slots of the combined example: `Person` is identified by `id`;
`FamilialRelationship` and `Measurement` have no identifier. -/
def idSlotI : String → Option String := fun c => if c == "Person" then some "id" else
  Option.none

/-- Evaluate a path string on the example environment. -/
def evalI (s : String) : Option Instance := (parsePath s).bind (evalPath envI idSlotI)

/-- `i` == `i`. -/
example : beqO (evalI "i") (some combinedExample) = true := by decide +kernel
/-- `i.id` == `String^"SSN:123"`. -/
example : beqO (evalI "i.id") (some (.typ "String" (sv "SSN:123"))) = true := by decide +kernel
/-- The specification says `i.height.unit` == `String^"cm"`, but the value assigned in the
combined example is `UnitCode["cm"]` (Observation 8). -/
theorem path_height_unit :
    beqO (evalI "i.height.unit") (some (.enum "UnitCode" (sv "cm"))) = true ∧
    beqO (evalI "i.height.unit") (some (.typ "String" (sv "cm"))) = false := by decide +kernel
/-- `i.relationships[0].related_to`: under the normative identifier reading of `[k]` there is
no member whose identifier is `0` (`FamilialRelationship` has no identifier); only the
positional reading gives the stated `Person&"SSN:456"` (Observation 9). -/
theorem path_relationships :
    (evalI "i.relationships[0].related_to").isNone = true ∧
    beqO ((parsePath "i.relationships[0].related_to").bind (evalPathIndex envI))
      (some (.ref "Person" (sv "SSN:456"))) = true := by decide +kernel

end LeanSemanticWeb.Specs.LinkMl
