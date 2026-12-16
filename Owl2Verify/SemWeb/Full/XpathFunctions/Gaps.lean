import Owl2Verify.SemWeb.Full.XpathFunctions.Casting
/-!
# F&O 3.1: items that depend on other specifications or on implementation limits

* §5.3.4 the HTML ASCII case-insensitive collation and its URI.
* §5.3.5 relative collation URIs, resolved against the static base URI (resolution is the
  parameter `UriParams`).
* §5.4.4 / §5.4.5 the zero-argument forms of fn:string-length and fn:normalize-space, which use the
  context item (its string value, fn:string(.), is a parameter of the focus).
* §4.2 overflow and underflow of xs:integer and xs:decimal operations, and §9.1.1 / §9.7.1 limits
  on date/time and duration values.  What a processor can represent is
  ·implementation-defined·, so the limits are the fields of `Limits`; the document's rules for what
  happens at a limit are translated.
* Atomization (XPath): the atomization of items is a parameter.
-/
namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## §5.3.4 The HTML ASCII case-insensitive collation -/

/-- HTML5: "the characters in the range x41 to x5A (A-Z) and the corresponding characters in the
range x61 to x7A (a-z) are considered to also match". -/
def asciiFold (c : Char) : Char := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- §5.3.4 "The collation URI
http://www.w3.org/2005/xpath-functions/collation/html-ascii-case-insensitive must be recognized by
every implementation." -/
def htmlAsciiUri : Str :=
  "http://www.w3.org/2005/xpath-functions/collation/html-ascii-case-insensitive".toList

/-- The collation: strings are compared codepoint for codepoint after folding A-Z to a-z.  Equality
is what HTML5 defines; "If the collation is used for ordering, the results are
·implementation-defined·", here the codepoint order of the folded strings.  "The collation supports
collation units ...; each Unicode codepoint is a single collation unit" (the key of a unit is its
folded codepoint). -/
def htmlAsciiCollation : Collation :=
  ⟨fun a b => codepointCompare (a.map asciiFold) (b.map asciiFold),
   some fun s => s.map fun c => ([c], [codepoint (asciiFold c)])⟩

/-- A context that recognises the HTML collation as well as the codepoint collation. -/
def htmlCtx : StrCtx :=
  ⟨codepointCollationUri,
   fun u => if u = codepointCollationUri then some codepointCollation
     else if u = htmlAsciiUri then some htmlAsciiCollation else none, none⟩

theorem html_collation_examples :
    let C := some htmlAsciiUri
    fnCompare htmlCtx (ss "Class") (ss "cLASS") C = .ok (some 0) ∧
    fnCompare htmlCtx (ss "Class") (ss "cLASS") none = .ok (some (-1)) ∧
    fnCompare htmlCtx (ss "É") (ss "é") C = .ok (some (-1)) ∧
    fnContains htmlCtx (ss "btn Primary") (ss "PRIMARY") C = .ok true ∧
    fnContains htmlCtx (ss "btn Primary") (ss "PRIMARY") none = .ok false := by
  decide +kernel

/-! ## §5.3.5 Choosing a collation, relative URIs -/

/-- §5.3.5: "If the value of the collation argument is a relative URI reference, it is resolved
against the base-URI from the static context. If it is a relative URI reference and cannot be
resolved, perhaps because the base-URI property in the static context is absent, a dynamic error is
raised [err:FOCH0002]."  Then rules 1 and 2 as `chooseCollation`.  Resolution is the parameter. -/
def chooseCollationR (U : UriParams) (ctx : StrCtx) (explicit : Option Str) : Res Collation :=
  match explicit with
  | none => chooseCollation ctx none
  | some u =>
    if U.isAbsolute u then chooseCollation ctx (some u)
    else match ctx.staticBaseUri with
      | none => .err .FOCH0002
      | some b =>
        match U.resolve b u with
        | none => .err .FOCH0002
        | some r => chooseCollation ctx (some r)

/-- A test resolver: a relative reference is appended to the base. -/
def appendUri : UriParams :=
  ⟨fun s => s.take 7 = "http://".toList, fun _ => true, fun _ => true, fun b r => some (b ++ r)⟩

def htmlCtxBase : StrCtx := { htmlCtx with staticBaseUri := some "http://www.w3.org/2005/xpath-functions/collation/".toList }

/-- Whether a collation choice failed with FOCH0002. -/
def failsFOCH0002 : Res Collation → Bool
  | .err e => e == .FOCH0002
  | .ok _ => false

theorem choose_collation_relative :
    (chooseCollationR appendUri htmlCtxBase (some "html-ascii-case-insensitive".toList)).isErr = false ∧
    failsFOCH0002 (chooseCollationR appendUri htmlCtx (some "html-ascii-case-insensitive".toList)) = true ∧
    failsFOCH0002 (chooseCollationR appendUri htmlCtxBase (some "nonesuch".toList)) = true := by
  decide +kernel

/-! ## §5.4.4, §5.4.5 zero-argument forms -/

/-- The focus: the string value of the context item, `fn:string(.)`, or `none` when the context item
is absent. -/
structure Focus where
  contextItemString : Option Str

/-- §5.4.4 "Calling the zero-argument version of the function is equivalent to calling
fn:string-length(fn:string(.))"; "If $arg is not specified and the context item is absent, a
dynamic error is raised: [err:XPDY0002]". -/
def stringLength0 (f : Focus) : Res Nat :=
  match f.contextItemString with
  | none => .err .XPDY0002
  | some s => .ok (stringLength (some s))

/-- §5.4.5 the same for fn:normalize-space. -/
def normalizeSpace0 (f : Focus) : Res Str :=
  match f.contextItemString with
  | none => .err .XPDY0002
  | some s => .ok (normalizeSpace (some s))

theorem zero_arg_examples :
    stringLength0 ⟨some "abc".toList⟩ = .ok 3 ∧ stringLength0 ⟨none⟩ = .err .XPDY0002 ∧
    normalizeSpace0 ⟨some "  a   b ".toList⟩ = .ok "a b".toList ∧
    normalizeSpace0 ⟨none⟩ = .err .XPDY0002 := by
  decide +kernel

/-! ## §4.2, §9.1.1, §9.7.1 limits -/

/-- What an xs:integer operation does outside the representable range (§4.2: "They may choose to
always raise a dynamic error [err:FOAR0002]. They may provide an ·implementation-defined· mechanism
that allows users to choose between raising an error and returning a result that is modulo the
largest representable integer value"). -/
inductive IntMode where
  | error
  | wrap (w : Int → Int)

/-- The ·implementation-defined· limits of a processor. -/
structure Limits where
  intRepresentable : Int → Bool
  intMode : IntMode
  decOverflow : Rat → Bool
  decUnderflow : Rat → Bool
  dtOverflow : DT7 → Bool
  timeUnderflow : DT7 → Bool
  monthsOverflow : Int → Bool
  secondsOverflow : Rat → Bool
  secondsUnderflow : Rat → Bool

/-- §4.2 "For xs:decimal operations, overflow behavior must raise a dynamic error [err:FOAR0002].
On underflow, 0.0 must be returned.  For xs:integer operations, implementations that support
limited-precision integer operations must select from the following options ...".  xs:float and
xs:double follow IEEE 754-2008 through the `FloatModel` (the three overflow options and the
underflow options are rounding functions of the model). -/
def Limits.num (L : Limits) : NumV → Res NumV
  | .int i =>
    if L.intRepresentable i then .ok (.int i)
    else match L.intMode with
      | .error => .err .FOAR0002
      | .wrap w => .ok (.int (w i))
  | .dec q =>
    if L.decOverflow q then .err .FOAR0002
    else if L.decUnderflow q then .ok (.dec 0) else .ok (.dec q)
  | v => .ok v

/-- An arithmetic operator of §4.2 under the limits. -/
def Limits.apply (L : Limits) (op : NumParams → NumV → NumV → Res NumV) (P : NumParams) (a b : NumV) :
    Res NumV := do
  let r ← op P a b
  L.num r

/-- §9.7.1: "the processor must return P0M or PT0S in case of duration underflow ... It must raise a
dynamic error [err:FODT0002] in case of overflow." -/
def Limits.duration (L : Limits) (d : Duration) : Res Duration :=
  if L.monthsOverflow d.months || L.secondsOverflow d.seconds then .err .FODT0002
  else .ok ⟨d.months, if L.secondsUnderflow d.seconds then 0 else d.seconds⟩

/-- §9.1.1 / §9.7.1: "the processor must return 00:00:00 in case of time underflow. It must raise a
dynamic error [err:FODT0001] in case of overflow." -/
def Limits.dateTime (L : Limits) (v : DT7) : Res DT7 :=
  if L.dtOverflow v then .err .FODT0001
  else if L.timeUnderflow v then .ok { v with hour := some 0, minute := some 0, second := some 0 }
  else .ok v

/-- §9.1.1 "All minimally conforming processors must support positive year values with a minimum of
4 digits (i.e., YYYY) and a minimum fractional second precision of 1 millisecond or three digits":
no date/time with a year of 1 to 9999 and at most three fractional digits overflows. -/
def Limits.SupportsMinimum (L : Limits) : Prop :=
  ∀ v : DT7, (∀ y, v.year = some y → 1 ≤ y ∧ y ≤ 9999) →
    (∀ s, v.second = some s → ∃ k : Int, s * 1000 = k) → L.dtOverflow v = false

/-- A test instance: 64-bit integers (error mode), decimals below 10^18 in magnitude, years up to
99999999. -/
def limits64 : Limits where
  intRepresentable := fun i => -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807
  intMode := .error
  decOverflow := fun q => (10 : Rat) ^ 18 ≤ (if q < 0 then -q else q)
  decUnderflow := fun q => q ≠ 0 ∧ (if q < 0 then -q else q) < 1 / 10 ^ 18
  dtOverflow := fun v => match v.year with | some y => 99999999 < y | none => false
  timeUnderflow := fun v => match v.second with | some s => s ≠ 0 ∧ s < 1 / 10 ^ 6 | none => false
  monthsOverflow := fun m => 10 ^ 9 < m ∨ m < -10 ^ 9
  secondsOverflow := fun s => 10 ^ 12 < s ∨ s < -10 ^ 12
  secondsUnderflow := fun s => s ≠ 0 ∧ (if s < 0 then -s else s) < 1 / 10 ^ 6

theorem limit_examples :
    limits64.apply (fun P => numericAdd P) testNum (iv 9223372036854775807) (iv 1) = .err .FOAR0002 ∧
    limits64.apply (fun P => numericAdd P) testNum (iv 9223372036854775806) (iv 1) =
      .ok (iv 9223372036854775807) ∧
    limits64.apply (fun P => numericMultiply P) testNum (dv (10 ^ 10)) (dv (10 ^ 10)) = .err .FOAR0002 ∧
    limits64.apply (fun P => numericMultiply P) testNum (dv (1 / 10 ^ 10)) (dv (1 / 10 ^ 10)) = .ok (dv 0) ∧
    limits64.duration ⟨0, 10 ^ 13⟩ = .err .FODT0002 ∧
    limits64.duration ⟨5, 1 / 10 ^ 7⟩ = .ok ⟨5, 0⟩ ∧
    limits64.dateTime ⟨some 100000000, some 1, some 1, some 0, some 0, some 0, none⟩ = .err .FODT0001 := by
  decide +kernel

/-- Unlimited processors never reach a limit: the identity limits. -/
def unlimited : Limits where
  intRepresentable := fun _ => true
  intMode := .error
  decOverflow := fun _ => false
  decUnderflow := fun _ => false
  dtOverflow := fun _ => false
  timeUnderflow := fun _ => false
  monthsOverflow := fun _ => false
  secondsOverflow := fun _ => false
  secondsUnderflow := fun _ => false

theorem unlimited_supportsMinimum : unlimited.SupportsMinimum := fun _ _ _ => rfl

/-- With no limits the translation of §4.2 is the unlimited one used elsewhere. -/
theorem unlimited_apply (op : NumParams → NumV → NumV → Res NumV) (P : NumParams) (a b : NumV) :
    unlimited.apply op P a b = op P a b := by
  unfold Limits.apply
  cases h : op P a b with
  | ok r => cases r <;> simp [Limits.num, unlimited, bind, Bind.bind, Res.bind,]
  | err e => simp [bind, Bind.bind, Res.bind]

/-! ## Atomization -/

/-- Atomization is defined by XPath and the Data Model: the typed value of an item.  The functions
of this document take the atomized sequences (function conversion rules), so atomization is a
parameter over the type of items. -/
structure Atomization (Item : Type) where
  atomize : Item → List AV

/-- The atomized sequence of a sequence of items. -/
def Atomization.seq {Item : Type} (A : Atomization Item) (xs : List Item) : List AV :=
  xs.flatMap A.atomize

/-- A function of this document applied to a sequence of items goes through atomization. -/
def Atomization.apply {Item β : Type} (A : Atomization Item) (f : List AV → β) (xs : List Item) : β :=
  f (A.seq xs)

/-- Atomic values atomize to themselves. -/
def Atomization.identity : Atomization AV := ⟨fun a => [a]⟩

theorem Atomization.identity_seq (xs : List AV) : Atomization.identity.seq xs = xs := by
  simp [Atomization.seq, Atomization.identity]

end Owl2Verify.SemWeb.Full.XpathFunctions
