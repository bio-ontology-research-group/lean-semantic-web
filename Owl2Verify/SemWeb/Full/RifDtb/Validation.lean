import Owl2Verify.SemWeb.Full.RifDtb.Builtins3

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Validation
  Checks of the translation against the examples of RIF-DTB itself (Sections 2.2.2, 2.2.3,
  4.11, Appendix 6), against the examples of the XPath functions the built-ins are adapted from
  (F&O), and structural facts the document states or relies on.  All `example`s are proved by
  `decide`/`rfl` on the executable definitions; the theorems are checked with `#print axioms`
  in a scratch file (only `propext`, `Classical.choice`, `Quot.sound` occur).

  The parameter instance is `Params.ref` (a test fixture, see `Lexical.lean`).
-/
set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.RifDtb
namespace Validation

abbrev R : Params := Params.ref

/-- A datum of datatype `d` written by its lexical form. -/
def lx (d : Dt) (s : String) : Obj :=
  match d.lexToVal R s with | some v => .val v | none => .ind 0
def oi (n : Int) : Obj := Obj.int n
def os (s : String) : Obj := Obj.str s
def ol (l : List Obj) : Obj := .lst l
def okF (name : String) (args : List Obj) (r : Obj) : Bool := callFunc R name args == some r
def okP (name : String) (args : List Obj) (b : Bool) : Bool := callPred R name args == some b
def unspecF (name : String) (args : List Obj) : Bool := (callFunc R name args).isNone
def unspecP (name : String) (args : List Obj) : Bool := (callPred R name args).isNone

/-! ## 2.1 / 2.2.1 Constants and symbol spaces -/

/-- "1.2"^^xs:decimal, "1"^^xs:integer are valid; "a+2"^^xs:decimal is not (Sec. 2.2.1). -/
example : Const.valid (stdSymbolSpaces R) ⟨"1.2", Dt.decimal.iri⟩ = true := by decide +kernel
example : Const.valid (stdSymbolSpaces R) ⟨"1", Dt.integer.iri⟩ = true := by decide +kernel
example : Const.valid (stdSymbolSpaces R) ⟨"a+2", Dt.decimal.iri⟩ = false := by decide +kernel
example : Const.valid (stdSymbolSpaces R) ⟨"http://www.example.org", Dt.rifNs ++ "iri"⟩ = true := by decide +kernel
/-- rif:local has the lexical space of xs:string -/
example : Const.valid (stdSymbolSpaces R) ⟨"http://www.example.org", Dt.rifNs ++ "local"⟩ = true := by decide +kernel
/-- not an absolute IRI -/
example : Const.valid (stdSymbolSpaces R) ⟨"no iri", Dt.rifNs ++ "iri"⟩ = false := by decide +kernel
/-- 35 datatypes + rif:iri + rif:local -/
example : (stdSymbolSpaces R).length = 37 := by decide +kernel
/-- "Different symbol spaces ... cannot share the same identifier or short name". -/
theorem stdSymbolSpaces_distinct (P : Params) :
    SymbolSpace.distinctIds (stdSymbolSpaces P) = true ∧
    SymbolSpace.distinctShortNames (stdSymbolSpaces P) = true := by
  have hid : (stdSymbolSpaces P).map (·.id) =
      Dt.all.map Dt.iri ++ [Dt.rifNs ++ "iri", Dt.rifNs ++ "local"] := by
    simp [stdSymbolSpaces, Dt.symbolSpace, rifIriSpace, rifLocalSpace, List.map_map,
      Function.comp_def]
  have hsn : (stdSymbolSpaces P).map (·.shortName) =
      Dt.all.map Dt.shortName ++ ["iri", "local"] := by
    simp [stdSymbolSpaces, Dt.symbolSpace, rifIriSpace, rifLocalSpace, List.map_map,
      Function.comp_def]
  have hlen : (stdSymbolSpaces P).length = 37 := by
    simp only [stdSymbolSpaces, List.length_append, List.length_map]
    have : Dt.all.length = 35 := by decide
    simp [this]
  unfold SymbolSpace.distinctIds SymbolSpace.distinctShortNames
  rw [hid, hsn, hlen]
  constructor <;> decide

/-- A witness of the lexical space of every datatype ("The lexical space ... is a non-empty set"). -/
def witness : Dt → String
  | .anyURI => "http://a/" | .base64Binary => "TWFu" | .boolean => "true"
  | .date => "2000-01-01" | .dateTime => "2000-01-01T00:00:00"
  | .dateTimeStamp => "2000-01-01T00:00:00Z" | .double => "1.5E0" | .float => "1.5E0"
  | .hexBinary => "0FB7" | .decimal => "1.5" | .integer => "1" | .long => "1" | .int => "1"
  | .short => "1" | .byte => "1" | .nonNegativeInteger => "0" | .positiveInteger => "1"
  | .unsignedLong => "1" | .unsignedInt => "1" | .unsignedShort => "1" | .unsignedByte => "1"
  | .nonPositiveInteger => "0" | .negativeInteger => "-1" | .string => "abc"
  | .normalizedString => "abc" | .token => "abc" | .language => "en-US" | .Name => "a:b"
  | .NCName => "ab" | .NMTOKEN => "ab-1" | .time => "12:00:00" | .dayTimeDuration => "P1D"
  | .yearMonthDuration => "P1Y" | .plainLiteral => "abc@en" | .xmlLiteral => "<a/>"

example : Dt.all.all (fun d => d.inLex R (witness d)) = true := by decide +kernel
/-- Every datatype has 35 entries: 33 xs: datatypes + PlainLiteral + XMLLiteral. -/
example : Dt.all.length = 35 := by decide +kernel
example : (Dt.all.filter Dt.isXs).length = 33 := by decide +kernel
/-- Derived datatypes are subsets (the sub-items of the list in Sec. 2.3), checked on witnesses. -/
example : Dt.all.all (fun d => match d.parent with
    | none => true
    | some p => match d.lexToVal R (witness d) with
      | some v => p.inVS R v
      | none => false) = true := by decide +kernel

/-! ## 2.3 Lexical-to-value mappings and value spaces -/

example : Dt.integer.lexToVal R "+042" = some (Val.int 42) := by decide +kernel
example : Dt.byte.lexToVal R "127" = some (Val.int 127) := by decide +kernel
example : Dt.byte.lexToVal R "128" = none := by decide +kernel
example : Dt.unsignedByte.lexToVal R "-1" = none := by decide +kernel
example : Dt.positiveInteger.lexToVal R "0" = none := by decide +kernel
example : Dt.nonPositiveInteger.lexToVal R "0" = some (Val.int 0) := by decide +kernel
example : Dt.integer.lexToVal R "1.0" = none := by decide +kernel
/-- the integer 1 and the decimal 1.0 are the same point of the value space -/
example : Dt.decimal.lexToVal R "1.0" = Dt.integer.lexToVal R "01" := by decide +kernel
example : Dt.decimal.lexToVal R "-0.050" = some (.dec ⟨-1, 20⟩) := by decide +kernel
example : Dt.boolean.lexToVal R "1" = some (.bool true) := by decide +kernel
example : Dt.boolean.lexToVal R "yes" = none := by decide +kernel
example : Dt.double.lexToVal R "INF" = some (.dbl (.inf false)) := by decide +kernel
example : Dt.double.lexToVal R "-0" = some (.dbl (.zero true)) := by decide +kernel
example : Dt.double.lexToVal R "NaN" = some (.dbl .nan) := by decide +kernel
example : Dt.double.lexToVal R "1.5e2" = some (.dbl (.fin 150)) := by decide +kernel
example : Dt.float.lexToVal R "1e39" = some (.flt (.inf false)) := by decide +kernel
/-- the float and the double value spaces are different from each other -/
example : (Dt.float.lexToVal R "1.5") ≠ (Dt.double.lexToVal R "1.5") := by decide +kernel
example : Dt.string.lexToVal R "a b" = some (.str "a b") := by decide +kernel
example : Dt.token.lexToVal R " a" = none := by decide +kernel
example : Dt.token.lexToVal R "a  b" = none := by decide +kernel
example : Dt.normalizedString.lexToVal R "a\tb" = none := by decide +kernel
example : Dt.NCName.lexToVal R "a:b" = none := by decide +kernel
example : Dt.Name.lexToVal R "a:b" = some (.str "a:b") := by decide +kernel
example : Dt.language.lexToVal R "en-US" = some (.str "en-US") := by decide +kernel
example : Dt.language.lexToVal R "toolongtag" = none := by decide +kernel
example : Dt.hexBinary.lexToVal R "0FB7" = some (.hex [15, 183]) := by decide +kernel
example : Dt.hexBinary.lexToVal R "0FB" = none := by decide +kernel
example : Dt.base64Binary.lexToVal R "TWE=" = some (.b64 [77, 97]) := by decide +kernel
example : Dt.base64Binary.lexToVal R "TWFu" = some (.b64 [77, 97, 110]) := by decide +kernel
example : Dt.base64Binary.lexToVal R "TWF=" = none := by decide +kernel
example : Dt.dateTime.lexToVal R "2000-02-30T11:12:00" = none := by decide +kernel
example : Dt.dateTime.lexToVal R "2000-12-31T24:00:00Z"
    = some (.dateTime ⟨2001, 1, 1, 0, 0, 0, some 0⟩) := by decide +kernel
example : Dt.dateTime.lexToVal R "2000-10-30T11:12:00-05:00"
    = some (.dateTime ⟨2000, 10, 30, 11, 12, 0, some (-300)⟩) := by decide +kernel
example : Dt.dateTimeStamp.lexToVal R "2000-10-30T11:12:00" = none := by decide +kernel
example : Dt.date.lexToVal R "2000-02-29" = some (.date ⟨2000, 2, 29, none⟩) := by decide +kernel
example : Dt.date.lexToVal R "1900-02-29" = none := by decide +kernel
example : Dt.time.lexToVal R "24:00:00" = some (.time ⟨0, 0, 0, none⟩) := by decide +kernel
example : Dt.time.lexToVal R "12:00:00+14:01" = none := by decide +kernel
example : Dt.dayTimeDuration.lexToVal R "P1DT2H3M4.5S"
    = some (.dur ⟨0, ⟨187569, 2⟩⟩) := by decide +kernel
example : Dt.yearMonthDuration.lexToVal R "-P1Y2M" = some (.dur ⟨-14, 0⟩) := by decide +kernel
example : Dt.yearMonthDuration.lexToVal R "P1D" = none := by decide +kernel
example : Dt.dayTimeDuration.lexToVal R "P1Y" = none := by decide +kernel
example : Dt.dayTimeDuration.lexToVal R "PT" = none := by decide +kernel
/-- rdf:PlainLiteral: `"s@"` is the string, `"s@lang"` the pair with lower-cased tag -/
example : Dt.plainLiteral.lexToVal R "abc@" = some (.str "abc") := by decide +kernel
example : Dt.plainLiteral.lexToVal R "abc@EN" = some (.pl "abc" "en") := by decide +kernel
example : Dt.plainLiteral.lexToVal R "abc" = none := by decide +kernel
/-- the value space of xs:string is included in that of rdf:PlainLiteral (restated in the
    completion pass: both value spaces contain only strings of XML `Char`s, so the earlier
    statement "every Lean string is in both" was too strong) -/
theorem string_vs_in_plainLiteral (P : Params) (s : String) :
    Dt.string.inVS P (.str s) = true → Dt.plainLiteral.inVS P (.str s) = true := by
  intro h; exact h
example : Dt.string.inVS R (.str "a\u0001b") = false := by decide +kernel
/-- the value space of xs:integer is included in that of xs:decimal -/
theorem integer_vs_in_decimal (P : Params) (q : Q) (h : Dt.integer.inVS P (.dec q) = true) :
    Dt.decimal.inVS P (.dec q) = true := by
  have hd : q.den = 1 := by
    simp [Dt.inVS, Dt.intRange, Q.isInt] at h
    exact h
  simp [Dt.inVS, Q.isDecimal, hd, Q.isDecimalFuel]
example : Dt.decimal.inVS R (.dec ⟨1, 3⟩) = false := by decide  -- 1/3 has no decimal expansion
/-- shortest canonical float: the value 1.5 prints as `1.5E0` -/
example : (Val.dbl (.fin ⟨3, 2⟩)).toStr R = some "1.5E0" := by decide +kernel
/-- IEEE double rounding: 0.1 is not exactly representable -/
example : Dt.double.lexToVal R "0.1" ≠ some (.dbl (.fin ⟨1, 10⟩)) := by decide +kernel
example : (Dt.double.lexToVal R "0.1").bind (·.toStr R) = some "1.0E-1" := by decide +kernel
/-- Constants with different lexical forms denote the same value (cf. the earlier audit's RIF-1). -/
example : Const.value R ⟨"01", Dt.integer.iri⟩ = Const.value R ⟨"1", Dt.integer.iri⟩ := by decide +kernel
example : Const.value R ⟨"1.0", Dt.decimal.iri⟩ = Const.value R ⟨"1", Dt.integer.iri⟩ := by decide +kernel
example : Const.value R ⟨"a", Dt.string.iri⟩ = Const.value R ⟨"a@", Dt.plainLiteral.iri⟩ := by decide +kernel
example : (⟨"01", Dt.integer.iri⟩ : Const) ≠ ⟨"1", Dt.integer.iri⟩ := by decide +kernel

/-! ## 2.2 / 2.2.2 / 2.2.3 Directives, shortcuts, relative IRIs -/

def dirs : Directives :=
  ⟨some "http://www.example.org", ("ex", "http://www.example.org/") :: standardPrefixes⟩
example : dirs.wf R = true := by decide +kernel
example : isPrefixName "ex1_" = true ∧ isPrefixName "_x" = false ∧ isPrefixName "" = false := by decide +kernel
example : standardPrefixes.length = 5 := by decide +kernel
def expand (c : ConstSyntax) : Option Const := dirs.expand R resolveBasic c
/-- `ex:xyz` and `<http://www.example.org/xyz>` abbreviate the same rif:iri constant (Sec. 2.2.2) -/
example : expand (.shortIri (.curie "ex" "xyz"))
    = some ⟨"http://www.example.org/xyz", Dt.rifNs ++ "iri"⟩ := by decide +kernel
example : expand (.shortIri (.angle "http://www.example.org/xyz"))
    = expand (.shortIri (.curie "ex" "xyz")) := by decide +kernel
/-- Sec. 2.2.3: with Base(<http://www.example.org>), `<./xyz>` is `http://www.example.org/xyz`. -/
example : expand (.shortIri (.angle "./xyz")) = expand (.shortIri (.curie "ex" "xyz")) := by decide +kernel
example : expand (.long "./xyz" (.curie "rif" "iri")) = some ⟨"./xyz", Dt.rifNs ++ "iri"⟩ := by decide +kernel
example : expand (.shortIri (.curie "nope" "xyz")) = none := by decide +kernel
example : expand (.shortString "My String!") = some ⟨"My String!", Dt.string.iri⟩ := by decide +kernel
example : classifyNumeric "1.2" = some .decimal := by decide +kernel
example : classifyNumeric "1" = some .integer := by decide +kernel
example : classifyNumeric "-12e3" = some .double := by decide +kernel
example : classifyNumeric "1.5E+3" = some .double := by decide +kernel
example : classifyNumeric ".5" = some .decimal := by decide +kernel
example : classifyNumeric "." = none := by decide +kernel
example : classifyNumeric "1e" = none := by decide +kernel
/-- "there is no shortcut for "1"^^xs:decimal": numeric text without '.' or exponent is an integer -/
example : expand (.shortNumeric "1") = some ⟨"1", Dt.integer.iri⟩ := by decide +kernel
example : expand (.shortLocal "myLocalConstant") = some ⟨"myLocalConstant", Dt.rifNs ++ "local"⟩ := by decide +kernel
example : expand (.shortLocal "a:b") = none := by decide +kernel
example : expand (.shortPlain "abc" "en") = some ⟨"abc@en", Dt.plainLiteral.iri⟩ := by decide +kernel
/-- `resolveBasic`: RFC 3986 examples -/
example : resolveBasic "http://a/b/c/d;p?q" "g" = "http://a/b/c/g" := by decide +kernel
example : resolveBasic "http://a/b/c/d;p?q" "../g" = "http://a/b/g" := by decide +kernel
example : resolveBasic "http://a/b/c/d;p?q" "/g" = "http://a/g" := by decide +kernel
example : resolveBasic "http://a/b/c/d;p?q" "//g" = "http://g" := by decide +kernel
example : resolveBasic "http://a/b/c/d;p?q" "g:h" = "g:h" := by decide +kernel

/-! ## 3.1 / Appendix 6: external schemas, instantiation, coherence -/

/-- Schemas of RIF-FLD style: `(?X ?Y; ?X[foo->?Y])`. -/
def sXY : Schema := ⟨["X", "Y"], .frame (.var "X") [.slot (.const ⟨"foo", Dt.string.iri⟩) (.var "Y")]⟩
def sVW : Schema := ⟨["V", "W"], .frame (.var "V") [.slot (.const ⟨"foo", Dt.string.iri⟩) (.var "W")]⟩
def sYX : Schema := ⟨["Y", "X"], .frame (.var "X") [.slot (.const ⟨"foo", Dt.string.iri⟩) (.var "Y")]⟩
/-- "(?X ?Y; ?X[foo->?Y]) and (?V ?W; ?V[foo->?W]) are considered to be indistinguishable ... but
    (?X ?Y; ?X[foo->?Y]) and (?Y ?X; ?X[foo->?Y]) are viewed as different schemas." -/
example : sXY.equiv sVW = true := by decide +kernel
example : sXY.equiv sYX = false := by decide +kernel
example : sXY.wfFLD = true := by decide +kernel
/-- ... but by the definition's own wording ("τ is a positional or a named-argument term") a
    frame schema is not an external schema (see Observations in the coverage file). -/
example : sXY.wf = false := by decide +kernel
/-- "?Z[foo->f(a ?P)] is an instantiation of (?X ?Y; ?X[foo->?Y])" -/
example : sXY.InstOf
    (.frame (.var "Z") [.slot (.const ⟨"foo", Dt.string.iri⟩)
      (.pos (.const ⟨"f", Dt.rifNs ++ "iri"⟩) [.const ⟨"a", Dt.rifNs ++ "iri"⟩, .var "P"])]) :=
  ⟨fun v => if v = "X" then .var "Z" else .pos (.const ⟨"f", Dt.rifNs ++ "iri"⟩)
      [.const ⟨"a", Dt.rifNs ++ "iri"⟩, .var "P"], by simp [sXY, Term.subst, Term.substL]⟩
/-- The same two schemas in one set are not coherent: `?A[foo->?B]` instantiates both. -/
theorem sXY_sYX_not_coherent : ¬ Coherent [sXY, sYX] := by
  intro h
  have h1 := h (.frame (.var "A") [.slot (.const ⟨"foo", Dt.string.iri⟩) (.var "B")])
    sXY (by simp) sYX (by simp)
    ⟨fun v => if v = "X" then .var "A" else .var "B", by simp [sXY, Term.subst, Term.substL]⟩
    ⟨fun v => if v = "X" then .var "A" else .var "B", by simp [sYX, Term.subst, Term.substL]⟩
  have h2 : sXY.equiv sYX = false := by decide
  rw [h2] at h1
  exact Bool.false_ne_true h1

/-- a variable is never an instantiation of an external schema, so `External(?X)` is
    not well-formed (Appendix 6) -/
theorem var_not_instance (s : Schema) (h : s.term.isSchemaTerm = true) (x : String) :
    ¬ s.InstOf (.var x) := by
  rintro ⟨σ, hσ⟩
  revert h
  cases ht : s.term <;> simp_all [Term.subst, Term.isSchemaTerm]

/-- The schema of a built-in `f` with `n` arguments is `( ?X1 ... ?Xn; f(?X1 ... ?Xn) )` and
    is an external schema in the sense of Appendix 6. -/
example : (builtinSchema (Dt.funcNs ++ "numeric-add") 2).wf = true := by decide +kernel
example : (builtinSchema (Dt.funcNs ++ "make-list") 0).wf = true := by decide +kernel
/-- Different arities give different schemas -/
example : (builtinSchema "f" 1).equiv (builtinSchema "f" 2) = false := by decide +kernel
example : (builtinSchema "f" 2).equiv (builtinSchema "g" 2) = false := by decide +kernel

/-- "A set of external schemas is coherent if there is no term that is an instantiation of two
    distinct schemas": any set of built-in schemas (one per name and arity) is coherent. -/
theorem builtinSchemas_coherent (S : List Schema)
    (h : ∀ s ∈ S, ∃ f n, s = builtinSchema f n) : Coherent S := by
  intro t s₁ h₁ s₂ h₂ i₁ i₂
  obtain ⟨f₁, n₁, rfl⟩ := h s₁ h₁
  obtain ⟨f₂, n₂, rfl⟩ := h s₂ h₂
  obtain ⟨σ₁, e₁⟩ := i₁
  obtain ⟨σ₂, e₂⟩ := i₂
  have e := e₁.symm.trans e₂
  have key : ∀ (f : String) (n : Nat) (σ : String → Term),
      (builtinSchema f n).term.subst σ =
        .pos (.const ⟨f, Dt.rifNs ++ "iri"⟩)
          (((List.range n).map (fun i => "X" ++ toString (i + 1))).map (fun v => σ v)) := by
    intro f n σ
    simp only [builtinSchema, Term.subst]
    congr 1
    generalize (List.range n).map (fun i => "X" ++ toString (i + 1)) = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.map, Term.substL, Term.subst, ih]
  rw [key, key] at e
  simp only [Term.pos.injEq, Term.const.injEq, Const.mk.injEq] at e
  obtain ⟨hf, hl⟩ := e
  have hn : n₁ = n₂ := by
    have := congrArg List.length hl
    simpa using this
  obtain ⟨hf, -⟩ := hf
  subst hf; subst hn
  exact Schema.equiv_refl _

/-! ## 3.2 / 4 preamble: unspecified values outside the domain -/

/-- Outside the domain nothing is determined: `func:numeric-add("a"^^xs:string, 1)` has two
    respecting interpretations with different values (the document: "the value ... is
    unspecified ... it can vary from one implementation to another"). -/
example : unspecF "numeric-add" [os "a", oi 1] = true := by decide +kernel
example : ∃ I J : ExtInterp, I.RespectsFunc R (numericFunc "numeric-add" .add) ∧
    J.RespectsFunc R (numericFunc "numeric-add" .add) ∧
    (I.Iexternal (numericFunc "numeric-add" .add).iri 2 [os "a", oi 1] ==
      J.Iexternal (numericFunc "numeric-add" .add).iri 2 [os "a", oi 1]) = false := by
  refine ⟨⟨fun _ _ args => ((numericFunc "numeric-add" .add).eval R args).getD (Obj.ind 0),
      fun _ => true⟩,
    ⟨fun _ _ args => ((numericFunc "numeric-add" .add).eval R args).getD (Obj.ind 1),
      fun _ => true⟩, ?_, ?_, ?_⟩
  · intro args r _ h; simp [h]
  · intro args r _ h; simp [h]
  · decide

end Validation
end Owl2Verify.SemWeb.Full.RifDtb
