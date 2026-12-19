import LeanSemanticWeb.Specs.RifDtb

/-!
  LeanSemanticWeb.Specs.RifDtb.DefectProofs

  Lean statements of defects in RIF Datatypes and Built-Ins 1.0 (batch d4: NRULE-43, 44, 45, 46,
  47, 48, 51, 54, 55, 59, 60).  NRULE-49 and NRULE-56 are editorial and have no statement.  The
  module normalises the typos it finds; where a statement is about the text as printed, the
  printed line is transcribed here (`DocSchema`, `DocNotEqualClause`) and compared with the
  module's `Schema` and built-in tables.
-/

set_option maxRecDepth 100000

namespace LeanSemanticWeb.Specs.RifDtb.DefectProofs

open LeanSemanticWeb.Specs.RifDtb
open LeanSemanticWeb.Specs.RifDtb.Validation

/-! ## NRULE-43: "outside" missing in the numeric domain (4.5.1) -/

/-- The LITERAL reading of the last alternative of the numeric domain (own definition): the
domain excludes arguments whose result "is a value from the xs:decimal value spaces expressible
with sixteen total digits", so a result is acceptable when it is NOT such a value. -/
def literalDomainOk (result : Q) : Bool := !decOk result

/-- NRULE-43 (DTB 4.5.1, the domain of `func:numeric-add` etc.): read as printed, the domain
excludes every result expressible with sixteen digits, so 1 + 2 = 3 would be outside the domain and
a product of 20 digits inside it; the module (and the duration clauses, "outside what minimal
conformance requires") has it the other way round.  Depends on the literal reading
`literalDomainOk` (own definition); the module's side is `okF`/`unspecF` on `numeric-add` and
`numeric-multiply`. -/
theorem nrule_43_outside_missing :
    okF "numeric-add" [oi 1, oi 2] (oi 3) = true ∧ literalDomainOk (Q.ofInt 3) = false ∧
    unspecF "numeric-multiply" [oi 10000000000, oi 10000000000] = true ∧
    literalDomainOk (Q.ofInt 100000000000000000000) = true := by
  decide +kernel

/-! ## Transcribed schema lines -/

/-- A schema as printed in the document: the variables listed, the name of the function or
predicate with its prefix as written, and the variables of its arguments (own helper for the
statements below). -/
structure DocSchema where
  vars : List String
  head : String
  args : List String

/-- Expand the prefixes `func:` and `pred:`; other names (`fn:...`) are left as printed. -/
def expandName (s : String) : String :=
  if s.startsWith "func:" then Dt.funcNs ++ String.ofList (s.toList.drop 5)
  else if s.startsWith "pred:" then Dt.predNs ++ String.ofList (s.toList.drop 5)
  else s

/-- The module's `Schema` for a printed schema line. -/
def DocSchema.toSchema (d : DocSchema) : Schema :=
  ⟨d.vars, .pos (.const ⟨expandName d.head, Dt.rifNs ++ "iri"⟩) (d.args.map Term.var)⟩

/-! ## NRULE-44: the mapping of func:not names func:numeric-mod (4.6.1.1) -/

/-- 4.6.1.1, "Schema: (?arg ; func:not( ?arg ) )". -/
def notSchemaLine : DocSchema := ⟨["arg"], "func:not", ["arg"]⟩
/-- 4.6.1.1, "Mapping: Iexternal( ?arg ; func:numeric-mod(?arg) )(a1) = ...". -/
def notMappingLine : DocSchema := ⟨["arg"], "func:numeric-mod", ["arg"]⟩

/-- NRULE-44 (DTB 4.6.1.1): the schema printed under the mapping of `func:not` is a different
schema from the one printed in the section's own schema line; it is the unary schema of
`func:numeric-mod`, which is a binary function in the module's transcription of 4.5.1 (so the
mapping line is not even a schema of a built-in). -/
theorem nrule_44_not_mapping_names_numeric_mod :
    notSchemaLine.toSchema.equiv (builtinSchema (Dt.funcNs ++ "not") 1) = true ∧
    notMappingLine.toSchema.equiv notSchemaLine.toSchema = false ∧
    notMappingLine.toSchema.equiv (builtinSchema (Dt.funcNs ++ "numeric-mod") 1) = true ∧
    (findFunc (Dt.funcNs ++ "numeric-mod")).map (·.arity) = some (.exactly 2) := by
  decide +kernel

/-! ## NRULE-45: schema name slips (4.7.1.10, 4.7.2.3) -/

/-- 4.7.1.10, "Schema: ( ?uri ;func:escape-html-uri( ?arg ) )". -/
def escapeSchemaLine : DocSchema := ⟨["uri"], "func:escape-html-uri", ["arg"]⟩
/-- 4.7.1.10, "Mapping: Iexternal( ?arg; func:escape-html-uri( ?arg ) )(s) = ...". -/
def escapeMappingLine : DocSchema := ⟨["arg"], "func:escape-html-uri", ["arg"]⟩
/-- 4.7.2.3, "Schema: (?arg1 ?arg2; fn:ends-with( ?arg1 ?arg2 ) )". -/
def endsWithSchemaLine : DocSchema := ⟨["arg1", "arg2"], "fn:ends-with", ["arg1", "arg2"]⟩
/-- 4.7.2.3, "Itruth ο Iexternal( ?arg1 ?arg2; pred:ends-with(?arg1 ?arg2) )(s1 s2) = ...". -/
def endsWithMappingLine : DocSchema := ⟨["arg1", "arg2"], "pred:ends-with", ["arg1", "arg2"]⟩

/-- NRULE-45 (DTB 4.7.1.10 and 4.7.2.3): the printed schema of `func:escape-html-uri` lists the
variable `?uri` but its term uses `?arg`, so it is not a schema in the sense of Appendix 6 ("a list
of all distinct variables that occur in τ"), while the schema of its mapping line is; the printed
schema of `pred:ends-with` names the XPath function `fn:ends-with`, which is not a built-in
predicate of the catalogue, and is not equivalent to the schema of its mapping line. -/
theorem nrule_45_schema_name_slips :
    escapeSchemaLine.toSchema.varsOk = false ∧ escapeMappingLine.toSchema.varsOk = true ∧
    escapeMappingLine.toSchema.equiv (builtinSchema (Dt.funcNs ++ "escape-html-uri") 1) = true ∧
    (findPred (expandName "fn:ends-with")).isNone = true ∧
    endsWithSchemaLine.toSchema.equiv endsWithMappingLine.toSchema = false ∧
    endsWithMappingLine.toSchema.equiv (builtinSchema (Dt.predNs ++ "ends-with") 2) = true := by
  decide +kernel

/-! ## NRULE-46 and NRULE-47: the not-equal predicates (4.9.2, 4.8.2.24) -/

/-- A sentence "The predicate P has the same domains as Q and is true whenever R is false", as
printed (own helper). -/
structure DocNotEqualClause where
  defined : String
  sameDomainsAs : String
  falseOf : String

/-- 4.9.2, under the heading `pred:XMLLiteral-not-equal`. -/
def clause_4_9_2 : DocNotEqualClause :=
  ⟨"pred:time-not-equal", "pred:XMLLiteral-equal", "pred:XMLLiteral-equal"⟩
/-- 4.9.2's heading. -/
def heading_4_9_2 : String := "pred:XMLLiteral-not-equal"

/-- NRULE-46 (DTB 4.9.2): the sentence names `pred:time-not-equal` where the section defines
`pred:XMLLiteral-not-equal`.  Read as printed it would make `pred:time-not-equal` true on two
different XML literals; in the module (transcription of 4.8.2) the two literals are outside the
domain of `time-not-equal`, whereas `XMLLiteral-equal` is false and `XMLLiteral-not-equal` true on
them. -/
theorem nrule_46_time_not_equal_for_xml :
    clause_4_9_2.defined ≠ heading_4_9_2 ∧
    okP "XMLLiteral-equal" [lx .xmlLiteral "<a/>", lx .xmlLiteral "<b/>"] false = true ∧
    okP "XMLLiteral-not-equal" [lx .xmlLiteral "<a/>", lx .xmlLiteral "<b/>"] true = true ∧
    unspecP "time-not-equal" [lx .xmlLiteral "<a/>", lx .xmlLiteral "<b/>"] = true := by
  decide +kernel

/-- 4.8.2.24, under the heading `pred:duration-not-equal`. -/
def clause_4_8_2_24 : DocNotEqualClause :=
  ⟨"pred:duration-equal", "pred:duration-equal", "pred:duration-equal"⟩

/-- NRULE-47 (DTB 4.8.2.24): the sentence defines `pred:duration-equal` as true whenever
`pred:duration-equal` is false.  Read as printed, the module's `duration-equal`, which is false
on P1Y and P2Y, would have to be true there (the requirement "false implies true" fails at that
pair); the module's `duration-not-equal` (the intended subject) is true there. -/
theorem nrule_47_duration_equal_defined_by_itself :
    clause_4_8_2_24.defined = clause_4_8_2_24.falseOf ∧
    callPred R "duration-equal" [ymd "P1Y", ymd "P2Y"] = some false ∧
    ¬ (callPred R "duration-equal" [ymd "P1Y", ymd "P2Y"] = some false →
       callPred R "duration-equal" [ymd "P1Y", ymd "P2Y"] = some true) ∧
    okP "duration-not-equal" [ymd "P1Y", ymd "P2Y"] true = true := by
  decide +kernel

/-! ## NRULE-48: schemas of the or-equal predicates (4.8.2.26, 4.8.2.28) -/

/-- 4.8.2.26, "Schema : (?arg1 ?arg2 ; pred:dayTimeDuration-greater-than( ?arg1 ?arg2 ) )" under
`pred:dayTimeDuration-greater-than-or-equal`. -/
def dayTimeGeSchemaLine : DocSchema :=
  ⟨["arg1", "arg2"], "pred:dayTimeDuration-greater-than", ["arg1", "arg2"]⟩
/-- 4.8.2.28, "Schema : (?arg1 ?arg2 ; pred:yearMonthDuration--greater-than( ?arg1 ?arg2 ) )" under
`pred:yearMonthDuration-greater-than-or-equal`. -/
def yearMonthGeSchemaLine : DocSchema :=
  ⟨["arg1", "arg2"], "pred:yearMonthDuration--greater-than", ["arg1", "arg2"]⟩

/-- NRULE-48 (DTB 4.8.2.26, 4.8.2.28): the printed schema of `dayTimeDuration-greater-than-or-equal`
is the schema of `dayTimeDuration-greater-than`, a different predicate (they differ on P1D, P1D),
and not the schema of the or-equal predicate; the printed schema of
`yearMonthDuration-greater-than-or-equal` names `yearMonthDuration--greater-than` (doubled hyphen),
which is no predicate of the catalogue. -/
theorem nrule_48_or_equal_schemas :
    dayTimeGeSchemaLine.toSchema.equiv (builtinSchema (Dt.predNs ++ "dayTimeDuration-greater-than") 2) = true ∧
    dayTimeGeSchemaLine.toSchema.equiv
      (builtinSchema (Dt.predNs ++ "dayTimeDuration-greater-than-or-equal") 2) = false ∧
    okP "dayTimeDuration-greater-than" [dtd "P1D", dtd "P1D"] false = true ∧
    okP "dayTimeDuration-greater-than-or-equal" [dtd "P1D", dtd "P1D"] true = true ∧
    (findPred (expandName "pred:yearMonthDuration--greater-than")).isNone = true ∧
    (findPred (Dt.predNs ++ "yearMonthDuration-greater-than-or-equal")).isSome = true ∧
    yearMonthGeSchemaLine.toSchema.equiv
      (builtinSchema (Dt.predNs ++ "yearMonthDuration-greater-than-or-equal") 2) = false := by
  decide +kernel

/-! ## NRULE-51: casting by value loses the source type (4.4.1) -/

/-- NRULE-51 (DTB 4.4.1): casts are defined on values, but F&O's casts depend on the source type.
The zero `xs:yearMonthDuration` "P0M" and the zero `xs:dayTimeDuration` "PT0S" are the same value in
the module (values carry no type), so casting either to `xs:string` gives the same string, "PT0S";
for the yearMonthDuration the result is not "P0M" (the F&O result for that type is the unintended
difference).  Uses the module's `lx`, `callCast`. -/
theorem nrule_51_cast_loses_source_type :
    (lx .yearMonthDuration "P0M" == lx .dayTimeDuration "PT0S") = true ∧
    (callCast R Dt.string [lx .yearMonthDuration "P0M"] == some (os "PT0S")) = true ∧
    (callCast R Dt.string [lx .dayTimeDuration "PT0S"] == some (os "PT0S")) = true ∧
    (callCast R Dt.string [lx .yearMonthDuration "P0M"] == some (os "P0M")) = false := by
  decide +kernel

/-! ## NRULE-54: func:intersect is described informally (4.11.4.13) -/

/-- The requirement of 4.11.4.13 as printed: "a list which contains exactly those items which are
common to all argument lists. The order of the items in the returned list is the same as the order
in ?list1" (for two lists of numbers; items checked over the elements that occur in the inputs and the
result; the order requirement is read as "the result is a subsequence of ?list1"). -/
def IntersectReq (l1 l2 res : List Nat) : Prop :=
  (∀ x ∈ l1 ++ l2 ++ res, (x ∈ res ↔ (x ∈ l1 ∧ x ∈ l2))) ∧ res.isSublist l1 = true

instance (l1 l2 res : List Nat) : Decidable (IntersectReq l1 l2 res) := by
  unfold IntersectReq; infer_instance

/-- Reading 1 (own): keep the items of ?list1 that occur in ?list2, with repetitions. -/
def intersectKeep (l1 l2 : List Nat) : List Nat := l1.filter (fun x => l2.contains x)
/-- Reading 2 (own): as reading 1, but each item once (first occurrence). -/
def intersectDistinct (l1 l2 : List Nat) : List Nat := (intersectKeep l1 l2).eraseDups

/-- NRULE-54 (DTB 4.11.4.13): on `List(0 0 1)` and `List(0 1)` the text is satisfied both by
`List(0 0 1)` (reading 1) and by `List(0 1)` (reading 2), which differ; the module chose reading 2
(`func:intersect` gives `List(0 1)`). -/
theorem nrule_54_intersect_duplicates :
    IntersectReq [0, 0, 1] [0, 1] (intersectKeep [0, 0, 1] [0, 1]) ∧
    IntersectReq [0, 0, 1] [0, 1] (intersectDistinct [0, 0, 1] [0, 1]) ∧
    intersectKeep [0, 0, 1] [0, 1] ≠ intersectDistinct [0, 0, 1] [0, 1] ∧
    okF "intersect" [li [0, 0, 1], li [0, 1]] (li [0, 1]) = true ∧
    okF "intersect" [li [0, 0, 1], li [0, 1]] (li [0, 0, 1]) = false := by
  decide +kernel

/-! ## NRULE-55: the domain indices of func:make-list (4.11.4.1) -/

/-- The variables of the schema line "(?item1 ... ?itemn; ...)" of `func:make-list` for `n`
arguments. -/
def makeListSchemaVars (n : Nat) : List String := (List.range n).map (fun i => "item" ++ toString (i + 1))
/-- The variables of the line "Domains: ?item0: unrestricted ... ?itemn: unrestricted" for `n`
arguments (numbering from 0). -/
def makeListDomainVars (n : Nat) : List String := (List.range (n + 1)).map (fun i => "item" ++ toString i)

/-- NRULE-55 (DTB 4.11.4.1): the domain line names `?item0` and `?itemn` (n + 1 variables) while the
schema line has `?item1` to `?itemn` (n variables); with n = 3 the domain has a variable `item0` that
is not a variable of the schema, and the domain variables are not the variables of a well-formed
schema for the term `func:make-list(?item1 ?item2 ?item3)`. -/
theorem nrule_55_make_list_domain_indices :
    makeListSchemaVars 3 = ["item1", "item2", "item3"] ∧
    makeListDomainVars 3 = ["item0", "item1", "item2", "item3"] ∧
    "item0" ∉ makeListSchemaVars 3 ∧
    (DocSchema.toSchema ⟨makeListSchemaVars 3, "func:make-list", makeListSchemaVars 3⟩).varsOk = true ∧
    (DocSchema.toSchema ⟨makeListDomainVars 3, "func:make-list", makeListSchemaVars 3⟩).varsOk = false := by
  decide +kernel

/-! ## NRULE-59: external schemas for frames (Section 6) -/

/-- NRULE-59 (DTB 6): the document's own example schema `(?X ?Y; ?X[foo->?Y])` has a frame as its
term, so by the definition as printed ("τ is a positional or a named-argument term") it is not an
external schema, although the same section declares it indistinguishable from `(?V ?W; ?V[foo->?W])`
and different from `(?Y ?X; ?X[foo->?Y])`.  Uses the module's `Schema.wf` (literal definition) and
`Schema.wfFLD`. -/
theorem nrule_59_frame_schema_not_schema :
    sXY.wf = false ∧ sXY.wfFLD = true ∧ sXY.equiv sVW = true ∧ sXY.equiv sYX = false := by
  decide +kernel

/-! ## NRULE-60: "seven components" and "the second component" (4.8) -/

/-- The seven components of the date/time values, in the order of the text. -/
def dtComponents : List String := ["year", "month", "day", "hour", "minute", "second", "timezone"]

/-- Types in the sentences "The value of the first five components are xs:integers. The value of the
second component is an xs:decimal and the value of the timezone component is an
xs:dayTimeDuration". -/
inductive CType where
  | integer | decimal | duration
  deriving DecidableEq, Repr

/-- The typing the sentences give when "the second component" is the component at position `i`
of the list (own definition; reading A: `i = 1`, the second in the list; reading B: `i = 5`, the
component named "second"). -/
def requiredTypes (i : Nat) : List (String × CType) :=
  (dtComponents.take 5).map (fun n => (n, CType.integer)) ++
    [(dtComponents.getD i "", CType.decimal), ("timezone", CType.duration)]

/-- A typing is consistent when no component gets two types. -/
def consistentTyping (l : List (String × CType)) : Bool :=
  l.all fun a => l.all fun b => a.1 != b.1 || decide (a.2 = b.2)

/-- NRULE-60 (DTB 4.8): if "the second component" is the second of the seven (reading A), the
month is both one of the "first five" integers and the decimal, so the typing is inconsistent; if it
is the component named "second" (reading B, the intended one and the module's: `DTV.second : Q`)
the typing is consistent and gives the decimal to the sixth component.  Depends on the two readings
`requiredTypes 1` and `requiredTypes 5` (own definitions). -/
theorem nrule_60_second_component :
    consistentTyping (requiredTypes 1) = false ∧ consistentTyping (requiredTypes 5) = true ∧
    (requiredTypes 1).filter (·.1 == "month") = [("month", .integer), ("month", .decimal)] ∧
    (requiredTypes 5).lookup "second" = some .decimal := by
  decide +kernel

end LeanSemanticWeb.Specs.RifDtb.DefectProofs
