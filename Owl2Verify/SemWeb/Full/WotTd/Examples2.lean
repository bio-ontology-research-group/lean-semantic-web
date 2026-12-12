import Owl2Verify.SemWeb.Full.WotTd.Examples1
/-!
  Owl2Verify.SemWeb.Full.WotTd.Examples2

  Checks against the examples of Sections 7-9 and Appendix A of WoT Thing Description 1.1
  (context extensions, HTTP binding defaults, Thing Models), and the statements behind the
  Observations of the coverage file (each theorem names its Observation number).
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-! ## 7 TD Context Extensions (Examples 43-49) -/

/-- Example 43: the `@context` Array holds the TD IRI, a Map of prefixes and another IRI. -/
example : ctxArrayElemsOk P0 ex43 = true ∧ ctxOneMap ex43 = true ∧
    (ctxPrefixes ex43).map (·.1) = ["eg", "cov"] := by decide +kernel

/-- Example 44: a VersionInfo extended with `schema:softwareVersion` is still a VersionInfo
instance (extension terms are outside the Signature, hence unconstrained). -/
example : jsonInstance P0.inst tdModel (ex44.get? "version" |>.getD .null) "VersionInfo" = true := by
  decide +kernel

/-- Example 49 (7.3): the ACE scheme is defined only through a TD Context Extension: with the
extension's scheme name declared it satisfies 5.3.3.1, without it not; as an instance of
SecurityScheme it has the mandatory `scheme` ("Additional security schemes MUST be Subclasses of
the Class SecurityScheme"). -/
example : schemesDefined { P0 with extSchemes := ["ace:ACESecurityScheme"] } ex49 = true ∧
    schemesDefined P0 ex49 = false ∧
    jsonInstance P0.inst tdModel (((secDefs ex49).head?.map (·.2)).getD .null) "SecurityScheme" = true := by
  decide +kernel

/-! ## 8.3.1 HTTP defaults (Examples 50, 51) -/

/-- Example 50: the Property and Action forms of the first tab get the methods of the second tab
(GET for readproperty, POST for invokeaction). -/
example : Json.beq ((expandHttpForms ex50a).get? "properties" |>.getD .null) (ex50b.get? "properties" |>.getD .null) = true ∧
    Json.beq ((expandHttpForms ex50a).get? "actions" |>.getD .null) (ex50b.get? "actions" |>.getD .null) = true := by
  decide +kernel

/-- Example 50's second tab gives the Event form the single operation `subscribeevent`; Table 31
gives `["subscribeevent", "unsubscribeevent"]`, which 8.3.1 expands into two forms
(Observation 3). -/
theorem ex50_event_differs :
    Json.beq ((expandHttpForms ex50a).get? "events" |>.getD .null) (ex50b.get? "events" |>.getD .null) = false ∧
    ((firstIn (expandHttpForms ex50a) "events").arrAt "forms").map formOps = [["subscribeevent"], ["unsubscribeevent"]] := by
  decide +kernel

/-- Example 51: "A TD Processor will extend the multiple op values to separate forms entries" --
the expansion of the first tab is the second tab (the two tabs carry different `id` values). -/
theorem ex51_expansion : Json.beq ((expandHttpForms ex51a).erase "id") (ex51b.erase "id") = true := by decide +kernel

/-- 8.3.1: the first tab of Example 51 has two op values and no method (allowed); adding a method
to such a form is "not permitted". -/
example : noMethodWithMultipleOps ex51a = true ∧
    noMethodWithMultipleOps (ex51a.set "forms" (.arr [.obj [("op", .arr [.str "readallproperties", .str "writeallproperties"]),
      ("href", .str "https://x/p"), ("htv:methodName", .str "GET")]])) = false := by decide +kernel

/-! ## 9 Thing Models (Examples 3, 52-67) -/

/-- The Thing Models of the examples, by the URIs the examples use. -/
def exResolver : Resolver := fun u =>
  if u == "http://example.com/BasicOnOffTM" || u == "http://example.com/BasicOnOffTM.tm.jsonld" then some ex53
  else if u == "http://example.com/SmartLampControlwithDimming.tm.jsonld" || u == "http://example.com/SmartControlLampTM"
    || u == "http://example.com/LampWithDimmingTM.tm.jsonld" then some ex54
  else if u == "http://example.com/LampTM.tm.jsonld" then some ex3
  else if u == "./lampThingModel.tm.jsonld" then some ex62
  else none

/-- Example 3 and Example 52 are Thing Model declarations (9.2) with valid versioning (9.3.1)
and types (9.1). -/
example : tmDeclOk ex3 = true ∧ tmVersionOk ex52 = true ∧ isThingModel ex52 = true ∧
    tmTypeValid P0 ex3 = true ∧ minimalValid P0 ex3 = false := by decide +kernel

/-- 9.3.1: a TM version container with `instance` violates "the term instance MUST be omitted". -/
example : tmVersionOk (ex52.set "version" (.obj [("instance", .str "1.0.0")])) = false := by decide +kernel

/-- Example 54 extends Example 53: the resolved model has both properties and the new title. -/
example : ((resolveDoc exResolver 200 ex54).map (fun r => ((r.mapAt "properties").map (·.1), r.strAt? "title")))
    = some (["onOff", "dim"], some "Smart Lamp Control with Dimming") := by decide +kernel

/-- Example 55 imports the definition of onOff into switch. -/
example : ((resolveDoc exResolver 200 ex55).map (fun r => Json.beq (firstIn r "properties") (o [("type", s "boolean")])))
    = some true := by decide +kernel

/-- Example 56: relative imports; innerTemperature = genericTemperature patched with a title and a
minimum, outerTemperature with a title, a description and the unit K. -/
example : ((resolveDoc exResolver 200 ex56).map (fun r =>
      Json.beq (((r.mapAt "properties").find? (·.1 == "innerTemperature")).map (·.2) |>.getD .null)
        (o [("type", s "number"), ("unit", s "C"), ("title", s "The inner temperature"), ("minimum", n 10 0)]) &&
      ((((r.mapAt "properties").find? (·.1 == "outerTemperature")).map (·.2)).bind (·.strAt? "unit")) == some "K"))
    = some true := by decide +kernel

/-- Example 57: "Based on the JSON Merge Patch algorithm the {"title": null,"maximum": 80,"unit":
"%"} would act as a patch for the referenced origin content {"title": "Dimming level", "type":
"integer", "minimum": 0, "maximum": 100}" -- the RFC 7396 result. -/
theorem ex57_merge_patch :
    ((resolveDoc exResolver 200 ex57).map (fun r => Json.beq (firstIn r "properties")
      (o [("type", s "integer"), ("minimum", n 0 0), ("maximum", n 80 0), ("unit", s "%")]))) = some true := by
  decide +kernel

/-- The patch of Example 57 applied directly. -/
example : Json.beq (mergePatch (o [("title", s "Dimming level"), ("type", s "integer"), ("minimum", n 0 0), ("maximum", n 100 0)])
    (o [("title", .null), ("maximum", n 80 0), ("unit", s "%")]))
    (o [("type", s "integer"), ("minimum", n 0 0), ("maximum", n 80 0), ("unit", s "%")]) = true := by decide +kernel

/-- Example 58 is said to extend Example 53, but its link has `"rel": "extends"`, not
`tm:extends`: under 9.3.2 nothing is inherited, the resolved model lacks `onOff`
(Observation 14). -/
theorem ex58_not_extending :
    extendsTargets ex58 = [] ∧
    ((resolveDoc exResolver 200 ex58).map (fun r => (r.mapAt "properties").map (·.1))) = some ["status", "dimming"] := by
  decide +kernel

/-- 9.3.2 "it is not allowed that a "minimum":2 from a extended Thing Model can be overwritten with
"minimum":0": the value 1 is valid for the new definition and not for the original. -/
theorem minimum_two_to_zero_widens : ¬ NoWidening {} (o [("minimum", n 2 0)]) (o [("minimum", n 0 0)]) := by
  intro h
  have := h (n 1 0) (by decide +kernel)
  revert this; decide +kernel

/-- 9.3.2 "overwriting with "minimum":5 would work since all instances values will always fulfill
the restrictions of the extended Thing Model". -/
theorem minimum_two_to_five_ok : NoWidening {} (o [("minimum", n 2 0)]) (o [("minimum", n 5 0)]) := by
  intro v hv
  cases v with
  | num x =>
    revert hv
    simp only [valid, validate, Json.size, Json.size.sizeO, o, n, Json.strAt?, Json.get?, numericOk,
      JNum.le, JNum.lt, List.find?]
    cases x with
    | mk m f =>
      simp
      intro h
      have h10 : (0 : Int) ≤ 10 ^ f := Int.pow_nonneg (by decide)
      revert h h10
      generalize (10 : Int) ^ f = c
      intro h h10
      omega
  | null => revert hv; decide +kernel
  | bool _ => revert hv; simp [valid, validate, Json.size, o, n, Json.strAt?, Json.get?, List.find?]
  | str _ => revert hv; simp [valid, validate, Json.size, o, n, Json.strAt?, Json.get?, List.find?, stringOk, formatOk]
  | arr _ => revert hv; simp [valid, validate, Json.size, o, n, Json.strAt?, Json.get?, List.find?]
  | obj _ => revert hv; simp [valid, validate, o, n, Json.strAt?, Json.get?, List.find?, Json.mapAt, Json.strsAt]

/-- The first two models of Figure 6, as described in 9.3.2: overwriting the maximum of `dim` (0 to
100) with 120, or its type `integer` with `number`, admits values the original rejects. -/
theorem figure6_widenings :
    let dim := firstIn ex54 "properties"
    (valid {} (dim.set "maximum" (n 120 0)) (n 110 0) = true ∧ valid {} dim (n 110 0) = false) ∧
    (valid {} (dim.set "type" (s "number")) (n 15 1) = true ∧ valid {} dim (n 15 1) = false) := by
  decide +kernel

/-- Example 66 overwrites the maximum of `dim` with 200 -- the kind of overwrite 9.3.2 says SHOULD
NOT be made: 150 is valid for the derived definition and not for Example 54's (Observation 15). -/
theorem ex66_widens :
    ¬ NoWidening {} (firstIn ex54 "properties")
      (((resolveDoc exResolver 200 ex66).map (fun r => ((r.mapAt "properties").find? (·.1 == "dim")).map (·.2) |>.getD .null)).getD .null) := by
  intro h
  have := h (n 150 0) (by decide +kernel)
  revert this; decide +kernel

/-- Example 66 also redefines the name `dim` of the extended model's properties Map (9.3.2 "SHOULD
NOT overwrite the JSON names defined within the properties ... Map", as read here). -/
example : affordanceNamesKept ex54 ex66 = false := by decide +kernel

/-- Example 67 is presented as the TD derived from Example 66, but the derivation keeps the
inherited title "Smart Lamp Control with Dimming" and the inherited `dim` title, which Example 67
lacks (Observation 16). -/
theorem ex66_ex67_titles :
    ((tmToPartialTd exResolver 200 (fun _ => none) (fun _ => true) ex66).map (fun r =>
      (r.strAt? "title", (firstIn r "properties").strAt? "title", ((r.mapAt "properties").find? (·.1 == "dim")).map (fun p => p.2.strAt? "title"))))
      = some (some "Smart Lamp Control with Dimming", none, some (some "Dimming level")) ∧
    ex67.strAt? "title" = some "Smart Lamp Control" ∧
    (((ex67.mapAt "properties").find? (·.1 == "dim")).map (fun p => p.2.strAt? "title")) = some none := by
  decide +kernel

/-- Example 67 itself is a valid TD with one `type` link. -/
example : minimalValid P0 ex67 = true ∧ relTypeAtMostOnce ex67 = true := by decide +kernel

/-- 9.3.2 "Recursive extensions leading to an infinite loop MUST NOT be defined": the chain
66 → 54 → 53 is cycle free; a model extending itself is not. -/
example : extendsCycleFree exResolver 10 [] ex66 = true ∧
    extendsCycleFree (fun u => if u == "self" then some (o [("links", a [o [("rel", s "tm:extends"), ("href", s "self")]])]) else none) 10 []
      (o [("links", a [o [("rel", s "tm:extends"), ("href", s "self")]])]) = false := by decide +kernel

/-- 9.3.3 Examples 59-61: the submodel links with instance names; the parts have no name
collision, and composing them gives the affordance names of the self-contained TD of Example 61. -/
example : submodels ex59a = [("./Ventilation.tm.jsonld", some "ventilation"), ("./LED.tm.jsonld", some "led")] ∧
    noNameCollision [ex59a, ex59b, ex59c] = true ∧
    affNames (composeSingle ex59a [ex59b, ex59c]) = affNames ex61 := by decide +kernel

/-- Example 61 and the TDs of Example 60 (top level and LED) pass Minimal Validation. -/
example : minimalValid P0 ex61 = true ∧ minimalValid P0 ex60a = true ∧ minimalValid P0 ex60c = true := by
  decide +kernel

/-- Example 60, Ventilation TD: the object has two `security` members (Observation 17). -/
theorem ex60b_duplicate_member : noDuplicateMembers ex60b = false ∧ noDuplicateMembers ex60a = true := by
  decide +kernel

/-- 9.3.4 Example 62: `tm:optional` is a top-level array of pointers to whole affordances; the
derivation may drop the optional Event or keep it. -/
example : tmOptionalOk ex62 = true ∧
    ((tmToPartialTd exResolver 200 (fun _ => none) (fun _ => false) ex62).map (fun r => (affNames r, r.has "tm:optional", r.has "@type")))
      = some (["properties/status", "actions/toggle"], false, false) ∧
    ((tmToPartialTd exResolver 200 (fun _ => none) (fun _ => true) ex62).map affNames)
      = some ["properties/status", "actions/toggle", "events/overheating"] := by decide +kernel

/-- A pointer to a single member of an affordance is not "an entire interaction affordance Map
definition". -/
example : tmOptionalOk (ex62.set "tm:optional" (a [s "/events/overheating/data"])) = false := by decide +kernel

/-- Example 63 is said to make the overheating Event mandatory by extending Example 62 and
importing the Event with tm:ref; under the inheritance of 9.3.2 the inherited `tm:optional` still
lists it (Observation 18). -/
theorem ex63_optional_inherited :
    ((resolveDoc exResolver 200 ex63).map tmOptionalPointers) = some ["/events/overheating"] := by
  decide +kernel

/-- 9.3.5 Example 64: placeholders are well formed, typed as strings in the TM (9.1 validity needs
the placeholder exemption for `maximum`, `observable` and `version`). -/
example : placeholderUseOk ex64tm = true ∧ tmTypeValid P0 ex64tm = true ∧
    jsonInstance { P0.inst with ignoreMandatory := true } tdModel ex64tm "Thing" = false ∧
    placeholderIds "Thermostate No. {{THERMOSTATE_NUMBER}}" = ["THERMOSTATE_NUMBER"] := by decide +kernel

/-- Example 64: deriving the TD from the TM with the placeholder map gives the third tab, except
that the tab sets `"@type": "Thing"` where step 3 of 9.4 only removes `tm:ThingModel`
(Observation 19); `-20` and `-20.0` are the same JSON number. -/
theorem ex64_derivation :
    let m : String → Option Json := fun k => (ex64map.members.find? (·.1 == k)).map (·.2)
    ((tmToPartialTd exResolver 200 m (fun _ => true) ex64tm).map (fun r => Json.beq r (ex64td.erase "@type"))) = some true ∧
    ((tmToPartialTd exResolver 200 m (fun _ => true) ex64tm).map (fun r => r.has "@type")) = some false ∧
    ex64td.strAt? "@type" = some "Thing" ∧ noPlaceholders ex64td = true := by
  decide +kernel

/-- 9.3.5 regular expression `{{2}[ -~]+}{2}`: the identifier is read up to the first `}}` (a
greedy reading of the pattern would take `A}} and {{B` as one identifier, Observation 20). -/
example : placeholderIds "{{A}} and {{B}}" = ["A", "B"] ∧ placeholdersWellFormed "{{}}" = false := by decide +kernel

/-- Example 65: the TD links to its TM once with `rel` type (9.4 MUST). -/
example : relTypeAtMostOnce ex65td = true ∧ hasPlaceholder ((ex65tm.strAt? "id").getD "") = true := by decide +kernel

/-- Two `type` links violate 9.4. -/
example : relTypeAtMostOnce (ex65td.set "links" (a [o [("rel", s "type"), ("href", s "a")], o [("rel", s "type"), ("href", s "b")]])) = false := by
  decide +kernel

/-! ## Appendix A (Examples 68-70) -/

/-- Remove every member named `k` at any depth. -/
def eraseDeep (k : String) : Json → Json
  | .obj kvs => .obj (eraseDeepO k kvs)
  | .arr xs => .arr (eraseDeepL k xs)
  | j => j
where
  eraseDeepO (k : String) : List (String × Json) → List (String × Json)
    | [] => []
    | (k', v) :: rest => if k' == k then eraseDeepO k rest else (k', eraseDeep k v) :: eraseDeepO k rest
  eraseDeepL (k : String) : List Json → List Json
    | [] => []
    | x :: xs => eraseDeep k x :: eraseDeepL k xs

/-- `op` values written as a single string become one-element arrays ("string or Array of
string"), so that the two spellings compare equal. -/
def normalizeOps : Json → Json
  | .obj kvs => .obj (normO kvs)
  | .arr xs => .arr (normL xs)
  | j => j
where
  normO : List (String × Json) → List (String × Json)
    | [] => []
    | (k, .str v) :: rest => (if k == "op" then (k, .arr [.str v]) else (k, .str v)) :: normO rest
    | (k, v) :: rest => (k, normalizeOps v) :: normO rest
  normL : List Json → List Json
    | [] => []
    | x :: xs => normalizeOps x :: normL xs

/-- 6.2 equality of two tabs: equal after assigning all Default Values, up to the spelling of `op`. -/
def sameTD (x y : Json) : Bool := Json.beq (normalizeOps (fillDefaults x)) (normalizeOps (fillDefaults y))

/-- Examples 68-70 pass Minimal Validation (both tabs). -/
example : minimalValid P0 ex68a = true ∧ minimalValid P0 ex68b = true ∧ minimalValid P0 ex69a = true ∧
    minimalValid P0 ex69b = true ∧ minimalValid P0 ex70a = true ∧ minimalValid P0 ex70b = true := by
  decide +kernel

/-- Example 69: the two tabs denote the same TD (6.2). -/
example : sameTD ex69a ex69b = true := by decide +kernel

/-- Example 68: the "with Default Values" tab adds CoAP method names to the Property and Action
forms and drops the one of the Event form; apart from `cov:methodName` the tabs denote the same TD
(Observation 21). -/
theorem ex68_tabs :
    sameTD ex68a ex68b = false ∧ sameTD (eraseDeep "cov:methodName" ex68a) (eraseDeep "cov:methodName" ex68b) = true := by
  decide +kernel

/-- Example 70: the Webhook subscription returns `subscriptionID` as a string, the cancellation
expects an integer (Observation 22). -/
example : ((((firstIn ex70a "events").get? "subscription").map (fun sc => (firstIn sc "properties"))).map (fun _ => 0)) = some 0 ∧
    (((firstIn ex70a "events").get? "subscription").bind (fun sc => ((sc.mapAt "properties").find? (·.1 == "subscriptionID")).bind (·.2.strAt? "type"))) = some "string" ∧
    (((firstIn ex70a "events").get? "cancellation").bind (fun sc => ((sc.mapAt "properties").find? (·.1 == "subscriptionID")).bind (·.2.strAt? "type"))) = some "integer" := by
  decide +kernel

/-! ## Observations on the normative text -/

/-- Observation 1: Table 17 makes both `oneOf` and `allOf` mandatory, while 5.3.3.4 says "Exactly
one of either oneOf or allOf vocabulary terms MUST be included": the combo of Example 16 satisfies
the prose but is not an instance of SecurityScheme under the table, and with both members added
it is an instance but violates the prose.  So no combo definition meets both. -/
theorem combo_table_vs_prose :
    let combo := ((secDefs ex16).find? (·.1 == "combo_sc")).map (·.2) |>.getD .null
    let both := combo.set "oneOf" (a [s "proxy_sc", s "bearer_sc"])
    jsonInstance P0.inst tdModel combo "SecurityScheme" = false ∧ comboOk ex16 = true ∧
    jsonInstance P0.inst tdModel both "SecurityScheme" = true ∧
    comboOk (ex16.set "securityDefinitions" (.obj ((secDefs ex16).map (fun p => if p.1 == "combo_sc" then (p.1, both) else p)))) = false := by
  decide +kernel

/-- Observation 1, consequence: under the literal tables Example 18 and Example 21 (combos) fail
Minimal Validation for this reason alone. -/
example : jsonInstance P0.inst tdModel (o [("scheme", s "combo"), ("allOf", a [s "x", s "y"])]) "SecurityScheme" = false := by
  decide +kernel

/-- Observation 2: Table 31 gives two different `op` Default Values for a Property whose readOnly
and writeOnly are both true. -/
theorem propertyOpDefault_both :
    (propertyOpDefaults true true).length = 2 ∧ (propertyOpDefaults false false).length = 1 ∧
    (propertyOpDefaults true false).length = 1 ∧ (propertyOpDefaults false true).length = 1 := by decide

/-- Observation 4: Table 10 marks DataSchema `readOnly` / `writeOnly` "with default", while Table
31 lists their Default Values only for PropertyAffordance ("In other contexts, such as DataSchema
definitions, the vocabulary term is optional"): the "with default" rows without a Table 31 entry. -/
theorem withDefault_rows_vs_table31 :
    (withDefaultRows tdModel).filter (fun p => !defaultTable.contains p) =
      [("DataSchema", "readOnly"), ("DataSchema", "writeOnly")] := by decide +kernel

/-- Observation 4, other direction: Table 31 entries whose Class table has no such "with default"
row (the PropertyAffordance rows inherited from DataSchema). -/
example : defaultTable.filter (fun p => !(withDefaultRows tdModel).contains p) =
    [("PropertyAffordance", "readOnly"), ("PropertyAffordance", "writeOnly")] := by decide +kernel

/-- Observation 7: under the literal Instance Relation of 5.2 (no requirement that a Class instance
be a set of name-value pairs) a bare Term is an instance of every Class without mandatory terms,
e.g. DataSchema. -/
theorem term_is_dataschema_literally :
    isInstance { P0.inst with requireObject := false } tdModel (.term (.str "foo")) "DataSchema" = true ∧
    isInstance P0.inst tdModel (.term (.str "foo")) "DataSchema" = false := by decide +kernel

/-- Observation 7 (cont.): the empty Object is both an Array and a Map in 5.2. -/
example : (Obj.pairs []).isArray = true ∧ (Obj.pairs []).isMap P0.isVocab true = true := by decide

/-- 6.1 round trip: the 6.1 serialisation of the Object read from Example 1 is Example 1. -/
example : Json.beq (serialize (deserialize ex1)) ex1 = true ∧ Json.beq (serialize (deserialize ex70b)) ex70b = true := by
  decide +kernel

/-- Table 26's op Type column lists the same operation types as Table 27. -/
example : formOpTypeColumn.all opTypes.contains = true ∧ opTypes.all formOpTypeColumn.contains = true ∧
    opTypes.length = 18 := by decide

/-- Appendix D: "the term ObjectSchema is a Class and more precisely, a sub-class of DataSchema". -/
example : (objectSchemaClass.supers.contains "DataSchema") = true := by decide

/-- Examples 29 and 30 give the link type as " application/td+json" with a leading space, which is
not the media type of 6.4 (Observation 11). -/
example : ((ex29.arrAt "links").map (·.strAt? "type")) = [some " application/td+json", some " application/td+json"] ∧
    (" application/td+json" == tdMediaType) = false := by decide +kernel

end Owl2Verify.SemWeb.Full.WotTd
