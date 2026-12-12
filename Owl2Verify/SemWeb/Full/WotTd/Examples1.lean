import Owl2Verify.SemWeb.Full.WotTd.ExampleData2
import Owl2Verify.SemWeb.Full.WotTd.Behaviour
import Owl2Verify.SemWeb.Full.WotTd.ThingModel
/-!
  Owl2Verify.SemWeb.Full.WotTd.Examples1

  Checks of the translation against the examples of Sections 1, 5 and 6 of WoT Thing Description
  1.1.  Expected values are taken from the text around each example (for instance "Example 1
  shows a TD instance", "which is exactly equivalent to the one above").  The parameters of the
  translation (URI syntax, RFC 3339, BCP 47) are instantiated by simple stand-ins `P0`, adequate
  for the strings of the examples only.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- Stand-in for BCP 47 on the examples: a letter followed by letters, digits and hyphens. -/
def langTagStandIn (t : String) : Bool :=
  match t.toList with
  | c :: cs => c.isAlpha && cs.all (fun d => d.isAlphanum || d == '-')
  | [] => false

/-- Stand-in parameters for the examples: a URI is a non-empty string without spaces; a
date-time contains `T`; language tags as `langTagStandIn`. -/
def P0 : Params where
  isUri := fun u => !u.isEmpty && !u.toList.contains ' '
  isDateTime := fun d => d.toList.contains 'T'
  isLangTag := langTagStandIn

/-- The first member value of the Map `k` (the first affordance of a kind). -/
def firstIn (td : Json) (k : String) : Json := ((td.mapAt k).head?.map (·.2)).getD .null

/-! ## 1.1 Examples 1 and 2 -/

/-- Example 1 "shows a TD instance": it passes Minimal Validation. -/
theorem ex1_minimalValid : minimalValid P0 ex1 = true := by decide +kernel

/-- Example 2 (TD Context Extension for semantic annotations) passes Minimal Validation. -/
theorem ex2_minimalValid : minimalValid P0 ex2 = true := by decide +kernel

/-- Example 1 without `title` is not an instance of Thing (Table 3: title mandatory). -/
example : jsonInstance P0.inst tdModel (ex1.erase "title") "Thing" = false := by decide +kernel

/-- Example 1 without `security` violates 6.3.4. -/
example : minimalValid P0 (ex1.erase "security") = false := by decide +kernel

/-- Without the default relaxation of 5.2 (every "with default" term required), Example 1 is not
an instance: the relaxation is needed. -/
example : jsonInstance { P0.inst with relaxed := false } tdModel ex1 "Thing" = false := by decide +kernel

/-- 1.1 "this Property is accessible via ... HTTP protocol with a GET method ... The use of the GET
method is not stated explicitly, but is one of the default assumptions" and "POST is again a
default assumption for invoking Actions". -/
example :
    (((expandHttpForms ex1).mapAt "properties").head?.map (fun p => (p.2.arrAt "forms").map (fun f => f.strAt? "htv:methodName")))
      = some [some "GET", some "PUT"] := by decide +kernel

/-- The action form of Example 1 gets POST. -/
example :
    (((expandHttpForms ex1).mapAt "actions").head?.map (fun p => (p.2.arrAt "forms").map (fun f => f.strAt? "htv:methodName")))
      = some [some "POST"] := by decide +kernel

/-! ## 6.2 Example 4: omitting Default Values -/

/-- Example 4: the two tabs describe the same TD only up to the Event part.  Assigning the
defaults of Table 31 to the first tab gives the second tab's `in`, Property and Action members ... -/
example : Json.beq ((fillDefaults ex4a).get? "securityDefinitions" |>.getD .null)
    (ex4b.get? "securityDefinitions" |>.getD .null) = true := by decide +kernel

/-- ... and the same Property and Action affordances, -/
example : Json.beq ((fillDefaults ex4a).get? "properties" |>.getD .null)
    (ex4b.get? "properties" |>.getD .null) = true := by decide +kernel

/-- (Actions.) -/
example : Json.beq ((fillDefaults ex4a).get? "actions" |>.getD .null)
    (ex4b.get? "actions" |>.getD .null) = true := by decide +kernel

/-- ... but not the same Event: Table 31 gives the Event form the `op` value
`["subscribeevent", "unsubscribeevent"]` where the second tab shows `"subscribeevent"`, and Table
31 gives no Default Value for `readOnly` / `writeOnly` in the Event's `data` schema ("applies only
to the PropertyAffordance level") where the second tab adds them (Observation 3). -/
theorem ex4_event_tabs_differ :
    Json.beq ((fillDefaults ex4a).get? "events" |>.getD .null) (ex4b.get? "events" |>.getD .null) = false := by
  decide +kernel

/-- The filled Event form of Example 4 has the Table 31 operation list. -/
example : ((((fillDefaults ex4a).mapAt "events").head?.map (fun p => (p.2.arrAt "forms").map formOps)))
    = some [["subscribeevent", "unsubscribeevent"]] := by decide +kernel

/-! ## 6.3.2 Human-readable metadata (Examples 7-10) -/

/-- Example 7 sets the default language `en`. -/
example : ctxLanguage ex7 = some "en" ∧ ctxLanguageOk P0 ex7 = true := by decide +kernel

/-- Example 8 uses `@direction` "rtl", one of the allowed values. -/
example : ctxDirectionOk ex8 = true ∧ ctxLanguage ex8 = some "ar-EG" := by decide +kernel

/-- Example 9: MultiLanguage maps with language-tag names and string values, all with the same
set of languages (6.3.2 SHOULD). -/
example : multiLanguageOk P0 ex9 = true ∧ multiLanguageSameSet ex9 = true := by decide +kernel

/-- Example 10: each title / description has its titles / descriptions counterpart. -/
example : titleTitlesCorrespond ex10 = true ∧ multiLanguageSameSet ex10 = true := by decide +kernel

/-- Example 9 drops `title` from the properties but keeps `titles`; with `title` added only at one
property level and no `titles` there, the 6.3.2 recommendation fails. -/
example : titleTitlesCorrespond
    (ex10.set "properties" (.obj [("on", .obj [("title", .str "An/Aus")])])) = false := by decide +kernel

/-- Table 3 read literally ("titles ... Map of MultiLanguage": a Map whose values are MultiLanguage
Maps) rejects the `titles` of Example 9, which the corrected reading accepts (Observation 5). -/
theorem ex9_titles_literal_type :
    instOf P0.inst tdModelLiteral 20 ((ex9.get? "titles").getD .null).toObj (mlType true) = false ∧
    instOf P0.inst tdModel 20 ((ex9.get? "titles").getD .null).toObj (mlType false) = true := by
  decide +kernel

/-! ## 6.3.3 Example 11, 6.3.4 security (Examples 12-21) -/

/-- Example 11: a VersionInfo instance with a semantic-versioning `instance`. -/
example : jsonInstance P0.inst tdModel (ex11.get? "version" |>.getD .null) "VersionInfo" = true ∧
    versionSemverOk ex11 = true := by decide +kernel

/-- Example 13 "The minimal security configuration": nosec activated at the Thing level. -/
example : securityActivated ex13 = true ∧ schemesDefined P0 ex13 = true := by decide +kernel

/-- Example 14: the Event form overrides the Thing-level security with nosec. -/
example : ((affordances ex14).map (fun a => (a.2.2.arrAt "forms").map (effectiveSecurity ex14)))
    = [[["basic_sc"]], [["basic_sc"]], [["nosec_sc"]]] := by decide +kernel

/-- Example 15 uses the deprecated security array; Example 16 the combo (6.3.4.1 SHOULD). -/
example : noDeprecatedSecurityArray ex15 = false ∧ noDeprecatedSecurityArray ex16 = true ∧
    comboOk ex16 = true := by decide +kernel

/-- 6.3.4.1 "In the following example, which is exactly equivalent to the one above": for every
Consumer, Example 16's `combo_sc` is satisfied exactly when both schemes of Example 15's security
array are. -/
theorem ex15_ex16_equivalent (atomic : String → Bool) :
    securitySatisfied ex16 atomic (ex16.strsAt "security") =
      securitySatisfied ex15 atomic (ex15.strsAt "security") := by
  cases h1 : atomic "proxy_sc" <;> cases h2 : atomic "bearer_sc" <;>
    simp [securitySatisfied, satisfied, secFuel, secDefs, ex15, ex16, Json.strsAt, Json.get?,
      Json.mapAt, Json.strOrArr, Json.strAt?, Json.getStr?, o, s, a, h1, h2]

/-- 6.3.4.3 / 5.3.3.4 "The oneOf combination is equivalent to using different security schemes on
forms that are otherwise identical": the status Property of Example 17 (three forms) is accessible
exactly when the `oneOf` combo of Example 18 is satisfied. -/
theorem ex17_ex18_equivalent (atomic : String → Bool) :
    securitySatisfied ex18 atomic (ex18.strsAt "security") =
      affordanceAccessible ex17 atomic ((ex17.mapAt "properties").head?.map (·.2) |>.getD .null) := by
  cases h1 : atomic "basic_sc" <;> cases h2 : atomic "digest_sc" <;> cases h3 : atomic "bearer_sc" <;>
    simp [securitySatisfied, satisfied, secFuel, secDefs, affordanceAccessible, formAccessible,
      effectiveSecurity, ex17, ex18, Json.strsAt, Json.get?, Json.mapAt, Json.arrAt, Json.has,
      Json.strOrArr, Json.strAt?, Json.getStr?, o, s, a, h1, h2, h3]

/-- Example 19: an OAuth2 client flow with `token` and without `authorization` (5.3.3.10), and
form scopes chosen from the active scheme's scopes. -/
example : oauth2FlowsOk ex19 = true ∧ formScopesOk ex19 = true := by decide +kernel

/-- A code flow without `authorization` violates 5.3.3.10. -/
example : oauth2FlowsOk (ex19.set "securityDefinitions"
    (.obj [("oauth2_sc", .obj [("scheme", .str "oauth2"), ("flow", .str "code"), ("token", .str "https://example.com/token")])])) = false := by
  decide +kernel

/-- Examples 20 and 21: the `uri` security names occur in the URI Templates of the forms where
the schemes are active (5.3.3.1 MUST), and are distinct from other URI variables. -/
example : uriSchemeTemplatesOk ex20 = true ∧ uriSchemeTemplatesOk ex21 = true ∧
    securityUriVarsDistinct ex21 = true := by decide +kernel

/-- If the template of Example 21 omitted `{secKey}`, 5.3.3.1 would be violated. -/
example : uriSchemeTemplatesOk (ex21.set "properties"
    (.obj [("status", .obj [("forms", .arr [.obj [("href", .str "https://example.com/{secClientID}/status")]])])])) = false := by
  decide +kernel

/-- 6.3.9.1 read literally (template variables collected in `uriVariables` only) rejects Examples
20 and 21, whose variables are declared by `uri` security schemes (Observation 9). -/
theorem ex20_templateVars_literal :
    templateVarsDeclared false ex20 = false ∧ templateVarsDeclared true ex20 = true ∧
    templateVarsDeclared false ex21 = false ∧ templateVarsDeclared true ex21 = true := by
  decide +kernel

/-- Examples 22 / 23 ("API Key in Body"): the body locator `/auth/key` parses as a JSON Pointer;
in Example 22's color schema the element exists, is required and a string (5.3.3.1). -/
example : bodyNamesOk ex22 = true ∧
    bodyLocOk ["auth", "key"] (firstIn ex22 "properties") = true := by
  decide +kernel

/-- Example 23 relies on insertion: the color schema lacks the element, and inserting it at
`/auth/key` gives exactly Example 22's color schema (members of Example 22 other than data schema
terms aside). -/
theorem ex23_insertion_gives_ex22 :
    bodyLocOk ["auth", "key"] (firstIn ex23 "properties") = false ∧
    Json.beq (insertBody ["auth", "key"] (firstIn ex23 "properties"))
      (firstIn ex22 "properties") = true := by
  decide +kernel

/-- Examples 22 and 23 write the action map as `"action"`, which is not a Thing-level term (Table 3
has `actions`): the actions are invisible to a TD Processor (Observation 8). -/
example : ex22.has "action" = true ∧ ex22.has "actions" = false ∧ (affordances ex22).length = 1 := by
  decide +kernel

/-! ## 6.3.5-6.3.10 affordances, links, forms -/

/-- Example 24: the status Property's schema accepts a value with the required members, and
(8.2) additional members. -/
example :
    let sch := ((ex24.mapAt "properties").find? (·.1 == "status")).map (·.2) |>.getD .null
    valid {} sch (.obj [("brightness", n 505 1), ("rgb", a [n 1 0, n 2 0, n 3 0])]) = true ∧
    valid {} sch (.obj [("brightness", n 505 1), ("rgb", a [n 1 0, n 2 0, n 3 0]), ("extra", b true)]) = true ∧
    valid {} sch (.obj [("brightness", n 505 1)]) = false ∧
    valid {} sch (.obj [("brightness", n 1005 1), ("rgb", a [n 1 0, n 2 0, n 3 0])]) = false ∧
    valid {} sch (.obj [("brightness", n 5 0), ("rgb", a [n 1 0, n 2 0])]) = false := by
  decide +kernel

/-- Example 25: the fade action's input requires `to` and `duration`; `from` / `to` are integers
in 0..100. -/
example :
    let inp := (firstIn ex25 "actions").get? "input" |>.getD .null
    valid {} inp (.obj [("to", n 50 0), ("duration", n 15 1)]) = true ∧
    valid {} inp (.obj [("to", n 505 1), ("duration", n 15 1)]) = false ∧
    valid {} inp (.obj [("from", n 0 0), ("to", n 101 0), ("duration", n 1 0)]) = false ∧
    valid {} inp (.obj [("duration", n 1 0)]) = false := by
  decide +kernel

/-- Examples 27-30: Link instances (Table 24); Example 28's hreflang is a language tag. -/
example : (ex27.arrAt "links").all (fun l => jsonInstance P0.inst tdModel l "Link") = true ∧
    hreflangOk P0 ex28 = true ∧ relCount ex29 "item" = 2 ∧ relCount ex30 "collection" = 1 := by
  decide +kernel

/-- Example 31: a writeproperty form with a CoAP-style URI and a protocol-specific term. -/
example : (ex31.arrAt "forms").all (fun f => jsonInstance P0.inst tdModel f "Form") = true := by
  decide +kernel

/-- Examples 32-34: the template variables are declared in the affordance's `uriVariables`. -/
example : templateVarsDeclared false ex32 = true ∧ templateVarsDeclared false ex33 = true ∧
    templateVarsDeclared false ex34 = true ∧ uriVariablesOk ex34 = true := by decide +kernel

/-- Example 33: "a valid request to get the forecast of Bogota, Colombia would be an HTTP GET
request to http://example.org/weather/bogota". -/
example : expandTemplate id (fun v => if v == "city" then some "bogota" else none)
    "http://example.org/weather/{city}" = "http://example.org/weather/bogota" := by decide +kernel

/-- Example 34: "An HTTP GET request to http://example.org/weather/bogota/?unit=Celsius" (with the
value `celsius_value` of the declared enumeration). -/
example : expandTemplate id (fun v => if v == "city" then some "bogota" else if v == "unit" then some "celsius_value" else none)
    "http://example.org/weather/{city}/{?unit}" = "http://example.org/weather/bogota/?unit=celsius_value" := by
  decide +kernel

/-- Example 32 declares `long` while the motivating URI of 6.3.9.1 uses `lon` (Observation 10). -/
example : templateVars "http://example.org/weather/{?lat,long}" = ["lat", "long"] := by decide +kernel

/-- Example 34's `uriVariables` Map has the name `unit`, a DataSchema Vocabulary Term: under the
literal Map definition of 5.2 ("Terms (that do not belong to any Vocabulary)") it is not a Map
(Observation 6). -/
theorem ex34_unit_not_strict_map :
    let uv := (firstIn ex34 "properties").get? "uriVariables" |>.getD .null
    uv.toObj.isMap P0.isVocab true = false ∧ uv.toObj.isMap P0.isVocab false = true := by
  decide +kernel

/-- Example 35: the media type part of `text/plain; charset=utf-8` is not one of Table 9's. -/
example : contentTypeUsesSchema "text/plain; charset=utf-8" = false ∧
    contentTypeUsesSchema "application/json" = true := by decide +kernel

/-- Example 36: the response member is an ExpectedResponse; the response content type is
image/jpeg while the form's is application/json (5.3.4.2.2). -/
example :
    let f := ((firstIn ex36 "actions").arrAt "forms").head?.getD .null
    responsesOk ex36 = true ∧ responseContentType f = "image/jpeg" ∧ formContentType f = "application/json" ∧
    contentTypeCase true true f = "2A" := by decide +kernel

/-- Example 37: the additional response names a schemaDefinitions entry (5.3.4.4), and its
content type equals the form's (Appendix C case 2B). -/
example :
    let f := ((firstIn ex37 "actions").arrAt "forms").head?.getD .null
    additionalSchemasDefined ex37 = true ∧ additionalContentTypes f = ["application/json"] ∧
    contentTypeCase false true f = "2B" ∧ outputContentType f true = "application/json" := by
  decide +kernel

/-- Example 38: contentMediaType and contentEncoding are StringSchema terms. -/
example : jsonInstance P0.inst tdModel (firstIn ex38 "properties") "PropertyAffordance" = true := by
  decide +kernel

/-- Example 39: top-level forms with meta operations; the combined schema of the property
meta-interactions has the three properties. -/
example : thingFormsOk ex39 = true ∧ ((metaPropertySchema ex39).mapAt "properties").map (·.1) = ["on", "brightness", "timer"] := by
  decide +kernel

/-- A Thing-level form with an affordance-level operation violates 5.3.1.1. -/
example : thingFormsOk (ex39.set "forms" (.arr [.obj [("op", .str "readproperty"), ("href", .str "x")]])) = false := by
  decide +kernel

/-- Example 40: Thing-level uriVariables used by the meta forms; readmultipleproperties request. -/
example : thingFormsOk ex40 = true ∧ templateVarsDeclared false ex40 = true ∧
    Json.beq (readMultipleRequest ["humidity", "temperature"]) (a [s "humidity", s "temperature"]) = true := by
  decide +kernel

/-- Example 41: the brightness value 100.0 is allowed (inclusive maximum), 100.5 is not. -/
example :
    valid {} ex41 (.obj [("brightness", n 1000 1)]) = true ∧ valid {} ex41 (.obj [("brightness", n 1005 1)]) = false ∧
    valid {} ex41 (.obj [("status", s "on_value")]) = true ∧ valid {} ex41 (.obj [("status", s "dim")]) = false := by
  decide +kernel

/-- Example 42: "When the status Property is read, the status data is returned using a
latestStatus member ... To update the status Property, the new value must be provided through a
newStatusValue member" -- the Table 28 views. -/
theorem ex42_views :
    let st := (firstIn ex42 "properties")
    ((opDataSchemas st "readproperty").2.map (fun v => (v.mapAt "properties").map (·.1))) = some ["latestStatus"] ∧
    ((opDataSchemas st "writeproperty").1.map (fun v => (v.mapAt "properties").map (·.1))) = some ["newStatusValue"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.WotTd
