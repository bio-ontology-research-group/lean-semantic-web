import Owl2Verify.SemWeb.Full.WotTd.Constraints
/-!
  Owl2Verify.SemWeb.Full.WotTd.Defaults

  WoT Thing Description 1.1, Default Values: Table 31 (5.4) as a function, the TD Processor step
  that assigns every Default Value (5.4 "MUST follow", 6.2 "interprets these omitted members
  identically"), the response content types of 5.3.4.2.2, the HTTP Protocol Binding defaults of
  Table 32 and the expansion of multi-`op` forms (8.3.1), and the content-type cases of
  Appendix C (non-normative).
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- The context a Form Default Value depends on (Table 31, `Form` `op` rows): the kind of the
enclosing Interaction Affordance (`none`: Thing level) and its `readOnly` / `writeOnly`. -/
structure FormCtx where
  kind : Option AffKind
  readOnly : Bool := false
  writeOnly : Bool := false

/-- Table 31, the three `Form` / `op` rows for a PropertyAffordance, as the list of values the
table yields: "Array of string with the elements readproperty and writeproperty when readOnly and
writeOnly are set to false or Array of string with the element readproperty when readOnly is set
to true or Array of string with the element writeproperty when writeOnly is set to true".  When
both are true two rows apply (see `propertyOpDefault_both`). -/
def propertyOpDefaults (ro wo : Bool) : List Json :=
  (if !ro && !wo then [.arr [.str "readproperty", .str "writeproperty"]] else []) ++
  (if ro then [.arr [.str "readproperty"]] else []) ++
  (if wo then [.arr [.str "writeproperty"]] else [])

/-- Table 31 `Form` / `op` for each context (`none` when no Default Value is defined, i.e. at the
Thing level; for a property with both flags true the first applicable row is taken). -/
def formOpDefault (c : FormCtx) : Option Json :=
  match c.kind with
  | some .property => (propertyOpDefaults c.readOnly c.writeOnly).head?
  | some .action => some (.str "invokeaction")
  | some .event => some (.arr [.str "subscribeevent", .str "unsubscribeevent"])
  | none => none

/-- Table 31 as the global function of 5.2 ("takes a Class name and another Vocabulary Term as
input and returns an Object"), with the Form context and the enclosing Form's content type as
extra arguments where the table needs them. -/
def defaultValue (cls term : String) (c : FormCtx := ⟨none, false, false⟩)
    (formContentType : String := "application/json") : Option Json :=
  match cls, term with
  | "PropertyAffordance", "readOnly" => some (.bool false)
  | "PropertyAffordance", "writeOnly" => some (.bool false)
  | "PropertyAffordance", "observable" => some (.bool false)
  | "ActionAffordance", "safe" => some (.bool false)
  | "ActionAffordance", "idempotent" => some (.bool false)
  | "AdditionalExpectedResponse", "success" => some (.bool false)
  | "AdditionalExpectedResponse", "contentType" => some (.str formContentType)
  | "Form", "contentType" => some (.str "application/json")
  | "Form", "op" => formOpDefault c
  | "BasicSecurityScheme", "in" => some (.str "header")
  | "DigestSecurityScheme", "in" => some (.str "header")
  | "DigestSecurityScheme", "qop" => some (.str "auth")
  | "APIKeySecurityScheme", "in" => some (.str "query")
  | "BearerSecurityScheme", "in" => some (.str "header")
  | "BearerSecurityScheme", "alg" => some (.str "ES256")
  | "BearerSecurityScheme", "format" => some (.str "jwt")
  | _, _ => none

/-- Assign the Default Value of `term` in Class `cls` if the member is absent. -/
def fillOne (cls term : String) (c : FormCtx := ⟨none, false, false⟩) (fct : String := "application/json")
    (j : Json) : Json :=
  match defaultValue cls term c fct with
  | some v => j.setIfAbsent term v
  | none => j

/-- 5.4 for an AdditionalExpectedResponse inside a form with content type `fct`. -/
def fillAdditional (fct : String) (r : Json) : Json :=
  fillOne "AdditionalExpectedResponse" "contentType" ⟨none, false, false⟩ fct
    (fillOne "AdditionalExpectedResponse" "success" ⟨none, false, false⟩ fct r)

/-- 5.4 for a Form in context `c`. -/
def fillForm (c : FormCtx) (f : Json) : Json :=
  let f1 := fillOne "Form" "op" c "application/json" (fillOne "Form" "contentType" c "application/json" f)
  let fct := (f1.strAt? "contentType").getD "application/json"
  match f1.get? "additionalResponses" with
  | some (.arr rs) => f1.set "additionalResponses" (.arr (rs.map (fillAdditional fct)))
  | _ => f1

/-- 5.4 for a security scheme: the rows of its subclass, selected by `scheme`. -/
def fillScheme (sc : Json) : Json :=
  match sc.strAt? "scheme" with
  | some "basic" => fillOne "BasicSecurityScheme" "in" ⟨none, false, false⟩ "" sc
  | some "digest" => fillOne "DigestSecurityScheme" "qop" ⟨none, false, false⟩ ""
      (fillOne "DigestSecurityScheme" "in" ⟨none, false, false⟩ "" sc)
  | some "apikey" => fillOne "APIKeySecurityScheme" "in" ⟨none, false, false⟩ "" sc
  | some "bearer" =>
    ["in", "alg", "format"].foldl (fun acc t => fillOne "BearerSecurityScheme" t ⟨none, false, false⟩ "" acc) sc
  | _ => sc

/-- The forms member of an object, with `g` applied to each form. -/
def mapForms (g : Json → Json) (o : Json) : Json :=
  match o.get? "forms" with
  | some (.arr fs) => o.set "forms" (.arr (fs.map g))
  | _ => o

/-- 5.4 for an Interaction Affordance of the given kind (affordance terms first, so that the `op`
default sees the resulting readOnly / writeOnly). -/
def fillAffordance (k : AffKind) (a : Json) : Json :=
  match k with
  | .property =>
    let a1 := ["readOnly", "writeOnly", "observable"].foldl
      (fun acc t => fillOne "PropertyAffordance" t ⟨none, false, false⟩ "" acc) a
    let ro := (a1.get? "readOnly").bind Json.getBool? |>.getD false
    let wo := (a1.get? "writeOnly").bind Json.getBool? |>.getD false
    mapForms (fillForm ⟨some .property, ro, wo⟩) a1
  | .action =>
    let a1 := ["safe", "idempotent"].foldl
      (fun acc t => fillOne "ActionAffordance" t ⟨none, false, false⟩ "" acc) a
    mapForms (fillForm ⟨some .action, false, false⟩) a1
  | .event => mapForms (fillForm ⟨some .event, false, false⟩) a

/-- Apply `g` to every value of the Map member `k`. -/
def mapMap (k : String) (g : Json → Json) (o : Json) : Json :=
  match o.get? k with
  | some (.obj kvs) => o.set k (.obj (kvs.map (fun p => (p.1, g p.2))))
  | _ => o

/-- 5.4 "When assignments in a TD are missing, a TD Processor MUST follow the Default Value
assignments expressed in the table of Default Value Definitions"; 3 "a TD Processor can compute
... Thing Descriptions in which all possible Default Values are assigned". -/
def fillDefaults (td : Json) : Json :=
  let td1 := mapMap "securityDefinitions" fillScheme td
  let td2 := mapMap "properties" (fillAffordance .property) td1
  let td3 := mapMap "actions" (fillAffordance .action) td2
  let td4 := mapMap "events" (fillAffordance .event) td3
  mapForms (fillForm ⟨none, false, false⟩) td4

/-- 6.2 "a TD Processor interprets these omitted members identically as if they were explicitly
present with a given Default Value": two serialisations denote the same TD when they agree after
all Default Values are assigned. -/
def sameUpToDefaults (a b : Json) : Bool := Json.beq (fillDefaults a) (fillDefaults b)

/-! ## 5.3.4.2.2 Response-related Terms Usage -/

/-- The content type of a form (Default Value `application/json`). -/
def formContentType (f : Json) : String := (f.strAt? "contentType").getD "application/json"

/-- 5.3.4.2.2 "If no response name-value pair is provided, it MUST be assumed that the content type
of the response is equal to the content type assigned to the Form instance." -/
def responseContentType (f : Json) : String :=
  match f.get? "response" with
  | some r => (r.strAt? "contentType").getD (formContentType f)
  | none => formContentType f

/-- Table 31: an additional response's content type defaults to the form's. -/
def additionalContentTypes (f : Json) : List String :=
  (f.arrAt "additionalResponses").map (fun r => (r.strAt? "contentType").getD (formContentType f))

/-! ## 8.3.1 Protocol Binding based on HTTP -/

/-- 8.3.1 the HTTP prefix: "the prefix htv, which points to http://www.w3.org/2011/http#". -/
def htvNamespace : String := "http://www.w3.org/2011/http#"

/-- The submission target uses the http or https URI scheme. -/
def isHttpHref (h : String) : Bool := startsWith h "http://" || startsWith h "https://"

/-- Table 32 Default values of `htv:methodName` per operation type. -/
def httpDefaultMethod (op : String) : Option String :=
  if ["readproperty", "readallproperties", "readmultipleproperties"].contains op then some "GET"
  else if ["writeproperty", "writeallproperties", "writemultipleproperties"].contains op then some "PUT"
  else if op == "invokeaction" then some "POST"
  else none

/-- 8.3.1 "When no method is indicated in a form representing an Protocol Binding based on HTTP, a
Default Value MUST be assumed as shown in the following table" (single-operation forms). -/
def formHttpMethod (f : Json) : Option String :=
  match f.strAt? "htv:methodName" with
  | some m => some m
  | none =>
    if isHttpHref ((f.strAt? "href").getD "") then
      match formOps f with
      | [op] => httpDefaultMethod op
      | _ => none
    else none

/-- 8.3.1 "A TD Processor will extend the multiple op values to separate forms entries and
associates a single operation with the default assumption.  The address information (e.g. href)
and other metadata are taken over in the extended version."  A form with several `op` values
becomes one form per value; each single-operation HTTP form gets its default method. -/
def expandForm (f : Json) : List Json :=
  let addMethod (g : Json) : Json :=
    match formHttpMethod g with
    | some m => g.setIfAbsent "htv:methodName" (.str m)
    | none => g
  match formOps f with
  | [] => [f]
  | [_] => [addMethod f]
  | ops => ops.map (fun op => addMethod (f.set "op" (.str op)))

/-- 8.3.1 applied to every affordance of a TD: first the `op` Default Values of Table 31 (only
`op`), then the expansion. -/
def expandHttpForms (td : Json) : Json :=
  let fillOp (k : AffKind) (a : Json) : Json :=
    let ro := (a.get? "readOnly").bind Json.getBool? |>.getD false
    let wo := (a.get? "writeOnly").bind Json.getBool? |>.getD false
    match a.get? "forms" with
    | some (.arr fs) =>
      a.set "forms" (.arr (fs.flatMap (fun f => expandForm (fillOne "Form" "op" ⟨some k, ro, wo⟩ "" f))))
    | _ => a
  mapMap "events" (fillOp .event) (mapMap "actions" (fillOp .action) (mapMap "properties" (fillOp .property) td))

/-! ## Appendix C contentType usage (non-normative) -/

/-- Appendix C, Tables 33-34: the case a form falls under, given whether the operation has an
input and an output payload. -/
def contentTypeCase (inputPresent outputPresent : Bool) (f : Json) : String :=
  let respDiffers := match f.get? "response" with
    | some r => r.strAt? "contentType" != some (formContentType f)
    | none => false
  let addl := f.arrAt "additionalResponses"
  let addlDiffers := addl.any (fun r => match r.strAt? "contentType" with
    | some c => c != formContentType f
    | none => false)
  if !addl.isEmpty then (if addlDiffers then "2C" else "2B")
  else if respDiffers then "2A"
  else if inputPresent && outputPresent then "1C"
  else if inputPresent then "1A"
  else "1B"

/-- Appendix C: the content type in which the Thing encodes its (primary or error) output: the
response-level type, or for an error case the type of an additional response with
`"success": false`. -/
def outputContentType (f : Json) (isError : Bool) : String :=
  if isError then
    match (f.arrAt "additionalResponses").find? (fun r => (r.get? "success").bind Json.getBool? != some true) with
    | some r => (r.strAt? "contentType").getD (formContentType f)
    | none => responseContentType f
  else responseContentType f

end Owl2Verify.SemWeb.Full.WotTd
