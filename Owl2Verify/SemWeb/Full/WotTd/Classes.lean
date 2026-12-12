import Owl2Verify.SemWeb.Full.WotTd.InfoModel
/-!
  Owl2Verify.SemWeb.Full.WotTd.Classes

  WoT Thing Description 1.1: the namespaces (4, Tables 1-2) and every Class table of 5.3
  (Tables 3-8, 10-24, 26, 29, 30) as data for the generic interpreter of `InfoModel`, with the
  subclass statements and the "Subclass is indicated by the value ... assigned to type / scheme"
  rules; Table 9 (content types that can use a data schema), Table 25 (best practice relation
  types), Table 27 (well-known operation types) and the (Class, Term) column of Table 31.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-! ## 4 Namespaces -/

/-- 4: "The version of the TD Information Model defined in 5 ... is identified by the following
IRI: https://www.w3.org/2022/wot/td/v1.1". -/
def td11Context : String := "https://www.w3.org/2022/wot/td/v1.1"

/-- 5.3.1.1: the TD 1.0 context IRI. -/
def td10Context : String := "https://www.w3.org/2019/wot/td/v1"

/-- Table 1 Namespaces used in TDs. -/
def tdNamespaces : List (String × String) :=
  [("Core", "https://www.w3.org/2019/wot/td#"),
   ("Data Schema", "https://www.w3.org/2019/wot/json-schema#"),
   ("Security", "https://www.w3.org/2019/wot/security#"),
   ("Hypermedia Controls", "https://www.w3.org/2019/wot/hypermedia#")]

/-- Table 2 Namespaces used in TMs. -/
def tmNamespaces : List (String × String) :=
  [("Thing Model", "https://www.w3.org/2022/wot/tm#")]

/-! ## Type abbreviations used by the tables -/

/-- "string or Array of string". -/
def strOrStrs : TExpr := .alt (.simple .string) (.arrayOf (.simple .string))

/-- "Map of MultiLanguage", read literally (a Map whose values are MultiLanguage Maps) or as
the examples use it (`literal = false`: the value itself is a MultiLanguage Map).  5.3.1.7:
"Each value of the MultiLanguage Map MUST be of type string"; the language-tag condition on the
names is checked separately (`Constraints`). -/
def mlType (literal : Bool) : TExpr :=
  if literal then .mapOf (.mapOf (.simple .string)) else .mapOf (.simple .string)

/-- The `type` values of Table 10 ("one of object, array, string, number, integer, boolean, or
null"). -/
def jsonTypeNames : List String := ["object", "array", "string", "number", "integer", "boolean", "null"]

/-- Table 27 Well-known operation types (in table order). -/
def opTypes : List String :=
  ["readproperty", "writeproperty", "observeproperty", "unobserveproperty", "invokeaction",
   "queryaction", "cancelaction", "subscribeevent", "unsubscribeevent", "readallproperties",
   "writeallproperties", "readmultipleproperties", "writemultipleproperties",
   "observeallproperties", "unobserveallproperties", "queryallactions", "subscribeallevents",
   "unsubscribeallevents"]

/-- Table 26, `op`: "string or Array of string (one of readproperty, ...)" -- the list in the
Type column, which is Table 27 in a different order. -/
def formOpTypeColumn : List String :=
  ["readproperty", "writeproperty", "observeproperty", "unobserveproperty", "invokeaction",
   "queryaction", "cancelaction", "subscribeevent", "unsubscribeevent", "readallproperties",
   "writeallproperties", "readmultipleproperties", "writemultipleproperties",
   "observeallproperties", "unobserveallproperties", "subscribeallevents",
   "unsubscribeallevents", "queryallactions"]

/-- Shorthand for a row. -/
def row (t : String) (a : Assign) (ty : TExpr) : Row := ⟨t, a, ty⟩

/-- The human-readable rows shared by Thing, InteractionAffordance and DataSchema. -/
def textRows (lit : Bool) : List Row :=
  [row "title" .optional (.simple .string),
   row "titles" .optional (mlType lit),
   row "description" .optional (.simple .string),
   row "descriptions" .optional (mlType lit)]

/-- `@type`: "string or Array of string". -/
def typeRow : Row := row "@type" .optional strOrStrs

/-! ## 5.3.1 Core Vocabulary Definitions -/

/-- Table 3 Vocabulary Terms in Thing Level (5.3.1.1). -/
def thingClass (lit : Bool) : ClassDef where
  name := "Thing"
  rows :=
    [row "@context" .mandatory (.alt (.simple .anyURI) (.arrayOf .anyType)),
     typeRow,
     row "id" .optional (.simple .anyURI),
     row "title" .mandatory (.simple .string),
     row "titles" .optional (mlType lit),
     row "description" .optional (.simple .string),
     row "descriptions" .optional (mlType lit),
     row "version" .optional (.cls "VersionInfo"),
     row "created" .optional (.simple .dateTime),
     row "modified" .optional (.simple .dateTime),
     row "support" .optional (.simple .anyURI),
     row "base" .optional (.simple .anyURI),
     row "properties" .optional (.mapOf (.cls "PropertyAffordance")),
     row "actions" .optional (.mapOf (.cls "ActionAffordance")),
     row "events" .optional (.mapOf (.cls "EventAffordance")),
     row "links" .optional (.arrayOf (.cls "Link")),
     row "forms" .optional (.arrayOf (.cls "Form")),
     row "security" .mandatory strOrStrs,
     row "securityDefinitions" .mandatory (.mapOf (.cls "SecurityScheme")),
     row "profile" .optional (.alt (.simple .anyURI) (.arrayOf (.simple .anyURI))),
     row "schemaDefinitions" .optional (.mapOf (.cls "DataSchema")),
     row "uriVariables" .optional (.mapOf (.cls "DataSchema"))]

/-- Table 4 Vocabulary Terms in InteractionAffordance Level (5.3.1.2). -/
def interactionAffordanceClass (lit : Bool) : ClassDef where
  name := "InteractionAffordance"
  rows := typeRow :: textRows lit ++
    [row "forms" .mandatory (.arrayOf (.cls "Form")),
     row "uriVariables" .optional (.mapOf (.cls "DataSchema"))]

/-- Table 5 (5.3.1.3); "PropertyAffordance is a Subclass of the InteractionAffordance Class and
the DataSchema Class". -/
def propertyAffordanceClass : ClassDef where
  name := "PropertyAffordance"
  rows := [row "observable" .withDefault (.simple .boolean)]
  supers := ["InteractionAffordance", "DataSchema"]

/-- Table 6 (5.3.1.4); "ActionAffordance is a Subclass of the InteractionAffordance Class". -/
def actionAffordanceClass : ClassDef where
  name := "ActionAffordance"
  rows :=
    [row "input" .optional (.cls "DataSchema"),
     row "output" .optional (.cls "DataSchema"),
     row "safe" .withDefault (.simple .boolean),
     row "idempotent" .withDefault (.simple .boolean),
     row "synchronous" .optional (.simple .boolean)]
  supers := ["InteractionAffordance"]

/-- Table 7 (5.3.1.5); "EventAffordance is a Subclass of the InteractionAffordance Class". -/
def eventAffordanceClass : ClassDef where
  name := "EventAffordance"
  rows :=
    [row "subscription" .optional (.cls "DataSchema"),
     row "data" .optional (.cls "DataSchema"),
     row "dataResponse" .optional (.cls "DataSchema"),
     row "cancellation" .optional (.cls "DataSchema")]
  supers := ["InteractionAffordance"]

/-- Table 8 Vocabulary Terms in VersionInfo Level (5.3.1.6). -/
def versionInfoClass : ClassDef where
  name := "VersionInfo"
  rows := [row "instance" .mandatory (.simple .string), row "model" .optional (.simple .string)]

/-! ## 5.3.2 Data Schema Vocabulary Definitions -/

/-- Table 10 Vocabulary Terms in DataSchema Level (5.3.2.1), with the subclass selection by the
value of `type` (5.3.2.2-5.3.2.8). -/
def dataSchemaClass (lit : Bool) : ClassDef where
  name := "DataSchema"
  rows := typeRow :: textRows lit ++
    [row "const" .optional .anyType,
     row "default" .optional .anyType,
     row "unit" .optional (.simple .string),
     row "oneOf" .optional (.arrayOf (.cls "DataSchema")),
     row "enum" .optional (.arrayOf .anyType),
     row "readOnly" .withDefault (.simple .boolean),
     row "writeOnly" .withDefault (.simple .boolean),
     row "format" .optional (.simple .string),
     row "type" .optional (.enumStr jsonTypeNames)]
  disc := some ("type",
    [("array", "ArraySchema"), ("boolean", "BooleanSchema"), ("number", "NumberSchema"),
     ("integer", "IntegerSchema"), ("object", "ObjectSchema"), ("string", "StringSchema"),
     ("null", "NullSchema")])

/-- Table 11 (5.3.2.2 ArraySchema). -/
def arraySchemaClass : ClassDef where
  name := "ArraySchema"
  rows :=
    [row "items" .optional (.alt (.cls "DataSchema") (.arrayOf (.cls "DataSchema"))),
     row "minItems" .optional (.simple .unsignedInt),
     row "maxItems" .optional (.simple .unsignedInt)]
  supers := ["DataSchema"]

/-- 5.3.2.3 BooleanSchema (no own terms). -/
def booleanSchemaClass : ClassDef := { name := "BooleanSchema", rows := [], supers := ["DataSchema"] }

/-- The numeric rows of Tables 12 and 13, with the given Simple Type. -/
def numericRows (t : SimpleType) : List Row :=
  ["minimum", "exclusiveMinimum", "maximum", "exclusiveMaximum", "multipleOf"].map
    (fun n => row n .optional (.simple t))

/-- Table 12 (5.3.2.4 NumberSchema). -/
def numberSchemaClass : ClassDef :=
  { name := "NumberSchema", rows := numericRows .double, supers := ["DataSchema"] }

/-- Table 13 (5.3.2.5 IntegerSchema). -/
def integerSchemaClass : ClassDef :=
  { name := "IntegerSchema", rows := numericRows .integer, supers := ["DataSchema"] }

/-- Table 14 (5.3.2.6 ObjectSchema). -/
def objectSchemaClass : ClassDef where
  name := "ObjectSchema"
  rows :=
    [row "properties" .optional (.mapOf (.cls "DataSchema")),
     row "required" .optional (.arrayOf (.simple .string))]
  supers := ["DataSchema"]

/-- Table 15 (5.3.2.7 StringSchema). -/
def stringSchemaClass : ClassDef where
  name := "StringSchema"
  rows :=
    [row "minLength" .optional (.simple .unsignedInt),
     row "maxLength" .optional (.simple .unsignedInt),
     row "pattern" .optional (.simple .string),
     row "contentEncoding" .optional (.simple .string),
     row "contentMediaType" .optional (.simple .string)]
  supers := ["DataSchema"]

/-- 5.3.2.8 NullSchema (no own terms). -/
def nullSchemaClass : ClassDef := { name := "NullSchema", rows := [], supers := ["DataSchema"] }

/-- Table 9 Content types that can use a Data Schema (5.3.2). -/
def dataSchemaContentTypes : List (String × String) :=
  [("JSON/CBOR", "application/json"), ("JSON/CBOR", "application/ld+json"),
   ("JSON/CBOR", "application/senml+json"), ("JSON/CBOR", "application/cbor"),
   ("JSON/CBOR", "application/senml+cbor"), ("XML/EXI", "application/xml"),
   ("XML/EXI", "application/senml+xml"), ("XML/EXI", "application/exi"),
   ("XML/EXI", "application/senml-exi")]

/-! ## 5.3.3 Security Vocabulary Definitions -/

/-- The security scheme names of Table 16 with their subclasses (5.3.3.2-5.3.3.10). -/
def schemeSubclasses : List (String × String) :=
  [("nosec", "NoSecurityScheme"), ("auto", "AutoSecurityScheme"), ("combo", "ComboSecurityScheme"),
   ("basic", "BasicSecurityScheme"), ("digest", "DigestSecurityScheme"),
   ("apikey", "APIKeySecurityScheme"), ("bearer", "BearerSecurityScheme"),
   ("psk", "PSKSecurityScheme"), ("oauth2", "OAuth2SecurityScheme")]

/-- Table 16 Vocabulary Terms in SecurityScheme Level (5.3.3.1). -/
def securitySchemeClass (lit : Bool) : ClassDef where
  name := "SecurityScheme"
  rows :=
    [typeRow,
     row "description" .optional (.simple .string),
     row "descriptions" .optional (mlType lit),
     row "proxy" .optional (.simple .anyURI),
     row "scheme" .mandatory (.simple .string)]
  disc := some ("scheme", schemeSubclasses)

/-- A subclass of SecurityScheme with the given rows. -/
def secSub (n : String) (rs : List Row) : ClassDef := { name := n, rows := rs, supers := ["SecurityScheme"] }

/-- The `in` values of Tables 18, 19 and 21. -/
def inValues : List String := ["header", "query", "body", "cookie", "auto"]

/-- The `in` values of Table 20 (APIKeySecurityScheme also allows `uri`). -/
def inValuesApiKey : List String := ["header", "query", "body", "cookie", "uri", "auto"]

/-- Tables 17-23 (5.3.3.2-5.3.3.10). -/
def securitySubclasses : List ClassDef :=
  [secSub "NoSecurityScheme" [],
   secSub "AutoSecurityScheme" [],
   secSub "ComboSecurityScheme"
     [row "oneOf" .mandatory (.arrayOf (.simple .string)),
      row "allOf" .mandatory (.arrayOf (.simple .string))],
   secSub "BasicSecurityScheme"
     [row "name" .optional (.simple .string), row "in" .withDefault (.enumStr inValues)],
   secSub "DigestSecurityScheme"
     [row "name" .optional (.simple .string), row "in" .withDefault (.enumStr inValues),
      row "qop" .withDefault (.enumStr ["auth", "auth-int"])],
   secSub "APIKeySecurityScheme"
     [row "name" .optional (.simple .string), row "in" .withDefault (.enumStr inValuesApiKey)],
   secSub "BearerSecurityScheme"
     [row "authorization" .optional (.simple .anyURI), row "name" .optional (.simple .string),
      row "alg" .withDefault (.simple .string), row "format" .withDefault (.simple .string),
      row "in" .withDefault (.enumStr inValues)],
   secSub "PSKSecurityScheme" [row "identity" .optional (.simple .string)],
   secSub "OAuth2SecurityScheme"
     [row "authorization" .optional (.simple .anyURI), row "token" .optional (.simple .anyURI),
      row "refresh" .optional (.simple .anyURI), row "scopes" .optional strOrStrs,
      row "flow" .mandatory (.simple .string)]]

/-! ## 5.3.4 Hypermedia Controls Vocabulary Definitions -/

/-- Table 24 Vocabulary Terms in Link Level (5.3.4.1). -/
def linkClass : ClassDef where
  name := "Link"
  rows :=
    [row "href" .mandatory (.simple .anyURI),
     row "type" .optional (.simple .string),
     row "rel" .optional (.simple .string),
     row "anchor" .optional (.simple .anyURI),
     row "sizes" .optional (.simple .string),
     row "hreflang" .optional strOrStrs]

/-- Table 26 Vocabulary Terms in Form Level (5.3.4.2). -/
def formClass : ClassDef where
  name := "Form"
  rows :=
    [row "href" .mandatory (.simple .anyURI),
     row "contentType" .withDefault (.simple .string),
     row "contentCoding" .optional (.simple .string),
     row "security" .optional strOrStrs,
     row "scopes" .optional strOrStrs,
     row "response" .optional (.cls "ExpectedResponse"),
     row "additionalResponses" .optional (.arrayOf (.cls "AdditionalExpectedResponse")),
     row "subprotocol" .optional (.simple .string),
     row "op" .withDefault (.alt (.enumStr formOpTypeColumn) (.arrayOf (.enumStr formOpTypeColumn)))]

/-- Table 29 (5.3.4.3 ExpectedResponse). -/
def expectedResponseClass : ClassDef :=
  { name := "ExpectedResponse", rows := [row "contentType" .mandatory (.simple .string)] }

/-- Table 30 (5.3.4.4 AdditionalExpectedResponse). -/
def additionalExpectedResponseClass : ClassDef where
  name := "AdditionalExpectedResponse"
  rows :=
    [row "success" .withDefault (.simple .boolean),
     row "contentType" .withDefault (.simple .string),
     row "schema" .optional (.simple .string)]

/-- Table 25 Best practice relation type table: value, maximum occurrence (`none` = `*`). -/
def bestPracticeRelations : List (String × Option Nat) :=
  [("icon", none), ("service-doc", none), ("alternate", none), ("type", some 1),
   ("tm:extends", some 1), ("tm:submodel", none), ("manifest", none), ("proxy-to", none),
   ("collection", some 1), ("item", none), ("predecessor-version", some 1),
   ("controlledBy", none)]

/-! ## The TD Information Model -/

/-- 5.3: all Class definitions of 5.3.1-5.3.4.  `lit` selects the literal reading of "Map of
MultiLanguage" (see `mlType`). -/
def tdModelWith (lit : Bool) : Model :=
  [thingClass lit, interactionAffordanceClass lit, propertyAffordanceClass, actionAffordanceClass,
   eventAffordanceClass, versionInfoClass, dataSchemaClass lit, arraySchemaClass,
   booleanSchemaClass, numberSchemaClass, integerSchemaClass, objectSchemaClass,
   stringSchemaClass, nullSchemaClass, securitySchemeClass lit] ++ securitySubclasses ++
  [linkClass, formClass, expectedResponseClass, additionalExpectedResponseClass]

/-- The model as the examples use it (`titles` / `descriptions` values are MultiLanguage). -/
def tdModel : Model := tdModelWith false

/-- The model with the Type column read literally. -/
def tdModelLiteral : Model := tdModelWith true

/-- Every Vocabulary Term of the TD Information Model (the names in all tables). -/
def tdVocabulary : List String := (tdModel.flatMap (fun d => d.rows.map (·.term))).eraseDups

/-- Table 31: the (Class, Vocabulary Term) pairs with a Default Value. -/
def defaultTable : List (String × String) :=
  [("PropertyAffordance", "readOnly"), ("PropertyAffordance", "writeOnly"),
   ("PropertyAffordance", "observable"), ("ActionAffordance", "safe"),
   ("ActionAffordance", "idempotent"), ("AdditionalExpectedResponse", "success"),
   ("AdditionalExpectedResponse", "contentType"), ("Form", "contentType"), ("Form", "op"),
   ("BasicSecurityScheme", "in"), ("DigestSecurityScheme", "in"), ("DigestSecurityScheme", "qop"),
   ("APIKeySecurityScheme", "in"), ("BearerSecurityScheme", "in"), ("BearerSecurityScheme", "alg"),
   ("BearerSecurityScheme", "format")]

/-- The (Class, Term) pairs whose own table row says "with default". -/
def withDefaultRows (M : Model) : List (String × String) :=
  M.flatMap (fun d => (d.rows.filter (·.assign == .withDefault)).map (fun r => (d.name, r.term)))

end Owl2Verify.SemWeb.Full.WotTd
