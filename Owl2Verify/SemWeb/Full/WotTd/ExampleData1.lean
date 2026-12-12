import Owl2Verify.SemWeb.Full.WotTd.Json
/-!
  Owl2Verify.SemWeb.Full.WotTd.ExampleData1

  The JSON of Examples 1-49 of WoT Thing Description 1.1, transcribed mechanically from the
  saved text of the Recommendation (td11.txt, line ranges given per example).  In snippets the
  elision comments `// ...` and `/*...*/` are removed, `[...]` becomes `[]`; numbers keep their
  written number of fraction digits; duplicate member names are kept.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- Shorthand: JSON object. -/
def o (kvs : List (String × Json)) : Json := .obj kvs
/-- Shorthand: JSON string. -/
def s (x : String) : Json := .str x
/-- Shorthand: JSON array. -/
def a (xs : List Json) : Json := .arr xs
/-- Shorthand: JSON number `m / 10 ^ f`. -/
def n (m : Int) (f : Nat) : Json := .num ⟨m, f⟩
/-- Shorthand: JSON boolean. -/
def b (x : Bool) : Json := .bool x

/-- Example data `ex1`: the JSON of the document at lines 262-290 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex1 : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:0804d572-cce8-422a-bb7c-4412fcd56f06")), ("title", (s "MyLampThing")),
    ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")), ("in",
    (s "header"))]))])), ("security", (s "basic_sc")), ("properties", (o [("status", (o [("type",
    (s "string")), ("forms", (a [(o [("href", (s "https://mylamp.example.com/status"))])]))]))])),
    ("actions", (o [("toggle", (o [("forms", (a [(o [("href",
    (s "https://mylamp.example.com/toggle"))])]))]))])), ("events", (o [("overheating", (o [("data",
    (o [("type", (s "string"))])), ("forms", (a [(o [("href", (s "https://mylamp.example.com/oh")),
    ("subprotocol", (s "longpoll"))])]))]))]))])

/-- Example data `ex2`: the JSON of the document at lines 317-354 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex2 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("saref",
    (s "https://w3id.org/saref#"))])])), ("id",
    (s "urn:uuid:300f4c4b-ca6b-484a-88cf-fd5224a9a61d")), ("title", (s "MyLampThing")), ("@type",
    (s "saref:LightSwitch")), ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")),
    ("in", (s "header"))]))])), ("security", (s "basic_sc")), ("properties", (o [("status",
    (o [("@type", (s "saref:OnOffState")), ("type", (s "string")), ("forms", (a [(o [("href",
    (s "https://mylamp.example.com/status"))])]))]))])), ("actions", (o [("toggle", (o [("@type",
    (s "saref:ToggleCommand")), ("forms", (a [(o [("href",
    (s "https://mylamp.example.com/toggle"))])]))]))])), ("events", (o [("overheating", (o [("data",
    (o [("type", (s "string"))])), ("forms", (a [(o [("href",
    (s "https://mylamp.example.com/oh"))])]))]))]))])

/-- Example data `ex3`: the JSON of the document at lines 372-394 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex3 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Lamp Thing Model")), ("properties", (o [("status",
    (o [("description", (s "current status of the lamp (on|off)")), ("type", (s "string")),
    ("readOnly", (b true))]))])), ("actions", (o [("toggle", (o [("description",
    (s "Turn the lamp on or off"))]))])), ("events", (o [("overheating", (o [("description",
    (s "Lamp reaches a critical temperature (overheating)")), ("data", (o [("type",
    (s "string"))]))]))]))])

/-- Example data `ex4a`: the JSON of the document at lines 1364-1400 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex4a : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:014139c9-b267-4db5-9c61-cc2d2bfc217d")), ("title", (s "MyLampThing")),
    ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic"))]))])), ("security",
    (s "basic_sc")), ("properties", (o [("status", (o [("type", (s "string")), ("forms",
    (a [(o [("href", (s "https://mylamp.example.com/status"))])]))]))])), ("actions", (o [("toggle",
    (o [("forms", (a [(o [("href", (s "https://mylamp.example.com/toggle"))])]))]))])), ("events",
    (o [("overheating", (o [("data", (o [("type", (s "string"))])), ("forms", (a [(o [("href",
    (s "https://mylamp.example.com/oh")), ("subprotocol", (s "longpoll"))])]))]))]))])

/-- Example data `ex4b`: the JSON of the document at lines 1401-1454 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex4b : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:014139c9-b267-4db5-9c61-cc2d2bfc217d")), ("title", (s "MyLampThing")),
    ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")), ("in",
    (s "header"))]))])), ("security", (s "basic_sc")), ("properties", (o [("status", (o [("type",
    (s "string")), ("readOnly", (b false)), ("writeOnly", (b false)), ("observable", (b false)),
    ("forms", (a [(o [("op", (a [(s "readproperty"), (s "writeproperty")])), ("href",
    (s "https://mylamp.example.com/status")), ("contentType", (s "application/json"))])]))]))])),
    ("actions", (o [("toggle", (o [("safe", (b false)), ("idempotent", (b false)), ("forms",
    (a [(o [("op", (s "invokeaction")), ("href", (s "https://mylamp.example.com/toggle")),
    ("contentType", (s "application/json"))])]))]))])), ("events", (o [("overheating", (o [("data",
    (o [("type", (s "string")), ("readOnly", (b false)), ("writeOnly", (b false))])), ("forms",
    (a [(o [("op", (s "subscribeevent")), ("href", (s "https://mylamp.example.com/oh")),
    ("contentType", (s "application/json")), ("subprotocol", (s "longpoll"))])]))]))]))])

/-- Example data `ex7`: the JSON of the document at lines 1525-1547 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex7 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("@language",
    (s "en"))])])), ("title", (s "MyThing")), ("description", (s "Human readable information.")),
    ("properties", (o [("on", (o [("title", (s "On/Off")), ("type", (s "boolean")), ("forms",
    (a []))])), ("status", (o [("title", (s "Status")), ("type", (s "object")), ("forms",
    (a []))]))]))])

/-- Example data `ex8`: the JSON of the document at lines 1555-1580 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex8 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("@language",
    (s "ar-EG")), ("@direction", (s "rtl"))])])), ("title", (s "شيء يخصني يقيس درجة الحرارة")),
    ("description", (s "شيء يقيس درجة الحرارة و يظهر حالته")), ("properties", (o [("temp",
    (o [("title", (s "درجة الحرارة")), ("type", (s "boolean")), ("forms", (a []))])), ("status",
    (o [("title", (s "حالة")), ("type", (s "object")), ("forms", (a []))]))]))])

/-- Example data `ex9`: the JSON of the document at lines 1589-1631 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex9 : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("title",
    (s "MyThing")), ("titles", (o [("en", (s "MyThing")), ("de", (s "MeinDing")), ("ja", (s "私の物")),
    ("zh-Hans", (s "我的东西")), ("zh-Hant", (s "我的東西"))])), ("descriptions", (o [("en",
    (s "Human readable information.")), ("de", (s "Menschenlesbare Informationen.")), ("ja",
    (s "人間が読むことができる情報")), ("zh-Hans", (s "人们可阅读的信息")), ("zh-Hant", (s "人們可閱讀的資訊"))])),
    ("properties", (o [("on", (o [("titles", (o [("en", (s "On/Off")), ("de", (s "An/Aus")), ("ja",
    (s "オンオフ")), ("zh-Hans", (s "开关")), ("zh-Hant", (s "開關"))])), ("type", (s "boolean")), ("forms",
    (a []))])), ("status", (o [("titles", (o [("en", (s "Status")), ("de", (s "Zustand")), ("ja",
    (s "状態")), ("zh-Hans", (s "状态")), ("zh-Hant", (s "狀態"))])), ("type", (s "object")), ("forms",
    (a []))]))]))])

/-- Example data `ex10`: the JSON of the document at lines 1639-1687 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex10 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("@language",
    (s "de"))])])), ("title", (s "MeinDing")), ("titles", (o [("en", (s "MyThing")), ("de",
    (s "MeinDing")), ("ja", (s "私の物")), ("zh-Hans", (s "我的东西")), ("zh-Hant", (s "我的東西"))])),
    ("description", (s "Menschenlesbare Informationen.")), ("descriptions", (o [("en",
    (s "Human readable information.")), ("de", (s "Menschenlesbare Informationen.")), ("ja",
    (s "人間が読むことができる情報")), ("zh-Hans", (s "人们可阅读的信息")), ("zh-Hant", (s "人們可閱讀的資訊"))])),
    ("properties", (o [("on", (o [("title", (s "An/Aus")), ("titles", (o [("en", (s "On/Off")),
    ("de", (s "An/Aus")), ("ja", (s "オンオフ")), ("zh-Hans", (s "开关")), ("zh-Hant", (s "開關"))])),
    ("type", (s "boolean")), ("forms", (a []))])), ("status", (o [("title", (s "Zustand")),
    ("titles", (o [("en", (s "Status")), ("de", (s "Zustand")), ("ja", (s "状態")), ("zh-Hans",
    (s "状态")), ("zh-Hant", (s "狀態"))])), ("type", (s "object")), ("forms", (a []))]))]))])

/-- Example data `ex11`: the JSON of the document at lines 1706-1710 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex11 : Json := (o [("version", (o [("instance", (s "1.2.1"))]))])

/-- Example data `ex12`: the JSON of the document at lines 1728-1738 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex12 : Json := (o [("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")), ("in",
    (s "header"))]))])), ("security", (s "basic_sc"))])

/-- Example data `ex13`: the JSON of the document at lines 1748-1760 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex13 : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:e9ecb6ad-cd4c-481b-96ce-5b4c57ddb844")), ("title", (s "MyThing")), ("description",
    (s "Human readable information.")), ("support", (s "https://servient.example.com/contact")),
    ("securityDefinitions", (o [("nosec_sc", (o [("scheme", (s "nosec"))]))])), ("security",
    (s "nosec_sc")), ("properties", (o [])), ("actions", (o [])), ("events", (o [])), ("links",
    (a []))])

/-- Example data `ex14`: the JSON of the document at lines 1769-1802 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex14 : Json := (o [("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic"))])),
    ("nosec_sc", (o [("scheme", (s "nosec"))]))])), ("security", (s "basic_sc")), ("properties",
    (o [("status", (o [("forms", (a [(o [("href",
    (s "https://mylamp.example.com/status"))])]))]))])), ("actions", (o [("toggle", (o [("forms",
    (a [(o [("href", (s "https://mylamp.example.com/toggle"))])]))]))])), ("events",
    (o [("overheating", (o [("forms", (a [(o [("href", (s "https://mylamp.example.com/oh")),
    ("security", (s "nosec_sc"))])]))]))]))])

/-- Example data `ex15`: the JSON of the document at lines 1809-1826 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex15 : Json := (o [("securityDefinitions", (o [("proxy_sc", (o [("scheme", (s "digest")),
    ("proxy", (s "https://portal.example.com/"))])), ("bearer_sc", (o [("scheme", (s "bearer")),
    ("in", (s "header")), ("format", (s "jwt")), ("alg", (s "ES256")), ("authorization",
    (s "https://servient.example.com:8443/"))]))])), ("security", (a [(s "proxy_sc"),
    (s "bearer_sc")]))])

/-- Example data `ex16`: the JSON of the document at lines 1832-1853 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex16 : Json := (o [("securityDefinitions", (o [("proxy_sc", (o [("scheme", (s "digest")),
    ("proxy", (s "https://portal.example.com/"))])), ("bearer_sc", (o [("scheme", (s "bearer")),
    ("in", (s "header")), ("format", (s "jwt")), ("alg", (s "ES256")), ("authorization",
    (s "https://servient.example.com:8443/"))])), ("combo_sc", (o [("scheme", (s "combo")),
    ("allOf", (a [(s "proxy_sc"), (s "bearer_sc")]))]))])), ("security", (s "combo_sc"))])

/-- Example data `ex17`: the JSON of the document at lines 1865-1889 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex17 : Json := (o [("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic"))])),
    ("digest_sc", (o [("scheme", (s "digest"))])), ("bearer_sc", (o [("scheme", (s "bearer"))]))])),
    ("security", (s "basic_sc")), ("properties", (o [("status", (o [("forms", (a [(o [("href",
    (s "https://mylamp.example.com/status"))]), (o [("href",
    (s "https://mylamp.example.com/status")), ("security", (s "digest_sc"))]), (o [("href",
    (s "https://mylamp.example.com/status")), ("security", (s "bearer_sc"))])]))]))]))])

/-- Example data `ex18`: the JSON of the document at lines 1896-1918 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex18 : Json := (o [("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic"))])),
    ("digest_sc", (o [("scheme", (s "digest"))])), ("bearer_sc", (o [("scheme", (s "bearer"))])),
    ("combo_sc", (o [("scheme", (s "combo")), ("oneOf", (a [(s "basic_sc"), (s "digest_sc"),
    (s "bearer_sc")]))]))])), ("security", (s "combo_sc")), ("properties", (o [("status",
    (o [("forms", (a [(o [("href", (s "https://mylamp.example.com/status"))])]))]))]))])

/-- Example data `ex19`: the JSON of the document at lines 1929-1960 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex19 : Json := (o [("securityDefinitions", (o [("oauth2_sc", (o [("scheme", (s "oauth2")),
    ("flow", (s "client")), ("token", (s "https://example.com/token")), ("scopes",
    (a [(s "limited"), (s "special")]))]))])), ("security", (s "oauth2_sc")), ("properties",
    (o [("status", (o [("forms", (a [(o [("href", (s "https://scopes.example.com/status")),
    ("scopes", (a [(s "limited")]))])]))]))])), ("actions", (o [("configure", (o [("forms",
    (a [(o [("href", (s "https://scopes.example.com/configure")), ("scopes",
    (a [(s "special")]))])]))]))]))])

/-- Example data `ex20`: the JSON of the document at lines 1969-1989 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex20 : Json := (o [("securityDefinitions", (o [("apikey_key", (o [("scheme", (s "apikey")),
    ("in", (s "uri")), ("name", (s "adminKey"))]))])), ("security", (s "apikey_key")),
    ("properties", (o [("status", (o [("forms", (a [(o [("href",
    (s "https://example.com/{adminKey}/status"))])]))]))]))])

/-- Example data `ex21`: the JSON of the document at lines 1998-2028 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex21 : Json := (o [("securityDefinitions", (o [("apikey_key", (o [("scheme", (s "apikey")),
    ("in", (s "uri")), ("name", (s "secKey"))])), ("apikey_id", (o [("scheme", (s "apikey")), ("in",
    (s "uri")), ("name", (s "secClientID"))])), ("apikey_combo", (o [("scheme", (s "combo")),
    ("allOf", (a [(s "apikey_key"), (s "apikey_id")]))]))])), ("security", (s "apikey_combo")),
    ("properties", (o [("status", (o [("forms", (a [(o [("href",
    (s "https://example.com/{secClientID}/status/{secKey}"))])]))]))]))])

/-- Example data `ex22`: the JSON of the document at lines 2041-2123 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex22 : Json := (o [("securityDefinitions", (o [("apikey_body", (o [("scheme", (s "apikey")),
    ("in", (s "body")), ("name", (s "/auth/key"))]))])), ("security", (s "apikey_body")),
    ("properties", (o [("color", (o [("type", (s "object")), ("properties", (o [("brightness",
    (o [("type", (s "number"))])), ("rgb", (o [("type", (s "array"))])), ("auth", (o [("type",
    (s "object")), ("properties", (o [("key", (o [("type", (s "string"))]))])), ("required",
    (a [(s "key")]))]))])), ("required", (a [(s "brightness"), (s "rgb"), (s "auth")])), ("forms",
    (a [(o [("href", (s "https://example.com/color"))])]))]))])), ("action", (o [("on",
    (o [("input", (o [("auth", (o [("type", (s "object")), ("properties", (o [("key", (o [("type",
    (s "string"))]))])), ("required", (a [(s "key")]))]))])), ("required", (a [(s "auth")])),
    ("forms", (a [(o [("href", (s "https://example.com/on"))])]))])), ("off", (o [("input",
    (o [("auth", (o [("type", (s "object")), ("properties", (o [("key", (o [("type",
    (s "string"))]))])), ("required", (a [(s "key")]))]))])), ("required", (a [(s "auth")])),
    ("forms", (a [(o [("href", (s "https://example.com/off"))])]))]))]))])

/-- Example data `ex23`: the JSON of the document at lines 2130-2180 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex23 : Json := (o [("securityDefinitions", (o [("apikey_body", (o [("scheme", (s "apikey")),
    ("in", (s "body")), ("name", (s "/auth/key"))]))])), ("security", (s "apikey_body")),
    ("properties", (o [("color", (o [("type", (s "object")), ("properties", (o [("brightness",
    (o [("type", (s "number"))])), ("rgb", (o [("type", (s "array"))]))])), ("required",
    (a [(s "brightness"), (s "rgb")])), ("forms", (a [(o [("href",
    (s "https://example.com/color"))])]))]))])), ("action", (o [("on", (o [("required",
    (a [(s "auth")])), ("forms", (a [(o [("href", (s "https://example.com/on"))])]))])), ("off",
    (o [("forms", (a [(o [("href", (s "https://example.com/off"))])]))]))]))])

/-- Example data `ex24`: the JSON of the document at lines 2198-2229 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex24 : Json := (o [("properties", (o [("on", (o [("type", (s "boolean")), ("forms", (a []))])),
    ("status", (o [("type", (s "object")), ("properties", (o [("brightness", (o [("type",
    (s "number")), ("minimum", (n 0 1)), ("maximum", (n 1000 1))])), ("rgb", (o [("type",
    (s "array")), ("items", (o [("type", (s "number")), ("minimum", (n 0 0)), ("maximum",
    (n 255 0))])), ("minItems", (n 3 0)), ("maxItems", (n 3 0))]))])), ("required",
    (a [(s "brightness"), (s "rgb")])), ("forms", (a []))]))]))])

/-- Example data `ex25`: the JSON of the document at lines 2249-2277 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex25 : Json := (o [("actions", (o [("fade", (o [("title", (s "Fade in/out")), ("description",
    (s "Smooth fade in and out animation.")), ("input", (o [("type", (s "object")), ("properties",
    (o [("from", (o [("type", (s "integer")), ("minimum", (n 0 0)), ("maximum", (n 100 0))])),
    ("to", (o [("type", (s "integer")), ("minimum", (n 0 0)), ("maximum", (n 100 0))])),
    ("duration", (o [("type", (s "number"))]))])), ("required", (a [(s "to"), (s "duration")]))])),
    ("output", (o [("type", (s "string"))])), ("forms", (a []))]))]))])

/-- Example data `ex26`: the JSON of the document at lines 2297-2308 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex26 : Json := (o [("events", (o [("overheated", (o [("data", (o [("type", (s "string"))])),
    ("forms", (a []))]))]))])

/-- Example data `ex27`: the JSON of the document at lines 2325-2333 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex27 : Json := (o [("links", (a [(o [("rel", (s "controlledBy")), ("href",
    (s "https://servient.example.com/things/lampController")), ("type",
    (s "application/td+json"))])]))])

/-- Example data `ex28`: the JSON of the document at lines 2338-2347 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex28 : Json := (o [("links", (a [(o [("rel", (s "service-doc")), ("href",
    (s "https://example.com/howTo")), ("type", (s "application/pdf")), ("hreflang", (s "en"))])]))])

/-- Example data `ex29`: the JSON of the document at lines 2352-2366 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex29 : Json := (o [("title", (s "Electric Drive")), ("links", (a [(o [("rel", (s "item")),
    ("href", (s "coaps://motor1.example.com")), ("type", (s " application/td+json"))]), (o [("rel",
    (s "item")), ("href", (s "coaps://motor2.example.com")), ("type",
    (s " application/td+json"))])]))])

/-- Example data `ex30`: the JSON of the document at lines 2371-2381 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex30 : Json := (o [("title", (s "Electric Motor 1")), ("base",
    (s "coaps://motor1.example.com")), ("links", (a [(o [("rel", (s "collection")), ("href",
    (s "coaps://drive.example.com")), ("type", (s " application/td+json"))])]))])

/-- Example data `ex31`: the JSON of the document at lines 2394-2403 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex31 : Json := (o [("forms", (a [(o [("op", (s "writeproperty")), ("href",
    (s "http://mytemp.example.com:5683/temp")), ("contentType", (s "application/json")),
    ("htv:methodName", (s "POST"))])]))])

/-- Example data `ex32`: the JSON of the document at lines 2418-2444 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex32 : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("properties",
    (o [("weather", (o [("uriVariables", (o [("lat", (o [("type", (s "number")), ("minimum",
    (n 0 0)), ("maximum", (n 90 0)), ("description",
    (s "Latitude for the desired location in the world"))])), ("long", (o [("type", (s "number")),
    ("minimum", (n (-180) 0)), ("maximum", (n 180 0)), ("description",
    (s "Longitude for the desired location in the world"))]))])), ("forms", (a [(o [("href",
    (s "http://example.org/weather/{?lat,long}")), ("htv:methodName", (s "GET"))])]))]))]))])

/-- Example data `ex33`: the JSON of the document at lines 2450-2470 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex33 : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("properties",
    (o [("weather", (o [("uriVariables", (o [("city", (o [("type", (s "string")), ("description",
    (s "City name to find the weather information for"))]))])), ("forms", (a [(o [("href",
    (s "http://example.org/weather/{city}")), ("htv:methodName", (s "GET"))])]))]))]))])

/-- Example data `ex34`: the JSON of the document at lines 2475-2500 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex34 : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("properties",
    (o [("weather", (o [("uriVariables", (o [("city", (o [("type", (s "string")), ("description",
    (s "City name to find the weather information for"))])), ("unit", (o [("type", (s "string")),
    ("enum", (a [(s "fahrenheit_value"), (s "celsius_value")])), ("description",
    (s "Desired unit for the temperature value"))]))])), ("forms", (a [(o [("href",
    (s "http://example.org/weather/{city}/{?unit}")), ("htv:methodName", (s "GET"))])]))]))]))])

/-- Example data `ex35`: the JSON of the document at lines 2510-2514 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex35 : Json := (o [("contentType", (s "text/plain; charset=utf-8"))])

/-- Example data `ex36`: the JSON of the document at lines 2529-2545 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex36 : Json := (o [("actions", (o [("takePhoto", (o [("forms", (a [(o [("op",
    (s "invokeaction")), ("href", (s "http://camera.example.com/api/snapshot")), ("contentType",
    (s "application/json")), ("response", (o [("contentType", (s "image/jpeg"))]))])]))]))]))])

/-- Example data `ex37`: the JSON of the document at lines 2560-2596 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex37 : Json := (o [("schemaDefinitions", (o [("actionErrorPayload", (o [("type", (s "object")),
    ("properties", (o [("reason", (o [("type", (s "string")), ("enum", (a [(s "cold"), (s "hot"),
    (s "maintenance")]))])), ("timeStamp", (o [("description",
    (s "UNIX time in numbers indicating when the error happened")), ("type",
    (s "number"))]))]))]))])), ("actions", (o [("startEngine", (o [("output", (o [("type",
    (s "string"))])), ("forms", (a [(o [("op", (s "invokeaction")), ("href",
    (s "http://mycar.example.com/api/engine")), ("contentType", (s "application/json")),
    ("additionalResponses", (a [(o [("success", (b false)), ("contentType", (s "application/json")),
    ("schema", (s "actionErrorPayload"))])]))])]))]))]))])

/-- Example data `ex38`: the JSON of the document at lines 2606-2623 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex38 : Json := (o [("properties", (o [("image", (o [("description",
    (s "Provides latest image")), ("type", (s "string")), ("contentMediaType", (s "image/png")),
    ("contentEncoding", (s "base64")), ("forms", (a [(o [("op", (s "readproperty")), ("href",
    (s "coaps://mylamp.example.com/lastPicture")), ("cov:methodName", (s "GET")), ("contentType",
    (s "application/json"))])]))]))]))])

/-- Example data `ex39`: the JSON of the document at lines 2632-2661 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex39 : Json := (o [("properties", (o [("on", (o [("type", (s "boolean")), ("forms", (a []))])),
    ("brightness", (o [("type", (s "number")), ("forms", (a []))])), ("timer", (o [("type",
    (s "integer")), ("forms", (a []))]))])), ("forms", (a [(o [("op", (s "readallproperties")),
    ("href", (s "https://mylamp.example.com/properties")), ("contentType", (s "application/json")),
    ("htv:methodName", (s "GET"))]), (o [("op", (s "writeallproperties")), ("href",
    (s "https://mylamp.example.com/properties")), ("contentType", (s "application/json")),
    ("htv:methodName", (s "PUT"))])]))])

/-- Example data `ex40`: the JSON of the document at lines 2667-2706 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex40 : Json := (o [("properties", (o [("temperature", (o [("type", (s "number")), ("forms",
    (a []))])), ("brightness", (o [("type", (s "number")), ("forms", (a []))])), ("humidity",
    (o [("type", (s "integer")), ("forms", (a []))]))])), ("uriVariables", (o [("propertyNames",
    (o [("type", (s "string")), ("description",
    (s "Comma separated list of property names to select."))])), ("unitSystem", (o [("type",
    (s "string")), ("enum", (a [(s "metric_value"), (s "imperial_value"),
    (s "uscustomary_value")])), ("description",
    (s "System of Measurement that will be used for the values"))]))])), ("forms", (a [(o [("op",
    (s "readallproperties")), ("href", (s "https://mything.example.com/properties{?unitSystem}")),
    ("contentType", (s "application/json")), ("htv:methodName", (s "GET"))]), (o [("op",
    (s "readmultipleproperties")), ("href",
    (s "https://mylamp.example.com/properties{?propertyNames,unitSystem}")), ("contentType",
    (s "application/json")), ("htv:methodName", (s "GET"))])]))])

/-- Example data `ex41`: the JSON of the document at lines 2737-2765 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex41 : Json := (o [("type", (s "object")), ("properties", (o [("status", (o [("title",
    (s "Status")), ("type", (s "string")), ("enum", (a [(s "on_value"), (s "off_value"),
    (s "error_value")]))])), ("brightness", (o [("title", (s "Brightness value")), ("type",
    (s "number")), ("minimum", (n 0 1)), ("maximum", (n 1000 1))])), ("rgb", (o [("title",
    (s "RGB color value")), ("type", (s "array")), ("items", (o [("type", (s "number")), ("minimum",
    (n 0 0)), ("maximum", (n 255 0))])), ("minItems", (n 3 0)), ("maxItems", (n 3 0))]))]))])

/-- Example data `ex42`: the JSON of the document at lines 2774-2796 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex42 : Json := (o [("properties", (o [("status", (o [("description",
    (s "Read or write On/Off status.")), ("type", (s "object")), ("properties", (o [("latestStatus",
    (o [("type", (s "string")), ("enum", (a [(s "on_value"), (s "off_value")])), ("readOnly",
    (b true))])), ("newStatusValue", (o [("type", (s "string")), ("enum", (a [(s "on_value"),
    (s "off_value")])), ("writeOnly", (b true))]))])), ("forms", (a []))]))]))])

/-- Example data `ex43`: the JSON of the document at lines 2856-2866 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex43 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("eg",
    (s "http://example.org/iot#")), ("cov", (s "http://www.example.org/coap-binding#"))]),
    (s "https://schema.org/")]))])

/-- Example data `ex44`: the JSON of the document at lines 2893-2922 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex44 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("saref",
    (s "https://w3id.org/saref#")), ("om",
    (s "http://www.ontology-of-units-of-measure.org/resource/om-2/")), ("schema",
    (s "https://schema.org"))])])), ("version", (o [("instance", (s "1.2.1")),
    ("schema:softwareVersion", (s "1.0.1"))])), ("schema:serialNumber", (s "4CE0460D0G")),
    ("schema:manufacturer", (o [("name", (s "CompanyName"))])), ("@type",
    (s "saref:TemperatureSensor")), ("properties", (o [("temperature", (o [("description",
    (s "Temperature value of the weather station")), ("type", (s "number")), ("minimum",
    (n (-325) 1)), ("maximum", (n 552 1)), ("unit", (s "om:degreeCelsius")), ("forms",
    (a []))]))]))])

/-- Example data `ex45`: the JSON of the document at lines 2934-2968 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex45 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("saref",
    (s "https://w3id.org/saref#")), ("ssn", (s "http://www.w3.org/ns/ssn/"))])])), ("id",
    (s "urn:uuid:67c9122b-2680-4e1a-b41c-5af07edba1f4")), ("@type", (s "saref:LightSwitch")),
    ("saref:hasState", (o [("@id", (s "urn:uuid:67c9122b-2680-4e1a-b41c-5af07edba1f4/state")),
    ("@type", (s "saref:OnOffState"))])), ("properties", (o [("status", (o [("ssn:forProperty",
    (s "urn:uuid:67c9122b-2680-4e1a-b41c-5af07edba1f4/state")), ("type", (s "string")), ("forms",
    (a [(o [("href", (s "https://mylamp.example.com/status"))])]))])), ("fullStatus",
    (o [("ssn:forProperty", (s "urn:uuid:67c9122b-2680-4e1a-b41c-5af07edba1f4/state")), ("type",
    (s "object")), ("properties", (o [("statusString", (o [("type", (s "string"))])), ("statusCode",
    (o [("type", (s "number"))])), ("statusDescription", (o [("type", (s "string"))]))])), ("forms",
    (a [(o [("href", (s "https://mylamp.example.com/status?full=true"))])]))]))]))])

/-- Example data `ex46`: the JSON of the document at lines 2982-2996 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex46 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("geo",
    (s "http://www.w3.org/2003/01/geo/wgs84_pos#"))])])), ("@type", (s "Thing")), ("geo:lat",
    (s "26.58")), ("geo:long", (s "297.83")), ("properties", (o []))])

/-- Example data `ex47`: the JSON of the document at lines 3002-3024 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex47 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("schema",
    (s "https://schema.org#"))])])), ("properties", (o [("position", (o [("type", (s "object")),
    ("@type", (s "schema:GeoCoordinates")), ("properties", (o [("longitude", (o [("type",
    (s "number"))])), ("latitude", (o [("type", (s "number"))])), ("elevation", (o [("type",
    (s "number"))]))])), ("forms", (a [(o [("href",
    (s "https://robot.example.com/position"))])]))]))]))])

/-- Example data `ex48`: the JSON of the document at lines 3030-3055 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex48 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("schema",
    (s "https://schema.org#"))])])), ("properties", (o [("position", (o [("jsonld:context",
    (o [("schema", (s "https://schema.org/")), ("long", (s "schema:longitude")), ("lat",
    (s "schema:latitude")), ("height", (s "schema:elevation"))])), ("type", (s "object")),
    ("properties", (o [("long", (o [("type", (s "number"))])), ("lat", (o [("type",
    (s "number"))])), ("height", (o [("type", (s "number"))]))]))]))]))])

/-- Example data `ex49`: the JSON of the document at lines 3069-3114 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex49 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("cov",
    (s "http://www.example.org/coap-binding#")), ("ace",
    (s "http://www.example.org/ace-security#"))])])), ("securityDefinitions", (o [("ace_sc",
    (o [("scheme", (s "ace:ACESecurityScheme")), ("ace:as", (s "coaps://as.example.com/token")),
    ("ace:audience", (s "coaps://rs.example.com")), ("ace:scopes", (a [(s "limited"),
    (s "special")])), ("ace:cnonce", (b true))]))])), ("security", (a [(s "ace_sc")])),
    ("properties", (o [("status", (o [("forms", (a [(o [("op", (s "readproperty")), ("href",
    (s "coaps://rs.example.com/status")), ("contentType", (s "application/cbor")),
    ("cov:methodName", (s "GET")), ("ace:scopes", (a [(s "limited")]))])]))]))])), ("actions",
    (o [("configure", (o [("forms", (a [(o [("op", (s "invokeaction")), ("href",
    (s "coaps://rs.example.com/configure")), ("contentType", (s "application/cbor")),
    ("cov:methodName", (s "POST")), ("ace:scopes", (a [(s "special")]))])]))]))]))])

end Owl2Verify.SemWeb.Full.WotTd
