import Owl2Verify.SemWeb.Full.WotTd.ExampleData1
/-!
  Owl2Verify.SemWeb.Full.WotTd.ExampleData2

  The JSON of Examples 50-70 of WoT Thing Description 1.1 (tabbed examples split into their
  variants: `a` / `b` for "without / with" default values, `tm` / `map` / `td` for Example 64,
  ...), transcribed mechanically as in `ExampleData1`.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-- Example data `ex50a`: the JSON of the document at lines 3192-3239 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex50a : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:3a559b69-cbec-4e7b-b543-bd8e6e41fd8b")), ("title", (s "MyLampThing")),
    ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")), ("in",
    (s "header"))]))])), ("security", (a [(s "basic_sc")])), ("properties", (o [("status",
    (o [("type", (s "string")), ("readOnly", (b true)), ("forms", (a [(o [("op",
    (s "readproperty")), ("href", (s "https://mylamp.example.com/status"))])]))]))])), ("actions",
    (o [("toggle", (o [("forms", (a [(o [("href",
    (s "https://mylamp.example.com/toggle"))])]))]))])), ("events", (o [("overheating", (o [("data",
    (o [("type", (s "string"))])), ("forms", (a [(o [("href", (s "https://mylamp.example.com/oh")),
    ("subprotocol", (s "longpoll"))])]))]))]))])

/-- Example data `ex50b`: the JSON of the document at lines 3240-3291 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex50b : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:3deca264-4f90-4321-a5ea-f197e6a1c7cf")), ("title", (s "MyLampThing")),
    ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")), ("in",
    (s "header"))]))])), ("security", (a [(s "basic_sc")])), ("properties", (o [("status",
    (o [("type", (s "string")), ("readOnly", (b true)), ("forms", (a [(o [("op",
    (s "readproperty")), ("href", (s "https://mylamp.example.com/status")), ("htv:methodName",
    (s "GET"))])]))]))])), ("actions", (o [("toggle", (o [("forms", (a [(o [("op",
    (s "invokeaction")), ("href", (s "https://mylamp.example.com/toggle")), ("htv:methodName",
    (s "POST"))])]))]))])), ("events", (o [("overheating", (o [("data", (o [("type",
    (s "string"))])), ("forms", (a [(o [("op", (s "subscribeevent")), ("href",
    (s "https://mylamp.example.com/oh")), ("subprotocol", (s "longpoll"))])]))]))]))])

/-- Example data `ex51a`: the JSON of the document at lines 3300-3324 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex51a : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:43e2081d-3fd9-41bf-803d-baaefb79c70f")), ("title", (s "MyLampThing")),
    ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")), ("in",
    (s "header"))]))])), ("security", (a [(s "basic_sc")])), ("properties", (o [("status",
    (o [("type", (s "string")), ("forms", (a [(o [("op", (a [(s "readproperty"),
    (s "writeproperty")])), ("href", (s "https://mylamp.example.com/status"))])]))]))]))])

/-- Example data `ex51b`: the JSON of the document at lines 3325-3355 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex51b : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:9cd44eef-0b3f-4566-94b0-1358af3d86bd")), ("title", (s "MyLampThing")),
    ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")), ("in",
    (s "header"))]))])), ("security", (a [(s "basic_sc")])), ("properties", (o [("status",
    (o [("type", (s "string")), ("forms", (a [(o [("op", (s "readproperty")), ("href",
    (s "https://mylamp.example.com/status")), ("htv:methodName", (s "GET"))]), (o [("op",
    (s "writeproperty")), ("href", (s "https://mylamp.example.com/status")), ("htv:methodName",
    (s "PUT"))])]))]))]))])

/-- Example data `ex52`: the JSON of the document at lines 3408-3415 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex52 : Json := (o [("@type", (s "tm:ThingModel")), ("title", (s "Lamp Thing Model")),
    ("description", (s "Lamp Thing Description Model")), ("version", (o [("model", (s "1.0.0"))]))])

/-- Example data `ex53`: the JSON of the document at lines 3436-3445 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex53 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Basic On/Off Thing Model")), ("properties", (o [("onOff",
    (o [("type", (s "boolean"))]))]))])

/-- Example data `ex54`: the JSON of the document at lines 3451-3468 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex54 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Smart Lamp Control with Dimming")), ("links",
    (a [(o [("rel", (s "tm:extends")), ("href", (s "http://example.com/BasicOnOffTM")), ("type",
    (s "application/tm+json"))])])), ("properties", (o [("dim", (o [("title", (s "Dimming level")),
    ("type", (s "integer")), ("minimum", (n 0 0)), ("maximum", (n 100 0))]))]))])

/-- Example data `ex55`: the JSON of the document at lines 3486-3495 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex55 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Smart Lamp Control")), ("properties", (o [("switch",
    (o [("tm:ref", (s "http://example.com/BasicOnOffTM.tm.jsonld#/properties/onOff"))]))]))])

/-- Example data `ex56`: the JSON of the document at lines 3501-3525 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex56 : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("@type",
    (s "tm:ThingModel")), ("title", (s "Multi Sensor")), ("properties", (o [("genericTemperature",
    (o [("type", (s "number")), ("unit", (s "C"))])), ("innerTemperature", (o [("tm:ref",
    (s "#/properties/genericTemperature")), ("title", (s "The inner temperature")), ("minimum",
    (n 10 0))])), ("outerTemperature", (o [("tm:ref", (s "#/properties/genericTemperature")),
    ("title", (s "The outer temperature")), ("description",
    (s "The outer temperature is measured in Kelvin")), ("unit", (s "K"))]))])), ("tm:optional",
    (a [(s "/properties/genericTemperature")]))])

/-- Example data `ex57`: the JSON of the document at lines 3539-3551 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex57 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Smart Lamp Control")), ("properties", (o [("dimming",
    (o [("tm:ref", (s "http://example.com/SmartLampControlwithDimming.tm.jsonld#/properties/dim")),
    ("title", .null), ("maximum", (n 80 0)), ("unit", (s "%"))]))]))])

/-- Example data `ex58`: the JSON of the document at lines 3560-3577 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex58 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Smart Lamp Control")), ("links", (a [(o [("rel",
    (s "extends")), ("href", (s "http://example.com/BasicOnOffTM")), ("type",
    (s "application/tm+json"))])])), ("properties", (o [("status", (o [("tm:ref",
    (s "http://example.com/LampTM.tm.jsonld#/properties/status"))])), ("dimming", (o [("tm:ref",
    (s "http://example.com/LampWithDimmingTM.tm.jsonld#/properties/dim"))]))]))])

/-- Example data `ex59a`: the JSON of the document at lines 3602-3624 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex59a : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("@type",
    (s "tm:ThingModel")), ("title", (s "Smart Ventilator Thing Model")), ("version", (o [("model",
    (s "1.0.0"))])), ("links", (a [(o [("rel", (s "tm:submodel")), ("href",
    (s "./Ventilation.tm.jsonld")), ("type", (s "application/tm+json")), ("instanceName",
    (s "ventilation"))]), (o [("rel", (s "tm:submodel")), ("href", (s "./LED.tm.jsonld")), ("type",
    (s "application/tm+json")), ("instanceName", (s "led"))])])), ("properties", (o [("status",
    (o [("type", (s "string")), ("enum", (a [(s "on_value"), (s "off_value"),
    (s "error_value")]))]))]))])

/-- Example data `ex59b`: the JSON of the document at lines 3625-3643 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex59b : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("@type",
    (s "tm:ThingModel")), ("title", (s "Ventilator Thing Model")), ("version", (o [("model",
    (s "1.0.0"))])), ("properties", (o [("switch", (o [("type", (s "boolean")), ("description",
    (s "True=On; False=Off"))])), ("adjustRpm", (o [("type", (s "number")), ("minimum", (n 200 0)),
    ("maximum", (n 1200 0))]))]))])

/-- Example data `ex59c`: the JSON of the document at lines 3644-3681 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex59c : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("@type",
    (s "tm:ThingModel")), ("title", (s "LED Thing Model")), ("version", (o [("model",
    (s "1.0.0"))])), ("properties", (o [("R", (o [("type", (s "number")), ("description",
    (s "Red color"))])), ("G", (o [("type", (s "number")), ("description", (s "Green color"))])),
    ("B", (o [("type", (s "number")), ("description", (s "Blue color"))]))])), ("actions",
    (o [("fadeIn", (o [("title", (s "fadeIn")), ("input", (o [("type", (s "number")),
    ("description", (s "fadeIn in ms"))]))])), ("fadeOut", (o [("title", (s "fadeOut")), ("input",
    (o [("type", (s "number")), ("description", (s "fadeOut in ms"))]))]))]))])

/-- Example data `ex60a`: the JSON of the document at lines 3697-3739 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex60a : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("title",
    (s "Smart Ventilator")), ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")),
    ("in", (s "header"))]))])), ("security", (s "basic_sc")), ("links", (a [(o [("rel", (s "item")),
    ("href", (s "./Ventilation.td.jsonld")), ("type", (s "application/td+json"))]), (o [("rel",
    (s "item")), ("href", (s "./LED.td.jsonld")), ("type", (s "application/td+json"))]), (o [("rel",
    (s "type")), ("href", (s "./SmartVentilator.tm.jsonld")), ("type",
    (s "application/tm+json"))])])), ("properties", (o [("status", (o [("type", (s "string")),
    ("enum", (a [(s "on_value"), (s "off_value"), (s "error_value")])), ("forms", (a [(o [("href",
    (s "http://127.0.13.232:4563/status"))])]))]))]))])

/-- Example data `ex60b`: the JSON of the document at lines 3740-3784 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex60b : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("title",
    (s "Ventilator")), ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")), ("in",
    (s "header"))]))])), ("security", (s "basic_sc")), ("links", (a [(o [("rel", (s "collection")),
    ("href", (s "./SmartVentilation.td.jsonld")), ("type", (s "application/td+json"))]), (o [("rel",
    (s "type")), ("href", (s "./Ventilation.tm.jsonld")), ("type", (s "application/tm+json"))])])),
    ("security", (s "basic_sc")), ("properties", (o [("switch", (o [("type", (s "boolean")),
    ("description", (s "True=On; False=Off")), ("forms", (a [(o [("href",
    (s "http://127.0.13.212:4563/switch"))])]))])), ("adjustRpm", (o [("type", (s "number")),
    ("minimum", (n 200 0)), ("maximum", (n 1200 0)), ("forms", (a [(o [("href",
    (s "http://127.0.13.212:4563/adjustRpm"))])]))]))]))])

/-- Example data `ex60c`: the JSON of the document at lines 3785-3862 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex60c : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("title",
    (s "LED Thing Model")), ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")),
    ("in", (s "header"))]))])), ("security", (s "basic_sc")), ("links", (a [(o [("rel",
    (s "collection")), ("href", (s "./SmartVentilation.td.jsonld")), ("type",
    (s "application/td+json"))]), (o [("rel", (s "type")), ("href", (s "./LED.tm.jsonld")), ("type",
    (s "application/tm+json"))])])), ("properties", (o [("R", (o [("type", (s "number")),
    ("description", (s "Red color")), ("forms", (a [(o [("href",
    (s "http://127.0.13.211:4563/R"))])]))])), ("G", (o [("type", (s "number")), ("description",
    (s "Green color")), ("forms", (a [(o [("href", (s "http://127.0.13.211:4563/G"))])]))])), ("B",
    (o [("type", (s "number")), ("description", (s "Blue color")), ("forms", (a [(o [("href",
    (s "http://127.0.13.211:4563/B"))])]))]))])), ("actions", (o [("fadeIn", (o [("title",
    (s "fadeIn")), ("input", (o [("type", (s "number")), ("description", (s "fadeIn in ms"))])),
    ("forms", (a [(o [("href", (s "http://127.0.13.211:4563/fadeIn"))])]))])), ("fadeOut",
    (o [("title", (s "fadeOut")), ("input", (o [("type", (s "number")), ("description",
    (s "fadeOut in ms"))])), ("forms", (a [(o [("href",
    (s "http://127.0.13.211:4563/fadeOut"))])]))]))]))])

/-- Example data `ex61`: the JSON of the document at lines 3868-3972 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex61 : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("title",
    (s "Smart Ventilator")), ("securityDefinitions", (o [("basic_sc", (o [("scheme", (s "basic")),
    ("in", (s "header"))]))])), ("security", (s "basic_sc")), ("links", (a [(o [("rel", (s "type")),
    ("href", (s "./SmartVentilator.tm.jsonld")), ("type", (s "application/tm+json"))])])),
    ("properties", (o [("status", (o [("type", (s "string")), ("enum", (a [(s "on_value"),
    (s "off_value"), (s "error_value")])), ("forms", (a [(o [("href",
    (s "http://127.0.13.232:4563/status"))])]))])), ("switch", (o [("type", (s "boolean")),
    ("description", (s "True=On; False=Off")), ("forms", (a [(o [("href",
    (s "http://127.0.13.212:4563/switch"))])]))])), ("adjustRpm", (o [("type", (s "number")),
    ("minimum", (n 200 0)), ("maximum", (n 1200 0)), ("forms", (a [(o [("href",
    (s "http://127.0.13.212:4563/adjustRpm"))])]))])), ("R", (o [("type", (s "number")),
    ("description", (s "Red color")), ("forms", (a [(o [("href",
    (s "http://127.0.13.211:4563/R"))])]))])), ("G", (o [("type", (s "number")), ("description",
    (s "Green color")), ("forms", (a [(o [("href", (s "http://127.0.13.211:4563/G"))])]))])), ("B",
    (o [("type", (s "number")), ("description", (s "Blue color")), ("forms", (a [(o [("href",
    (s "http://127.0.13.211:4563/B"))])]))]))])), ("actions", (o [("fadeIn", (o [("title",
    (s "fadeIn")), ("input", (o [("type", (s "number")), ("description", (s "fadeIn in ms"))])),
    ("forms", (a [(o [("href", (s "http://127.0.13.211:4563/fadeIn"))])]))])), ("fadeOut",
    (o [("title", (s "fadeOut")), ("input", (o [("type", (s "number")), ("description",
    (s "fadeOut in ms"))])), ("forms", (a [(o [("href",
    (s "http://127.0.13.211:4563/fadeOut"))])]))]))]))])

/-- Example data `ex62`: the JSON of the document at lines 3984-4010 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex62 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Lamp Thing Model")), ("description",
    (s "Lamp Thing Model Description")), ("tm:optional", (a [(s "/events/overheating")])),
    ("properties", (o [("status", (o [("description", (s "current status of the lamp (on|off)")),
    ("type", (s "string")), ("readOnly", (b true))]))])), ("actions", (o [("toggle",
    (o [("description", (s "Turn the lamp on or off"))]))])), ("events", (o [("overheating",
    (o [("description", (s "Lamp reaches a critical temperature (overheating)")), ("data",
    (o [("type", (s "string"))]))]))]))])

/-- Example data `ex63`: the JSON of the document at lines 4017-4034 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex63 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Lamp Thing Model (All Mandatory)")), ("description",
    (s "Lamp Thing Model description expects all interaction affordances (status, toggle,
    and overheating)")), ("links", (a [(o [("rel", (s "tm:extends")), ("href",
    (s "./lampThingModel.tm.jsonld")), ("type", (s "application/tm+json"))])])), ("events",
    (o [("overheating", (o [("tm:ref", (s "./lampThingModel.tm.jsonld#/events/overheating"))]))]))])

/-- Example data `ex64tm`: the JSON of the document at lines 4053-4069 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex64tm : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("title", (s "Thermostate No. {{THERMOSTATE_NUMBER}}")), ("version",
    (s "{{VERSION_INFO}}")), ("base", (s "mqtt://{{MQTT_BROKER_ADDRESS}}")), ("properties",
    (o [("temperature", (o [("description", (s "Shows the current temperature value")), ("type",
    (s "number")), ("minimum", (n (-20) 0)), ("maximum", (s "{{THERMOSTATE_TEMPERATURE_MAXIMUM}}")),
    ("observable", (s "{{THERMOSTATE_TEMPERATURE_OBSERVABLE}}"))]))]))])

/-- Example data `ex64map`: the JSON of the document at lines 4070-4076 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex64map : Json := (o [("THERMOSTATE_NUMBER", (n 4 0)), ("MQTT_BROKER_ADDRESS",
    (s "192.168.178.72:1883")), ("THERMOSTATE_TEMPERATURE_MAXIMUM", (n 477 1)),
    ("THERMOSTATE_TEMPERATURE_OBSERVABLE", (b true)), ("VERSION_INFO", (o [("instance",
    (s "1.0.1")), ("model", (s "2.0.0"))]))])

/-- Example data `ex64td`: the JSON of the document at lines 4077-4093 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex64td : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "Thing")), ("title", (s "Thermostate No. 4")), ("version", (o [("instance", (s "1.0.1")),
    ("model", (s "2.0.0"))])), ("base", (s "mqtt://192.168.178.72:1883")), ("properties",
    (o [("temperature", (o [("description", (s "Shows the current temperature value")), ("type",
    (s "number")), ("minimum", (n (-200) 1)), ("maximum", (n 477 1)), ("observable",
    (b true))]))]))])

/-- Example data `ex65tm`: the JSON of the document at lines 4124-4132 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex65tm : Json := (o [("@type", (s "tm:ThingModel")), ("title", (s "Smart Pump")), ("id",
    (s "urn:example:{{RANDOM_ID_PATTERN}}")), ("description",
    (s "Smart Pump live plant and simulator")), ("version", (o [("model", (s "1.0.0"))]))])

/-- Example data `ex65td`: the JSON of the document at lines 4133-4146 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex65td : Json := (o [("@type", (s "Thing")), ("title", (s "Smart Pump")), ("id",
    (s "urn:example:123-321-123-321")), ("description", (s "Smart Pump live plant and simulator")),
    ("version", (o [("instance", (s "1.0.0")), ("model", (s "1.0.0"))])), ("links", (a [(o [("rel",
    (s "type")), ("href", (s "http://example.com/ThingModelPool/Pump")), ("type",
    (s "application/tm+json"))])]))])

/-- Example data `ex66`: the JSON of the document at lines 4156-4169 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex66 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "tm:ThingModel")), ("links", (a [(o [("rel", (s "tm:extends")), ("href",
    (s "http://example.com/SmartControlLampTM")), ("type", (s "application/tm+json"))])])),
    ("properties", (o [("dim", (o [("maximum", (n 200 0))]))]))])

/-- Example data `ex67`: the JSON of the document at lines 4174-4200 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex67 : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1")])), ("@type",
    (s "Thing")), ("title", (s "Smart Lamp Control")), ("securityDefinitions", (o [("basic_sc",
    (o [("scheme", (s "basic")), ("in", (s "header"))]))])), ("security", (s "basic_sc")), ("links",
    (a [(o [("rel", (s "type")), ("href", (s "url/to/SmartLampControlModifiedDimTM")), ("type",
    (s "application/tm+json"))])])), ("properties", (o [("onOff", (o [("type", (s "boolean")),
    ("forms", (a [(o [("href", (s "https://smartlamp.example.com/onoff"))])]))])), ("dim",
    (o [("type", (s "integer")), ("minimum", (n 0 0)), ("maximum", (n 200 0)), ("forms",
    (a [(o [("href", (s "https://smartlamp.example.com/dim"))])]))]))]))])

/-- Example data `ex68a`: the JSON of the document at lines 4572-4627 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex68a : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("cov",
    (s "http://www.example.org/coap-binding#"))])])), ("id",
    (s "urn:uuid:bd472149-0b41-4dc9-80c0-977f39dc7e77")), ("title", (s "MyLampThing")),
    ("description", (s "MyLampThing uses JSON serialization")), ("securityDefinitions",
    (o [("psk_sc", (o [("scheme", (s "psk"))]))])), ("security", (a [(s "psk_sc")])), ("properties",
    (o [("status", (o [("description", (s "Shows the current status of the lamp")), ("type",
    (s "string")), ("readOnly", (b true)), ("forms", (a [(o [("href",
    (s "coaps://mylamp.example.com/status"))])]))]))])), ("actions", (o [("toggle",
    (o [("description", (s "Turn on or off the lamp")), ("forms", (a [(o [("href",
    (s "coaps://mylamp.example.com/toggle"))])]))]))])), ("events", (o [("overheating",
    (o [("description", (s "Lamp reaches a critical temperature (overheating)")), ("data",
    (o [("type", (s "string"))])), ("forms", (a [(o [("href", (s "coaps://mylamp.example.com/oh")),
    ("cov:methodName", (s "GET")), ("subprotocol", (s "cov:observe"))])]))]))]))])

/-- Example data `ex68b`: the JSON of the document at lines 4628-4696 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex68b : Json := (o [("@context", (a [(s "https://www.w3.org/2022/wot/td/v1.1"), (o [("cov",
    (s "http://www.example.org/coap-binding#"))])])), ("id",
    (s "urn:uuid:bd472149-0b41-4dc9-80c0-977f39dc7e77")), ("title", (s "MyLampThing")),
    ("description", (s "MyLampThing uses JSON serialization")), ("securityDefinitions",
    (o [("psk_sc", (o [("scheme", (s "psk"))]))])), ("security", (a [(s "psk_sc")])), ("properties",
    (o [("status", (o [("description", (s "Shows the current status of the lamp")), ("type",
    (s "string")), ("forms", (a [(o [("op", (s "readproperty")), ("href",
    (s "coaps://mylamp.example.com/status")), ("cov:methodName", (s "GET")), ("contentType",
    (s "application/json"))])])), ("observable", (b false)), ("readOnly", (b true))]))])),
    ("actions", (o [("toggle", (o [("description", (s "Turn on or off the lamp")), ("forms",
    (a [(o [("href", (s "coaps://mylamp.example.com/toggle")), ("cov:methodName", (s "POST")),
    ("op", (s "invokeaction")), ("contentType", (s "application/json"))])])), ("safe", (b false)),
    ("idempotent", (b false))]))])), ("events", (o [("overheating", (o [("description",
    (s "Lamp reaches a critical temperature (overheating)")), ("data", (o [("type",
    (s "string"))])), ("forms", (a [(o [("href", (s "coaps://mylamp.example.com/oh")),
    ("subprotocol", (s "cov:observe")), ("op", (a [(s "subscribeevent"), (s "unsubscribeevent")])),
    ("contentType", (s "application/json"))])]))]))]))])

/-- Example data `ex69a`: the JSON of the document at lines 4715-4740 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex69a : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("title",
    (s "MyIlluminanceSensor")), ("id", (s "urn:uuid:9489991a-7622-45b6-8437-f858b59835d4")),
    ("securityDefinitions", (o [("nosec_sc", (o [("scheme", (s "nosec"))]))])), ("security",
    (a [(s "nosec_sc")])), ("events", (o [("illuminance", (o [("data", (o [("type",
    (s "integer"))])), ("forms", (a [(o [("href", (s "mqtt://192.168.1.187:1883/illuminance")),
    ("contentType", (s "text/plain"))])]))]))]))])

/-- Example data `ex69b`: the JSON of the document at lines 4741-4767 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex69b : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("title",
    (s "MyIlluminanceSensor")), ("id", (s "urn:uuid:9489991a-7622-45b6-8437-f858b59835d4")),
    ("securityDefinitions", (o [("nosec_sc", (o [("scheme", (s "nosec"))]))])), ("security",
    (a [(s "nosec_sc")])), ("events", (o [("illuminance", (o [("data", (o [("type",
    (s "integer"))])), ("forms", (a [(o [("href", (s "mqtt://192.168.1.187:1883/illuminance")),
    ("contentType", (s "text/plain")), ("op", (a [(s "subscribeevent"),
    (s "unsubscribeevent")]))])]))]))]))])

/-- Example data `ex70a`: the JSON of the document at lines 4790-4845 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex70a : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:4778f80a-4c78-4cbb-a0e4-fa37b7d748df")), ("title", (s "WebhookThing")),
    ("description", (s "Webhook-based Event with subscription and unsubscribe form.")),
    ("securityDefinitions", (o [("nosec_sc", (o [("scheme", (s "nosec"))]))])), ("security",
    (a [(s "nosec_sc")])), ("events", (o [("temperature", (o [("description",
    (s "Provides periodic temperature value updates.")), ("subscription", (o [("type",
    (s "object")), ("properties", (o [("callbackURL", (o [("type", (s "string")), ("format",
    (s "uri")), ("description",
    (s "Callback URL provided by subscriber for Webhook notifications.")), ("writeOnly",
    (b true))])), ("subscriptionID", (o [("type", (s "string")), ("description",
    (s "Unique subscription ID for cancellation provided by WebhookThing.")), ("readOnly",
    (b true))]))]))])), ("data", (o [("type", (s "number")), ("description",
    (s "Latest temperature value that is sent to the callback URL."))])), ("cancellation",
    (o [("type", (s "object")), ("properties", (o [("subscriptionID", (o [("type", (s "integer")),
    ("description", (s "Required subscription ID to cancel subscription.")), ("writeOnly",
    (b true))]))]))])), ("forms", (a [(o [("op", (s "subscribeevent")), ("href",
    (s "http://192.168.0.124:8080/events/temp/subscribe")), ("contentType", (s "application/json")),
    ("htv:methodName", (s "POST"))]), (o [("op", (s "unsubscribeevent")), ("href",
    (s "http://192.168.0.124:8080/events/temp/cancel")), ("htv:methodName", (s "POST"))])]))]))]))])

/-- Example data `ex70b`: the JSON of the document at lines 4846-4894 of the saved text td11.txt
(snippet comments `// ...` and `/*...*/` removed). -/
def ex70b : Json := (o [("@context", (s "https://www.w3.org/2022/wot/td/v1.1")), ("id",
    (s "urn:uuid:3c1b4716-247f-4cda-ba53-d3307ac6feb0")), ("title", (s "WebhookThing")),
    ("description", (s "Webhook-based Event with subscription and unsubscribe form.")),
    ("securityDefinitions", (o [("nosec_sc", (o [("scheme", (s "nosec"))]))])), ("security",
    (a [(s "nosec_sc")])), ("events", (o [("temperature", (o [("description",
    (s "Provides periodic temperature value updates.")), ("subscription", (o [("type",
    (s "object")), ("properties", (o [("callbackURL", (o [("type", (s "string")), ("format",
    (s "uri")), ("description",
    (s "Callback URL provided by subscriber for Webhook notifications.")), ("writeOnly",
    (b true))])), ("subscriptionID", (o [("type", (s "string")), ("description",
    (s "Unique subscription ID for cancellation provided by WebhookThing.")), ("readOnly",
    (b true))]))]))])), ("data", (o [("type", (s "number")), ("description",
    (s "Latest temperature value that is sent to the callback URL."))])), ("uriVariables",
    (o [("subscriptionID", (o [("type", (s "string"))]))])), ("forms", (a [(o [("op",
    (s "subscribeevent")), ("href", (s "http://192.168.0.124:8080/events/temp/subscribe")),
    ("contentType", (s "application/json")), ("htv:methodName", (s "POST"))]), (o [("op",
    (s "unsubscribeevent")), ("href", (s "http://192.168.0.124:8080/events/temp/{subscriptionID}")),
    ("htv:methodName", (s "DELETE"))])]))]))]))])

end Owl2Verify.SemWeb.Full.WotTd
