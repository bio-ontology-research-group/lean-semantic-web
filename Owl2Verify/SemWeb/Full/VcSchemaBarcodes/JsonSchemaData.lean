import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchemaData

  The JSON examples of Verifiable Credentials JSON Schema (CR Draft, 4 February 2025), pasted
  verbatim from the saved document as lists of raw string literals, one per line, (Examples 1-6, 8-19 and the fixed
  `credentialSchema` value of section 2.2; Example 7 is YAML and is not included because YAML
  parsing is a parameter).  For the examples with JWT tabs, only the `application/vc+ld+json`
  tab is used.  Each JSON example is also given as a Lean term (`exNJ`); `JsonSchemaChecks`
  proves that parsing the verbatim text yields exactly that term, and the other checks use the
  terms.  The checks are in `JsonSchemaChecks`.
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema.Data

open Owl2Verify.SemWeb.Full.VcSchemaBarcodes

/-- Verbatim text of ex1, line by line (saved document, lines 269-286 of the text dump). -/
def ex1 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3732","#,
  r#"  "type": ["VerifiableCredential", "EmailCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:ebfeb1f712ebc6f1c276e12ec21","#,
  r#"    "emailAddress": "subject@example.com""#,
  r#"  },"#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://example.com/schemas/email.json","#,
  r#"    "type": "JsonSchema""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex2, line by line (saved document, lines 327-347 of the text dump). -/
def ex2 : List String := [
  r#"{"#,
  r#"  "$id": "https://example.com/schemas/email.json","#,
  r#"  "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"  "title": "EmailCredential","#,
  r#"  "description": "EmailCredential using JsonSchema","#,
  r#"  "type": "object","#,
  r#"  "properties": {"#,
  r#"    "credentialSubject": {"#,
  r#"      "type": "object","#,
  r#"      "properties": {"#,
  r#"        "emailAddress": {"#,
  r#"          "type": "string","#,
  r#"          "format": "email""#,
  r#"        }"#,
  r#"      },"#,
  r#"      "required": ["#,
  r#"        "emailAddress""#,
  r#"      ]"#,
  r#"    }"#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex3, line by line (saved document, lines 386-403 of the text dump). -/
def ex3 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3733","#,
  r#"  "type": ["VerifiableCredential", "ExampleEmailCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:ebfeb1f712ebc6f1c276e12ec21","#,
  r#"    "emailAddress": "subject@example.com""#,
  r#"  },"#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://example.com/credentials/3734","#,
  r#"    "type": "JsonSchemaCredential""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex4, line by line (saved document, lines 450-487 of the text dump). -/
def ex4 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"      "https://www.w3.org/ns/credentials/v2","#,
  r#"      "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3734","#,
  r#"  "type": ["VerifiableCredential", "JsonSchemaCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://www.w3.org/ns/credentials/json-schema/v2.json","#,
  r#"    "type": "JsonSchema","#,
  r#"    "digestSRI": "sha384-S57yQDg1MTzF56Oi9DbSQ14u7jBy0RDdx0YbeV7shwhCS88G8SCXeFq82PafhCrW""#,
  r#"  },"#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "https://example.com/schemas/email-credential-schema.json","#,
  r#"    "type": "JsonSchema","#,
  r#"    "jsonSchema": {"#,
  r#"        "$id": "https://example.com/schemas/email-credential-schema.json","#,
  r#"        "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"        "title": "EmailCredential","#,
  r#"        "description": "EmailCredential using JsonSchemaCredential","#,
  r#"        "type": "object","#,
  r#"        "properties": {"#,
  r#"          "credentialSubject": {"#,
  r#"            "type": "object","#,
  r#"            "properties": {"#,
  r#"              "emailAddress": {"#,
  r#"                "type": "string","#,
  r#"                "format": "email""#,
  r#"              }"#,
  r#"            },"#,
  r#"            "required": ["emailAddress"]"#,
  r#"          }"#,
  r#"        }"#,
  r#"    }"#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex5, line by line (saved document, lines 563-600 of the text dump). -/
def ex5 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"      "https://www.w3.org/ns/credentials/v2","#,
  r#"      "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3734","#,
  r#"  "type": ["VerifiableCredential", "JsonSchemaCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://www.w3.org/ns/credentials/json-schema/v2.json","#,
  r#"    "type": "JsonSchema","#,
  r#"  },"#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "https://example.com/schemas/favorite-color-schema.json","#,
  r#"    "type": "JsonSchema","#,
  r#"     "jsonSchema": {"#,
  r#"      "$id": "https://example.com/schemas/favorite-color-schema.json","#,
  r#"      "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"      "title": "Favorite Color Schema","#,
  r#"      "description": "Favorite Color using JsonSchemaCredential","#,
  r#"      "type": "object","#,
  r#"      "properties": {"#,
  r#"        "credentialSubject": {"#,
  r#"          "type": "object","#,
  r#"          "properties": {"#,
  r#"            "favoriteColor": {"#,
  r#"              "type": "string""#,
  r#"              "enum": ["red", "orange", "green", "blue", "yellow", "purple"]"#,
  r#"            }"#,
  r#"          },"#,
  r#"          "required": ["favoriteColor"]"#,
  r#"        }"#,
  r#"      }"#,
  r#"    }"#,
  r#""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex6, line by line (saved document, lines 605-626 of the text dump). -/
def ex6 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"      "https://www.w3.org/ns/credentials/v2","#,
  r#"      "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3734","#,
  r#"  "type": ["VerifiableCredential", "JsonSchemaCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://www.w3.org/ns/credentials/json-schema/v2.json","#,
  r#"    "type": "JsonSchema","#,
  r#"  },"#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "https://example.com/schemas/favorite-color-schema.json","#,
  r#"    "type": "JsonSchema","#,
  r#"     "jsonSchema": {"#,
  r#"      "$ref": "https://example.com/schemas/favorite-color-schema.json""#,
  r#"    }"#,
  r#""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of fixedCS, line by line (saved document, lines 360-364 of the text dump). -/
def fixedCS : List String := [
  r#"{"#,
  r#"  "id": "https://www.w3.org/ns/credentials/json-schema/v2.json","#,
  r#"  "type": "JsonSchema","#,
  r#"  "digestSRI": "sha384-S57yQDg1MTzF56Oi9DbSQ14u7jBy0RDdx0YbeV7shwhCS88G8SCXeFq82PafhCrW""#,
  r#"}"#]

/-- Verbatim text of ex8, line by line (saved document, lines 778-796 of the text dump). -/
def ex8 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3733","#,
  r#"  "type": ["VerifiableCredential", "EmailCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:ebfeb1f712ebc6f1c276e12ec21","#,
  r#"    "emailAddress": "subject@example.com""#,
  r#"  },"#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://example.com/schemas/email.json","#,
  r#"    "type": "JsonSchema","#,
  r#"    "digestSRI": "sha384-dNwyy/Zs/YjPor8aoOgnaCqb+PH24QcNFxbxM1XoBOxdbgnpQcVaGYH8QunXww2U""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex9, line by line (saved document, lines 850-868 of the text dump). -/
def ex9 : List String := [
  r#"{"#,
  r#"  "$id": "https://example.com/schemas/email.json","#,
  r#"  "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"  "title": "EmailCredential","#,
  r#"  "description": "EmailCredential using JsonSchema","#,
  r#"  "type": "object","#,
  r#"  "properties": {"#,
  r#"    "credentialSubject": {"#,
  r#"      "type": "object","#,
  r#"      "properties": {"#,
  r#"        "emailAddress": {"#,
  r#"          "type": "string","#,
  r#"          "format": "email""#,
  r#"        }"#,
  r#"      },"#,
  r#"      "required": ["emailAddress"]"#,
  r#"    }"#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex10, line by line (saved document, lines 878-895 of the text dump). -/
def ex10 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3732","#,
  r#"  "type": ["VerifiableCredential", "EmailCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:ebfeb1f712ebc6f1c276e12ec21","#,
  r#"    "emailAddress": "subject@example.com""#,
  r#"  },"#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://example.com/schemas/email.json","#,
  r#"    "type": "JsonSchema""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex11, line by line (saved document, lines 943-960 of the text dump). -/
def ex11 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3732","#,
  r#"  "type": ["VerifiableCredential", "EmailCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:ebfeb1f712ebc6f1c276e12ec21","#,
  r#"    "emailAddress": "not an email""#,
  r#"  },"#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://example.com/schemas/email.json","#,
  r#"    "type": "JsonSchema""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex12, line by line (saved document, lines 1003-1023 of the text dump). -/
def ex12 : List String := [
  r#"{"#,
  r#"  "$id": "https://example.com/schemas/email.json","#,
  r#"  "$schema": "https://json-schema.org/draft/2019-09/schema","#,
  r#"  "title": "EmailCredential","#,
  r#"  "description": "EmailCredential using JsonSchema","#,
  r#"  "type": "object","#,
  r#"  "properties": {"#,
  r#"    "credentialSubject": {"#,
  r#"      "type": "object","#,
  r#"      "properties": {"#,
  r#"        "emailAddress": {"#,
  r#"          "type": "string","#,
  r#"          "format": "email""#,
  r#"        }"#,
  r#"      },"#,
  r#"      "required": ["#,
  r#"        "emailAddress""#,
  r#"      ]"#,
  r#"    }"#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex13, line by line (saved document, lines 1031-1048 of the text dump). -/
def ex13 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/3732","#,
  r#"  "type": ["VerifiableCredential", "EmailCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:ebfeb1f712ebc6f1c276e12ec21","#,
  r#"    "emailAddress": "not an email""#,
  r#"  },"#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://example.com/schemas/email.json","#,
  r#"    "type": "JsonSchema""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex14, line by line (saved document, lines 1102-1117 of the text dump). -/
def ex14 : List String := [
  r#"{"#,
  r#"  "$id": "validuntil-and-evidence-schema","#,
  r#"  "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"  "title": "Example validUntil and evidence schema","#,
  r#"  "description": "Schema requiring validUntil and evidence properties","#,
  r#"  "type": "object","#,
  r#"  "properties": {"#,
  r#"    "validUntil": {"#,
  r#"      "type": "object""#,
  r#"    },"#,
  r#"    "evidence": {"#,
  r#"      "type": "object""#,
  r#"    }"#,
  r#"  },"#,
  r#"  "required": ["validUntil", "evidence"]"#,
  r#"}"#]

/-- Verbatim text of ex15, line by line (saved document, lines 1131-1160 of the text dump). -/
def ex15 : List String := [
  r#"{"#,
  r#"  "$id": "name-schema","#,
  r#"  "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"  "title": "Name schema","#,
  r#"  "description": "A schema capturing a human name","#,
  r#"  "type": "object","#,
  r#"  "properties": {"#,
  r#"    "credentialSubject": {"#,
  r#"      "type": "object","#,
  r#"      "properties": {"#,
  r#"        "name": {"#,
  r#"          "type": "object","#,
  r#"          "properties": {"#,
  r#"            "firstName": {"#,
  r#"              "type": "string""#,
  r#"            },"#,
  r#"            "lastName": {"#,
  r#"              "type": "string""#,
  r#"            },"#,
  r#"            "additionalProperties": false"#,
  r#"          },"#,
  r#"          "required": ["#,
  r#"            "firstName","#,
  r#"            "lastName""#,
  r#"          ]"#,
  r#"        }"#,
  r#"      }"#,
  r#"    }"#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex16, line by line (saved document, lines 1197-1257 of the text dump). -/
def ex16 : List String := [
  r#"{"#,
  r#"  "allOf": ["#,
  r#"    {"#,
  r#"      "$ref": "https://raw.githubusercontent.com/w3c/vc-data-model/main/schema/verifiable-credential/verifiable-credential-schema.json""#,
  r#"    },"#,
  r#"    {"#,
  r#"      "$id": "name-schema","#,
  r#"      "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"      "title": "Name schema","#,
  r#"      "description": "A schema capturing a human name","#,
  r#"      "type": "object","#,
  r#"      "properties": {"#,
  r#"        "credentialSubject": {"#,
  r#"          "type": "object","#,
  r#"          "properties": {"#,
  r#"            "name": {"#,
  r#"              "type": "object","#,
  r#"              "properties": {"#,
  r#"                "firstName": {"#,
  r#"                  "type": "string""#,
  r#"                },"#,
  r#"                "lastName": {"#,
  r#"                  "type": "string""#,
  r#"                },"#,
  r#"                "additionalProperties": false"#,
  r#"              },"#,
  r#"              "required": ["#,
  r#"                "firstName","#,
  r#"                "lastName""#,
  r#"              ]"#,
  r#"            }"#,
  r#"          }"#,
  r#"        }"#,
  r#"      }"#,
  r#"    },"#,
  r#"    {"#,
  r#"      "$id": "email-schema-1.0","#,
  r#"      "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"      "title": "Email schema","#,
  r#"      "description": "A schema requiring an email address.","#,
  r#"      "type": "object","#,
  r#"      "properties": {"#,
  r#"        "credentialSubject": {"#,
  r#"          "type": "object","#,
  r#"          "properties": {"#,
  r#"            "email": {"#,
  r#"              "type": "object","#,
  r#"              "properties": {"#,
  r#"                "emailAddress": {"#,
  r#"                  "type": "string","#,
  r#"                  "format": "email""#,
  r#"                }"#,
  r#"              },"#,
  r#"              "required": ["emailAddress"]"#,
  r#"            }"#,
  r#"          }"#,
  r#"        }"#,
  r#"      }"#,
  r#"    }"#,
  r#"  ]"#,
  r#"}"#]

/-- Verbatim text of ex17, line by line (saved document, lines 1267-1282 of the text dump). -/
def ex17 : List String := [
  r#"{"#,
  r#"    "@context": ["https://www.w3.org/ns/credentials/v2"],"#,
  r#"    "id": "4995c86c-851f-43a6-9dd2-03dc891091fd","#,
  r#"    "type": ["VerifiableCredential"],"#,
  r#"    "issuer": "did:example:1234","#,
  r#"    "validFrom": "2023-01-01T05:05:05Z","#,
  r#"    "credentialSubject": {"#,
  r#"        "firstName": "Alice","#,
  r#"        "lastName": "Bobertson","#,
  r#"        "emailAddress": "alice@bobertson.com""#,
  r#"    },"#,
  r#"    "credentialSchema": {"#,
  r#"        "id": "multiple-credential-schema-test","#,
  r#"        "type": "JsonSchemaCredential""#,
  r#"    }"#,
  r#"}"#]

/-- Verbatim text of ex18, line by line (saved document, lines 1346-1363 of the text dump). -/
def ex18 : List String := [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://www.w3.org/ns/credentials/examples/v2""#,
  r#"  ],"#,
  r#"  "id": "https://example.com/credentials/email-credential","#,
  r#"  "type": ["VerifiableCredential", "EmailCredential"],"#,
  r#"  "issuer": "https://example.com/issuers/14","#,
  r#"  "issuanceDate": "2010-01-01T19:23:24Z","#,
  r#"  "credentialSubject": {"#,
  r#"    "id": "did:example:ebfeb1f712ebc6f1c276e12ec21","#,
  r#"    "emailAddress": "tester@example.com""#,
  r#"  },"#,
  r#"  "credentialSchema": {"#,
  r#"    "id": "https://example.org/examples/email.json","#,
  r#"    "type": "JsonSchema""#,
  r#"  }"#,
  r#"}"#]

/-- Verbatim text of ex19, line by line (saved document, lines 1402-1422 of the text dump). -/
def ex19 : List String := [
  r#"{"#,
  r#"  "$id": "https://example.com/schemas/email.json","#,
  r#"  "$schema": "https://json-schema.org/draft/2020-12/schema","#,
  r#"  "title": "Email Credential","#,
  r#"  "description": "Email Credential Schema for usage in JsonSchema","#,
  r#"  "type": "object","#,
  r#"  "properties": {"#,
  r#"    "credentialSubject": {"#,
  r#"      "type": "object","#,
  r#"      "properties": {"#,
  r#"        "emailAddress": {"#,
  r#"          "type": "string","#,
  r#"          "format": "email""#,
  r#"        }"#,
  r#"      },"#,
  r#"      "required": ["#,
  r#"        "emailAddress""#,
  r#"      ]"#,
  r#"    }"#,
  r#"  }"#,
  r#"}"#]

/-- ex1 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex1J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "https://example.com/credentials/3732"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "EmailCredential"]),
    ("issuer", .str "https://example.com/issuers/14"),
    ("issuanceDate", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("emailAddress", .str "subject@example.com")]),
    ("credentialSchema", .obj [
      ("id", .str "https://example.com/schemas/email.json"),
      ("type", .str "JsonSchema")])]

/-- ex2 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex2J : Json :=
  .obj [
    ("$id", .str "https://example.com/schemas/email.json"),
    ("$schema", .str "https://json-schema.org/draft/2020-12/schema"),
    ("title", .str "EmailCredential"),
    ("description", .str "EmailCredential using JsonSchema"),
    ("type", .str "object"),
    ("properties", .obj [
      ("credentialSubject", .obj [
        ("type", .str "object"),
        ("properties", .obj [
          ("emailAddress", .obj [
            ("type", .str "string"),
            ("format", .str "email")])]),
        ("required", .arr [
          .str "emailAddress"])])])]

/-- ex3 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex3J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "https://example.com/credentials/3733"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "ExampleEmailCredential"]),
    ("issuer", .str "https://example.com/issuers/14"),
    ("issuanceDate", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("emailAddress", .str "subject@example.com")]),
    ("credentialSchema", .obj [
      ("id", .str "https://example.com/credentials/3734"),
      ("type", .str "JsonSchemaCredential")])]

/-- ex4 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex4J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "https://example.com/credentials/3734"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "JsonSchemaCredential"]),
    ("issuer", .str "https://example.com/issuers/14"),
    ("issuanceDate", .str "2010-01-01T19:23:24Z"),
    ("credentialSchema", .obj [
      ("id", .str "https://www.w3.org/ns/credentials/json-schema/v2.json"),
      ("type", .str "JsonSchema"),
      ("digestSRI", .str "sha384-S57yQDg1MTzF56Oi9DbSQ14u7jBy0RDdx0YbeV7shwhCS88G8SCXeFq82PafhCrW")]),
    ("credentialSubject", .obj [
      ("id", .str "https://example.com/schemas/email-credential-schema.json"),
      ("type", .str "JsonSchema"),
      ("jsonSchema", .obj [
        ("$id", .str "https://example.com/schemas/email-credential-schema.json"),
        ("$schema", .str "https://json-schema.org/draft/2020-12/schema"),
        ("title", .str "EmailCredential"),
        ("description", .str "EmailCredential using JsonSchemaCredential"),
        ("type", .str "object"),
        ("properties", .obj [
          ("credentialSubject", .obj [
            ("type", .str "object"),
            ("properties", .obj [
              ("emailAddress", .obj [
                ("type", .str "string"),
                ("format", .str "email")])]),
            ("required", .arr [
              .str "emailAddress"])])])])])]

/-- fixedCS as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def fixedCSJ : Json :=
  .obj [
    ("id", .str "https://www.w3.org/ns/credentials/json-schema/v2.json"),
    ("type", .str "JsonSchema"),
    ("digestSRI", .str "sha384-S57yQDg1MTzF56Oi9DbSQ14u7jBy0RDdx0YbeV7shwhCS88G8SCXeFq82PafhCrW")]

/-- ex8 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex8J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "https://example.com/credentials/3733"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "EmailCredential"]),
    ("issuer", .str "https://example.com/issuers/14"),
    ("issuanceDate", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("emailAddress", .str "subject@example.com")]),
    ("credentialSchema", .obj [
      ("id", .str "https://example.com/schemas/email.json"),
      ("type", .str "JsonSchema"),
      ("digestSRI", .str "sha384-dNwyy/Zs/YjPor8aoOgnaCqb+PH24QcNFxbxM1XoBOxdbgnpQcVaGYH8QunXww2U")])]

/-- ex9 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex9J : Json :=
  .obj [
    ("$id", .str "https://example.com/schemas/email.json"),
    ("$schema", .str "https://json-schema.org/draft/2020-12/schema"),
    ("title", .str "EmailCredential"),
    ("description", .str "EmailCredential using JsonSchema"),
    ("type", .str "object"),
    ("properties", .obj [
      ("credentialSubject", .obj [
        ("type", .str "object"),
        ("properties", .obj [
          ("emailAddress", .obj [
            ("type", .str "string"),
            ("format", .str "email")])]),
        ("required", .arr [
          .str "emailAddress"])])])]

/-- ex10 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex10J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "https://example.com/credentials/3732"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "EmailCredential"]),
    ("issuer", .str "https://example.com/issuers/14"),
    ("issuanceDate", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("emailAddress", .str "subject@example.com")]),
    ("credentialSchema", .obj [
      ("id", .str "https://example.com/schemas/email.json"),
      ("type", .str "JsonSchema")])]

/-- ex11 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex11J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "https://example.com/credentials/3732"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "EmailCredential"]),
    ("issuer", .str "https://example.com/issuers/14"),
    ("issuanceDate", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("emailAddress", .str "not an email")]),
    ("credentialSchema", .obj [
      ("id", .str "https://example.com/schemas/email.json"),
      ("type", .str "JsonSchema")])]

/-- ex12 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex12J : Json :=
  .obj [
    ("$id", .str "https://example.com/schemas/email.json"),
    ("$schema", .str "https://json-schema.org/draft/2019-09/schema"),
    ("title", .str "EmailCredential"),
    ("description", .str "EmailCredential using JsonSchema"),
    ("type", .str "object"),
    ("properties", .obj [
      ("credentialSubject", .obj [
        ("type", .str "object"),
        ("properties", .obj [
          ("emailAddress", .obj [
            ("type", .str "string"),
            ("format", .str "email")])]),
        ("required", .arr [
          .str "emailAddress"])])])]

/-- ex13 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex13J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "https://example.com/credentials/3732"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "EmailCredential"]),
    ("issuer", .str "https://example.com/issuers/14"),
    ("issuanceDate", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("emailAddress", .str "not an email")]),
    ("credentialSchema", .obj [
      ("id", .str "https://example.com/schemas/email.json"),
      ("type", .str "JsonSchema")])]

/-- ex14 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex14J : Json :=
  .obj [
    ("$id", .str "validuntil-and-evidence-schema"),
    ("$schema", .str "https://json-schema.org/draft/2020-12/schema"),
    ("title", .str "Example validUntil and evidence schema"),
    ("description", .str "Schema requiring validUntil and evidence properties"),
    ("type", .str "object"),
    ("properties", .obj [
      ("validUntil", .obj [
        ("type", .str "object")]),
      ("evidence", .obj [
        ("type", .str "object")])]),
    ("required", .arr [
      .str "validUntil",
      .str "evidence"])]

/-- ex15 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex15J : Json :=
  .obj [
    ("$id", .str "name-schema"),
    ("$schema", .str "https://json-schema.org/draft/2020-12/schema"),
    ("title", .str "Name schema"),
    ("description", .str "A schema capturing a human name"),
    ("type", .str "object"),
    ("properties", .obj [
      ("credentialSubject", .obj [
        ("type", .str "object"),
        ("properties", .obj [
          ("name", .obj [
            ("type", .str "object"),
            ("properties", .obj [
              ("firstName", .obj [
                ("type", .str "string")]),
              ("lastName", .obj [
                ("type", .str "string")]),
              ("additionalProperties", .bool false)]),
            ("required", .arr [
              .str "firstName",
              .str "lastName"])])])])])]

/-- ex16 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex16J : Json :=
  .obj [
    ("allOf", .arr [
      .obj [
        ("$ref", .str "https://raw.githubusercontent.com/w3c/vc-data-model/main/schema/verifiable-credential/verifiable-credential-schema.json")],
      .obj [
        ("$id", .str "name-schema"),
        ("$schema", .str "https://json-schema.org/draft/2020-12/schema"),
        ("title", .str "Name schema"),
        ("description", .str "A schema capturing a human name"),
        ("type", .str "object"),
        ("properties", .obj [
          ("credentialSubject", .obj [
            ("type", .str "object"),
            ("properties", .obj [
              ("name", .obj [
                ("type", .str "object"),
                ("properties", .obj [
                  ("firstName", .obj [
                    ("type", .str "string")]),
                  ("lastName", .obj [
                    ("type", .str "string")]),
                  ("additionalProperties", .bool false)]),
                ("required", .arr [
                  .str "firstName",
                  .str "lastName"])])])])])],
      .obj [
        ("$id", .str "email-schema-1.0"),
        ("$schema", .str "https://json-schema.org/draft/2020-12/schema"),
        ("title", .str "Email schema"),
        ("description", .str "A schema requiring an email address."),
        ("type", .str "object"),
        ("properties", .obj [
          ("credentialSubject", .obj [
            ("type", .str "object"),
            ("properties", .obj [
              ("email", .obj [
                ("type", .str "object"),
                ("properties", .obj [
                  ("emailAddress", .obj [
                    ("type", .str "string"),
                    ("format", .str "email")])]),
                ("required", .arr [
                  .str "emailAddress"])])])])])]])]

/-- ex17 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex17J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2"]),
    ("id", .str "4995c86c-851f-43a6-9dd2-03dc891091fd"),
    ("type", .arr [
      .str "VerifiableCredential"]),
    ("issuer", .str "did:example:1234"),
    ("validFrom", .str "2023-01-01T05:05:05Z"),
    ("credentialSubject", .obj [
      ("firstName", .str "Alice"),
      ("lastName", .str "Bobertson"),
      ("emailAddress", .str "alice@bobertson.com")]),
    ("credentialSchema", .obj [
      ("id", .str "multiple-credential-schema-test"),
      ("type", .str "JsonSchemaCredential")])]

/-- ex18 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex18J : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "https://example.com/credentials/email-credential"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "EmailCredential"]),
    ("issuer", .str "https://example.com/issuers/14"),
    ("issuanceDate", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("emailAddress", .str "tester@example.com")]),
    ("credentialSchema", .obj [
      ("id", .str "https://example.org/examples/email.json"),
      ("type", .str "JsonSchema")])]

/-- ex19 as a Lean term (`…J`, checked equal to the parse of the verbatim text in `JsonSchemaChecks`). -/
def ex19J : Json :=
  .obj [
    ("$id", .str "https://example.com/schemas/email.json"),
    ("$schema", .str "https://json-schema.org/draft/2020-12/schema"),
    ("title", .str "Email Credential"),
    ("description", .str "Email Credential Schema for usage in JsonSchema"),
    ("type", .str "object"),
    ("properties", .obj [
      ("credentialSubject", .obj [
        ("type", .str "object"),
        ("properties", .obj [
          ("emailAddress", .obj [
            ("type", .str "string"),
            ("format", .str "email")])]),
        ("required", .arr [
          .str "emailAddress"])])])]

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema.Data
