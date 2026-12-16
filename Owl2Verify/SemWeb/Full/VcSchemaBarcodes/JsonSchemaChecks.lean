import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchemaData
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchemaChecks

  Checks of the Verifiable Credentials JSON Schema translation against the document's own
  examples (pasted verbatim in `JsonSchemaData`).  Expected values come from the document's
  text: "Validation ... yields a Success result" (Example 10), "... a Failure result"
  (Example 11), "an example of an Indeterminate evaluation" (Examples 12-13), the fixed
  `credentialSchema` value of 2.2, and the MUSTs of sections 2-4.

  The parameters are instantiated with simple stand-ins (`envT`): URL = starts with
  `https://` or `http://`; every string is a URI-reference and a canonical locale; a schema is
  valid for a version iff its `$schema` is the 2020-12 URI; a credential conforms iff its
  type includes `VerifiableCredential`.  These stand-ins are stated here and nowhere claimed
  to be the delegated specifications.
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema.Checks

open Owl2Verify.SemWeb.Full.VcSchemaBarcodes
open Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema
open Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema.Data

/-- Stand-in URL syntax. -/
def isUrlT (s : String) : Bool :=
  s.startsWith "https://" || s.startsWith "http://"

/-- Stand-in parameters (see the module comment). -/
def envT : Env where
  isUrl := isUrlT
  isUriReference := fun _ => true
  isCanonicalLocale := fun _ => true
  isValidSchemaFor := fun v _ => v == draft202012
  isConformingVc := fun vc => vc.hasType "VerifiableCredential"
  vcIdOk := fun _ => true

/-- Parsed example (`null` if the text is not JSON). -/
def J (s : String) : Json := (Json.parse s).getD .null

/-! ## The examples are JSON (or not) -/

/-- Example 1: the verbatim text parses to `ex1J`. -/
theorem ex1_parse : Json.parsesToL ex1 ex1J = true := by decide +kernel

/-- Example 2: the verbatim text parses to `ex2J`. -/
theorem ex2_parse : Json.parsesToL ex2 ex2J = true := by decide +kernel

/-- Example 3: the verbatim text parses to `ex3J`. -/
theorem ex3_parse : Json.parsesToL ex3 ex3J = true := by decide +kernel

/-- Example 4: the verbatim text parses to `ex4J`. -/
theorem ex4_parse : Json.parsesToL ex4 ex4J = true := by decide +kernel

/-- Example 8: the verbatim text parses to `ex8J`. -/
theorem ex8_parse : Json.parsesToL ex8 ex8J = true := by decide +kernel

/-- Example 9: the verbatim text parses to `ex9J`. -/
theorem ex9_parse : Json.parsesToL ex9 ex9J = true := by decide +kernel

/-- Example 10: the verbatim text parses to `ex10J`. -/
theorem ex10_parse : Json.parsesToL ex10 ex10J = true := by decide +kernel

/-- Example 11: the verbatim text parses to `ex11J`. -/
theorem ex11_parse : Json.parsesToL ex11 ex11J = true := by decide +kernel

/-- Example 12: the verbatim text parses to `ex12J`. -/
theorem ex12_parse : Json.parsesToL ex12 ex12J = true := by decide +kernel

/-- Example 13: the verbatim text parses to `ex13J`. -/
theorem ex13_parse : Json.parsesToL ex13 ex13J = true := by decide +kernel

/-- Example 14: the verbatim text parses to `ex14J`. -/
theorem ex14_parse : Json.parsesToL ex14 ex14J = true := by decide +kernel

/-- Example 15: the verbatim text parses to `ex15J`. -/
theorem ex15_parse : Json.parsesToL ex15 ex15J = true := by decide +kernel

/-- Example 16: the verbatim text parses to `ex16J`. -/
theorem ex16_parse : Json.parsesToL ex16 ex16J = true := by decide +kernel

/-- Example 17: the verbatim text parses to `ex17J`. -/
theorem ex17_parse : Json.parsesToL ex17 ex17J = true := by decide +kernel

/-- Example 18: the verbatim text parses to `ex18J`. -/
theorem ex18_parse : Json.parsesToL ex18 ex18J = true := by decide +kernel

/-- Example 19: the verbatim text parses to `ex19J`. -/
theorem ex19_parse : Json.parsesToL ex19 ex19J = true := by decide +kernel

/-- Observation 1: Examples 5 and 6 are not JSON (Example 5: a trailing comma after
`"type": "JsonSchema",` and a missing comma after `"type": "string"`; Example 6: the same
trailing comma). -/
theorem ex5_ex6_not_json : Json.wellFormedL ex5 = false ∧ Json.wellFormedL ex6 = false := by
  decide +kernel

/-- 2.2: the fixed `credentialSchema` value, as displayed, is the value encoded in
`fixedCredentialSchema`. -/
theorem fixedCS_parses : Json.parsesToL fixedCS fixedCredentialSchema = true := by
  decide +kernel

/-! ## 2.1 JsonSchema -/

/-- Example 1: one `credentialSchema` entry, well formed, of kind JsonSchema. -/
theorem ex1_entry :
    (credentialSchemas ex1J).length = 1 ∧
    (credentialSchemas ex1J).all (entryWF envT) = true ∧
    ((credentialSchemas ex1J).map entryKind) = [some .jsonSchema] := by
  decide +kernel

/-- Example 2 meets the section 3.1 MUSTs and the title/description recommendation; its `$id`
matches Example 1's `credentialSchema.id` (3.1.1 RECOMMENDED); `lang` and `dir` take their
defaults `und` and `auto`. -/
theorem ex2_schema :
    schemaDocWF envT ex2J = true ∧ titleDescRecommended ex2J = true ∧
    ((credentialSchemas ex1J).all (fun e => idRecommended envT e ex2J)) = true ∧
    effectiveLang ex2J = "und" ∧ effectiveDir ex2J = .auto := by
  decide +kernel

/-- 2.1: dereferencing Example 1's schema id gives Example 2, a valid 2020-12 schema. -/
theorem ex1_deref :
    (credentialSchemas ex1J).all
      (jsonSchemaDerefOk envT (fun u => if u == "https://example.com/schemas/email.json"
                                        then some ex2J else none)) = true := by
  decide +kernel

/-! ## 2.2 JsonSchemaCredential -/

/-- Example 3 references a JsonSchemaCredential. -/
theorem ex3_entry :
    ((credentialSchemas ex3J).map entryKind) = [some .jsonSchemaCredential] ∧
    (credentialSchemas ex3J).all (entryWF envT) = true := by
  decide +kernel

/-- Example 4 meets every condition of 2.2, and is what Example 3's entry dereferences to. -/
theorem ex4_schemaCredential :
    schemaCredentialWF envT ex4J = true ∧
    (credentialSchemas ex3J).all
      (schemaCredentialDerefOk envT (fun u => if u == "https://example.com/credentials/3734"
                                              then some ex4J else none)) = true ∧
    jsonSchemaUseOk ex4J = true := by
  decide +kernel

/-- Observation 2: Example 4's `credentialSubject` has three members (`id`, `type`,
`jsonSchema`), so "MUST contain two properties" can only mean "at least these two". -/
theorem ex4_subject_three_members :
    ((ex4J.get? "credentialSubject").map Json.keys) = some ["id", "type", "jsonSchema"] := by
  decide +kernel

/-- Changing Example 4's `credentialSchema` (dropping `digestSRI`, as Examples 5-6 do) breaks
the 2.2 MUST. -/
theorem ex4_without_digest_rejected :
    schemaCredentialWF envT (ex4J.set "credentialSchema"
      (.obj [("id", .str "https://www.w3.org/ns/credentials/json-schema/v2.json"),
             ("type", .str "JsonSchema")])) = false := by
  decide +kernel

/-- 2.2.1 / Note in 2.1: a credential that is not a JsonSchemaCredential but uses
`jsonSchema` in its subject goes against the intended use. -/
theorem jsonSchema_outside_rejected :
    jsonSchemaUseOk (ex1J.set "credentialSubject"
      (.obj [("jsonSchema", .obj [])])) = false := by
  decide +kernel

/-! ## 4.2 Evaluation: Success, Failure, Indeterminate -/

/-- Reference 2020-12 evaluator with `format` as an assertion. -/
def cfgAssert : Ref2020.Config :=
  { assertFormat := true, formatOk := Ref2020.simpleEmail, resolveRef := fun _ => none }

/-- Reference 2020-12 evaluator with `format` as an annotation (the 2020-12 default). -/
def cfgAnnot : Ref2020.Config :=
  { assertFormat := false, formatOk := Ref2020.simpleEmail, resolveRef := fun _ => none }

/-- 4.2.1: "Validation according to the spec [JSON-SCHEMA-2020-12] yields a Success result
when applying it to the VC below" (Example 9 against Example 10). -/
theorem ex10_success : evaluate (Ref2020.impl cfgAssert) ex9J ex10J = .success := by
  decide +kernel

/-- 4.2.2: "... yields a Failure result" (Example 9 against Example 11), with format
assertion. -/
theorem ex11_failure : evaluate (Ref2020.impl cfgAssert) ex9J ex11J = .failure := by
  decide +kernel

/-- Observation 3: with the 2020-12 default, where `format` is only an annotation, Example 11
yields Success, not the Failure the document states. -/
theorem ex11_success_without_format_assertion :
    evaluate (Ref2020.impl cfgAnnot) ex9J ex11J = .success := by
  decide +kernel

/-- 4.2.3: an implementation that does not support 2019-09 returns Indeterminate for
Example 12 against Example 13. -/
theorem ex13_indeterminate :
    evaluate (Ref2020.impl cfgAssert) ex12J ex13J = .indeterminate := by
  decide +kernel

/-- Example 4's embedded schema validates Example 3 (JsonSchemaCredential path, 4.2). -/
def fetch34 : Fetch where
  deref := fun u => if u == "https://example.com/credentials/3734" then some ex4J
    else if u == "https://example.com/schemas/email.json" then some ex2J else none
  derefBytes := fun _ => none
  securedOk := fun _ => true
  integrityOk := fun _ _ => false

/-- Full processing (section 4) of Examples 3 and 10. -/
theorem process_ex3_ex10 :
    processCredential envT fetch34 (Ref2020.impl cfgAssert) ex3J = [.outcome .success] ∧
    processCredential envT fetch34 (Ref2020.impl cfgAssert) ex10J = [.outcome .success] ∧
    processCredential envT fetch34 (Ref2020.impl cfgAssert) ex11J = [.outcome .failure] := by
  decide +kernel

/-- If the securing check of the schema credential fails, processing stops before evaluation
(4.1 SHOULD). -/
theorem process_ex3_unsecured :
    processCredential envT { fetch34 with securedOk := fun _ => false }
      (Ref2020.impl cfgAssert) ex3J =
      [.preEvaluationError "securing verification failed"] := by
  decide +kernel

/-! ## 4.1 Integrity -/

/-- The digests in Example 8 and in the 2.2 fixed value decode to 48 bytes, the SHA-384
output length their `sha384-` prefix names. -/
theorem sri_lengths :
    (b64StdDecode "dNwyy/Zs/YjPor8aoOgnaCqb+PH24QcNFxbxM1XoBOxdbgnpQcVaGYH8QunXww2U".toList).map
      List.length = some 48 ∧
    (b64StdDecode "S57yQDg1MTzF56Oi9DbSQ14u7jBy0RDdx0YbeV7shwhCS88G8SCXeFq82PafhCrW".toList).map
      List.length = some 48 := by
  decide +kernel

/-- The SRI digest in Example 8 (decoded). -/
def ex8Digest : Bytes :=
  (b64StdDecode "dNwyy/Zs/YjPor8aoOgnaCqb+PH24QcNFxbxM1XoBOxdbgnpQcVaGYH8QunXww2U".toList).getD []

/-- Example 8 processing with a stand-in "SHA-384" that maps the resource bytes `[1,2,3]` to
the published digest: the integrity check passes and evaluation runs; with other bytes it
fails before evaluation. -/
theorem process_ex8 :
    processCredential envT
      { fetch34 with derefBytes := fun _ => some [1, 2, 3],
                     integrityOk := sriMatches (fun a => if a == "sha384" then
                       some (fun b => if b == [1, 2, 3] then ex8Digest else []) else none) }
      (Ref2020.impl cfgAssert) ex8J = [.outcome .success] ∧
    processCredential envT
      { fetch34 with derefBytes := fun _ => some [9],
                     integrityOk := sriMatches (fun a => if a == "sha384" then
                       some (fun b => if b == [1, 2, 3] then ex8Digest else []) else none) }
      (Ref2020.impl cfgAssert) ex8J = [.preEvaluationError "digestSRI mismatch"] := by
  decide +kernel

/-- 3.1.1 RECOMMENDED with dereferencing: Example 2's `$id` matches Example 1's entry and
dereferences (in `fetch34`); an `$id` that does not dereference fails. -/
theorem ex2_id_dereferences :
    ((credentialSchemas ex1J).all (fun e => idRecommendedDeref envT fetch34 e ex2J)) = true ∧
    ((credentialSchemas ex1J).all (fun e => idRecommendedDeref envT { fetch34 with deref := fun _ => none } e ex2J)) = false := by
  decide +kernel

/-! ## Section 5 examples (non-normative), checked against the normative rules -/

/-- A credential with a `validUntil` date string and an `evidence` object. -/
def credValidUntil : String :=
  r#"{"type": ["VerifiableCredential"], "validUntil": "2026-01-01T00:00:00Z", "evidence": {"id": "https://example.com/e"}}"#

/-- Observation 4: Example 14 requires `validUntil` to be of JSON type object, so a credential
with an ordinary date-time string `validUntil` fails it. -/
theorem ex14_rejects_datetime :
    Ref2020.validate cfgAssert 64 ex14J (J credValidUntil) = false := by
  decide +kernel

/-- An instance whose name has an extra member. -/
def nameExtra : String :=
  r#"{"credentialSubject": {"name": {"firstName": "A", "lastName": "B", "middleName": "C"}}}"#

/-- An instance whose name has a member literally called `additionalProperties`. -/
def nameAP : String :=
  r#"{"credentialSubject": {"name": {"firstName": "A", "lastName": "B", "additionalProperties": 1}}}"#

/-- Observation 5: in Example 15 (and inside Example 16) `"additionalProperties": false`
sits inside `properties`, so it declares a property named `additionalProperties` that must
not occur, instead of forbidding extra members: an extra member passes, a member named
`additionalProperties` fails. -/
theorem ex15_additionalProperties_misplaced :
    Ref2020.validate cfgAssert 64 ex15J (J nameExtra) = true ∧
    Ref2020.validate cfgAssert 64 ex15J (J nameAP) = false := by
  decide +kernel

/-- Observation 6: Example 16 has neither `$schema` nor `$id` at its top level, so by 3.1.1,
3.1.2 and section 4 it is not a valid credential schema and "MUST NOT be processed". -/
theorem ex16_not_processable :
    schemaDocWF envT ex16J = false ∧
    evaluate (Ref2020.impl cfgAssert) ex16J ex17J = .indeterminate := by
  decide +kernel

/-- Evaluator with the VC Data Model schema `$ref` resolved to the always-true schema
(stand-in: that schema is not available here). -/
def vcdmSchemaUrl : String :=
  "https://raw.githubusercontent.com/w3c/vc-data-model/main/schema/verifiable-credential/verifiable-credential-schema.json"

/-- Resolution of the one `$ref` of Example 16. -/
def resolveVcdm (u : String) : Option Json := if u == vcdmSchemaUrl then some (.bool true) else none

/-- Evaluator with `resolveVcdm`. -/
def cfgRef : Ref2020.Config := { cfgAssert with resolveRef := resolveVcdm }

/-- Example 17 with a malformed e-mail address. -/
def ex17bad : String :=
  r#"{"type": ["VerifiableCredential"], "credentialSubject": {"firstName": "Alice", "lastName": "Bobertson", "emailAddress": "not an email"}}"#

/-- Observation 7: Example 16's sub-schemas test `credentialSubject.name` and
`credentialSubject.email`, but Example 17 puts `firstName`, `lastName` and `emailAddress`
directly in `credentialSubject`, so none of them is checked: a malformed e-mail address
passes as well ("used to validate every property" does not hold). -/
theorem ex17_properties_unchecked :
    Ref2020.validate cfgRef 64 ex16J ex17J = true ∧
    Ref2020.validate cfgRef 64 ex16J (J ex17bad) = true := by
  decide +kernel

/-- Observation 8: Example 17's `credentialSchema.id` ("multiple-credential-schema-test") is not
a URL, against the 2.2 table. -/
theorem ex17_entry_not_url :
    (credentialSchemas ex17J).all (entryWF envT) = false := by
  decide +kernel

/-- Observation 9: Example 18 points to `https://example.org/examples/email.json` while
Example 19's `$id` is `https://example.com/schemas/email.json`, so the 3.1.1 recommendation
that they match is not met by the example meant to illustrate 5.8. -/
theorem ex18_ex19_ids_differ :
    (credentialSchemas ex18J).all (fun e => idRecommended envT e ex19J) = false := by
  decide +kernel

/-- Section 3.1.6: text-direction parsing and default. -/
theorem dir_checks :
    TextDirection.ofString? "rtl" = some .rtl ∧ TextDirection.ofString? "up" = none ∧
    dirOk (.obj [("dir", .str "up")]) = false ∧ effectiveDir (.obj []) = .auto := by
  decide

/-- 3.2 (Note): YAML only with JsonSchema. -/
theorem yaml_rule : representationAllowed .yaml .jsonSchemaCredential = false ∧
    representationAllowed .yaml .jsonSchema = true := by decide

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema.Checks
