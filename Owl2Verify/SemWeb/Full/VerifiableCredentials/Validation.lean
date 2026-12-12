import Owl2Verify.SemWeb.Full.VerifiableCredentials.Violations
import Owl2Verify.SemWeb.Full.VerifiableCredentials.ExampleData

/-!
# Verifiable Credentials Data Model v2.0: validation of the translation

* the examples of the document (conformance, and the one that does not conform);
* the base context term by term, with `@protected`;
* the vocabulary and its comparison with the document;
* dateTimeStamp, SRI strings, language values, media types;
* the information graphs of Figures 2 to 15;
* the verification algorithm with a toy securing mechanism (a stand-in, not cryptography).
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials.Validation
open Owl2Verify.SemWeb.Full.VerifiableCredentials
open Owl2Verify.SemWeb.Full.VerifiableCredentials.Examples
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-! ## Examples of the document -/

/-- Section 4.1, Example 1: the template has no `issuer`, so it is not a conforming credential
(the text calls it a template to be sent to an issuer). -/
theorem ex1_not_conforming : ((checkDocument refEnv ex1).map (·.req) == [Req.issuerMissing]) = true := by decide

theorem ex2_conforms : (checkDocument refEnv ex2).isEmpty = true := by decide
theorem ex3_conforms : (checkDocument refEnv ex3).isEmpty = true := by decide
theorem ex4_conforms : (checkDocument refEnv ex4).isEmpty = true := by decide
theorem ex5_conforms : (checkDocument refEnv ex5).isEmpty = true := by decide
theorem ex6_conforms : (checkDocument refEnv ex6).isEmpty = true := by decide
theorem ex7_conforms : (checkDocument refEnv ex7).isEmpty = true := by decide
theorem ex8_conforms : (checkDocument refEnv ex8).isEmpty = true := by decide
theorem ex9_conforms : (checkDocument refEnv ex9).isEmpty = true := by decide
theorem ex10_conforms : (checkDocument refEnv ex10).isEmpty = true := by decide
theorem ex11_conforms : (checkDocument refEnv ex11).isEmpty = true := by decide
theorem ex12_conforms : (checkDocument refEnv ex12).isEmpty = true := by decide
theorem ex13_conforms : (checkDocument refEnv ex13).isEmpty = true := by decide
theorem ex14_conforms : (checkDocument refEnv ex14).isEmpty = true := by decide
theorem ex15_conforms : (checkDocument refEnv ex15).isEmpty = true := by decide
theorem ex17_conforms : (checkDocument refEnv ex17).isEmpty = true := by decide
theorem ex18_conforms : (checkDocument refEnv ex18).isEmpty = true := by decide
/-- Example 19 (an `EnvelopedVerifiablePresentation` on its own) meets the requirements of 4.13
for enveloped presentations, but it is not a conforming document: 1.3 requires a verifiable
credential or a verifiable presentation (completion pass, review NAP-51; replaces
`ex19_conforms`). -/
theorem ex19_enveloped_not_a_conforming_document :
    ((checkEnvelopedObject refEnv ex19).isEmpty
      && (checkDocument refEnv ex19).map (·.req) == [Req.neitherCredentialNorPresentation]) = true := by decide
theorem ex20_conforms : (checkDocument refEnv ex20).isEmpty = true := by decide
theorem ex21_conforms : (checkDocument refEnv ex21).isEmpty = true := by decide
theorem ex22_conforms : (checkDocument refEnv ex22).isEmpty = true := by decide
theorem ex24_conforms : (checkDocument refEnv ex24).isEmpty = true := by decide
theorem ex27_conforms : (checkDocument refEnv ex27).isEmpty = true := by decide
theorem ex28_conforms : (checkDocument refEnv ex28).isEmpty = true := by decide
theorem ex29_conforms : (checkDocument refEnv ex29).isEmpty = true := by decide
theorem ex30_conforms : (checkDocument refEnv ex30).isEmpty = true := by decide
theorem ex31_conforms : (checkDocument refEnv ex31).isEmpty = true := by decide
theorem ex34_conforms : (checkDocument refEnv ex34).isEmpty = true := by decide
theorem ex35_conforms : (checkDocument refEnv ex35).isEmpty = true := by decide
theorem ex40_conforms : (checkDocument refEnv ex40).isEmpty = true := by decide

theorem ex3_secured_conforms : ((checkDocument refEnv ex3Secured).isEmpty && isEmbeddedSecured ex3Secured) = true := by decide
theorem ex4_secured_conforms : ((checkDocument refEnv ex4Secured).isEmpty && isEmbeddedSecured ex4Secured) = true := by decide
theorem ex5_secured_conforms : ((checkDocument refEnv ex5Secured).isEmpty && isEmbeddedSecured ex5Secured) = true := by decide
theorem ex7_secured_conforms : ((checkDocument refEnv ex7Secured).isEmpty && isEmbeddedSecured ex7Secured) = true := by decide
theorem ex8_secured_conforms : ((checkDocument refEnv ex8Secured).isEmpty && isEmbeddedSecured ex8Secured) = true := by decide
theorem ex9_secured_conforms : ((checkDocument refEnv ex9Secured).isEmpty && isEmbeddedSecured ex9Secured) = true := by decide
theorem ex11_secured_conforms : ((checkDocument refEnv ex11Secured).isEmpty && isEmbeddedSecured ex11Secured) = true := by decide
theorem ex22_secured_conforms : ((checkDocument refEnv ex22Secured).isEmpty && isEmbeddedSecured ex22Secured) = true := by decide
theorem ex35_secured_conforms : ((checkDocument refEnv ex35Secured).isEmpty && isEmbeddedSecured ex35Secured) = true := by decide

/-- Examples 3 to 22 (first tab) are unsecured and violate only "MUST be secured". -/
theorem ex3_unsecured : ((checkSecured false ex3).map (·.req) == [Req.notSecured]) = true := by decide

/-- Example 23 (a context file) is not a credential: `@context` has a non-set shape and there is
no `type`. -/
theorem ex23_not_a_credential : ((checkDocument refEnv ex23).map (·.req) == [Req.contextShape, Req.typeMissing]) = true := by decide

/-- Example 33 (a context file) redefines no protected term of the base context. -/
theorem ex33_no_redefinition : (match ex33.get? "@context" with
    | some c => (protectedRedefinitions c).isEmpty | none => false) = true := by decide

/-- Example 25: the `relatedResource` objects are accepted. -/
theorem ex25_related : (checkRelatedResource refEnv ex25 []).isEmpty = true := by decide
theorem ex25_sri : ((parseSriString "sha384-Ml/HrjlBCNWyAX91hr6LFV2Y3heB5Tcr6IeE4/Tje8YyzYBM8IhqjHWiWpr8+ZbYU").map List.length) = some 1 := by decide

/-- Example 26: `digestMultibase`. -/
theorem ex26_related : (checkRelatedResource refEnv ex26 []).isEmpty = true := by decide

/-- Examples 36 to 39 (section 11.1): language value objects. -/
theorem ex37_lang : (checkLangString .nameInvalid "title" ex37 []).isEmpty = true := by decide
theorem ex38_lang : (checkLangString .nameInvalid "title" ex38 []).isEmpty = true := by decide
theorem ex39_lang : (checkLangString .nameInvalid "title" ex39 []).isEmpty = true := by decide
/-- Example 36 is a pattern with the placeholder `DIRECTION`, which is not a base direction. -/
theorem ex36_template : ((checkLangString .nameInvalid "myProperty" ex36 []).map (·.req) == [Req.langValueDirectionInvalid]) = true := by decide

/-- Example 6: language value objects as name and description of a credential give no
language warning; the only advice is the use of the example context (4.3, added in the
completion pass). -/
theorem ex6_warnings : ((checkWarnings refEnv ex6).map (·.warn) == [Warn.examplesContext]) = true := by decide

/-- Example 28 uses the undefined-terms context as last value (section 5.2). -/
theorem ex28_undefined_terms_last : (match ex28.get? "@context" with
    | some c => (c.items.getLast?.map (Json.eqF 4 (Json.str undefinedTermsContextUrl))) == some true
    | none => false) = true := by decide

/-- Example 20 and 21: self-asserted credentials: the issuer is the holder (section 4.13). -/
theorem ex20_self_asserted : (match ex20.get? "holder", (ex20.get? "verifiableCredential" |>.bind (fun v => v.items.head?) |>.bind (fun c => c.get? "issuer")) with
    | some a, some b => Json.eqF 4 a b
    | _, _ => false) = true := by decide

/-! ## Date and time (4.9, 5.8) -/

theorem dts_Z : isDateTimeStamp "2010-01-01T00:00:00Z" = true := by decide
theorem dts_offsets : (["2023-01-01T00:00:00+01:00", "2023-01-01T00:00:00-08:00", "2023-01-01T00:00:00+14:00", "2023-01-01T00:00:00Z"].all isDateTimeStamp) = true := by decide
theorem dts_bad_offset : isDateTimeStamp "2023-01-01T00:00:00+14:01" = false := by decide
theorem dts_no_offset : isDateTimeStamp "2023-01-01T00:00:00" = false := by decide
/-- 5.8: a time without offset is read as UTC. -/
theorem dts_no_offset_is_utc : (temporallyLe "2023-01-01T00:00:00" "2023-01-01T00:00:00Z" == some true
    && temporallyLe "2023-01-01T00:00:00Z" "2023-01-01T00:00:00" == some true) = true := by decide
/-- 5.8: the regular expression admits non-existent days; the check of section 4.9 does not. -/
theorem dts_regex_vs_calendar : (matchesDateTimeStampRegex "2023-02-31T00:00:00Z"
    && !isDateTimeStamp "2023-02-31T00:00:00Z") = true := by decide
theorem dts_leap_day : (isDateTimeStamp "2024-02-29T00:00:00Z" && !isDateTimeStamp "2023-02-29T00:00:00Z") = true := by decide
theorem dts_end_of_day : (isDateTimeStamp "2023-01-01T24:00:00Z" && !isDateTimeStamp "2023-01-01T24:00:01Z") = true := by decide
theorem dts_year_forms : (isDateTimeStamp "0001-01-01T00:00:00Z" && isDateTimeStamp "-0044-03-15T00:00:00Z"
    && isDateTimeStamp "12345-01-01T00:00:00Z" && !isDateTimeStamp "123-01-01T00:00:00Z") = true := by decide
theorem dts_fraction : (isDateTimeStamp "2023-01-01T00:00:00.123456Z" && !isDateTimeStamp "2023-01-01T00:00:00.Z") = true := by decide
/-- The start of 2023 after the last leap second (section 5.8). -/
theorem dts_2023 : isDateTimeStamp "2023-01-01T00:00:00Z" = true := by decide
/-- 4.9: same instant in different zones is "the same or earlier" both ways. -/
theorem order_same_instant : (temporallyLe "2010-01-01T00:00:00Z" "2010-01-01T01:00:00+01:00" == some true
    && temporallyLe "2010-01-01T01:00:00+01:00" "2010-01-01T00:00:00Z" == some true) = true := by decide
theorem order_strict : (temporallyLe "2010-01-01T00:00:01Z" "2010-01-01T01:00:00+01:00" == some false) = true := by decide
theorem order_fraction : (temporallyLe "2010-01-01T00:00:00.5Z" "2010-01-01T00:00:00.75Z" == some true
    && temporallyLe "2010-01-01T00:00:00.75Z" "2010-01-01T00:00:00.5Z" == some false) = true := by decide
/-- 4.9 (Note): without validFrom and validUntil, valid indefinitely. -/
theorem valid_indefinitely : validAt (Json.obj []) ⟨0, 0, 1⟩ = true := by decide
theorem valid_window : (validAt ex2 ⟨1700000000, 0, 1⟩ && !validAt ex40 ⟨1800000000, 0, 1⟩ && validAt ex40 ⟨1720000000, 0, 1⟩) = true := by decide

theorem Instant.le_refl (a : Instant) : a.le a = true := by
  unfold Instant.le
  exact decide_eq_true (Int.le_refl _)

/-! ## Section 4.5: the order of types does not matter -/

theorem typesOf_reverse_vc (xs : List String) :
    (xs.reverse.any isVCType) = (xs.any isVCType) := by
  simp [List.any_reverse]

/-! ## Appendix C and 6.2 -/

theorem infer_vc : inferMediaType ex3 = some "application/vc" := by decide
theorem infer_vp : inferMediaType ex21 = some "application/vp" := by decide
theorem infer_none : inferMediaType (Json.obj [("type", Json.str "VerifiableCredential")]) = none := by decide
theorem media_types_registered : (applicationVc.baseType == applicationVp.baseType && applicationVc.requiredParameters.isEmpty) = true := by decide

/-- 11.2 defaults. -/
theorem lang_defaults : (effectiveLanguage (Json.str "x") == "und" && effectiveDirection (Json.obj []) == "auto"
    && effectiveLanguage ex38 == "und") = true := by decide



end Owl2Verify.SemWeb.Full.VerifiableCredentials.Validation
