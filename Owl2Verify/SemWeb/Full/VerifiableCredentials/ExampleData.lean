import Owl2Verify.SemWeb.Full.VerifiableCredentials.Core

/-!
# Verifiable Credentials Data Model v2.0: the examples of the document as data

Generated from the saved document: every example whose source is JSON (the first, unsecured
tab) as a `Json` value, plus the embedded-proof (Data Integrity, `ecdsa-rdfc-2019`) tab of the
examples that have one.  Examples with elisions (`{ ... }`, `...`) are completed as stated in
the comment of each definition; the comments say what was changed.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials.Examples
open Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- Example 1: A template for creating prototype verifiable credentials. (A template: it has no `issuer`.) -/
def ex1 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("type", .arr [.str "VerifiableCredential", .str "MyPrototypeCredential"]),
    ("credentialSubject", .obj [
      ("mySubjectProperty", .str "mySubjectValue")])]

/-- Example 2: Use of the @context property. -/
def ex2 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/58473"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleAlumniCredential"]),
    ("issuer", .str "did:example:2g55q912ec3476eba2l9812ecbfe"),
    ("validFrom", .str "2010-01-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("alumniOf", .obj [
        ("id", .str "did:example:c276e12ec21ebfeb1f712ebc6f1"),
        ("name", .str "Example University")])])]

/-- Example 3: Use of the id property. -/
def ex3 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/565049"),
    ("validFrom", .str "2010-01-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])])]

/-- Example 4: Use of the type property. -/
def ex4 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/565049"),
    ("validFrom", .str "2010-01-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])])]

/-- Example 5: Use of the name and description properties. -/
def ex5 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .obj [
      ("id", .str "https://university.example/issuers/565049"),
      ("name", .str "Example University"),
      ("description", .str "A public university focusing on teaching examples.")]),
    ("validFrom", .str "2015-05-10T12:30:00Z"),
    ("name", .str "Example University Degree"),
    ("description", .str "2015 Bachelor of Science and Arts Degree"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])])]

/-- Example 6: Use of the name and description properties. -/
def ex6 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .obj [
      ("id", .str "https://university.example/issuers/565049"),
      ("name", .arr [
        .obj [
          ("@value", .str "Example University"),
          ("@language", .str "en")],
        .obj [
          ("@value", .str "Université Exemple"),
          ("@language", .str "fr")],
        .obj [
          ("@value", .str "جامعة المثال"),
          ("@language", .str "ar"),
          ("@direction", .str "rtl")]]),
      ("description", .arr [
        .obj [
          ("@value", .str "A public university focusing on teaching examples."),
          ("@language", .str "en")],
        .obj [
          ("@value", .str "Une université publique axée sur l'enseignement d'exemples."),
          ("@language", .str "fr")],
        .obj [
          ("@value", .str ".جامعة عامة تركز على أمثلة التدريس"),
          ("@language", .str "ar"),
          ("@direction", .str "rtl")]])]),
    ("validFrom", .str "2015-05-10T12:30:00Z"),
    ("name", .arr [
      .obj [
        ("@value", .str "Example University Degree"),
        ("@language", .str "en")],
      .obj [
        ("@value", .str "Exemple de Diplôme Universitaire"),
        ("@language", .str "fr")],
      .obj [
        ("@value", .str "مثال الشهادة الجامعية"),
        ("@language", .str "ar"),
        ("@direction", .str "rtl")]]),
    ("description", .arr [
      .obj [
        ("@value", .str "2015 Bachelor of Science and Arts Degree"),
        ("@language", .str "en")],
      .obj [
        ("@value", .str "2015 Licence de Sciences et d'Arts"),
        ("@language", .str "fr")],
      .obj [
        ("@value", .str "2015 بكالوريوس العلوم والآداب"),
        ("@language", .str "ar"),
        ("@direction", .str "rtl")]]),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .arr [
          .obj [
            ("@value", .str "Bachelor of Science and Arts Degree"),
            ("@language", .str "en")],
          .obj [
            ("@value", .str "Licence de Sciences et d'Arts"),
            ("@language", .str "fr")],
          .obj [
            ("@value", .str "بكالوريوس العلوم والآداب"),
            ("@language", .str "ar"),
            ("@direction", .str "rtl")]])])])]

/-- Example 7: Use of the issuer property. -/
def ex7 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/14"),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])])]

/-- Example 8: Expanded use of the issuer property. -/
def ex8 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .obj [
      ("id", .str "did:example:76e12ec712ebc6f1c221ebfeb1f"),
      ("name", .str "Example University")]),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])])]

/-- Example 9: Use of the credentialSubject property. -/
def ex9 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/565049"),
    ("validFrom", .str "2010-01-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])])]

/-- Example 10: Specifying multiple subjects in a verifiable credential. -/
def ex10 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "RelationshipCredential"]),
    ("issuer", .str "https://issuer.example/issuer/123"),
    ("validFrom", .str "2010-01-01T00:00:00Z"),
    ("credentialSubject", .arr [
      .obj [
        ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
        ("name", .str "Jayden Doe"),
        ("spouse", .str "did:example:c276e12ec21ebfeb1f712ebc6f1")],
      .obj [
        ("id", .str "https://subject.example/subject/8675"),
        ("name", .str "Morgan Doe"),
        ("spouse", .str "https://subject.example/subject/7421")]])]

/-- Example 11: Use of the validFrom and validUntil properties. -/
def ex11 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/14"),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("validUntil", .str "2020-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])])]

/-- Example 12: Use of the status property. -/
def ex12 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/14"),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("credentialStatus", .obj [
      ("id", .str "https://university.example/credentials/status/3#94567"),
      ("type", .str "BitstringStatusListEntry"),
      ("statusPurpose", .str "revocation"),
      ("statusListIndex", .str "94567"),
      ("statusListCredential", .str "https://university.example/credentials/status/3")])]

/-- Example 13: Use of multiple entries for the status property. -/
def ex13 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://license.example/credentials/9837"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDrivingLicenseCredential"]),
    ("issuer", .str "https://license.example/issuers/48"),
    ("validFrom", .str "2020-03-14T12:10:42Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:f1c276e12ec21ebfeb1f712ebc6"),
      ("license", .obj [
        ("type", .str "ExampleDrivingLicense"),
        ("name", .str "License to Drive a Car")])]),
    ("credentialStatus", .arr [
      .obj [
        ("id", .str "https://license.example/credentials/status/84#14278"),
        ("type", .str "BitstringStatusListEntry"),
        ("statusPurpose", .str "revocation"),
        ("statusListIndex", .str "14278"),
        ("statusListCredential", .str "https://license.example/credentials/status/84")],
      .obj [
        ("id", .str "https://license.example/credentials/status/84#82938"),
        ("type", .str "BitstringStatusListEntry"),
        ("statusPurpose", .str "suspension"),
        ("statusListIndex", .str "82938"),
        ("statusListCredential", .str "https://license.example/credentials/status/84")]])]

/-- Example 14: Using the credentialSchema property to perform JSON schema validation. -/
def ex14 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential", .str "ExamplePersonCredential"]),
    ("issuer", .str "https://university.example/issuers/14"),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")]),
      ("alumniOf", .obj [
        ("name", .str "Example University")])]),
    ("credentialSchema", .arr [
      .obj [
        ("id", .str "https://example.org/examples/degree.json"),
        ("type", .str "JsonSchema")],
      .obj [
        ("id", .str "https://example.org/examples/alumni.json"),
        ("type", .str "JsonSchema")]])]

/-- Example 15: A verifiable credential using an embedded proof. -/
def ex15 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://example.gov/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "did:example:6fb1f712ebe12c27cc26eebfe11"),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "https://subject.example/subject/3921"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("cryptosuite", .str "eddsa-rdfc-2022"),
      ("created", .str "2021-11-13T18:19:39Z"),
      ("verificationMethod", .str "https://university.example/issuers/14#key-1"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z58DAdFfa9SkqZMVPxAQp...jQCrfFPP2oumHKtz")])]

/-- Example 17: Basic structure of a presentation. The elided credentials are replaced by the embedded-proof credential of Example 3. -/
def ex17 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "urn:uuid:3978344f-8596-4c3a-a978-8fcaba3903c5"),
    ("type", .arr [.str "VerifiablePresentation", .str "ExamplePresentation"]),
    ("verifiableCredential", .arr [
      .obj [
        ("@context", .arr [
          .str "https://www.w3.org/ns/credentials/v2",
          .str "https://www.w3.org/ns/credentials/examples/v2"]),
        ("id", .str "http://university.example/credentials/3732"),
        ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
        ("issuer", .str "https://university.example/issuers/565049"),
        ("validFrom", .str "2010-01-01T00:00:00Z"),
        ("credentialSubject", .obj [
          ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
          ("degree", .obj [
            ("type", .str "ExampleBachelorDegree"),
            ("name", .str "Bachelor of Science and Arts")])]),
        ("proof", .obj [
          ("type", .str "DataIntegrityProof"),
          ("created", .str "2025-04-27T17:58:33Z"),
          ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
          ("cryptosuite", .str "ecdsa-rdfc-2019"),
          ("proofPurpose", .str "assertionMethod"),
          ("proofValue", .str "z5WHRyhjLd2H5RFcSqW3bss39zFBvVrVuXUovBpbGX2ATL8vSxwoeoiZFb1eibsdjRQK5GS1nr76RZRKBj7iH9roE")])]])]

/-- Example 18: Basic structure of a presentation. -/
def ex18 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("type", .arr [.str "VerifiablePresentation", .str "ExamplePresentation"]),
    ("verifiableCredential", .arr [
      .obj [
        ("@context", .str "https://www.w3.org/ns/credentials/v2"),
        ("id", .str "data:application/vc+sd-jwt,QzVjV...RMjU"),
        ("type", .str "EnvelopedVerifiableCredential")]])]

/-- Example 19: Basic structure of an enveloped verifiable presentation. -/
def ex19 : Json :=
  .obj [
    ("@context", .str "https://www.w3.org/ns/credentials/v2"),
    ("id", .str "data:application/vp+jwt,eyJraWQiO...zhwGfQ"),
    ("type", .str "EnvelopedVerifiablePresentation")]

/-- Example 20: A verifiable presentation, secured with an embedded Data Integrity proof, with a self-asserted verifiable credential. The elisions `{ ... }` (proofs) are replaced by a sample Data Integrity proof. -/
def ex20 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("type", .arr [.str "VerifiablePresentation", .str "ExamplePresentation"]),
    ("holder", .str "did:example:12345678"),
    ("verifiableCredential", .arr [
      .obj [
        ("@context", .arr [
          .str "https://www.w3.org/ns/credentials/v2",
          .str "https://www.w3.org/ns/credentials/examples/v2"]),
        ("type", .arr [.str "VerifiableCredential", .str "ExampleFoodPreferenceCredential"]),
        ("issuer", .str "did:example:12345678"),
        ("credentialSubject", .obj [
          ("favoriteCheese", .str "Gouda")]),
        ("proof", .obj [
          ("type", .str "DataIntegrityProof"),
          ("created", .str "2025-04-27T17:58:33Z"),
          ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
          ("cryptosuite", .str "ecdsa-rdfc-2019"),
          ("proofPurpose", .str "assertionMethod"),
          ("proofValue", .str "z5WHRyhjLd2H5RFcSqW3bss39zFBvVrVuXUovBpbGX2ATL8vSxwoeoiZFb1eibsdjRQK5GS1nr76RZRKBj7iH9roE")])]]),
    ("proof", .arr [
      .obj [
        ("type", .str "DataIntegrityProof"),
        ("created", .str "2025-04-27T17:58:33Z"),
        ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
        ("cryptosuite", .str "ecdsa-rdfc-2019"),
        ("proofPurpose", .str "assertionMethod"),
        ("proofValue", .str "z5WHRyhjLd2H5RFcSqW3bss39zFBvVrVuXUovBpbGX2ATL8vSxwoeoiZFb1eibsdjRQK5GS1nr76RZRKBj7iH9roE")]])]

/-- Example 21: A verifiable presentation, secured with an embedded Data Integrity proof, with a self-asserted verifiable credential about the verifiable presentation. The elisions `{ ... }` (proofs) are replaced by a sample Data Integrity proof. -/
def ex21 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("type", .arr [.str "VerifiablePresentation", .str "ExamplePresentation"]),
    ("id", .str "urn:uuid:313801ba-24b7-11ee-be02-ff560265cf9b"),
    ("holder", .str "did:example:12345678"),
    ("verifiableCredential", .arr [
      .obj [
        ("@context", .arr [
          .str "https://www.w3.org/ns/credentials/v2",
          .str "https://www.w3.org/ns/credentials/examples/v2"]),
        ("type", .arr [.str "VerifiableCredential", .str "ExampleAssertCredential"]),
        ("issuer", .str "did:example:12345678"),
        ("credentialSubject", .obj [
          ("id", .str "urn:uuid:313801ba-24b7-11ee-be02-ff560265cf9b"),
          ("assertion", .str "This VP is submitted by the subject as evidence of a legal right to drive")]),
        ("proof", .obj [
          ("type", .str "DataIntegrityProof"),
          ("created", .str "2025-04-27T17:58:33Z"),
          ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
          ("cryptosuite", .str "ecdsa-rdfc-2019"),
          ("proofPurpose", .str "assertionMethod"),
          ("proofValue", .str "z5WHRyhjLd2H5RFcSqW3bss39zFBvVrVuXUovBpbGX2ATL8vSxwoeoiZFb1eibsdjRQK5GS1nr76RZRKBj7iH9roE")])]]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:33Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z5WHRyhjLd2H5RFcSqW3bss39zFBvVrVuXUovBpbGX2ATL8vSxwoeoiZFb1eibsdjRQK5GS1nr76RZRKBj7iH9roE")])]

/-- Example 22: A simple credential. -/
def ex22 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://vc.example/credentials/4643"),
    ("type", .arr [.str "VerifiableCredential"]),
    ("issuer", .str "https://issuer.example/issuers/14"),
    ("validFrom", .str "2018-02-24T05:28:04Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:abcdef1234567"),
      ("name", .str "Jane Doe")])]

/-- Example 23: A JSON-LD context. -/
def ex23 : Json :=
  .obj [
    ("@context", .obj [
      ("referenceNumber", .str "https://extension.example/vocab#referenceNumber"),
      ("favoriteFood", .str "https://extension.example/vocab#favoriteFood")])]

/-- Example 24: A verifiable credential with a custom extension. -/
def ex24 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2",
      .str "https://extension.example/my-contexts/v1"]),
    ("id", .str "http://vc.example/credentials/4643"),
    ("type", .arr [.str "VerifiableCredential", .str "CustomExt12"]),
    ("issuer", .str "https://issuer.example/issuers/14"),
    ("validFrom", .str "2018-02-24T05:28:04Z"),
    ("referenceNumber", .num 83294847),
    ("credentialSubject", .obj [
      ("id", .str "did:example:abcdef1234567"),
      ("name", .str "Jane Doe"),
      ("favoriteFood", .str "Papaya")])]

/-- Example 25: Use of the digestSRI property (base64-encoded SHA2-384). Fragment in the source: wrapped into an object. -/
def ex25 : Json :=
  .obj [
    ("relatedResource", .arr [
      .obj [
        ("id", .str "https://www.w3.org/ns/credentials/v2"),
        ("digestSRI", .str "sha384-Ml/HrjlBCNWyAX91hr6LFV2Y3heB5Tcr6IeE4/Tje8YyzYBM8IhqjHWiWpr8+ZbYU")],
      .obj [
        ("id", .str "https://www.w3.org/ns/credentials/examples/v2"),
        ("digestSRI", .str "sha384-MzNNbQTWCSUSi0bbz7dbua+RcENv7C6FvlmYJ1Y+I727HsPOHdzwELMYO9Mz68M26")]])]

/-- Example 26: Use of the digestMultibase property (base64-url-nopad-encoded SHA2-256). Fragment in the source: wrapped into an object. -/
def ex26 : Json :=
  .obj [
    ("relatedResource", .arr [
      .obj [
        ("id", .str "https://www.w3.org/ns/credentials/v2"),
        ("digestMultibase", .str "uEiBZlVztZpfWHgPyslVv6-UwirFoQoRvW1htfx963sknNA")],
      .obj [
        ("id", .str "https://www.w3.org/ns/credentials/examples/v2"),
        ("digestMultibase", .str "uEiBXOT-8adbvubm13Jy2uYgLCUQ2Cr_i6vRZyeWM8iedfA")]])]

/-- Example 27: Use of the refreshService property by an issuer. -/
def ex27 : Json :=
  .obj [
    ("@context", .arr [.str "https://www.w3.org/ns/credentials/v2", .str "https://w3id.org/age/v1"]),
    ("type", .arr [.str "VerifiableCredential", .str "AgeVerificationCredential"]),
    ("issuer", .str "did:key:z6MksFxi8wnHkNq4zgEskSZF45SuWQ4HndWSAVYRRGe9qDks"),
    ("validFrom", .str "2024-04-03T00:00:00.000Z"),
    ("validUntil", .str "2024-12-15T00:00:00.000Z"),
    ("name", .str "Age Verification Credential"),
    ("credentialSubject", .obj [
      ("overAge", .num 21)]),
    ("refreshService", .obj [
      ("type", .str "VerifiableCredentialRefreshService2021"),
      ("url", .str "https://registration.provider.example/flows/reissue-age-token"),
      ("refreshToken", .str "z2BJYfNtmWRiouWhDrbDQmC2zicUPBxsPg")])]

/-- Example 28: Use of the termsOfUse property by an issuer. The source has a stray second opening brace, removed here. -/
def ex28 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/undefined-terms/v2"]),
    ("id", .str "urn:uuid:08e26d22-8dca-4558-9c14-6e7aa7275b9b"),
    ("type", .arr [
      .str "VerifiableCredential",
      .str "VerifiableAttestation",
      .str "VerifiableTrustModel",
      .str "VerifiableAuthorisationForTrustChain"]),
    ("issuer", .str "did:ebsi:zZeKyEJfUTGwajhNyNX928z"),
    ("validFrom", .str "2021-11-01T00:00:00Z"),
    ("validUntil", .str "2024-06-22T14:11:44Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:ebsi:zvHWX359A3CvfJnCYaAiAde"),
      ("reservedAttributeId", .str "60ae46e4fe9adffe0bc83c5e5be825aafe6b5246676398cd1ac36b8999e088a8"),
      ("permissionFor", .arr [
        .obj [
          ("schemaId", .str "https://api-test.ebsi.eu/trusted-schemas-registry/v3/schemas/zHgbyz9ajVuSProgyMhsiwpcp8g8aVLFRNARm51yyYZp6"),
          ("types", .arr [.str "VerifiableCredential", .str "VerifiableAttestation", .str "WorkCertificate"]),
          ("jurisdiction", .str "https://publications.europa.eu/resource/authority/atu/EUR")]])]),
    ("termsOfUse", .obj [
      ("type", .str "TrustFrameworkPolicy"),
      ("trustFramework", .str "Employment&Life"),
      ("policyId", .str "https://policy.example/policies/125"),
      ("legalBasis", .str "professional qualifications directive")]),
    ("credentialStatus", .obj [
      ("id", .str "https://api-test.ebsi.eu/trusted-issuers-registry/v5/issuers/did:ebsi:zvHWX359A3CvfJnCYaAiAde/attributes/60ae46e4fe9adffe0bc83c5e5be825aafe6b5246676398cd1ac36b8999e088a8"),
      ("type", .str "EbsiAccreditationEntry")]),
    ("credentialSchema", .obj [
      ("id", .str "https://api-test.ebsi.eu/trusted-schemas-registry/v3/schemas/zCSHSDwrkkd32eNjQsMCc1h8cnFaxyTXP5ByozyVQXZoH"),
      ("type", .str "JsonSchema")])]

/-- Example 29: Example of evidence supporting a skill achievement credential. Comments of the source removed. -/
def ex29 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://purl.imsglobal.org/spec/ob/v3p0/context-3.0.3.json"]),
    ("id", .str "http://1edtech.edu/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "OpenBadgeCredential"]),
    ("issuer", .obj [
      ("id", .str "https://1edtech.edu/issuers/565049"),
      ("type", .str "Profile")]),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("type", .str "AchievementSubject"),
      ("name", .str "Alice Smith"),
      ("activityEndDate", .str "2023-12-02T00:00:00Z"),
      ("activityStartDate", .str "2023-12-01T00:00:00Z"),
      ("awardedDate", .str "2024-01-01T00:00:00Z"),
      ("achievement", .arr [
        .obj [
          ("id", .str "urn:uuid:d46e8ef1-c647-419b-be18-5e045d1c4e64"),
          ("type", .arr [.str "Achievement"]),
          ("name", .str "Basic Barista Training"),
          ("criteria", .obj [
            ("narrative", .str "Team members are nominated for this badge by their supervisors, after passing the Basic Barista Training course.")]),
          ("description", .str "This achievement certifies that the bearer is proficient in basic barista skills.")]])]),
    ("evidence", .arr [
      .obj [
        ("id", .str "https://videos.example/training/alice-espresso.mp4"),
        ("type", .arr [.str "Evidence"]),
        ("name", .str "Talk-aloud video of double espresso preparation"),
        ("description", .str "This is a talk-aloud video of Alice demonstrating preparation of a double espresso drink."),
        ("digestMultibase", .str "uELq9FnJ5YLa5iAszyJ518bXcnlc5P7xp1u-5uJRDYKvc")]])]

/-- Example 30: Verifiable credential using the Data Integrity BBS Cryptosuite with a Base Proof. -/
def ex30 : Json :=
  .obj [
    ("@context", .arr [.str "https://www.w3.org/ns/credentials/v2", .str "https://w3id.org/citizenship/v3"]),
    ("type", .arr [.str "VerifiableCredential", .str "PermanentResidentCard"]),
    ("issuer", .obj [
      ("id", .str "did:web:credentials.utopia.example"),
      ("image", .str "data:image/png;base64,iVBORw0KGgo...YII=")]),
    ("identifier", .str "83627465"),
    ("name", .str "Permanent Resident Card"),
    ("description", .str "Government of Utopia Permanent Resident Card."),
    ("validFrom", .str "2024-08-01T00:00:00Z"),
    ("validUntil", .str "2029-12-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("type", .arr [.str "PermanentResident", .str "Person"]),
      ("givenName", .str "JANE"),
      ("familyName", .str "SMITH"),
      ("gender", .str "Female"),
      ("image", .str "data:image/png;base64,iVBORw0KGgoAA...Jggg=="),
      ("residentSince", .str "2015-01-01"),
      ("lprCategory", .str "C09"),
      ("lprNumber", .str "999-999-999"),
      ("commuterClassification", .str "C1"),
      ("birthCountry", .str "Arcadia"),
      ("birthDate", .str "1978-07-17")]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("verificationMethod", .str "did:web:playground.alpha.chapi.io#zUC75LjjCLGKRxSissX1nAebRDmY4Bv4T6MAbzgaap9Q8rAGf6SEjc2Hf4nH6bUPDwky3GWoYcUjMCcEqRRQfXEiNwfeDwNYLoeqk1J1W2Ye8vCdwv4fSd8AZ1yS6UoNzcsQoPS"),
      ("cryptosuite", .str "bbs-2023"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "u2V0ChVhQjYs9O7wUb3KRSMaIRX7jmafVHYDPYBLD4ta85_qmuXTBU_t2Ir7pNujwRE6fERsBUEZRSjJjtI-hqOqDs3VvBvH6gd3o2KeUS2V_zpuphPpYQEkapOeQgRTak9lHKSTqEQqa4j2lyHqekEeGvzPlqcHQGFccGifvLUXtP59jCuGJ86HDA9HL5kDzUT6n4Gi50HlYYIzNqhbjIxlqOuxO2IgIppSTWjQGeer34-PmKnOzKX8m_9DHPhif7TUf5uTV4OQWdhb0SxHnJ-CPu_z9FJ5ACekBQhz6YWS0_CY6j_ibucXzeVfZwLv1W47pjbt-l1Vl5VggSn2xVt69Q0GD9mPKpOhkKV_hyOL7i6haf7bq-gOKAwWDZy9pc3N1ZXJtL2lzc3VhbmNlRGF0ZW8vZXhwaXJhdGlvbkRhdGU")])]

/-- Example 31: Verifiable presentation using the Data Integrity BBS Cryptosuite with a derived credential and proof. The source is not valid JSON (unquoted keys, missing commas); repaired here. -/
def ex31 : Json :=
  .obj [
    ("@context", .str "https://www.w3.org/ns/credentials/v2"),
    ("type", .str "VerifiablePresentation"),
    ("verifiableCredential", .obj [
      ("@context", .arr [.str "https://www.w3.org/ns/credentials/v2", .str "https://w3id.org/citizenship/v3"]),
      ("type", .arr [.str "VerifiableCredential", .str "PermanentResidentCard"]),
      ("issuer", .obj [
        ("id", .str "did:web:issuer.utopia.example"),
        ("image", .str "data:image/png;base64,iVBORw0KGgo...YII=")]),
      ("name", .str "Permanent Resident Card"),
      ("description", .str "Government of Utopia Permanent Resident Card."),
      ("validFrom", .str "2024-08-01T00:00:00Z"),
      ("validUntil", .str "2029-12-01T00:00:00Z"),
      ("credentialSubject", .obj [
        ("type", .arr [.str "PermanentResident", .str "Person"]),
        ("birthCountry", .str "Arcadia")]),
      ("proof", .obj [
        ("type", .str "DataIntegrityProof"),
        ("verificationMethod", .str "did:web:issuer.utopia.example#zUC75LjjCLGKRxSissX1nAebRDmY4Bv4T6MAbzgaap9Q8rAGf6SEjc2Hf4nH6bUPDwky3GWoYcUjMCcEqRRQfXEiNwfeDwNYLoeqk1J1W2Ye8vCdwv4fSd8AZ1yS6UoNzcsQoPS"),
        ("cryptosuite", .str "bbs-2023"),
        ("proofPurpose", .str "assertionMethod"),
        ("proofValue", .str "u2V0DhVkCkLdnshxHtgeHJBBUGPBqcEooPp9ahgqs08RsoqW5EJFmsi70jqf2X368VcmfdJdYcYJwObPIg5dlyaoBm34N9BqcZ4RlTZvgwX79ivGnqLALC0EqKn2wOj5hRO76xUakfLGIcT4mE-G7CxA1FTs8sRCWy5p6FozelBYiZU2YlhUpJ7pBwelZ9wnlcbj4q-KyxAj5GU2iWp7-FxU-E624DmdT-yvCkAGRRrYej6lMwg7jB9uCHypOXXH2dVZ-jpf74YBaE4rMTxPFh60GN4o3S65F1fMsJbEMLdrXa8Vs6ZSlmveUcY1X7oPr1UIxo17ehVTCjOxWunYqrtLi9cVkYOD2s9XMk1oFVWBB3UY29axXQQXlZVfvTIUsfVc667mnlYbF7a-ko_SUfeY2n3s1DOAap5keeNU0v2KVPCbxA2WGz7UJy4xJv2a8olMOWPKjAEUruCx_dsbyicd-9KGwhYoUEO3HoAzmtI6qXVhMbJKxPrhtcp8hOdD9izVS5ed4CxHNaDGPSopF_MBwjxwPcpUufNNNdQwesrbtFJo0-P-1CrX_jSxKFMle2b3t24UbHRbZw7QnX4OG-SSVucem5jpMXTDFZ8PLFCqXX0zncJ_MQ-_u-liE-MwJu3ZemsXBp1JoB2twS0TqDVzSWR7bpFZKI9_07fKUAmQNSV_no9iAgYRLuPrnnsW1gQgCV-nNqzbcCOpzkHdCqro6nPSATq5Od3Einfc683gm5VGWxIldM0aBPytOymNz7PIZ6wkgcMABMe5Vw46B54ftW-TN5YZPDmCJ_kt7Mturn0OeQr9KJCu7S0I-SN14mL9KtGE1XDnIeR-C_YZhSA3vX4923v1l3vNFsKasqy9iEPHKM0hcogABAQCGAAECBAUGhAMJCgtYUnsiY2hhbGxlbmdlIjoiNGd2OFJyaERPdi1OSHByYlZNQlM1IiwiZG9tYWluIjoiaHR0cHM6Ly9wbGF5Z3JvdW5kLmFscGhhLmNoYXBpLmlvIn0")])])]

/-- Example 33: A @context file that defines a matrix as an embedded JSON data structure. -/
def ex33 : Json :=
  .obj [
    ("@context", .obj [
      ("matrix", .obj [
        ("@id", .str "https://website.example/vocabulary#matrix"),
        ("@type", .str "@json")])])]

/-- Example 34: A verifiable credential with an embedded JSON data structure. -/
def ex34 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2",
      .str "https://website.example/matrix/v1"]),
    ("id", .str "http://university.example/credentials/1872"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleMatrixCredential"]),
    ("issuer", .str "https://university.example/issuers/565049"),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("matrix", .arr [
        .arr [.num 1, .num 2, .num 3, .num 4, .num 5, .num 6, .num 7, .num 8, .num 9, .num 10, .num 11, .num 12],
        .arr [.num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 0, .num 0, .num 0, .num 0],
        .arr [.num 0, .num 0, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 1, .num 0, .num 0, .num 0]])])]

/-- Example 35: Use of issuer properties. Comments of the source removed. -/
def ex35 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/temporary/28934792387492384"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/14"),
    ("validFrom", .str "2017-10-22T12:23:48Z"),
    ("credentialSubject", .obj [
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])])]

/-- Example 36: Design pattern for natural language strings. Fragment in the source: wrapped into an object. -/
def ex36 : Json :=
  .obj [
    ("myProperty", .obj [
      ("@value", .str "The string value"),
      ("@language", .str "LANGUAGE"),
      ("@direction", .str "DIRECTION")])]

/-- Example 37: Expressing natural language text as English. Fragment in the source: wrapped into an object. -/
def ex37 : Json :=
  .obj [
    ("title", .obj [
      ("@value", .str "HTML and CSS: Designing and Creating Websites"),
      ("@language", .str "en")])]

/-- Example 38: Arabic text with a base direction of right-to-left. Fragment in the source: wrapped into an object. -/
def ex38 : Json :=
  .obj [
    ("title", .obj [
      ("@value", .str "HTML و CSS: تصميم و إنشاء مواقع الويب"),
      ("@language", .str "ar"),
      ("@direction", .str "rtl")])]

/-- Example 39: Multiple language texts provided for title. Fragment in the source: wrapped into an object. -/
def ex39 : Json :=
  .obj [
    ("title", .arr [
      .obj [
        ("@value", .str "HTML and CSS: Designing and Creating Websites"),
        ("@language", .str "en")],
      .obj [
        ("@value", .str "HTML و CSS: تصميم و إنشاء مواقع الويب"),
        ("@language", .str "ar"),
        ("@direction", .str "rtl")]])]

/-- Example 40: Example dual language credential. -/
def ex40 : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://achievement.example/multilingual/v2"]),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleAchievementCredential"]),
    ("issuer", .obj [
      ("id", .str "did:example:2g55q912ec3476eba2l9812ecbfe"),
      ("type", .str "Profile")]),
    ("validFrom", .str "2024-03-14T22:32:52Z"),
    ("validUntil", .str "2025-01-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("type", .arr [.str "AchievementSubject"]),
      ("achievement", .obj [
        ("id", .str "urn:uuid:9a652678-4616-475d-af12-aca21cfbe06d"),
        ("type", .arr [.str "Achievement"]),
        ("name", .obj [
          ("en", .str "Successful installation of the Example application"),
          ("es", .str "Instalación exitosa de la aplicación Example")]),
        ("criteria", .obj [
          ("narrative", .obj [
            ("es", .str "Instaló exitosamente de la aplicación Example."),
            ("en", .str "Successfully installed the Example application.")])])])])]

/-- Example 3, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex3Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/565049"),
    ("validFrom", .str "2010-01-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:33Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z5WHRyhjLd2H5RFcSqW3bss39zFBvVrVuXUovBpbGX2ATL8vSxwoeoiZFb1eibsdjRQK5GS1nr76RZRKBj7iH9roE")])]

/-- Example 4, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex4Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/565049"),
    ("validFrom", .str "2010-01-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:33Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z2F16goBUjRsg2ieNiojpaz313CN98DU4APFiokAUkUvEYESSDmokg1omwvcK7EFqLgYpdyekEoxnVHwuxt8Webwa")])]

/-- Example 5, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex5Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .obj [
      ("id", .str "https://university.example/issuers/565049"),
      ("name", .str "Example University"),
      ("description", .str "A public university focusing on teaching examples.")]),
    ("validFrom", .str "2015-05-10T12:30:00Z"),
    ("name", .str "Example University Degree"),
    ("description", .str "2015 Bachelor of Science and Arts Degree"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:33Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z2LeuoNi3yR1b6c3fkRsEvXJ5ex8X4RdutyK7L6HAo2bJQwr21w85Y5KWy3DptXR8ke52Assqik6wKTy9DKqkEZ2r")])]

/-- Example 7, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex7Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/14"),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:33Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z3sXkg3PHbK2YpbhQajunUvReW3Qn66mPsQQKvn4hwEG1DohgUqvXBF2oKT5Qb8tKSKjewNhsJCCcBoY6Rfye4ipw")])]

/-- Example 8, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex8Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .obj [
      ("id", .str "did:example:76e12ec712ebc6f1c221ebfeb1f"),
      ("name", .str "Example University")]),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:33Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z35CwmxThsUQ4t79JfacmMcw4y1kCqtD4rKqUooKM2NyKwdF5jmXMRo9oGnzHerf8hfQiWkEReycSXC2NtRrdMZN4")])]

/-- Example 9, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex9Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/565049"),
    ("validFrom", .str "2010-01-01T00:00:00Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:34Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z36CTYymphefPFDdFakYBe7EHHX7Upev5vtRhxG3ZtKiUPXFKknW9ZTds3wxDhTz1WFCGzFUUv6DC5vifg3VCCSFL")])]

/-- Example 11, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex11Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/3732"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/14"),
    ("validFrom", .str "2010-01-01T19:23:24Z"),
    ("validUntil", .str "2020-01-01T19:23:24Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:ebfeb1f712ebc6f1c276e12ec21"),
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:34Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z65sN9W58eruTDUUXYxxwhG4cQ73zQkQuhMYvUVipeM4oEUBPbCxd3oTQTJhnfHN9juyZSzYpERYFjZcfpb2xgeto")])]

/-- Example 22, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex22Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://vc.example/credentials/4643"),
    ("type", .arr [.str "VerifiableCredential"]),
    ("issuer", .str "https://issuer.example/issuers/14"),
    ("validFrom", .str "2018-02-24T05:28:04Z"),
    ("credentialSubject", .obj [
      ("id", .str "did:example:abcdef1234567"),
      ("name", .str "Jane Doe")]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:34Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z3FfiNeGUGhy8ApiRsv42y5VUPFgbieFbUJebkKhkZ6tNASNv6MkiJwNGWczfmrdYdmLZa6r3rtJ4BSF9BjnwrSo8")])]

/-- Example 35, tab "ecdsa": the same credential secured by an embedded Data Integrity proof. -/
def ex35Secured : Json :=
  .obj [
    ("@context", .arr [
      .str "https://www.w3.org/ns/credentials/v2",
      .str "https://www.w3.org/ns/credentials/examples/v2"]),
    ("id", .str "http://university.example/credentials/temporary/28934792387492384"),
    ("type", .arr [.str "VerifiableCredential", .str "ExampleDegreeCredential"]),
    ("issuer", .str "https://university.example/issuers/14"),
    ("validFrom", .str "2017-10-22T12:23:48Z"),
    ("credentialSubject", .obj [
      ("degree", .obj [
        ("type", .str "ExampleBachelorDegree"),
        ("name", .str "Bachelor of Science and Arts")])]),
    ("proof", .obj [
      ("type", .str "DataIntegrityProof"),
      ("created", .str "2025-04-27T17:58:34Z"),
      ("verificationMethod", .str "did:key:zDnaebSRtPnW6YCpxAhR5JPxJqt9UunCsBPhLEtUokUvp87nQ"),
      ("cryptosuite", .str "ecdsa-rdfc-2019"),
      ("proofPurpose", .str "assertionMethod"),
      ("proofValue", .str "z5gCBzvpHbsJoeuuy5Z54rKQwkGzBZkmapRZZAKKW4ervhBGGTaygnh4sBG6vV8MHGD8eKhXEmkXr487JwVhZ2WHQ")])]

end Owl2Verify.SemWeb.Full.VerifiableCredentials.Examples
