import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.BarcodesData

  Test-vector data of Verifiable Credential Barcodes v1.0 (Working Draft, 30 November 2026),
  Appendix C and section 1.1, copied verbatim from the saved HTML (`<pre>` blocks).  Long
  values are stored as lists of chunks (concatenated without separator) or lines (joined with
  LF), because the kernel handles short string literals much faster than long ones.  The
  checks are in `BarcodesChecks`.
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes.Data

/-- Example 7: fields from a PDF417 (one per line), verbatim. -/
def ex7 : List String :=
  ["DACJOHN", "DADNONE", "DAG123 MAIN ST", "DAIANYVILLE", "DAJUTO", "DAKF87P20000", "DAQF987654321", "DAU069 IN", "DAYBRO", "DBA04192030", "DBB04191988", "DBC1", "DBD01012024", "DCAC", "DCBNONE", "DCDNONE", "DCFUTODOCDISCRIM", "DCGUTO", "DCSSMITH", "DDEN", "DDFN", "DDGN"]

/-- Example 8: the canonicalizedData string as displayed (JavaScript escapes kept as Lean escapes). -/
def ex8Canon : String :=
  "DACJOHN\nDAQF987654321\nDCSSMITH\n"

/-- Example 8: opticalDataBytes as displayed. -/
def ex8Bytes : List Nat :=
  [188, 38, 200, 146, 227, 213, 90, 250, 50, 18, 126, 254, 47, 177, 91, 23, 64, 129, 104, 223, 136, 81, 116, 67, 136, 125, 137, 165, 117, 63, 152, 207]

/-- Example 15: the canonicalizedData string as displayed (JavaScript escapes kept as Lean escapes). -/
def ex15Canon : String :=
  "IAUTO0000007010SRC0000000701<<\n8804192M2601058NOT<<<<<<<<<<<5\nSMITH<<JOHN<<<<<<<<<<<<<<<<<<<\n"

/-- Example 15: opticalDataBytes as displayed. -/
def ex15Bytes : List Nat :=
  [8, 198, 126, 183, 25, 160, 166, 112, 254, 184, 189, 47, 225, 211, 125, 210, 132, 137, 45, 86, 169, 28, 57, 165, 46, 253, 9, 137, 145, 42, 192, 113]

/-- Example 26: the canonicalizedData string as displayed (JavaScript escapes kept as Lean escapes). -/
def ex26Canon : String :=
  "DACJOHN\nDAQ987654321\nDCSSMITH\n"

/-- Example 26: opticalDataBytes as displayed. -/
def ex26Bytes : List Nat :=
  [188, 38, 200, 146, 227, 213, 90, 250, 50, 18, 126, 254, 47, 177, 91, 23, 64, 129, 104, 223, 136, 81, 116, 67, 136, 125, 137, 165, 117, 63, 152, 207]

/-- Example 34: the canonicalizedData string as displayed (JavaScript escapes kept as Lean escapes). -/
def ex34Canon : String :=
  "IAUTO0000007010SRC0000000701<<\n8804192M2601058NOT<<<<<<<<<<<5\nSMITH<<JOHN<<<<<<<<<<<<<<<<<<<\n"

/-- Example 34: opticalDataBytes as displayed. -/
def ex34Bytes : List Nat :=
  [8, 198, 126, 183, 25, 160, 166, 112, 254, 184, 189, 47, 225, 211, 125, 210, 132, 137, 45, 86, 169, 28, 57, 165, 46, 253, 9, 137, 145, 42, 192, 113]

/-- Example 12: the CBOR-LD bytes in hexadecimal, verbatim, in chunks. -/
def ex12Hex : List String :=
  ["D9CB1D821864A60183198000198001198002189D82187618A418B8A3189C18A6",
   "18CE18B218D01AE592208118BAA2189C18A018A8447582002018BE18AA18C0A5",
   "189C186C18D60418E018E618E258417AB7C2E56B49E2CCE62184CE26818E15A8",
   "B173164401B5D3BB93FFD6D2B5EB8F6AC0971502AE3DD49D17EC66528164034C",
   "912685B8111BC04CDC9EC13DBADD91CC18E418AC"]

/-- Example 19: the CBOR-LD bytes in hexadecimal, verbatim, in chunks. -/
def ex19Hex : List String :=
  ["D9CB1D821864A50183198000198001198002189D82187618A418BAA1189C18A2",
   "18BE18AE18C0A5189C186C18D20418DC18E218DE58417A9EC7F688F60CAA8C75",
   "7592250B3F6D6E18419941F186E1ED4245770E687502D51D01CD2C2295E43381",
   "78A51A35C2F044A85598E15DB9AEF00261BC5C95A744E718E018B0"]

/-- Example 22: the CBOR-LD bytes in hexadecimal, verbatim, in chunks. -/
def ex22Hex : List String :=
  ["D9CB1D821864A60183198000198001198002189D82187618A418B8A3189C18A6",
   "18CE18B218D01AE592208118BAA2189C18A018A8447582002018BE18AA18C0A5",
   "189C186C18D60418E018E618E258417AB7C2E56B49E2CCE62184CE26818E15A8",
   "B173164401B5D3BB93FFD6D2B5EB8F6AC0971502AE3DD49D17EC66528164034C",
   "912685B8111BC04CDC9EC13DBADD91CC18E418AC"]

/-- Example 30: the CBOR-LD bytes in hexadecimal, verbatim, in chunks. -/
def ex30Hex : List String :=
  ["D9CB1D821864A50183198000198001198002189D82187618A418BAA1189C18A2",
   "18BE18AE18C0A5189C186C18D20418DC18E218DE58417A9EC7F688F60CAA8C75",
   "7592250B3F6D6E18419941F186E1ED4245770E687502D51D01CD2C2295E43381",
   "78A51A35C2F044A85598E15DB9AEF00261BC5C95A744E718E018B0"]

/-- Example 13: the PDF417 bytes as displayed inside `bytes(...)` (Python escapes \\n, \\x1e, \\r read as Lean escapes), in chunks. -/
def ex13Pdf : List String :=
  ["@\n\x1e\rANSI 000000090002DL00410234ZZ02750202DLDAQF98765432",
   "1\nDCSSMITH\nDDEN\nDACJOHN\nDDFN\nDADNONE\nDDGN\nDCAC\nDCBNO",
   "NE\nDCDNONE\nDBD01012024\nDBB04191988\nDBA04192030\nDBC1\nDA",
   "U069 IN\nDAYBRO\nDAG123 MAIN ST\nDAIANYVILLE\nDAJUTO\nDAKF87",
   "P20000  \nDCFUTODOCDISCRIM\nDCGUTO\nDAW158\nDCK1234567890\nD",
   "DAN\rZZZZA2csdghhkpgGDGYAAGYABGYACGJ2CGHYYpBi4oxicGKYYzhiyGN",
   "Aa5ZIggRi6ohicGKAYqER1ggAgGL4YqhjApRicGGwY1gQY4BjmGOJYQXq3wu",
   "VrSeLM5iGEziaBjhWosXMWRAG107uT/9bSteuPasCXFQKuPdSdF+xmUoFkA0",
   "yRJoW4ERvATNyewT263ZHMGOQYrA==\r"]

/-- Example 21: the PDF417 bytes as displayed inside `bytes(...)` (Python escapes \\n, \\x1e, \\r read as Lean escapes), in chunks. -/
def ex21Pdf : List String :=
  ["@\n\x1e\rANSI 000000090002DL00410234ZZ02750202DLDAQF98765432",
   "1\nDCSSMITH\nDDEN\nDACJOHN\nDDFN\nDADNONE\nDDGN\nDCAC\nDCBNO",
   "NE\nDCDNONE\nDBD01012024\nDBB04191988\nDBA04192030\nDBC1\nDA",
   "U069 IN\nDAYBRO\nDAG123 MAIN ST\nDAIANYVILLE\nDAJUTO\nDAKF87",
   "P20000  \nDCFUTODOCDISCRIM\nDCGUTO\nDAW158\nDCK1234567890\nD",
   "DAN\rZZZZA2csdghhkpgGDGYAAGYABGYACGJ2CGHYYpBi4oxicGKYYzhiyGN",
   "Aa5ZIggRi6ohicGKAYqER1ggAgGL4YqhjApRicGGwY1gQY4BjmGOJYQXq3wu",
   "VrSeLM5iGEziaBjhWosXMWRAG107uT_9bSteuPasCXFQKuPdSdF-xmUoFkA0",
   "yRJoW4ERvATNyewT263ZHMGOQYrA==\r"]

/-- Example 14: the MRZ lines, verbatim. -/
def ex14 : List String :=
  ["IAUTO0000007010SRC0000000701<<", "8804192M2601058NOT<<<<<<<<<<<5", "SMITH<<JOHN<<<<<<<<<<<<<<<<<<<"]

/-- Example 20: the encoded EAD VCB text, verbatim, in chunks. -/
def ex20 : List String :=
  ["VC1-R0OR*W3Y33V%K PG88G3A3B60A8G1534KG$-ENXKWQN053653Y53I53 539*",
   "K0XJ.TDYOQJ63P63L6337BPMFPCP7EH2R12YH%%EXU4$08E-D8D86F8E2HX:T8Z8",
   "/ 1TZEH.QBA03Q5W.I0N6FBF4E3:SOQU8. A3MSELNHFU0GCVVBP6LU9T%ES-3"]

/-- Example 29: the encoded EAD VCB text, verbatim, in chunks. -/
def ex29 : List String :=
  ["VC1-R0OR*W3Y33V%K PG88G3A3B60A8G1534KG$-ENXKWQN053653Y53I53 539*",
   "K0XJ.TDYOQJ63P63L6337BPMFPCP7EH2R12YH%%EXU4$08E-D8D86F8E2HX:T8Z8",
   "/ 1TZEH.QBA03Q5W.I0N6FBF4E3:SOQU8. A3MSELNHFU0GCVVBP6LU9T%ES-3"]

/-- Example 2: verbatim JSON text, line by line. -/
def ex2 : List String :=
  [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-barcodes/v1","#,
  r#"    "https://w3id.org/utopia/v2""#,
  r#"  ],"#,
  r#"  "type": ["#,
  r#"    "VerifiableCredential","#,
  r#"    "OpticalBarcodeCredential""#,
  r#"  ],"#,
  r#"  "credentialSubject": {"#,
  r#"    "type": "AamvaDriversLicenseScannableInformation","#,
  r#"    "protectedComponentIndex": "uggAg""#,
  r#"  },"#,
  r#"  "issuer": "did:key:zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj","#,
  r#"  "credentialStatus": {"#,
  r#"    "type": "TerseBitstringStatusListEntry","#,
  r#"    "terseStatusListBaseUrl": "https://sandbox.platform.veres.dev/statuses/z19rJ4oGrbFCqf3cNTVDHSbNd/status-lists","#,
  r#"    "terseStatusListIndex": 3851559041"#,
  r#"  },"#,
  r#"  "proof": {"#,
  r#"    "type": "DataIntegrityProof","#,
  r#"    "verificationMethod": "did:key:zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj#zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj","#,
  r#"    "cryptosuite": "ecdsa-xi-2023","#,
  r#"    "proofPurpose": "assertionMethod","#,
  r#"    "proofValue": "z4g6G3dAZhhtPxPWgFvkiRv7krtCaeJxjokvL46fchAFCXEY3FeX2vn46MDgBaw779g1E1jswZJxxreZDCrtHg2qH""#,
  r#"  }"#,
  r#"}"#]

/-- Example 4: verbatim JSON text, line by line. -/
def ex4 : List String :=
  [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-barcodes/v1","#,
  r#"    "https://w3id.org/utopia/v2""#,
  r#"  ],"#,
  r#"  "type": ["#,
  r#"    "VerifiableCredential","#,
  r#"    "OpticalBarcodeCredential""#,
  r#"  ],"#,
  r#"  "credentialSubject": {"#,
  r#"    "type": "MachineReadableZone""#,
  r#"  },"#,
  r#"  "issuer": "did:key:zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj","#,
  r#"  "proof": {"#,
  r#"    "type": "DataIntegrityProof","#,
  r#"    "verificationMethod": "did:key:zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj#zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj","#,
  r#"    "cryptosuite": "ecdsa-xi-2023","#,
  r#"    "proofPurpose": "assertionMethod","#,
  r#"    "proofValue": "z4B8...""#,
  r#"  }"#,
  r#"}"#]

/-- Example 6: verbatim JSON text, line by line. -/
def ex6 : List String :=
  [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-barcodes/v1""#,
  r#"  ],"#,
  r#"  "type": ["#,
  r#"    "VerifiableCredential","#,
  r#"    "OpticalBarcodeCredential""#,
  r#"  ],"#,
  r#"  "issuer": "did:web:dmv.utopia.example","#,
  r#"  "credentialStatus": {"#,
  r#"    "type": "TerseBitstringStatusListEntry","#,
  r#"    "terseStatusListBaseUrl": "https://dmv.utopia.gov/statuses/12345/status-lists","#,
  r#"    "terseStatusListIndex": 123567890"#,
  r#"  },"#,
  r#"  "credentialSubject": {"#,
  r#"    "type": "AamvaDriversLicenseScannableInformation","#,
  r#"    "protectedComponentIndex": "uP_BA""#,
  r#"  }"#,
  r#"}"#]

/-- Example 9: verbatim JSON text, line by line. -/
def ex9 : List String :=
  [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-barcodes/v1","#,
  r#"    "https://w3id.org/utopia/v2""#,
  r#"  ],"#,
  r#"  "type": ["#,
  r#"    "VerifiableCredential","#,
  r#"    "OpticalBarcodeCredential""#,
  r#"  ],"#,
  r#"  "credentialSubject": {"#,
  r#"    "type": "AamvaDriversLicenseScannableInformation","#,
  r#"    "protectedComponentIndex": "uggAg""#,
  r#"  },"#,
  r#"  "issuer": "did:key:zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj","#,
  r#"  "credentialStatus": {"#,
  r#"    "type": "TerseBitstringStatusListEntry","#,
  r#"    "terseStatusListBaseUrl": "https://sandbox.platform.veres.dev/statuses/z19rJ4oGrbFCqf3cNTVDHSbNd/status-lists","#,
  r#"    "terseStatusListIndex": 3851559041"#,
  r#"  },"#,
  r#"  "proof": {"#,
  r#"    "type": "DataIntegrityProof","#,
  r#"    "verificationMethod": "did:key:zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj#zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj","#,
  r#"    "cryptosuite": "ecdsa-xi-2023","#,
  r#"    "proofPurpose": "assertionMethod","#,
  r#"    "proofValue": "z4g6G3dAZhhtPxPWgFvkiRv7krtCaeJxjokvL46fchAFCXEY3FeX2vn46MDgBaw779g1E1jswZJxxreZDCrtHg2qH""#,
  r#"  }"#,
  r#"}"#]

/-- Example 16: verbatim JSON text, line by line. -/
def ex16 : List String :=
  [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-barcodes/v1","#,
  r#"    "https://w3id.org/utopia/v2""#,
  r#"  ],"#,
  r#"  "type": ["#,
  r#"    "VerifiableCredential","#,
  r#"    "OpticalBarcodeCredential""#,
  r#"  ],"#,
  r#"  "credentialSubject": {"#,
  r#"    "type": "MachineReadableZone""#,
  r#"  },"#,
  r#"  "issuer": "did:key:zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj","#,
  r#"  "proof": {"#,
  r#"    "type": "DataIntegrityProof","#,
  r#"    "verificationMethod": "did:key:zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj#zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj","#,
  r#"    "cryptosuite": "ecdsa-xi-2023","#,
  r#"    "proofPurpose": "assertionMethod","#,
  r#"    "proofValue": "z4B8AQgjwgsEdcPEZkrkK2mTVKn7qufoDgDkv9Qitf9tjxQPMoJaGdXwDrThjp7LUdvzsDJ7UwYu6Xpm9fjbo6QnJ""#,
  r#"  }"#,
  r#"}"#]

/-- Example 25: verbatim JSON text, line by line. -/
def ex25 : List String :=
  [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-barcodes/v1","#,
  r#"    "https://w3id.org/utopia/v2""#,
  r#"  ],"#,
  r#"  "type": ["#,
  r#"    "VerifiableCredential","#,
  r#"    "OpticalBarcodeCredential""#,
  r#"  ],"#,
  r#"  "credentialSubject": {"#,
  r#"    "type": "AamvaDriversLicenseScannableInformation","#,
  r#"    "protectedComponentIndex": "uggAg""#,
  r#"  },"#,
  r#"  "issuer": "did:key:zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj","#,
  r#"  "credentialStatus": {"#,
  r#"    "type": "TerseBitstringStatusListEntry","#,
  r#"    "terseStatusListBaseUrl": "https://sandbox.platform.veres.dev/statuses/z19rJ4oGrbFCqf3cNTVDHSbNd/status-lists","#,
  r#"    "terseStatusListIndex": 3851559041"#,
  r#"  },"#,
  r#"  "proof": {"#,
  r#"    "type": "DataIntegrityProof","#,
  r#"    "verificationMethod": "did:key:zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj#zDnaeWjKfs1ob9QcgasjYSPEMkwq31hmvSAWPVAgnrt1e9GKj","#,
  r#"    "cryptosuite": "ecdsa-xi-2023","#,
  r#"    "proofPurpose": "assertionMethod","#,
  r#"    "proofValue": "z4g6G3dAZhhtPxPWgFvkiRv7krtCaeJxjokvL46fchAFCXEY3FeX2vn46MDgBaw779g1E1jswZJxxreZDCrtHg2qH""#,
  r#"  }"#,
  r#"}"#]

/-- Example 33: verbatim JSON text, line by line. -/
def ex33 : List String :=
  [
  r#"{"#,
  r#"  "@context": ["#,
  r#"    "https://www.w3.org/ns/credentials/v2","#,
  r#"    "https://w3id.org/vc-barcodes/v1","#,
  r#"    "https://w3id.org/utopia/v2""#,
  r#"  ],"#,
  r#"  "type": ["#,
  r#"    "VerifiableCredential","#,
  r#"    "OpticalBarcodeCredential""#,
  r#"  ],"#,
  r#"  "credentialSubject": {"#,
  r#"    "type": "MachineReadableZone""#,
  r#"  },"#,
  r#"  "issuer": "did:key:zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj","#,
  r#"  "proof": {"#,
  r#"    "type": "DataIntegrityProof","#,
  r#"    "verificationMethod": "did:key:zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj#zDnaeZSD9XcuULaS8qmgDUa6TMg2QjF9xABnZK42awDH3BEzj","#,
  r#"    "cryptosuite": "ecdsa-xi-2023","#,
  r#"    "proofPurpose": "assertionMethod","#,
  r#"    "proofValue": "z4B8AQgjwgsEdcPEZkrkK2mTVKn7qufoDgDkv9Qitf9tjxQPMoJaGdXwDrThjp7LUdvzsDJ7UwYu6Xpm9fjbo6QnJ""#,
  r#"  }"#,
  r#"}"#]

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Barcodes.Data
