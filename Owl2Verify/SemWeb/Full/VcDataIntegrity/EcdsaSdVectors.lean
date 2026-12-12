import Owl2Verify.SemWeb.Full.VcDataIntegrity.EcdsaSd

/-!
# ecdsa-sd-2023: test vectors of Appendix A.7

Examples 72 to 90.  The checks cover what does not need a hash, HMAC, signature or JSON-LD
processor: JSON pointer selection (Example 85), blank node relabelling and ordering (Examples
75 and 76), index bookkeeping (Examples 86 to 88), and CBOR / base64url serialization and
parsing of the base and derived proof values (Examples 81, 82, 89, 90).

Long values are given as character lists and the hexadecimal values of the examples as byte
lists (transcribed mechanically), because the kernel evaluates long string literals slowly.
-/

namespace Owl2Verify.SemWeb.Full.VcDataIntegrity
namespace EcdsaSdVectors

local notation "o" => Json.obj
local notation "s" => Json.str
local notation "a" => Json.arr

/-- Example 72: Credential without Proof. -/
def ex72 : Json := o [
  ("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://w3id.org/citizenship/v4rc1"]),
  ("type", a [s "VerifiableCredential", s "EmploymentAuthorizationDocumentCredential"]),
  ("issuer", o [
    ("id", s "did:key:zDnaegE6RR3atJtHKwTRTWHsJ3kNHqFwv7n9YjTgmU7TyfU76"),
    ("image", s "data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVQIW2NgUPr/HwADaAIhG61j/AAAAABJRU5ErkJggg==")]),
  ("credentialSubject", o [
    ("type", a [s "Person", s "EmployablePerson"]),
    ("givenName", s "JOHN"),
    ("additionalName", s "JACOB"),
    ("familyName", s "SMITH"),
    ("image", s "data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVQIW2Ng+M/wHwAEAQH/7yMK/gAAAABJRU5ErkJggg=="),
    ("gender", s "Male"),
    ("residentSince", s "2015-01-01"),
    ("birthCountry", s "Bahamas"),
    ("birthDate", s "1999-07-17"),
    ("employmentAuthorizationDocument", o [
      ("type", s "EmploymentAuthorizationDocument"),
      ("identifier", s "83627465"),
      ("lprCategory", s "C09"),
      ("lprNumber", s "999-999-999")])]),
  ("name", s "Employment Authorization Document"),
  ("description", s "Example Employment Authorization Document."),
  ("validFrom", s "2019-12-03T00:00:00Z"),
  ("validUntil", s "2029-12-03T00:00:00Z")]


/-- Example 85: Unsigned Reveal Document. -/
def ex85 : Json := o [
  ("@context", a [s "https://www.w3.org/ns/credentials/v2", s "https://w3id.org/citizenship/v4rc1"]),
  ("type", a [s "VerifiableCredential", s "EmploymentAuthorizationDocumentCredential"]),
  ("issuer", o [
    ("id", s "did:key:zDnaegE6RR3atJtHKwTRTWHsJ3kNHqFwv7n9YjTgmU7TyfU76"),
    ("image", s "data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVQIW2NgUPr/HwADaAIhG61j/AAAAABJRU5ErkJggg==")]),
  ("validFrom", s "2019-12-03T00:00:00Z"),
  ("validUntil", s "2029-12-03T00:00:00Z"),
  ("credentialSubject", o [
    ("type", a [s "Person", s "EmployablePerson"]),
    ("birthCountry", s "Bahamas")])]


/-- Statements 2, 10 and 20 of Example 75 (one per blank node), as characters. -/
def ex75sample : List (List Char) := [
  ['_', ':', 'c', '1', '4', 'n', '0', ' ', '<', 'h', 't', 't', 'p', ':', '/', '/', 'w', 'w', 'w', '.', 'w', '3', '.', 'o', 'r', 'g', '/', '1', '9', '9', '9', '/', '0', '2', '/', '2', '2', '-', 'r', 'd', 'f', '-', 's', 'y', 'n', 't', 'a', 'x', '-', 'n', 's', '#', 't', 'y', 'p', 'e', '>', ' ', '<', 'h', 't', 't', 'p', 's', ':', '/', '/', 'w', '3', 'i', 'd', '.', 'o', 'r', 'g', '/', 'c', 'i', 't', 'i', 'z', 'e', 'n', 's', 'h', 'i', 'p', '#', 'E', 'm', 'p', 'l', 'o', 'y', 'm', 'e', 'n', 't', 'A', 'u', 't', 'h', 'o', 'r', 'i', 'z', 'a', 't', 'i', 'o', 'n', 'D', 'o', 'c', 'u', 'm', 'e', 'n', 't', 'C', 'r', 'e', 'd', 'e', 'n', 't', 'i', 'a', 'l', '>', ' ', '.', '\n'],
  ['_', ':', 'c', '1', '4', 'n', '1', ' ', '<', 'h', 't', 't', 'p', ':', '/', '/', 'w', 'w', 'w', '.', 'w', '3', '.', 'o', 'r', 'g', '/', '1', '9', '9', '9', '/', '0', '2', '/', '2', '2', '-', 'r', 'd', 'f', '-', 's', 'y', 'n', 't', 'a', 'x', '-', 'n', 's', '#', 't', 'y', 'p', 'e', '>', ' ', '<', 'h', 't', 't', 'p', 's', ':', '/', '/', 's', 'c', 'h', 'e', 'm', 'a', '.', 'o', 'r', 'g', '/', 'P', 'e', 'r', 's', 'o', 'n', '>', ' ', '.', '\n'],
  ['_', ':', 'c', '1', '4', 'n', '1', ' ', '<', 'h', 't', 't', 'p', 's', ':', '/', '/', 'w', '3', 'i', 'd', '.', 'o', 'r', 'g', '/', 'c', 'i', 't', 'i', 'z', 'e', 'n', 's', 'h', 'i', 'p', '#', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't', 'S', 'i', 'n', 'c', 'e', '>', ' ', '"', '2', '0', '1', '5', '-', '0', '1', '-', '0', '1', '"', '^', '^', '<', 'h', 't', 't', 'p', ':', '/', '/', 'w', 'w', 'w', '.', 'w', '3', '.', 'o', 'r', 'g', '/', '2', '0', '0', '1', '/', 'X', 'M', 'L', 'S', 'c', 'h', 'e', 'm', 'a', '#', 'd', 'a', 't', 'e', 'T', 'i', 'm', 'e', '>', ' ', '.', '\n']]


/-- The statements of Example 76 at positions [1, 11, 12], in that order, as characters. -/
def ex76sample : List (List Char) := [
  ['_', ':', 'u', '3', 'L', 'v', '2', 'Q', 'p', 'F', 'g', 'o', '-', 'Y', 'A', 'e', 'g', 'c', '1', 'c', 'Q', 'Q', 'K', 'W', 'J', 'F', 'W', '2', 's', 'E', 'j', 'Q', 'F', '6', 'F', 'f', 'u', 'Z', '0', 'V', 'E', 'o', 'M', 'K', 'H', 'g', ' ', '<', 'h', 't', 't', 'p', ':', '/', '/', 'w', 'w', 'w', '.', 'w', '3', '.', 'o', 'r', 'g', '/', '1', '9', '9', '9', '/', '0', '2', '/', '2', '2', '-', 'r', 'd', 'f', '-', 's', 'y', 'n', 't', 'a', 'x', '-', 'n', 's', '#', 't', 'y', 'p', 'e', '>', ' ', '<', 'h', 't', 't', 'p', 's', ':', '/', '/', 's', 'c', 'h', 'e', 'm', 'a', '.', 'o', 'r', 'g', '/', 'P', 'e', 'r', 's', 'o', 'n', '>', ' ', '.', '\n'],
  ['_', ':', 'u', '3', 'L', 'v', '2', 'Q', 'p', 'F', 'g', 'o', '-', 'Y', 'A', 'e', 'g', 'c', '1', 'c', 'Q', 'Q', 'K', 'W', 'J', 'F', 'W', '2', 's', 'E', 'j', 'Q', 'F', '6', 'F', 'f', 'u', 'Z', '0', 'V', 'E', 'o', 'M', 'K', 'H', 'g', ' ', '<', 'h', 't', 't', 'p', 's', ':', '/', '/', 'w', '3', 'i', 'd', '.', 'o', 'r', 'g', '/', 'c', 'i', 't', 'i', 'z', 'e', 'n', 's', 'h', 'i', 'p', '#', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't', 'S', 'i', 'n', 'c', 'e', '>', ' ', '"', '2', '0', '1', '5', '-', '0', '1', '-', '0', '1', '"', '^', '^', '<', 'h', 't', 't', 'p', ':', '/', '/', 'w', 'w', 'w', '.', 'w', '3', '.', 'o', 'r', 'g', '/', '2', '0', '0', '1', '/', 'X', 'M', 'L', 'S', 'c', 'h', 'e', 'm', 'a', '#', 'd', 'a', 't', 'e', 'T', 'i', 'm', 'e', '>', ' ', '.', '\n'],
  ['_', ':', 'u', '4', 'Y', 'I', 'O', 'Z', 'n', '1', 'M', 'H', 'E', 'S', '1', 'Z', '4', 'I', 'j', '2', 'h', 'W', 'Z', 'G', '3', 'R', '4', 'd', 'E', 'Y', 'B', 'q', 'g', '5', 'f', 'H', 'T', 'y', 'D', 'E', 'v', 'Y', 'h', 'C', '3', '8', ' ', '<', 'h', 't', 't', 'p', ':', '/', '/', 'w', 'w', 'w', '.', 'w', '3', '.', 'o', 'r', 'g', '/', '1', '9', '9', '9', '/', '0', '2', '/', '2', '2', '-', 'r', 'd', 'f', '-', 's', 'y', 'n', 't', 'a', 'x', '-', 'n', 's', '#', 't', 'y', 'p', 'e', '>', ' ', '<', 'h', 't', 't', 'p', 's', ':', '/', '/', 'w', '3', 'i', 'd', '.', 'o', 'r', 'g', '/', 'c', 'i', 't', 'i', 'z', 'e', 'n', 's', 'h', 'i', 'p', '#', 'E', 'm', 'p', 'l', 'o', 'y', 'm', 'e', 'n', 't', 'A', 'u', 't', 'h', 'o', 'r', 'i', 'z', 'a', 't', 'i', 'o', 'n', 'D', 'o', 'c', 'u', 'm', 'e', 'n', 't', 'C', 'r', 'e', 'd', 'e', 'n', 't', 'i', 'a', 'l', '>', ' ', '.', '\n']]


/-- Example 81: base signature (hex transcribed as bytes). -/
def ex81baseSignature : Bytes := [184, 220, 85, 175, 235, 100, 39, 169, 144, 233, 214, 12, 13, 54, 59, 101, 67, 6, 217, 39, 3, 229, 3, 98, 16, 202, 41, 97, 157, 142, 210, 4, 25, 75, 163, 216, 110, 49, 205, 188, 153, 244, 238, 157, 95, 37, 240, 204, 28, 31, 68, 245, 250, 57, 171, 236, 154, 80, 205, 245, 25, 180, 87, 224]

/-- Example 81: proof-scoped public key (Multibase). -/
def ex81publicKey : String := "zDnaeTHfhmSaQKBc7CmdL3K7oYg3D6SC7yowe2eBeVd2DH32r"

/-- The bytes of Example 81's public key (checked by `ex81_public_key`). -/
def ex81publicKeyBytes : Bytes := [128, 36, 2, 42, 114, 206, 25, 182, 63, 22, 227, 62, 1, 42, 82, 146, 67, 177, 176, 132, 118, 19, 201, 251, 50, 93, 170, 213, 68, 58, 180, 76, 51, 139, 147]

/-- Example 81: signatures (hex transcribed as bytes). -/
def ex81signatures : List Bytes := [
  [253, 145, 236, 72, 179, 82, 73, 101, 247, 161, 69, 62, 159, 250, 6, 112, 84, 236, 166, 247, 214, 51, 138, 132, 82, 94, 179, 40, 139, 176, 202, 247, 169, 101, 31, 2, 254, 225, 77, 109, 51, 238, 22, 121, 170, 136, 40, 52, 140, 204, 87, 78, 25, 77, 127, 87, 252, 168, 190, 53, 76, 27, 48, 247],
  [201, 46, 110, 165, 246, 83, 67, 199, 4, 172, 148, 80, 218, 77, 85, 248, 115, 66, 130, 155, 155, 173, 122, 250, 206, 131, 0, 160, 135, 155, 201, 151, 46, 196, 135, 158, 235, 186, 175, 253, 154, 217, 227, 249, 29, 41, 25, 113, 200, 255, 229, 215, 104, 73, 125, 98, 250, 39, 37, 106, 126, 3, 191, 153],
  [93, 152, 247, 216, 0, 174, 42, 166, 41, 39, 166, 94, 3, 69, 165, 174, 2, 223, 4, 28, 156, 210, 109, 225, 82, 90, 99, 67, 27, 147, 96, 194, 66, 22, 115, 125, 35, 116, 208, 120, 157, 78, 64, 172, 221, 11, 247, 91, 7, 124, 6, 83, 74, 109, 37, 128, 132, 173, 139, 235, 20, 153, 128, 214],
  [200, 215, 14, 222, 103, 134, 75, 50, 25, 220, 179, 195, 131, 20, 1, 202, 6, 154, 197, 248, 219, 158, 39, 20, 213, 245, 127, 54, 124, 118, 50, 13, 30, 10, 159, 164, 145, 117, 81, 173, 216, 17, 164, 21, 225, 155, 204, 50, 192, 23, 239, 91, 160, 46, 129, 254, 214, 114, 199, 39, 17, 35, 11, 16],
  [58, 98, 99, 89, 10, 183, 251, 196, 229, 239, 123, 198, 195, 246, 185, 205, 216, 169, 108, 124, 77, 154, 31, 18, 6, 18, 33, 60, 163, 154, 80, 243, 157, 123, 86, 214, 54, 94, 173, 96, 84, 189, 190, 75, 151, 27, 39, 105, 214, 24, 65, 163, 247, 35, 106, 116, 52, 229, 241, 176, 246, 226, 232, 252],
  [245, 241, 254, 41, 144, 175, 89, 54, 28, 205, 72, 99, 53, 148, 5, 22, 76, 230, 160, 128, 125, 254, 221, 45, 25, 114, 130, 110, 107, 121, 238, 5, 29, 241, 111, 93, 252, 67, 213, 126, 208, 213, 119, 67, 185, 76, 79, 87, 221, 87, 132, 251, 176, 74, 155, 242, 182, 183, 37, 143, 92, 89, 85, 36],
  [68, 182, 131, 48, 209, 177, 44, 238, 198, 192, 126, 213, 96, 88, 123, 107, 253, 73, 200, 49, 250, 144, 193, 168, 114, 90, 65, 163, 227, 36, 127, 41, 80, 188, 254, 81, 160, 178, 107, 244, 34, 233, 79, 129, 16, 1, 220, 23, 177, 185, 59, 63, 130, 66, 52, 87, 172, 197, 193, 159, 33, 77, 165, 225],
  [194, 151, 68, 185, 191, 182, 138, 37, 14, 177, 122, 175, 73, 65, 106, 138, 119, 165, 238, 208, 27, 225, 140, 50, 120, 163, 120, 77, 184, 246, 115, 27, 218, 61, 169, 86, 133, 91, 194, 127, 59, 201, 30, 63, 131, 49, 55, 30, 16, 7, 34, 252, 34, 59, 236, 180, 112, 114, 164, 91, 118, 83, 190, 8],
  [43, 102, 210, 150, 242, 208, 159, 242, 128, 212, 205, 236, 29, 2, 182, 195, 128, 101, 237, 54, 201, 155, 109, 180, 10, 154, 128, 15, 79, 174, 164, 97, 135, 199, 180, 44, 108, 178, 50, 181, 16, 59, 200, 132, 69, 245, 225, 243, 44, 137, 105, 32, 113, 84, 111, 49, 106, 131, 108, 211, 26, 151, 159, 141],
  [1, 111, 223, 36, 24, 154, 222, 250, 119, 60, 38, 173, 46, 4, 130, 174, 191, 116, 167, 187, 141, 90, 20, 39, 35, 212, 61, 24, 173, 192, 73, 196, 8, 250, 175, 220, 239, 139, 177, 28, 220, 156, 114, 141, 143, 116, 106, 227, 46, 3, 25, 119, 103, 187, 26, 169, 31, 214, 26, 143, 196, 153, 58, 190],
  [231, 238, 66, 10, 160, 39, 186, 70, 113, 185, 38, 194, 158, 44, 87, 79, 148, 70, 22, 96, 160, 179, 214, 200, 40, 204, 229, 3, 20, 217, 225, 228, 195, 70, 237, 17, 147, 82, 173, 246, 20, 28, 102, 226, 252, 228, 162, 203, 116, 134, 195, 248, 28, 196, 46, 56, 138, 95, 146, 18, 133, 103, 125, 148],
  [255, 81, 110, 28, 89, 158, 242, 55, 121, 205, 213, 166, 174, 52, 167, 219, 26, 29, 36, 69, 20, 211, 35, 8, 168, 9, 117, 46, 108, 45, 17, 46, 90, 123, 71, 51, 96, 192, 184, 202, 242, 121, 73, 170, 22, 29, 16, 135, 109, 25, 199, 123, 80, 231, 97, 96, 115, 111, 30, 164, 207, 222, 250, 162],
  [200, 83, 115, 0, 44, 119, 251, 37, 231, 136, 12, 27, 45, 242, 226, 250, 108, 37, 222, 207, 86, 59, 10, 136, 51, 46, 70, 84, 119, 59, 8, 185, 40, 107, 101, 239, 254, 0, 248, 104, 157, 240, 61, 246, 226, 223, 205, 69, 117, 239, 242, 58, 8, 201, 43, 211, 96, 226, 133, 194, 43, 250, 43, 93],
  [9, 233, 31, 137, 223, 208, 162, 82, 247, 154, 151, 12, 174, 197, 88, 20, 205, 87, 10, 142, 65, 236, 42, 194, 92, 51, 189, 138, 254, 71, 154, 112, 184, 231, 68, 211, 99, 188, 125, 170, 49, 54, 37, 208, 203, 76, 30, 168, 198, 76, 135, 87, 120, 53, 233, 183, 65, 107, 70, 21, 187, 130, 222, 249],
  [177, 129, 152, 110, 242, 207, 183, 123, 113, 242, 124, 251, 67, 101, 184, 134, 7, 153, 217, 232, 76, 61, 246, 43, 56, 99, 49, 146, 80, 213, 122, 145, 212, 41, 203, 21, 18, 113, 34, 195, 111, 211, 74, 146, 234, 7, 69, 180, 166, 65, 69, 76, 86, 28, 85, 195, 119, 65, 238, 36, 122, 134, 98, 100],
  [19, 208, 42, 156, 175, 13, 150, 185, 251, 236, 57, 125, 79, 170, 217, 14, 120, 197, 109, 12, 189, 147, 50, 36, 213, 139, 92, 129, 98, 62, 53, 113, 178, 42, 161, 91, 196, 173, 32, 28, 54, 78, 53, 102, 121, 60, 157, 218, 156, 152, 62, 153, 101, 244, 124, 124, 229, 255, 110, 27, 66, 72, 77, 212],
  [145, 204, 149, 36, 180, 170, 52, 111, 198, 228, 9, 233, 75, 40, 184, 169, 137, 20, 145, 174, 98, 126, 71, 230, 15, 12, 211, 109, 144, 3, 78, 185, 122, 133, 149, 252, 179, 90, 7, 211, 250, 165, 252, 33, 62, 117, 155, 11, 234, 3, 203, 130, 197, 138, 55, 17, 201, 222, 41, 155, 126, 119, 144, 75],
  [34, 217, 81, 194, 2, 205, 45, 191, 146, 165, 253, 32, 72, 63, 97, 129, 119, 241, 108, 8, 170, 121, 143, 214, 232, 160, 99, 31, 186, 109, 5, 158, 48, 76, 30, 217, 106, 55, 133, 170, 27, 226, 83, 158, 177, 250, 194, 44, 170, 206, 31, 69, 11, 90, 58, 72, 96, 44, 127, 180, 198, 143, 45, 123],
  [208, 251, 207, 81, 142, 193, 92, 63, 16, 216, 210, 178, 117, 150, 56, 7, 3, 10, 215, 228, 176, 62, 108, 122, 108, 160, 230, 183, 61, 97, 241, 90, 148, 215, 96, 151, 252, 145, 225, 168, 40, 199, 217, 39, 43, 23, 139, 140, 237, 100, 34, 219, 54, 233, 161, 168, 92, 226, 161, 142, 57, 17, 85, 66],
  [190, 99, 102, 172, 236, 85, 115, 118, 167, 26, 69, 15, 134, 41, 121, 246, 14, 100, 43, 142, 218, 252, 16, 78, 175, 70, 145, 120, 75, 180, 130, 69, 243, 215, 159, 9, 60, 209, 246, 49, 213, 82, 23, 174, 47, 159, 48, 241, 125, 155, 161, 185, 138, 174, 69, 224, 36, 97, 225, 219, 155, 222, 18, 31]]


/-- Example 71 / 83: HMAC key (hex transcribed as bytes). -/
def hmacKey : Bytes := [0, 17, 34, 51, 68, 85, 102, 119, 136, 153, 170, 187, 204, 221, 238, 255, 0, 17, 34, 51, 68, 85, 102, 119, 136, 153, 170, 187, 204, 221, 238, 255]

/-- Example 82: base proof value, as characters. -/
def ex82proofValue : List Char := ['u', '2', 'V', '0', 'A', 'h', 'V', 'h', 'A', 'u', 'N', 'x', 'V', 'r', '-', 't', 'k', 'J', '6', 'm', 'Q', '6', 'd', 'Y', 'M', 'D', 'T', 'Y', '7', 'Z', 'U', 'M', 'G', '2', 'S', 'c', 'D', '5', 'Q', 'N', 'i', 'E', 'M', 'o', 'p', 'Y', 'Z', '2', 'O', '0', 'g', 'Q', 'Z', 'S', '6', 'P', 'Y', 'b', 'j', 'H', 'N', 'v', 'J', 'n', '0', '7', 'p', '1', 'f', 'J', 'f', 'D', 'M', 'H', 'B', '9', 'E', '9', 'f', 'o', '5', 'q', '-', 'y', 'a', 'U', 'M', '3', '1', 'G', 'b', 'R', 'X', '4', 'F', 'g', 'j', 'g', 'C', 'Q', 'C', 'K', 'n', 'L', 'O', 'G', 'b', 'Y', '_', 'F', 'u', 'M', '-', 'A', 'S', 'p', 'S', 'k', 'k', 'O', 'x', 's', 'I', 'R', '2', 'E', '8', 'n', '7', 'M', 'l', '2', 'q', '1', 'U', 'Q', '6', 't', 'E', 'w', 'z', 'i', '5', 'N', 'Y', 'I', 'A', 'A', 'R', 'I', 'j', 'N', 'E', 'V', 'W', 'Z', '3', 'i', 'J', 'm', 'q', 'u', '8', 'z', 'd', '7', 'v', '8', 'A', 'E', 'S', 'I', 'z', 'R', 'F', 'V', 'm', 'd', '4', 'i', 'Z', 'q', 'r', 'v', 'M', '3', 'e', '7', '_', 'l', 'F', 'h', 'A', '_', 'Z', 'H', 's', 'S', 'L', 'N', 'S', 'S', 'W', 'X', '3', 'o', 'U', 'U', '-', 'n', '_', 'o', 'G', 'c', 'F', 'T', 's', 'p', 'v', 'f', 'W', 'M', '4', 'q', 'E', 'U', 'l', '6', 'z', 'K', 'I', 'u', 'w', 'y', 'v', 'e', 'p', 'Z', 'R', '8', 'C', '_', 'u', 'F', 'N', 'b', 'T', 'P', 'u', 'F', 'n', 'm', 'q', 'i', 'C', 'g', '0', 'j', 'M', 'x', 'X', 'T', 'h', 'l', 'N', 'f', '1', 'f', '8', 'q', 'L', '4', '1', 'T', 'B', 's', 'w', '9', '1', 'h', 'A', 'y', 'S', '5', 'u', 'p', 'f', 'Z', 'T', 'Q', '8', 'c', 'E', 'r', 'J', 'R', 'Q', '2', 'k', '1', 'V', '-', 'H', 'N', 'C', 'g', 'p', 'u', 'b', 'r', 'X', 'r', '6', 'z', 'o', 'M', 'A', 'o', 'I', 'e', 'b', 'y', 'Z', 'c', 'u', 'x', 'I', 'e', 'e', '6', '7', 'q', 'v', '_', 'Z', 'r', 'Z', '4', '_', 'k', 'd', 'K', 'R', 'l', 'x', 'y', 'P', '_', 'l', '1', '2', 'h', 'J', 'f', 'W', 'L', '6', 'J', 'y', 'V', 'q', 'f', 'g', 'O', '_', 'm', 'V', 'h', 'A', 'X', 'Z', 'j', '3', '2', 'A', 'C', 'u', 'K', 'q', 'Y', 'p', 'J', '6', 'Z', 'e', 'A', '0', 'W', 'l', 'r', 'g', 'L', 'f', 'B', 'B', 'y', 'c', '0', 'm', '3', 'h', 'U', 'l', 'p', 'j', 'Q', 'x', 'u', 'T', 'Y', 'M', 'J', 'C', 'F', 'n', 'N', '9', 'I', '3', 'T', 'Q', 'e', 'J', '1', 'O', 'Q', 'K', 'z', 'd', 'C', '_', 'd', 'b', 'B', '3', 'w', 'G', 'U', '0', 'p', 't', 'J', 'Y', 'C', 'E', 'r', 'Y', 'v', 'r', 'F', 'J', 'm', 'A', '1', 'l', 'h', 'A', 'y', 'N', 'c', 'O', '3', 'm', 'e', 'G', 'S', 'z', 'I', 'Z', '3', 'L', 'P', 'D', 'g', 'x', 'Q', 'B', 'y', 'g', 'a', 'a', 'x', 'f', 'j', 'b', 'n', 'i', 'c', 'U', '1', 'f', 'V', '_', 'N', 'n', 'x', '2', 'M', 'g', '0', 'e', 'C', 'p', '-', 'k', 'k', 'X', 'V', 'R', 'r', 'd', 'g', 'R', 'p', 'B', 'X', 'h', 'm', '8', 'w', 'y', 'w', 'B', 'f', 'v', 'W', '6', 'A', 'u', 'g', 'f', '7', 'W', 'c', 's', 'c', 'n', 'E', 'S', 'M', 'L', 'E', 'F', 'h', 'A', 'O', 'm', 'J', 'j', 'W', 'Q', 'q', '3', '-', '8', 'T', 'l', '7', '3', 'v', 'G', 'w', '_', 'a', '5', 'z', 'd', 'i', 'p', 'b', 'H', 'x', 'N', 'm', 'h', '8', 'S', 'B', 'h', 'I', 'h', 'P', 'K', 'O', 'a', 'U', 'P', 'O', 'd', 'e', '1', 'b', 'W', 'N', 'l', '6', 't', 'Y', 'F', 'S', '9', 'v', 'k', 'u', 'X', 'G', 'y', 'd', 'p', '1', 'h', 'h', 'B', 'o', '_', 'c', 'j', 'a', 'n', 'Q', '0', '5', 'f', 'G', 'w', '9', 'u', 'L', 'o', '_', 'F', 'h', 'A', '9', 'f', 'H', '-', 'K', 'Z', 'C', 'v', 'W', 'T', 'Y', 'c', 'z', 'U', 'h', 'j', 'N', 'Z', 'Q', 'F', 'F', 'k', 'z', 'm', 'o', 'I', 'B', '9', '_', 't', '0', 't', 'G', 'X', 'K', 'C', 'b', 'm', 't', '5', '7', 'g', 'U', 'd', '8', 'W', '9', 'd', '_', 'E', 'P', 'V', 'f', 't', 'D', 'V', 'd', '0', 'O', '5', 'T', 'E', '9', 'X', '3', 'V', 'e', 'E', '-', '7', 'B', 'K', 'm', '_', 'K', '2', 't', 'y', 'W', 'P', 'X', 'F', 'l', 'V', 'J', 'F', 'h', 'A', 'R', 'L', 'a', 'D', 'M', 'N', 'G', 'x', 'L', 'O', '7', 'G', 'w', 'H', '7', 'V', 'Y', 'F', 'h', '7', 'a', '_', '1', 'J', 'y', 'D', 'H', '6', 'k', 'M', 'G', 'o', 'c', 'l', 'p', 'B', 'o', '-', 'M', 'k', 'f', 'y', 'l', 'Q', 'v', 'P', '5', 'R', 'o', 'L', 'J', 'r', '9', 'C', 'L', 'p', 'T', '4', 'E', 'Q', 'A', 'd', 'w', 'X', 's', 'b', 'k', '7', 'P', '4', 'J', 'C', 'N', 'F', 'e', 's', 'x', 'c', 'G', 'f', 'I', 'U', '2', 'l', '4', 'V', 'h', 'A', 'w', 'p', 'd', 'E', 'u', 'b', '-', '2', 'i', 'i', 'U', 'O', 's', 'X', 'q', 'v', 'S', 'U', 'F', 'q', 'i', 'n', 'e', 'l', '7', 't', 'A', 'b', '4', 'Y', 'w', 'y', 'e', 'K', 'N', '4', 'T', 'b', 'j', '2', 'c', 'x', 'v', 'a', 'P', 'a', 'l', 'W', 'h', 'V', 'v', 'C', 'f', 'z', 'v', 'J', 'H', 'j', '-', 'D', 'M', 'T', 'c', 'e', 'E', 'A', 'c', 'i', '_', 'C', 'I', '7', '7', 'L', 'R', 'w', 'c', 'q', 'R', 'b', 'd', 'l', 'O', '-', 'C', 'F', 'h', 'A', 'K', '2', 'b', 'S', 'l', 'v', 'L', 'Q', 'n', '_', 'K', 'A', '1', 'M', '3', 's', 'H', 'Q', 'K', '2', 'w', '4', 'B', 'l', '7', 'T', 'b', 'J', 'm', '2', '2', '0', 'C', 'p', 'q', 'A', 'D', '0', '-', 'u', 'p', 'G', 'G', 'H', 'x', '7', 'Q', 's', 'b', 'L', 'I', 'y', 't', 'R', 'A', '7', 'y', 'I', 'R', 'F', '9', 'e', 'H', 'z', 'L', 'I', 'l', 'p', 'I', 'H', 'F', 'U', 'b', 'z', 'F', 'q', 'g', '2', 'z', 'T', 'G', 'p', 'e', 'f', 'j', 'V', 'h', 'A', 'A', 'W', '_', 'f', 'J', 'B', 'i', 'a', '3', 'v', 'p', '3', 'P', 'C', 'a', 't', 'L', 'g', 'S', 'C', 'r', 'r', '9', '0', 'p', '7', 'u', 'N', 'W', 'h', 'Q', 'n', 'I', '9', 'Q', '9', 'G', 'K', '3', 'A', 'S', 'c', 'Q', 'I', '-', 'q', '_', 'c', '7', '4', 'u', 'x', 'H', 'N', 'y', 'c', 'c', 'o', '2', 'P', 'd', 'G', 'r', 'j', 'L', 'g', 'M', 'Z', 'd', '2', 'e', '7', 'G', 'q', 'k', 'f', '1', 'h', 'q', 'P', 'x', 'J', 'k', '6', 'v', 'l', 'h', 'A', '5', '-', '5', 'C', 'C', 'q', 'A', 'n', 'u', 'k', 'Z', 'x', 'u', 'S', 'b', 'C', 'n', 'i', 'x', 'X', 'T', '5', 'R', 'G', 'F', 'm', 'C', 'g', 's', '9', 'b', 'I', 'K', 'M', 'z', 'l', 'A', 'x', 'T', 'Z', '4', 'e', 'T', 'D', 'R', 'u', '0', 'R', 'k', '1', 'K', 't', '9', 'h', 'Q', 'c', 'Z', 'u', 'L', '8', '5', 'K', 'L', 'L', 'd', 'I', 'b', 'D', '-', 'B', 'z', 'E', 'L', 'j', 'i', 'K', 'X', '5', 'I', 'S', 'h', 'W', 'd', '9', 'l', 'F', 'h', 'A', '_', '1', 'F', 'u', 'H', 'F', 'm', 'e', '8', 'j', 'd', '5', 'z', 'd', 'W', 'm', 'r', 'j', 'S', 'n', '2', 'x', 'o', 'd', 'J', 'E', 'U', 'U', '0', 'y', 'M', 'I', 'q', 'A', 'l', '1', 'L', 'm', 'w', 't', 'E', 'S', '5', 'a', 'e', '0', 'c', 'z', 'Y', 'M', 'C', '4', 'y', 'v', 'J', '5', 'S', 'a', 'o', 'W', 'H', 'R', 'C', 'H', 'b', 'R', 'n', 'H', 'e', '1', 'D', 'n', 'Y', 'W', 'B', 'z', 'b', 'x', '6', 'k', 'z', '9', '7', '6', 'o', 'l', 'h', 'A', 'y', 'F', 'N', 'z', 'A', 'C', 'x', '3', '-', 'y', 'X', 'n', 'i', 'A', 'w', 'b', 'L', 'f', 'L', 'i', '-', 'm', 'w', 'l', '3', 's', '9', 'W', 'O', 'w', 'q', 'I', 'M', 'y', '5', 'G', 'V', 'H', 'c', '7', 'C', 'L', 'k', 'o', 'a', '2', 'X', 'v', '_', 'g', 'D', '4', 'a', 'J', '3', 'w', 'P', 'f', 'b', 'i', '3', '8', '1', 'F', 'd', 'e', '_', 'y', 'O', 'g', 'j', 'J', 'K', '9', 'N', 'g', '4', 'o', 'X', 'C', 'K', '_', 'o', 'r', 'X', 'V', 'h', 'A', 'C', 'e', 'k', 'f', 'i', 'd', '_', 'Q', 'o', 'l', 'L', '3', 'm', 'p', 'c', 'M', 'r', 's', 'V', 'Y', 'F', 'M', '1', 'X', 'C', 'o', '5', 'B', '7', 'C', 'r', 'C', 'X', 'D', 'O', '9', 'i', 'v', '5', 'H', 'm', 'n', 'C', '4', '5', '0', 'T', 'T', 'Y', '7', 'x', '9', 'q', 'j', 'E', '2', 'J', 'd', 'D', 'L', 'T', 'B', '6', 'o', 'x', 'k', 'y', 'H', 'V', '3', 'g', '1', '6', 'b', 'd', 'B', 'a', '0', 'Y', 'V', 'u', '4', 'L', 'e', '-', 'V', 'h', 'A', 's', 'Y', 'G', 'Y', 'b', 'v', 'L', 'P', 't', '3', 't', 'x', '8', 'n', 'z', '7', 'Q', '2', 'W', '4', 'h', 'g', 'e', 'Z', '2', 'e', 'h', 'M', 'P', 'f', 'Y', 'r', 'O', 'G', 'M', 'x', 'k', 'l', 'D', 'V', 'e', 'p', 'H', 'U', 'K', 'c', 's', 'V', 'E', 'n', 'E', 'i', 'w', '2', '_', 'T', 'S', 'p', 'L', 'q', 'B', '0', 'W', '0', 'p', 'k', 'F', 'F', 'T', 'F', 'Y', 'c', 'V', 'c', 'N', '3', 'Q', 'e', '4', 'k', 'e', 'o', 'Z', 'i', 'Z', 'F', 'h', 'A', 'E', '9', 'A', 'q', 'n', 'K', '8', 'N', 'l', 'r', 'n', '7', '7', 'D', 'l', '9', 'T', '6', 'r', 'Z', 'D', 'n', 'j', 'F', 'b', 'Q', 'y', '9', 'k', 'z', 'I', 'k', '1', 'Y', 't', 'c', 'g', 'W', 'I', '-', 'N', 'X', 'G', 'y', 'K', 'q', 'F', 'b', 'x', 'K', '0', 'g', 'H', 'D', 'Z', 'O', 'N', 'W', 'Z', '5', 'P', 'J', '3', 'a', 'n', 'J', 'g', '-', 'm', 'W', 'X', '0', 'f', 'H', 'z', 'l', '_', '2', '4', 'b', 'Q', 'k', 'h', 'N', '1', 'F', 'h', 'A', 'k', 'c', 'y', 'V', 'J', 'L', 'S', 'q', 'N', 'G', '_', 'G', '5', 'A', 'n', 'p', 'S', 'y', 'i', '4', 'q', 'Y', 'k', 'U', 'k', 'a', '5', 'i', 'f', 'k', 'f', 'm', 'D', 'w', 'z', 'T', 'b', 'Z', 'A', 'D', 'T', 'r', 'l', '6', 'h', 'Z', 'X', '8', 's', '1', 'o', 'H', '0', '_', 'q', 'l', '_', 'C', 'E', '-', 'd', 'Z', 's', 'L', '6', 'g', 'P', 'L', 'g', 's', 'W', 'K', 'N', 'x', 'H', 'J', '3', 'i', 'm', 'b', 'f', 'n', 'e', 'Q', 'S', '1', 'h', 'A', 'I', 't', 'l', 'R', 'w', 'g', 'L', 'N', 'L', 'b', '-', 'S', 'p', 'f', '0', 'g', 'S', 'D', '9', 'h', 'g', 'X', 'f', 'x', 'b', 'A', 'i', 'q', 'e', 'Y', '_', 'W', '6', 'K', 'B', 'j', 'H', '7', 'p', 't', 'B', 'Z', '4', 'w', 'T', 'B', '7', 'Z', 'a', 'j', 'e', 'F', 'q', 'h', 'v', 'i', 'U', '5', '6', 'x', '-', 's', 'I', 's', 'q', 's', '4', 'f', 'R', 'Q', 't', 'a', 'O', 'k', 'h', 'g', 'L', 'H', '-', '0', 'x', 'o', '8', 't', 'e', '1', 'h', 'A', '0', 'P', 'v', 'P', 'U', 'Y', '7', 'B', 'X', 'D', '8', 'Q', '2', 'N', 'K', 'y', 'd', 'Z', 'Y', '4', 'B', 'w', 'M', 'K', '1', '-', 'S', 'w', 'P', 'm', 'x', '6', 'b', 'K', 'D', 'm', 't', 'z', '1', 'h', '8', 'V', 'q', 'U', '1', '2', 'C', 'X', '_', 'J', 'H', 'h', 'q', 'C', 'j', 'H', '2', 'S', 'c', 'r', 'F', '4', 'u', 'M', '7', 'W', 'Q', 'i', '2', 'z', 'b', 'p', 'o', 'a', 'h', 'c', '4', 'q', 'G', 'O', 'O', 'R', 'F', 'V', 'Q', 'l', 'h', 'A', 'v', 'm', 'N', 'm', 'r', 'O', 'x', 'V', 'c', '3', 'a', 'n', 'G', 'k', 'U', 'P', 'h', 'i', 'l', '5', '9', 'g', '5', 'k', 'K', '4', '7', 'a', '_', 'B', 'B', 'O', 'r', '0', 'a', 'R', 'e', 'E', 'u', '0', 'g', 'k', 'X', 'z', '1', '5', '8', 'J', 'P', 'N', 'H', '2', 'M', 'd', 'V', 'S', 'F', '6', '4', 'v', 'n', 'z', 'D', 'x', 'f', 'Z', 'u', 'h', 'u', 'Y', 'q', 'u', 'R', 'e', 'A', 'k', 'Y', 'e', 'H', 'b', 'm', '9', '4', 'S', 'H', '4', 'F', 'n', 'L', '2', 'l', 'z', 'c', '3', 'V', 'l', 'c', 'g']


/-- Example 89: label map. -/
def ex89labelMap : List (String × String) := [("c14n0", "u3Lv2QpFgo-YAegc1cQQKWJFW2sEjQF6FfuZ0VEoMKHg"), ("c14n1", "u4YIOZn1MHES1Z4Ij2hWZG3R4dEYBqg5fHTyDEvYhC38")]


/-- Example 89: filtered signatures (hex transcribed as bytes). -/
def ex89signatures : List Bytes := [
  [253, 145, 236, 72, 179, 82, 73, 101, 247, 161, 69, 62, 159, 250, 6, 112, 84, 236, 166, 247, 214, 51, 138, 132, 82, 94, 179, 40, 139, 176, 202, 247, 169, 101, 31, 2, 254, 225, 77, 109, 51, 238, 22, 121, 170, 136, 40, 52, 140, 204, 87, 78, 25, 77, 127, 87, 252, 168, 190, 53, 76, 27, 48, 247],
  [201, 46, 110, 165, 246, 83, 67, 199, 4, 172, 148, 80, 218, 77, 85, 248, 115, 66, 130, 155, 155, 173, 122, 250, 206, 131, 0, 160, 135, 155, 201, 151, 46, 196, 135, 158, 235, 186, 175, 253, 154, 217, 227, 249, 29, 41, 25, 113, 200, 255, 229, 215, 104, 73, 125, 98, 250, 39, 37, 106, 126, 3, 191, 153],
  [43, 102, 210, 150, 242, 208, 159, 242, 128, 212, 205, 236, 29, 2, 182, 195, 128, 101, 237, 54, 201, 155, 109, 180, 10, 154, 128, 15, 79, 174, 164, 97, 135, 199, 180, 44, 108, 178, 50, 181, 16, 59, 200, 132, 69, 245, 225, 243, 44, 137, 105, 32, 113, 84, 111, 49, 106, 131, 108, 211, 26, 151, 159, 141],
  [9, 233, 31, 137, 223, 208, 162, 82, 247, 154, 151, 12, 174, 197, 88, 20, 205, 87, 10, 142, 65, 236, 42, 194, 92, 51, 189, 138, 254, 71, 154, 112, 184, 231, 68, 211, 99, 188, 125, 170, 49, 54, 37, 208, 203, 76, 30, 168, 198, 76, 135, 87, 120, 53, 233, 183, 65, 107, 70, 21, 187, 130, 222, 249],
  [177, 129, 152, 110, 242, 207, 183, 123, 113, 242, 124, 251, 67, 101, 184, 134, 7, 153, 217, 232, 76, 61, 246, 43, 56, 99, 49, 146, 80, 213, 122, 145, 212, 41, 203, 21, 18, 113, 34, 195, 111, 211, 74, 146, 234, 7, 69, 180, 166, 65, 69, 76, 86, 28, 85, 195, 119, 65, 238, 36, 122, 134, 98, 100],
  [19, 208, 42, 156, 175, 13, 150, 185, 251, 236, 57, 125, 79, 170, 217, 14, 120, 197, 109, 12, 189, 147, 50, 36, 213, 139, 92, 129, 98, 62, 53, 113, 178, 42, 161, 91, 196, 173, 32, 28, 54, 78, 53, 102, 121, 60, 157, 218, 156, 152, 62, 153, 101, 244, 124, 124, 229, 255, 110, 27, 66, 72, 77, 212]]


/-- Example 90: derived proof value, as characters. -/
def ex90proofValue : List Char := ['u', '2', 'V', '0', 'B', 'h', 'V', 'h', 'A', 'u', 'N', 'x', 'V', 'r', '-', 't', 'k', 'J', '6', 'm', 'Q', '6', 'd', 'Y', 'M', 'D', 'T', 'Y', '7', 'Z', 'U', 'M', 'G', '2', 'S', 'c', 'D', '5', 'Q', 'N', 'i', 'E', 'M', 'o', 'p', 'Y', 'Z', '2', 'O', '0', 'g', 'Q', 'Z', 'S', '6', 'P', 'Y', 'b', 'j', 'H', 'N', 'v', 'J', 'n', '0', '7', 'p', '1', 'f', 'J', 'f', 'D', 'M', 'H', 'B', '9', 'E', '9', 'f', 'o', '5', 'q', '-', 'y', 'a', 'U', 'M', '3', '1', 'G', 'b', 'R', 'X', '4', 'F', 'g', 'j', 'g', 'C', 'Q', 'C', 'K', 'n', 'L', 'O', 'G', 'b', 'Y', '_', 'F', 'u', 'M', '-', 'A', 'S', 'p', 'S', 'k', 'k', 'O', 'x', 's', 'I', 'R', '2', 'E', '8', 'n', '7', 'M', 'l', '2', 'q', '1', 'U', 'Q', '6', 't', 'E', 'w', 'z', 'i', '5', 'O', 'G', 'W', 'E', 'D', '9', 'k', 'e', 'x', 'I', 's', '1', 'J', 'J', 'Z', 'f', 'e', 'h', 'R', 'T', '6', 'f', '-', 'g', 'Z', 'w', 'V', 'O', 'y', 'm', '9', '9', 'Y', 'z', 'i', 'o', 'R', 'S', 'X', 'r', 'M', 'o', 'i', '7', 'D', 'K', '9', '6', 'l', 'l', 'H', 'w', 'L', '-', '4', 'U', '1', 't', 'M', '-', '4', 'W', 'e', 'a', 'q', 'I', 'K', 'D', 'S', 'M', 'z', 'F', 'd', 'O', 'G', 'U', '1', '_', 'V', '_', 'y', 'o', 'v', 'j', 'V', 'M', 'G', 'z', 'D', '3', 'W', 'E', 'D', 'J', 'L', 'm', '6', 'l', '9', 'l', 'N', 'D', 'x', 'w', 'S', 's', 'l', 'F', 'D', 'a', 'T', 'V', 'X', '4', 'c', '0', 'K', 'C', 'm', '5', 'u', 't', 'e', 'v', 'r', 'O', 'g', 'w', 'C', 'g', 'h', '5', 'v', 'J', 'l', 'y', '7', 'E', 'h', '5', '7', 'r', 'u', 'q', '_', '9', 'm', 't', 'n', 'j', '-', 'R', '0', 'p', 'G', 'X', 'H', 'I', '_', '-', 'X', 'X', 'a', 'E', 'l', '9', 'Y', 'v', 'o', 'n', 'J', 'W', 'p', '-', 'A', '7', '-', 'Z', 'W', 'E', 'A', 'r', 'Z', 't', 'K', 'W', '8', 't', 'C', 'f', '8', 'o', 'D', 'U', 'z', 'e', 'w', 'd', 'A', 'r', 'b', 'D', 'g', 'G', 'X', 't', 'N', 's', 'm', 'b', 'b', 'b', 'Q', 'K', 'm', 'o', 'A', 'P', 'T', '6', '6', 'k', 'Y', 'Y', 'f', 'H', 't', 'C', 'x', 's', 's', 'j', 'K', '1', 'E', 'D', 'v', 'I', 'h', 'E', 'X', '1', '4', 'f', 'M', 's', 'i', 'W', 'k', 'g', 'c', 'V', 'R', 'v', 'M', 'W', 'q', 'D', 'b', 'N', 'M', 'a', 'l', '5', '-', 'N', 'W', 'E', 'A', 'J', '6', 'R', '-', 'J', '3', '9', 'C', 'i', 'U', 'v', 'e', 'a', 'l', 'w', 'y', 'u', 'x', 'V', 'g', 'U', 'z', 'V', 'c', 'K', 'j', 'k', 'H', 's', 'K', 's', 'J', 'c', 'M', '7', '2', 'K', '_', 'k', 'e', 'a', 'c', 'L', 'j', 'n', 'R', 'N', 'N', 'j', 'v', 'H', '2', 'q', 'M', 'T', 'Y', 'l', '0', 'M', 't', 'M', 'H', 'q', 'j', 'G', 'T', 'I', 'd', 'X', 'e', 'D', 'X', 'p', 't', '0', 'F', 'r', 'R', 'h', 'W', '7', 'g', 't', '7', '5', 'W', 'E', 'C', 'x', 'g', 'Z', 'h', 'u', '8', 's', '-', '3', 'e', '3', 'H', 'y', 'f', 'P', 't', 'D', 'Z', 'b', 'i', 'G', 'B', '5', 'n', 'Z', '6', 'E', 'w', '9', '9', 'i', 's', '4', 'Y', 'z', 'G', 'S', 'U', 'N', 'V', '6', 'k', 'd', 'Q', 'p', 'y', 'x', 'U', 'S', 'c', 'S', 'L', 'D', 'b', '9', 'N', 'K', 'k', 'u', 'o', 'H', 'R', 'b', 'S', 'm', 'Q', 'U', 'V', 'M', 'V', 'h', 'x', 'V', 'w', '3', 'd', 'B', '7', 'i', 'R', '6', 'h', 'm', 'J', 'k', 'W', 'E', 'A', 'T', '0', 'C', 'q', 'c', 'r', 'w', '2', 'W', 'u', 'f', 'v', 's', 'O', 'X', '1', 'P', 'q', 't', 'k', 'O', 'e', 'M', 'V', 't', 'D', 'L', '2', 'T', 'M', 'i', 'T', 'V', 'i', '1', 'y', 'B', 'Y', 'j', '4', '1', 'c', 'b', 'I', 'q', 'o', 'V', 'v', 'E', 'r', 'S', 'A', 'c', 'N', 'k', '4', '1', 'Z', 'n', 'k', '8', 'n', 'd', 'q', 'c', 'm', 'D', '6', 'Z', 'Z', 'f', 'R', '8', 'f', 'O', 'X', '_', 'b', 'h', 't', 'C', 'S', 'E', '3', 'U', 'o', 'g', 'B', 'Y', 'I', 'N', 'y', '7', '9', 'k', 'K', 'R', 'Y', 'K', 'P', 'm', 'A', 'H', 'o', 'H', 'N', 'X', 'E', 'E', 'C', 'l', 'i', 'R', 'V', 't', 'r', 'B', 'I', '0', 'B', 'e', 'h', 'X', '7', 'm', 'd', 'F', 'R', 'K', 'D', 'C', 'h', '4', 'A', 'V', 'g', 'g', '4', 'Y', 'I', 'O', 'Z', 'n', '1', 'M', 'H', 'E', 'S', '1', 'Z', '4', 'I', 'j', '2', 'h', 'W', 'Z', 'G', '3', 'R', '4', 'd', 'E', 'Y', 'B', 'q', 'g', '5', 'f', 'H', 'T', 'y', 'D', 'E', 'v', 'Y', 'h', 'C', '3', '-', 'E', 'A', 'A', 'Q', 'F', 'B', 'w']


/-- Example 73: Mandatory Pointers. -/
def ex73 : List String := ["/issuer"]
/-- Example 84: Selective Disclosure Pointers. -/
def ex84 : List String := ["/validFrom", "/validUntil", "/credentialSubject/birthCountry"]

/-- The Multibase public key of Example 81 decodes to a P-256 Multikey: 0x8024 and a 33-byte
compressed key, 35 bytes. -/
theorem ex81_public_key :
    multibaseDecode ex81publicKey = some (.z, ex81publicKeyBytes) ∧ ex81publicKeyBytes.length = 35 ∧
    ex81publicKeyBytes.take 2 = [0x80, 0x24] := by decide +kernel

/-- 3.4.10: pointer parsing. -/
theorem pointer_paths :
    jsonPointerToPaths "/credentialSubject/birthCountry" = [.key "credentialSubject", .key "birthCountry"] ∧
    jsonPointerToPaths "/credentialSubject/type/1" = [.key "credentialSubject", .key "type", .idx 1] ∧
    jsonPointerToPaths "/a~1b/m~0n" = [.key "a/b", .key "m~n"] := by decide +kernel

/-- 3.4.13: selecting the combined pointers (Examples 73 and 84) from Example 72 gives the
reveal document of Example 85 (member order aside). -/
theorem select_ex85 :
    (match selectJsonLd (ex73 ++ ex84) ex72 with
     | .ok (some d) => Json.eqU 64 d ex85
     | _ => false) = true := by decide +kernel

/-- 3.4.13 step 1: no pointers, no selection. -/
theorem select_empty : (match selectJsonLd [] ex72 with | .ok none => true | _ => false) = true := by
  decide +kernel

/-- 3.4.12 step 5.3: a pointer that does not match is an error. -/
theorem select_missing :
    (match selectJsonLd ["/credentialSubject/nickname"] ex72 with
     | .error .PROOF_GENERATION_ERROR => true | _ => false) = true := by decide +kernel

/-- The HMAC labels of Example 76 for the canonical labels of Example 75. -/
def hmacLabels : List (String × String) :=
  [("c14n0", "u4YIOZn1MHES1Z4Ij2hWZG3R4dEYBqg5fHTyDEvYhC38"),
   ("c14n1", "u3Lv2QpFgo-YAegc1cQQKWJFW2sEjQF6FfuZ0VEoMKHg"),
   ("c14n2", "uVkUuBrlOaELGVQWJD4M_qW5bcKEHWGNbOrPA_qAOKKw")]

/-- 3.4.1 step 3 / 3.4.14: relabelling the sample of Example 75 with the HMAC labels and putting
the result in code point order gives the corresponding statements of Example 76 in their
order; without sorting the order differs. -/
theorem relabel_ex76 :
    sortCharLists (ex75sample.map (relabelChars hmacLabels)) = ex76sample ∧
    ex75sample.map (relabelChars hmacLabels) ≠ ex76sample := by decide +kernel

/-- 3.5.4 step 9: Example 86 to Example 87. -/
theorem adjusted_mandatory_indexes :
    mandatoryIndexesOf [0, 1, 2, 9, 12, 13, 16, 17, 18, 19] [0, 12, 13, 17] = [0, 4, 5, 7] := by decide

/-- 3.5.4 step 10: the signatures kept are those at positions 0, 1, 8, 13, 14, 15 of the
twenty non-mandatory signatures (Example 88), and they are Example 89's signatures. -/
theorem filtered_signatures :
    filterSignatures ex81signatures [0, 12, 13, 17] [1, 2, 9, 12, 13, 16, 18, 19] = ex89signatures := by
  decide +kernel

/-- 3.5.3 parseBaseProofValue on Example 82 recovers the components of Example 81 (with the
HMAC key of Example 71 and the mandatory pointers of Example 73). -/
theorem parse_ex82 :
    (match parseBaseProofValueChars ex82proofValue with
     | .ok bp =>
       bp.baseSignature == ex81baseSignature && bp.publicKey == ex81publicKeyBytes &&
       bp.hmacKey == hmacKey && bp.signatures == ex81signatures && bp.mandatoryPointers == ex73
     | .error _ => false) = true := by decide +kernel

/-- 3.5.2 serializeBaseProofValue on the components of Example 81 gives Example 82's proof
value. -/
theorem serialize_ex82 :
    serializeBaseProofValueChars ex81baseSignature ex81publicKeyBytes hmacKey ex81signatures ex73
      = ex82proofValue := by decide +kernel

/-- 3.5.8 step 4 as written rejects Example 90: its proof-scoped public key has 35 bytes, not
36 (Observation 7). -/
theorem parse_ex90_literal :
    (match parseDerivedProofValueChars ex90proofValue with
     | .error .PROOF_VERIFICATION_ERROR => true | _ => false) = true := by decide +kernel

/-- With a 35-byte key length, 3.5.8 recovers Example 89 from Example 90. -/
theorem parse_ex90_35 :
    (match parseDerivedProofValueChars ex90proofValue 35 with
     | .ok dp =>
       dp.baseSignature == ex81baseSignature && dp.publicKey == ex81publicKeyBytes &&
       dp.signatures == ex89signatures && dp.labelMap == ex89labelMap &&
       dp.mandatoryIndexes == [0, 4, 5, 7]
     | .error _ => false) = true := by decide +kernel

/-- 3.5.7 serializeDerivedProofValue on Example 89 gives Example 90's proof value. -/
theorem serialize_ex90 :
    (match serializeDerivedProofValueChars ex81baseSignature ex81publicKeyBytes ex89signatures
        ex89labelMap [0, 4, 5, 7] with
     | .ok pv => pv == ex90proofValue
     | .error _ => false) = true := by decide +kernel

/-- Observation 8: the HMAC label `u3Lv2QpF...` of Example 76 is the RFC 4648 base64url form of
a 32-byte digest; decoded with the Controlled Identifiers 3.2 radix algorithm (which CID 2.4
prescribes for the `u` header) it gives 33 bytes. -/
theorem cid_radix_differs :
    ((base64urlNoPadDecode "3Lv2QpFgo-YAegc1cQQKWJFW2sEjQF6FfuZ0VEoMKHg".toList).map List.length) = some 32 ∧
    ((multibaseDecode "u3Lv2QpFgo-YAegc1cQQKWJFW2sEjQF6FfuZ0VEoMKHg").map (·.2.length)) = some 33 := by
  decide +kernel

/-- 3.5.5 / 3.5.6: compressing and decompressing Example 89's label map gives it back. -/
theorem label_map_roundtrip :
    (compressLabelMap ex89labelMap).map decompressLabelMap = some ex89labelMap := by decide +kernel

/-- 3.4.5 / 3.4.6: skolemization and deskolemization of an N-Quad. -/
theorem skolem_roundtrip :
    skolemizeNQuads ["_:b0 <http://ex.org/p> _:b1 .\n"] "custom-scheme" =
      ["<urn:custom-scheme:b0> <http://ex.org/p> <urn:custom-scheme:b1> .\n"] ∧
    deskolemizeNQuads ["<urn:custom-scheme:b0> <http://ex.org/p> <urn:custom-scheme:b1> .\n"] "custom-scheme" =
      ["_:b0 <http://ex.org/p> _:b1 .\n"] := by decide +kernel

/-- 3.4.7 on a small expanded document: unlabeled nodes get `urn:custom-scheme:_r_N`, a blank
node label is kept as `urn:custom-scheme:b0`, values are untouched. -/
theorem skolemize_expanded :
    Json.eqF 16 (skolemizeExpandedJsonLd
      (a [o [("http://ex.org/p", a [o [("@value", s "x")]]),
             ("http://ex.org/q", a [o [("@id", s "_:b0")], o [("http://ex.org/r", a [o [("@value", s "y")]])]])]])
      "custom-scheme:" "r" 0).1
      (a [o [("http://ex.org/p", a [o [("@value", s "x")]]),
             ("http://ex.org/q", a [o [("@id", s "urn:custom-scheme:b0")],
                                    o [("http://ex.org/r", a [o [("@value", s "y")]]), ("@id", s "urn:custom-scheme:_r_0")]]),
             ("@id", s "urn:custom-scheme:_r_1")]]) = true := by decide +kernel

end EcdsaSdVectors
end Owl2Verify.SemWeb.Full.VcDataIntegrity
