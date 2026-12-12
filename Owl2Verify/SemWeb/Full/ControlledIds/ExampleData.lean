import Owl2Verify.SemWeb.Full.ControlledIds.Vocab
/-!
# Controlled Identifiers v1.0: the document's examples as values

Examples 1 to 35 of the document, written as `Value`s.  Changes, all forced by the examples
not being JSON: the `//` comments of Examples 12 to 17 and 22 are dropped; the `...` of
Examples 13 to 17 are dropped (only the shown members are kept); the missing comma in the
`assertionMethod` arrays of Examples 29 and 35 is supplied.  Examples 18 and 19 (JavaScript)
and 23, 24 (RDF triples) are not data of this kind.
-/

namespace Owl2Verify.SemWeb.Full.ControlledIds.Ex

open Owl2Verify.SemWeb.Full.ControlledIds

/-- Shorthands. -/
abbrev s (x : String) : Value := .str x
abbrev o (kvs : List (String × Value)) : Value := .obj kvs
abbrev a (xs : List Value) : Value := .arr xs

def ctx : String × Value := ("@context", s "https://www.w3.org/ns/cid/v1")

def mk123 : String := "z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"

/-- The Multikey method of Examples 1, 3 (and the first method of 7, 8). -/
def authnKey123 : Value :=
  o [("id", s "https://controller.example#authn-key-123"), ("type", s "Multikey"),
     ("controller", s "https://controller.example"), ("publicKeyMultibase", s mk123)]

/-- Example 1: Controlled Identifier Document in JSON-LD format using Multikey. -/
def ex1 : Value := o [ctx, ("id", s "https://controller.example"), ("authentication", a [authnKey123])]

def jwk20240828 : Value :=
  o [("kid", s "key-20240828"), ("kty", s "EC"), ("crv", s "P-256"), ("alg", s "ES256"),
     ("x", s "f83OJ3D2xF1Bg8vub9tLe1gHMzV76e8Tus9uPHvRVEU"),
     ("y", s "x_FEzRu9m36HLN_tue659LNpXW6pCyStikYjKIWI5a0")]

/-- Example 2: Controlled Identifier Document in JSON format using JsonWebKey. -/
def ex2 : Value :=
  o [("id", s "https://controller.example/101"),
     ("verificationMethod", a [o [("id", s "https://controller.example/101#key-20240828"),
        ("type", s "JsonWebKey"), ("controller", s "https://controller.example/101"),
        ("publicKeyJwk", jwk20240828)]]),
     ("authentication", a [s "#key-20240828"])]

/-- Example 3: Usage of the `id` property (same as Example 1). -/
def ex3 : Value := ex1

/-- Example 4: Controlled identifier document with a controller property. -/
def ex4 : Value :=
  o [ctx, ("id", s "https://controllerA.example"), ("controller", s "https://controllerB.example/abc"),
     ("authentication", a [o [("id", s "https://controllerA.example#authn-key-123"),
        ("type", s "Multikey"), ("controller", s "https://controllerA.example"),
        ("publicKeyMultibase", s mk123)]])]

/-- Example 5: Controlled identifier document using an alsoKnownAs property. -/
def ex5 : Value :=
  o [ctx, ("id", s "https://controller.example"),
     ("alsoKnownAs", a [s "https://someOtherIdentifier.example/xyz",
        s "https://yetAnotherIdentifier.example/987"]),
     ("authentication", a [authnKey123])]

/-- Example 6: Usage of the service property. -/
def ex6 : Value :=
  o [("id", s "https://controller.example"), ("authentication", a [authnKey123]),
     ("service", a [o [("type", s "https://social.example/ExampleSocialMediaService"),
        ("serviceEndpoint", s "https://warbler.example/sal674")]])]

/-- The first method of Examples 7 and 8 (with `expires`). -/
def expiringKey : Value :=
  o [("id", s "https://controller.example#authn-key-123"), ("type", s "Multikey"),
     ("controller", s "https://controller.example"), ("expires", s "2025-12-01T00:00:00Z"),
     ("publicKeyMultibase", s mk123)]

/-- The second method of Examples 7 and 8 (with `revoked`). -/
def revokedKey : Value :=
  o [("id", s "https://controller.example/101#key-20240828"), ("type", s "JsonWebKey"),
     ("controller", s "https://controller.example/101"), ("revoked", s "2024-12-10T15:28:32Z"),
     ("publicKeyJwk", jwk20240828)]

/-- Example 7: Example verification method structure. -/
def ex7 : Value :=
  o [ctx, ("id", s "https://controller.example"), ("verificationMethod", a [expiringKey, revokedKey])]

/-- Example 8: Verification methods using publicKeyJwk and publicKeyMultibase (same data). -/
def ex8 : Value := ex7

/-- Example 9: Multikey encoding of a Ed25519 public key (a verification method). -/
def ex9 : Value :=
  o [ctx, ("id", s "https://controller.example/123456789abcdefghi#keys-1"), ("type", s "Multikey"),
     ("controller", s "https://controller.example/123456789abcdefghi"),
     ("publicKeyMultibase", s mk123)]

/-- Example 10: JSON Web Key encoding of a secp384r1 (P-384) public key. -/
def ex10 : Value :=
  o [("id", s "https://controller.example/123456789abcdefghi#key-1"), ("type", s "JsonWebKey"),
     ("controller", s "https://controller.example/123456789abcdefghi"),
     ("publicKeyJwk", o [("kid", s "key-1"), ("kty", s "EC"), ("crv", s "P-384"), ("alg", s "ES384"),
        ("x", s "1F14JSzKbwxO-Heqew5HzEt-0NZXAjCu8w-RiuV8_9tMiXrSZdjsWqi4y86OFb5d"),
        ("y", s "dnd8yoq-NOJcBuEYgdVVMmSxonXg-DU90d7C4uPWb_Lkd4WIQQEH0DyeC2KUDMIU")])]

/-- Example 11: JSON Web Key encoding of a secp384r1 (P-384) secret key. -/
def ex11 : Value :=
  o [("id", s "https://controller.example/123456789abcdefghi#key-1"), ("type", s "JsonWebKey"),
     ("controller", s "https://controller.example/123456789abcdefghi"),
     ("secretKeyJwk", o [("id", s "secret-1"), ("kty", s "EC"), ("crv", s "P-384"), ("alg", s "ES384"),
        ("d", s "fGwges0SX1mj4eZamUCL4qtZijy9uT15fI4gKTuRvre4Kkoju2SHM4rlFOeKVraH"),
        ("x", s "1F14JSzKbwxO-Heqew5HzEt-0NZXAjCu8w-RiuV8_9tMiXrSZdjsWqi4y86OFb5d"),
        ("y", s "dnd8yoq-NOJcBuEYgdVVMmSxonXg-DU90d7C4uPWb_Lkd4WIQQEH0DyeC2KUDMIU")])]

/-- Example 12: Embedding and referencing verification methods. -/
def ex12 : Value :=
  o [ctx, ("id", s "https://controller.example"),
     ("authentication", a [s "https://controllerB.example/123456789abcdefghi#keys-1",
        o [("id", s "https://controllerA.example/123456789abcdefghi#keys-2"), ("type", s "Multikey"),
           ("controller", s "https://controller.example/123456789abcdefghi"),
           ("publicKeyMultibase", s mk123)]])]

def base13 : String := "https://controller.example/123456789abcdefghi"

/-- Example 13: Authentication property containing three verification methods. -/
def ex13 : Value :=
  o [ctx, ("id", s base13),
     ("authentication", a [s (base13 ++ "#keys-1"),
        o [("id", s (base13 ++ "#keys-2")), ("type", s "JsonWebKey"), ("controller", s base13),
           ("publicKeyJwk", o [("crv", s "Ed25519"), ("x", s "VCpo2LMLhn6iWku8MKvSLg2ZAoC-nlOyPVQaO3FxVeQ"),
              ("kty", s "OKP"), ("kid", s "_Qq0UL2Fq651Q0Fjd6TvnYE-faHiOpRlPVQcY_-tA4A")])],
        o [("id", s (base13 ++ "#keys-3")), ("type", s "Multikey"), ("controller", s base13),
           ("publicKeyMultibase", s mk123)]])]

/-- Example 14: Assertion method property containing two verification methods. -/
def ex14 : Value :=
  o [ctx, ("id", s base13),
     ("assertionMethod", a [s (base13 ++ "#keys-1"),
        o [("id", s (base13 ++ "#keys-2")), ("type", s "Multikey"), ("controller", s base13),
           ("publicKeyMultibase", s mk123)]])]

/-- Example 15: Key agreement property containing two verification methods. -/
def ex15 : Value :=
  o [ctx, ("id", s base13),
     ("keyAgreement", a [s (base13 ++ "#keys-1"),
        o [("id", s "https://controller.example/123#keys-2"), ("type", s "Multikey"),
           ("controller", s "https://controller.example/123"),
           ("publicKeyMultibase", s "zDnaerx9CtbPJ1q36T5Ln5wYt3MQYeGRG5ehnPAmxcf5mDZpv")],
        o [("id", s "https://controller.example/123#keys-3"), ("type", s "JsonWebKey"),
           ("controller", s "https://controller.example/123"),
           ("publicKeyJwk", o [("kty", s "OKP"), ("crv", s "X25519"),
              ("x", s "W_Vcc7guviK-gPNDBmevVw-uJVamQV5rMNQGUwCqlH0")])]])]

/-- Example 16: Capability invocation property containing two verification methods. -/
def ex16 : Value :=
  o [ctx, ("id", s base13),
     ("capabilityInvocation", a [s (base13 ++ "#keys-1"),
        o [("id", s (base13 ++ "#keys-2")), ("type", s "Multikey"), ("controller", s base13),
           ("publicKeyMultibase", s mk123)]])]

/-- Example 17: Capability Delegation property containing two verification methods. -/
def ex17 : Value :=
  o [ctx, ("id", s base13),
     ("capabilityDelegation", a [s (base13 ++ "#keys-1"),
        o [("id", s (base13 ++ "#keys-2")), ("type", s "JsonWebKey"), ("controller", s base13),
           ("publicKeyJwk", o [("kty", s "OKP"), ("crv", s "Ed25519"),
              ("x", s "O2onvM62pC1io6jQKm8Nc2UyFXcd4kOmOsBIoYtZ2ik")])],
        o [("id", s (base13 ++ "#keys-3")), ("type", s "Multikey"), ("controller", s base13),
           ("publicKeyMultibase", s mk123)]])]

/-- The method of Example 20. -/
def key456 : Value :=
  o [("id", s "https://controller.example/123#key-456"), ("type", s "Multikey"),
     ("controller", s "https://controller.example/123"), ("publicKeyMultibase", s mk123)]

/-- Example 20: Minimum conformant controlled identifier document. -/
def ex20 : Value :=
  o [ctx, ("id", s "https://controller.example/123"), ("verificationMethod", a [key456]),
     ("authentication", a [s "https://controller.example/123#key-456"])]

/-- Example 21: Referencing an external verification method for `capabilityInvocation`. -/
def ex21 : Value :=
  o [("id", s "https://controller.example/123"),
     ("capabilityInvocation", a [s "https://external.example/xyz#key-789"])]

/-- Example 22: A controlled identifier document without an @context property. -/
def ex22 : Value :=
  o [("id", s "https://controller.example/101"),
     ("verificationMethod", a [o [("id", s "https://controller.example/101#key-203947"),
        ("type", s "JsonWebKey"), ("controller", s "https://controller.example/101"),
        ("publicKeyJwk", o [("kid", s "key-203947"), ("kty", s "EC"), ("crv", s "P-256"),
           ("alg", s "ES256"), ("x", s "f83OJ3D2xF1Bg8vub9tLe1gHMzV76e8Tus9uPHvRVEU"),
           ("y", s "x_FEzRu9m36HLN_tue659LNpXW6pCyStikYjKIWI5a0")])]]),
     ("authentication", a [s "#key-203947"])]

/-- The Multikey values of Appendix B.1. -/
def mkP256 : String := "zDnaerx9CtbPJ1q36T5Ln5wYt3MQYeGRG5ehnPAmxcf5mDZpv"
def mkP384 : String := "z82LkvCwHNreneWpsgPEbV3gu1C6NFJEBg4srfJ5gdxEsMGRJUz2sG9FE42shbn2xkZJh54"
def mkEd25519 : String := "z6Mkf5rGMoatrSj1f4CyvuHBeXJELe9RPdzo2PKGNCKVtZxP"
def mkBls : String :=
  "zUC7EK3ZakmukHhuncwkbySmomv3FmrkmS36E4Ks5rsb6VQSRpoCrx6Hb8e2Nk6UvJFSdyw9NK1scFXJp21gNNYFjVWNgaqyGnkyhtagagCpQb5B7tagJu3HDbjQ8h5ypoHjwBb"
def mkSm2 : String := "zEPJc1vCfbG2aoZn8f3U8ggYRL4ZFfF63ZA3qFSk81WJxnCQr"

/-- A Multikey method of Appendix B.1 (Examples 25 to 28 have `@context`, 30 has not). -/
def mkVm (withCtx : Bool) (key : String) : Value :=
  o ((if withCtx then [ctx] else []) ++
     [("id", s "https://multikey.example/issuer/123#key-0"), ("type", s "Multikey"),
      ("controller", s "https://multikey.example/issuer/123"), ("publicKeyMultibase", s key)])

def ex25 : Value := mkVm true mkP256
def ex26 : Value := mkVm true mkP384
def ex27 : Value := mkVm true mkEd25519
def ex28 : Value := mkVm true mkBls
def ex30 : Value := mkVm false mkSm2

/-- Example 29: Multiple public keys encoded as Multikeys (missing comma supplied). -/
def ex29 : Value :=
  o [ctx, ("id", s "https://controller.example/123"),
     ("verificationMethod", a [
        o [("id", s "https://multikey.example/issuer/123#key-1"), ("type", s "Multikey"),
           ("controller", s "https://multikey.example/issuer/123"), ("publicKeyMultibase", s mkP256)],
        o [("id", s "https://multikey.example/issuer/123#key-2"), ("type", s "Multikey"),
           ("controller", s "https://multikey.example/issuer/123"), ("publicKeyMultibase", s mkEd25519)],
        o [("id", s "https://multikey.example/issuer/123#key-3"), ("type", s "Multikey"),
           ("controller", s "https://multikey.example/issuer/123"), ("publicKeyMultibase", s mkBls)]]),
     ("authentication", a [s "https://controller.example/123#key-1"]),
     ("assertionMethod", a [s "https://controller.example/123#key-2",
        s "https://controller.example/123#key-3"]),
     ("capabilityDelegation", a [s "https://controller.example/123#key-2"]),
     ("capabilityInvocation", a [s "https://controller.example/123#key-2"])]

/-- A JsonWebKey method of Appendix B.2. -/
def jwkVm (jwk : Value) : Value :=
  o [("id", s "https://jsonwebkey.example/issuer/123#key-0"), ("type", s "JsonWebKey"),
     ("controller", s "https://jsonwebkey.example/issuer/123"), ("publicKeyJwk", jwk)]

/-- Example 31: A P-256 public key encoded as a JsonWebKey. -/
def ex31 : Value := jwkVm (o [("kty", s "EC"), ("crv", s "P-256"),
  ("x", s "Ums5WVgwRkRTVVFnU3k5c2xvZllMbEcwM3NPRW91ZzN"),
  ("y", s "nDQW6XZ7b_u2Sy9slofYLlG03sOEoug3I0aAPQ0exs4")])

/-- Example 32: A P-384 public key encoded as a JsonWebKey. -/
def ex32 : Value := jwkVm (o [("kty", s "EC"), ("crv", s "P-384"),
  ("x", s "VUZKSlUwMGdpSXplekRwODhzX2N4U1BYdHVYWUZsaXVDR25kZ1U0UXA4bDkxeHpE"),
  ("y", s "jq4QoAHKiIzezDp88s_cxSPXtuXYFliuCGndgU4Qp8l91xzD1spCmFIzQgVjqvcP")])

/-- Example 33: An Ed25519 public key encoded as a JsonWebKey. -/
def ex33 : Value := jwkVm (o [("kty", s "OKP"), ("crv", s "Ed25519"),
  ("x", s "VCpo2LMLhn6iWku8MKvSLg2ZAoC-nlOyPVQaO3FxVeQ")])

/-- Example 34: A BLS12-381 G2 group public key, encoded as a JsonWebKey. -/
def ex34 : Value := jwkVm (o [("kty", s "EC"), ("crv", s "BLS12381G2"),
  ("x", s "Ajs8lstTgoTgXMF6QXdyh3m8k2ixxURGYLMaYylVK_x0F8HhE8zk0YWiGV3CHwpQEa2sH4PBZLaYCn8se-1clmCORDsKxbbw3Js_Alu4OmkV9gmbJsy1YF2rt7Vxzs6S"),
  ("y", s "BVkkrVEib-P_FMPHNtqxJymP3pV-H8fCdvPkoWInpFfM9tViyqD8JAmwDf64zU2hBV_vvCQ632ScAooEExXuz1IeQH9D2o-uY_dAjZ37YHuRMEyzh8Tq-90JHQvicOqx")])

/-- Example 35: Multiple public keys encoded as JsonWebKey (missing comma supplied). -/
def ex35 : Value :=
  o [ctx, ("id", s "https://controller.example/123"),
     ("verificationMethod", a [
        o [("id", s "https://jsonwebkey.example/issuer/123#key-1"), ("type", s "JsonWebKey"),
           ("controller", s "https://jsonwebkey.example/issuer/123"),
           ("publicKeyJwk", o [("kty", s "EC"), ("crv", s "P-256"),
              ("x", s "fyNYMN0976ci7xqiSdag3buk-ZCwgXU4kz9XNkBlNUI"),
              ("y", s "hW2ojTNfH7Jbi8--CJUo3OCbH3y5n91g-IMA9MLMbTU")])],
        o [("id", s "https://jsonwebkey.example/issuer/123#key-2"), ("type", s "JsonWebKey"),
           ("controller", s "https://jsonwebkey.example/issuer/123"),
           ("publicKeyJwk", o [("kty", s "EC"), ("crv", s "P-521"),
              ("x", s "ASUHPMyichQ0QbHZ9ofNx_l4y7luncn5feKLo3OpJ2nSbZoC7mffolj5uy7s6KSKXFmnNWxGJ42IOrjZ47qqwqyS"),
              ("y", s "AW9ziIC4ZQQVSNmLlp59yYKrjRY0_VqO-GOIYQ9tYpPraBKUloEId6cI_vynCzlZWZtWpgOM3HPhYEgawQ703RjC")])],
        o [("id", s "https://jsonwebkey.example/issuer/123#key-3"), ("type", s "JsonWebKey"),
           ("controller", s "https://jsonwebkey.example/issuer/123"),
           ("publicKeyJwk", o [("kty", s "OKP"), ("crv", s "Ed25519"),
              ("x", s "_eT7oDCtAC98L31MMx9J0T-w7HR-zuvsY08f9MvKne8")])]]),
     ("authentication", a [s "https://controller.example/123#key-1"]),
     ("assertionMethod", a [s "https://controller.example/123#key-2",
        s "https://controller.example/123#key-3"]),
     ("capabilityDelegation", a [s "https://controller.example/123#key-2"]),
     ("capabilityInvocation", a [s "https://controller.example/123#key-2"])]

end Owl2Verify.SemWeb.Full.ControlledIds.Ex
