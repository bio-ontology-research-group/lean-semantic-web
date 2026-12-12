import Owl2Verify.SemWeb.Full.Did11.DidKey
/-!
# The did:web Method (W3C CCG draft)

https://w3c-ccg.github.io/did-method-web/ (Community Group draft marked "unofficial", saved
12 Dec 2026; served copy last modified 8 May 2026).  The draft is written against DID 1.0
("conforms to the requirements specified in the Decentralized Identifiers v1.0
Specification"); here it is read against the DID 1.1 model of this module.

Written out: the method name, the method-specific identifier (domain name with RFC 1035 /
1123 label syntax, optional percent-encoded port, colon-separated path), the DID → HTTPS URL
transformation of Read, the `did.json` processing rules, the id check, the absolute-DID-URL
rule, Create / Update / Deactivate on a model web store.  HTTP, DNS, TLS and the certificate
match are parameters.
-/

namespace Owl2Verify.SemWeb.Full.Did11.DidWeb

open Owl2Verify.SemWeb.Full.Did11

/-! ## Method name and method-specific identifier -/

/-- "The namestring that shall identify this DID method is: web."  "A DID that uses this method
MUST begin with the following prefix: did:web." -/
def methodName : String := "web"

theorem methodName_ok : MethodName methodName.toList := methodNameB_iff.1 (by decide)

/-- RFC 1035 / RFC 1123 label: 1-63 letters, digits or hyphens, not starting or ending with a
hyphen. -/
def isLabel (l : List Char) : Bool :=
  !l.isEmpty && l.length ≤ 63 && l.all (fun c => isALPHA c || isDIGIT c || c == '-') &&
  l.head? != some '-' && l.getLast? != some '-'

/-- Domain name: dot-separated labels, at most 253 characters; "it MUST NOT include IP
addresses" (an all-numeric top label is rejected, RFC 1123 2.1). -/
def isDomainName (l : List Char) : Bool :=
  let labels := DidKey.splitColonAux (l.length + 1) (l.map (fun c => if c = '.' then ':' else c))
  l.length ≤ 253 && labels.all isLabel &&
  !((labels.getLast?.getD []).all isDIGIT)

/-- "A port MAY be included and the colon MUST be percent encoded": `%3A` followed by digits. -/
def isPortSuffix : List Char → Bool
  | '%' :: '3' :: a :: ds => (a == 'A' || a == 'a') && !ds.isEmpty && ds.all isDIGIT
  | _ => false

/-- The host part: a domain name with an optional percent-encoded port. -/
def isHostPart (l : List Char) : Bool :=
  let (d, p) := splitFirst (· == '%') l
  isDomainName d && (p.isEmpty || isPortSuffix p)

/-- `web-did = "did:web:" domain-name * (":" path)`.  The rule `path` is not defined by the
draft; here each path segment is a nonempty run of DID `idchar`s (choice). -/
def isWebDid (s : String) : Bool :=
  match s.toList with
  | 'd' :: 'i' :: 'd' :: ':' :: 'w' :: 'e' :: 'b' :: ':' :: msid =>
    match DidKey.splitColon msid with
    | host :: segs => isHostPart host && segs.all (fun g => !g.isEmpty && starTok idPlain g)
    | [] => false
  | _ => false

/-! ## Read (Resolve): DID → URL -/

/-- Percent-decode a port colon in the host part. -/
def decodePortColon : List Char → List Char
  | '%' :: '3' :: a :: r => if a == 'A' || a == 'a' then ':' :: r else '%' :: '3' :: a :: r
  | c :: r => c :: decodePortColon r
  | [] => []

/-- Read steps 1-5: "Replace ":" with "/" in the method specific identifier"; "If the domain
contains a port percent decode the colon"; "Generate an HTTPS URL ... by prepending https://";
"If no path has been specified in the URL, append /.well-known"; "Append /did.json". -/
def toUrl (did : String) : Option String :=
  if !isWebDid did then none else
  let msid := did.toList.drop 8
  let slashed := msid.map (fun c => if c = ':' then '/' else c)
  let (host, path) := splitFirst (· == '/') slashed
  let host := decodePortColon host
  let body := host ++ (if path.isEmpty then "/.well-known".toList else path)
  some (String.ofList ("https://".toList ++ body ++ "/did.json".toList))

/-! ## Key Material and Document Handling -/

/-- What resolution delegates: "Perform an HTTP GET request to the URL using an agent that can
successfully negotiate a secure HTTPS connection" (with the certificate check "MUST match the
common name used in the SSL/TLS certificate"), and JSON-LD processing. -/
structure Web where
  httpsGet : String → Option Json
  jsonLdProcessingOk : Json → Bool

/-- The context URLs of a root `@context`. -/
def contextUrls : Json → List String
  | .obj kvs => match ((kvs.find? (·.1 == "@context")).map (·.2) : Option Json) with
    | some (.str s) => [s]
    | some (.arr xs) => xs.filterMap (fun x => match x with | .str s => some s | _ => none)
    | _ => []
  | _ => []

def hasContext : Json → Bool
  | .obj kvs => kvs.any (·.1 == "@context")
  | _ => false

/-- The three processing rules for a retrieved `did.json`: with `@context`, JSON-LD processing
must succeed and the context must contain `requiredContext` (the draft names
https://www.w3.org/ns/did/v1); without `@context`, plain JSON DID processing. -/
def didJsonAcceptable (W : Web) (requiredContext : String) (j : Json) : Bool :=
  if hasContext j then W.jsonLdProcessingOk j && (contextUrls j).contains requiredContext
  else true

/-- The context the draft names. -/
def draftContext : String := "https://www.w3.org/ns/did/v1"

/-- "Whenever a DID URL is present within a did:web document, it must be an absolute URL"
(verification method ids and controllers, relationship references, service ids). -/
def allDidUrlsAbsolute (doc : V) : Bool :=
  let vms := ((doc.get? "verificationMethod").map Value.items).getD []
  let svs := ((doc.get? "service").map Value.items).getD []
  let rels := relationshipNames.flatMap (fun r => ((doc.get? r).map Value.items).getD [])
  let strs := (vms ++ svs ++ rels).flatMap (fun v => match v with
    | .string s => [s]
    | .map _ => ["id", "controller"].filterMap (fun k => (v.get? k).bind Value.str?)
    | _ => [])
  strs.all (fun s => !isRelativeDidUrl s)

/-- Read (Resolve): build the URL, GET it, apply the processing rules, consume it as a DID 1.1
JSON representation, "Verify that the ID of the resolved DID document matches the Web DID being
resolved", and check the absolute-URL rule. -/
def read (P : Params String String) (C : Codecs String String) (W : Web) (requiredContext : String)
    (did : String) : Except String V := do
  let some url := toUrl did | throw "invalid did:web"
  let some j := W.httpsGet url | throw "not found"
  if !didJsonAcceptable W requiredContext j then throw "rejected as a did:web document"
  let (doc, _) ← consumeJson P C coreRseKeys mediaTypeDid j
  if (doc.get? "id").bind Value.str? != some did then throw "id does not match"
  if !allDidUrlsAbsolute doc then throw "relative DID URL"
  pure doc

/-! ## Create, Update, Deactivate on a model web store -/

/-- A web store: URL → served JSON. -/
abbrev Store := List (String × Json)

def Store.get (s : Store) (url : String) : Option Json := (s.find? (·.1 == url)).map (·.2)

def Store.put (s : Store) (url : String) (j : Json) : Store := (url, j) :: s.filter (·.1 != url)

def Store.remove (s : Store) (url : String) : Store := s.filter (·.1 != url)

/-- Create (Register): store `did.json` "under the well-known URL ... or under the specified
path" (domain registration and DNS are outside the model).  Update: replace `did.json`.
Deactivate: "the did.json has to be removed". -/
def create (s : Store) (did : String) (j : Json) : Option Store := (toUrl did).map (s.put · j)
def update (s : Store) (did : String) (j : Json) : Option Store := (toUrl did).map (s.put · j)
def deactivate (s : Store) (did : String) : Option Store := (toUrl did).map s.remove

def storeWeb (s : Store) : Web := { httpsGet := s.get, jsonLdProcessingOk := fun _ => true }

/-- did:web as a `MethodSpec`. -/
def didWebMethod : MethodSpec where
  methodName := methodName
  msidFormats := []
  caseSensitive := false
  normalize := id
  pathRule _ := false
  queryRule _ := false
  fragmentRule _ := false
  registered := true

/-! ## In-transit security (checklist) -/

/-- "TLS configuration MUST use at least SHA256, and SHOULD use SHA384, POLY1305, or stronger";
"Guidance from NIST SP 800-52 Rev. 2 or superceding, MUST be followed". -/
structure TlsConfig where
  macHash : String
  followsNist80052 : Bool

def TlsConfig.mustOk (t : TlsConfig) : Bool :=
  t.followsNist80052 && ["SHA256", "SHA384", "SHA512", "POLY1305"].contains t.macHash

/-! ## Checks -/

/-- The draft's identifier examples, and IP addresses / bad labels rejected. -/
theorem identifier_examples :
    isWebDid "did:web:w3c-ccg.github.io" = true ∧
    isWebDid "did:web:w3c-ccg.github.io:user:alice" = true ∧
    isWebDid "did:web:example.com%3A3000" = true ∧
    isWebDid "did:web:example.com%3A3000:user:alice" = true ∧
    isWebDid "did:web:192.168.0.1" = false ∧
    isWebDid "did:web:-bad.example" = false ∧
    isWebDid "did:web:example.com:3000" = true ∧
    isDid "did:web:example.com%3A3000:user:alice" = true := by
  decide +kernel

/-- The draft's DID → URL examples. -/
theorem url_examples :
    toUrl "did:web:w3c-ccg.github.io" = some "https://w3c-ccg.github.io/.well-known/did.json" ∧
    toUrl "did:web:w3c-ccg.github.io:user:alice" =
      some "https://w3c-ccg.github.io/user/alice/did.json" ∧
    toUrl "did:web:example.com%3A3000:user:alice" =
      some "https://example.com:3000/user/alice/did.json" ∧
    toUrl "did:web:example.com:u:bob" = some "https://example.com/u/bob/did.json" := by
  decide +kernel

/-- Without a percent-encoded port, `did:web:example.com:3000` is the path `/3000`. -/
theorem port_must_be_encoded :
    toUrl "did:web:example.com:3000" = some "https://example.com/3000/did.json" := by
  decide +kernel

/-- The draft's first example document (trailing comma removed; one of the three keys shown),
as served. -/
def draftExample1 : Json := .obj [
  ("@context", .arr [.str "https://www.w3.org/ns/did/v1",
                     .str "https://w3id.org/security/suites/jws-2020/v1"]),
  ("id", .str "did:web:example.com"),
  ("verificationMethod", .arr [.obj [
    ("id", .str "did:web:example.com#key-0"), ("type", .str "JsonWebKey2020"),
    ("controller", .str "did:web:example.com"),
    ("publicKeyJwk", .obj [("kty", .str "OKP"), ("crv", .str "Ed25519"),
      ("x", .str "0-e2i2_Ua1S5HbTYnVB0lj2Z2ytXu2-tYmDFf8f5NjU")])]]),
  ("authentication", .arr [.str "did:web:example.com#key-0"]),
  ("assertionMethod", .arr [.str "did:web:example.com#key-0"])]

/-- The same document with the DID 1.1 context only. -/
def v11Example : Json := .obj [
  ("@context", .str didV11Context),
  ("id", .str "did:web:example.com"),
  ("authentication", .arr [.str "did:web:example.com#key-0"])]

def okRead (r : Except String V) : Bool := match r with | .ok _ => true | .error _ => false

/-- Create, then Read, returns the document; Read checks the id; Deactivate makes it
unresolvable; a DID 1.1 document with only the v1.1 context is rejected by the draft's context
rule (Observation) and accepted when the rule names the v1.1 context. -/
theorem lifecycle :
    (match create [] "did:web:example.com" draftExample1 with
     | some s => okRead (read defaultParams fixtureCodecs (storeWeb s) draftContext
                   "did:web:example.com") &&
                 !okRead (read defaultParams fixtureCodecs (storeWeb s) draftContext
                   "did:web:example.com:u:bob") &&
                 (match deactivate s "did:web:example.com" with
                  | some s' => !okRead (read defaultParams fixtureCodecs (storeWeb s') draftContext
                                 "did:web:example.com")
                  | none => false)
     | none => false) = true ∧
    (match create [] "did:web:example.com" v11Example with
     | some s => !okRead (read defaultParams fixtureCodecs (storeWeb s) draftContext
                   "did:web:example.com") &&
                 okRead (read defaultParams fixtureCodecs (storeWeb s) didV11Context
                   "did:web:example.com")
     | none => false) = true := by
  decide +kernel

/-- A document served for another DID fails the id check; relative DID URLs are refused. -/
theorem id_and_relative_checks :
    (match create [] "did:web:example.com:u:bob" draftExample1 with
     | some s => !okRead (read defaultParams fixtureCodecs (storeWeb s) draftContext
                   "did:web:example.com:u:bob")
     | none => false) = true ∧
    allDidUrlsAbsolute (.map [("id", .string "did:web:example.com"),
      ("authentication", .set [.string "#key-0"])]) = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Did11.DidWeb
