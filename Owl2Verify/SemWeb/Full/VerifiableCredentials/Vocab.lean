import Owl2Verify.SemWeb.Full.VerifiableCredentials.VocabData
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Graphs

/-!
# Verifiable Credentials Data Model v2.0: the vocabulary and the base context compared with the
document (appendix B.1, B.2, B.3 and the property definitions of sections 4 and 5)
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- All term definitions of the base context, at every nesting level. -/
def TermDef.flatten : Nat → TermDef → List TermDef
  | 0, d => [d]
  | n + 1, d => d :: (d.inner.getD []).flatMap (TermDef.flatten n)

def allBaseDefs : List TermDef := baseTerms.flatMap (TermDef.flatten 5)

/-! ## The vocabulary -/

def vocabEntry? (n : String) : Option VocabEntry := vocabEntries.find? (fun e => e.name == n)

def VocabEntry.isClass (e : VocabEntry) : Bool := e.kind == .rdfsClass
def VocabEntry.isProperty (e : VocabEntry) : Bool :=
  e.kind == .objectProperty || e.kind == .datatypeProperty || e.kind == .deprecatedDatatypeProperty

def vocabClasses : List String := (vocabEntries.filter (·.isClass)).map (·.name)
def vocabProperties : List String := (vocabEntries.filter (·.isProperty)).map (·.name)
def vocabDatatypes : List String := (vocabEntries.filter (·.kind == .datatype)).map (·.name)

/-- Integrity conditions of the vocabulary: names are unique; every domain is a declared
class; every range inside the `cred:` namespace is a declared class or datatype; every
`rdfs:subClassOf` target is declared (or an `xsd:` type); statuses are those of
`vs:term_status` used by the file; deprecated terms (and only they) have status
`deprecated`. -/
def vocabWellFormed : Bool :=
  ((vocabEntries.map (·.name)).eraseDups.length == vocabEntries.length)
  && vocabEntries.all (fun e =>
      e.domain.all (fun d => vocabClasses.contains d)
      && (match e.range with
          | some r => if startsWith r "cred:" then
                        (vocabClasses ++ vocabDatatypes).contains (String.ofList (r.toList.drop 5))
                      else true
          | none => true)
      && (match e.subClassOf with
          | some r => if startsWith r "cred:" then vocabClasses.contains (String.ofList (r.toList.drop 5))
                      else true
          | none => true)
      && ["stable", "reserved", "deprecated"].contains e.status
      && (e.deprecated == (e.status == "deprecated")))

/-- Prefix table of the Turtle file. -/
def prefixes : List (String × String) :=
  [("cred:", credNs), ("bsl:", "https://www.w3.org/ns/credentials/status#"), ("sec:", secNs),
   ("jwt:", "https://www.iana.org/assignments/jwt#"), ("jose:", "https://www.iana.org/assignments/jose#"),
   ("dc:", "http://purl.org/dc/terms/"), ("sch:", "https://schema.org/")]

def expandPrefixed (s : String) : String :=
  match prefixes.find? (fun p => startsWith s p.1) with
  | some (p, ns) => ns ++ String.ofList (s.toList.drop p.length)
  | none => s

/-! ## The base context against the vocabulary -/

/-- The IRIs (not keywords) that the base context maps terms to. -/
def contextIris : List String :=
  (allBaseDefs.map (·.iri)).filter (fun i => !startsWith i "@" && !i.toList.isEmpty) |>.eraseDups

/-- Local names of the context IRIs inside the credentials namespace. -/
def contextCredNames : List String :=
  (contextIris.filter (fun i => startsWith i credNs)).map (fun i => String.ofList (i.toList.drop credNs.length))

/-- The IRIs that the Turtle file's `schema:mentions` list gives for the context file. -/
def mentionedIris : List String := vocabMentions.map expandPrefixed

/-! ## Comparison with the claims of the document -/

/-- Section 4.2, the list of properties "defined in this specification for a verifiable
credential", verbatim (`status` is listed; the property is `credentialStatus`). -/
def section42Listed : List String :=
  ["@context", "id", "type", "name", "description", "issuer", "credentialSubject", "validFrom",
   "validUntil", "status", "credentialSchema", "refreshService", "termsOfUse", "evidence"]

/-- Terms usable in a verifiable credential object according to the base context: top-level
terms and the terms of the type-scoped context of `VerifiableCredential` (keywords count). -/
def vcScopeTerms : List String :=
  baseTermNames ++ (innerTerms "VerifiableCredential").map (·.term) ++ ["@context"]

/-- Section 4.2 properties that the base context does not define for a credential. -/
def section42Undefined : List String := section42Listed.filter (fun t => !(vcScopeTerms.contains t))

/-- Property names defined by the document (sections 4.7 to 5.12, B.2), as local names of the
credentials vocabulary. -/
def docProperties : List String :=
  ["credentialSubject", "issuer", "validFrom", "validUntil", "credentialStatus", "credentialSchema",
   "refreshService", "termsOfUse", "evidence", "relatedResource", "digestSRI", "holder",
   "verifiableCredential", "confidenceMethod", "renderMethod"]

/-- Classes named by the document: types of 4.5 and 4.13, `VerifiableCredentialGraph` of 5.12 and
the base classes of B.2. -/
def docClasses : List String :=
  ["VerifiableCredential", "VerifiablePresentation", "EnvelopedVerifiableCredential",
   "EnvelopedVerifiablePresentation", "VerifiableCredentialGraph", "CredentialEvidence",
   "CredentialSchema", "CredentialStatus", "ConfidenceMethod", "RefreshService", "RenderMethod",
   "TermsOfUse"]

/-- B.3.1: "The URL denoting this datatype: https://www.w3.org/2018/credentials#sriString". -/
def docDatatypes : List String := ["sriString"]

def docPropertiesMissing : List String := docProperties.filter (fun n => !(vocabProperties.contains n))
def docClassesMissing : List String := docClasses.filter (fun n => !(vocabClasses.contains n))
def docDatatypesMissing : List String := docDatatypes.filter (fun n => !(vocabDatatypes.contains n))

/-- Vocabulary terms the document does not mention (deprecated 1.x terms and `exchangeData`). -/
def vocabNotInDoc : List String :=
  (vocabEntries.map (·.name)).filter (fun n => !(docProperties ++ docClasses ++ docDatatypes ++ ["JsonSchema", "JsonSchemaCredential", "jsonSchema"]).contains n)

/-- B.2: "The following base classes are defined in this specification": the superclass roles
of the seven base classes and the property whose values carry them. -/
def baseClassProperty : List (String × String) :=
  [("CredentialEvidence", "evidence"), ("CredentialSchema", "credentialSchema"),
   ("CredentialStatus", "credentialStatus"), ("ConfidenceMethod", "confidenceMethod"),
   ("RefreshService", "refreshService"), ("RenderMethod", "renderMethod"),
   ("TermsOfUse", "termsOfUse")]

/-- The range of the property equals the base class the document pairs it with. -/
def baseClassRangesAgree : Bool :=
  baseClassProperty.all (fun (c, p) =>
    match vocabEntry? p with
    | some e => e.range == some ("cred:" ++ c)
    | none => false)

end Owl2Verify.SemWeb.Full.VerifiableCredentials
