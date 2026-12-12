import Owl2Verify.SemWeb.Full.ControlledIds.DataModel
/-!
# Controlled Identifiers v1.0: identifiers, control, and the Section 3 algorithms

* 2.1.1 base identifier, canonical URL and authoritative documents (`Store`,
  `authoritativeDoc`, `StoreWellFormed`);
* 2.1.2 controllers (`ControlModel`), 2.1.3 `alsoKnownAs` reciprocity (note);
* 2.2 `expires` / `revoked` and the time of use (`vmUsableAt`);
* 2.3 use of a method for a relationship (`associatedWith`, `authenticatesFor`);
* 3.4 Fragment Resolution (`fragmentResolution`);
* 3.3 Retrieve Verification Method (`retrieveVm`) and its guarantees (`retrieveVm_sound`);
* 3.5 Processing Errors and the [RFC9457] encoding (`ProblemDetails`).
-/

namespace Owl2Verify.SemWeb.Full.ControlledIds

/-! ## 2.1.1 base identifier and canonical URL -/

/-- 2.1.1 "The value of the id property in the topmost map of the controlled identifier
document is called the base identifier for the controlled identifier document." -/
def baseIdentifier (doc : Value) : Option String := doc.getStr? "id"

/-- What dereferencing a URL returns now (the "current" document at a location). -/
abbrev Store := String → Option Value

/-- 2.1.1 "The returned document's base identifier MUST be the same as the canonical URL; if
it is anything else, then the returned document is not an authoritative controlled
identifier document and the identifier SHOULD be treated as invalid": the authoritative
document for a canonical URL, if any. -/
def authoritativeDoc (store : Store) (url : String) : Option Value :=
  match store url with
  | some d => if baseIdentifier d == some url then some d else none
  | none => none

/-- 2.1.1 "Every controlled identifier document is stored and retrieved according to the
canonical URL of the document, which MUST also be the base identifier of the document." -/
def StoreWellFormed (store : Store) : Prop :=
  ∀ url d, store url = some d → baseIdentifier d = some url

/-- In a well-formed store, every document returned is authoritative. -/
theorem authoritative_of_wellFormed (store : Store) (h : StoreWellFormed store) (url : String) :
    authoritativeDoc store url = store url := by
  unfold authoritativeDoc
  cases hs : store url with
  | none => rfl
  | some d => simp [h url d hs]

/-! ## 2.1.2 controllers -/

/-- 2.1.2, as a model of who can change what.  `canUpdate e url`: entity `e` can update the
resource returned from dereferencing `url`; `identifies u e`: the URL `u` identifies `e`.
Both are facts about the world, so parameters. -/
structure ControlModel (Entity : Type) where
  canUpdate : Entity → String → Prop
  identifies : String → Entity → Prop

/-- 2.1.2 "Whoever can update the content of the resource returned from dereferencing the
controller document's canonical URL is, by definition, a controller of the document and its
canonical identifier." -/
def ControlModel.isController {E : Type} (M : ControlModel E) (e : E) (canonicalUrl : String) :
    Prop :=
  M.canUpdate e canonicalUrl

/-- The entries of a `controller` value (a string or a set of strings). -/
def controllerEntries : Option Value → List String
  | some (.str s) => [s]
  | some (.arr xs) => xs.filterMap Value.asStr?
  | _ => []

/-- 2.1.2 "Each entry in the controller property MUST identify an entity capable of
updating the canonical version of the controlled identifier document." -/
def ControlModel.controllerPropertyOk {E : Type} (M : ControlModel E) (doc : Value)
    (canonicalUrl : String) : Prop :=
  ∀ c ∈ controllerEntries (doc.get? "controller"),
    ∃ e, M.identifies c e ∧ M.canUpdate e canonicalUrl

/-- 2.1.2 "If the controller property is not present, then control of the document is
determined entirely by its storage location": without the property, the requirement above
is empty and control is `isController` alone. -/
theorem controllerPropertyOk_absent {E : Type} (M : ControlModel E) (doc : Value) (u : String)
    (h : doc.get? "controller" = none) : M.controllerPropertyOk doc u := by
  intro c hc
  simp [h, controllerEntries] at hc

/-! ## 2.1.3 alsoKnownAs (note) -/

/-- The `alsoKnownAs` entries. -/
def alsoKnownAsEntries (doc : Value) : List String :=
  match doc.get? "alsoKnownAs" with
  | some (.arr xs) => xs.filterMap Value.asStr?
  | _ => []

/-- 2.1.3 note: identifiers related by `alsoKnownAs` may be considered equivalent "if the
alsoKnownAs relationship expressed in the controlled identifier document of one subject is
also expressed in the reverse direction" (non-normative). -/
def reciprocated (store : Store) (a b : String) : Bool :=
  match authoritativeDoc store a, authoritativeDoc store b with
  | some da, some db => (alsoKnownAsEntries da).contains b && (alsoKnownAsEntries db).contains a
  | _, _ => false

/-! ## 2.2 expires and revoked -/

/-- 2.2 expires: "specifying when the verification method SHOULD cease to be used ...
systems depending on the value are expected to not verify any proofs associated with the
verification method at or after the time of expiration"; revoked: "specifying when the
verification method MUST NOT be used ... at or after the time of revocation".  `t` is the
time of use in seconds since the epoch. -/
def vmUsableAt (vm : Value) (t : Int) : Bool :=
  let before (k : String) : Bool :=
    match vm.getStr? k with
    | none => true
    | some s =>
      match parseDateTimeStamp s.toList with
      | some d => t < d.epochSeconds
      | none => false
  before "expires" && before "revoked"

/-! ## 2.3 verification relationships -/

/-- 2.2.4 / 3.3 step 11: is the method `vmId` "associated, either by reference (URL) or by
value (object), with the verification relationship array" `rel` of `doc`?  References and
embedded ids are made absolute against `base` (`Params.resolve`). -/
def associatedWith (p : Params) (doc : Value) (base : String) (rel : VerificationRelationship)
    (vmId : String) : Bool :=
  match doc.get? rel.name with
  | some (.arr xs) =>
    xs.any (fun x => match x with
      | .str s => p.resolve base s == vmId
      | .obj _ => match x.getStr? "id" with
        | some i => p.resolve base i == vmId
        | none => false
      | _ => false)
  | _ => false

/-- 2.3 "Verification methods that are not associated with a particular verification
relationship cannot be used for that verification relationship"; 2.3.1 "the verification
method indicated by the authentication property of a controlled identifier document can only
be used to authenticate on behalf of the controlled identifier document's base identifier".
A method may be used for `rel` on behalf of `subject` exactly when `subject` is the base
identifier and the method is associated with `rel`. -/
def usableFor (p : Params) (doc : Value) (rel : VerificationRelationship) (subject vmId : String) :
    Bool :=
  baseIdentifier doc == some subject && associatedWith p doc subject rel vmId

/-- 2.3.1 authentication. -/
def authenticatesFor (p : Params) (doc : Value) (subject vmId : String) : Bool :=
  usableFor p doc .authentication subject vmId

/-! ## 3.4 Fragment Resolution -/

/-- Does a map have an `id` value in `targets`? -/
def idIn (targets : List String) (v : Value) : Bool :=
  match v.get? "id" with
  | some (.str s) => targets.contains s
  | _ => false

mutual
/-- 3.4 step 4: "Recursively process every map in document checking to see if it has an id
value that is equal to fullyQualifiedFragment or fragmentIdentifier. If a match is found,
set documentFragment to the matched map and stop recursively processing."  The order of
the traversal is not stated; document order, a map before its contents, is used. -/
def findFragment (targets : List String) : Value → Option Value
  | .obj kvs => if idIn targets (.obj kvs) then some (.obj kvs) else findFragmentObj targets kvs
  | .arr xs => findFragmentList targets xs
  | _ => none
def findFragmentList (targets : List String) : List Value → Option Value
  | [] => none
  | x :: r => match findFragment targets x with
    | some m => some m
    | none => findFragmentList targets r
def findFragmentObj (targets : List String) : List (String × Value) → Option Value
  | [] => none
  | (_, x) :: r => match findFragment targets x with
    | some m => some m
    | none => findFragmentObj targets r
end

/-- 3.4 Fragment Resolution, inputs `document` and `fragmentIdentifier`:
1. "Let documentFragment be null." 2. "Let canonicalDocumentUrl be the value of
document.id." 3. "Let fullyQualifiedFragment be the value of canonicalDocumentUrl with
fragmentIdentifier appended to it." 4. the recursive search. 5. "Return
documentFragment." (`none` is null). -/
def fragmentResolution (document : Value) (fragmentIdentifier : String) : Option Value :=
  let canonicalDocumentUrl := (document.getStr? "id").getD ""
  let fullyQualifiedFragment := canonicalDocumentUrl ++ fragmentIdentifier
  findFragment [fullyQualifiedFragment, fragmentIdentifier] document

/-! ## 3.5 Processing Errors -/

/-- 3.5 the error types. -/
inductive ProcessingError where
  /-- "The verificationMethod value in a proof was malformed." -/
  | INVALID_VERIFICATION_METHOD_URL
  /-- "The id value in a controlled identifier document was malformed." -/
  | INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID
  /-- "The controlled identifier document was malformed." -/
  | INVALID_CONTROLLED_IDENTIFIER_DOCUMENT
  /-- "The verification method in a controlled identifier document was malformed." -/
  | INVALID_VERIFICATION_METHOD
  /-- "The verification method in a controlled identifier document was not associated using
  the expected verification relationship as expressed in the proofPurpose property in the
  proof." -/
  | INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD
  deriving DecidableEq, Repr

def ProcessingError.name : ProcessingError → String
  | .INVALID_VERIFICATION_METHOD_URL => "INVALID_VERIFICATION_METHOD_URL"
  | .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID => "INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID"
  | .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT => "INVALID_CONTROLLED_IDENTIFIER_DOCUMENT"
  | .INVALID_VERIFICATION_METHOD => "INVALID_VERIFICATION_METHOD"
  | .INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD =>
    "INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD"

/-- 3.5 "The type value of the error object MUST be a URL that starts with the value
https://w3id.org/security# and ends with the value in the section listed below." -/
def securityNs : String := "https://w3id.org/security#"

/-- An [RFC9457] problem details object (the members this document constrains). -/
structure ProblemDetails where
  type : String
  title : Option String
  detail : Option String
  deriving DecidableEq, Repr

/-- 3.5 the MUST on `type` (title and detail are SHOULDs). -/
def problemTypeOk (pd : ProblemDetails) (e : ProcessingError) : Bool :=
  securityNs.toList.isPrefixOf pd.type.toList && e.name.toList.isSuffixOf pd.type.toList

/-- The plain encoding: the namespace followed by the name. -/
def ProcessingError.toProblem (e : ProcessingError) (title detail : Option String) :
    ProblemDetails :=
  { type := securityNs ++ e.name, title := title, detail := detail }

theorem toProblem_ok : ∀ e : ProcessingError,
    problemTypeOk (e.toProblem none none) e = true := by
  intro e; cases e <;> decide

/-! ## 3.3 Retrieve Verification Method -/

/-- 3.3 step 3 and 3.4: how the fragment is handed to fragment resolution.  `bare`: the
RFC 3986 fragment, without `#` ("the secondary resource identifier (the fragment
identifier)"); `withHash`: with the `#` put back.  The document does not say which, and
only `withHash` makes 3.4 step 3 produce the method's id (see Observations). -/
inductive FragmentForm where
  | bare
  | withHash
  deriving DecidableEq, Repr

/-- Inputs from outside the document: dereferencing ("dereferencing controllerDocumentUrl,
according to the rules of the URL scheme and using the supplied options") and the fragment
rules of the media type of the document (3.3 step 7; for `application/cid` this is 3.4). -/
structure Dereferencer where
  deref : String → DerefOptions → Option Value
  fragmentDeref : Value → Option String → Option Value

/-- The `application/cid` fragment rules (3.4) with a fragment form. -/
def cidFragmentDeref (form : FragmentForm) (doc : Value) : Option String → Option Value
  | none => none
  | some f => fragmentResolution doc (match form with | .bare => f | .withHash => "#" ++ f)

/-- A dereferencer from a store. -/
def storeDereferencer (store : Store) (form : FragmentForm) : Dereferencer where
  deref url _ := store url
  fragmentDeref := cidFragmentDeref form

/-- 3.3 Retrieve Verification Method, inputs `vmIdentifier`, `verificationRelationship`,
`options`:
1. not a valid URL: INVALID_VERIFICATION_METHOD_URL (a valid URL is read as an absolute
   URL, `Params.isAbsoluteUrl`);
2. controllerDocumentUrl := primary resource identifier; 3. vmFragment := fragment
   (`Params.splitFragment`);
4. controllerDocument := dereference controllerDocumentUrl (nothing returned is treated as
   a non-conforming document);
5. not a conforming controlled identifier document: INVALID_CONTROLLED_IDENTIFIER_DOCUMENT;
6. controllerDocument.id does not match controllerDocumentUrl:
   INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID;
7. verificationMethod := dereference vmFragment in controllerDocument "according to the rules
   of the media type";
8. not a conforming verification method: INVALID_VERIFICATION_METHOD;
9. absolute URL value of verificationMethod.id differs from vmIdentifier:
   INVALID_VERIFICATION_METHOD;
10. absolute URL value of verificationMethod.controller differs from controllerDocumentUrl:
   INVALID_VERIFICATION_METHOD;
11. not associated with the relationship: INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD;
12. return verificationMethod.
"Absolute URL value" is taken relative to controllerDocumentUrl (`Params.resolve`). -/
def retrieveVm (p : Params) (D : Dereferencer) (vmIdentifier : String)
    (verificationRelationship : VerificationRelationship) (options : DerefOptions) :
    Except ProcessingError Value :=
  if !p.isAbsoluteUrl vmIdentifier then .error .INVALID_VERIFICATION_METHOD_URL else
  let controllerDocumentUrl := (p.splitFragment vmIdentifier).1
  let vmFragment := (p.splitFragment vmIdentifier).2
  match D.deref controllerDocumentUrl options with
  | none => .error .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT
  | some controllerDocument =>
    if !conformingCid p controllerDocument then .error .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT
    else if controllerDocument.getStr? "id" != some controllerDocumentUrl then
      .error .INVALID_CONTROLLED_IDENTIFIER_DOCUMENT_ID
    else
      match D.fragmentDeref controllerDocument vmFragment with
      | none => .error .INVALID_VERIFICATION_METHOD
      | some verificationMethod =>
        if !conformingVm p verificationMethod then .error .INVALID_VERIFICATION_METHOD
        else if (verificationMethod.getStr? "id").map (p.resolve controllerDocumentUrl) !=
            some vmIdentifier then .error .INVALID_VERIFICATION_METHOD
        else if (verificationMethod.getStr? "controller").map (p.resolve controllerDocumentUrl) !=
            some controllerDocumentUrl then .error .INVALID_VERIFICATION_METHOD
        else if !associatedWith p controllerDocument controllerDocumentUrl
            verificationRelationship vmIdentifier then
          .error .INVALID_RELATIONSHIP_FOR_VERIFICATION_METHOD
        else .ok verificationMethod

/-- What a successful retrieval guarantees (the bindings the note after 3.3 describes: "this
controlled identifier document refers to the verification method (via a verification
relationship) and ... the verification method refers to the controlled identifier document
(via the verification method's controller property)"): the document at the primary URL is
conforming and names that URL as its id, the method conforms, its id is `vmIdentifier`, its
controller is the document's URL, and the document lists it under the relationship. -/
theorem retrieveVm_sound (p : Params) (D : Dereferencer) (vmIdentifier : String)
    (rel : VerificationRelationship) (opts : DerefOptions) (vm : Value)
    (h : retrieveVm p D vmIdentifier rel opts = .ok vm) :
    ∃ doc, D.deref (p.splitFragment vmIdentifier).1 opts = some doc ∧
      conformingCid p doc = true ∧
      doc.getStr? "id" = some (p.splitFragment vmIdentifier).1 ∧
      conformingVm p vm = true ∧
      (vm.getStr? "id").map (p.resolve (p.splitFragment vmIdentifier).1) = some vmIdentifier ∧
      (vm.getStr? "controller").map (p.resolve (p.splitFragment vmIdentifier).1) =
        some (p.splitFragment vmIdentifier).1 ∧
      associatedWith p doc (p.splitFragment vmIdentifier).1 rel vmIdentifier = true := by
  unfold retrieveVm at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i doc hd
      refine ⟨doc, hd, ?_⟩
      split at h
      · cases h
      · rename_i h1
        split at h
        · cases h
        · rename_i h2
          split at h
          · cases h
          · rename_i m hm
            split at h
            · cases h
            · rename_i h3
              split at h
              · cases h
              · rename_i h4
                split at h
                · cases h
                · rename_i h5
                  split at h
                  · cases h
                  · rename_i h6
                    cases h
                    simp only [Bool.not_eq_true', Bool.not_eq_false, bne_iff_ne, ne_eq,
                      Decidable.not_not] at h1 h2 h3 h4 h5 h6
                    exact ⟨h1, h2, h3, h4, h5, h6⟩

end Owl2Verify.SemWeb.Full.ControlledIds
