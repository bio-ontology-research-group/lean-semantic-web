import Owl2Verify.SemWeb.Full.WebRfcs.UriTemplateExamples
import Owl2Verify.SemWeb.Full.WebRfcs.JcsExamples
import Owl2Verify.SemWeb.Full.WebRfcs.LinkingExamples
import Owl2Verify.SemWeb.Full.WebRfcs.Prefer
import Owl2Verify.SemWeb.Full.WebRfcs.Patch
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.Gap

  Items of the five documents that need a predicate or an extra argument rather than a change
  of the main translation:

  * RFC 6570: expansion before resolution and the IRI step (1.1), the level-limited processor
    (2), the prefix modifier on composite values (2.4.1), structures with "." hierarchy (2.4.2).
  * RFC 8785: unaltered strings (3.1), integer range (Appendix B note 1), subtypes as immutable
    strings (Appendix E), the Appendix F post-processor scheme, the JSON text parser as argument.
  * RFC 8288: IRI to URI conversion (2, 6), relation types and other links (2.1), registered
    relation type definitions (2.1.1), URI-prefixed registered names, attribute definitions (2.2),
    the `rev` reading (3.3).
  * RFC 7240: parameter order (2), content negotiation (2), server freedom of `return` (4.2),
    the registration template and the expert's checks (5.1).
  * RFC 5789: conditional client requests (2).
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.Gap

open Owl2Verify.SemWeb.Full.WebRfcs

/-! ## RFC 6570 -/

section Template
open Owl2Verify.SemWeb.Full.WebRfcs.UriTemplate

/-- 1.1: "A template is expanded before the resulting reference is resolved from relative to
absolute form."  Resolution (RFC 3986 5.2) is an argument. -/
def expandThenResolve (resolve : List Char → List Char → List Char) (base : List Char)
    (vs : Vars) (t : List Char) : Option (List Char) :=
  (expand vs t).map (resolve base)

/-- 1.1: "the result of template processing can be transformed to an IRI by following the
process defined in Section 3.2 of [RFC3987]": that process is an argument. -/
def expandToIri (uriToIri : List Char → List Char) (vs : Vars) (t : List Char) :
    Option (List Char) :=
  (expand vs t).map uriToIri

theorem expandThenResolve_id (base : List Char) (vs : Vars) (t : List Char) :
    expandThenResolve (fun _ r => r) base vs t = expand vs t := by
  simp [expandThenResolve]

/-- The relative template `{+path}{?x}` expands first and is then resolved against a base. -/
theorem expand_then_resolve_example :
    expandThenResolve Linking.refResolve "http://example.com/a/b".toList
      [("path".toList, .str "/foo/bar".toList)] "{+path}".toList =
      some "http://example.com/foo/bar".toList := by decide +kernel

/-- 2: "A template processor limited to lower-level templates MAY exclude the ABNF rules
applicable only to higher levels.  However, it is RECOMMENDED that all parsers implement the
full syntax such that unsupported levels can be properly identified as such to the end user." -/
structure LevelLimitedProcessor where
  level : Nat
  parse : List Char → Option (List Part)

/-- The RECOMMENDED behaviour: the parser accepts exactly the Level 4 syntax. -/
def LevelLimitedProcessor.recommended (p : LevelLimitedProcessor) : Prop :=
  ∀ t, p.parse t = parseTemplate t

/-- A well-formed template of a higher level is identified as unsupported (rather than as
malformed). -/
def LevelLimitedProcessor.unsupported (p : LevelLimitedProcessor) (t : List Char) : Bool :=
  match p.parse t with
  | some ps => decide (p.level < templateLevel ps)
  | none => false

/-- A Level 2 processor with the full parser: a Level 3 template is well-formed and flagged as
unsupported, a Level 2 template is not, and a malformed template is not flagged. -/
theorem level2_identifies_unsupported :
    let p : LevelLimitedProcessor := ⟨2, parseTemplate⟩
    p.recommended ∧ p.unsupported "{+path}{?x}".toList = true ∧
    p.unsupported "{+path}".toList = false ∧ p.unsupported "{?x".toList = false ∧
    isURITemplate "{?x}".toList = true := by
  refine ⟨fun _ => rfl, ?_⟩
  decide +kernel

/-- Composite values: lists and associative arrays. -/
def isCompositeValue : Value → Bool
  | .str _ => false
  | _ => true

/-- 2.4.1: "Prefix modifiers are not applicable to variables that have composite values." -/
def modifierApplicable (m : Modifier) (v : Value) : Bool :=
  match m with
  | .prefix _ => !isCompositeValue v
  | _ => true

/-- Where a prefix is not applicable, the expansion is that without the modifier
(Observation 3). -/
theorem prefix_inapplicable_ignored (t : ExprType) (name : List Char) (n : Nat) (v : Value)
    (h : modifierApplicable (.prefix n) v = false) :
    expandValue t name (.prefix n) v = expandValue t name .none v := by
  cases v <;> simp_all [modifierApplicable, isCompositeValue, expandValue]

/-- 2.4.2: "Structures are processed as if they are an associative array with names
corresponding to the fields in the structure definition and "." separators used to indicate
name hierarchy in substructures." -/
inductive Struct where
  | leaf (v : Option (List Char))
  | node (fields : List (List Char × Struct))

mutual
/-- The associative array of a structure: a field of a substructure is named `outer.inner`. -/
def Struct.flatten (pre : List Char) : Struct → List (List Char × Option (List Char))
  | .leaf v => [(pre, v)]
  | .node fs => Struct.flattenFields pre fs
def Struct.flattenFields (pre : List Char) : List (List Char × Struct) →
    List (List Char × Option (List Char))
  | [] => []
  | (n, s) :: r =>
    Struct.flatten (if pre.isEmpty then n else pre ++ '.' :: n) s ++ Struct.flattenFields pre r
end

/-- The value of a variable holding a structure. -/
def structValue (fs : List (List Char × Struct)) : Value :=
  .assoc (Struct.flattenFields [] fs)

/-- A structure with a substructure `geo`, one undefined field, expanded with `{?addr*}`:
only defined fields appear, and the substructure's fields are named `geo.lat`, `geo.lon`. -/
theorem struct_hierarchy :
    expand [("addr".toList, structValue
        [("city".toList, .leaf (some "Newport".toList)),
         ("state".toList, .leaf none),
         ("geo".toList, .node [("lat".toList, .leaf (some "41".toList)),
                               ("lon".toList, .leaf (some "71".toList))])])]
      "{?addr*}".toList = some "?city=Newport&geo.lat=41&geo.lon=71".toList := by
  decide +kernel

end Template

/-! ## RFC 8785 -/

section Jcs
open Owl2Verify.SemWeb.Full.WebRfcs.Jcs

/-- 3.1 and Appendix E: a "parse then serialise" pair keeps string data "as is": for every
string without characters that need escaping, parsing its quoted form and canonicalising gives
the quoted form back, with no Unicode normalisation or other rewriting.  The parser and the
serialiser are arguments, so the condition ranges over arbitrary components. -/
def PreservesStrings (parse : String → Option JValue) (canon : JValue → Option String) : Prop :=
  ∀ s : String, (∀ c ∈ s.toList, c ≠ '"' ∧ c ≠ '\\' ∧ 0x20 ≤ c.toNat) →
    validUnicode (s.toList.map Char.toNat) = true →
    (parse ("\"" ++ s ++ "\"")).bind canon = some ("\"" ++ s ++ "\"")

/-- Two strings that Unicode normalisation would identify (U+00E9 and `e` U+0301) stay distinct
and unchanged through the reference parser and canonicaliser. -/
theorem strings_not_normalised :
    jcsOfText "\"é\"" = some "\"é\"" ∧
    jcsOfText "\"é\"" = some "\"é\"" := by
  decide +kernel

/-- Appendix B note 1: "values that are to be interpreted as true integers SHOULD be in the
range -9007199254740991 to 9007199254740991": the bit pattern is a finite value that is an
integer of absolute value at most 2^53 - 1, or is not an integer. -/
def safeInteger (bits : Nat) : Bool :=
  match decode bits with
  | .finite _ m e =>
    if e ≥ 0 then m * 2 ^ e.toNat ≤ 2 ^ 53 - 1
    else if m % 2 ^ (-e).toNat = 0 then m / 2 ^ (-e).toNat ≤ 2 ^ 53 - 1 else true
  | _ => false

/-- The two integer rows of Table 1: 2^53 - 1 is within the range, 2^53 ("Max pos int (1)") is
not. -/
theorem safeInteger_rows :
    safeInteger 0x433fffffffffffff = true ∧ safeInteger 0x4340000000000000 = false ∧
    safeInteger 0xc340000000000000 = false ∧ safeInteger 0x4430000000000000 = false ∧
    safeInteger 0x3ff8000000000000 = true := by
  decide +kernel

/-- Appendix E: "stream- and schema-based parsing MUST treat subtypes as "pure" (immutable)
JSON string types and perform the actual conversion to the designated native type in a
subsequent step."  A reviver is a conversion applied while parsing (the properties of a
top-level object). -/
def reviveTop (reviver : List Nat → JValue → JValue) : JValue → JValue
  | .object ps => .object (ps.map fun p => (p.1, reviver p.1 p.2))
  | v => v

/-- A reviver is pure when it leaves every string unchanged. -/
def PureSubtypes (reviver : List Nat → JValue → JValue) : Prop :=
  ∀ k u, reviver k (.string u) = .string u

/-- A pure reviver changes nothing, hence the canonical form is that of the original. -/
theorem pure_reviver_unchanged (reviver : List Nat → JValue → JValue) (h : PureSubtypes reviver)
    (ps : List (List Nat × JValue)) (hs : ∀ p ∈ ps, ∃ u, p.2 = .string u) :
    reviveTop reviver (.object ps) = .object ps := by
  simp only [reviveTop, JValue.object.injEq]
  conv => rhs; rw [← List.map_id ps]
  apply List.map_congr_left
  intro p hp
  obtain ⟨u, hu⟩ := hs p hp
  rcases p with ⟨k, v⟩
  simp only at hu
  subst hu
  show (k, reviver k (JValue.string u)) = (k, JValue.string u)
  rw [h k u]

/-- The Appendix E "BigInt" conversion done on the fly: the value `"055"` becomes `"55"`. -/
def naiveBig (k : List Nat) : JValue → JValue
  | .string u => if k == "big".toList.map Char.toNat then .string (u.dropWhile (· == 0x30)) else .string u
  | v => v

/-- Appendix E: with the pure reading the canonical form is
`{"big":"055","time":"2019-01-28T07:45:10Z","val":3.5}`; with the on-the-fly conversion the
string `"055"` changes to `"55"`, so the two disagree. -/
theorem subtype_impure_differs :
    (parseJson "{\"time\": \"2019-01-28T07:45:10Z\", \"big\": \"055\", \"val\": 3.5}").map
      (fun v => canonicalString (reviveTop naiveBig v)) =
      some (some "{\"big\":\"55\",\"time\":\"2019-01-28T07:45:10Z\",\"val\":3.5}") ∧
    ¬ PureSubtypes naiveBig := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  have := h ("big".toList.map Char.toNat) [0x30, 0x35]
  simp [naiveBig] at this

/-- Appendix F: the signature algorithm and its key are arguments (a delegated cryptographic
standard); the data are signed over the canonical bytes, and the signature is the value of a
designated property. -/
structure SignatureScheme where
  sign : List Nat → List Nat
  verify : List Nat → List Nat → Bool

/-- Appendix F creation: canonicalise the serialised data, sign, add the signature as the
designated property. -/
def signObject (sc : SignatureScheme) (sigProp : List Nat) (ps : List (List Nat × JValue)) :
    Except JcsError JValue :=
  (canonicalize (.object ps)).map fun bytes =>
    .object (ps ++ [(sigProp, .string (sc.sign bytes))])

/-- Appendix F verification: read the signature property, remove it, canonicalise the rest,
verify with the same algorithm and key. -/
def verifyObject (sc : SignatureScheme) (sigProp : List Nat) : JValue → Bool
  | .object ps =>
    match ps.find? (fun p => unitsEq p.1 sigProp) with
    | some (_, .string sig) =>
      match canonicalize (.object (ps.filter fun p => !unitsEq p.1 sigProp)) with
      | .ok bytes => sc.verify bytes sig
      | .error _ => false
    | _ => false
  | _ => false

theorem unitsEq_refl : ∀ l : List Nat, unitsEq l l = true
  | [] => rfl
  | a :: r => by simp [unitsEq, unitsEq_refl r]

/-- A signature created this way verifies, when the verifier accepts what the signer produces
and the data have no property of the signature's name. -/
theorem sign_verify (sc : SignatureScheme) (hsc : ∀ b, sc.verify b (sc.sign b) = true)
    (sigProp : List Nat) (ps : List (List Nat × JValue))
    (hfree : ∀ p ∈ ps, unitsEq p.1 sigProp = false) (v : JValue)
    (hv : signObject sc sigProp ps = .ok v) : verifyObject sc sigProp v = true := by
  unfold signObject at hv
  cases hc : canonicalize (.object ps) with
  | error e => rw [hc] at hv; simp [Functor.map, Except.map] at hv
  | ok bytes =>
    rw [hc] at hv
    simp only [Functor.map, Except.map, Except.ok.injEq] at hv
    subst hv
    have hf : ps.find? (fun p => unitsEq p.1 sigProp) = none := by
      rw [List.find?_eq_none]; intro p hp; simp [hfree p hp]
    have hfl : (ps ++ [(sigProp, JValue.string (sc.sign bytes))]).filter
        (fun p => !unitsEq p.1 sigProp) = ps := by
      rw [List.filter_append]
      have h1 : ps.filter (fun p => !unitsEq p.1 sigProp) = ps := by
        rw [List.filter_eq_self]; intro p hp; simp [hfree p hp]
      simp [h1, unitsEq_refl]
    simp [verifyObject, List.find?_append, hf, unitsEq_refl, hfl, hc, hsc]

/-- 5: the verification sequence with the RFC 8259 text parser as an argument (`parse`). -/
def verifyReceivedWith (parse : String → Option JValue) (ecosystemOk : JValue → Bool)
    (signatureOk : JValue → List Nat → Bool) (text : String) : Bool :=
  match parse text with
  | none => false
  | some v =>
    IJson v && ecosystemOk v &&
    match canonicalize v with
    | .ok bytes => signatureOk v bytes
    | .error _ => false

theorem verifyReceived_eq (e : JValue → Bool) (s : JValue → List Nat → Bool) (t : String) :
    verifyReceivedWith (fun x => parseJson x) e s t = verifyReceived e s t := rfl

end Jcs

/-! ## RFC 8288 -/

section Linking
open Owl2Verify.SemWeb.Full.WebRfcs.Linking

/-- 2: "the link target will sometimes be converted to a URI (see [RFC3987], Section 3.1) in
serialisations that do not support IRIs": the conversion is an argument. -/
def Link.serialisedTarget (iriToUri : List Char → List Char) (supportsIri : Bool) (l : Link) :
    List Char :=
  if supportsIri then l.target else iriToUri l.target

/-- 6: "the anchor parameter of the Link header field does not support IRIs; therefore, IRIs
must be converted to URIs before inclusion there": the conversion yields a URI-Reference. -/
def IriConversionOk (d : Delegates) (iriToUri : List Char → List Char) : Prop :=
  ∀ iri, d.isUriReference (iriToUri iri) = true

/-- 2.1: "Relation types SHOULD NOT infer any additional semantics based upon the presence or
absence of another link relation type, or its own cardinality of occurrence."  An
interpretation of a link in a set of links depends on the link only, except for the pairs the
document names (`exception`, "alternate" and "stylesheet" in HTML). -/
def NoCrossLinkSemantics {σ : Type} (interp : List Link → Link → σ)
    (exception : List Link → Link → Prop) : Prop :=
  ∀ ls ls' l, ¬ exception ls l → ¬ exception ls' l → interp ls l = interp ls' l

/-- 2.1.1: "Registered relation types MUST NOT constrain the media type of the link context and
MUST NOT constrain the available representation media types of the link target."  A
definition of a relation type states its constraints. -/
structure RelTypeDefinition where
  name : List Char
  constrainsContextMediaType : Bool
  constrainsTargetMediaTypes : Bool
  /-- Behaviours and properties of the target (allowed methods and so on) are allowed. -/
  targetBehaviours : List (List Char)

def RelTypeDefinition.conforms (d : RelTypeDefinition) : Bool :=
  isRegRelType d.name && !d.constrainsContextMediaType && !d.constrainsTargetMediaTypes

/-- 2.1.1: "Historically, registered relation types have been identified with a URI by
prefixing their names with an application-defined base URI.  This practice is NOT RECOMMENDED
... Applications that do use such URIs internally MUST NOT use them in link serialisations that
do not explicitly accommodate them." -/
def prefixedRegistered (base : List Char) : RelationType → Bool
  | .extension u => u.take base.length == base && isRegRelType (u.drop base.length)
  | .registered _ => false

/-- The practice that is NOT RECOMMENDED. -/
def RecommendedRelationUse (base : List Char) (rt : RelationType) : Prop :=
  prefixedRegistered base rt = false

/-- The MUST NOT: in a serialisation that does not accommodate them, no prefixed names. -/
def SerialisationUse (accommodates : Bool) (base : List Char) (rt : RelationType) : Prop :=
  accommodates = false → prefixedRegistered base rt = false

theorem prefixed_example :
    prefixedRegistered "http://example.com/rel/".toList
      (.extension "http://example.com/rel/next".toList) = true ∧
    prefixedRegistered "http://example.com/rel/".toList
      (.extension "http://example.com/other/next".toList) = false := by
  decide +kernel

/-- 2.2: "Target attribute definitions SHOULD specify: the serialisation of their values into
Unicode or a subset thereof ...; the semantics and error handling of multiple occurrences of
the target attribute on a given link", with the name rule `recommendedAttrName`. -/
structure AttributeDefinition where
  name : List Char
  valueSerialisation : Option (List Char)
  multipleOccurrences : Option (List Char)

def AttributeDefinition.wellSpecified (a : AttributeDefinition) : Bool :=
  recommendedAttrName a.name && a.valueSerialisation.isSome && a.multipleOccurrences.isSome

theorem attribute_definition_example :
    (AttributeDefinition.wellSpecified
      ⟨"hreflang".toList, some "Language-Tag".toList, some "first occurrence".toList⟩) = true ∧
    (AttributeDefinition.wellSpecified ⟨"my*attr".toList, some [], some []⟩) = false := by
  decide +kernel

end Linking

/-! ## RFC 7240 -/

section PreferSec
open Owl2Verify.SemWeb.Full.WebRfcs.Prefer
open Owl2Verify.SemWeb.Full.WebRfcs.Linking (isToken)

/-- 2: "The parameters ... meaning ... determined by the preference; the order of parameters is
not significant": equal name and value, parameters equal up to order. -/
def Preference.equiv (p q : Preference) : Prop :=
  p.name = q.name ∧ p.value = q.value ∧ p.params.Perm q.params

/-- Pointwise equivalence of two preference lists. -/
inductive EquivLists : List Preference → List Preference → Prop
  | nil : EquivLists [] []
  | cons {p q ps qs} : Preference.equiv p q → EquivLists ps qs → EquivLists (p :: ps) (q :: qs)

theorem findPref_equiv (n : String) :
    ∀ {ps qs : List Preference}, EquivLists ps qs →
      (findPref ps n).map (·.value) = (findPref qs n).map (·.value)
  | _, _, .nil => rfl
  | _, _, .cons ⟨hn, hv, _⟩ h' => by
    have ih := findPref_equiv n h'
    simp only [findPref] at ih ⊢
    simp [List.find?_cons, hn, hv, ih]
    split <;> simp_all

theorem option_bind_value {α : Type} (a b : Option Preference) (g : Option (List Char) → Option α)
    (h : a.map (·.value) = b.map (·.value)) :
    a.bind (fun p => g p.value) = b.bind (fun p => g p.value) := by
  cases a <;> cases b <;> simp_all

/-- The server's reading of the preferences does not depend on the order of parameters (it does
not read them at all). -/
theorem understand_param_order {ps qs : List Preference}
    (h : EquivLists ps qs) : understand ps = understand qs := by
  have key := fun n => findPref_equiv n h
  unfold understand
  have e1 := key "respond-async"
  have e2 := key "return"
  have e3 := key "wait"
  have e4 := key "handling"
  have s1 : (findPref ps "respond-async").isSome = (findPref qs "respond-async").isSome := by
    cases a : findPref ps "respond-async" <;> cases b : findPref qs "respond-async" <;>
      simp_all
  rw [s1,
    option_bind_value _ _ (fun v => if v == some "representation".toList then some ReturnPref.representation
      else if v == some "minimal".toList then some ReturnPref.minimal else none) e2,
    option_bind_value _ _ (fun v => v.bind parseDelaySeconds) e3,
    option_bind_value _ _ (fun v => if v == some "strict".toList then some HandlingPref.strict
      else if v == some "lenient".toList then some HandlingPref.lenient else none) e4]

/-- 2: "[implementers] SHOULD NOT use the Prefer header mechanism for content negotiation": the
representation chosen (its media type) does not depend on the preferences, whatever else they
change (for example `return`). -/
def NoContentNegotiation {α β : Type} (mediaType : α → List Preference → β) : Prop :=
  ∀ x ps qs, mediaType x ps = mediaType x qs

/-- 4.2: "the selection of which type of entity to return, if any at all, is solely at the
discretion of the server": no response is excluded by the client's preference. -/
inductive ResponseKind where | representation | statusEntity | none
  deriving DecidableEq, Repr

def ResponseAllowed (_u : Understood) (_r : ResponseKind) : Prop := True

theorem return_pref_server_discretion (u : Understood) (r : ResponseKind) :
    ResponseAllowed u r := trivial

/-- 5.1: the registration template ("Preference", "Value", "Optional Parameters",
"Description", "Reference", "Notes"); "The "Value" and "Optional Parameters" fields MAY be
omitted ... if the specific preference token definition does not define either". -/
structure RegistrationRequest where
  preference : List Char
  values : Option (List (List Char))
  optionalParameters : Option (List (List Char))
  description : List Char
  reference : List Char
  notes : Option (List Char)

/-- The checks of the Expert Reviewer that the text makes precise: the name is a token and not
identical to a registered name; values and parameter names are tokens (the grammar of
Section 2).  That the name is "appropriate to the specificity", that the preference does not
constrain behaviour and that a security discussion is "proper and complete" are judgements. -/
def expertChecks (registered : List (List Char)) (r : RegistrationRequest) : Bool :=
  isToken r.preference && !registered.contains r.preference &&
  (r.values.getD []).all isToken && (r.optionalParameters.getD []).all isToken

theorem expert_example :
    expertChecks (initialRegistry.map (·.1.toList))
      ⟨"example".toList, none, none, "d".toList, "ref".toList, none⟩ = true ∧
    expertChecks (initialRegistry.map (·.1.toList))
      ⟨"wait".toList, none, none, "d".toList, "ref".toList, none⟩ = false := by
  decide +kernel

end PreferSec

/-! ## RFC 5789 -/

section PatchSec
open Owl2Verify.SemWeb.Full.WebRfcs.Patch

/-- 2: "Clients using this kind of patch application SHOULD use a conditional request such that
the request will fail if the resource has been updated since the client last accessed the
resource": for a patch format that needs a known base-point, the request carries `If-Match` or
`If-Unmodified-Since`. -/
def ClientConditional (needsBasePoint : Bool) (req : Request)
    (ifUnmodifiedSince : Option (List Char)) : Prop :=
  needsBasePoint = true → req.ifMatch.isSome = true ∨ ifUnmodifiedSince.isSome = true

end PatchSec

end Owl2Verify.SemWeb.Full.WebRfcs.Gap
