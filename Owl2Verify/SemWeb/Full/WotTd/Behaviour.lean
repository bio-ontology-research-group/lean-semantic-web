import Owl2Verify.SemWeb.Full.WotTd.Security
import Owl2Verify.SemWeb.Full.WotTd.Defaults
import Owl2Verify.SemWeb.Full.WotTd.DataSchema
/-!
  Owl2Verify.SemWeb.Full.WotTd.Behaviour

  WoT Thing Description 1.1: the requirements on TD Processors, Consumers and Things -- the
  processor clauses of 5.3, 5.4, 6 and 6.3.2, the behavioural assertions of 8 (8.1 security
  configurations, 8.2 data schemas, 8.3 protocol bindings, 5.3.4.2.2 responses), Basic and Full
  Validation (6.5.2, 6.5.3), the security and privacy clauses of 10 and 11, and the IANA data
  of 6.4 and 12.  The Thing and the Consumer are abstract structures; whatever the TD does not
  determine (which mechanisms a Thing really requires, which payloads it sends, how a protocol
  binding constrains a form) is a field.
-/

namespace Owl2Verify.SemWeb.Full.WotTd

/-! ## Processor clauses -/

/-- 5.3 "A TD Processor MUST satisfy the Class instantiation constraints on all Classes defined
in 5.3.1 ... 5.3.4": a processor that accepts a document only if it is an instance of Thing. -/
def RespectsClasses (P : Params) (accepts : Json → Bool) : Prop :=
  ∀ td, accepts td = true → jsonInstance P.inst tdModel td "Thing" = true

/-- 5.4 "When assignments in a TD are missing, a TD Processor MUST follow the Default Value
assignments": the processor's view of a TD agrees with its view of the TD with all defaults
assigned. -/
def FollowsDefaults {α : Type} (interpret : Json → α) : Prop :=
  ∀ td, interpret td = interpret (fillDefaults td)

/-- 6 "A TD Processor MUST be able to serialize Thing Descriptions into the JSON format [RFC8259]
and/or deserialize Thing Descriptions from that format, according to the rules noted in 6.1 ...
and 6.3": a deserialiser that reads JSON as Objects by 6.1 and a serialiser that writes them back
(round trip on the examples, see `Examples`). -/
def deserialize (j : Json) : Obj := j.toObj

/-- The serialiser of 6.1. -/
def serialize (o : Obj) : Json := o.toJson

/-- 6.3.2 "each human-readable string value MUST be processed independently ... a TD Processor
cannot carry forward changes in direction from one string to another, or infer direction for one
string from another one elsewhere in the TD": the direction a processor assigns to a string
depends only on the string and on the document-wide defaults (`@language`, `@direction`). -/
def DirectionIndependent {D : Type} (dir : Json → String → D) : Prop :=
  ∃ f : Option String → Option Json → String → D, ∀ td s,
    dir td s = f (ctxLanguage td) ((match td.get? "@context" with
      | some (.arr xs) => (xs.filterMap (fun x => x.get? "@direction")).head?
      | _ => none)) s

/-! ## 8 Behavioral Assertions -/

/-- An abstract Thing as far as the behavioural assertions need it, per interaction name. -/
structure Thing where
  /-- The access mechanisms (security definition names) the Thing requires for an interaction. -/
  requires : String → String → Prop
  /-- Payloads the Thing accepts / returns in an interaction (by affordance name and operation). -/
  accepts : String → String → Json → Prop
  returns : String → String → Json → Prop
  /-- Requests (as JSON descriptions) the Thing accepts in an interaction. -/
  acceptsRequest : String → Json → Prop
  /-- URIs the Thing serves for an interaction. -/
  servesUri : String → String → Prop
  /-- Content types of the responses the Thing sends through a form. -/
  responseTypes : Json → String → Prop

/-- The security definition names a form specifies, through combos. -/
def specifiedMechanisms (td f : Json) : List String :=
  (reachableSchemes (secDefs td) (secFuel td) (effectiveSecurity td f)).map (·.1)

/-- 8.1 "If a Thing requires a specific access mechanism for an interaction, that mechanism MUST
be specified in the security configuration of the Thing Description.  If a Thing does not require
a specific access mechanism for an interaction, that mechanism MUST NOT be specified". -/
def SecurityAccurate (td : Json) (T : Thing) : Prop :=
  ∀ a ∈ affordances td, ∀ f ∈ a.2.2.arrAt "forms", ∀ m : String,
    (T.requires a.2.1 m → m ∈ specifiedMechanisms td f) ∧
    (m ∈ specifiedMechanisms td f → (secDefs td).find? (·.1 == m) = none ∨
      ((secDefs td).find? (·.1 == m)).map (fun d => d.2.strAt? "scheme") = some (some "combo") ∨
      ((secDefs td).find? (·.1 == m)).map (fun d => d.2.strAt? "scheme") = some (some "nosec") ∨
      T.requires a.2.1 m)

/-- The data schemas of an operation on an affordance (Table 28). -/
def schemasOf (td : Json) (aff op : String) : Option Json × Option Json :=
  match (affordances td).find? (·.2.1 == aff) with
  | some a => opDataSchemas a.2.2 op
  | none => (none, none)

/-- 8.2 "A WoT Thing Description MUST accurately describe the data returned and accepted by each
interaction" (with 8.2 "A Thing MAY return additional data": the validator accepts additional
members and items). -/
def DataAccurate (SP : SchemaParams) (td : Json) (T : Thing) : Prop :=
  ∀ aff op v,
    (T.returns aff op v → ∀ s, (schemasOf td aff op).2 = some s → valid SP s v = true) ∧
    (∀ s, (schemasOf td aff op).1 = some s → valid SP s v = true → T.accepts aff op v)

/-- Data described by a schema with nothing beyond it: no member outside `properties` and no
item beyond a positional `items` array, at any depth. -/
def describedOnly : Nat → Json → Json → Bool
  | 0, _, _ => false
  | n + 1, sch, .obj kvs =>
    kvs.all (fun p => match (sch.mapAt "properties").find? (·.1 == p.1) with
      | some q => describedOnly n q.2 p.2
      | none => false)
  | n + 1, sch, .arr ys =>
    match sch.get? "items" with
    | some (.arr ss) => decide (ys.length ≤ ss.length) && (ys.zip ss).all (fun p => describedOnly n p.2 p.1)
    | some s => ys.all (describedOnly n s)
    | none => true
  | _ + 1, _, _ => true

/-- An abstract Consumer: the payloads and URIs it generates, and what it accepts. -/
structure Consumer where
  generates : String → String → Json → Prop
  acceptsData : String → String → Json → Prop
  generatesUri : String → String → Prop

/-- 8.2 "A Consumer when interacting with another target Thing described in a WoT Thing
Description MUST generate data organized according to the data schemas given in the corresponding
interactions" and "MUST NOT generate data not described in the data schemas". -/
def ConsumerGeneratesDescribed (SP : SchemaParams) (td : Json) (C : Consumer) : Prop :=
  ∀ aff op v s, (schemasOf td aff op).1 = some s → C.generates aff op v →
    valid SP s v = true ∧ describedOnly (s.size + v.size + 1) s v = true

/-- 8.2 "A Consumer when interacting with another Thing MUST accept without error any additional
data not described in the data schemas given in the Thing Description of the target Thing". -/
def ConsumerAcceptsAdditional (SP : SchemaParams) (td : Json) (C : Consumer) : Prop :=
  ∀ aff op v s, (schemasOf td aff op).2 = some s → valid SP s v = true → C.acceptsData aff op v

/-- The URIs a TD allows for an interaction: each form's `href`, resolved against `base` (RFC 3986
§5, a parameter) and expanded as a URI Template with some values (RFC 6570, simplified). -/
def allowedUris (resolve : Option String → String → String) (enc : String → String) (td : Json)
    (aff : String) (u : String) : Prop :=
  ∃ a ∈ affordances td, a.2.1 = aff ∧ ∃ f ∈ a.2.2.arrAt "forms", ∃ env : String → Option String,
    u = expandTemplate enc env (resolve (td.strAt? "base") ((f.strAt? "href").getD ""))

/-- 8.2 "A Consumer when interacting with another Thing MUST generate URIs according to the URI
Templates, base URIs, and form href parameters given in the Thing Description". -/
def ConsumerUrisOk (resolve : Option String → String → String) (enc : String → String) (td : Json)
    (C : Consumer) : Prop :=
  ∀ aff u, C.generatesUri aff u → allowedUris resolve enc td aff u

/-- 8.2 "URI Templates, base URIs, and href members in a WoT Thing Description MUST accurately
describe the WoT Interface of the Thing". -/
def UrisAccurate (resolve : Option String → String → String) (enc : String → String) (td : Json)
    (T : Thing) : Prop :=
  ∀ aff u, T.servesUri aff u ↔ allowedUris resolve enc td aff u

/-- The URI scheme of a submission target (the characters before the first `:`). -/
def uriScheme (h : String) : String := String.ofList (h.toList.takeWhile (· != ':'))

/-- 8.3 "Every form in a WoT Thing Description MUST follow the requirements of the Protocol Binding
indicated by the URI scheme [RFC3986] of its href member" (the binding requirements are a
parameter, by scheme). -/
def FormsFollowBindings (binding : String → Json → Prop) (td : Json) : Prop :=
  ∀ p ∈ allForms td, binding (uriScheme ((p.2.strAt? "href").getD "")) p.2

/-- 8.3 "Every form in a WoT Thing Description MUST accurately describe requests (including
request headers, if present) accepted by the Thing in an interaction" (`describes` relates a form
to a request, a parameter). -/
def FormsAccurate (describes : Json → Json → Prop) (td : Json) (T : Thing) : Prop :=
  ∀ a ∈ affordances td, ∀ req, T.acceptsRequest a.2.1 req ↔ ∃ f ∈ a.2.2.arrAt "forms", describes f req

/-- 5.3.4.2.2 "If the content type of the expected response differs from the content type of the
form, the Form instance MUST include a name-value pair with the name response"; "If the content
type of an additional expected response differs ... MUST include an entry ... that includes a
value for the name contentType". -/
def ResponsesDeclared (td : Json) (T : Thing) : Prop :=
  ∀ p ∈ allForms td, ∀ ct, T.responseTypes p.2 ct →
    ct = responseContentType p.2 ∨ ct ∈ additionalContentTypes p.2

/-- 5.3.4.2.2 "If the data schema of an additional expected response differs from the output data
schema of the interaction, the Form instance MUST include an entry in the array associated with
the name additionalResponses that includes a value for the name schema" (`returnsWith f s`: the
Thing returns, through form `f`, data described by schema `s`). -/
def AdditionalSchemasDeclared (td : Json) (returnsWith : Json → Json → Prop) : Prop :=
  ∀ a ∈ affordances td, ∀ f ∈ a.2.2.arrAt "forms", ∀ s, returnsWith f s →
    a.2.2.get? "output" = some s ∨
    ∃ r ∈ f.arrAt "additionalResponses", ∃ nm, r.strAt? "schema" = some nm ∧
      ((td.mapAt "schemaDefinitions").find? (·.1 == nm)).map (·.2) = some s

/-! ## 6.5 Validation levels -/

/-- 6.5.2 Basic Validation: "all those covered by 6.5.1 Minimal Validation as well as basic
validation of semantic definitions" -- the semantic check (JSON-LD context files and SHACL
shapes, possibly for extensions) is a parameter. -/
def basicValid (P : Params) (semantic : Json → Bool) (td : Json) : Bool :=
  minimalValid P td && semantic td

/-- 6.5.3 Full Validation: "confirms that all the assertions in this document are satisfied,
including the assertions given in 8. Behavioral Assertions". -/
def FullValid (P : Params) (semantic : Json → Bool) (SP : SchemaParams)
    (resolve : Option String → String → String) (enc : String → String)
    (binding : String → Json → Prop) (describes : Json → Json → Prop) (td : Json) (T : Thing) : Prop :=
  basicValid P semantic td = true ∧ SecurityAccurate td T ∧ DataAccurate SP td T ∧
  UrisAccurate resolve enc td T ∧ FormsFollowBindings binding td ∧ FormsAccurate describes td T ∧
  ResponsesDeclared td T

/-! ## 10 Security and 11 Privacy Considerations -/

/-- The context of obtaining and using a TD: properties of channels, implementations and
deployments that the TD does not record. -/
structure Deployment where
  /-- 10.1 the channel through which a TD was obtained authenticates both parties / the provider. -/
  mutualAuth : Bool
  providerAuth : Bool
  consumerIsPerson : Bool
  /-- 10.3 access is managed with tokens. -/
  usesTokens : Bool
  /-- 10.7 the Consumer enforces memory limits during JSON-LD processing. -/
  memoryLimits : Bool
  /-- 11.1 the implementation is constrained, uses vetted static contexts, follows remote contexts. -/
  constrained : Bool
  vettedContexts : Bool
  fetchesRemoteContexts : Bool
  /-- 11.2 there is a mechanism to update the id. -/
  idUpdatable : Bool
  /-- 11.3 the TD is provided only to authorized users. -/
  onlyAuthorized : Bool

/-- 10.1 "Thing Descriptions SHOULD be obtained only through mutually authenticated secure channels
... In cases where the Consumer is associated with a person ... TDs MAY be obtained through a
channel where only the TD provider is authenticated." -/
def tdChannelOk (d : Deployment) : Bool := d.mutualAuth || (d.consumerIsPerson && d.providerAuth)

/-- 10.3 "tokens SHOULD be used to manage access"; 10.7 "Consumers SHOULD set and enforce limits
on memory usage"; 11.1 "Constrained implementations SHOULD use vetted versions of their supported
context extensions ... SHOULD NOT follow links to remote contexts"; 11.2 "there SHOULD be a
mechanism to update the id"; 11.3 "Only authorized users SHOULD be provided access". -/
def deploymentRecommendations (d : Deployment) : Bool :=
  tdChannelOk d && d.usesTokens && d.memoryLimits &&
  (!d.constrained || (d.vettedContexts && !d.fetchesRemoteContexts)) && d.idUpdatable && d.onlyAuthorized

/-- 10.5 "HTML markup SHOULD NOT be used for internationalization purposes in TD strings": no
human-readable string contains a `<` followed by a letter or `/` (a tag), simplified. -/
def noHtmlMarkup (td : Json) : Bool :=
  let tagLike (s : String) : Bool :=
    let rec go : List Char → Bool
      | '<' :: c :: rest => c.isAlpha || c == '/' || go (c :: rest)
      | _ :: rest => go rest
      | [] => false
    go s.toList
  (["title", "description"].flatMap (fun k => valuesNamed k td)).all (fun v => !(v.getStr?.map tagLike).getD false) &&
  (multiLanguageObjects td).all (fun m => m.members.all (fun p => !(p.2.getStr?.map tagLike).getD false))

/-- 11.4 "The value of the id of a TD SHOULD NOT contain metadata describing the Thing or from the
TD itself" (what counts as metadata is a parameter); 11.5 "TD identifiers SHOULD be generated using
a distributed mechanism such as UUIDs" (checked as a `urn:uuid:` identifier, simplified). -/
def idRecommendations (containsMetadata : String → Json → Bool) (td : Json) : Bool :=
  match td.strAt? "id" with
  | some i => !containsMetadata i td && startsWith i "urn:uuid:"
  | none => true

/-- 10.4 "The auto security scheme MAY be used if vulnerability scanning is a concern" -- a
permission; recorded as the scheme name it refers to. -/
def autoSchemeName : String := "auto"

/-! ## 6.4 Identification and 12 IANA Considerations -/

/-- 6.4 / 12.1 "The JSON-based serialization of Thing Descriptions is identified by the media type
application/td+json". -/
def tdMediaType : String := "application/td+json"

/-- 12.2 the Thing Model media type. -/
def tmMediaType : String := "application/tm+json"

/-- 6.4 / 12.3.1 "the CoAP Content-Format ID 432". -/
def tdCoapContentFormat : Nat := 432

/-- 12.3.2 "ID: 433" (12.3 says "for the WoT Thing Model is - (tbd)"). -/
def tmCoapContentFormat : Nat := 433

/-- 12.1 / 12.2 registration data: subtype, required and optional parameters, file extensions. -/
structure MediaTypeReg where
  subtype : String
  requiredParams : List String
  optionalParams : List String
  extensions : List String
  deriving Repr

/-- 12.1 application/td+json. -/
def tdReg : MediaTypeReg := ⟨"td+json", [], [], [".jsontd"]⟩

/-- 12.2 application/tm+json ("(preferred file extension)" is `.tm.jsonld`). -/
def tmReg : MediaTypeReg := ⟨"tm+json", [], [], [".jsontm", ".tm.json", ".tm.jsonld"]⟩

end Owl2Verify.SemWeb.Full.WotTd
