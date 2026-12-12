import Owl2Verify.SemWeb.Full.ActivityStreams.Vocab
/-!
# Activity Streams 2.0: the normative JSON-LD context and context processing

Core 2.1: "The serialized JSON form of an Activity Streams 2.0 document MUST be consistent with what
would be produced by the standard JSON-LD 1.0 Processing Algorithms and API [JSON-LD-API]
Compaction Algorithm using, at least, the normative JSON-LD @context definition provided here."

* `normativeTerms`, `normative`: the context served at https://www.w3.org/ns/activitystreams
  (fetched with `Accept: application/ld+json`), every entry in file order, transcribed
  mechanically.
* `addLocal`, `activeContext`: how a document's `@context` (string, object or array, Core 2.1.1 to
  2.1.3) yields the context in force, with the rule "the implementation MUST assume that the
  normative @context definition still applies" (Core 2.1).
* `expandIri`: IRI expansion for terms, compact IRIs (Core 5.1) and `@vocab`. This is the part of
  the JSON-LD 1.0 IRI Expansion algorithm (JSON-LD-API 6.3) that the Core document relies on; the
  JSON-LD algorithms themselves are delegated (base IRI resolution, keyword aliasing beyond the
  context, and error handling are not modelled).
* Remote contexts other than the normative one are a parameter (`remote`), since dereferencing
  is HTTP.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- A term definition: IRI mapping (as written, possibly compact or a keyword), type coercion
(`@type`), container mapping (`@container`), and whether the term was explicitly set to `null`. -/
structure TermDef where
  iri : String
  coerce : Option String := none
  container : Option String := none
  isNull : Bool := false
deriving DecidableEq, Repr

/-- An active context: term definitions (newest first), `@vocab`, `@language`. -/
structure Ctx where
  terms : List (String × TermDef)
  vocab : Option String
  lang : Option String

def normativeTerms : List (String × TermDef) := [
  ("xsd", { iri := "http://www.w3.org/2001/XMLSchema#" }),
  ("as", { iri := "https://www.w3.org/ns/activitystreams#" }),
  ("ldp", { iri := "http://www.w3.org/ns/ldp#" }),
  ("vcard", { iri := "http://www.w3.org/2006/vcard/ns#" }),
  ("id", { iri := "@id" }),
  ("type", { iri := "@type" }),
  ("Accept", { iri := "as:Accept" }),
  ("Activity", { iri := "as:Activity" }),
  ("IntransitiveActivity", { iri := "as:IntransitiveActivity" }),
  ("Add", { iri := "as:Add" }),
  ("Announce", { iri := "as:Announce" }),
  ("Application", { iri := "as:Application" }),
  ("Arrive", { iri := "as:Arrive" }),
  ("Article", { iri := "as:Article" }),
  ("Audio", { iri := "as:Audio" }),
  ("Block", { iri := "as:Block" }),
  ("Collection", { iri := "as:Collection" }),
  ("CollectionPage", { iri := "as:CollectionPage" }),
  ("Relationship", { iri := "as:Relationship" }),
  ("Create", { iri := "as:Create" }),
  ("Delete", { iri := "as:Delete" }),
  ("Dislike", { iri := "as:Dislike" }),
  ("Document", { iri := "as:Document" }),
  ("Event", { iri := "as:Event" }),
  ("Follow", { iri := "as:Follow" }),
  ("Flag", { iri := "as:Flag" }),
  ("Group", { iri := "as:Group" }),
  ("Ignore", { iri := "as:Ignore" }),
  ("Image", { iri := "as:Image" }),
  ("Invite", { iri := "as:Invite" }),
  ("Join", { iri := "as:Join" }),
  ("Leave", { iri := "as:Leave" }),
  ("Like", { iri := "as:Like" }),
  ("Link", { iri := "as:Link" }),
  ("Mention", { iri := "as:Mention" }),
  ("Note", { iri := "as:Note" }),
  ("Object", { iri := "as:Object" }),
  ("Offer", { iri := "as:Offer" }),
  ("OrderedCollection", { iri := "as:OrderedCollection" }),
  ("OrderedCollectionPage", { iri := "as:OrderedCollectionPage" }),
  ("Organization", { iri := "as:Organization" }),
  ("Page", { iri := "as:Page" }),
  ("Person", { iri := "as:Person" }),
  ("Place", { iri := "as:Place" }),
  ("Profile", { iri := "as:Profile" }),
  ("Question", { iri := "as:Question" }),
  ("Reject", { iri := "as:Reject" }),
  ("Remove", { iri := "as:Remove" }),
  ("Service", { iri := "as:Service" }),
  ("TentativeAccept", { iri := "as:TentativeAccept" }),
  ("TentativeReject", { iri := "as:TentativeReject" }),
  ("Tombstone", { iri := "as:Tombstone" }),
  ("Undo", { iri := "as:Undo" }),
  ("Update", { iri := "as:Update" }),
  ("Video", { iri := "as:Video" }),
  ("View", { iri := "as:View" }),
  ("Listen", { iri := "as:Listen" }),
  ("Read", { iri := "as:Read" }),
  ("Move", { iri := "as:Move" }),
  ("Travel", { iri := "as:Travel" }),
  ("IsFollowing", { iri := "as:IsFollowing" }),
  ("IsFollowedBy", { iri := "as:IsFollowedBy" }),
  ("IsContact", { iri := "as:IsContact" }),
  ("IsMember", { iri := "as:IsMember" }),
  ("subject", { iri := "as:subject", coerce := some "@id" }),
  ("relationship", { iri := "as:relationship", coerce := some "@id" }),
  ("actor", { iri := "as:actor", coerce := some "@id" }),
  ("attributedTo", { iri := "as:attributedTo", coerce := some "@id" }),
  ("attachment", { iri := "as:attachment", coerce := some "@id" }),
  ("bcc", { iri := "as:bcc", coerce := some "@id" }),
  ("bto", { iri := "as:bto", coerce := some "@id" }),
  ("cc", { iri := "as:cc", coerce := some "@id" }),
  ("context", { iri := "as:context", coerce := some "@id" }),
  ("current", { iri := "as:current", coerce := some "@id" }),
  ("first", { iri := "as:first", coerce := some "@id" }),
  ("generator", { iri := "as:generator", coerce := some "@id" }),
  ("icon", { iri := "as:icon", coerce := some "@id" }),
  ("image", { iri := "as:image", coerce := some "@id" }),
  ("inReplyTo", { iri := "as:inReplyTo", coerce := some "@id" }),
  ("items", { iri := "as:items", coerce := some "@id" }),
  ("instrument", { iri := "as:instrument", coerce := some "@id" }),
  ("orderedItems", { iri := "as:items", coerce := some "@id", container := some "@list" }),
  ("last", { iri := "as:last", coerce := some "@id" }),
  ("location", { iri := "as:location", coerce := some "@id" }),
  ("next", { iri := "as:next", coerce := some "@id" }),
  ("object", { iri := "as:object", coerce := some "@id" }),
  ("oneOf", { iri := "as:oneOf", coerce := some "@id" }),
  ("anyOf", { iri := "as:anyOf", coerce := some "@id" }),
  ("closed", { iri := "as:closed", coerce := some "xsd:dateTime" }),
  ("origin", { iri := "as:origin", coerce := some "@id" }),
  ("accuracy", { iri := "as:accuracy", coerce := some "xsd:float" }),
  ("prev", { iri := "as:prev", coerce := some "@id" }),
  ("preview", { iri := "as:preview", coerce := some "@id" }),
  ("replies", { iri := "as:replies", coerce := some "@id" }),
  ("result", { iri := "as:result", coerce := some "@id" }),
  ("audience", { iri := "as:audience", coerce := some "@id" }),
  ("partOf", { iri := "as:partOf", coerce := some "@id" }),
  ("tag", { iri := "as:tag", coerce := some "@id" }),
  ("target", { iri := "as:target", coerce := some "@id" }),
  ("to", { iri := "as:to", coerce := some "@id" }),
  ("url", { iri := "as:url", coerce := some "@id" }),
  ("altitude", { iri := "as:altitude", coerce := some "xsd:float" }),
  ("content", { iri := "as:content" }),
  ("contentMap", { iri := "as:content", container := some "@language" }),
  ("name", { iri := "as:name" }),
  ("nameMap", { iri := "as:name", container := some "@language" }),
  ("duration", { iri := "as:duration", coerce := some "xsd:duration" }),
  ("endTime", { iri := "as:endTime", coerce := some "xsd:dateTime" }),
  ("height", { iri := "as:height", coerce := some "xsd:nonNegativeInteger" }),
  ("href", { iri := "as:href", coerce := some "@id" }),
  ("hreflang", { iri := "as:hreflang" }),
  ("latitude", { iri := "as:latitude", coerce := some "xsd:float" }),
  ("longitude", { iri := "as:longitude", coerce := some "xsd:float" }),
  ("mediaType", { iri := "as:mediaType" }),
  ("published", { iri := "as:published", coerce := some "xsd:dateTime" }),
  ("radius", { iri := "as:radius", coerce := some "xsd:float" }),
  ("rel", { iri := "as:rel" }),
  ("startIndex", { iri := "as:startIndex", coerce := some "xsd:nonNegativeInteger" }),
  ("startTime", { iri := "as:startTime", coerce := some "xsd:dateTime" }),
  ("summary", { iri := "as:summary" }),
  ("summaryMap", { iri := "as:summary", container := some "@language" }),
  ("totalItems", { iri := "as:totalItems", coerce := some "xsd:nonNegativeInteger" }),
  ("units", { iri := "as:units" }),
  ("updated", { iri := "as:updated", coerce := some "xsd:dateTime" }),
  ("width", { iri := "as:width", coerce := some "xsd:nonNegativeInteger" }),
  ("describes", { iri := "as:describes", coerce := some "@id" }),
  ("formerType", { iri := "as:formerType", coerce := some "@id" }),
  ("deleted", { iri := "as:deleted", coerce := some "xsd:dateTime" }),
  ("inbox", { iri := "ldp:inbox", coerce := some "@id" }),
  ("outbox", { iri := "as:outbox", coerce := some "@id" }),
  ("following", { iri := "as:following", coerce := some "@id" }),
  ("followers", { iri := "as:followers", coerce := some "@id" }),
  ("streams", { iri := "as:streams", coerce := some "@id" }),
  ("preferredUsername", { iri := "as:preferredUsername" }),
  ("endpoints", { iri := "as:endpoints", coerce := some "@id" }),
  ("uploadMedia", { iri := "as:uploadMedia", coerce := some "@id" }),
  ("proxyUrl", { iri := "as:proxyUrl", coerce := some "@id" }),
  ("liked", { iri := "as:liked", coerce := some "@id" }),
  ("oauthAuthorizationEndpoint", { iri := "as:oauthAuthorizationEndpoint", coerce := some "@id" }),
  ("oauthTokenEndpoint", { iri := "as:oauthTokenEndpoint", coerce := some "@id" }),
  ("provideClientKey", { iri := "as:provideClientKey", coerce := some "@id" }),
  ("signClientKey", { iri := "as:signClientKey", coerce := some "@id" }),
  ("sharedInbox", { iri := "as:sharedInbox", coerce := some "@id" }),
  ("Public", { iri := "as:Public", coerce := some "@id" }),
  ("source", { iri := "as:source" }),
  ("likes", { iri := "as:likes", coerce := some "@id" }),
  ("shares", { iri := "as:shares", coerce := some "@id" }),
  ("alsoKnownAs", { iri := "as:alsoKnownAs", coerce := some "@id" })]

/-- The normative context: the terms above and `"@vocab": "_:"` (no `@language`). -/
def normative : Ctx := { terms := normativeTerms, vocab := some "_:", lang := none }

/-- The newest definition of a term. -/
def Ctx.lookup (c : Ctx) (k : String) : Option TermDef := (c.terms.find? (fun p => p.1 == k)).map (·.2)

/-- A defined (non-null) term. -/
def Ctx.defined (c : Ctx) (k : String) : Option TermDef :=
  match c.lookup k with
  | some d => if d.isNull then none else some d
  | none => none

/-- IRI expansion (JSON-LD-API 6.3, the cases used by AS2): keywords stay; with `vocabRel` a defined
term maps to its (expanded) IRI; `prefix:suffix` with a defined prefix maps to the prefix IRI
followed by the suffix (Core 5.1 "Compact URI"); `_:` blank node identifiers and `scheme://`
strings stay; otherwise, with `vocabRel`, `@vocab` is prepended. Fuel bounds the expansion of term
definitions that are themselves compact IRIs. -/
def expandN : Nat → Ctx → Bool → String → String
  | 0, _, _, s => s
  | n + 1, c, vr, s =>
    if hasPrefix "@" s then s
    else match (if vr then c.defined s else none) with
      | some d => expandN n c false d.iri
      | none =>
        match splitFirst ':' s.toList with
        | (pre, some suf) =>
          if pre == ['_'] || hasPrefix "//" (String.ofList suf) then s
          else match c.defined (String.ofList pre) with
            | some d => expandN n c false d.iri ++ String.ofList suf
            | none => s
        | (_, none) =>
          if vr then (match c.vocab with | some v => v ++ s | none => s) else s

/-- IRI expansion with fuel 4. `vocabRel = true` for property names and `type` values,
`false` for values coerced to `@id` (JSON-LD-API 6.3: document-relative). -/
def expandIri (c : Ctx) (vocabRel : Bool) (s : String) : String := expandN 4 c vocabRel s

/-- Merge a context into another (the merged definitions take precedence). -/
def Ctx.merge (c r : Ctx) : Ctx :=
  { terms := r.terms ++ c.terms, vocab := r.vocab.orElse (fun _ => c.vocab),
    lang := r.lang.orElse (fun _ => c.lang) }

/-- One entry of a local context object. -/
def addEntry (c : Ctx) (kv : String × Json) : Ctx :=
  let (k, v) := kv
  if k == "@vocab" then
    match v with
    | .str s => { c with vocab := some s }
    | _ => { c with vocab := none }
  else if k == "@language" then
    match v with
    | .str s => { c with lang := some s }
    | _ => { c with lang := none }
  else match v with
    | .str s => { c with terms := (k, { iri := s }) :: c.terms }
    | .null => { c with terms := (k, { iri := "", isNull := true }) :: c.terms }
    | .obj _ =>
      let iri := match v.get? "@id" with | some (.str s) => s | _ => k
      let co := match v.get? "@type" with | some (.str s) => some s | _ => none
      let cn := match v.get? "@container" with | some (.str s) => some s | _ => none
      { c with terms := (k, { iri := iri, coerce := co, container := cn }) :: c.terms }
    | _ => c

/-- A local context object (JSON-LD 1.0 Context Processing, simplified to term definitions,
`@vocab` and `@language`). -/
def addLocal (c : Ctx) : Json → Ctx
  | .obj kvs => kvs.foldl addEntry c
  | _ => c

/-- Is the string a reference to the normative context (Core 2.1: the URL
"https://www.w3.org/ns/activitystreams", or the alternative "http://www.w3.org/ns/activitystreams")? -/
def isNormativeRef (s : String) : Bool := s == nsHttps || s == nsHttp

/-- The items of a `@context` value ("This can be done using a string, object, or array"). -/
def ctxItems : Json → List Json
  | .arr xs => xs
  | .null => []
  | j => [j]

/-- The context in force for a document. Core 2.1: when the document "does not contain a @context
property whose value includes a reference to the normative Activity Streams 2.0 JSON-LD @context
definition, the implementation MUST assume that the normative @context definition still applies":
the processing therefore starts from the normative context; a reference to it re-applies it; other
remote contexts are looked up with `remote`; local objects are added in order. -/
def activeContext (remote : String → Option Ctx) (doc : Json) : Ctx :=
  let items := match doc.get? "@context" with | some v => ctxItems v | none => []
  items.foldl (fun c it =>
    match it with
    | .str u => if isNormativeRef u then c.merge normative
      else match remote u with | some r => c.merge r | none => c
    | .obj _ => addLocal c it
    | _ => c) normative

/-- No remote context besides the normative one can be loaded. -/
def noRemote : String → Option Ctx := fun _ => none

/-- JSON-LD 1.0 Syntax 8.7: a `@context` value is `null`, a string, an object, or an array of
these. -/
def ctxValueOk : Json → Bool
  | .null | .str _ | .obj _ => true
  | .arr xs => xs.all (fun x => match x with | .null | .str _ | .obj _ => true | _ => false)
  | _ => false

/-- Core 2.1 "SHOULD include a @context property with a value that includes a reference to the
normative Activity Streams 2.0 JSON-LD @context definition". -/
def includesNormative (doc : Json) : Bool :=
  match doc.get? "@context" with
  | some v => (ctxItems v).any (fun it => match it with | .str u => isNormativeRef u | _ => false)
  | none => false

/-- Core 2.1 "Implementations MAY augment the provided @context with additional @context
definitions but MUST NOT override or change the normative context": a local context object
redefines a term of the normative context with a different definition. `@vocab` and
`@language` are not counted (see the coverage file, Observation on Example 2); the flag
`strictVocab` counts a change of `@vocab` too. -/
def overridesNormative (strictVocab : Bool) (doc : Json) : Bool :=
  let items := match doc.get? "@context" with | some v => ctxItems v | none => []
  items.any (fun it => match it with
    | .obj kvs => kvs.any (fun kv =>
        if kv.1 == "@vocab" then strictVocab && (match kv.2 with | .str s => s != "_:" | _ => true)
        else if kv.1 == "@language" || kv.1 == "@base" then false
        else match normative.lookup kv.1 with
          | some d => (addEntry { terms := [], vocab := none, lang := none } kv).lookup kv.1 != some d
          | none => false)
    | _ => false)

/-! ## From expanded IRIs to the vocabulary -/

/-- The vocabulary property named by an expanded IRI (`@id` and `@type` for `id` and `type`). -/
def termOfIri (iri : String) : Option Term :=
  if iri == "@id" then some .id
  else if iri == "@type" then some .type
  else match dropPrefix? asNs iri with
    | some ln => Term.ofName ln
    | none => none

/-- The vocabulary type named by an expanded IRI. -/
def clsOfIri (iri : String) : Option Cls :=
  match dropPrefix? asNs iri with
  | some ln => Cls.ofName ln
  | none => none

/-- How a JSON key is read in a context: the expanded IRI and the definition used (for
`@container` and `@type` coercion). Keys of a null-defined term are dropped. -/
def resolveKey (c : Ctx) (k : String) : Option (String × Option TermDef) :=
  match c.lookup k with
  | some d => if d.isNull then none else some (expandIri c true k, some d)
  | none => some (expandIri c true k, none)

end Owl2Verify.SemWeb.Full.ActivityStreams
