import Owl2Verify.SemWeb.Full.JsonLdExpand.Expansion
import Owl2Verify.SemWeb.Full.JsonLdExpand.Iri

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Grammar

  Part 4 of the JSON-LD 1.1 translation: JSON-LD 1.1 (Syntax) §9 "JSON-LD Grammar", every
  kind of object (§9.1-§9.15.1) and the keyword table (§9.16), as a decidable check on JSON
  values (`wfDocument`), and on JSON text (`wfDocumentText`, with the RFC 8259 parser of
  Part 7).

  The grammar is context-sensitive: "Whenever a keyword is discussed in this grammar, the
  statements also apply to an alias for that keyword", "terms valid in the active context",
  "a term defined in the active context expanding into an IRI".  The document does not define
  "the active context" of a position in a document other than through the algorithms, so the
  check follows the active context exactly as the Expansion Algorithm does (API §5.1.2): every
  map entered as an element goes through steps 3 and 7-11 (`mapContext`: reverting
  non-propagated contexts, property-scoped contexts, embedded `@context`, type-scoped
  contexts), entries of index, id and type maps use the "map context" of steps 13.8.3.1-3
  (`indexMapContext`), and nested properties are read in the context of the node that contains
  them (step 14.2.2).  Keys and strings are then interpreted through a `GrammarEnv`, the view
  of that active context (`GrammarEnv.ofContext`).

  Modelling choice: where the Context Processing algorithm fails, the active context of the
  position is undefined, and the document is treated as not well-formed.  The conditions the
  grammar states on context definitions themselves (§9.15, §9.15.1) are checked directly from
  the text, independently of the algorithm (see `propagate_in_term_definition` in the tests,
  where the two disagree).

  All checks are Bool-valued (decidable); the `Prop`-valued predicate is `WellFormedDocument`.
  Recursion uses fuel (nesting depth of the document); running out gives `false`.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand

/-- How keys and strings are interpreted in an active context (the context-dependent part of
Syntax §9), together with the delegated lexical checks. -/
structure GrammarEnv where
  /-- The IRI expansion of a key or string in the active context (null = `none`). -/
  expansion : String → Option String
  /-- The container mapping of a term (empty if none). -/
  containerOf : String → List String
  /-- The index mapping of a term (§9.10 property-based index maps). -/
  indexMappingOf : String → Option String
  /-- Whether the active context has a vocabulary mapping (§9.15.1). -/
  hasVocab : Bool
  /-- [RFC3987] IRI (absolute). -/
  isIRI : String → Bool
  /-- [RFC3987] IRI reference. -/
  isIRIReference : String → Bool
  /-- [BCP47] "lexical form" of a language tag. -/
  isBCP47 : String → Bool
  /-- Whether frame objects (§9.3) and value patterns (§9.6) are allowed. -/
  framing : Bool := false
  /-- The type mapping of a term (§9.10, §9.12 "strings which expand to node objects"). -/
  typeMappingOf : String → Option String := fun _ => none

namespace GrammarEnv

/-- Syntax §9: "the statements also apply to an alias for that keyword": the keyword a key
denotes, if any. -/
def keywordOf (g : GrammarEnv) (k : String) : Option String :=
  if isKeyword k then some k
  else match g.expansion k with
    | some e => if isKeyword e then some e else none
    | none => none

/-- The key denotes keyword `kw` (directly or through an alias). -/
def isKw (g : GrammarEnv) (k kw : String) : Bool := g.keywordOf k == some kw

/-- "keys that expand to an IRI" (a non-keyword expansion containing a colon, cf. API §5.1.2
step 13.3). -/
def expandsToIRI (g : GrammarEnv) (k : String) : Bool :=
  match g.expansion k with
  | some e => !isKeyword e && strHasChar e ':'
  | none => false

/-- "a term which expands to @none". -/
def expandsToNone (g : GrammarEnv) (k : String) : Bool := g.expansion k == some "@none"

/-- The map has an entry whose key denotes keyword `kw`. -/
def hasKw (g : GrammarEnv) (m : JObj) (kw : String) : Bool := m.any (fun e => g.isKw e.1 kw)

/-- The value of the first entry whose key denotes keyword `kw`. -/
def getKw (g : GrammarEnv) (m : JObj) (kw : String) : Option JValue :=
  match m.find? (fun e => g.isKw e.1 kw) with
  | some e => some e.2
  | none => none

end GrammarEnv

/-- API §1.4 "compact IRI": "has the form of prefix:suffix". -/
def isCompactIRIForm (s : String) : Bool := hasColonAfterFirst s

/-- "an IRI reference, or a compact IRI (including blank node identifiers)" (§9.2 @id). -/
def GrammarEnv.idLike (g : GrammarEnv) (s : String) : Bool :=
  g.isIRIReference s || isCompactIRIForm s || isBlankNodeId s

/-! ## §9.1 Terms -/

/-- §9.1 Terms: "A term MUST NOT equal any of the JSON-LD keywords, other than @type." and
"the term MUST NOT be an empty string ("")". -/
def isValidTerm (t : String) : Bool := t != "" && (!isKeyword t || t == "@type")

/-- [IANA-URI-SCHEMES], the registry of URI schemes (snapshot of
https://www.iana.org/assignments/uri-schemes/uri-schemes-1.csv, fetched 11 December 2026;
462 rows, scheme names lower-cased).  §9.1: "terms SHOULD NOT come from the list of URI
schemes as defined in [IANA-URI-SCHEMES]". -/
def ianaUriSchemes : List String :=
  ["aaa", "aaas", "about", "acap", "acct", "acd", "ace", "aceap", "acedp", "aceep", "acelp",
    "aceup", "acr", "adiumxtra", "adt", "aet", "afp", "afs", "agtp", "aim", "alter", "amss",
    "android", "appdata", "apt", "ar", "ari", "ark", "ars", "arv", "at", "attachment", "aw",
    "barion", "bb", "beshare", "bitcoin", "bitcoincash", "bl", "blob", "bluetooth", "bolo",
    "brid", "browserext", "cabal", "calculator", "callto", "canactid", "cap", "caip", "cast",
    "casts", "chrome", "chrome-extension", "cid", "cm", "coap", "coap+tcp", "coap+ws", "coaps",
    "coaps+tcp", "coaps+ws", "com-eventbrite-attendee", "content", "content-type", "creduent",
    "crid", "cstr", "cttps", "cvs", "dab", "dat", "data", "dav", "dhttp", "diaspora", "dict",
    "did", "dilithium3", "dis", "dlna-playcontainer", "dlna-playsingle", "dnp", "dns", "dntp",
    "doi", "donau", "dpp", "drm", "drop", "dtmi", "dtn", "dvb", "dvx", "dweb", "ed2k", "eid",
    "elsi", "embedded", "ens", "esim", "ethereum", "example", "ez", "facetime", "fax", "feed",
    "feedready", "fido", "file", "filesystem", "finger", "first-run-pen-experience", "fish",
    "fm", "ftp", "fuchsia-pkg", "gcx", "gdsi", "geo", "gg", "git", "gitoid", "gizmoproject",
    "go", "gopher", "graph", "grd", "gsos", "gtalk", "h323", "haie", "ham", "hcap", "hcp",
    "hs20", "http", "https", "hxxp", "hxxps", "hydrazone", "hyper", "i0", "iax", "ibi", "ibi-",
    "icap", "icon", "ilstring", "im", "imap", "info", "interaction", "iotdisco", "ipfs", "ipn",
    "ipns", "ipp", "ipps", "iqa", "irc", "irc6", "ircs", "iris", "iris.beep", "iris.lwz",
    "iris.xpc", "iris.xpcs", "isostore", "itms", "jabber", "jar", "jms", "keyparc", "lastfm",
    "lbry", "ldap", "ldaps", "leaptofrogans", "lid", "linkid", "locus", "lorawan", "lpa", "lvlt",
    "machineprovisioningprogressreporter", "magnet", "mailserver", "mailto", "maps", "market",
    "matrix", "maya", "mdoc", "mdoc-openid4vp", "message", "microsoft.windows.camera",
    "microsoft.windows.camera.multipicker", "microsoft.windows.camera.picker", "mid", "mms",
    "modem", "mongodb", "moz", "mqtt", "mqtts", "ms-access", "ms-appinstaller",
    "ms-browser-extension", "ms-calculator", "ms-clicktocommunicate", "ms-drive-to",
    "ms-enrollment", "ms-excel", "ms-eyecontrolspeech", "ms-gamebarservices", "ms-gamingoverlay",
    "ms-getoffice", "ms-help", "ms-infopath", "ms-inputapp", "ms-launchremotedesktop",
    "ms-lockscreencomponent-config", "ms-media-stream-id", "ms-meetnow",
    "ms-mixedrealitycapture", "ms-mobileplans", "ms-newsandinterests", "ms-officeapp",
    "ms-people", "ms-personacard", "ms-powerpoint", "ms-project", "ms-publisher", "ms-recall",
    "ms-remotedesktop", "ms-remotedesktop-launch", "ms-restoretabcompanion", "ms-screenclip",
    "ms-screensketch", "ms-search", "ms-search-repair", "ms-secondary-screen-controller",
    "ms-secondary-screen-setup", "ms-settings", "ms-settings-airplanemode",
    "ms-settings-bluetooth", "ms-settings-camera", "ms-settings-cellular",
    "ms-settings-cloudstorage", "ms-settings-connectabledevices",
    "ms-settings-displays-topology", "ms-settings-emailandaccounts", "ms-settings-language",
    "ms-settings-location", "ms-settings-lock", "ms-settings-nfctransactions",
    "ms-settings-notifications", "ms-settings-power", "ms-settings-privacy",
    "ms-settings-proximity", "ms-settings-screenrotation", "ms-settings-wifi",
    "ms-settings-workplace", "ms-spd", "ms-stickers", "ms-sttoverlay", "ms-transit-to",
    "ms-useractivityset", "ms-uup", "ms-virtualtouchpad", "ms-visio", "ms-walk-to",
    "ms-whiteboard", "ms-whiteboard-cmd", "ms-widgetboard", "ms-widgets", "ms-word", "msnim",
    "msrp", "msrps", "mss", "mt", "mtqp", "mtrust", "mumble", "mupdate", "musik", "mvn", "mvrp",
    "mvrps", "myceta", "news", "nfs", "ni", "nih", "nntp", "nostr", "notes", "npamp", "num",
    "ocf", "oid", "onenote", "onenote-cmd", "op", "opaquelocktoken", "openid", "openpgp4fpr",
    "opns", "ord", "ordmail", "otpauth", "p1", "pack", "palm", "paparazzi", "payment", "payto",
    "pbcp", "pkcs11", "pkg", "platform", "pop", "pres", "prospero", "proxy", "psyc", "pttp",
    "pwid", "qb", "query", "quic-transport", "redis", "rediss", "reload", "res", "resource",
    "rmi", "rsync", "rtmfp", "rtmp", "rtsp", "rtsps", "rtspu", "rttp", "sarif", "secondlife",
    "secret-token", "seki", "service", "session", "sftp", "sgn", "shc", "shelter", "shttp",
    "sieve", "simpleledger", "simplex", "sip", "sips", "skype", "smb", "smp", "sms", "smtp",
    "snews", "snmp", "sns", "soap.beep", "soap.beeps", "soldat", "spacify", "spiffe", "spotify",
    "ssb", "ssh", "sss", "starknet", "steam", "stun", "stuns", "submit", "svn", "swh", "swid",
    "swidpath", "tag", "taler", "tcxp", "teamspeak", "teapot", "teapots", "tel", "teliaeid",
    "telnet", "tftp", "things", "thismessage", "thzp", "tii", "tip", "tn3270", "tool", "tttps",
    "turn", "turns", "tv", "udp", "una", "unreal", "upn", "upt", "urn", "ust", "ut2004", "uuaid",
    "uuid-in-package", "v-event", "vemmi", "ventrilo", "ves", "videotex", "view-source", "vnc",
    "vscode", "vscode-insiders", "vsls", "vtx", "w3", "wais", "wasm", "wasm-js", "wcr", "web+ap",
    "web+interaction", "web3", "webcal", "wifi", "wpid", "ws", "wss", "wtai", "wyciwyg",
    "xcompute", "xcon", "xcon-userid", "xfire", "xftp", "xmlrpc.beep", "xmlrpc.beeps", "xmpp",
    "xrcp", "xri", "xrcp", "xudanu", "ymsgr", "z39.50", "z39.50r", "z39.50s", "ztdnaid"]

/-- §9.1 Terms, the SHOULD-level recommendations: "terms SHOULD NOT come from the list of URI
schemes as defined in [IANA-URI-SCHEMES]", "terms SHOULD NOT include a colon (:) and SHOULD
be restricted to the form of isegment-nz-nc as defined in [RFC3987]", and "a term SHOULD NOT
start with an @ character followed exclusively by one or more ALPHA characters".  (Scheme
names are case-insensitive, RFC 3986 §3.1.) -/
def isRecommendedTerm (t : String) : Bool :=
  isValidTerm t && !strHasChar t ':' && isIsegmentNzNc t.toList &&
  !(hasKeywordForm t && !isKeyword t) &&
  !ianaUriSchemes.contains (String.ofList (t.toList.map asciiLower))

/-! ## §9.16 Keywords (the table) -/

/-- §9.16 the object kinds in which keywords may be used as keys. -/
inductive Position where
  | nodeObject | valueObject | graphObject | listObject | setObject | nestedProperties
  | contextDefinition | expandedTermDefinition | indexMapKey | containerValue
  | typeValueInTermDef | simpleTermDefValue
  deriving Repr, BEq, DecidableEq

/-- §9.16 Keywords: for each keyword, the positions the table allows ("MAY be used as a key
in ..."; "MAY be used as the value of the @container key ..."). -/
def keywordPositions : List (String × List Position) :=
  [("@base", [.contextDefinition]),
   ("@container", [.expandedTermDefinition]),
   ("@context", [.nodeObject, .valueObject, .graphObject, .listObject, .setObject,
     .nestedProperties, .expandedTermDefinition]),
   ("@direction", [.valueObject, .contextDefinition]),
   ("@graph", [.nodeObject, .graphObject, .containerValue]),
   ("@id", [.nodeObject, .graphObject, .expandedTermDefinition, .containerValue]),
   ("@import", [.contextDefinition]),
   ("@included", [.nodeObject]),
   ("@index", [.nodeObject, .valueObject, .graphObject, .setObject, .listObject,
     .containerValue, .expandedTermDefinition]),
   ("@json", [.typeValueInTermDef, .valueObject]),
   ("@language", [.valueObject, .contextDefinition, .containerValue]),
   ("@list", [.listObject, .containerValue]),
   ("@nest", [.nodeObject, .simpleTermDefValue, .expandedTermDefinition]),
   ("@none", [.indexMapKey]),
   ("@prefix", [.expandedTermDefinition]),
   ("@propagate", [.contextDefinition]),
   ("@protected", [.contextDefinition, .expandedTermDefinition]),
   ("@reverse", [.nodeObject, .expandedTermDefinition]),
   ("@set", [.setObject, .containerValue]),
   ("@type", [.nodeObject, .valueObject, .expandedTermDefinition, .containerValue,
     .contextDefinition]),
   ("@value", [.valueObject]),
   ("@version", [.contextDefinition]),
   ("@vocab", [.contextDefinition, .typeValueInTermDef])]

/-- §9.16: keyword `kw` may appear at position `p`. -/
def keywordAllowedAt (kw : String) (p : Position) : Bool :=
  match keywordPositions.find? (fun e => e.1 == kw) with
  | some e => e.2.contains p
  | none => false

/-- §9.16 "The @context keyword MUST NOT be aliased": no key other than `@context` itself
expands to `@context`. -/
def GrammarEnv.contextNotAliased (g : GrammarEnv) (keys : List String) : Bool :=
  keys.all (fun k => k == "@context" || g.expansion k != some "@context")

/-- §9.15.1/§9.16 "@container": "either @list, @set, @language, @index, @id, @graph, @type, or
be null, or an array containing exactly any one of those keywords, or a combination of @set
and any of @index, @id, @graph, @type, @language in any order ... also be an array containing
@graph along with either @id or @index and also optionally including @set". -/
def containerValueOk (v : JValue) : Bool := v.isNull || (validContainer v).isSome

/-- §9.5, §9.15, §9.16 "@direction": "one of "ltr" or "rtl", or be null". -/
def directionOk (v : JValue) : Bool := v == .null || v == .str "ltr" || v == .str "rtl"

/-- A value is a string satisfying `p`. -/
def strSat (p : String → Bool) (v : JValue) : Bool :=
  match v with
  | .str s => p s
  | _ => false

/-- §9.3/§9.6 framing wildcards: "an empty map (wildcard), an array containing only an empty
map, an empty array (match none)". -/
def frameWildcard (v : JValue) : Bool :=
  v == .obj [] || v == .arr [.obj []] || v == .arr []

/-! ## §9.8 Language maps -/

/-- §9.8 Language Maps: "The keys of a language map MUST be strings representing [BCP47]
language tags, the keyword @none, or a term which expands to @none, and the values MUST be
any of the following types: null, string, or an array of zero or more of the strings". -/
def wfLanguageMap (g : GrammarEnv) (m : JObj) : Bool :=
  JObj.uniqueKeys m &&
  m.all (fun e =>
    (g.isBCP47 e.1 || e.1 == "@none" || g.expandsToNone e.1) &&
    (match e.2 with
      | .null | .str _ => true
      | .arr xs => xs.all (fun x => (x.getStr?).isSome)
      | _ => false))

/-! ## §9.15.1 Circular term definitions -/

/-- The terms of the context definition `m` that the definition of `t` refers to: the prefix
of `t` if `t` is a compact IRI whose prefix is defined in `m`; and, for the string value of
`t` (simple term definition) or the `@id`, `@reverse` and `@type` values of its expanded
definition, the value itself if it is defined in `m`, or its prefix if it is a compact IRI
whose prefix is defined in `m` (a value equal to `t` is the term itself, API §4.2.2 step 14).
These are exactly the entries API §4.2.2 steps 12.2, 13.4, 14.2.3 and 15.1 and API §5.2.2
steps 3 and 6.3 would define first. -/
def termRefs (m : JObj) (t : String) : List String :=
  let pfx : String → List String := fun s =>
    match splitPrefix? s with
    | some (p, sfx) =>
      if hasColonAfterFirst s && p != "_" && !strStartsWith sfx "//" && JObj.has m p then [p]
      else []
    | none => []
  let valRefs : String → List String := fun v =>
    if v == t || isKeyword v then [] else if JObj.has m v then [v] else pfx v
  let fromValue : List String := match JObj.get? m t with
    | some (.str v) => valRefs v
    | some (.obj d) =>
      ["@id", "@reverse", "@type"].foldl (fun acc k => match JObj.get? d k with
        | some (.str v) => acc ++ valRefs v
        | _ => acc) []
    | _ => []
  pfx t ++ fromValue

/-- Term `t` reaches `goal` through `termRefs` within `n` steps. -/
def termReaches (m : JObj) (goal : String) : Nat → String → Bool
  | 0, _ => false
  | n + 1, t => (termRefs m t).any (fun u => u == goal || termReaches m goal n u)

/-- §9.15.1: "Terms MUST NOT be used in a circular manner.  That is, the definition of a term
cannot depend on the definition of another term if that other term also depends on the first
term."  No term of `m` reaches itself. -/
def noCircularTerms (m : JObj) : Bool :=
  m.all (fun e => isKeyword e.1 || !termReaches m e.1 (m.length + 1) e.1)

/-! ## The grammar, following the active context -/

/-- The fixed inputs of the grammar check: the parameters of the algorithms (IRIs, language
tags, document loader), the base URL of the document (used when its contexts are processed),
whether the document is a frame (§9.3, §9.6), and the fuel handed to the algorithms that
compute active contexts. -/
structure GrammarParams where
  env : Env
  base : Option String := none
  framing : Bool := false
  algoFuel : Nat := 100

/-- The view of an active context used to read keys and strings. -/
def GrammarEnv.ofContext (fuel : Nat) (env : Env) (ac : ActiveContext) : GrammarEnv where
  expansion := fun s => match iriExpand fuel env ac s with
    | .ok r => r
    | .error _ => none
  containerOf := fun t => ((ac.termDef? t).bind (·.container)).getD []
  indexMappingOf := fun t => (ac.termDef? t).bind (·.index)
  hasVocab := ac.core.vocab.isSome
  isIRI := env.isIRI
  isIRIReference := env.isIRIReference
  isBCP47 := env.isWellFormedLanguageTag
  typeMappingOf := fun t => (ac.termDef? t).bind (·.typeMapping)

/-- The view of `ac` under the parameters `p`. -/
def GrammarParams.view (p : GrammarParams) (ac : ActiveContext) : GrammarEnv :=
  { GrammarEnv.ofContext p.algoFuel p.env ac with framing := p.framing }

/-- The kinds of map the grammar distinguishes (§9.2, §9.4, §9.5, §9.7). -/
inductive MapKind where
  | node | value | list | set | graph
  deriving Repr, BEq, DecidableEq

/-- Classify a map in the view `g`: value object (§9.5 "a map containing the @value key"),
list object, set object, graph object (§9.4 "contains an @graph entry ... and it consists of
no entries other than @graph, @index, @id and @context"), otherwise node object (§9.2). -/
def classifyMap (g : GrammarEnv) (m : JObj) : MapKind :=
  if g.hasKw m "@value" then .value
  else if g.hasKw m "@list" then .list
  else if g.hasKw m "@set" then .set
  else if g.hasKw m "@graph" &&
      m.all (fun e => g.isKw e.1 "@graph" || g.isKw e.1 "@index" || g.isKw e.1 "@id" ||
        g.isKw e.1 "@context") then .graph
  else .node

/-- The resolved IRI an id-map key or `@id` value denotes (API §5.1.2 steps 13.4.3.2 and
13.8.3.7.4: IRI expanding with document relative true and vocab false). -/
def GrammarParams.idOf (p : GrammarParams) (ac : ActiveContext) (s : String) : Option String :=
  match iriExpand p.algoFuel p.env ac s true false with
  | .ok r => r
  | .error _ => none

mutual

/-- A map reached as an element with active property `ap` from active context `ac` (`fromMap`:
reached as an entry of an index, id or type map): enter its active context (API §5.1.2
steps 3, 7-11), classify it, require its kind to be one of `allowed`, and check it. -/
def wfMapItem (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (ap : Option String)
    (fromMap : Bool) (allowed : List MapKind) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    match mapContext p.algoFuel p.env ac ap (propertyScopedContextOf ac ap) m p.base fromMap with
    | .error _ => false
    | .ok (ac9, ac', tsc) =>
      let g := p.view ac'
      let k := classifyMap g m
      allowed.contains k &&
      (match k with
       | .value => wfValueObject n p ac9 g m
       | .list => wfListOrSet n p ac9 ac' ap "@list" m
       | .set => wfListOrSet n p ac9 ac' ap "@set" m
       | .graph => wfGraphObject n p ac9 ac' m
       | .node => wfNodeObject n p ac9 ac' tsc false m)

/-- §9.2 Node Objects (with the §9.3 frame-object extension when framing).  `ac9`: the
context in which an embedded `@context` is processed; `ac`: the active context of the
entries; `tsc`: the type-scoped context (API §5.1.2 step 10), used for `@type` values; `top`:
the map is the top-most map of the document. -/
def wfNodeObject (fuel : Nat) (p : GrammarParams) (ac9 ac tsc : ActiveContext) (top : Bool)
    (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let g := p.view ac
    let gT := p.view tsc
    -- §9 "keys in objects MUST be unique"; §9.16 "The @context keyword MUST NOT be aliased"
    JObj.uniqueKeys m && g.contextNotAliased (JObj.keys m) &&
    -- "it is not the top-most map in the JSON-LD document consisting of no other entries
    -- than @graph and @context"
    !(top && m.all (fun e => g.isKw e.1 "@graph" || g.isKw e.1 "@context")) &&
    -- "it does not contain the @value, @list, or @set keywords"
    !(g.hasKw m "@value" || g.hasKw m "@list" || g.hasKw m "@set") &&
    -- "and it is not a graph object" (§9.4, for non-top-level maps)
    (top || classifyMap g m != .graph) &&
    wfNodeEntries n p ac9 ac tsc g gT m

/-- The entries of a node object (or of nested properties, §9.14, which "are treated as if
the properties and values were declared directly within the containing node object"). -/
def wfNodeEntries (fuel : Nat) (p : GrammarParams) (ac9 ac tsc : ActiveContext)
    (g gT : GrammarEnv) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    m.all (fun e =>
      let k := e.1
      let v := e.2
      match g.keywordOf k with
      -- "If the node object contains the @context key, its value MUST be null, an IRI
      -- reference, a context definition, or an array composed of any of these."
      | some "@context" => wfContextValue n p ac9 v
      -- "@id ... MUST be an IRI reference, or a compact IRI (including blank node
      -- identifiers)"; §9.3: "The values of @id and @type MAY additionally be an empty map
      -- (wildcard), an array containing only an empty map, an empty array (match none) an
      -- array of IRIs."
      | some "@id" => strSat g.idLike v ||
          (g.framing && (frameWildcard v || (v.isArray && v.asArray.all (strSat g.idLike))))
      -- "@graph ... MUST be a node object or an array of zero or more node objects"
      -- (§9.2/§9.4; §9.16 differs, see the coverage file, Observations O11)
      | some "@graph" => v.asArray.all (fun x => match x with
          | .obj mm => wfMapItem n p ac (some "@graph") false [.node] mm
          | _ => false)
      -- "@type ... MUST be either an IRI reference, a compact IRI (including blank node
      -- identifiers), a term defined in the active context expanding into an IRI, or an
      -- array of any of these."  (Terms are read in the type-scoped context, as API §5.1.2
      -- step 13.4.4.4 expands them.)
      | some "@type" =>
          let ok : JValue → Bool := strSat (fun s => g.idLike s || gT.expandsToIRI s)
          ok v || (v.isArray && v.asArray.all ok) ||
          (g.framing && (frameWildcard v || (match v with
            -- §9.3 default object: "a map that has a @default key"
            | .obj dm => g.hasKw dm "@default"
            | _ => false)))
      -- "@reverse ... MUST be a map containing entries representing reverse properties.
      -- Each value of such a reverse property MUST be an IRI reference, a compact IRI, a
      -- blank node identifier, a node object or an array containing a combination of these."
      -- (The map is read as an element with active property @reverse, API §5.1.2 step
      -- 13.4.13.2.)
      | some "@reverse" =>
        match v with
        | .obj rm =>
          JObj.uniqueKeys rm &&
          (match mapContext p.algoFuel p.env ac (some "@reverse") none rm p.base false with
           | .error _ => false
           | .ok (_, acR, _) =>
             rm.all (fun re => re.2.asArray.all (fun x => match x with
               | .str s => g.idLike s
               | .obj mm => wfMapItem n p acR (some re.1) false [.node] mm
               | _ => false)))
        | _ => false
      -- "@included ... MUST be an included block" (§9.13: "either a node object or an array
      -- of node objects")
      | some "@included" => v.asArray.all (fun x => match x with
          | .obj mm => wfMapItem n p ac none false [.node] mm
          | _ => false)
      -- "@index ... MUST be a string"
      | some "@index" => (v.getStr?).isSome
      -- "@nest ... MUST be a map or an array of map which MUST NOT include a value object"
      -- (§9.14; the nested map is read in the active context of the node, API §5.1.2 step
      -- 14.2.2)
      | some "@nest" => v.asArray.all (fun x => match x with
          | .obj mm => JObj.uniqueKeys mm && !g.hasKw mm "@value" &&
              g.contextNotAliased (JObj.keys mm) && wfNodeEntries n p ac9 ac tsc g gT mm
          | _ => false)
      -- §9.3: "A frame object MAY include an entry with the key @embed with any value from
      -- @always, @once, and @never."
      | some "@embed" => g.framing &&
          (v == .str "@always" || v == .str "@once" || v == .str "@never")
      -- §9.3: "the boolean valued keys @explicit, @omitDefault, or @requireAll"
      | some "@explicit" | some "@omitDefault" | some "@requireAll" =>
          g.framing && (match v with
            | .bool _ => true
            | _ => false)
      -- other keywords: "All keys which are not IRIs, compact IRIs, terms valid in the active
      -- context, or one of the following keywords ... MUST be ignored when processed"
      | some _ => true
      | none =>
        -- "Keys in a node object that are not keywords MAY expand to an IRI using the active
        -- context.  The values associated with keys that expand to an IRI MUST be one of ..."
        if g.expandsToIRI k then wfPropertyValue n p ac g k v else true)

/-- §9.2 property values: "string, number, true, false, null, node object, graph object, value
object, list object, set object, an array of zero or more of any of the possibilities above,
a language map, an index map, an included block an id map, or a type map"; §9.15.1 "If the
value [of @container] is @language, when the term is used outside of the @context, the
associated value MUST be a language map.  If the value is @index, when the term is used
outside of the @context, the associated value MUST be an index map."; §9.11, §9.12: id maps
and type maps for terms with those containers; §9.3: "A frame object MAY include a default
object as the value of any key which is not a keyword". -/
def wfPropertyValue (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (g : GrammarEnv)
    (key : String) (v : JValue) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let cs := g.containerOf key
    -- §9.3 default object as the value of a property of a frame object: "Values of @default
    -- MAY include the value @null, or an array containing only @null, in addition to other
    -- values allowed in the grammar for values of entry keys expanding to IRIs."
    let defaultObj : Option JValue := match v with
      | .obj dm => if g.framing && g.hasKw dm "@default" then g.getKw dm "@default" else none
      | _ => none
    match defaultObj with
    | some d =>
      d == .str "@null" || d == .arr [.str "@null"] || wfPropertyValue n p ac g key d
    | none =>
      -- (Read: the container mapping includes @language / @index; see Observations.)
      if cs.contains "@language" then
        match v with
        | .obj lm => wfLanguageMap g lm
        | _ => false
      else if cs.contains "@index" then
        match v with
        | .obj im => wfIndexMap n p ac g key im
        | _ => false
      else
        match v with
        -- §9.11 id maps (a map value of a term with an @id container)
        | .obj im => if cs.contains "@id" then wfIdMap n p ac g key im
          -- §9.12 type maps
          else if cs.contains "@type" then wfTypeMap n p ac g key im
          else wfPropertyItem n p ac key v
        | .arr xs => xs.all (fun x => wfPropertyItem n p ac key x)
        | _ => true

/-- One non-array property value: "string, number, true, false, null, node object, graph
object, value object, list object, set object" or an included block (which is a node object
or an array of node objects).  §9.3: "a property of a frame object MAY include a value
pattern" (a value object with the §9.6 extension, checked by `wfValueObject`). -/
def wfPropertyItem (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (key : String)
    (v : JValue) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    match v with
    | .obj m => wfMapItem n p ac (some key) false [.node, .graph, .value, .list, .set] m
    | .arr _ => false
    | _ => true

/-- §9.5 Value Objects (with the §9.6 value-pattern extension when framing).  `ac9`: the
context for an embedded `@context` (§9.16: "@context ... MAY be used as a key in ... value
objects"). -/
def wfValueObject (fuel : Nat) (p : GrammarParams) (ac9 : ActiveContext) (g : GrammarEnv)
    (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    -- §9.6: "The values of @value, @language, @direction and @type MAY additionally be an
    -- empty map (wildcard), an array containing only an empty map, an empty array (match
    -- none), an array of strings."
    let isPattern : JValue → Bool := fun v =>
      g.framing && (frameWildcard v || (v.isArray && v.asArray.all (fun x => (x.getStr?).isSome)))
    JObj.uniqueKeys m && g.contextNotAliased (JObj.keys m) &&
    -- "A value object MUST be a map containing the @value key."
    g.hasKw m "@value" &&
    -- "It MAY also contain an @type, an @language, an @direction, an @index, or an @context
    -- key ... A value object MUST NOT contain any other keys that expand to an IRI or keyword."
    m.all (fun e => match g.keywordOf e.1 with
      | some kw => ["@value", "@type", "@language", "@direction", "@index", "@context"].contains kw
      | none => !g.expandsToIRI e.1) &&
    -- "but MUST NOT contain both an @type and either @language or @direction keys at the
    -- same time"
    !(g.hasKw m "@type" && (g.hasKw m "@language" || g.hasKw m "@direction")) &&
    (let isJson := g.getKw m "@type" == some (.str "@json") ||
       (match g.getKw m "@type" with
        | some (.str t) => g.expansion t == some "@json"
        | _ => false)
     m.all (fun e => match g.keywordOf e.1 with
      -- "The value associated with the @value key MUST be either a string, a number, true,
      -- false or null.  If the value associated with the @type key is @json, the value MAY be
      -- either an array or an object."
      | some "@value" => e.2.isScalar || e.2.isNull || isJson || isPattern e.2
      -- "The value associated with the @type key MUST be a term, an IRI, a compact IRI, a
      -- string which can be turned into an IRI using the vocabulary mapping, @json, or null."
      | some "@type" => e.2.isNull || isPattern e.2 || strSat (fun s => s == "@json" ||
          isValidTerm s || g.isIRI s || isCompactIRIForm s || g.expandsToIRI s) e.2
      -- "The value associated with the @language key MUST have the lexical form described in
      -- [BCP47], or be null."
      | some "@language" => e.2.isNull || strSat g.isBCP47 e.2 || isPattern e.2
      -- "The value associated with the @direction key MUST be one of "ltr" or "rtl", or be
      -- null."
      | some "@direction" => directionOk e.2 || isPattern e.2
      -- "The value associated with the @index key MUST be a string."
      | some "@index" => (e.2.getStr?).isSome
      | some "@context" => wfContextValue n p ac9 e.2
      | _ => true))

/-- §9.4 Graph Objects. -/
def wfGraphObject (fuel : Nat) (p : GrammarParams) (ac9 ac : ActiveContext) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let g := p.view ac
    JObj.uniqueKeys m && g.contextNotAliased (JObj.keys m) &&
    -- "it contains an @graph entry ... and it consists of no entries other than @graph,
    -- @index, @id and @context"
    g.hasKw m "@graph" &&
    m.all (fun e => match g.keywordOf e.1 with
      -- "@context ... MUST be null, an IRI reference, a context definition, or an array"
      | some "@context" => wfContextValue n p ac9 e.2
      -- "@id ... MUST be an IRI reference, or a compact IRI (including blank node
      -- identifiers)"
      | some "@id" => strSat g.idLike e.2
      -- "@index": §9.16 "Its value MUST be a string."
      | some "@index" => (e.2.getStr?).isSome
      -- "The value of the @graph key MUST be a node object or an array of zero or more node
      -- objects."
      | some "@graph" => e.2.asArray.all (fun x => match x with
          | .obj mm => wfMapItem n p ac (some "@graph") false [.node] mm
          | _ => false)
      | _ => false)

/-- §9.7 Lists and Sets: "A list object MUST be a map that contains no keys that expand to an
IRI or keyword other than @list and @index" (same for set objects with @set; §9.16 adds
@context), and the values of @list/@set: "string, number, true, false, null, node object,
value object, or an array of zero or more of the above possibilities".  The items are
elements with the active property of the list (API §5.1.2 steps 13.4.11.2, 13.4.12). -/
def wfListOrSet (fuel : Nat) (p : GrammarParams) (ac9 ac : ActiveContext) (ap : Option String)
    (kw : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let g := p.view ac
    JObj.uniqueKeys m && g.contextNotAliased (JObj.keys m) &&
    m.all (fun e =>
      if g.isKw e.1 kw then
        e.2.asArray.all (fun x => match x with
          | .obj mm => wfMapItem n p ac ap false [.node, .value] mm
          | .arr _ => false
          | _ => true)
      else if g.isKw e.1 "@index" then (e.2.getStr?).isSome
      -- §9.16 "@context ... MAY be used as a key in ... list objects ... set objects"
      else if g.isKw e.1 "@context" then wfContextValue n p ac9 e.2
      else !(g.keywordOf e.1).isSome && !g.expandsToIRI e.1)

/-- §9.9 Index Maps (values "string, number, true, false, null, node object, value object,
list object, set object, an array of zero or more of the above"), §9.9 graph index maps
("@container set to an array containing both @graph and @index": node objects, represented as
a simple graph object or a named graph), and §9.10 property-based index maps ("with @index set
to a string. The values ... MUST be node objects or strings which expand to node objects").
Entries are read in the "map context" of API §5.1.2 step 13.8.3 with `key` as active property
and from map true. -/
def wfIndexMap (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (g : GrammarEnv)
    (key : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let cs := g.containerOf key
    JObj.uniqueKeys m &&
    m.all (fun e =>
      match indexMapContext p.algoFuel p.env ac cs e.1 with
      | .error _ => false
      | .ok mc =>
        e.2.asArray.all (fun x =>
          if (g.indexMappingOf key).isSome then
            match x with
            | .obj mm => wfMapItem n p mc (some key) true [.node] mm
            -- "strings which expand to node objects": Value Expansion (API §5.3.2 steps 1,
            -- 2) turns a string into a node reference only under a type mapping @id or @vocab
            | .str _ => g.typeMappingOf key == some "@id" || g.typeMappingOf key == some "@vocab"
            | _ => false
          else if cs.contains "@graph" then
            match x with
            | .obj mm => wfMapItem n p mc (some key) true [.node, .graph] mm
            | _ => false
          else
            match x with
            | .obj mm => wfMapItem n p mc (some key) true [.node, .value, .list, .set] mm
            | .arr _ => false
            | _ => true))

/-- §9.11 Id Maps: keys "MUST be IRIs (IRI references or compact IRIs (including blank node
identifiers)), the keyword @none, or a term which expands to @none, and the values MUST be
node objects"; "If the value contains a property expanding to @id, its value MUST be
equivalent to the referencing key" (both read as IRIs resolved against the document, API
§5.1.2 steps 13.4.3.2 and 13.8.3.7.4). -/
def wfIdMap (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (g : GrammarEnv)
    (key : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let cs := g.containerOf key
    JObj.uniqueKeys m &&
    m.all (fun e =>
      (g.idLike e.1 || e.1 == "@none" || g.expandsToNone e.1) &&
      (match indexMapContext p.algoFuel p.env ac cs e.1 with
       | .error _ => false
       | .ok mc =>
         e.2.asArray.all (fun x => match x with
           | .obj mm =>
             wfMapItem n p mc (some key) true [.node] mm &&
             (match g.getKw mm "@id" with
               | some (.str s) => p.idOf ac s == p.idOf ac e.1
               | some _ => false
               | none => true)
           | _ => false)))

/-- §9.12 Type Maps: keys "MUST be IRIs (IRI references or compact IRI (including blank node
identifiers)), terms, or the keyword @none, and the values MUST be node objects or strings
which expand to node objects". -/
def wfTypeMap (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (g : GrammarEnv)
    (key : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    let cs := g.containerOf key
    JObj.uniqueKeys m &&
    m.all (fun e =>
      (g.idLike e.1 || isValidTerm e.1 || e.1 == "@none") &&
      (match indexMapContext p.algoFuel p.env ac cs e.1 with
       | .error _ => false
       | .ok mc =>
         e.2.asArray.all (fun x => match x with
           | .obj mm => wfMapItem n p mc (some key) true [.node] mm
           | .str _ => g.typeMappingOf key == some "@id" || g.typeMappingOf key == some "@vocab"
           | _ => false)))

/-- §9.15/§9.16 "@context": "MUST be null, an IRI reference, a context definition, or an
array composed of any of these".  The items of an array are read one after the other: each
context definition is checked against the active context produced by the items before it
(API §4.1.2 step 5). -/
def wfContextValue (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (v : JValue) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 => wfContextItems n p ac v.asArray

/-- The items of a `@context` array, each checked in the active context produced by the
items before it. -/
def wfContextItems (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (xs : List JValue) :
    Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    match xs with
    | [] => true
    | x :: rest =>
      (match x with
       | .null => true
       | .str s => p.env.isIRIReference s
       | .obj m => wfContextDefinition n p ac m
       | _ => false) &&
      (match processContext p.algoFuel p.env ac x p.base [] false true true with
       | .ok a' => wfContextItems n p a' rest
       | .error _ => false)

/-- §9.15 Context Definitions, checked against the active context `ac` in which the
definition is processed. -/
def wfContextDefinition (fuel : Nat) (p : GrammarParams) (ac : ActiveContext) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    -- "the active context" of §9.15.1 ("does not have an @vocab mapping"): the vocabulary
    -- mapping in force for the term definitions of `m` (API §4.1.2 step 5.8 runs before step
    -- 5.13)
    let hasVocab : Bool := match JObj.get? m "@vocab" with
      | some .null => false
      | some _ => true
      | none => ac.core.vocab.isSome
    JObj.uniqueKeys m &&
    -- §9.15.1 "Terms MUST NOT be used in a circular manner."
    noCircularTerms m &&
    m.all (fun e =>
      let k := e.1
      let v := e.2
      -- §9.16 "Within local contexts and expanded term definitions, keyword aliases MAY NOT
      -- used": keys are compared literally.
      if k == "@base" then
        -- "its value MUST be an IRI reference, or null"
        v.isNull || strSat p.env.isIRIReference v
      else if k == "@direction" then directionOk v
      else if k == "@import" then
        -- "its value MUST be an IRI reference.  When used as a reference from an @import, the
        -- referenced context definition MUST NOT include an @import key, itself."
        strSat p.env.isIRIReference v &&
        (match v with
         | .str s =>
           match p.env.loadDocument (resolveOpt p.env s p.base) with
           | some rd =>
             match toInternal rd.document with
             | some (.obj d) =>
               match JObj.get? d "@context" with
               | some (.obj ic) => !JObj.has ic "@import"
               | _ => false
             | _ => false
           | none => false
         | _ => false)
      else if k == "@language" then v.isNull || strSat p.env.isWellFormedLanguageTag v
      else if k == "@propagate" || k == "@protected" then
        -- "its value MUST be true or false"
        match v with
        | .bool _ => true
        | _ => false
      else if k == "@type" then
        -- "its value MUST be a map with only the entry @container set to @set, and
        -- optionally an entry @protected"
        match v with
        | .obj tm =>
          JObj.get? tm "@container" == some (.str "@set") &&
          JObj.keysWithin tm ["@container", "@protected"] &&
          (match JObj.get? tm "@protected" with
            | some (.bool _) | none => true
            | _ => false)
        | _ => false
      else if k == "@version" then
        -- "its value MUST be a number with the value 1.1"
        match v with
        | .num x => x.isOnePointOne
        | _ => false
      else if k == "@vocab" then
        -- "an IRI reference, a compact IRI, a blank node identifier, a term, or null"
        v.isNull || (match v with
          | .str s => p.env.isIRIReference s || isCompactIRIForm s || isBlankNodeId s || isValidTerm s
          | _ => false)
      -- keys "MUST be either terms, compact IRIs, IRIs, or one of the keywords @base,
      -- @import, @language, @propagate, @protected, @type, @version, or @vocab" (and
      -- @direction, Observations O9)
      else if isKeyword k then false
      else if k == "" then false
      else
        -- "The value of keys that are not keywords MUST be either an IRI, a compact IRI, a
        -- term, a blank node identifier, a keyword, null, or an expanded term definition."
        match v with
        | .null => true
        -- §9.16 "The @context keyword MUST NOT be aliased."
        | .str s => s != "" && s != "@context" &&
            -- §9.15.1 (simple term definitions are expanded term definitions with only @id)
            wfTermIRIForm p ac m k s
        | .obj tm => wfExpandedTermDefinition n p ac hasVocab m k tm
        | _ => false)

/-- §9.15.1 Expanded term definition.  `ctx`: the context definition the term belongs to;
`hasVocab`: whether a vocabulary mapping is in force for it. -/
def wfExpandedTermDefinition (fuel : Nat) (p : GrammarParams) (ac : ActiveContext)
    (hasVocab : Bool) (ctx : JObj) (term : String) (m : JObj) : Bool :=
  match fuel with
  | 0 => false
  | n + 1 =>
    JObj.uniqueKeys m &&
    -- "MUST be a map composed of zero or more keys from @id, @reverse, @type, @language,
    -- @container, @context, @prefix, @propagate, or @protected.  An expanded term definition
    -- SHOULD NOT contain any other keys."  (Read: @index, @nest and @direction, for which
    -- the section states value constraints, are allowed; see Observations O8 and
    -- `expandedTermDefinitionKeysListed` for the literal list.)
    JObj.keysWithin m ["@id", "@reverse", "@type", "@language", "@container", "@context",
      "@prefix", "@propagate", "@protected", "@index", "@nest", "@direction"] &&
    -- "When the associated term is @type, the expanded term definition MUST NOT contain keys
    -- other than @container and @protected.  The value of @container is limited to the
    -- single value @set."
    (term != "@type" || (JObj.keysWithin m ["@container", "@protected"] &&
      (match JObj.get? m "@container" with
        | some c => c == .str "@set"
        | none => true))) &&
    -- "If the term being defined is not an IRI or a compact IRI and the active context does
    -- not have an @vocab mapping, the expanded term definition MUST include the @id key."
    -- (Read: an @reverse entry, which "MUST NOT have @id", provides the IRI instead; see
    -- Observations.)
    (p.env.isIRI term || isCompactIRIForm term || hasVocab || JObj.has m "@id" ||
      JObj.has m "@reverse" || term == "@type") &&
    -- "Term definitions with keys which are of the form of an IRI or a compact IRI MUST NOT
    -- expand to an IRI other than the expansion of the key itself."
    (match JObj.get? m "@id" with
      | some (.str s) => wfTermIRIForm p ac ctx term s
      | _ => true) &&
    -- "If an expanded term definition has an @reverse entry, it MUST NOT have @id or @nest
    -- entries at the same time, its value MUST be an IRI, a blank node identifier, a compact
    -- IRI, or a term.  If an @container entry exists, its value MUST be null, @set, or
    -- @index."
    (match JObj.get? m "@reverse" with
      | some r =>
        !JObj.has m "@id" && !JObj.has m "@nest" &&
        strSat (fun s => s != "" && !isKeyword s) r &&
        (match JObj.get? m "@container" with
          | some c => c == .null || c == .str "@set" || c == .str "@index"
          | none => true)
      | none => true) &&
    m.all (fun e =>
      let v := e.2
      match e.1 with
      -- "@id ... MUST be null, an IRI, a blank node identifier, a compact IRI, a term, or a
      -- keyword"; §9.16 "The @context keyword MUST NOT be aliased."
      | "@id" => v.isNull || strSat (fun s => s != "" && s != "@context") v
      | "@reverse" => true
      -- "@type ... MUST be an IRI, a compact IRI, a term, null, or one of the keywords @id,
      -- @json, @none, or @vocab"
      | "@type" => v.isNull || strSat (fun s => s != "" && (!isKeyword s ||
          s == "@id" || s == "@json" || s == "@none" || s == "@vocab")) v
      -- "@language ... MUST have the lexical form described in [BCP47] or be null"
      | "@language" => v.isNull || strSat p.env.isWellFormedLanguageTag v
      -- "@index ... MUST be an IRI, a compact IRI, or a term"
      | "@index" => strSat (fun s => s != "" && !isKeyword s) v
      | "@container" => containerValueOk v
      -- "If an expanded term definition has an @context entry, it MUST be a valid context
      -- definition."
      | "@context" => wfContextValue n p ac v
      -- "@nest ... MUST be either @nest, or a term which expands to @nest"
      | "@nest" => strSat (fun s => s == "@nest" ||
          (match iriExpand p.algoFuel p.env ac s with
           | .ok r => r == some "@nest"
           | .error _ => false)) v
      -- "@prefix", "@propagate", "@protected": "MUST be true or false"
      | "@prefix" | "@propagate" | "@protected" =>
        match v with
        | .bool _ => true
        | _ => false
      | "@direction" => directionOk v
      | _ => false)

/-- §9.15.1 "Term definitions with keys which are of the form of an IRI or a compact IRI MUST
NOT expand to an IRI other than the expansion of the key itself": for a key of IRI or compact
IRI form mapped to `idValue`, both are expanded in the active context `ac` extended by the
context definition `ctx` without the entry for the key (so that the key is read as an IRI or
compact IRI, not as the term being defined). -/
def wfTermIRIForm (p : GrammarParams) (ac : ActiveContext) (ctx : JObj) (term idValue : String) :
    Bool :=
  if !(p.env.isIRI term || isCompactIRIForm term) || idValue == term then true
  else
    match processContext p.algoFuel p.env ac (.obj (JObj.erase ctx term)) p.base [] true true true with
    | .ok a =>
      match iriExpand p.algoFuel p.env a idValue, iriExpand p.algoFuel p.env a term with
      | .ok x, .ok y => x == y
      | _, _ => false
    | .error _ => false

end

/-- The literal key list of Syntax §9.15.1 ("composed of zero or more keys from @id, @reverse,
@type, @language, @container, @context, @prefix, @propagate, or @protected"). -/
def expandedTermDefinitionKeysListed : List String :=
  ["@id", "@reverse", "@type", "@language", "@container", "@context", "@prefix", "@propagate",
   "@protected"]

/-- Syntax §9: "A JSON-LD document MUST be a single node object, a map consisting of only the
entries @context and/or @graph, or an array of zero or more node objects."  `ac0` is the
initial active context (API §9.1 `expand()` steps 5-7; for a plain document, the empty context
with the document's base). -/
def wfDocumentIn (fuel : Nat) (p : GrammarParams) (ac0 : ActiveContext) (doc : JValue) : Bool :=
  match doc with
  | .obj m =>
    match mapContext p.algoFuel p.env ac0 none none m p.base false with
    | .error _ => false
    | .ok (ac9, ac, tsc) =>
      let g := p.view ac
      if m.all (fun e => g.isKw e.1 "@graph" || g.isKw e.1 "@context") then
        -- "if a map contains no keys other than @graph and @context, and the map is the root
        -- of the JSON-LD document, the map is not treated as a node object"
        JObj.uniqueKeys m && g.contextNotAliased (JObj.keys m) && m.all (fun e =>
          if g.isKw e.1 "@context" then wfContextValue fuel p ac9 e.2
          -- §9 states no constraint on this @graph value; we require node objects or graph
          -- objects (Syntax Example 150 uses graph objects here; Observations O11).
          else e.2.asArray.all (fun x => match x with
            | .obj mm => wfMapItem fuel p ac (some "@graph") false [.node, .graph] mm
            | _ => false))
      else wfNodeObject fuel p ac9 ac tsc true m
  | .arr xs => xs.all (fun x => match x with
      | .obj mm => wfMapItem fuel p ac0 none false [.node] mm
      | _ => false)
  | _ => false

/-- The grammar check for a document at base `p.base` with an empty initial context. -/
def wfDocument (fuel : Nat) (p : GrammarParams) (doc : JValue) : Bool :=
  wfDocumentIn fuel p (ActiveContext.initial p.base) doc

/-- The well-formedness predicate as a `Prop`. -/
def WellFormedDocument (fuel : Nat) (p : GrammarParams) (doc : JValue) : Prop :=
  wfDocument fuel p doc = true

/-- Syntax §9: "A JSON-LD document MUST be valid JSON text as described in [RFC8259]" and
satisfy the grammar. -/
def wfDocumentText (fuel : Nat) (p : GrammarParams) (text : String) : Bool :=
  match parseJsonText text with
  | some doc => wfDocument fuel p doc
  | none => false

end Owl2Verify.SemWeb.Full.JsonLdExpand
