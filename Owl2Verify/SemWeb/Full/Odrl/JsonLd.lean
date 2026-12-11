import Owl2Verify.SemWeb.Full.Odrl.Core
import Owl2Verify.SemWeb.Full.Odrl.OntologyData
import Owl2Verify.SemWeb.Full.Odrl.Vocab

/-!
# ODRL JSON-LD context (VOC 5.2)

The JSON-LD context <http://www.w3.org/ns/odrl.jsonld> as data (generated from the saved file
`odrl.jsonld`), the expansion of terms through it, and its comparison with the published
ontology and the vocabulary document.  JSON values are defined locally (`Json`); JSON-LD
processing in general is not implemented: only the term-definition lookup that the context
defines (keyword aliases, prefix expansion, type coercion declarations).
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-- A local JSON value (RFC 8259 data model; numbers kept as their text). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (text : String)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

/-- One term definition of the context: `term : iri` or the expanded form
`term : { "@type": type, "@id": iri }` (`type = none` when absent). -/
structure TermDef where
  term : String
  iri : String
  type : Option String := none
  deriving DecidableEq, Repr

/-- The namespace prefixes of the context (strings mapped to IRIs). -/
def odrlPrefixes : List (String × String) :=
[  ("odrl", "http://www.w3.org/ns/odrl/2/"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
  ("owl", "http://www.w3.org/2002/07/owl#"),
  ("skos", "http://www.w3.org/2004/02/skos/core#"),
  ("dct", "http://purl.org/dc/terms/"),
  ("xsd", "http://www.w3.org/2001/XMLSchema#"),
  ("vcard", "http://www.w3.org/2006/vcard/ns#"),
  ("foaf", "http://xmlns.com/foaf/0.1/"),
  ("schema", "http://schema.org/"),
  ("cc", "http://creativecommons.org/ns#")
]

/-- The term definitions of the context, in file order (`uid` and `type` are aliases of the
keywords `@id` and `@type`). -/
def odrlContext : List TermDef :=
[  { term := "uid", iri := "@id" },
  { term := "type", iri := "@type" },
  { term := "Policy", iri := "odrl:Policy" },
  { term := "Rule", iri := "odrl:Rule" },
  { term := "profile", iri := "odrl:profile", type := some "@id" },
  { term := "inheritFrom", iri := "odrl:inheritFrom", type := some "@id" },
  { term := "ConflictTerm", iri := "odrl:ConflictTerm" },
  { term := "conflict", iri := "odrl:conflict", type := some "@vocab" },
  { term := "perm", iri := "odrl:perm" },
  { term := "prohibit", iri := "odrl:prohibit" },
  { term := "invalid", iri := "odrl:invalid" },
  { term := "Agreement", iri := "odrl:Agreement" },
  { term := "Assertion", iri := "odrl:Assertion" },
  { term := "Offer", iri := "odrl:Offer" },
  { term := "Privacy", iri := "odrl:Privacy" },
  { term := "Request", iri := "odrl:Request" },
  { term := "Set", iri := "odrl:Set" },
  { term := "Ticket", iri := "odrl:Ticket" },
  { term := "Asset", iri := "odrl:Asset" },
  { term := "AssetCollection", iri := "odrl:AssetCollection" },
  { term := "relation", iri := "odrl:relation", type := some "@id" },
  { term := "hasPolicy", iri := "odrl:hasPolicy", type := some "@id" },
  { term := "target", iri := "odrl:target", type := some "@id" },
  { term := "output", iri := "odrl:output", type := some "@id" },
  { term := "partOf", iri := "odrl:partOf", type := some "@id" },
  { term := "source", iri := "odrl:source", type := some "@id" },
  { term := "Party", iri := "odrl:Party" },
  { term := "PartyCollection", iri := "odrl:PartyCollection" },
  { term := "function", iri := "odrl:function", type := some "@vocab" },
  { term := "PartyScope", iri := "odrl:PartyScope" },
  { term := "assignee", iri := "odrl:assignee", type := some "@id" },
  { term := "assigner", iri := "odrl:assigner", type := some "@id" },
  { term := "assigneeOf", iri := "odrl:assigneeOf", type := some "@id" },
  { term := "assignerOf", iri := "odrl:assignerOf", type := some "@id" },
  { term := "attributedParty", iri := "odrl:attributedParty", type := some "@id" },
  { term := "attributingParty", iri := "odrl:attributingParty", type := some "@id" },
  { term := "compensatedParty", iri := "odrl:compensatedParty", type := some "@id" },
  { term := "compensatingParty", iri := "odrl:compensatingParty", type := some "@id" },
  { term := "consentingParty", iri := "odrl:consentingParty", type := some "@id" },
  { term := "consentedParty", iri := "odrl:consentedParty", type := some "@id" },
  { term := "informedParty", iri := "odrl:informedParty", type := some "@id" },
  { term := "informingParty", iri := "odrl:informingParty", type := some "@id" },
  { term := "trackingParty", iri := "odrl:trackingParty", type := some "@id" },
  { term := "trackedParty", iri := "odrl:trackedParty", type := some "@id" },
  { term := "contractingParty", iri := "odrl:contractingParty", type := some "@id" },
  { term := "contractedParty", iri := "odrl:contractedParty", type := some "@id" },
  { term := "Action", iri := "odrl:Action" },
  { term := "action", iri := "odrl:action", type := some "@vocab" },
  { term := "includedIn", iri := "odrl:includedIn", type := some "@id" },
  { term := "implies", iri := "odrl:implies", type := some "@id" },
  { term := "Permission", iri := "odrl:Permission" },
  { term := "permission", iri := "odrl:permission", type := some "@id" },
  { term := "Prohibition", iri := "odrl:Prohibition" },
  { term := "prohibition", iri := "odrl:prohibition", type := some "@id" },
  { term := "obligation", iri := "odrl:obligation", type := some "@id" },
  { term := "use", iri := "odrl:use" },
  { term := "grantUse", iri := "odrl:grantUse" },
  { term := "aggregate", iri := "odrl:aggregate" },
  { term := "annotate", iri := "odrl:annotate" },
  { term := "anonymize", iri := "odrl:anonymize" },
  { term := "archive", iri := "odrl:archive" },
  { term := "concurrentUse", iri := "odrl:concurrentUse" },
  { term := "derive", iri := "odrl:derive" },
  { term := "digitize", iri := "odrl:digitize" },
  { term := "display", iri := "odrl:display" },
  { term := "distribute", iri := "odrl:distribute" },
  { term := "execute", iri := "odrl:execute" },
  { term := "extract", iri := "odrl:extract" },
  { term := "give", iri := "odrl:give" },
  { term := "index", iri := "odrl:index" },
  { term := "install", iri := "odrl:install" },
  { term := "modify", iri := "odrl:modify" },
  { term := "move", iri := "odrl:move" },
  { term := "play", iri := "odrl:play" },
  { term := "present", iri := "odrl:present" },
  { term := "print", iri := "odrl:print" },
  { term := "read", iri := "odrl:read" },
  { term := "reproduce", iri := "odrl:reproduce" },
  { term := "sell", iri := "odrl:sell" },
  { term := "stream", iri := "odrl:stream" },
  { term := "textToSpeech", iri := "odrl:textToSpeech" },
  { term := "transfer", iri := "odrl:transfer" },
  { term := "transform", iri := "odrl:transform" },
  { term := "translate", iri := "odrl:translate" },
  { term := "Duty", iri := "odrl:Duty" },
  { term := "duty", iri := "odrl:duty", type := some "@id" },
  { term := "consequence", iri := "odrl:consequence", type := some "@id" },
  { term := "remedy", iri := "odrl:remedy", type := some "@id" },
  { term := "acceptTracking", iri := "odrl:acceptTracking" },
  { term := "attribute", iri := "odrl:attribute" },
  { term := "compensate", iri := "odrl:compensate" },
  { term := "delete", iri := "odrl:delete" },
  { term := "ensureExclusivity", iri := "odrl:ensureExclusivity" },
  { term := "include", iri := "odrl:include" },
  { term := "inform", iri := "odrl:inform" },
  { term := "nextPolicy", iri := "odrl:nextPolicy" },
  { term := "obtainConsent", iri := "odrl:obtainConsent" },
  { term := "reviewPolicy", iri := "odrl:reviewPolicy" },
  { term := "uninstall", iri := "odrl:uninstall" },
  { term := "watermark", iri := "odrl:watermark" },
  { term := "Constraint", iri := "odrl:Constraint" },
  { term := "LogicalConstraint", iri := "odrl:LogicalConstraint" },
  { term := "constraint", iri := "odrl:constraint", type := some "@id" },
  { term := "refinement", iri := "odrl:refinement", type := some "@id" },
  { term := "Operator", iri := "odrl:Operator" },
  { term := "operator", iri := "odrl:operator", type := some "@vocab" },
  { term := "RightOperand", iri := "odrl:RightOperand" },
  { term := "rightOperand", iri := "odrl:rightOperand" },
  { term := "rightOperandReference", iri := "odrl:rightOperandReference", type := some "xsd:anyURI" },
  { term := "LeftOperand", iri := "odrl:LeftOperand" },
  { term := "leftOperand", iri := "odrl:leftOperand", type := some "@vocab" },
  { term := "unit", iri := "odrl:unit" },
  { term := "dataType", iri := "odrl:datatype", type := some "xsd:anyType" },
  { term := "status", iri := "odrl:status" },
  { term := "absolutePosition", iri := "odrl:absolutePosition" },
  { term := "absoluteSpatialPosition", iri := "odrl:absoluteSpatialPosition" },
  { term := "absoluteTemporalPosition", iri := "odrl:absoluteTemporalPosition" },
  { term := "absoluteSize", iri := "odrl:absoluteSize" },
  { term := "count", iri := "odrl:count" },
  { term := "dateTime", iri := "odrl:dateTime" },
  { term := "delayPeriod", iri := "odrl:delayPeriod" },
  { term := "deliveryChannel", iri := "odrl:deliveryChannel" },
  { term := "elapsedTime", iri := "odrl:elapsedTime" },
  { term := "event", iri := "odrl:event" },
  { term := "fileFormat", iri := "odrl:fileFormat" },
  { term := "industry", iri := "odrl:industry:" },
  { term := "language", iri := "odrl:language" },
  { term := "media", iri := "odrl:media" },
  { term := "meteredTime", iri := "odrl:meteredTime" },
  { term := "payAmount", iri := "odrl:payAmount" },
  { term := "percentage", iri := "odrl:percentage" },
  { term := "product", iri := "odrl:product" },
  { term := "purpose", iri := "odrl:purpose" },
  { term := "recipient", iri := "odrl:recipient" },
  { term := "relativePosition", iri := "odrl:relativePosition" },
  { term := "relativeSpatialPosition", iri := "odrl:relativeSpatialPosition" },
  { term := "relativeTemporalPosition", iri := "odrl:relativeTemporalPosition" },
  { term := "relativeSize", iri := "odrl:relativeSize" },
  { term := "resolution", iri := "odrl:resolution" },
  { term := "spatial", iri := "odrl:spatial" },
  { term := "spatialCoordinates", iri := "odrl:spatialCoordinates" },
  { term := "systemDevice", iri := "odrl:systemDevice" },
  { term := "timeInterval", iri := "odrl:timeInterval" },
  { term := "unitOfCount", iri := "odrl:unitOfCount" },
  { term := "version", iri := "odrl:version" },
  { term := "virtualLocation", iri := "odrl:virtualLocation" },
  { term := "eq", iri := "odrl:eq" },
  { term := "gt", iri := "odrl:gt" },
  { term := "gteq", iri := "odrl:gteq" },
  { term := "lt", iri := "odrl:lt" },
  { term := "lteq", iri := "odrl:lteq" },
  { term := "neq", iri := "odrl:neq" },
  { term := "isA", iri := "odrl:isA" },
  { term := "hasPart", iri := "odrl:hasPart" },
  { term := "isPartOf", iri := "odrl:isPartOf" },
  { term := "isAllOf", iri := "odrl:isAllOf" },
  { term := "isAnyOf", iri := "odrl:isAnyOf" },
  { term := "isNoneOf", iri := "odrl:isNoneOf" },
  { term := "or", iri := "odrl:or" },
  { term := "xone", iri := "odrl:xone" },
  { term := "and", iri := "odrl:and" },
  { term := "andSequence", iri := "odrl:andSequence" },
  { term := "policyUsage", iri := "odrl:policyUsage" }
]

/-- VOC 2.1 "The ODRL Vocabulary references the following Namespaces": the prefix table of the
vocabulary document, as printed (note `dcterms`, and `cc` with `https`). -/
def vocNamespaces : List (String × String) :=
[  ("odrl", "http://www.w3.org/ns/odrl/2/"),
  ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
  ("owl", "http://www.w3.org/2002/07/owl#"),
  ("xsd", "http://www.w3.org/2001/XMLSchema#"),
  ("skos", "http://www.w3.org/2004/02/skos/core#"),
  ("dcterms", "http://purl.org/dc/terms/"),
  ("vcard", "http://www.w3.org/2006/vcard/ns#"),
  ("foaf", "http://xmlns.com/foaf/0.1/"),
  ("schema", "http://schema.org/"),
  ("cc", "https://creativecommons.org/ns#")
]

/-- Entries of the VOC 2.1 namespace table that are not a prefix declaration of the context. -/
def namespaceTableVsContext : List (String × String) :=
  vocNamespaces.filter (fun p => !odrlPrefixes.contains p)

/-- VOC 2.1 against the JSON-LD context: the table calls the Dublin Core prefix `dcterms` (the
context, like the ontology, uses `dct` for the same IRI), and gives the Creative Commons
namespace as `https://creativecommons.org/ns#`, whereas the context, the ontology and the
document's own Identifier lines (for example VOC 4.4.7 "Identifier: http://creativecommons.org/ns#Attribution")
use `http://creativecommons.org/ns#` (see Observations). -/
theorem namespace_table_vs_context :
    namespaceTableVsContext
      = [("dcterms", "http://purl.org/dc/terms/"), ("cc", "https://creativecommons.org/ns#")]
    ∧ odrlPrefixes.contains ("dct", "http://purl.org/dc/terms/") = true
    ∧ odrlPrefixes.contains ("cc", "http://creativecommons.org/ns#") = true := by
  decide +kernel

/-- Look a term up in the context. -/
def contextLookup (t : String) : Option TermDef := odrlContext.find? (fun d => d.term == t)

/-- JSON-LD term expansion through the context: the IRI a term maps to (the keyword aliases
`uid`, `type` map to `@id`, `@type`; a term with a prefix `p:x` expands to the prefix IRI
followed by `x` and is returned in compact form when the prefix is declared). -/
def expandTerm (t : String) : Option String :=
  match contextLookup t with
  | some d => some d.iri
  | none => if odrlPrefixes.any (fun p => t.startsWith (p.1 ++ ":")) then some t else none

/-- The local name of a prefixed `odrl:` IRI, as a list of characters: everything after the
prefix `odrl:` (so `odrl:industry:` has local part `industry:`).  Defined over `String.toList`
so that the kernel can evaluate it. -/
def odrlLocal (i : String) : Option (List Char) :=
  match i.toList with
  | 'o' :: 'd' :: 'r' :: 'l' :: ':' :: rest => some rest
  | _ => none

/-- Terms of the context mapping to the ODRL namespace, with their target. -/
def contextOdrlTargets : List (String × String) :=
  (odrlContext.filter (fun d => d.iri.startsWith "odrl:")).map (fun d => (d.term, d.iri))

/-- Context targets that are not an entry of the published ontology. -/
def contextTargetsNotInOntology : List (String × String) :=
  contextOdrlTargets.filter (fun p => (ontEntry? p.2).isNone)

/-- Context terms whose name differs from the local name of their target (apart from keyword
aliases). -/
def contextNameMismatches : List (String × String) :=
  contextOdrlTargets.filter (fun p => odrlLocal p.2 != some p.1.toList)

/-- Context targets mapped by two different terms. -/
def contextDuplicateTargets : List String :=
  (contextOdrlTargets.map (·.2)).filter (fun i => (contextOdrlTargets.filter (·.2 == i)).length > 1)

/-- Non-deprecated terms of the ontology in the ODRL namespace (not the header and the core
profile individual) that no context term maps to. -/
def ontologyTermsWithoutContext : List String :=
  (ontologyEntries.filter (fun e => e.name.startsWith "odrl:" && e.name != "odrl:" && !e.deprecated
      && e.name != "odrl:core")).map (·.name)
    |>.filter (fun n => !(contextOdrlTargets.map (·.2)).contains n)

/-- Context terms that coerce their value to `@id` or `@vocab` although the ontology does not
declare the property an object property. -/
def contextCoercionVsOntology : List String :=
  (odrlContext.filter (fun d => (d.type == some "@id" || d.type == some "@vocab")
      && !((ontEntry? d.iri).any (fun e => e.types.contains "owl:ObjectProperty")))).map (·.term)

/-- Object properties of the ontology (non-deprecated, ODRL namespace) with no `@id`/`@vocab`
coercion in the context. -/
def objectPropertiesWithoutCoercion : List String :=
  (ontologyEntries.filter (fun e => e.types.contains "owl:ObjectProperty" && !e.deprecated
      && e.name.startsWith "odrl:")).map (·.name)
    |>.filter (fun n => !(odrlContext.any (fun d => d.iri == n && (d.type == some "@id" || d.type == some "@vocab"))))

/-! ## Results of the comparison of the context with the ontology -/

/-- The context has 163 term definitions. -/
theorem context_size : odrlContext.length = 163 := by decide +kernel

/-- Two context terms point to an IRI that the ontology does not define:
`dataType` maps to `odrl:datatype` (the ontology property is `odrl:dataType`, capital T) and
`industry` maps to `odrl:industry:` (a trailing colon; the ontology term is `odrl:industry`).
Both are visible in the published context file (see Observations). -/
theorem context_targets_not_in_ontology :
    contextTargetsNotInOntology = [("dataType", "odrl:datatype"), ("industry", "odrl:industry:")] := by
  decide +kernel

/-- The same two terms are the only context terms whose name differs from the local name of
their target. -/
theorem context_name_mismatches :
    contextNameMismatches = [("dataType", "odrl:datatype"), ("industry", "odrl:industry:")] := by
  decide +kernel

/-- No two context terms have the same target. -/
theorem context_no_duplicate_targets : contextDuplicateTargets = [] := by decide +kernel

/-- Ontology terms that the context does not define: `uid` is covered by `@id`, and the others
(`failure`, `dataType`, `operand`, `industry`, `synchronize`) have no context entry (for
`dataType` and `industry`, the context entry points elsewhere, see above). -/
theorem ontology_terms_without_context :
    ontologyTermsWithoutContext
      = ["odrl:uid", "odrl:failure", "odrl:dataType", "odrl:operand", "odrl:industry", "odrl:synchronize"] := by
  decide +kernel

/-- Context terms that coerce to `@id` or `@vocab` although the ontology does not declare the property an object property. -/
theorem context_coercion_vs_ontology :
    contextCoercionVsOntology = ["profile", "source", "leftOperand"] := by decide +kernel

/-- Object properties of the ontology for which the context declares no `@type: @id` coercion. -/
theorem object_properties_without_coercion :
    objectPropertiesWithoutCoercion
      = ["odrl:failure", "odrl:operand", "odrl:andSequence", "odrl:or", "odrl:and", "odrl:xone"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Odrl
