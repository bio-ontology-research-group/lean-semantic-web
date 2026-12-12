import Owl2Verify.SemWeb.Full.ActivityStreams.Vocab
/-!
# The published ontology (Vocab Appendix A, non-normative) against the vocabulary

Vocab Appendix A: "A non-normative turtle definition of the Activity Streams 2.0 vocabulary is
provided here and/or at the namespace ... Note, however, that this document provides the
normative definition of the Activity Streams 2.0 vocabulary."

The Turtle file served at https://www.w3.org/ns/activitystreams-owl was transcribed mechanically
(classes: named `rdfs:subClassOf`, other axioms in words; properties: object or datatype
property, `owl:FunctionalProperty`, `owl:DeprecatedProperty`, label, domain and range as the list
of `owl:unionOf` members, `rdfs:subPropertyOf`, `owl:equivalentProperty`). Datatype restrictions
are written as strings such as `xsd:float[>=0.0]`. `OrderedCollection` has no named super-class;
its super-class `Collection` occurs inside an `owl:intersectionOf` and is recorded as named.

The comparison theorems list every difference between the ontology and the normative tables.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-- An ontology class. -/
structure OClass where
  name : String
  subs : List String
  note : String

/-- An ontology property. -/
structure OProp where
  name : String
  isObject : Bool
  functional : Bool
  deprecated : Bool
  label : String
  domain : List String
  range : List String
  subOf : List String
  equiv : List String

/-- The classes of the ontology: name, named super-classes, other axioms (in words). -/
def owlClasses : List OClass := [
  { name := "Accept", subs := ["Activity"], note := "" },
  { name := "Activity", subs := ["Object"], note := "" },
  { name := "Block", subs := ["Ignore"], note := "" },
  { name := "IntransitiveActivity", subs := ["Activity"], note := "subClassOf (object max 0)" },
  { name := "Add", subs := ["Activity"], note := "" },
  { name := "Announce", subs := ["Activity"], note := "" },
  { name := "Application", subs := ["Object"], note := "" },
  { name := "Arrive", subs := ["IntransitiveActivity"], note := "" },
  { name := "Article", subs := ["Object"], note := "" },
  { name := "Audio", subs := ["Document"], note := "" },
  { name := "Collection", subs := ["Object"], note := "" },
  { name := "CollectionPage", subs := ["Collection"], note := "" },
  { name := "OrderedCollectionPage", subs := ["OrderedCollection", "CollectionPage"], note := "" },
  { name := "Relationship", subs := ["Object"], note := "also a rdf:Statement" },
  { name := "Create", subs := ["Activity"], note := "" },
  { name := "Delete", subs := ["Activity"], note := "" },
  { name := "Dislike", subs := ["Activity"], note := "" },
  { name := "Document", subs := ["Object"], note := "" },
  { name := "Event", subs := ["Object"], note := "" },
  { name := "Flag", subs := ["Activity"], note := "" },
  { name := "Follow", subs := ["Activity"], note := "" },
  { name := "Group", subs := ["Object"], note := "" },
  { name := "Ignore", subs := ["Activity"], note := "" },
  { name := "Image", subs := ["Document"], note := "" },
  { name := "Invite", subs := ["Offer"], note := "" },
  { name := "Join", subs := ["Activity"], note := "" },
  { name := "Leave", subs := ["Activity"], note := "" },
  { name := "Like", subs := ["Activity"], note := "" },
  { name := "View", subs := ["Activity"], note := "" },
  { name := "Listen", subs := ["Activity"], note := "" },
  { name := "Read", subs := ["Activity"], note := "" },
  { name := "Move", subs := ["Activity"], note := "" },
  { name := "Travel", subs := ["IntransitiveActivity"], note := "" },
  { name := "Link", subs := [], note := "disjointWith Object" },
  { name := "Mention", subs := ["Link"], note := "" },
  { name := "Note", subs := ["Object"], note := "" },
  { name := "Object", subs := [], note := "" },
  { name := "Offer", subs := ["Activity"], note := "" },
  { name := "OrderedCollection", subs := ["Collection"], note := "subClassOf (Collection and (items only (OrderedItems and not (Object or Link))))" },
  { name := "OrderedItems", subs := [], note := "subClassOf (rdf:List and (rdf:first only (Object or Link)) and (rdf:rest only OrderedItems)); rdf:nil a OrderedItems" },
  { name := "Page", subs := ["Object"], note := "" },
  { name := "Person", subs := ["Object"], note := "" },
  { name := "Organization", subs := ["Object"], note := "" },
  { name := "Profile", subs := ["Object"], note := "" },
  { name := "Place", subs := ["Object"], note := "" },
  { name := "Question", subs := ["IntransitiveActivity"], note := "" },
  { name := "Reject", subs := ["Activity"], note := "" },
  { name := "Remove", subs := ["Activity"], note := "" },
  { name := "Service", subs := ["Object"], note := "" },
  { name := "TentativeAccept", subs := ["Accept"], note := "" },
  { name := "TentativeReject", subs := ["Reject"], note := "" },
  { name := "Tombstone", subs := ["Object"], note := "" },
  { name := "Undo", subs := ["Activity"], note := "" },
  { name := "Update", subs := ["Activity"], note := "" },
  { name := "Video", subs := ["Document"], note := "" }]

/-- The properties of the ontology. -/
def owlProps : List OProp := [
  { name := "actor", isObject := true, functional := false, deprecated := false, label := "actor", domain := ["Activity"], range := ["Object", "Link"], subOf := ["attributedTo"], equiv := [] },
  { name := "attributedTo", isObject := true, functional := false, deprecated := false, label := "attributedTo", domain := ["Object", "Link"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "attachment", isObject := true, functional := false, deprecated := false, label := "attachment", domain := ["Object"], range := ["Link", "Object"], subOf := [], equiv := ["attachments"] },
  { name := "attachments", isObject := true, functional := false, deprecated := true, label := "attachments", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "author", isObject := true, functional := false, deprecated := true, label := "author", domain := ["Object"], range := ["Object", "Link"], subOf := ["attributedTo"], equiv := [] },
  { name := "bcc", isObject := true, functional := false, deprecated := false, label := "bcc", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "bto", isObject := true, functional := false, deprecated := false, label := "bto", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "cc", isObject := true, functional := false, deprecated := false, label := "cc", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "context", isObject := true, functional := false, deprecated := false, label := "context", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "current", isObject := true, functional := true, deprecated := false, label := "current", domain := ["Collection"], range := ["CollectionPage", "Link"], subOf := [], equiv := [] },
  { name := "first", isObject := true, functional := true, deprecated := false, label := "first", domain := ["Collection"], range := ["CollectionPage", "Link"], subOf := [], equiv := [] },
  { name := "generator", isObject := true, functional := false, deprecated := false, label := "generator", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "icon", isObject := true, functional := false, deprecated := false, label := "icon", domain := ["Object"], range := ["Image", "Link"], subOf := [], equiv := [] },
  { name := "image", isObject := true, functional := false, deprecated := false, label := "image", domain := ["Object"], range := ["Image", "Link"], subOf := [], equiv := [] },
  { name := "inReplyTo", isObject := true, functional := false, deprecated := false, label := "inReplyTo", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "items", isObject := true, functional := false, deprecated := false, label := "items", domain := ["Collection"], range := ["Object", "Link", "OrderedItems"], subOf := [], equiv := [] },
  { name := "last", isObject := true, functional := true, deprecated := false, label := "last", domain := ["Collection"], range := ["CollectionPage", "Link"], subOf := [], equiv := [] },
  { name := "location", isObject := true, functional := false, deprecated := false, label := "location", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "next", isObject := true, functional := true, deprecated := false, label := "next", domain := ["CollectionPage"], range := ["CollectionPage", "Link"], subOf := [], equiv := [] },
  { name := "object", isObject := true, functional := false, deprecated := false, label := "object", domain := ["Activity", "Relationship"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "oneOf", isObject := true, functional := false, deprecated := false, label := "oneOf", domain := ["Question"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "anyOf", isObject := true, functional := false, deprecated := false, label := "oneOf", domain := ["Question"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "prev", isObject := true, functional := true, deprecated := false, label := "prev", domain := ["CollectionPage"], range := ["CollectionPage", "Link"], subOf := [], equiv := [] },
  { name := "preview", isObject := true, functional := false, deprecated := false, label := "preview", domain := ["Object", "Link"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "provider", isObject := true, functional := false, deprecated := true, label := "provider", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "replies", isObject := true, functional := false, deprecated := false, label := "replies", domain := ["Object"], range := ["Collection"], subOf := [], equiv := [] },
  { name := "result", isObject := true, functional := false, deprecated := false, label := "result", domain := ["Activity"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "audience", isObject := true, functional := false, deprecated := false, label := "audience", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "partOf", isObject := true, functional := true, deprecated := false, label := "partOf", domain := ["CollectionPage"], range := ["Collection", "Link"], subOf := [], equiv := [] },
  { name := "tag", isObject := true, functional := false, deprecated := false, label := "tag", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "tags", isObject := true, functional := false, deprecated := true, label := "tags", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := ["tag"] },
  { name := "target", isObject := true, functional := false, deprecated := false, label := "target", domain := ["Activity"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "origin", isObject := true, functional := false, deprecated := false, label := "origin", domain := ["Activity"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "instrument", isObject := true, functional := false, deprecated := false, label := "instrument", domain := ["Activity"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "to", isObject := true, functional := false, deprecated := false, label := "to", domain := ["Object"], range := ["Object", "Link"], subOf := [], equiv := [] },
  { name := "url", isObject := true, functional := false, deprecated := false, label := "url", domain := ["Object"], range := ["Link", "owl:Thing"], subOf := [], equiv := [] },
  { name := "subject", isObject := true, functional := true, deprecated := false, label := "a", domain := ["Relationship"], range := ["Link", "Object"], subOf := ["rdf:subject"], equiv := [] },
  { name := "relationship", isObject := true, functional := false, deprecated := false, label := "relationship", domain := ["Relationship"], range := ["rdf:Property"], subOf := ["rdf:predicate"], equiv := [] },
  { name := "describes", isObject := true, functional := true, deprecated := false, label := "describes", domain := ["Profile"], range := ["Object"], subOf := [], equiv := [] },
  { name := "formerType", isObject := true, functional := true, deprecated := false, label := "formerType", domain := ["Tombstone"], range := ["Object"], subOf := [], equiv := [] },
  { name := "accuracy", isObject := false, functional := true, deprecated := false, label := "accuracy", domain := ["Place"], range := ["xsd:float[>=0.0]"], subOf := [], equiv := [] },
  { name := "altitude", isObject := false, functional := true, deprecated := false, label := "altitude", domain := ["Place"], range := ["xsd:float"], subOf := [], equiv := [] },
  { name := "content", isObject := false, functional := false, deprecated := false, label := "content", domain := ["Object"], range := ["rdf:langString", "xsd:string"], subOf := [], equiv := [] },
  { name := "name", isObject := false, functional := false, deprecated := false, label := "name", domain := ["Object", "Link"], range := ["rdf:langString", "xsd:string"], subOf := [], equiv := [] },
  { name := "downstreamDuplicates", isObject := false, functional := false, deprecated := true, label := "downstreamDuplicates", domain := ["Object"], range := ["xsd:anyURI"], subOf := [], equiv := [] },
  { name := "duration", isObject := false, functional := true, deprecated := false, label := "duration", domain := ["Object"], range := ["xsd:duration"], subOf := [], equiv := [] },
  { name := "endTime", isObject := false, functional := true, deprecated := false, label := "endTime", domain := ["Object"], range := ["xsd:dateTime"], subOf := [], equiv := [] },
  { name := "height", isObject := false, functional := true, deprecated := false, label := "height", domain := ["Link"], range := ["xsd:nonNegativeInteger"], subOf := [], equiv := [] },
  { name := "href", isObject := false, functional := true, deprecated := false, label := "href", domain := ["Link"], range := ["xsd:anyURI"], subOf := [], equiv := [] },
  { name := "hreflang", isObject := false, functional := true, deprecated := false, label := "hreflang", domain := ["Link"], range := ["xsd:language"], subOf := [], equiv := [] },
  { name := "id", isObject := false, functional := true, deprecated := true, label := "id", domain := ["Link", "Object"], range := ["xsd:anyURI"], subOf := [], equiv := [] },
  { name := "latitude", isObject := false, functional := true, deprecated := false, label := "latitude", domain := ["Place"], range := ["xsd:float"], subOf := [], equiv := [] },
  { name := "longitude", isObject := false, functional := true, deprecated := false, label := "longitude", domain := ["Place"], range := ["xsd:float"], subOf := [], equiv := [] },
  { name := "mediaType", isObject := false, functional := true, deprecated := false, label := "mediaType", domain := ["Link", "Object"], range := ["xsd:string"], subOf := [], equiv := [] },
  { name := "objectType", isObject := false, functional := true, deprecated := true, label := "objectType", domain := ["Object"], range := ["xsd:anyURI"], subOf := [], equiv := [] },
  { name := "published", isObject := false, functional := true, deprecated := false, label := "published", domain := ["Object"], range := ["xsd:dateTime"], subOf := [], equiv := [] },
  { name := "radius", isObject := false, functional := true, deprecated := false, label := "radius", domain := ["Place"], range := ["xsd:float[>=0.0]"], subOf := [], equiv := [] },
  { name := "rating", isObject := false, functional := true, deprecated := true, label := "rating", domain := ["Object"], range := ["xsd:float[>=0.0,<=5.0]"], subOf := [], equiv := [] },
  { name := "rel", isObject := false, functional := false, deprecated := false, label := "rel", domain := ["Link"], range := ["xsd:string"], subOf := [], equiv := [] },
  { name := "startIndex", isObject := false, functional := true, deprecated := false, label := "startIndex", domain := ["OrderedCollectionPage"], range := ["xsd:nonNegativeInteger"], subOf := [], equiv := [] },
  { name := "startTime", isObject := false, functional := true, deprecated := false, label := "startTime", domain := ["Object"], range := ["xsd:dateTime"], subOf := [], equiv := [] },
  { name := "summary", isObject := false, functional := false, deprecated := false, label := "summary", domain := ["Object"], range := ["rdf:langString", "xsd:string"], subOf := [], equiv := [] },
  { name := "totalItems", isObject := false, functional := true, deprecated := false, label := "totalItems", domain := ["Collection"], range := ["xsd:nonNegativeInteger"], subOf := [], equiv := [] },
  { name := "units", isObject := false, functional := true, deprecated := false, label := "units", domain := ["Place"], range := ["\"inches\"", "\"feet\"", "\"miles\"", "\"cm\"", "\"m\"", "\"km\"", "xsd:anyURI"], subOf := [], equiv := [] },
  { name := "updated", isObject := false, functional := true, deprecated := false, label := "updated", domain := ["Object"], range := ["xsd:dateTime"], subOf := [], equiv := [] },
  { name := "upstreamDuplicates", isObject := false, functional := false, deprecated := true, label := "upstreamDuplicates", domain := ["Object"], range := ["xsd:anyURI"], subOf := [], equiv := [] },
  { name := "verb", isObject := false, functional := true, deprecated := true, label := "verb", domain := ["Activity"], range := ["xsd:anyURI"], subOf := [], equiv := [] },
  { name := "width", isObject := false, functional := true, deprecated := false, label := "width", domain := ["Link"], range := ["xsd:nonNegativeInteger"], subOf := [], equiv := [] },
  { name := "deleted", isObject := false, functional := true, deprecated := false, label := "deleted", domain := ["Tombstone"], range := ["xsd:dateTime"], subOf := [], equiv := [] }]

/-- A vocabulary range alternative in the notation of the ontology data. -/
def RangeItem.owl : RangeItem → String
  | .cls c => c.key
  | .orderedList _ => "OrderedItems"
  | .anyURI => "xsd:anyURI"
  | .dateTime => "xsd:dateTime"
  | .boolean => "xsd:boolean"
  | .float none none => "xsd:float"
  | .float (some _) none => "xsd:float[>=0.0]"
  | .float _ _ => "xsd:float[>=0.0,<=100.0]"
  | .string => "xsd:string"
  | .langString => "rdf:langString"
  | .duration => "xsd:duration"
  | .nonNegInt => "xsd:nonNegativeInteger"
  | .bcp47 => "BCP47"
  | .mime => "MIME"
  | .linkRel => "LinkRelation"
  | .unitLit s => "\"" ++ s ++ "\""

/-- Equality of lists as sets. -/
def sameSet (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- The ontology entry of a property. -/
def owlProp? (t : Term) : Option OProp := owlProps.find? (fun p => p.name == t.key)

/-- The ontology entry of a class. -/
def owlClass? (c : Cls) : Option OClass := owlClasses.find? (fun o => o.name == c.key)

/-- Vocabulary properties without an ontology property. -/
def missingInOwl : List Term := allTerms.filter (fun t => (owlProp? t).isNone)

/-- Properties whose domains differ. -/
def domainDiffs : List Term := allTerms.filter (fun t => match owlProp? t with
  | some p => !sameSet p.domain ((termInfo t).domain.map Cls.key)
  | none => false)

/-- Properties whose ranges differ. -/
def rangeDiffs : List Term := allTerms.filter (fun t => match owlProp? t with
  | some p => !sameSet p.range ((termInfo t).range.map RangeItem.owl)
  | none => false)

/-- Properties whose "Functional" row differs from `owl:FunctionalProperty`. -/
def functionalDiffs : List Term := allTerms.filter (fun t => match owlProp? t with
  | some p => p.functional != t.functional
  | none => false)

/-- Properties whose super-properties differ. -/
def subPropDiffs : List Term := allTerms.filter (fun t => match owlProp? t with
  | some p => !sameSet p.subOf ((termInfo t).subOf.map Term.key)
  | none => false)

/-- Properties whose label is not their name. -/
def labelDiffs : List String := (owlProps.filter (fun p => p.label != p.name)).map (·.name)

/-- Ontology properties that are not vocabulary properties. -/
def owlOnlyProps : List String := (owlProps.filter (fun p => (Term.ofName p.name).isNone)).map (·.name)

/-- Classes whose named super-classes differ from "Extends". -/
def classDiffs : List Cls := allCls.filter (fun c => match owlClass? c with
  | some o => !sameSet o.subs ((clsInfo c).ext.map Cls.key)
  | none => true)

/-- 54 + 1 classes (`OrderedItems` extra) and 69 properties. -/
theorem owl_sizes : owlClasses.length = 55 ∧ owlProps.length = 69 := by decide

/-- Every vocabulary type is an ontology class; all have the same super-classes except `Page`
(vocabulary "Extends: Document", ontology `rdfs:subClassOf as:Object`); the ontology adds the class
`OrderedItems`. -/
theorem owl_classes_agree :
    classDiffs = [.Page] ∧
      (owlClasses.filter (fun o => (Cls.ofName o.name).isNone)).map (·.name) = ["OrderedItems"] := by
  decide +kernel

/-- `closed` and `type` have no ontology property (`id` is there, as a deprecated datatype
property). -/
theorem owl_missing : missingInOwl = [.type, .closed] ∧
    ((owlProp? .id).map (·.deprecated)) = some true := by decide +kernel

/-- Domains: only `altitude` differs (ontology `Place`, vocabulary `Object`). -/
theorem owl_domains : domainDiffs = [.altitude] := by decide +kernel

/-- Ranges: `url` (ontology `Link ∪ owl:Thing`), `accuracy` (no upper bound 100), `hreflang`
(`xsd:language`), `mediaType` and `rel` (`xsd:string`), `units` (the published table has leading
spaces), `relationship` (`rdf:Property`, vocabulary `Object`). -/
theorem owl_ranges :
    rangeDiffs = [.url, .accuracy, .hreflang, .mediaType, .rel, .units, .relationship] := by
  decide +kernel

/-- With the errata's `units` range the `units` difference disappears. -/
theorem owl_units_errata :
    sameSet ((owlProp? .units).map (·.range) |>.getD []) (unitsErrata.map RangeItem.owl) = true := by
  decide +kernel

/-- Functional: `replies` is "Functional: True" in the vocabulary but not functional in the
ontology; `formerType` is "Functional: False" in the vocabulary but functional in the ontology. -/
theorem owl_functional : functionalDiffs = [.replies, .formerType] := by decide +kernel

/-- Sub-properties: `subject` and `relationship` are sub-properties of `rdf:subject` and
`rdf:predicate` in the ontology only. -/
theorem owl_subprops : subPropDiffs = [.subject, .relationship] := by decide +kernel

/-- Labels: `anyOf` is labelled "oneOf" and `subject` is labelled "a". -/
theorem owl_labels : labelDiffs = ["anyOf", "subject"] := by decide +kernel

/-- Ontology properties outside the vocabulary: the deprecated Activity Streams 1.0 terms. -/
theorem owl_only :
    owlOnlyProps = ["attachments", "author", "provider", "tags", "downstreamDuplicates",
      "objectType", "rating", "upstreamDuplicates", "verb"] ∧
    (owlProps.filter (fun p => (Term.ofName p.name).isNone)).all (·.deprecated) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ActivityStreams
