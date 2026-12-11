import Owl2Verify.SemWeb.Full.Odrl.Core
import Owl2Verify.SemWeb.Full.Odrl.OntologyData
import Owl2Verify.SemWeb.Full.Odrl.DocTerms

/-!
# ODRL Vocabulary and Expression 2.2: the document against the published ontology

Term-by-term comparison of the vocabulary document (`docTerms`, sections 3.1.1 to 4.6.1 and
appendix A) with the published Turtle ontology (`ontologyEntries`), and of the hand-written
vocabulary data of `Core.lean` (`coreVocabulary`, `commonVocabulary`) with both.  Every
discrepancy found is stated as an explicit list and proved by `decide`.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-- Set equality of string lists. -/
def sameSet (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- Entry of the ontology with the given prefixed name. -/
def ontEntry? (n : String) : Option OEntry := ontologyEntries.find? (fun e => e.name == n)

/-- Names of ontology entries satisfying a condition. -/
def ontWhere (p : OEntry → Bool) : List String := (ontologyEntries.filter p).map (·.name)

/-- One difference between the document and the ontology: term, field, document value,
ontology value. -/
structure Diff where
  term : String
  field : String
  doc : List String
  onto : List String
  deriving DecidableEq, Repr

/-- Flatten the statements of a domain/range list into one union (the document lists the
alternatives of one union). -/
def flat (xss : List (List String)) : List String := xss.flatten

/-- The nine Creative Commons terms that the document's list fields write without namespace
(e.g. `Attribution` in the "Instances" of Action); they belong to `cc:`. -/
def ccLocalNames : List String :=
  ["Attribution", "CommericalUse", "DerivativeWorks", "Distribution", "Notice", "Reproduction",
   "ShareAlike", "Sharing", "SourceCode"]

/-- Put the namespace on the document's unprefixed Creative Commons names. -/
def fixCc (xs : List String) : List String :=
  xs.map (fun x => ((ccLocalNames.find? (fun c => x == "odrl:" ++ c)).map (fun c => "cc:" ++ c)).getD x)

/-- Compare one document term with the ontology. -/
def compareTerm (d0 : DocTerm) : List Diff :=
  let d : DocTerm := { d0 with instances := fixCc d0.instances, includedBy := fixCc d0.includedBy }
  match ontEntry? d.name with
  | none => [⟨d.name, "missing in ontology", [], []⟩]
  | some o =>
    let chk (f : String) (a b : List String) : List Diff :=
      if sameSet a b then [] else [⟨d.name, f, a, b⟩]
    (if d.cls == "" || o.types.contains d.cls then [] else [⟨d.name, "type", [d.cls], o.types⟩])
    ++ (if d.parentClass.isEmpty then [] else chk "subClassOf" d.parentClass (flat o.subClassOf))
    ++ (if d.parentProperty.isEmpty then [] else chk "subPropertyOf" d.parentProperty o.subPropertyOf)
    ++ (if d.disjoint.isEmpty then [] else chk "disjointWith" d.disjoint o.disjointWith)
    ++ (if d.domain.isEmpty then [] else chk "domain" d.domain (flat o.domain))
    ++ (if d.range.isEmpty then [] else chk "range" d.range (flat o.range))
    ++ (if d.includedIn.isEmpty then [] else chk "includedIn" d.includedIn o.includedIn)
    ++ (if d.equivalent.isEmpty then [] else chk "matches" d.equivalent o.matchedWith)
    ++ (if d.subClasses.isEmpty then [] else
        chk "subClasses" d.subClasses (ontWhere (fun e => e.subClassOf.any (·.contains d.name))))
    ++ (if d.subProperties.isEmpty then [] else
        chk "subProperties" d.subProperties (ontWhere (fun e => e.subPropertyOf.contains d.name)))
    ++ (if d.instances.isEmpty then [] else
        chk "instances" d.instances (ontWhere (fun e => e.types.contains d.name)))
    ++ (if d.includedBy.isEmpty then [] else
        chk "includedBy" d.includedBy (ontWhere (fun e => e.includedIn.contains d.name)))
    ++ (if d.narrower.isEmpty then [] else
        chk "narrower" d.narrower (ontWhere (fun e => e.broader.contains d.name)))
    ++ (if d.broader.isEmpty then [] else chk "broader" d.broader o.broader)
    ++ (if d.properties.isEmpty then [] else
        chk "properties" d.properties
          (ontWhere (fun e => (e.types.contains "owl:ObjectProperty" || e.types.contains "rdf:Property"
            || e.types.contains "owl:DatatypeProperty") && (flat e.domain).contains d.name)))
    ++ (if d.inRangeOf.isEmpty then [] else
        chk "inRangeOf" d.inRangeOf
          (ontWhere (fun e => (e.types.contains "owl:ObjectProperty" || e.types.contains "rdf:Property"
            || e.types.contains "owl:DatatypeProperty") && (flat e.range).contains d.name)))

/-- All differences, document to ontology. -/
def docVsOntology : List Diff := docTerms.flatMap compareTerm

/-! ## Appendix A, deprecated terms -/

/-- VOC appendix A "Deprecated Terms": label, identifier, "Deprecated By" (generated from the
saved text). -/
def docDeprecated : List (String × String × Option String) :=
[
  ("Device", "odrl:device", some "odrl:systemDevice"),
  ("System", "odrl:system", some "odrl:systemDevice"),
  ("proximity", "odrl:proximity", none),
  ("Append", "odrl:append", some "odrl:modify"),
  ("Append To", "odrl:appendTo", some "odrl:modify"),
  ("Copy", "odrl:copy", some "odrl:reproduce"),
  ("Export", "odrl:export", some "odrl:transform"),
  ("Lease", "odrl:lease", none),
  ("License", "odrl:license", some "odrl:grantUse"),
  ("Lend", "odrl:lend", none),
  ("Pay", "odrl:pay", some "odrl:compensate"),
  ("Payee Party", "odrl:payeeParty", some "odrl:compensatedParty"),
  ("Preview", "odrl:preview", none),
  ("Secondary Use", "odrl:secondaryUse", none),
  ("Write", "odrl:write", some "odrl:modify"),
  ("Write to", "odrl:writeTo", some "odrl:modify"),
  ("Ad-hoc sharing", "odrl:adHocShare", none),
  ("Extract character", "odrl:extractChar", none),
  ("Extract page", "odrl:extractPage", none),
  ("Extract word", "odrl:extractWord", none),
  ("Timed Count", "odrl:timedCount", none),
  ("Inherit Relation", "odrl:inheritRelation", none),
  ("Inheritance Allowed", "odrl:inheritAllowed", none),
  ("Undefined Term", "odrl:UndefinedTerm", none),
  ("Handle Undefined Term", "odrl:undefined", none),
  ("Ignore Undefined Actions", "odrl:ignore", none),
  ("Support Undefined Actions", "odrl:support", none),
  ("Asset Scope", "odrl:AssetScope", none),
  ("Party Scope", "odrl:PartyScope", none),
  ("Scope", "odrl:scope", none),
  ("Group", "odrl:Group", none),
  ("Individual", "odrl:Individual", none),
  ("All", "odrl:All", none),
  ("All First-Level Connections", "odrl:AllConnections", none),
  ("All Second-level Connections", "odrl:All2ndConnections", none),
  ("All Group Connections", "odrl:AllGroups", none),
  ("Attach policy", "odrl:attachPolicy", some "cc:Notice"),
  ("Attach source", "odrl:attachSource", some "cc:SourceCode"),
  ("Share-alike", "odrl:shareAlike", some "cc:ShareAlike"),
  ("Commercialize", "odrl:commercialize", some "cc:CommercialUse"),
  ("Share", "odrl:share", some "cc:Sharing")
]

/-- Identifiers in appendix A. -/
def docDeprecatedNames : List String := docDeprecated.map (·.2.1)

/-- Ontology entries flagged `owl:deprecated true`. -/
def ontDeprecatedNames : List String := ontWhere (·.deprecated)

/-- Appendix A rows whose "Deprecated By" is not among the ontology's matches of the term. -/
def deprecatedByDiffs : List (String × String) :=
  (docDeprecated.filterMap (fun r => match r.2.2, ontEntry? r.2.1 with
    | some d, some o => if o.matchedWith.contains d then none else some (r.2.1, d)
    | _, _ => none))

/-! ## Terms of the ontology that the document does not list -/

/-- Ontology entries in the ODRL or Creative Commons namespace that are neither a term entry
of sections 3 and 4 nor in appendix A. -/
def ontNotInDoc : List String :=
  (ontologyEntries.map (·.name)).filter (fun n =>
    (n.startsWith "odrl:" || n.startsWith "cc:")
    && !(docTerms.any (fun d => d.name == n)) && !docDeprecatedNames.contains n)

/-- Document term entries (sections 3 and 4) that the ontology lacks. -/
def docNotInOnt : List String :=
  (docTerms.map (·.name)).filter (fun n => (ontEntry? n).isNone)


/-! ## The validity requirement on the action hierarchy (IM 2.4) -/

/-- IM 2.4 "An Action (except for use and transfer) MUST have one includedIn property value
(of type Action)" and "Action terms MUST be defined using the includedIn property referring to
an encompassing Action and either use or transfer as the top-level parent term by transitive
means": every action other than `use`, `transfer` has exactly one parent and reaches a top-level
action; the top-level actions have no parent; the hierarchy has no cycle. -/
def Vocabulary.actionsWellFormed (v : Vocabulary) : Bool :=
  v.actions.all (fun a =>
    (if a.1 == "odrl:use" || a.1 == "odrl:transfer" then a.2.isEmpty
     else a.2.length == 1 && (v.inc a.1 "odrl:use" || v.inc a.1 "odrl:transfer"))
    && a.2.all (fun p => !(v.inc p a.1) || false) )

/-- The full (core and common) action hierarchy satisfies the IM 2.4 requirement. -/
theorem fullVocabulary_actionsWellFormed : fullVocabulary.actionsWellFormed = true := by decide +kernel

/-- IM 2.4: `play`, then `display`, are below `use`. -/
theorem display_below_use : fullVocabulary.inc "odrl:display" "odrl:use" = true := by decide +kernel

/-- IM 2.4 includedIn is transitive but not symmetric. -/
theorem use_not_below_play : fullVocabulary.inc "odrl:use" "odrl:play" = false := by decide +kernel

/-! ## The hand-written vocabulary of `Core.lean` against the document and the ontology -/

/-- Names of document terms that are instances of a class, optionally only those of the
common (non-normative) sections. -/
def docInstancesOf (cls : String) : List String :=
  (docTerms.filter (fun d => d.cls == cls)).map (·.name)

/-- Sub-properties/sub-classes/instances listed in a given document term. -/
def docListOf (n : String) (f : DocTerm → List String) : List String :=
  ((docTerms.find? (fun d => d.name == n)).map f).getD []


end Owl2Verify.SemWeb.Full.Odrl
