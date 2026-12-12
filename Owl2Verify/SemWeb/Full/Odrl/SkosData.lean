import Owl2Verify.SemWeb.Full.Odrl.Vocab

/-!
# The SKOS collections of the published ODRL ontology

The Turtle file of the ODRL ontology (saved as `odrl.ttl`) groups its terms in 25
`skos:Collection` nodes: "SKOS Collections for Grouping related concepts. These SKOS Collections
are primarily used to create the sections of the ODRL Vocabulary document."  Each collection has
a `skos:prefLabel`, a `skos:scopeNote` ("ODRL Core Vocabulary Terms" or "ODRL Common Vocabulary
Terms"; none for the deprecated terms) and `skos:member` values.  Generated mechanically from the
same triples as `OntologyData.lean` (members in file order, duplicates kept as written).  Names
are prefixed names; the collection IRIs `http://www.w3.org/ns/odrl/2/#...` are written
`odrl:#...`.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-- One `skos:Collection` of the ontology. -/
structure SkosCollection where
  name : String
  label : String
  scopeNote : String
  members : List String
  deriving DecidableEq, Repr

/-- The 25 SKOS collections of the ontology, in file order. -/
def skosCollections : List SkosCollection :=
[
  { name := "odrl:#policyConcepts", label := "Policy", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Policy", "odrl:uid", "odrl:profile", "odrl:inheritFrom"] },
  { name := "odrl:#ruleConcepts", label := "Rule", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Rule", "odrl:relation", "odrl:function", "odrl:failure"] },
  { name := "odrl:#conflictConcepts", label := "Policy Conflict Strategy", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:ConflictTerm", "odrl:conflict", "odrl:perm", "odrl:prohibit", "odrl:invalid"] },
  { name := "odrl:#policySubClasses", label := "Policy Subclasses", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Agreement", "odrl:Offer", "odrl:Set"] },
  { name := "odrl:#policySubClassesCommon", label := "Policy Subclasses", scopeNote := "ODRL Common Vocabulary Terms",
    members := ["odrl:Assertion", "odrl:Privacy", "odrl:Request", "odrl:Ticket"] },
  { name := "odrl:#assetConcepts", label := "Asset", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Asset", "odrl:AssetCollection"] },
  { name := "odrl:#assetRelations", label := "Asset Relations", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:target", "odrl:hasPolicy"] },
  { name := "odrl:#assetRelationsCommon", label := "Asset Relations", scopeNote := "ODRL Common Vocabulary Terms",
    members := ["odrl:output"] },
  { name := "odrl:#partyConcepts", label := "Party", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Party", "odrl:PartyCollection"] },
  { name := "odrl:#partyRoles", label := "Party Functions", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:assignee", "odrl:assigner", "odrl:assigneeOf", "odrl:assignerOf"] },
  { name := "odrl:#partyRolesCommon", label := "Party Functions", scopeNote := "ODRL Common Vocabulary Terms",
    members := ["odrl:attributedParty", "odrl:attributingParty", "odrl:compensatedParty", "odrl:compensatingParty", "odrl:consentingParty", "odrl:consentedParty", "odrl:contractingParty", "odrl:contractedParty", "odrl:informedParty", "odrl:informingParty", "odrl:trackingParty", "odrl:trackedParty"] },
  { name := "odrl:#assetParty", label := "Asset and Party", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:partOf", "odrl:source"] },
  { name := "odrl:#actionConcepts", label := "Action", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Action", "odrl:action", "odrl:includedIn", "odrl:implies"] },
  { name := "odrl:#permissions", label := "Permission", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Permission", "odrl:permission"] },
  { name := "odrl:#prohibitions", label := "Prohibition", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Prohibition", "odrl:prohibition"] },
  { name := "odrl:#actions", label := "Actions for Rules", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:use", "odrl:transfer"] },
  { name := "odrl:#actionsCommon", label := "Actions for Rules", scopeNote := "ODRL Common Vocabulary Terms",
    members := ["odrl:acceptTracking", "odrl:aggregate", "odrl:annotate", "odrl:anonymize", "odrl:archive", "odrl:attribute", "cc:Attribution", "cc:CommercialUse", "odrl:compensate", "odrl:concurrentUse", "odrl:delete", "odrl:derive", "cc:DerivativeWorks", "odrl:digitize", "odrl:display", "odrl:distribute", "cc:Distribution", "odrl:ensureExclusivity", "odrl:execute", "odrl:extract", "odrl:give", "odrl:grantUse", "odrl:include", "odrl:index", "odrl:inform", "odrl:install", "odrl:modify", "odrl:move", "odrl:nextPolicy", "cc:Notice", "odrl:obtainConsent", "odrl:play", "odrl:present", "odrl:print", "odrl:read", "odrl:reproduce", "cc:Reproduction", "odrl:reviewPolicy", "odrl:sell", "cc:ShareAlike", "cc:Sharing", "cc:SourceCode", "odrl:stream", "odrl:synchronize", "odrl:textToSpeech", "odrl:transform", "odrl:translate", "odrl:uninstall", "odrl:watermark"] },
  { name := "odrl:#duties", label := "Duty", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Duty", "odrl:obligation", "odrl:duty", "odrl:consequence", "odrl:remedy"] },
  { name := "odrl:#constraints", label := "Constraint", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:Constraint", "odrl:constraint", "odrl:refinement", "odrl:Operator", "odrl:operator", "odrl:RightOperand", "odrl:rightOperand", "odrl:rightOperandReference", "odrl:LeftOperand", "odrl:leftOperand", "odrl:unit", "odrl:dataType", "odrl:status"] },
  { name := "odrl:#logicalConstraints", label := "Logical Constraint", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:LogicalConstraint", "odrl:operand"] },
  { name := "odrl:#constraintLeftOperandCommon", label := "Constraint Left Operands", scopeNote := "ODRL Common Vocabulary Terms",
    members := ["odrl:absolutePosition", "odrl:absoluteSpatialPosition", "odrl:absoluteTemporalPosition", "odrl:absoluteSize", "odrl:count", "odrl:dateTime", "odrl:delayPeriod", "odrl:deliveryChannel", "odrl:elapsedTime", "odrl:event", "odrl:fileFormat", "odrl:industry", "odrl:language", "odrl:media", "odrl:meteredTime", "odrl:payAmount", "odrl:percentage", "odrl:product", "odrl:purpose", "odrl:recipient", "odrl:relativePosition", "odrl:relativeSpatialPosition", "odrl:relativeTemporalPosition", "odrl:relativeSize", "odrl:resolution", "odrl:spatial", "odrl:spatialCoordinates", "odrl:systemDevice", "odrl:timeInterval", "odrl:unitOfCount", "odrl:version", "odrl:virtualLocation"] },
  { name := "odrl:#constraintLogicalOperands", label := "Logical Constraint Operands", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:or", "odrl:xone", "odrl:and", "odrl:andSequence"] },
  { name := "odrl:#constraintRelationalOperators", label := "Constraint Operators", scopeNote := "ODRL Core Vocabulary Terms",
    members := ["odrl:eq", "odrl:gt", "odrl:gteq", "odrl:lt", "odrl:lteq", "odrl:neq", "odrl:isA", "odrl:hasPart", "odrl:isPartOf", "odrl:isAllOf", "odrl:isAnyOf", "odrl:isNoneOf"] },
  { name := "odrl:#constraintRightOpCommon", label := "Constraint Right Operands", scopeNote := "ODRL Common Vocabulary Terms",
    members := ["odrl:policyUsage"] },
  { name := "odrl:#deprecatedTerms", label := "Deprecated Terms", scopeNote := "",
    members := ["odrl:device", "odrl:system", "odrl:proximity", "odrl:append", "odrl:appendTo", "odrl:copy", "odrl:export", "odrl:lease", "odrl:license", "odrl:lend", "odrl:pay", "odrl:payeeParty", "odrl:preview", "odrl:secondaryUse", "odrl:write", "odrl:writeTo", "odrl:adHocShare", "odrl:extractChar", "odrl:extractPage", "odrl:extractWord", "odrl:extractWord", "odrl:timedCount", "odrl:inheritRelation", "odrl:inheritAllowed", "odrl:UndefinedTerm", "odrl:undefined", "odrl:ignore", "odrl:support", "odrl:AssetScope", "odrl:PartyScope", "odrl:scope", "odrl:Group", "odrl:Individual", "odrl:All", "odrl:AllConnections", "odrl:All2ndConnections", "odrl:AllGroups", "odrl:attachPolicy", "odrl:attachSource", "odrl:shareAlike", "odrl:commercialize", "odrl:share"] }
]

/-- A collection by name. -/
def skosCollection? (n : String) : Option SkosCollection :=
  skosCollections.find? (fun c => c.name == n)

/-- Members of a collection (empty if there is none of that name). -/
def skosMembers (n : String) : List String :=
  ((skosCollection? n).map (·.members)).getD []

/-- All members of all collections. -/
def skosAllMembers : List String := skosCollections.flatMap (·.members)

/-- 25 collections with 215 `skos:member` statements as written (214 distinct, see
`skos_deprecated_collection`). -/
theorem skos_counts :
    skosCollections.length = 25 ∧ skosAllMembers.length = 215
    ∧ skosAllMembers.eraseDups.length = 214 := by decide +kernel

/-- Every member of every collection is a subject of the ontology. -/
theorem skos_members_in_ontology :
    skosAllMembers.all (fun m => (ontEntry? m).isSome) = true := by decide +kernel

/-- The scope notes agree with the document's sections: a member of a "Core" collection is a
term entry of VOC 3, a member of a "Common" collection one of VOC 4.  The only member with no
term entry is `cc:CommercialUse`, which the document spells `cc:CommericalUse`
(Observation 1); conversely every term entry of the document is in some collection except that
misspelt one. -/
theorem skos_scope_matches_doc :
    (skosCollections.flatMap (fun c => if c.scopeNote == "" then [] else
      c.members.filter (fun m => !(docTerms.any (fun d => d.name == m
        && d.commonSection == (c.scopeNote == "ODRL Common Vocabulary Terms"))))))
      = ["cc:CommercialUse"]
    ∧ (docTerms.filter (fun d => !skosAllMembers.contains d.name)).map (·.name)
      = ["cc:CommericalUse"] := by decide +kernel

/-- The "Deprecated Terms" collection lists `odrl:extractWord` twice (one RDF triple, so
harmless); its 41 distinct members are the ontology's deprecated terms and the 41 terms of VOC
Appendix A. -/
theorem skos_deprecated_collection :
    ((skosMembers "odrl:#deprecatedTerms").filter (· == "odrl:extractWord")).length = 2
    ∧ (skosMembers "odrl:#deprecatedTerms").eraseDups.length = 41
    ∧ sameSet (skosMembers "odrl:#deprecatedTerms") ontDeprecatedNames = true
    ∧ sameSet (skosMembers "odrl:#deprecatedTerms") docDeprecatedNames = true := by
  decide +kernel

/-- The collections agree with the vocabulary data of `Core.lean`: core Policy subclasses,
top-level actions, operators, logical operands, conflict terms, common Policy subclasses, left
operands, party functions, and the common actions up to the Creative Commons spelling. -/
theorem skos_matches_vocabulary :
    sameSet (skosMembers "odrl:#policySubClasses") coreVocabulary.policyTypes = true
    ∧ sameSet (skosMembers "odrl:#actions") (coreVocabulary.actions.map (·.1)) = true
    ∧ sameSet (skosMembers "odrl:#constraintRelationalOperators") coreVocabulary.operators = true
    ∧ sameSet (skosMembers "odrl:#constraintLogicalOperands") coreVocabulary.logicalOperands = true
    ∧ ((skosMembers "odrl:#conflictConcepts").filter (fun m => coreVocabulary.conflictTerms.contains m)).length = 3
    ∧ sameSet (skosMembers "odrl:#policySubClassesCommon") commonVocabulary.policyTypes = true
    ∧ sameSet (skosMembers "odrl:#constraintLeftOperandCommon") commonLeftOperands = true
    ∧ sameSet (skosMembers "odrl:#partyRolesCommon") commonFunctions = true
    ∧ (skosMembers "odrl:#actionsCommon").filter (fun m => !(commonActions.map (·.1)).contains m)
      = ["cc:CommercialUse"]
    ∧ (commonActions.map (·.1)).filter (fun m => !(skosMembers "odrl:#actionsCommon").contains m)
      = ["cc:CommericalUse"] := by
  decide +kernel

/-- VOC 3.11.1 Action, "Instances:" line (in the Core Vocabulary section): 72 names, namely the
two core actions `use`, `transfer`, the 49 actions of VOC 4.4, and the 21 deprecated actions of
Appendix A (adHocShare, append, appendTo, attachPolicy, attachSource, commercialize, copy,
export, extractChar, extractPage, extractWord, lease, lend, license, pay, preview, secondaryUse,
share, shareAlike, write, writeTo).  The line is a list of every instance of the class in the
ontology, not a list of Core terms (Observation 2, refuted as presentation, NAP-29). -/
theorem action_instances_line :
    (fixCc (docListOf "odrl:Action" (·.instances))).length = 72
    ∧ (fullVocabulary.actions.map (·.1)).all (fixCc (docListOf "odrl:Action" (·.instances))).contains
    ∧ sameSet ((fixCc (docListOf "odrl:Action" (·.instances))).filter
          (fun n => !(fullVocabulary.actions.map (·.1)).contains n))
        ["odrl:adHocShare", "odrl:append", "odrl:appendTo", "odrl:attachPolicy",
         "odrl:attachSource", "odrl:commercialize", "odrl:copy", "odrl:export", "odrl:extractChar",
         "odrl:extractPage", "odrl:extractWord", "odrl:lease", "odrl:lend", "odrl:license",
         "odrl:pay", "odrl:preview", "odrl:secondaryUse", "odrl:share", "odrl:shareAlike",
         "odrl:write", "odrl:writeTo"] = true
    ∧ ((fixCc (docListOf "odrl:Action" (·.instances))).filter
          (fun n => !(fullVocabulary.actions.map (·.1)).contains n)).all docDeprecatedNames.contains
        = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Odrl
