import Owl2Verify.SemWeb.Full.Odrl.Core

/-!
# The term entries of ODRL Vocabulary and Expression 2.2, sections 3 and 4

Generated mechanically from the saved text of <https://www.w3.org/TR/odrl-vocab/> (sections
3.1.1 to 4.6.1: one `DocTerm` per sub-section giving an `Identifier`).  Field names follow the
labels of the document: "Sub-classes", "Properties", "In Range Of", "Parent class", "Disjoint
classes", "Domain", "Range", "Sub-properties", "Parent property", "Instances", "Included In",
"Included By", "Narrower terms", "Broader terms", "Equivalent Match", "Class".  Identifiers are
written as prefixed names (`odrl:` for the ODRL namespace, `cc:` for the Creative Commons
namespace); local names inside list fields are prefixed with `odrl:` unless they are already
prefixed (the document writes them unprefixed).  `commonSection` marks sections 4.x, which the
document calls non-normative ("This section is non-normative").
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-- One term entry of the vocabulary document. -/
structure DocTerm where
  sec : String
  name : String
  label : String := ""
  subClasses : List String := []
  properties : List String := []
  inRangeOf : List String := []
  parentClass : List String := []
  disjoint : List String := []
  domain : List String := []
  range : List String := []
  subProperties : List String := []
  parentProperty : List String := []
  instances : List String := []
  includedIn : List String := []
  includedBy : List String := []
  narrower : List String := []
  broader : List String := []
  equivalent : List String := []
  cls : String := ""
  commonSection : Bool := false
  deriving DecidableEq, Repr

/-- VOC sections 3.1.1 to 4.6.1. -/
def docTerms : List DocTerm :=
[
  { sec := "3.1.1", name := "odrl:Policy", label := "Policy", subClasses := ["odrl:Agreement", "odrl:Assertion", "odrl:Offer", "odrl:Privacy", "odrl:Request", "odrl:Set", "odrl:Ticket"], properties := ["odrl:conflict", "odrl:permission", "odrl:prohibition", "odrl:inheritFrom", "odrl:profile", "odrl:obligation", "odrl:uid", "odrl:relation", "odrl:target", "odrl:function", "odrl:action", "odrl:constraint", "odrl:assignee", "odrl:assigner"], inRangeOf := ["odrl:hasPolicy", "odrl:inheritFrom", "odrl:assigneeOf", "odrl:assignerOf"] },
  { sec := "3.1.2", name := "odrl:uid", label := "Unique Identifier", domain := ["odrl:Asset", "odrl:Constraint", "odrl:LogicalConstraint", "odrl:Party", "odrl:Policy", "odrl:Rule"] },
  { sec := "3.1.3", name := "odrl:profile", label := "Profile", domain := ["odrl:Policy"] },
  { sec := "3.1.4", name := "odrl:inheritFrom", label := "Inherits From", domain := ["odrl:Policy"], range := ["odrl:Policy"] },
  { sec := "3.2.1", name := "odrl:Agreement", label := "Agreement", parentClass := ["odrl:Policy"], disjoint := ["odrl:Assertion", "odrl:Offer", "odrl:Privacy", "odrl:Request", "odrl:Ticket"] },
  { sec := "3.2.2", name := "odrl:Offer", label := "Offer", parentClass := ["odrl:Policy"], disjoint := ["odrl:Agreement", "odrl:Assertion", "odrl:Privacy", "odrl:Request", "odrl:Ticket"] },
  { sec := "3.2.3", name := "odrl:Set", label := "Set", parentClass := ["odrl:Policy"], disjoint := ["odrl:Agreement", "odrl:Assertion", "odrl:Offer", "odrl:Privacy", "odrl:Request", "odrl:Ticket"] },
  { sec := "3.3.1", name := "odrl:Rule", label := "Rule", subClasses := ["odrl:Duty", "odrl:Permission", "odrl:Prohibition"], properties := ["odrl:output", "odrl:failure", "odrl:uid", "odrl:relation", "odrl:target", "odrl:function", "odrl:action", "odrl:constraint", "odrl:assignee", "odrl:assigner"], inRangeOf := ["odrl:failure"] },
  { sec := "3.3.2", name := "odrl:relation", label := "Relation", domain := ["odrl:Policy", "odrl:Rule"], range := ["odrl:Asset"], subProperties := ["odrl:output", "odrl:target"] },
  { sec := "3.3.3", name := "odrl:function", label := "Function", domain := ["odrl:Policy", "odrl:Rule"], range := ["odrl:Party"], subProperties := ["odrl:assignee", "odrl:assigner", "odrl:attributedParty", "odrl:attributingParty", "odrl:compensatedParty", "odrl:compensatingParty", "odrl:consentedParty", "odrl:consentingParty", "odrl:contractedParty", "odrl:contractingParty", "odrl:informedParty", "odrl:informingParty", "odrl:trackedParty", "odrl:trackingParty"] },
  { sec := "3.3.4", name := "odrl:failure", label := "Failure", domain := ["odrl:Rule"], range := ["odrl:Rule"], subProperties := ["odrl:consequence", "odrl:remedy"] },
  { sec := "3.4.1", name := "odrl:Asset", label := "Asset", subClasses := ["odrl:AssetCollection"], properties := ["odrl:hasPolicy", "odrl:partOf", "odrl:uid"], inRangeOf := ["odrl:relation", "odrl:output", "odrl:target"] },
  { sec := "3.4.2", name := "odrl:AssetCollection", label := "Asset Collection", properties := ["odrl:source", "odrl:refinement"], inRangeOf := ["odrl:partOf"], parentClass := ["odrl:Asset"] },
  { sec := "3.5.1", name := "odrl:target", label := "Target", domain := ["odrl:Policy", "odrl:Rule"], range := ["odrl:Asset"], parentProperty := ["odrl:relation"] },
  { sec := "3.5.2", name := "odrl:hasPolicy", label := "Target Policy", domain := ["odrl:Asset"], range := ["odrl:Policy"] },
  { sec := "3.6.1", name := "odrl:Party", label := "Party", subClasses := ["odrl:PartyCollection"], properties := ["odrl:assigneeOf", "odrl:assignerOf", "odrl:partOf", "odrl:uid"], inRangeOf := ["odrl:function", "odrl:assignee", "odrl:assigner"], parentClass := ["schema:Organization", "schema:Person", "vcard:Agent", "vcard:Individual", "vcard:Organization", "foaf:Agent", "foaf:Organization", "foaf:Person"] },
  { sec := "3.6.2", name := "odrl:PartyCollection", label := "Party Collection", properties := ["odrl:source", "odrl:refinement"], inRangeOf := ["odrl:partOf"], parentClass := ["odrl:Party"] },
  { sec := "3.7.1", name := "odrl:assignee", label := "Assignee", domain := ["odrl:Policy", "odrl:Rule"], range := ["odrl:Party"], parentProperty := ["odrl:function"] },
  { sec := "3.7.2", name := "odrl:assigner", label := "Assigner", domain := ["odrl:Policy", "odrl:Rule"], range := ["odrl:Party"], parentProperty := ["odrl:function"] },
  { sec := "3.7.3", name := "odrl:assigneeOf", label := "Assignee Of", domain := ["odrl:Party"], range := ["odrl:Policy"] },
  { sec := "3.7.4", name := "odrl:assignerOf", label := "Assigner Of", domain := ["odrl:Party"], range := ["odrl:Policy"] },
  { sec := "3.8.1", name := "odrl:partOf", label := "Part Of", domain := ["odrl:Asset", "odrl:Party"], range := ["odrl:AssetCollection", "odrl:PartyCollection"] },
  { sec := "3.8.2", name := "odrl:source", label := "Source", domain := ["odrl:AssetCollection", "odrl:PartyCollection"] },
  { sec := "3.9.1", name := "odrl:Permission", label := "Permission", properties := ["odrl:duty"], inRangeOf := ["odrl:permission"], parentClass := ["odrl:Rule"], disjoint := ["odrl:Duty", "odrl:Prohibition"] },
  { sec := "3.9.2", name := "odrl:permission", label := "Has Permission", domain := ["odrl:Policy"], range := ["odrl:Permission"] },
  { sec := "3.10.1", name := "odrl:Prohibition", label := "Prohibition", properties := ["odrl:remedy"], inRangeOf := ["odrl:prohibition"], parentClass := ["odrl:Rule"], disjoint := ["odrl:Duty", "odrl:Permission"] },
  { sec := "3.10.2", name := "odrl:prohibition", label := "Has Prohibition", domain := ["odrl:Policy"], range := ["odrl:Prohibition"] },
  { sec := "3.11.1", name := "odrl:Action", label := "Action", properties := ["odrl:includedIn", "odrl:implies", "odrl:refinement"], inRangeOf := ["odrl:includedIn", "odrl:implies", "odrl:action"], parentClass := ["schema:Action"], instances := ["odrl:Attribution", "odrl:CommericalUse", "odrl:DerivativeWorks", "odrl:Distribution", "odrl:Notice", "odrl:Reproduction", "odrl:ShareAlike", "odrl:Sharing", "odrl:SourceCode", "odrl:acceptTracking", "odrl:adHocShare", "odrl:aggregate", "odrl:annotate", "odrl:anonymize", "odrl:append", "odrl:appendTo", "odrl:archive", "odrl:attachPolicy", "odrl:attachSource", "odrl:attribute", "odrl:commercialize", "odrl:compensate", "odrl:concurrentUse", "odrl:copy", "odrl:delete", "odrl:derive", "odrl:digitize", "odrl:display", "odrl:distribute", "odrl:ensureExclusivity", "odrl:execute", "odrl:export", "odrl:extract", "odrl:extractChar", "odrl:extractPage", "odrl:extractWord", "odrl:give", "odrl:grantUse", "odrl:include", "odrl:index", "odrl:inform", "odrl:install", "odrl:lease", "odrl:lend", "odrl:license", "odrl:modify", "odrl:move", "odrl:nextPolicy", "odrl:obtainConsent", "odrl:pay", "odrl:play", "odrl:present", "odrl:preview", "odrl:print", "odrl:read", "odrl:reproduce", "odrl:reviewPolicy", "odrl:secondaryUse", "odrl:sell", "odrl:share", "odrl:shareAlike", "odrl:stream", "odrl:synchronize", "odrl:textToSpeech", "odrl:transfer", "odrl:transform", "odrl:translate", "odrl:uninstall", "odrl:use", "odrl:watermark", "odrl:write", "odrl:writeTo"] },
  { sec := "3.11.2", name := "odrl:action", label := "Has Action", domain := ["odrl:Policy", "odrl:Rule"], range := ["odrl:Action"] },
  { sec := "3.11.3", name := "odrl:includedIn", label := "Included In", domain := ["odrl:Action"], range := ["odrl:Action"] },
  { sec := "3.11.4", name := "odrl:implies", label := "Implies", domain := ["odrl:Action"], range := ["odrl:Action"] },
  { sec := "3.12.1", name := "odrl:use", label := "Use", includedBy := ["odrl:Attribution", "odrl:CommericalUse", "odrl:DerivativeWorks", "odrl:Distribution", "odrl:Notice", "odrl:Reproduction", "odrl:ShareAlike", "odrl:Sharing", "odrl:SourceCode", "odrl:acceptTracking", "odrl:aggregate", "odrl:annotate", "odrl:anonymize", "odrl:archive", "odrl:attribute", "odrl:compensate", "odrl:concurrentUse", "odrl:delete", "odrl:derive", "odrl:digitize", "odrl:distribute", "odrl:ensureExclusivity", "odrl:execute", "odrl:grantUse", "odrl:include", "odrl:index", "odrl:inform", "odrl:install", "odrl:modify", "odrl:move", "odrl:nextPolicy", "odrl:obtainConsent", "odrl:play", "odrl:present", "odrl:print", "odrl:read", "odrl:reproduce", "odrl:reviewPolicy", "odrl:stream", "odrl:synchronize", "odrl:textToSpeech", "odrl:transform", "odrl:translate", "odrl:uninstall", "odrl:watermark"], cls := "odrl:Action" },
  { sec := "3.12.2", name := "odrl:transfer", label := "Transfer Ownership", includedBy := ["odrl:give", "odrl:sell"], cls := "odrl:Action" },
  { sec := "3.13.1", name := "odrl:Duty", label := "Duty", properties := ["odrl:consequence"], inRangeOf := ["odrl:duty", "odrl:obligation", "odrl:consequence", "odrl:remedy"], parentClass := ["odrl:Rule"], disjoint := ["odrl:Permission", "odrl:Prohibition"] },
  { sec := "3.13.2", name := "odrl:obligation", label := "Obligation", domain := ["odrl:Policy"], range := ["odrl:Duty"] },
  { sec := "3.13.3", name := "odrl:duty", label := "Has Duty", domain := ["odrl:Permission"], range := ["odrl:Duty"] },
  { sec := "3.13.4", name := "odrl:consequence", label := "Consequence", domain := ["odrl:Duty"], range := ["odrl:Duty"], parentProperty := ["odrl:failure"] },
  { sec := "3.13.5", name := "odrl:remedy", label := "Remedy", domain := ["odrl:Prohibition"], range := ["odrl:Duty"], parentProperty := ["odrl:failure"] },
  { sec := "3.14.1", name := "odrl:Constraint", label := "Constraint", properties := ["odrl:unit", "odrl:dataType", "odrl:operator", "odrl:rightOperand", "odrl:rightOperandReference", "odrl:leftOperand", "odrl:status", "odrl:uid"], inRangeOf := ["odrl:constraint", "odrl:refinement"] },
  { sec := "3.14.2", name := "odrl:constraint", label := "Has Constraint", domain := ["odrl:Policy", "odrl:Rule"], range := ["odrl:Constraint", "odrl:LogicalConstraint"] },
  { sec := "3.14.3", name := "odrl:refinement", label := "Refinement", domain := ["odrl:Action", "odrl:AssetCollection", "odrl:PartyCollection"], range := ["odrl:Constraint", "odrl:LogicalConstraint"] },
  { sec := "3.14.4", name := "odrl:Operator", label := "Operator", inRangeOf := ["odrl:operator"], instances := ["odrl:eq", "odrl:gt", "odrl:gteq", "odrl:hasPart", "odrl:isA", "odrl:isAllOf", "odrl:isAnyOf", "odrl:isNoneOf", "odrl:isPartOf", "odrl:lt", "odrl:lteq", "odrl:neq"] },
  { sec := "3.14.5", name := "odrl:operator", label := "Has Operator", domain := ["odrl:Constraint"], range := ["odrl:Operator"] },
  { sec := "3.14.6", name := "odrl:RightOperand", label := "Right Operand", inRangeOf := ["odrl:rightOperand"], instances := ["odrl:policyUsage"] },
  { sec := "3.14.7", name := "odrl:rightOperand", label := "Has Right Operand", domain := ["odrl:Constraint"], range := ["rdfs:Literal", "xsd:anyURI", "odrl:RightOperand"] },
  { sec := "3.14.8", name := "odrl:rightOperandReference", label := "Has Right Operand Reference", domain := ["odrl:Constraint"] },
  { sec := "3.14.9", name := "odrl:LeftOperand", label := "Left Operand", inRangeOf := ["odrl:leftOperand"], instances := ["odrl:absolutePosition", "odrl:absoluteSize", "odrl:absoluteSpatialPosition", "odrl:absoluteTemporalPosition", "odrl:count", "odrl:dateTime", "odrl:delayPeriod", "odrl:deliveryChannel", "odrl:device", "odrl:elapsedTime", "odrl:event", "odrl:fileFormat", "odrl:industry", "odrl:language", "odrl:media", "odrl:meteredTime", "odrl:payAmount", "odrl:percentage", "odrl:product", "odrl:purpose", "odrl:recipient", "odrl:relativePosition", "odrl:relativeSize", "odrl:relativeSpatialPosition", "odrl:relativeTemporalPosition", "odrl:resolution", "odrl:spatial", "odrl:spatialCoordinates", "odrl:system", "odrl:systemDevice", "odrl:timeInterval", "odrl:unitOfCount", "odrl:version", "odrl:virtualLocation"] },
  { sec := "3.14.10", name := "odrl:leftOperand", label := "Has Left Operand", domain := ["odrl:Constraint"], range := ["odrl:LeftOperand"] },
  { sec := "3.14.11", name := "odrl:unit", label := "Unit", domain := ["odrl:Constraint"] },
  { sec := "3.14.12", name := "odrl:dataType", label := "Datatype", domain := ["odrl:Constraint"], range := ["rdfs:Datatype"] },
  { sec := "3.14.13", name := "odrl:status", label := "Status", domain := ["odrl:Constraint"] },
  { sec := "3.15.1", name := "odrl:LogicalConstraint", label := "Logical Constraint", properties := ["odrl:operand", "odrl:uid"], inRangeOf := ["odrl:constraint", "odrl:refinement"] },
  { sec := "3.15.2", name := "odrl:operand", label := "Operand", domain := ["odrl:LogicalConstraint"], subProperties := ["odrl:and", "odrl:andSequence", "odrl:or", "odrl:xone"] },
  { sec := "3.16.1", name := "odrl:eq", label := "Equal to", cls := "odrl:Operator" },
  { sec := "3.16.2", name := "odrl:gt", label := "Greater than", cls := "odrl:Operator" },
  { sec := "3.16.3", name := "odrl:gteq", label := "Greater than or equal to", cls := "odrl:Operator" },
  { sec := "3.16.4", name := "odrl:lt", label := "Less than", cls := "odrl:Operator" },
  { sec := "3.16.5", name := "odrl:lteq", label := "Less than or equal to", cls := "odrl:Operator" },
  { sec := "3.16.6", name := "odrl:neq", label := "Not equal to", cls := "odrl:Operator" },
  { sec := "3.16.7", name := "odrl:isA", label := "Is a", cls := "odrl:Operator" },
  { sec := "3.16.8", name := "odrl:hasPart", label := "Has part", cls := "odrl:Operator" },
  { sec := "3.16.9", name := "odrl:isPartOf", label := "Is part of", cls := "odrl:Operator" },
  { sec := "3.16.10", name := "odrl:isAllOf", label := "Is all of", cls := "odrl:Operator" },
  { sec := "3.16.11", name := "odrl:isAnyOf", label := "Is any of", cls := "odrl:Operator" },
  { sec := "3.16.12", name := "odrl:isNoneOf", label := "Is none of", cls := "odrl:Operator" },
  { sec := "3.17.1", name := "odrl:or", label := "Or", parentProperty := ["odrl:operand"] },
  { sec := "3.17.2", name := "odrl:xone", label := "Only One", parentProperty := ["odrl:operand"] },
  { sec := "3.17.3", name := "odrl:and", label := "And", parentProperty := ["odrl:operand"] },
  { sec := "3.17.4", name := "odrl:andSequence", label := "And Sequence", parentProperty := ["odrl:operand"] },
  { sec := "3.18.1", name := "odrl:ConflictTerm", label := "Conflict Strategy Preference", inRangeOf := ["odrl:conflict"], instances := ["odrl:invalid", "odrl:perm", "odrl:prohibit"] },
  { sec := "3.18.2", name := "odrl:conflict", label := "Handle Policy Conflicts", domain := ["odrl:Policy"], range := ["odrl:ConflictTerm"] },
  { sec := "3.18.3", name := "odrl:perm", label := "Prefer Permissions", cls := "odrl:ConflictTerm" },
  { sec := "3.18.4", name := "odrl:prohibit", label := "Prefer Prohibitions", cls := "odrl:ConflictTerm" },
  { sec := "3.18.5", name := "odrl:invalid", label := "Void Policy", cls := "odrl:ConflictTerm" },
  { sec := "4.1.1", name := "odrl:Assertion", label := "Assertion", parentClass := ["odrl:Policy"], disjoint := ["odrl:Offer", "odrl:Privacy", "odrl:Request", "odrl:Ticket"], commonSection := true },
  { sec := "4.1.2", name := "odrl:Privacy", label := "Privacy Policy", parentClass := ["odrl:Policy"], disjoint := ["odrl:Agreement", "odrl:Assertion", "odrl:Offer", "odrl:Request", "odrl:Ticket"], commonSection := true },
  { sec := "4.1.3", name := "odrl:Request", label := "Request", parentClass := ["odrl:Policy"], disjoint := ["odrl:Agreement", "odrl:Assertion", "odrl:Offer", "odrl:Privacy", "odrl:Ticket"], commonSection := true },
  { sec := "4.1.4", name := "odrl:Ticket", label := "Ticket", parentClass := ["odrl:Policy"], disjoint := ["odrl:Agreement", "odrl:Assertion", "odrl:Offer", "odrl:Privacy", "odrl:Request"], commonSection := true },
  { sec := "4.2.1", name := "odrl:output", label := "Output", domain := ["odrl:Rule"], range := ["odrl:Asset"], parentProperty := ["odrl:relation"], commonSection := true },
  { sec := "4.3.1", name := "odrl:attributedParty", label := "Attributed Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.2", name := "odrl:attributingParty", label := "Attributing Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.3", name := "odrl:compensatedParty", label := "Compensated Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.4", name := "odrl:compensatingParty", label := "Compensating Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.5", name := "odrl:consentingParty", label := "Consenting Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.6", name := "odrl:consentedParty", label := "Consented Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.7", name := "odrl:contractingParty", label := "Contracting Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.8", name := "odrl:contractedParty", label := "Contracted Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.9", name := "odrl:informedParty", label := "Informed Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.10", name := "odrl:informingParty", label := "Informing Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.11", name := "odrl:trackingParty", label := "Tracking Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.3.12", name := "odrl:trackedParty", label := "Tracked Party", parentProperty := ["odrl:function"], commonSection := true },
  { sec := "4.4.1", name := "odrl:acceptTracking", label := "Accept Tracking", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.2", name := "odrl:aggregate", label := "Aggregate", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.3", name := "odrl:annotate", label := "Annotate", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.4", name := "odrl:anonymize", label := "Anonymize", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.5", name := "odrl:archive", label := "Archive", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.6", name := "odrl:attribute", label := "Attribute", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.7", name := "cc:Attribution", label := "Attribution", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.8", name := "cc:CommericalUse", label := "Commercial Use", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.9", name := "odrl:compensate", label := "Compensate", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.10", name := "odrl:concurrentUse", label := "Concurrent Use", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.11", name := "odrl:delete", label := "Delete", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.12", name := "odrl:derive", label := "Derive", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.13", name := "cc:DerivativeWorks", label := "Derivative Works", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.14", name := "odrl:digitize", label := "Digitize", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.15", name := "odrl:display", label := "Display", includedIn := ["odrl:play"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.16", name := "odrl:distribute", label := "Distribute", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.17", name := "cc:Distribution", label := "Distribution", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.18", name := "odrl:ensureExclusivity", label := "Ensure Exclusivity", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.19", name := "odrl:execute", label := "Execute", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.20", name := "odrl:extract", label := "Extract", includedIn := ["odrl:reproduce"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.21", name := "odrl:give", label := "Give", includedIn := ["odrl:transfer"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.22", name := "odrl:grantUse", label := "Grant Use", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.23", name := "odrl:include", label := "Include", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.24", name := "odrl:index", label := "Index", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.25", name := "odrl:inform", label := "Inform", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.26", name := "odrl:install", label := "Install", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.27", name := "odrl:modify", label := "Modify", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.28", name := "odrl:move", label := "Move", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.29", name := "odrl:nextPolicy", label := "Next Policy", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.30", name := "cc:Notice", label := "Notice", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.31", name := "odrl:obtainConsent", label := "Obtain Consent", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.32", name := "odrl:play", label := "Play", includedIn := ["odrl:use"], includedBy := ["odrl:display"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.33", name := "odrl:present", label := "Present", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.34", name := "odrl:print", label := "Print", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.35", name := "odrl:read", label := "Read", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.36", name := "odrl:reproduce", label := "Reproduce", includedIn := ["odrl:use"], includedBy := ["odrl:extract"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.37", name := "cc:Reproduction", label := "Reproduction", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.38", name := "odrl:reviewPolicy", label := "Review Policy", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.39", name := "odrl:sell", label := "Sell", includedIn := ["odrl:transfer"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.40", name := "cc:ShareAlike", label := "Share Alike", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.41", name := "cc:Sharing", label := "Sharing", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.42", name := "cc:SourceCode", label := "Source Code", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.43", name := "odrl:stream", label := "Stream", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.44", name := "odrl:synchronize", label := "Synchronize", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.45", name := "odrl:textToSpeech", label := "Text-to-speech", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.46", name := "odrl:transform", label := "Transform", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.47", name := "odrl:translate", label := "Translate", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.48", name := "odrl:uninstall", label := "Uninstall", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.4.49", name := "odrl:watermark", label := "Watermark", includedIn := ["odrl:use"], cls := "odrl:Action", commonSection := true },
  { sec := "4.5.1", name := "odrl:absolutePosition", label := "Absolute Asset Position", narrower := ["odrl:absoluteSpatialPosition", "odrl:absoluteTemporalPosition"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.2", name := "odrl:absoluteSpatialPosition", label := "Absolute Spatial Asset Position", broader := ["odrl:absolutePosition"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.3", name := "odrl:absoluteTemporalPosition", label := "Absolute Temporal Asset Position", broader := ["odrl:absolutePosition"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.4", name := "odrl:absoluteSize", label := "Absolute Asset Size", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.5", name := "odrl:count", label := "Count", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.6", name := "odrl:dateTime", label := "Datetime", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.7", name := "odrl:delayPeriod", label := "Delay Period", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.8", name := "odrl:deliveryChannel", label := "Delivery Channel", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.9", name := "odrl:elapsedTime", label := "Elapsed Time", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.10", name := "odrl:event", label := "Event", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.11", name := "odrl:fileFormat", label := "File Format", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.12", name := "odrl:industry", label := "Industry Context", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.13", name := "odrl:language", label := "Language", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.14", name := "odrl:media", label := "Media Context", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.15", name := "odrl:meteredTime", label := "Metered Time", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.16", name := "odrl:payAmount", label := "Payment Amount", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.17", name := "odrl:percentage", label := "Asset Percentage", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.18", name := "odrl:product", label := "Product Context", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.19", name := "odrl:purpose", label := "Purpose", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.20", name := "odrl:recipient", label := "Recipient", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.21", name := "odrl:relativePosition", label := "Relative Asset Position", narrower := ["odrl:relativeSpatialPosition", "odrl:relativeTemporalPosition"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.22", name := "odrl:relativeSpatialPosition", label := "Relative Spatial Asset Position", broader := ["odrl:relativePosition"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.23", name := "odrl:relativeTemporalPosition", label := "Relative Temporal Asset Position", broader := ["odrl:relativePosition"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.24", name := "odrl:relativeSize", label := "Relative Asset Size", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.25", name := "odrl:resolution", label := "Rendition Resolution", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.26", name := "odrl:spatial", label := "Geospatial Named Area", narrower := ["odrl:spatialCoordinates"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.27", name := "odrl:spatialCoordinates", label := "Geospatial Coordinates", broader := ["odrl:spatial"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.28", name := "odrl:systemDevice", label := "System Device", equivalent := ["odrl:device", "odrl:system"], cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.29", name := "odrl:timeInterval", label := "Recurring Time Interval", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.30", name := "odrl:unitOfCount", label := "Unit Of Count", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.31", name := "odrl:version", label := "Version", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.5.32", name := "odrl:virtualLocation", label := "Virtual IT Communication Location", cls := "odrl:LeftOperand", commonSection := true },
  { sec := "4.6.1", name := "odrl:policyUsage", label := "Policy Rule Usage", cls := "odrl:RightOperand", commonSection := true }
]

end Owl2Verify.SemWeb.Full.Odrl
