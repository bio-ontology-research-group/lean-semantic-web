import Owl2Verify.SemWeb.Full.WebAnnotation.Graph
/-!
# Validity of an annotation: the clauses of the model

Every MUST / MUST NOT / SHOULD cardinality and typing clause of the Web Annotation Data Model
(Sections 3 to 5) as data (`rows`, `exactTypeRoles`, `litRules`, ...) plus one interpreter (`walk`)
that runs over a *view* of a resource: the same code is instantiated on the JSON shape (`Json`)
and on the RDF graph (`Term` in a `Graph`), so that the two validity checks of this module
(`checkJson`, `checkGraph`) differ only in how a resource exposes its type, id and attributes.

Modelling notes
* "MAY have exactly 1" (used by the model for `processingLanguage`, `textDirection`, `canonical`,
  `modified`, `generated`, `styleClass`...) is read as "at most 1" (MUST NOT have more).
* "External Web Resource" is a body or target (or source) that is not classified as textual body,
  choice, specific resource or one of the proposed set classes; a node with `rdf:value` and
  no class is taken to be a textual body missing its class, a node with `oa:hasSource` and no class
  a specific resource missing its class.
* SHOULD clauses on described properties (format, language, name, nickname) apply only to resources
  that carry some description (`bare` = nothing known but the IRI), because a body that is just an
  IRI (Model Example 1) is the model's own simplest case.
* Issues carry no node identity; the lists returned are duplicate-free.
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-- The roles a resource plays; several can hold at once. -/
inductive Role where
  | annotation | body | target | ext | textual | choice | specific
  | agent | audience
  | fragSel | cssSel | xpathSel | tqSel | tpSel | dpSel | svgSel | rangeSel
  | timeState | httpState | style
  | collection | page
  | composite | list | independents
  deriving DecidableEq, Repr

/-- Name of a role, used in the `who` field of an issue. -/
def Role.name : Role → String
  | .annotation => "Annotation" | .body => "Body" | .target => "Target"
  | .ext => "ExternalWebResource" | .textual => "TextualBody" | .choice => "Choice"
  | .specific => "SpecificResource" | .agent => "Agent" | .audience => "Audience"
  | .fragSel => "FragmentSelector" | .cssSel => "CssSelector" | .xpathSel => "XPathSelector"
  | .tqSel => "TextQuoteSelector" | .tpSel => "TextPositionSelector"
  | .dpSel => "DataPositionSelector" | .svgSel => "SvgSelector" | .rangeSel => "RangeSelector"
  | .timeState => "TimeState" | .httpState => "HttpRequestState" | .style => "Style"
  | .collection => "AnnotationCollection" | .page => "AnnotationPage"
  | .composite => "Composite" | .list => "List" | .independents => "Independents"

/-- How a resource was reached from its parent. -/
inductive Ctx where
  | annotation | body | target | source | choiceItem | agent | audience | selOrState | style
  | page | collection | plain
  deriving DecidableEq, Repr

/-! ### Predicate IRIs used by the clauses -/

def pId : String := "@id"
def pHasBody : String := oa "hasBody"
def pHasTarget : String := oa "hasTarget"
def pBodyValue : String := oa "bodyValue"
def pMotivatedBy : String := oa "motivatedBy"
def pHasPurpose : String := oa "hasPurpose"
def pStyledBy : String := oa "styledBy"
def pHasSource : String := oa "hasSource"
def pHasSelector : String := oa "hasSelector"
def pHasState : String := oa "hasState"
def pHasStart : String := oa "hasStartSelector"
def pHasEnd : String := oa "hasEndSelector"
def pRefinedBy : String := oa "refinedBy"
def pStart : String := oa "start"
def pEnd : String := oa "end"
def pExact : String := oa "exact"
def pPrefix : String := oa "prefix"
def pSuffix : String := oa "suffix"
def pSourceDate : String := oa "sourceDate"
def pSourceDateStart : String := oa "sourceDateStart"
def pSourceDateEnd : String := oa "sourceDateEnd"
def pCached : String := oa "cachedSource"
def pStyleClass : String := oa "styleClass"
def pCanonical : String := oa "canonical"
def pVia : String := oa "via"
def pTextDirection : String := oa "textDirection"
def pProcessingLanguage : String := oa "processingLanguage"
def pCreator : String := dcterms "creator"
def pCreated : String := dcterms "created"
def pIssued : String := dcterms "issued"
def pModified : String := dcterms "modified"
def pRights : String := dcterms "rights"
def pConformsTo : String := dcterms "conformsTo"
def pFormat : String := dce "format"
def pLanguage : String := dce "language"
def pGenerator : String := asv "generator"
def pItems : String := asv "items"
def pFirst : String := asv "first"
def pLast : String := asv "last"
def pNext : String := asv "next"
def pPrev : String := asv "prev"
def pPartOf : String := asv "partOf"
def pStartIndex : String := asv "startIndex"
def pTotalItems : String := asv "totalItems"
def pName : String := foaf "name"
def pNick : String := foaf "nick"
def pMbox : String := foaf "mbox"
def pLabel : String := rdfsv "label"
def pAudience : String := schemaorg "audience"
def pHasScope : String := oa "hasScope"
def pRenderedVia : String := oa "renderedVia"

/-! ### Classes -/
def cAnnotation : String := oa "Annotation"
def cTextualBody : String := oa "TextualBody"
def cChoice : String := oa "Choice"
def cSpecific : String := oa "SpecificResource"
def cFragment : String := oa "FragmentSelector"
def cCss : String := oa "CssSelector"
def cXPath : String := oa "XPathSelector"
def cTextQuote : String := oa "TextQuoteSelector"
def cTextPosition : String := oa "TextPositionSelector"
def cDataPosition : String := oa "DataPositionSelector"
def cSvg : String := oa "SvgSelector"
def cRange : String := oa "RangeSelector"
def cTimeState : String := oa "TimeState"
def cHttpState : String := oa "HttpRequestState"
def cCssStyle : String := oa "CssStyle"
def cCollection : String := asv "OrderedCollection"
def cPage : String := asv "OrderedCollectionPage"
def cPerson : String := foaf "Person"
def cOrganization : String := foaf "Organization"
def cApplication : String := asv "Application"
def cComposite : String := oa "Composite"
def cList : String := oa "List"
def cIndependents : String := oa "Independents"

/-- One cardinality clause: for resources playing one of `roles`, the number of values of `pred`
(`"@id"` for the identifying IRI) must be at least `min` (violation has severity `minSev`) and at
most `max` (severity `maxSev`). `desc`: only for resources that carry a description. -/
structure Row where
  roles : List Role
  pred : String
  min : Nat
  minSev : Sev
  max : Option Nat
  maxSev : Sev
  sec : String
  desc : Bool

/-- Row constructor. -/
def R (roles : List Role) (pred : String) (mn : Nat) (ms : Sev) (mx : Option Nat) (xs : Sev)
    (sec : String) (desc : Bool := false) : Row := ⟨roles, pred, mn, ms, mx, xs, sec, desc⟩

/-- Every cardinality clause of the model, in document order (Section 3.1 to 5.2). -/
def rows : List Row := [
  -- 3.1 Annotations
  R [.annotation] pId 1 .must (some 1) .must "3.1",           -- "exactly 1 IRI that identifies it"
  R [.annotation] pHasBody 1 .should none .must "3.1",        -- "SHOULD be 1 or more body relationships ... MAY be 0"
  R [.annotation] pHasTarget 1 .must none .must "3.1",        -- "MUST be 1 or more target relationships"
  -- 3.2.1 External Web Resources
  R [.ext] pId 1 .must (some 1) .must "3.2.1",                -- "MUST have exactly 1 id"
  R [.ext, .textual] pFormat 1 .should none .must "3.2.1" true,
  R [.ext, .textual] pLanguage 1 .should none .must "3.2.1" true,
  R [.ext, .textual] pProcessingLanguage 0 .must (some 1) .must "3.2.1",
  R [.ext, .textual] pTextDirection 0 .must (some 1) .must "3.2.1",
  -- 3.2.4 Embedded Textual Body
  R [.textual] pId 0 .must (some 1) .must "3.2.4",            -- "MAY have exactly 1 IRI"
  R [.textual] rdfValue 1 .must (some 1) .must "3.2.4",       -- "MUST be exactly 1 value"
  -- 3.2.5 String Body
  R [.annotation] pBodyValue 0 .must (some 1) .must "3.2.5",
  -- 3.2.7 Choice
  R [.choice] pId 0 .must (some 1) .must "3.2.7",
  -- 3.3.1 Lifecycle information
  R [.annotation, .body] pCreator 1 .should none .must "3.3.1",
  R [.annotation, .body] pCreated 1 .should (some 1) .must "3.3.1",
  R [.annotation] pIssued 0 .must (some 1) .must "3.3.1",
  R [.annotation, .body] pModified 0 .must (some 1) .must "3.3.1",
  -- 3.3.2 Agents
  R [.agent] pId 1 .should (some 1) .must "3.3.2",
  R [.agent] pName 1 .should none .must "3.3.2" true,
  R [.agent] pNick 1 .should (some 1) .should "3.3.2" true,
  -- 3.3.3 Intended audience
  R [.audience] pId 0 .must (some 1) .must "3.3.3",
  -- 3.3.5 Motivation and purpose
  R [.annotation] pMotivatedBy 1 .should none .must "3.3.5",
  -- 3.3.7 Other identities
  R [.annotation, .body, .target] pCanonical 0 .must (some 1) .must "3.3.7",
  -- 4 Specific resources
  R [.specific] pId 0 .must (some 1) .must "4",
  R [.specific] pHasSource 1 .must (some 1) .must "4",
  -- 4.2.1 Fragment Selector
  R [.fragSel] rdfValue 1 .must (some 1) .must "4.2.1",
  R [.fragSel] pConformsTo 1 .should (some 1) .must "4.2.1",
  -- 4.2.2 CSS Selector, 4.2.3 XPath Selector
  R [.cssSel] rdfValue 1 .must (some 1) .must "4.2.2",
  R [.xpathSel] rdfValue 1 .must (some 1) .must "4.2.3",
  -- 4.2.4 Text Quote Selector
  R [.tqSel] pExact 1 .must (some 1) .must "4.2.4",
  R [.tqSel] pPrefix 1 .should (some 1) .must "4.2.4",
  R [.tqSel] pSuffix 1 .should (some 1) .must "4.2.4",
  -- 4.2.5 Text Position Selector, 4.2.6 Data Position Selector
  R [.tpSel] pStart 1 .must (some 1) .must "4.2.5",
  R [.tpSel] pEnd 1 .must (some 1) .must "4.2.5",
  R [.dpSel] pStart 1 .must (some 1) .must "4.2.6",
  R [.dpSel] pEnd 1 .must (some 1) .must "4.2.6",
  -- 4.2.7 SVG Selector
  R [.svgSel] rdfValue 0 .must (some 1) .must "4.2.7",
  -- 4.2.8 Range Selector
  R [.rangeSel] pHasStart 1 .must (some 1) .must "4.2.8",
  R [.rangeSel] pHasEnd 1 .must (some 1) .must "4.2.8",
  -- 4.3.1 Time State
  R [.timeState] pSourceDateStart 0 .must (some 1) .must "4.3.1",
  R [.timeState] pSourceDateEnd 0 .must (some 1) .must "4.3.1",
  -- 4.3.2 Request Header State
  R [.httpState] rdfValue 1 .must (some 1) .must "4.3.2",
  -- 4.4 Styles
  R [.annotation] pStyledBy 0 .must (some 1) .must "4.4",
  -- 5.1 Annotation Collection
  R [.collection] pId 1 .must (some 1) .must "5.1",
  R [.collection] pLabel 1 .should none .must "5.1",
  R [.collection] pTotalItems 1 .should (some 1) .must "5.1",
  -- 5.2 Annotation Page
  R [.page] pId 1 .must (some 1) .must "5.2",
  R [.page] pPartOf 1 .should (some 1) .should "5.2",
  R [.page] pItems 1 .must none .must "5.2",
  R [.page] pStartIndex 1 .should (some 1) .must "5.2",
  -- D (non-normative): proposed set classes
  R [.composite, .list, .independents] pId 0 .must (some 1) .must "D"]

/-- Roles whose resources MUST have exactly one `type`, namely their own class
(Model 3.2.7, 4.2.1 to 4.2.8, 4.3.1, 4.3.2, and the proposed model of Appendix D: "The set MUST
have exactly 1 type class, taken from the options below", added in the completion pass). -/
def exactTypeRoles : List (Role × String × String) := [
  (.choice, cChoice, "3.2.7"), (.fragSel, cFragment, "4.2.1"), (.cssSel, cCss, "4.2.2"),
  (.xpathSel, cXPath, "4.2.3"), (.tqSel, cTextQuote, "4.2.4"), (.tpSel, cTextPosition, "4.2.5"),
  (.dpSel, cDataPosition, "4.2.6"), (.svgSel, cSvg, "4.2.7"), (.rangeSel, cRange, "4.2.8"),
  (.timeState, cTimeState, "4.3.1"), (.httpState, cHttpState, "4.3.2"),
  (.composite, cComposite, "D"), (.list, cList, "D"), (.independents, cIndependents, "D")]

/-- The role a class name gives (type-driven roles). -/
def classRole : String → Option Role
  | s =>
    if s == cAnnotation then some .annotation
    else if s == cTextualBody then some .textual
    else if s == cChoice then some .choice
    else if s == cSpecific then some .specific
    else if s == cFragment then some .fragSel
    else if s == cCss then some .cssSel
    else if s == cXPath then some .xpathSel
    else if s == cTextQuote then some .tqSel
    else if s == cTextPosition then some .tpSel
    else if s == cDataPosition then some .dpSel
    else if s == cSvg then some .svgSel
    else if s == cRange then some .rangeSel
    else if s == cTimeState then some .timeState
    else if s == cHttpState then some .httpState
    else if s == cCollection then some .collection
    else if s == cPage then some .page
    else if s == cPerson || s == cOrganization || s == cApplication then some .agent
    else if s == cComposite then some .composite
    else if s == cList then some .list
    else if s == cIndependents then some .independents
    else none

/-- What a literal must be: a `LitCheck` per predicate (datatype and lexical form). -/
inductive LitCheck where
  | dateTimeZ        -- xsd:dateTime, UTC, "Z"
  | nonNegInt        -- xsd:nonNegativeInteger
  | xsdString        -- xsd:string, no language tag
  | mediaType        -- RFC 6838 (parameter)
  | bcp47            -- BCP 47 (parameter)
  deriving DecidableEq, Repr

/-- Literal clauses: predicate, check, severity, section. -/
def litRules : List (String × LitCheck × Sev × String) := [
  (pBodyValue, .xsdString, .must, "3.2.5"),
  (pFormat, .mediaType, .should, "3.2.1"),
  (pLanguage, .bcp47, .should, "3.2.1"),
  (pProcessingLanguage, .bcp47, .should, "3.2.1"),
  (pCreated, .dateTimeZ, .must, "3.3.1"),
  (pIssued, .dateTimeZ, .must, "3.3.1"),
  (pModified, .dateTimeZ, .must, "3.3.1"),
  (pExact, .xsdString, .must, "4.2.4"),
  (pPrefix, .xsdString, .must, "4.2.4"),
  (pSuffix, .xsdString, .must, "4.2.4"),
  (pStart, .nonNegInt, .must, "4.2.5"),
  (pEnd, .nonNegInt, .must, "4.2.5"),
  (pSourceDate, .dateTimeZ, .must, "4.3.1"),
  (pSourceDateStart, .dateTimeZ, .must, "4.3.1"),
  (pSourceDateEnd, .dateTimeZ, .must, "4.3.1"),
  (pStyleClass, .xsdString, .must, "4.4"),
  (pLabel, .xsdString, .must, "5.1"),
  (pTotalItems, .nonNegInt, .must, "5.1"),
  (pStartIndex, .nonNegInt, .must, "5.2")]

/-- Does a literal satisfy a check? -/
def litOk (P : Params) : LitCheck → String → String → Option String → Bool
  | .dateTimeZ, lex, dt, lang => dt == xsd "dateTime" && lang.isNone && isUtcDateTime lex
  | .nonNegInt, lex, dt, lang => dt == xsd "nonNegativeInteger" && lang.isNone && isNonNegInteger lex
  | .xsdString, _, dt, lang => dt == xsd "string" && lang.isNone
  | .mediaType, lex, _, _ => P.isMediaType lex
  | .bcp47, lex, _, _ => P.isBcp47 lex

/-- Predicates whose values the model calls Relationships (Model 1.4: an IRI, or an object). -/
def relationshipPreds : List String :=
  ((modelKeys.filter (fun p => p.2 == .relationship)).map (·.1)).filterMap keyPred

/-- Predicates whose values the model calls Properties (Model 1.4: a literal, not an object). -/
def propertyPreds : List String :=
  ((modelKeys.filter (fun p => p.2 == .property)).map (·.1)).filterMap keyPred

/-- Relationship values that must be IRIs (Model 3.3.6: "the value MUST be an IRI"; 3.3.7). -/
def iriValuedPreds : List (String × String) := [
  (pRights, "3.3.6"), (pCanonical, "3.3.7"), (pVia, "3.3.7")]

/-- The three text directions (Model 3.2.1). -/
def directions : List String := [oa "ltrDirection", oa "rtlDirection", oa "autoDirection"]

/-- The agent classes of Model 3.3.2. -/
def agentClasses : List String := [cPerson, cOrganization, cApplication]

end Owl2Verify.SemWeb.Full.WebAnnotation
