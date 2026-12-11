/-
RDFa Core 1.1 - Third Edition, part 2: the processing model (section 7): the evaluation
context and local values (7.2), chaining and incomplete triples (7.3), the full Sequence of
section 7.5 (steps 1 to 14, including list mappings and @inlist), the processor graph
(7.6, 7.6.1, 7.6.2) and processor conformance (4.1).

The Sequence is an executable function from an abstract DOM tree to an output graph and a
processor graph. Fresh blank nodes, the heap of list mappings and the heap of lists are kept
in a state monad.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Syntax
import Owl2Verify.SemWeb.Full.Rdfa.Xsd

namespace Owl2Verify.SemWeb.Full.Rdfa

/-! ## Lists and list mappings (section 7.2, 7.5 steps 8-12 and 14)

§7.5 step 1: "the list mapping is set to (a reference of) the list mapping from the
evaluation context". List mappings and lists are shared, mutable objects: a mapping added
in a child that shares its parent's list mapping is visible to the parent, and §7.5 step 14
tests whether "the equivalent list does not exist in the evaluation context". They are
therefore modelled as references into two heaps. -/

/-- Reference to a list mapping (an entry of `ProcState.maps`). -/
abbrev MapId := Nat
/-- Reference to a list (an entry of `ProcState.lists`). -/
abbrev ListId := Nat

/-- §7.2 "A list of incomplete triples. A triple can be incomplete when no object resource is
provided alongside a predicate that requires a resource (i.e., @rel or @rev)." §7.5 step 10:
an incomplete triple has a predicate and a direction (`forward`/`reverse`), or a list and
direction `none`. -/
inductive Incomplete where
  /-- "list: list from local list mapping for this IRI; direction: none" -/
  | list (l : ListId)
  /-- "predicate: full IRI; direction: forward" -/
  | forward (p : Resource)
  /-- "predicate: full IRI; direction: reverse" -/
  | reverse (p : Resource)
  deriving DecidableEq, Repr

/-- §7.2 Evaluation Context: "base", "parent subject", "parent object", "A list of current,
in-scope IRI mappings", "A list of incomplete triples", "A list mapping that associates IRIs
with lists", "The language", "The term mappings", "The default vocabulary". -/
structure EvalContext where
  base : IRI
  parentSubject : Resource
  parentObject : Option Resource
  iriMappings : List (Str × IRI)
  incomplete : List Incomplete
  listMapping : MapId
  language : Option Str
  termMappings : List (Str × IRI)
  defaultVocab : Option IRI

/-- §7.2 locally scoped values: "local list of IRI mappings", "local list of incomplete
triples" (initialised to null, `none`), "language value", "skip element flag", "new
subject", "current property value" (computed in step 11, not stored), "current object
resource", "typed resource", "local term mappings", "local list mapping", "local default
vocabulary". (The "recurse flag" of earlier drafts is commented out of the Recommendation and
is not modelled.) -/
structure Local where
  skip : Bool
  newSubject : Option Resource
  currentObject : Option Resource
  typedResource : Option Resource
  iriMappings : List (Str × IRI)
  incomplete : Option (List Incomplete)
  listMapping : MapId
  language : Option Str
  termMappings : List (Str × IRI)
  defaultVocab : Option IRI

/-- Processor state: the next fresh blank node number, the output graph (in reverse order of
generation), the processor messages, and the two heaps. -/
structure ProcState where
  nextBNode : Nat
  output : List Triple
  messages : List Message
  maps : List (List (Resource × ListId))
  lists : List (List Term)

abbrev M := StateM ProcState

/-- Run an action for each element of a list, in order. -/
def eachM {α : Type} (l : List α) (f : α → M Unit) : M Unit :=
  match l with
  | [] => pure ()
  | a :: as => do f a; eachM as f

/-- Emit a triple to the output graph. -/
def emit (s p : Resource) (o : Term) : M Unit :=
  modify fun st => { st with output := ⟨s, p, o⟩ :: st.output }

/-- "a newly created bnode" (§7.5 steps 5, 6, 10, 14). -/
def fresh : M Resource :=
  modifyGet fun st => (.bnode (.gen st.nextBNode), { st with nextBNode := st.nextBNode + 1 })

/-- `n` fresh bnodes, in order. -/
def freshN : Nat → M (List Resource)
  | 0 => pure []
  | n + 1 => do
    let b ← fresh
    let bs ← freshN n
    pure (b :: bs)

/-- Record processor messages. -/
def logMsgs (ms : List Message) : M Unit :=
  modify fun st => { st with messages := st.messages ++ ms }

/-- "a new, empty mapping" (§7.5 step 8). -/
def newMap : M MapId :=
  modifyGet fun st => (st.maps.length, { st with maps := st.maps ++ [[]] })

def getMap (m : MapId) : M (List (Resource × ListId)) := do
  let st ← get
  pure (st.maps.getD m [])

def setMap (m : MapId) (v : List (Resource × ListId)) : M Unit :=
  modify fun st => { st with maps := st.maps.set m v }

/-- "instantiate a new list" -/
def newList : M ListId :=
  modifyGet fun st => (st.lists.length, { st with lists := st.lists ++ [[]] })

/-- "if the local list mapping does not contain a list associated with the IRI, instantiate a
new list and add to local list mappings" (§7.5 steps 9, 10, 11). Returns the list. -/
def ensureList (m : MapId) (p : Resource) : M ListId := do
  let mp ← getMap m
  match mp.lookup p with
  | some l => pure l
  | none =>
    let l ← newList
    setMap m (mp ++ [(p, l)])
    pure l

/-- "add ... to the list" -/
def addToList (l : ListId) (t : Term) : M Unit :=
  modify fun st => { st with lists := st.lists.set l (st.lists.getD l [] ++ [t]) }

/-! ## Options of the model (readings of the text that differ) -/

/-- Modelling options. The defaults follow the text literally; each alternative is a reading
discussed under Observations in the coverage file. -/
structure Options where
  /-- §7.5: "Processing begins by applying the processing rules below to the document object".
  `true` (literal): the document object, which has no attributes, is processed first, so the
  root element receives parent object = base. `false`: processing starts at the root element
  with the initial context (parent object null). -/
  startAtDocumentObject : Bool := true
  /-- §7.5 step 13, skip case: "a copy of the current context ... with the language and list of
  IRI mappings values replaced with the local values". `false` (literal): the local default
  vocabulary is not passed on. `true`: it is passed on as well. -/
  skipKeepsLocalVocab : Bool := false
  /-- RDF 1.1 does not allow a blank node as a predicate, and no step of §7.5 removes one that a
  CURIE such as `_:p` yields (Observation 9). `true`: such triples are left out of the output
  graph (what the official test suite expects). `false` (literal): they are kept. -/
  dropBlankPredicates : Bool := false

/-! ## Values of the attributes of one element -/

/-- The attribute values of the current element, evaluated once "according to the section on
CURIE and IRI Processing" with the local IRI mappings, local term mappings and local default
vocabulary (after steps 2 to 4). -/
structure Evald where
  about : Option Resource
  resource : Option Resource
  href : Option Resource
  src : Option Resource
  /-- "act as if there is an empty @about present" -/
  emptyAbout : Resource
  rels : List Resource
  revs : List Resource
  props : List Resource
  types : List Resource
  /-- @datatype: `none` if absent or if it has "an empty value according to the section on
  CURIE and IRI Processing" -/
  datatype : Option IRI
  messages : List Message

def evalOpt (f : Str → Option Resource × List Message) : Option Str → Option Resource × List Message
  | some v => f v
  | none => (none, [])

def evalOptList (f : Str → List Resource × List Message) : Option Str → List Resource × List Message
  | some v => f v
  | none => ([], [])

/-- Evaluate all RDFa attribute values of the current element. -/
def evalAttrs (h : Host) (base : IRI) (l : Local) (as : Attrs) : Evald :=
  let env : CurieEnv := { mappings := l.iriMappings, defaultPrefix := h.defaultPrefix, base := base }
  let te : TermEnv := { vocab := l.defaultVocab, terms := l.termMappings }
  let ab := evalOpt (evalSafeCurieOrCurieOrIRI h env) (as.get? (cs% "about"))
  let rs := evalOpt (evalSafeCurieOrCurieOrIRI h env) (as.get? (cs% "resource"))
  let rel := evalOptList (evalTermOrCurieOrAbsIRIs h env te) (as.get? (cs% "rel"))
  let rev := evalOptList (evalTermOrCurieOrAbsIRIs h env te) (as.get? (cs% "rev"))
  let prp := evalOptList (evalTermOrCurieOrAbsIRIs h env te) (as.get? (cs% "property"))
  let typ := evalOptList (evalTermOrCurieOrAbsIRIs h env te) (as.get? (cs% "typeof"))
  let dt := evalOpt (evalTermOrCurieOrAbsIRI h env te) (as.get? (cs% "datatype"))
  { about := ab.1
    resource := rs.1
    href := (as.get? (cs% "href")).map (evalIRI h base)
    src := (as.get? (cs% "src")).map (evalIRI h base)
    emptyAbout := (evalSafeCurieOrCurieOrIRI h env (cs% "")).1.getD (evalIRI h base (cs% ""))
    rels := rel.1, revs := rev.1, props := prp.1, types := typ.1
    datatype := match dt.1 with
      | some (.iri i) => some i
      | _ => none
    messages := ab.2 ++ rs.2 ++ rel.2 ++ rev.2 ++ prp.2 ++ typ.2 ++ dt.2 }

/-! ## The Sequence (section 7.5) -/

/-- §7.5 initial evaluation context: "the base is set to the IRI of the document", "the
parent subject is set to the base value", "the parent object is set to null", "the list of
incomplete triples is empty", "the list mapping is empty", "the language is set to null",
IRI mappings, term mappings and default vocabulary from the Host Language's initial context.
The empty list mapping is heap entry 0. -/
def initialContext (h : Host) (base : IRI) : EvalContext :=
  { base := base, parentSubject := .iri base, parentObject := none
    iriMappings := h.initPrefixes, incomplete := [], listMapping := 0, language := none
    termMappings := h.initTerms, defaultVocab := h.initVocab }

def initialState : ProcState :=
  { nextBNode := 0, output := [], messages := [], maps := [[]], lists := [] }

/-- Step 1: "First, the local values are initialized": skip element flag 'false', new subject,
current object resource and typed resource null, local IRI mappings, list mapping (a
reference), language, local term mappings and local default vocabulary from the evaluation
context, local list of incomplete triples null. -/
def step1 (ctx : EvalContext) : Local :=
  { skip := false, newSubject := none, currentObject := none, typedResource := none
    iriMappings := ctx.iriMappings, incomplete := none, listMapping := ctx.listMapping
    language := ctx.language, termMappings := ctx.termMappings, defaultVocab := ctx.defaultVocab }

/-- Step 2: "If @vocab is present and contains a value, the local default vocabulary is
updated according to the section on CURIE and IRI Processing. If the value is empty, then
the local default vocabulary MUST be reset to the Host Language defined default (if any). The
value of @vocab is used to generate a triple: subject base, predicate
http://www.w3.org/ns/rdfa#usesVocabulary, object value from @vocab". The triple is generated
for a non-empty value only (see Observations). -/
def step2 (h : Host) (ctx : EvalContext) (as : Attrs) (l : Local) : M Local :=
  match as.get? (cs% "vocab") with
  | none => pure l
  | some v =>
    if v == (cs% "") then pure { l with defaultVocab := h.initVocab }
    else do
      let vi := h.resolve ctx.base v
      emit (.iri ctx.base) (.iri rdfaUsesVocabulary) (.res (.iri vi))
      pure { l with defaultVocab := some vi }

/-- Step 3: "the current element is examined for IRI mappings and these are added to the local
list of IRI mappings ... Mappings are defined via @prefix ... RDFa Processors SHOULD also
permit the definition of mappings via @xmlns ... When xmlns is supported, such mappings MUST
be processed before processing any mappings from @prefix on the same element." -/
def step3 (h : Host) (as : Attrs) (l : Local) : Local :=
  let fromXmlns := if h.supportsXmlns then xmlnsMappings h as else []
  let fromPrefix := match as.get? (cs% "prefix") with
    | some v => parsePrefixAttr h v
    | none => []
  { l with iriMappings := (fromXmlns ++ fromPrefix).foldl addMapping l.iriMappings }

/-- HTML+RDFa §3.1, step 3: "if the processor graph feature is supported and if an IRI mapping
overwrites a previously existing mapping in the local list of IRI mappings with a different
value, the processor MUST generate an appropriate rdfa:PrefixRedefinition warning". The mappings
of the element are added one after the other (`@xmlns` ones first), so a prefix defined twice on
one element with different values is also reported. -/
def step3Warnings (h : Host) (as : Attrs) (l : Local) : List Message :=
  let fromXmlns := if h.supportsXmlns then xmlnsMappings h as else []
  let fromPrefix := match as.get? (cs% "prefix") with
    | some v => parsePrefixAttr h v
    | none => []
  ((fromXmlns ++ fromPrefix).foldl (fun (acc : List (Str × IRI) × List Message) kv =>
    let msgs := match acc.1.lookup kv.1 with
      | some old => if kv.1 != cs% "_" && old != kv.2
          then acc.2 ++ [⟨.PrefixRedefinition, (cs% "prefix redefined with a different value"), kv.1⟩] else acc.2
      | none => acc.2
    (addMapping acc.1 kv, msgs)) (l.iriMappings, [])).2

/-- Step 4: "The current element is also parsed for any language information, and if present,
current language is set accordingly". A tag that fails the host's tag check is treated as
absent (see Observations). -/
def step4 (h : Host) (as : Attrs) (l : Local) : Local :=
  match h.language as with
  | some (some t) => if h.validLang t then { l with language := some t } else l
  | some none => { l with language := none }
  | none => l

/-- The names of the RDFa attributes (§5) that §4.2 allows to be referenced through the XHTML
namespace. -/
def rdfaAttrNames : List Str :=
  [(cs% "about"), (cs% "content"), (cs% "datatype"), (cs% "href"), (cs% "inlist"), (cs% "prefix"),
   (cs% "property"), (cs% "rel"), (cs% "resource"), (cs% "rev"), (cs% "src"), (cs% "typeof"),
   (cs% "vocab")]

def xhtmlNamespace : IRI := cs% "http://www.w3.org/1999/xhtml"

/-- §4.2: "When a Host Language does not use the attributes in 'no namespace', they MUST be
referenced via the XHTML Namespace (http://www.w3.org/1999/xhtml)." With
`Host.xhtmlNamespaceAttrs`, an attribute `p:name` whose prefix `p` is bound (by an in-scope
`xmlns:p`, innermost first) to the XHTML namespace is read as the attribute `name`. -/
def normXhtmlAttrs (h : Host) (nsd : Attrs) (as : Attrs) : Attrs :=
  if !h.xhtmlNamespaceAttrs then as
  else as.map (fun kv =>
    match splitFirstColon kv.1 with
    | some (p, n) =>
      if rdfaAttrNames.contains n && nsd.lookup ((cs% "xmlns:") ++ p) == some xhtmlNamespace
      then (n, kv.2) else kv
    | none => kv)

/-- Join tokens with single spaces. -/
def joinWS : List Str → Str
  | [] => []
  | [t] => t
  | t :: ts => t ++ [' '] ++ joinWS ts

/-- HTML+RDFa §3.1 (immediately after step 4): a `@rel` or `@rev` value is kept only if it is a
CURIE with a colon (including `:x` and `_:x`) or an absolute IRI. -/
def isCurieOrIRIToken (h : Host) (t : Str) : Bool :=
  (match parseCurie h t with | some ⟨some _, _⟩ => true | _ => false) || h.isAbsIRI t

/-- HTML+RDFa §3.1: "if the @property attribute and the @rel and/or @rev attribute exists on
the same element, the non-CURIE and non-URI @rel and @rev values are ignored. If, after this, the
value of @rel and/or @rev becomes empty, then the processor MUST act as if the respective
attribute is not present." -/
def filterRelRev (h : Host) (as : Attrs) : Attrs :=
  if h.rules.relRevFilter && as.has (cs% "property") then
    as.filterMap (fun kv =>
      if kv.1 == cs% "rel" || kv.1 == cs% "rev" then
        let kept := (wsTokens kv.2).filter (isCurieOrIRIToken h)
        if kept.isEmpty then none else some (kv.1, joinWS kept)
      else some kv)
  else as

/-- `if isRoot then the empty-@about resource` -/
def rootAbout (isRoot : Bool) (ev : Evald) : Option Resource :=
  if isRoot then some ev.emptyAbout else none

/-- Step 5: "If the current element contains no @rel or @rev attribute, then the next step is
to establish a value for new subject. This step has two possible alternatives."
(5.1) @property without @content and @datatype: new subject from @about, else the empty
@about on the root element, else parent object; if @typeof is present, typed resource from
@about, else empty @about on the root, "otherwise" from @resource, @href, @src or a new bnode,
"The value of the current object resource is then set to the value of typed resource."
(5.2) "otherwise": new subject from @about, @resource, @href, @src; "otherwise, if no resource
is provided by a resource attribute": root element, else @typeof gives a new bnode, else
parent object ("Additionally, if @property is not present then the skip element flag is set
to 'true'"); "Finally, if @typeof is present, set the typed resource to the value of new
subject." HTML+RDFa §3.1 / XHTML+RDFa §3 (`headBody`): "if no IRI is provided by a resource
attribute ..., then first check to see if the element is the head or body element. If it is,
then set new subject to parent object" (the skip flag is not set, see Observations). -/
def step5 (isRoot : Bool) (ctx : EvalContext) (as : Attrs) (ev : Evald) (l : Local)
    (headBody : Bool := false) : M Local :=
  if as.has (cs% "property") && !as.has (cs% "content") && !as.has (cs% "datatype") then
    let ns := (ev.about.or (rootAbout isRoot ev)).or ctx.parentObject
    let l := { l with newSubject := ns }
    if as.has (cs% "typeof") then
      match ev.about.or (rootAbout isRoot ev) with
      | some t => pure { l with typedResource := some t }
      | none => do
        let t ← match (ev.resource.or ev.href).or ev.src with
          | some r => pure r
          | none => fresh
        pure { l with typedResource := some t, currentObject := some t }
    else pure l
  else do
    let fromAttrs :=
      if as.has (cs% "about") || as.has (cs% "href") || as.has (cs% "src") || as.has (cs% "resource") then
        ((ev.about.or ev.resource).or ev.href).or ev.src
      else none
    let (ns, skip) ← match fromAttrs with
      | some r => pure (some r, false)
      | none =>
        if headBody then pure (ctx.parentObject, false)
        else if isRoot then pure (some ev.emptyAbout, false)
        else if as.has (cs% "typeof") then do
          let b ← fresh
          pure (some b, false)
        else match ctx.parentObject with
          | some po => pure (some po, !as.has (cs% "property"))
          | none => pure (none, false)
    let l := { l with newSubject := ns, skip := skip }
    pure (if as.has (cs% "typeof") then { l with typedResource := ns } else l)

/-- Step 6: "If the current element does contain a @rel or @rev attribute, then the next step
is to establish both a value for new subject and a value for current object resource": new
subject from @about ("if the @typeof attribute is present, set typed resource to new
subject"), else the empty @about on the root element, else parent object; current object
resource from @resource, @href, @src, "otherwise, if @typeof is present and @about is not,
use a newly created bnode"; "If @typeof is present and @about is not, set typed resource to
current object resource." -/
def step6 (isRoot : Bool) (ctx : EvalContext) (as : Attrs) (ev : Evald) (l : Local)
    (headBody : Bool := false) : M Local := do
  let hasT := as.has (cs% "typeof")
  let hasA := as.has (cs% "about")
  let (ns, typed) := match ev.about with
    | some a => (some a, if hasT then some a else none)
    | none => (if headBody then ctx.parentObject else (rootAbout isRoot ev).or ctx.parentObject, none)
  let cor ← match (ev.resource.or ev.href).or ev.src with
    | some r => pure (some r)
    | none => if hasT && !hasA then (do let b ← fresh; pure (some b)) else pure none
  let typed := if hasT && !hasA then cor else typed
  pure { l with newSubject := ns, currentObject := cor, typedResource := typed }

/-- Step 7: "If in any of the previous steps a typed resource was set to a non-null value, it
is now used to provide a subject for type values ... each of which is used to generate a
triple: subject typed resource, predicate rdf:type, object current full IRI of 'type'". -/
def step7 (ev : Evald) (l : Local) : M Unit :=
  match l.typedResource with
  | some t => eachM ev.types (fun ty => emit t (.iri rdfType) (.res ty))
  | none => pure ()

/-- Step 8: "If in any of the previous steps a new subject was set to a non-null value
different from the parent object; The list mapping taken from the evaluation context is set
to a new, empty mapping." -/
def step8 (ctx : EvalContext) (l : Local) : M Local :=
  match l.newSubject with
  | some ns =>
    if some ns != ctx.parentObject then do
      let m ← newMap
      pure { l with listMapping := m }
    else pure l
  | none => pure l

/-- Step 9: "If in any of the previous steps a current object resource was set to a non-null
value, it is now used to generate triples and add entries to the local list mapping": with
@inlist and @rel, each @rel IRI gets the current object resource added to its list; @rel
triples (subject new subject, object current object resource) only "if the @inlist is not
present"; @rev triples (subject current object resource, object new subject). -/
def step9 (as : Attrs) (ev : Evald) (l : Local) : M Unit :=
  match l.currentObject with
  | none => pure ()
  | some cor => do
    if as.has (cs% "inlist") && as.has (cs% "rel") then
      eachM ev.rels (fun r => do
        let lid ← ensureList l.listMapping r
        addToList lid (.res cor))
    match l.newSubject with
    | none => pure ()
    | some ns => do
      if !as.has (cs% "inlist") then eachM ev.rels (fun r => emit ns r (.res cor))
      eachM ev.revs (fun r => emit cor r (.res ns))

/-- Step 10: "If however current object resource was set to null, but there are predicates
present, then they must be stored as incomplete triples ... Also, current object resource
should be set to a newly created bnode": each @rel IRI becomes (with @inlist) a list
incomplete triple with direction none, or a forward one; each @rev IRI a reverse one. -/
def step10 (as : Attrs) (ev : Evald) (l : Local) : M Local :=
  if l.currentObject.isNone && (!ev.rels.isEmpty || !ev.revs.isEmpty) then do
    let fwd ← ev.rels.mapM (fun r =>
      if as.has (cs% "inlist") then do
        let lid ← ensureList l.listMapping r
        pure (Incomplete.list lid)
      else pure (Incomplete.forward r))
    let rv := ev.revs.map Incomplete.reverse
    let b ← fresh
    pure { l with incomplete := some (l.incomplete.getD [] ++ fwd ++ rv), currentObject := some b }
  else pure l

/-- Step 11, the current property value: "as a typed literal if @datatype is present, does
not have an empty value ..., and is not set to XMLLiteral"; "otherwise, as a plain literal if
@datatype is present but has an empty value"; "otherwise, as an XML literal if @datatype is
... XMLLiteral"; "otherwise, as a plain literal using the value of @content if @content is
present"; "otherwise, if the @rel, @rev, and @content attributes are not present, as a
resource obtained from" @resource, @href, @src; "otherwise, if @typeof is present and @about is
not, the value of typed resource"; "otherwise as a plain literal". The literal text is
"either the value of @content (if present) or a string created by concatenating the value of
all descendant text nodes". The current language is attached to every plain literal. -/
def rdfHTML : IRI := cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#HTML"

/-- The literal text of §7.5 step 11 together with the HTML+RDFa §3.1 `@datetime` rules:
"the HTML5 @datetime attribute MUST be utilized when generating the current property value,
unless @content is also present on the same element" and "if the element is time, and the element
does not have @datetime or @content attributes, the processor MUST act as if there is a
@datetime attribute containing exactly the element's text value". Returns the `@datetime` value
in force (if any). -/
def datetimeValue (h : Host) (name : Str) (as : Attrs) (children : List Node) : Option Str :=
  if h.rules.datetime && !as.has (cs% "content") then
    match as.get? (cs% "datetime") with
    | some v => some v
    | none => if h.lower name == cs% "time" then some (Node.textContentList children) else none
  else none

def propertyValue (h : Host) (nsDecls : Attrs) (name : Str) (as : Attrs) (children : List Node)
    (ev : Evald) (l : Local) : Term :=
  let dt := datetimeValue h name as children
  let text := match as.get? (cs% "content") with
    | some c => c
    | none => dt.getD (Node.textContentList children)
  let plain := Term.lit (.plain text l.language)
  if as.has (cs% "datatype") then
    match ev.datatype with
    | some d =>
      if h.rules.htmlLiteral && d == rdfHTML then .lit (.typed (h.htmlSerialize children) rdfHTML)
      else if d == rdfXMLLiteral then .lit (.typed (h.xmlLiteral nsDecls children) rdfXMLLiteral)
      else .lit (.typed text d)
    | none => plain
  else if as.has (cs% "content") then plain
  else match dt with
    | some v =>
      match datetimeDatatype v with
      | some d => .lit (.typed v d)
      | none => plain
    | none =>
      let asRes := if !as.has (cs% "rel") && !as.has (cs% "rev") && !as.has (cs% "content") then
          (ev.resource.or ev.href).or ev.src else none
      match asRes with
      | some r => .res r
      | none =>
        if as.has (cs% "typeof") && !as.has (cs% "about") then
          match l.typedResource with
          | some t => .res t
          | none => plain
        else plain

/-- Step 11: "The current property value is then used with each predicate as follows: If the
element also includes the @inlist attribute, the current property value is added to the
local list mapping ...; Otherwise the current property value is used to generate a triple:
subject new subject, predicate full IRI, object current property value." -/
def step11 (h : Host) (nsDecls : Attrs) (name : Str) (as : Attrs) (children : List Node) (ev : Evald)
    (l : Local) : M Unit :=
  if as.has (cs% "property") then
    let v := propertyValue h nsDecls name as children ev l
    eachM ev.props (fun p =>
      if as.has (cs% "inlist") then do
        let lid ← ensureList l.listMapping p
        addToList lid v
      else match l.newSubject with
        | some ns => emit ns p v
        | none => pure ())
  else pure ()

/-- Step 12: "If the skip element flag is 'false', and new subject was set to a non-null
value, then any incomplete triples within the current context should be completed": for each
incomplete triple of the evaluation context, direction none adds the new subject to the list;
forward generates (parent subject, predicate, new subject); reverse generates (new subject,
predicate, parent subject). -/
def step12 (ctx : EvalContext) (l : Local) : M Unit :=
  if l.skip then pure ()
  else match l.newSubject with
    | none => pure ()
    | some ns => eachM ctx.incomplete (fun inc =>
        match inc with
        | .list lid => addToList lid (.res ns)
        | .forward p => emit ctx.parentSubject p (.res ns)
        | .reverse p => emit ns p (.res ctx.parentSubject))

/-- Step 13, the evaluation context for the children: "If the skip element flag is 'true'
then the new evaluation context is a copy of the current context that was passed in to this
level of processing, with the language and list of IRI mappings values replaced with the
local values; Otherwise": base unchanged, "parent subject is set to the value of new subject,
if non-null, or the value of the parent subject", "parent object is set to value of current
object resource, if non-null, or the value of new subject, if non-null, or the value of the
parent subject", IRI mappings, incomplete triples, list mapping, language and default
vocabulary from the local values. (The term mappings line is commented out in the
Recommendation; term mappings are inherited unchanged.) -/
def childContext (o : Options) (ctx : EvalContext) (l : Local) : EvalContext :=
  if l.skip then
    let c := { ctx with language := l.language, iriMappings := l.iriMappings }
    if o.skipKeepsLocalVocab then { c with defaultVocab := l.defaultVocab } else c
  else
    { base := ctx.base
      parentSubject := l.newSubject.getD ctx.parentSubject
      parentObject := some ((l.currentObject.or l.newSubject).getD ctx.parentSubject)
      iriMappings := l.iriMappings
      incomplete := l.incomplete.getD []
      listMapping := l.listMapping
      language := l.language
      termMappings := ctx.termMappings
      defaultVocab := l.defaultVocab }

/-- `rdf:rest` chain of step 14: "For each item in the 'bnode' array ... object next item in
the 'bnode' array or, if that does not exist, rdf:nil". -/
def restChain : List Resource → M Unit
  | [] => pure ()
  | [b] => emit b (.iri rdfRest) (.res (.iri rdfNil))
  | b :: c :: rest => do
    emit b (.iri rdfRest) (.res c)
    restChain (c :: rest)

/-- Step 14 for one list: "If there are zero items in the list associated with the IRI,
generate (current subject, full IRI, rdf:nil)". "Otherwise, Create a new 'bnode' array
containing newly created bnodes, one for each item in the list"; rdf:first triples, rdf:rest
triples, and "A single additional triple": (current subject, full IRI, first bnode). -/
def genList (subj p : Resource) (items : List Term) : M Unit :=
  if items.isEmpty then emit subj p (.res (.iri rdfNil))
  else do
    let bs ← freshN items.length
    eachM (bs.zip items) (fun bi => emit bi.1 (.iri rdfFirst) bi.2)
    restChain bs
    match bs with
    | b :: _ => emit subj p (.res b)
    | [] => pure ()

/-- Step 14: "Finally, if there is one or more mapping in the local list mapping, list triples
are generated as follows: For each IRI in the local list mapping, if the equivalent list does
not exist in the evaluation context, indicating that the list was originally instantiated on
the current element, use the list". "Equivalent list" is read as the same list object
associated with the same IRI. "current subject" is read as new subject if non-null, else
parent subject (§8.1.1). -/
def step14 (ctx : EvalContext) (l : Local) : M Unit := do
  let localMap ← getMap l.listMapping
  let ctxMap ← getMap ctx.listMapping
  let st ← get
  let subj := l.newSubject.getD ctx.parentSubject
  eachM localMap (fun pl =>
    if ctxMap.contains pl then pure ()
    else genList subj pl.1 (st.lists.getD pl.2 []))

/-- Steps 1 to 12 for one element; returns the local values and the children's context. The Host
Language rules are applied here: attribute names via the XHTML namespace (§4.2), the
`rdfa:PrefixRedefinition` warning (HTML+RDFa step 3), the @rel/@rev filter after step 4, the
head/body rule in steps 5 and 6, and the @datetime/rdf:HTML rules in step 11. -/
def stepsPre (h : Host) (o : Options) (nsDecls : Attrs) (name : Str) (isRoot : Bool) (ctx : EvalContext)
    (as0 : Attrs) (children : List Node) : M (Local × EvalContext) := do
  let as1 := normXhtmlAttrs h nsDecls as0
  let as := filterRelRev h as1
  let headBody := h.rules.headBody && (h.lower name == cs% "head" || h.lower name == cs% "body")
  let l0 := step1 ctx
  let l1 ← step2 h ctx as l0
  if h.rules.prefixRedefinition then logMsgs (step3Warnings h as l1)
  let l2 := step4 h as (step3 h as l1)
  let ev := evalAttrs h ctx.base l2 as
  logMsgs ev.messages
  let l3 ← if !as.has (cs% "rel") && !as.has (cs% "rev") then step5 isRoot ctx as ev l2 headBody
           else step6 isRoot ctx as ev l2 headBody
  step7 ev l3
  let l4 ← step8 ctx l3
  step9 as ev l4
  let l5 ← step10 as ev l4
  step11 h nsDecls name as children ev l5
  step12 ctx l5
  pure (l5, childContext o ctx l5)

/-- XML namespace declarations in scope (for XML literal serialisation): `xmlns` and
`xmlns:*` attributes, inner declarations first. -/
def addNsDecls (nsDecls as : Attrs) : Attrs :=
  as.filter (fun kv => kv.1 == (cs% "xmlns") ||
    (match splitFirstColon kv.1 with
     | some (x, _) => x == (cs% "xmlns")
     | none => false)) ++ nsDecls

mutual
/-- §7.5: process one element: steps 1 to 12, step 13 ("all elements that are children of the
current element are processed using the rules described here, using a new evaluation
context"), then step 14. The Host's base hook is applied on entry. Text nodes carry no RDFa. -/
def processNode (h : Host) (o : Options) (nsDecls : Attrs) (isRoot : Bool) (ctx : EvalContext) :
    Node → M Unit
  | .text _ => pure ()
  | .element name as children => do
    let ctx' := { ctx with base := h.updateBase ctx.base as }
    let nsd := addNsDecls nsDecls as
    let (l, cctx) ← stepsPre h o nsd name isRoot ctx' as children
    processNodes h o nsd cctx children
    step14 ctx' l

/-- Step 13: children in document order, each with the same new evaluation context. -/
def processNodes (h : Host) (o : Options) (nsDecls : Attrs) (ctx : EvalContext) :
    List Node → M Unit
  | [] => pure ()
  | n :: ns => do
    processNode h o nsDecls false ctx n
    processNodes h o nsDecls ctx ns
end

/-- §7.6: an `rdfa:DocumentError` "MUST be generated when the document fails to be fully
processed as a result of non-conformant Host Language markup". The checks that find such markup
are the host parameter `Host.documentErrors`; each problem found becomes one message of this
class, recorded at the start of `processDocumentM`. -/
def documentErrorMessage (desc : Str) : Message := ⟨.DocumentError, desc, (cs% "")⟩

/-- §7.1/§7.5: "Processing begins by applying the processing rules below to the document
object, in the context of this initial evaluation context." With
`startAtDocumentObject = true` the document object (no attributes) is processed by the same
steps and the root element is its only child; otherwise the root element is processed in the
initial context. -/
def processDocumentM (h : Host) (o : Options) (base : IRI) (root : Node) : M Unit := do
  let ctx := initialContext h base
  logMsgs ((h.documentErrors root).map (fun d => documentErrorMessage d))
  if o.startAtDocumentObject then do
    let (l, cctx) ← stepsPre h o [] [] false ctx [] [root]
    processNode h o [] true cctx root
    step14 ctx l
  else processNode h o [] true ctx root

/-- The result of processing: the output graph and the processor messages (§4.1 "The output
graph and the processor graph are separate graphs"). -/
structure Result where
  output : Graph
  messages : List Message
  /-- number of fresh blank nodes used (needed to name processor graph bnodes apart) -/
  bnodesUsed : Nat

/-- The RDFa processor: abstract DOM tree to output graph (§4.1 "a single RDF graph containing
all possible triples generated by using the rules in the Processing Model section"). -/
def process (h : Host) (base : IRI) (root : Node) (o : Options := {}) : Result :=
  let st := ((processDocumentM h o base root).run initialState).2
  let out := st.output.reverse
  { output := if o.dropBlankPredicates then out.filter (fun t => match t.p with | .iri _ => true | .bnode _ => false) else out
    messages := st.messages, bnodesUsed := st.nextBNode }

/-- The three readings that make the processor agree with the official test suite and with every
implementation tried in the review: processing starts at the root element (Observation 1), a
skipped element passes its `@vocab` on (Observation 2), blank node predicates are dropped
(Observation 9). -/
def Options.official : Options :=
  { startAtDocumentObject := false, skipKeepsLocalVocab := true, dropBlankPredicates := true }

/-- The output graph alone. -/
def outputGraph (h : Host) (base : IRI) (root : Node) (o : Options := {}) : Graph :=
  (process h base root o).output

/-! ## Processor graph (section 7.6, appendix B.2) -/

def dcDescription : IRI := (cs% "http://purl.org/dc/terms/description")
def dcDate : IRI := (cs% "http://purl.org/dc/terms/date")
def rdfaContext : IRI := rdfaNS ++ (cs% "context")
def xsdDateTime : IRI := (cs% "http://www.w3.org/2001/XMLSchema#dateTime")

/-- §7.6.2: "Separate errors or warnings are resources (typically blank nodes) of a specific
type, with additional properties giving more details"; "error and warning instances SHOULD
use the dc:description and dc:date properties". The bnode labels start at `start`; `date` is
the time of processing (a PARAMETER; omitted when `none`). The offending value is reported with
`rdfa:context` as a plain literal. -/
def processorGraphFrom (start : Nat) (date : Option Str) : List Message → Graph
  | [] => []
  | m :: ms =>
    let b := Resource.bnode (.gen start)
    [⟨b, .iri rdfType, .res (.iri m.cls.iri)⟩, ⟨b, .iri dcDescription, .lit (.plain m.description none)⟩,
     ⟨b, .iri rdfaContext, .lit (.plain m.context none)⟩] ++
    (match date with
     | some d => [⟨b, .iri dcDate, .lit (.typed d xsdDateTime)⟩]
     | none => []) ++
    processorGraphFrom (start + 1) date ms

/-- The processor graph of a run. -/
def Result.processorGraph (r : Result) (date : Option Str := none) : Graph :=
  processorGraphFrom r.bnodesUsed date r.messages


/-- §7.6.1: "the software MUST allow the developer to specify if they would like to retrieve
the output graph, the processor graph, or both graphs as a single, combined graph". -/
inductive GraphChoice where
  | output | processor | both
  deriving DecidableEq, Repr

/-- §7.6.1 event-based processors: "the software MUST allow the developer to register a function
or callback that is called when a triple is generated for the processor graph. The callback MAY be
the same as the one that is used for the output graph as long as it can be determined if a
generated triple belongs in the processor graph or the output graph." The callback receives each
triple tagged with the graph it belongs to (`GraphChoice.output` or `.processor`), output graph
first, and threads a state (the model of a callback with side effects). -/
def Result.deliver {α : Type} (r : Result) (cb : α → GraphChoice → Triple → α) (init : α)
    (date : Option Str := none) : α :=
  let a := r.output.foldl (fun acc t => cb acc .output t) init
  (r.processorGraph date).foldl (fun acc t => cb acc .processor t) a

/-- §7.6.1: whole-graph retrieval; "If the graph preference is not specified, the output graph
MUST be returned." -/
def Result.retrieve (r : Result) (choice : Option GraphChoice := none) (date : Option Str := none) : Graph :=
  match choice with
  | none | some .output => r.output
  | some .processor => r.processorGraph date
  | some .both => r.output ++ r.processorGraph date

/-- §7.6.1 web service: "The rdfagraph query parameter MUST be used to specify the value. The
allowable values are output, processor or both values, in any order, separated by a comma
character." Returns `none` for a value outside this grammar. -/
def splitComma : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | c :: cs, cur => if c == ',' then cur.reverse :: splitComma cs [] else splitComma cs (c :: cur)

def parseRdfagraph (v : Str) : Option (List GraphChoice) :=
  (splitComma v []).mapM (fun w =>
    let s := w
    if s == (cs% "output") then some .output else if s == (cs% "processor") then some .processor
    else if s == (cs% "both") then some .both else none)

/-- The graph selected by a parsed `rdfagraph` value (no value: the output graph). -/
def Result.retrieveFor (r : Result) (cs : List GraphChoice) (date : Option Str := none) : Graph :=
  let wantOut := cs.isEmpty || cs.contains .output || cs.contains .both
  let wantPG := cs.contains .processor || cs.contains .both
  (if wantOut then r.output else []) ++ (if wantPG then r.processorGraph date else [])

/-! ## Processor conformance (section 4.1) -/

/-- §4.1: "A conforming RDFa Processor MUST examine the media type of a document it is
processing to determine the document's Host Language. If the RDFa Processor is unable to
determine the media type, or does not support the media type, the RDFa Processor MUST
process the document as if it were media type application/xml." `supported` maps a media
type to a host (a PARAMETER); `xmlHost` is the XML+RDFa host. -/
def hostFor (supported : Str → Option Host) (xmlHost : Host) (mediaType : Option Str) : Host :=
  match mediaType with
  | some mt => (supported mt).getD xmlHost
  | none => xmlHost

/-! ## Structural facts stated or relied on by the text -/

/-- §7.4.5: "no bnode created automatically ... has a name that collides with a bnode that is
defined by explicit reference in a CURIE": generated and named blank nodes never coincide. -/
theorem gen_ne_named (n : Nat) (s : Str) : BNode.gen n ≠ BNode.named s := by
  intro h; cases h

/-- `fresh` returns a generated blank node, numbered by the counter, and advances it. -/
theorem fresh_run (st : ProcState) :
    fresh.run st = (.bnode (.gen st.nextBNode), { st with nextBNode := st.nextBNode + 1 }) := rfl

/-- §7.5 step 1 Note: "the local term mappings is always reset to a global value, provided by
the initial context": the children's context has the term mappings of the parent context. -/
theorem childContext_termMappings (o : Options) (ctx : EvalContext) (l : Local) :
    (childContext o ctx l).termMappings = ctx.termMappings := by
  unfold childContext
  split
  · split <;> rfl
  · rfl

/-- Below an element whose context has a parent object, or that is not skipped, the children's
context always has a parent object ("parent object is set to value of current object
resource, if non-null, or the value of new subject, if non-null, or the value of the parent
subject"). -/
theorem childContext_parentObject (o : Options) (ctx : EvalContext) (l : Local)
    (h : l.skip = false ∨ ctx.parentObject.isSome) :
    (childContext o ctx l).parentObject.isSome := by
  unfold childContext
  split
  · rename_i hs
    rcases h with h | h
    · rw [hs] at h; cases h
    · split <;> exact h
  · rfl

/-- The base never changes from parent to child context (§7.5 step 13 "the base is set to the
base value of the current evaluation context"). -/
theorem childContext_base (o : Options) (ctx : EvalContext) (l : Local) :
    (childContext o ctx l).base = ctx.base := by
  unfold childContext
  split
  · split <;> rfl
  · rfl

end Owl2Verify.SemWeb.Full.Rdfa
