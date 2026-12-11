import Owl2Verify.SemWeb.Full.RdfXml.Model

/-!
# RDF 1.1 XML Syntax: the grammar of section 7 with its actions

Source: "RDF 1.1 XML Syntax", W3C Recommendation 25 February 2014, section 7 (and the notation
of section 6.3).

The grammar is executed on the tree form of the event sequence (section 6.2: an element event,
its transformed children, an end-element event).  Each production is a function; matching a
production checks its `start-element(...)` / `attribute(...)` patterns, and the action is
executed when the production is recognised.  Generated blank node identifiers come from a
counter, `rdf:ID` pairs are recorded for constraint-id (5.4), and RDF-namespace names outside
the vocabulary produce warnings (5.1).

The processor is total: recursion is on a fuel argument (`defaultFuel` is three times the
element nesting depth plus 4, which bounds the depth of the recursive calls; running out gives
the distinct error `outOfFuel`, which no test produces).
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

/-! ## 7.2.2 – 7.2.7: sets of IRIs -/

/-- 7.2.2 coreSyntaxTerms: `rdf:RDF | rdf:ID | rdf:about | rdf:parseType | rdf:resource |
rdf:nodeID | rdf:datatype`. -/
def coreSyntaxTerms : List String :=
  ["RDF", "ID", "about", "parseType", "resource", "nodeID", "datatype"].map rdf

/-- 7.2.3 syntaxTerms: `coreSyntaxTerms | rdf:Description | rdf:li`. -/
def syntaxTerms : List String := coreSyntaxTerms ++ [rdf "Description", rdf "li"]

/-- 7.2.4 oldTerms: `rdf:aboutEach | rdf:aboutEachPrefix | rdf:bagID`. -/
def oldTerms : List String := ["aboutEach", "aboutEachPrefix", "bagID"].map rdf

/-- 7.2.5 nodeElementURIs: `anyURI - ( coreSyntaxTerms | rdf:li | oldTerms )`. -/
def isNodeElementURI (u : String) : Bool :=
  !(coreSyntaxTerms.contains u || u == rdf "li" || oldTerms.contains u)

/-- 7.2.6 propertyElementURIs: `anyURI - ( coreSyntaxTerms | rdf:Description | oldTerms )`. -/
def isPropertyElementURI (u : String) : Bool :=
  !(coreSyntaxTerms.contains u || u == rdf "Description" || oldTerms.contains u)

/-- 7.2.7 propertyAttributeURIs:
`anyURI - ( coreSyntaxTerms | rdf:Description | rdf:li | oldTerms )`. -/
def isPropertyAttributeURI (u : String) : Bool :=
  !(coreSyntaxTerms.contains u || u == rdf "Description" || u == rdf "li" ||
    oldTerms.contains u)

/-! ## 7.2.12 ws and 7.2.34 rdf-id (lexical productions) -/

/-- XML 1.0 [3] `S ::= (#x20 | #x9 | #xD | #xA)+`. -/
def isXmlSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- 7.2.12 ws: "A text event matching white space defined by [XML10] definition White Space
Rule [3] S". -/
def isWs (s : String) : Bool := !s.isEmpty && s.toList.all isXmlSpaceChar

/-- XML 1.0 (Fifth Edition) [4] NameStartChar without ":" (the NCName start characters of
Namespaces in XML). -/
def isNCNameStartChar (c : Char) : Bool :=
  let n := c.toNat
  ('A' ≤ c && c ≤ 'Z') || c == '_' || ('a' ≤ c && c ≤ 'z') ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- XML 1.0 (Fifth Edition) [4a] NameChar without ":". -/
def isNCNameChar (c : Char) : Bool :=
  let n := c.toNat
  isNCNameStartChar c || c == '-' || c == '.' || isDigit c || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)

/-- 7.2.34 rdf-id: "An attribute ·string-value· matching any legal [XML-NAMES] token NCName"
(NCName ::= Name - (Char* ':' Char*)). -/
def isNCName (s : String) : Bool :=
  match s.toList with
  | c :: cs => isNCNameStartChar c && cs.all isNCNameChar
  | [] => false

/-! ## Errors, state, output -/

/-- Reasons a sequence of events is not syntactically well-formed RDF/XML, or violates a
constraint. -/
inductive Err where
  /-- no production matches (the production name and a description) -/
  | grammar (production : String) (msg : String)
  /-- §6.1.4 "Other non-namespaced ·local-name· accessor values are forbidden." -/
  | forbiddenUnqualifiedAttribute (localName : String)
  /-- §6.1.4 "when rdf:about and about XML attributes are both present ... Documents that
  have this are illegal." -/
  | duplicateAttributeURI (uri : String)
  /-- 7.2.34 rdf-id -/
  | notNCName (value : String)
  /-- 7.2.32 URI-reference (via the parameter `isIriRef`) -/
  | notIriRef (value : String)
  /-- 5.4 constraint-id -/
  | constraintId (value base : String)
  /-- §5.1 namespace names extending the RDF namespace IRI -/
  | forbiddenNamespace (ns : String)
  /-- fuel exhausted (modelling artefact) -/
  | outOfFuel
  deriving Repr

/-- Processing state: the `generated-blank-node-id()` counter, the triples added so far (most
recent first), the (rdf:ID value, base URI) pairs seen (constraint-id), and warnings. -/
structure St where
  next : Nat := 0
  triples : List Triple := []
  ids : List (String × String) := []
  warnings : List String := []

/-- The processing monad. -/
abbrev M := StateT St (Except Err)

/-- Fail with an error. -/
def fail {α : Type} (e : Err) : M α := fun _ => .error e

/-- "the following statement is added to the graph". -/
def emit (t : Triple) : M Unit := modify fun st => { st with triples := t :: st.triples }

/-- §6.3.3 `generated-blank-node-id()`: "A string value for a new distinct generated blank
node identifier", used as `bnodeid(identifier := generated-blank-node-id())`. -/
def genBNode : M Term := do
  let st ← get
  set { st with next := st.next + 1 }
  pure (.bnode (.gen st.next))

/-- §5.1 warning for undefined RDF-namespace names. -/
def warnRdfName (u : String) : M Unit :=
  match rdfNameNeedsWarning u with
  | some n => modify fun st => { st with warnings := st.warnings ++ ["undefined rdf: name " ++ n] }
  | none => pure ()

/-- §6.3.3 `resolve(e, s)`: "A string created by interpreting string s as a relative IRI to
the ·base-uri· accessor of 6.1.2 Element Event e as defined in Section 5.3". -/
def resolveE (P : Params Item) (e : ElementEvent) (s : String) : String :=
  resolve53 P.resolveRef e.baseUri s

/-! ## 7.3 Reification Rules and 7.4 List Expansion Rules -/

/-- 7.3 "For the given IRI event r and the statement with terms s, p and o ... add the
following statements to the graph: r rdf:subject s . r rdf:predicate p . r rdf:object o .
r rdf:type rdf:Statement ." -/
def reificationTriples (r : Term) (t : Triple) : List Triple :=
  [⟨r, rdf "subject", t.s⟩, ⟨r, rdf "predicate", .iri t.p⟩, ⟨r, rdf "object", t.o⟩,
   ⟨r, rdf "type", .iri (rdf "Statement")⟩]

/-- Emit the reification triples. -/
def reify (r : Term) (t : Triple) : M Unit := (reificationTriples r t).forM emit

/-- 7.4 "For the given element e, create a new IRI u := concat("http://www.w3.org/1999/02/
22-rdf-syntax-ns#_", e.li-counter), increment the e.li-counter property by 1 and return u."
Returns `u` and the new counter. -/
def listExpand (liCounter : Nat) : String × Nat :=
  (rdf ("_" ++ Nat.repr liCounter), liCounter + 1)

/-! ## Attribute patterns (7.2.22 – 7.2.31) -/

/-- The attributes of an element event sorted by the attribute productions they can match:
7.2.22 idAttr, 7.2.23 nodeIdAttr, 7.2.24 aboutAttr, 7.2.26 resourceAttr, 7.2.27 datatypeAttr,
7.2.28–7.2.31 parseLiteral/parseResource/parseCollection/parseOther (the `rdf:parseType`
attribute), and 7.2.25 propertyAttr (with its URI). -/
structure Attrs where
  idA : Option AttributeEvent := none
  nodeIdA : Option AttributeEvent := none
  aboutA : Option AttributeEvent := none
  resourceA : Option AttributeEvent := none
  datatypeA : Option AttributeEvent := none
  parseTypeA : Option AttributeEvent := none
  props : List (AttributeEvent × String) := []

/-- Sort one attribute event into `Attrs`.  Attribute URIs that no attribute production
accepts (`rdf:RDF`, `rdf:Description`, `rdf:li`, the oldTerms) are errors. -/
def addAttr (A : Attrs) (a : AttributeEvent) (u : String) : M Attrs :=
  if u == rdf "ID" then pure { A with idA := some a }
  else if u == rdf "nodeID" then pure { A with nodeIdA := some a }
  else if u == rdf "about" then pure { A with aboutA := some a }
  else if u == rdf "resource" then pure { A with resourceA := some a }
  else if u == rdf "datatype" then pure { A with datatypeA := some a }
  else if u == rdf "parseType" then pure { A with parseTypeA := some a }
  else if isPropertyAttributeURI u then pure { A with props := A.props ++ [(a, u)] }
  else fail (.grammar "propertyAttr" ("attribute URI not in propertyAttributeURIs: " ++ u))

/-- Compute the URI accessors of the attribute events (§6.1.4), reject forbidden unqualified
names, duplicate URIs (§6.1.4) and forbidden namespaces (§5.1), warn on undefined RDF names
(§5.1), and sort the attributes. -/
def sortAttrs (as : List AttributeEvent) : M Attrs := do
  let mut A : Attrs := {}
  let mut seen : List String := []
  for a in as do
    match a.uri? with
    | none => fail (.forbiddenUnqualifiedAttribute a.localName)
    | some u =>
      if seen.contains u then fail (.duplicateAttributeURI u)
      seen := u :: seen
      if a.namespaceName.any isForbiddenNamespace then
        fail (.forbiddenNamespace (a.namespaceName.getD ""))
      if a.isUnqualified then
        modify fun st => { st with warnings := st.warnings ++ ["unqualified attribute " ++ a.localName] }
      warnRdfName u
      A ← addAttr A a u
  pure A

/-- 7.2.22 idAttr: `attribute(URI == rdf:ID, string-value == rdf-id)`, with "Constraint::
constraint-id applies to the values of rdf:ID attributes" (5.4: "The pair formed by the
·string-value· accessor of the matched attribute and the ·base-uri· accessor of the matched
attribute is unique within a single RDF/XML document"; the base-uri of the element is used,
observation RDFXML-8). -/
def checkIdAttr (e : ElementEvent) (a : AttributeEvent) : M Unit := do
  if !isNCName a.stringValue then fail (.notNCName a.stringValue)
  let st ← get
  if st.ids.contains (a.stringValue, e.baseUri) then fail (.constraintId a.stringValue e.baseUri)
  set { st with ids := (a.stringValue, e.baseUri) :: st.ids }

/-- 7.2.23 nodeIdAttr: `attribute(URI == rdf:nodeID, string-value == rdf-id)`. -/
def checkNodeIdAttr (a : AttributeEvent) : M Unit :=
  if isNCName a.stringValue then pure () else fail (.notNCName a.stringValue)

/-- 7.2.24 aboutAttr, 7.2.26 resourceAttr, 7.2.27 datatypeAttr: `string-value ==
URI-reference`. -/
def checkIriAttr (P : Params Item) (a : AttributeEvent) : M Unit :=
  if P.isIriRef a.stringValue then pure () else fail (.notIriRef a.stringValue)

/-- Require that an optional attribute is absent in a production. -/
def absent (prod : String) (o : Option AttributeEvent) : M Unit :=
  match o with
  | some a => fail (.grammar prod ("attribute not allowed: " ++ a.localName))
  | none => pure ()

/-- Children of a property element are either white space text, or something else. -/
def isWsChild : Child → Bool
  | .text t => isWs t
  | _ => false

/-- The property element productions of 7.2.14, chosen by attributes and content. -/
inductive PropKind where
  | resourcePropertyElt
  | literalPropertyElt
  | parseTypeLiteralPropertyElt
  | parseTypeResourcePropertyElt
  | parseTypeCollectionPropertyElt
  | parseTypeOtherPropertyElt
  | emptyPropertyElt
  deriving DecidableEq, Repr

/-- Which of the seven alternatives of 7.2.14 can match, from the `rdf:parseType` attribute
(7.2.28 – 7.2.31) and the content: `ws* nodeElement ws*` (7.2.15), `text()` (7.2.16), nothing
(7.2.21).  `none`: no alternative matches the content.  The alternatives are mutually
exclusive, so the grammar is deterministic here. -/
def propKind (parseType : Option String) (cs : List Child) : Option PropKind :=
  match parseType with
  | some "Literal" => some .parseTypeLiteralPropertyElt
  | some "Resource" => some .parseTypeResourcePropertyElt
  | some "Collection" => some .parseTypeCollectionPropertyElt
  | some _ => some .parseTypeOtherPropertyElt
  | none =>
    match cs with
    | [] => some .emptyPropertyElt
    | [.text _] => some .literalPropertyElt
    | _ =>
      match cs.filter (fun c => !isWsChild c) with
      | [.elem ..] => some .resourcePropertyElt
      | _ => none

/-! ## 7.2.11 nodeElement, 7.2.13 – 7.2.21 property elements (mutually recursive) -/

/-- Element event of a child element (§6.1.2), with the parent event's language and in-scope
namespaces. -/
def childEvent (parent : ElementEvent) (pfx : Option String) (l : String) (n : Option String)
    (d : List (Option String × String)) (as : List AttrII) (b : String) (cs : List Item) :
    ElementEvent :=
  let _ := pfx
  ElementEvent.ofII parent.language parent.inScope l n d as b cs

/-- Check an element's namespace name against §5.1 and warn on undefined RDF names. -/
def checkElementName (e : ElementEvent) : M Unit := do
  if e.namespaceName.any isForbiddenNamespace then
    fail (.forbiddenNamespace (e.namespaceName.getD ""))
  warnRdfName e.uri

mutual

/-- 7.2.11 nodeElement:
```
start-element(URI == nodeElementURIs
    attributes == set((idAttr | nodeIdAttr | aboutAttr )?, propertyAttr*))
propertyEltList
end-element()
```
with its action: the subject from `rdf:ID` (`resolve(e, concat("#", a.string-value))`),
`rdf:nodeID` (`bnodeid(identifier := a.string-value)`) or `rdf:about`
(`resolve(e, a.string-value)`), else a generated blank node (unless `e.subject` is already
set, as for the event built by 7.2.18); then the `rdf:type` triple for a typed node element,
the property attribute triples (`rdf:type` attributes give an IRI object, others a plain
literal with `e.language`), and the property elements in document order.  Returns
`e.subject`. -/
def nodeElement (P : Params Item) : Nat → ElementEvent → M Term
  | 0, _ => fail .outOfFuel
  | f + 1, e => do
    checkElementName e
    if !isNodeElementURI e.uri then
      fail (.grammar "nodeElement" ("element URI not in nodeElementURIs: " ++ e.uri))
    let A ← sortAttrs e.attributes
    absent "nodeElement" A.resourceA
    absent "nodeElement" A.datatypeA
    absent "nodeElement" A.parseTypeA
    let nSubj := [A.idA, A.nodeIdA, A.aboutA].filter Option.isSome |>.length
    if nSubj > 1 then
      fail (.grammar "nodeElement" "more than one of rdf:ID, rdf:nodeID, rdf:about")
    let subj ← match e.subject, A.idA, A.nodeIdA, A.aboutA with
      | some s, _, _, _ => pure s
      | none, some a, _, _ => do
          checkIdAttr e a
          pure (Term.iri (resolveE P e ("#" ++ a.stringValue)))
      | none, none, some a, _ => do
          checkNodeIdAttr a
          pure (Term.bnode (.named a.stringValue))
      | none, none, none, some a => do
          checkIriAttr P a
          pure (Term.iri (resolveE P e a.stringValue))
      | none, none, none, none => genBNode
    let e := { e with subject := some subj }
    if e.uri != rdf "Description" then emit ⟨subj, rdf "type", .iri e.uri⟩
    for (a, u) in A.props do
      if u == rdf "type" then emit ⟨subj, rdf "type", .iri (resolveE P e a.stringValue)⟩
      else emit ⟨subj, u, .plain a.stringValue e.language⟩
    propertyEltList P f e (mapChildren e.children)
    pure subj

/-- 7.2.13 propertyEltList: `ws* (propertyElt ws* ) *`, handled "in document order"; the
`li-counter` of the node element `e` is threaded through. -/
def propertyEltList (P : Params Item) : Nat → ElementEvent → List Child → M Unit
  | 0, _, _ => fail .outOfFuel
  | f + 1, e, cs => do
    let mut counter := e.liCounter
    for c in cs do
      match c with
      | .text t =>
        if !isWs t then fail (.grammar "propertyEltList" "non-white-space text between property elements")
      | .elem p l n d as b ccs =>
        counter ← propertyElt P f { e with liCounter := counter } (childEvent e p l n d as b ccs)
    pure ()

/-- 7.2.14 propertyElt: the seven alternatives, after the action "If element e has e.URI =
rdf:li then apply the list expansion rules on element e.parent in section 7.4 to give a new URI
u and e.URI := u" (done first, as required).  `parent` is the node element whose subject is
`e.parent.subject`; returns the parent's new `li-counter`. -/
def propertyElt (P : Params Item) : Nat → ElementEvent → ElementEvent → M Nat
  | 0, _, _ => fail .outOfFuel
  | f + 1, parent, e => do
    checkElementName e
    if !isPropertyElementURI e.uri then
      fail (.grammar "propertyElt" ("element URI not in propertyElementURIs: " ++ e.uri))
    let (uri, counter) :=
      if e.uri == rdf "li" then listExpand parent.liCounter else (e.uri, parent.liCounter)
    let s ← match parent.subject with
      | some s => pure s
      | none => fail (.grammar "propertyElt" "parent has no subject")
    let A ← sortAttrs e.attributes
    absent "propertyElt" A.aboutA
    let cs := mapChildren e.children
    let reifyIf (t : Triple) : M Unit := match A.idA with
      | some a => do
          checkIdAttr e a
          reify (.iri (resolveE P e ("#" ++ a.stringValue))) t
      | none => pure ()
    match propKind (A.parseTypeA.map (·.stringValue)) cs with
    | none =>
      fail (.grammar "propertyElt" "content matches none of the property element productions")
    | some .resourcePropertyElt =>
      -- 7.2.15 resourcePropertyElt: attributes == set(idAttr?); ws* nodeElement ws*
      absent "resourcePropertyElt" A.nodeIdA
      absent "resourcePropertyElt" A.resourceA
      absent "resourcePropertyElt" A.datatypeA
      if !A.props.isEmpty then fail (.grammar "resourcePropertyElt" "property attributes not allowed")
      match cs.filter (fun c => !isWsChild c) with
      | [.elem p l n d as b ccs] =>
        let o ← nodeElement P f (childEvent e p l n d as b ccs)
        let t : Triple := ⟨s, uri, o⟩
        emit t
        reifyIf t
      | _ => fail (.grammar "resourcePropertyElt" "expected one node element")
    | some .literalPropertyElt =>
      -- 7.2.16 literalPropertyElt: attributes == set(idAttr?, datatypeAttr?); text()
      absent "literalPropertyElt" A.nodeIdA
      absent "literalPropertyElt" A.resourceA
      if !A.props.isEmpty then fail (.grammar "literalPropertyElt" "property attributes not allowed")
      match cs with
      | [.text tv] =>
        let o ← match A.datatypeA with
          | some d => do checkIriAttr P d; pure (Term.typed tv d.stringValue)
          | none => pure (Term.plain tv e.language)
        let t : Triple := ⟨s, uri, o⟩
        emit t
        reifyIf t
      | _ => fail (.grammar "literalPropertyElt" "expected one text event")
    | some .parseTypeLiteralPropertyElt | some .parseTypeOtherPropertyElt =>
      -- 7.2.17 parseTypeLiteralPropertyElt: attributes == set(idAttr?, parseLiteral); literal
      -- 7.2.20 parseTypeOtherPropertyElt: "treated as if the value was "Literal""
      absent "parseTypeLiteralPropertyElt" A.nodeIdA
      absent "parseTypeLiteralPropertyElt" A.resourceA
      absent "parseTypeLiteralPropertyElt" A.datatypeA
      if !A.props.isEmpty then
        fail (.grammar "parseTypeLiteralPropertyElt" "property attributes not allowed")
      let x := P.serializeLiteral e.inScope e.children
      let t : Triple := ⟨s, uri, .typed x (rdf "XMLLiteral")⟩
      emit t
      reifyIf t
    | some .parseTypeResourcePropertyElt =>
      -- 7.2.18 parseTypeResourcePropertyElt: attributes == set(idAttr?, parseResource)
      absent "parseTypeResourcePropertyElt" A.nodeIdA
      absent "parseTypeResourcePropertyElt" A.resourceA
      absent "parseTypeResourcePropertyElt" A.datatypeA
      if !A.props.isEmpty then
        fail (.grammar "parseTypeResourcePropertyElt" "property attributes not allowed")
      let n ← genBNode
      let t : Triple := ⟨s, uri, n⟩
      emit t
      reifyIf t
      if !e.children.isEmpty then
        -- start-element(URI := rdf:Description, subject := n, attributes := set()) c end-element()
        let synth : ElementEvent :=
          { localName := "Description", namespaceName := some rdfNS, children := e.children,
            baseUri := e.baseUri, attributes := [], language := e.language,
            subject := some n, inScope := e.inScope }
        let _ ← nodeElement P f synth
    | some .parseTypeCollectionPropertyElt =>
      -- 7.2.19 parseTypeCollectionPropertyElt: attributes == set(idAttr?, parseCollection);
      -- nodeElementList
      absent "parseTypeCollectionPropertyElt" A.nodeIdA
      absent "parseTypeCollectionPropertyElt" A.resourceA
      absent "parseTypeCollectionPropertyElt" A.datatypeA
      if !A.props.isEmpty then
        fail (.grammar "parseTypeCollectionPropertyElt" "property attributes not allowed")
      let mut l : List ElementEvent := []
      for c in cs do
        match c with
        | .text t =>
          if !isWs t then fail (.grammar "nodeElementList" "non-white-space text between node elements")
        | .elem p l' n d as b ccs => l := l ++ [childEvent e p l' n d as b ccs]
      let mut ss : List Term := []
      for _ in l do
        let n ← genBNode
        ss := ss ++ [n]
      match ss with
      | [] =>
        let t : Triple := ⟨s, uri, .iri (rdf "nil")⟩
        emit t
        reifyIf t
      | n0 :: _ =>
        let t : Triple := ⟨s, uri, n0⟩
        emit t
        reifyIf t
        let mut subjects : List Term := []
        for fe in l do
          let fs ← nodeElement P f fe
          subjects := subjects ++ [fs]
        for (n, fs) in ss.zip subjects do
          emit ⟨n, rdf "first", fs⟩
        for (n, o) in ss.zip ss.tail do
          emit ⟨n, rdf "rest", o⟩
        match ss.getLast? with
        | some nl => emit ⟨nl, rdf "rest", .iri (rdf "nil")⟩
        | none => pure ()
    | some .emptyPropertyElt =>
      -- 7.2.21 emptyPropertyElt:
      -- attributes == set(idAttr?, ( resourceAttr | nodeIdAttr | datatypeAttr )?, propertyAttr*)
      let nAlt := [A.resourceA, A.nodeIdA, A.datatypeA].filter Option.isSome |>.length
      if nAlt > 1 then
        fail (.grammar "emptyPropertyElt" "more than one of rdf:resource, rdf:nodeID, rdf:datatype")
      if A.resourceA.isNone && A.nodeIdA.isNone && A.datatypeA.isNone && A.props.isEmpty then
        let t : Triple := ⟨s, uri, .plain "" e.language⟩
        emit t
        reifyIf t
      else
        let r ← match A.resourceA, A.nodeIdA with
          | some i, _ => do checkIriAttr P i; pure (Term.iri (resolveE P e i.stringValue))
          | none, some i => do checkNodeIdAttr i; pure (Term.bnode (.named i.stringValue))
          | none, none => do
              match A.datatypeA with
              | some d => checkIriAttr P d
              | none => pure ()
              genBNode
        for (a, u) in A.props do
          if u == rdf "type" then emit ⟨r, rdf "type", .iri (resolveE P e a.stringValue)⟩
          else emit ⟨r, u, .plain a.stringValue e.language⟩
        let t : Triple := ⟨s, uri, r⟩
        emit t
        reifyIf t
    pure counter

end

/-! ## 7.2.10 nodeElementList, 7.2.9 RDF, 7.2.8 doc, 7.2.1 grammar start -/

/-- 7.2.10 nodeElementList: `ws* (nodeElement ws* )*`; the node elements' parent is `e`. -/
def nodeElementList (P : Params Item) (f : Nat) (e : ElementEvent) (cs : List Child) :
    M Unit := do
  for c in cs do
    match c with
    | .text t =>
      if !isWs t then fail (.grammar "nodeElementList" "non-white-space text between node elements")
    | .elem p l n d as b ccs =>
      let _ ← nodeElement P f (childEvent e p l n d as b ccs)

/-- 7.2.9 RDF:
```
start-element(URI == rdf:RDF, attributes == set())
nodeElementList
end-element()
``` -/
def rdfProduction (P : Params Item) (f : Nat) (e : ElementEvent) : M Unit := do
  if e.uri != rdf "RDF" then fail (.grammar "RDF" "element is not rdf:RDF")
  if !e.attributes.isEmpty then fail (.grammar "RDF" "rdf:RDF must have no attributes")
  nodeElementList P f e (mapChildren e.children)

/-- The (pseudo) parent event of the document element: the Root Event's `language` (the empty
string) and no in-scope namespaces. -/
def rootParent (r : RootEvent) : ElementEvent :=
  { localName := "", namespaceName := none, children := r.children, baseUri := r.baseUri,
    attributes := [], language := r.language }

/-- 7.2.8 doc: `root(document-element == RDF, children == list(RDF))`. -/
def docProduction (P : Params Item) (f : Nat) (r : RootEvent) : M Unit :=
  match mapChildren r.children with
  | [.elem p l n d as b cs] =>
    rdfProduction P f (childEvent (rootParent r) p l n d as b cs)
  | _ => fail (.grammar "doc" "document children must be exactly the rdf:RDF element")

mutual
/-- Element nesting depth of an item (fuel bound). -/
def Item.depth : Item → Nat
  | .element _ _ _ _ _ _ cs => 1 + Items.depth cs
  | _ => 0
/-- Maximal element nesting depth of a list of items. -/
def Items.depth : List Item → Nat
  | [] => 0
  | i :: is => max (Item.depth i) (Items.depth is)
end

/-- Fuel used by `parse`: three times the nesting depth plus 4.  Along any chain of recursive
calls the fuel drops by at most 3 per level of element nesting (node element, property element
list, property element; the event built by 7.2.18 shares its level with its property
element), so this bound suffices; it is not proved, but `outOfFuel` is a distinct error and no
test produces it. -/
def fuelFor (cs : List Item) : Nat := 3 * Items.depth cs + 4

/-- Fuel for a document. -/
def defaultFuel (d : DocumentII) : Nat := fuelFor d.children

/-- 7.2.1 Grammar start for a standalone document: "the grammar may start with production doc
or production nodeElement".  The document element decides: `rdf:RDF` is not a node element
URI (7.2.5), so the two starts never compete. -/
def grammarStart (P : Params Item) (f : Nat) (d : DocumentII) : M Unit := do
  let r := RootEvent.ofII d
  match mapChildren r.children with
  | [.elem p l n ds as b cs] =>
    let e := childEvent (rootParent r) p l n ds as b cs
    if e.uri == rdf "RDF" then docProduction P f r
    else
      let _ ← nodeElement P f e
  | _ => fail (.grammar "doc" "document must have exactly one element child")

/-- Result of the transformation: the triples (document order of the actions) and warnings. -/
structure Output where
  triples : List Triple
  warnings : List String

/-- The transformation of §6 / §7 from a document information item to the RDF graph: total
and executable.  `.error` means the document is not syntactically well-formed RDF/XML or
violates a constraint. -/
def parse (P : Params Item) (d : DocumentII) : Except Err Output :=
  match grammarStart P (defaultFuel d) d {} with
  | .ok (_, st) => .ok ⟨st.triples.reverse, st.warnings⟩
  | .error e => .error e

/-- 7.2.1, embedded case: "the grammar can either start at Element Event RDF (only when an
element is legal at that point in the XML) or at production nodeElementList (only when element
content is legal ...). For such embedded RDF/XML, the ·base-uri· value on the outermost element
must be initialized from the containing XML".  The containing XML supplies the item(s) (with
their [base URI]) and the in-scope language. -/
def parseEmbeddedRDF (P : Params Item) (lang : String) (it : Item) : Except Err Output :=
  let parent : ElementEvent :=
    { localName := "", namespaceName := none, children := [it], baseUri := "",
      attributes := [], language := lang }
  let f := fuelFor [it]
  let m : M Unit := match mapChildren [it] with
    | [.elem p l n d as b cs] => rdfProduction P f (childEvent parent p l n d as b cs)
    | _ => fail (.grammar "RDF" "expected an element")
  match m {} with
  | .ok (_, st) => .ok ⟨st.triples.reverse, st.warnings⟩
  | .error e => .error e

/-- 7.2.1, embedded case starting at nodeElementList. -/
def parseEmbeddedNodeElementList (P : Params Item) (lang : String) (base : String)
    (items : List Item) : Except Err Output :=
  let parent : ElementEvent :=
    { localName := "", namespaceName := none, children := items, baseUri := base,
      attributes := [], language := lang }
  let f := fuelFor items
  match nodeElementList P f parent (mapChildren items) {} with
  | .ok (_, st) => .ok ⟨st.triples.reverse, st.warnings⟩
  | .error e => .error e

/-! ## 5.5 Conformance -/

/-- §5.5 "An RDF/XML Document is a conforming RDF/XML document if it adheres to the
specification defined in this document": the grammar matches (from the standalone start),
all constraints hold.  (XML well-formedness and namespace well-formedness are properties of
the input Infoset, outside the model.) -/
def IsConforming (P : Params Item) (d : DocumentII) : Prop :=
  ∃ o, parse P d = .ok o

/-- §6 "Taken together these actions define a transformation from any syntactically
well-formed RDF/XML sequence of events into an RDF graph": the graph of a conforming
document (as a list; "Software ... MAY eliminate duplicate predicate arcs", and order is not
significant, so graph equality is list-as-set equality). -/
def graphOf (P : Params Item) (d : DocumentII) : Option (List Triple) :=
  match parse P d with
  | .ok o => some o.triples
  | .error _ => none

end Owl2Verify.SemWeb.Full.RdfXml
