import Owl2Verify.SemWeb.Full.Rdf12Syntax.Base

/-!
# RDF 1.2 XML Syntax: the grammar of section 6 over element trees

The document defines RDF/XML on the XML Information Set: an XML processor (parsing, namespace
resolution, attribute normalisation) produces the infoset, 5.2 turns it into events, and 6.2
matches events and emits triples.  XML parsing and the XPath serialisation used for
`rdf:parseType="Literal"` are delegated to other specifications and are parameters here; the
input is the namespace-resolved element tree (`Node`), i.e. the infoset restricted to what 5.1
reads: element [namespace name], [local name], [attributes] (with [normalized value]) and
[children] (character items merged into text events).

Choices where the text leaves room (each is an Observation in the coverage file):
* `rdf:version` is removed from the attributes and sets the `version` accessor (5.1.2 says the
  accessor is "Set from the attributes as described above" but nothing above describes it);
  the Root Event has no version accessor, read as the empty string;
* `its:dir` and `its:version` are removed whatever the version (the test suite's
  `rdf12-xml-dir-02` needs this); `its:dir` is used only when the version is "1.2" or later;
* `rdf:annotation` and `rdf:annotationNodeID` are core syntax terms (6.1 summary, RELAX NG
  schema) and not property attributes (6.2.2 omits them);
* `rdf:parseType="Triple"` takes `ws* nodeElement ws*` content (Example 22) and the
  single-triple check is on the new graph; `parseOther` does not match "Triple" (6.2.21 prose);
* annotations are allowed on `parseTypeCollectionPropertyElt` (its prose handles them; the
  production's attribute list omits them) and on `resourcePropertyElt` (6.2.15);
* the annotation productions are processed whatever the version ("MAY be ignored").
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.Xml

open Owl2Verify.SemWeb.Full.Rdf12Syntax

/-! ## Input: the element tree -/

/-- An attribute information item: [namespace name] (empty if none), [local name],
[normalized value]. -/
structure Attr where
  ns : Text
  name : Text
  value : Text
  deriving DecidableEq, Repr

/-- Element and text events of 5.1.2 and 5.1.5, as a tree (5.2 linearises it in document
order; the grammar below walks the tree in the same order). -/
inductive Node where
  | text (t : Text)
  | elem (ns name : Text) (attrs : List Attr) (kids : List Node)
  deriving Repr

/-! ## Vocabulary (4.1, 6.2.2-6.2.7) -/

def rdfNs : Text := cps! "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xmlNs : Text := cps! "http://www.w3.org/XML/1998/namespace"
def itsNs : Text := cps! "http://www.w3.org/2005/11/its"

def rdfRDF : Text := rdfNs ++ cps! "RDF"
def rdfID : Text := rdfNs ++ cps! "ID"
def rdfAbout : Text := rdfNs ++ cps! "about"
def rdfAnnotation : Text := rdfNs ++ cps! "annotation"
def rdfAnnotationNodeID : Text := rdfNs ++ cps! "annotationNodeID"
def rdfParseType : Text := rdfNs ++ cps! "parseType"
def rdfResource : Text := rdfNs ++ cps! "resource"
def rdfNodeID : Text := rdfNs ++ cps! "nodeID"
def rdfDatatype : Text := rdfNs ++ cps! "datatype"
def rdfVersion : Text := rdfNs ++ cps! "version"
def rdfDescription : Text := rdfNs ++ cps! "Description"
def rdfLi : Text := rdfNs ++ cps! "li"
def rdfXMLLiteral : Text := rdfNs ++ cps! "XMLLiteral"
def rdfSubject : Text := rdfNs ++ cps! "subject"
def rdfPredicate : Text := rdfNs ++ cps! "predicate"
def rdfObject : Text := rdfNs ++ cps! "object"
def rdfStatement : Text := rdfNs ++ cps! "Statement"

/-- 6.2.2 (as in the 6.1 summary, with `rdf:annotation` and `rdf:annotationNodeID`). -/
def coreSyntaxTerms : List Text :=
  [rdfRDF, rdfID, rdfAbout, rdfAnnotation, rdfAnnotationNodeID, rdfParseType, rdfResource,
   rdfNodeID, rdfDatatype, rdfVersion]

/-- 6.2.2 as printed in the production itself (without the two annotation terms). -/
def coreSyntaxTerms622 : List Text :=
  [rdfRDF, rdfID, rdfAbout, rdfParseType, rdfResource, rdfNodeID, rdfDatatype, rdfVersion]

/-- 6.2.4. -/
def oldTerms : List Text :=
  [rdfNs ++ cps! "aboutEach", rdfNs ++ cps! "aboutEachPrefix", rdfNs ++ cps! "bagID"]

/-- 6.2.5 `nodeElementIRIs ::= anyURI - ( coreSyntaxTerms | rdf:li | oldTerms )`. -/
def nodeElementIRI (i : Text) : Bool :=
  !(coreSyntaxTerms.contains i || i == rdfLi || oldTerms.contains i)

/-- 6.2.6 `propertyElementURIs ::= anyURI - ( coreSyntaxTerms | rdf:Description | oldTerms )`. -/
def propertyElementIRI (i : Text) : Bool :=
  !(coreSyntaxTerms.contains i || i == rdfDescription || oldTerms.contains i)

/-- 6.2.7 `propertyAttributeIRIs ::= anyURI - ( coreSyntaxTerms | rdf:Description | rdf:li |
oldTerms )`. -/
def propertyAttrIRI (i : Text) : Bool :=
  !(coreSyntaxTerms.contains i || i == rdfDescription || i == rdfLi || oldTerms.contains i)

/-- 6.2.38 `rdf-id`: an XML-Names `NCName` (`NameStartChar` without `:`, then `NameChar`s); the
code point ranges are those of `PN_CHARS_U` and `PN_CHARS` plus `.`. -/
def NCName : Re := .seq PN_CHARS_U (.star (.alt PN_CHARS (.chr 0x2E)))

/-! ## Parameters and contexts -/

/-- What RDF/XML delegates: IRI resolution (4.3, RFC 3986) and the base IRI of the document
(XML Base), the XPath serialisation of 6.2.17, and the comparison "1.2 or greater" of version
labels (RDF 1.2 Concepts 2.1). -/
structure XParams where
  P : Params
  docBase : Text
  xmlLiteral : List Node → Text
  atLeast12 : Text → Bool

/-- The inherited accessors of 5.1.2: base-iri, language, direction, version. -/
structure Ctx where
  base : Text
  lang : Text
  dir : Text
  version : Text

/-- 5.1.4: the IRI of an attribute.  Non-namespaced `ID`, `about`, `parseType`, `resource`,
`type`, `version` are in the RDF namespace; "Other non-namespaced ... values are forbidden". -/
def attrIri (a : Attr) : Except Err Text :=
  if !a.ns.isEmpty then .ok (a.ns ++ a.name)
  else if [cps! "ID", cps! "about", cps! "parseType", cps! "resource", cps! "type", cps! "version"].contains a.name
  then .ok (rdfNs ++ a.name)
  else .error .syntax

def lowerC (c : Nat) : Nat := if 0x41 ≤ c ∧ c ≤ 0x5A then c + 32 else c

/-- Unprefixed attribute names beginning with `xml` (case independent) are reserved (5.1.2). -/
def xmlReservedName (n : Text) : Bool := (n.take 3).map lowerC == cps! "xml"

def findAttr (ns name : Text) (as : List Attr) : Option Text :=
  (as.find? fun a => a.ns == ns && a.name == name).map Attr.value

/-- 5.1.2, `attributes` and the accessors set from them: `xml:lang`, `xml:base`, `rdf:version`,
and (version "1.2" or later) `its:dir` ("MUST be one of "ltr", "rtl", or the empty string") and
`its:version`; reserved XML names are dropped.  Returns the element's context and its
remaining attributes as (IRI, string-value) pairs; two attributes with the same IRI are an error
("Documents that have this are illegal"). -/
def elemCtx (X : XParams) (c : Ctx) (as : List Attr) : Except Err (Ctx × List (Text × Text)) := do
  let base := match findAttr xmlNs (cps! "base") as with
    | some b => X.P.resolve c.base b
    | none => c.base
  let lang := (findAttr xmlNs (cps! "lang") as).getD c.lang
  let rest := as.filter fun a => !(a.ns == xmlNs || (a.ns.isEmpty && xmlReservedName a.name) || a.ns == itsNs)
  let named ← rest.mapM fun a => do
    let i ← attrIri a
    pure (i, a.value)
  let version := ((named.find? fun p => p.1 == rdfVersion).map Prod.snd).getD c.version
  let dir ← if X.atLeast12 version then
      match findAttr itsNs (cps! "dir") as with
      | some d =>
          if d == cps! "ltr" || d == cps! "rtl" || d.isEmpty then pure d else throw (Err.badDirection d)
      | none => pure c.dir
    else pure c.dir
  let named := named.filter fun p => p.1 != rdfVersion
  if (named.map Prod.fst).eraseDups.length != named.length then throw Err.syntax
  pure ({ base, lang, dir, version }, named)

/-- 5.1.9: a literal without datatype: `xsd:string` if the language is empty, else a
language-tagged string, directional if the direction is not empty. -/
def mkLit (v lang dir : Text) : Term :=
  if lang.isEmpty then .lit v xsdString none none
  else if dir.isEmpty then .lit v rdfLangString (some lang) none
  else .lit v rdfDirLangString (some lang) (some (if dir == cps! "ltr" then .ltr else .rtl))

def isWsText (t : Text) : Bool := t.all fun c => c == 0x20 || c == 0x9 || c == 0xD || c == 0xA

def natText (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

/-! ## The processor state -/

structure XState where
  labels : List (Text × Nat)
  next : Nat
  /-- The graph being collected (reversed). -/
  out : List Triple
  /-- (base-iri, string-value) pairs of `rdf:ID` attributes seen (constraint-id, 4.4). -/
  ids : List (Text × Text)

abbrev XM := StateT XState (Except Err)

def xfail {α : Type} (e : Err := .syntax) : XM α := fun _ => .error e

def xfresh : XM Term := fun st => .ok (.bnode st.next, { st with next := st.next + 1 })

/-- 5.1.8: "all blank nodes identified by the same identifier represent the same blank node". -/
def xlabel (l : Text) : XM Term := fun st =>
  if !NCName.accepts l then .error .syntax
  else match st.labels.lookup l with
  | some n => .ok (.bnode n, st)
  | none => .ok (.bnode st.next, { st with labels := (l, st.next) :: st.labels, next := st.next + 1 })

def xemit (s p o : Term) : XM Unit := fun st => .ok ((), { st with out := ⟨s, p, o⟩ :: st.out })

/-- `idAttr` (6.2.23): `resolve(e, concat("#", a.string-value))`, with constraint-id. -/
def idIri (X : XParams) (c : Ctx) (v : Text) : XM Term := fun st =>
  if !NCName.accepts v then .error .syntax
  else if st.ids.contains (c.base, v) then .error .syntax
  else .ok (.iri (X.P.resolve c.base (0x23 :: v)), { st with ids := (c.base, v) :: st.ids })

/-- 6.3 Reification Rules. -/
def reify (r : Term) (t : Triple) : XM Unit := do
  xemit r (.iri rdfSubject) t.s
  xemit r (.iri rdfPredicate) t.p
  xemit r (.iri rdfObject) t.o
  xemit r (.iri rdfType) (.iri rdfStatement)

/-- The attributes of a property element, sorted by role. -/
structure PAttrs where
  id : Option Text := none
  ann : Option (Bool × Text) := none   -- (true = rdf:annotation, false = rdf:annotationNodeID)
  parseType : Option Text := none
  resource : Option Text := none
  nodeID : Option Text := none
  datatype : Option Text := none
  props : List (Text × Text) := []

def sortAttrs : List (Text × Text) → PAttrs → Except Err PAttrs
  | [], acc => .ok { acc with props := acc.props.reverse }
  | (i, v) :: r, acc =>
      if i == rdfID then sortAttrs r { acc with id := some v }
      else if i == rdfAnnotation then
        if acc.ann.isSome then .error .syntax else sortAttrs r { acc with ann := some (true, v) }
      else if i == rdfAnnotationNodeID then
        if acc.ann.isSome then .error .syntax else sortAttrs r { acc with ann := some (false, v) }
      else if i == rdfParseType then sortAttrs r { acc with parseType := some v }
      else if i == rdfResource then sortAttrs r { acc with resource := some v }
      else if i == rdfNodeID then sortAttrs r { acc with nodeID := some v }
      else if i == rdfDatatype then sortAttrs r { acc with datatype := some v }
      else if propertyAttrIRI i then sortAttrs r { acc with props := (i, v) :: acc.props }
      else .error .syntax

/-- "If the rdf:ID attribute a is given, the above statement is reified ...  If either the
rdf:annotation or rdf:annotationNodeID attributes a are given, the statement above is used to
create a triple term t, and the following statement is added: a.rdf-term rdf:reifies
t.rdf-term". -/
def finish (X : XParams) (c : Ctx) (pa : PAttrs) (t : Triple) : XM Unit := do
  xemit t.s t.p t.o
  match pa.id with
  | some v => do let i ← idIri X c v; reify i t
  | none => pure ()
  match pa.ann with
  | some (true, v) => xemit (.iri (X.P.resolve c.base v)) (.iri rdfReifies) (.tt t.s t.p t.o)
  | some (false, v) => do
      let b ← xlabel v
      xemit b (.iri rdfReifies) (.tt t.s t.p t.o)
  | none => pure ()

/-- The element children of a content list that must be `ws* (nodeElement ws*)*`. -/
def nodeKids : List Node → Option (List Node)
  | [] => some []
  | .text t :: r => if isWsText t then nodeKids r else none
  | e@(.elem _ _ _ _) :: r => (nodeKids r).map (e :: ·)

/-! ## The productions (6.2.9-6.2.22) -/

/-- 6.2.20: `n rdf:first f`, `n rdf:rest o` for consecutive cells, last `rdf:rest rdf:nil`. -/
def chain : List Term → List Term → XM Unit
  | [b], [f] => do
      xemit b (.iri rdfFirst) f
      xemit b (.iri rdfRest) (.iri rdfNil)
  | b :: b' :: bs, f :: fs => do
      xemit b (.iri rdfFirst) f
      xemit b (.iri rdfRest) b'
      chain (b' :: bs) fs
  | _, _ => pure ()

mutual
/-- 6.2.11 `nodeElement`; `preset` is the subject given by a synthetic `rdf:Description`
(6.2.18). Returns the node's subject. -/
def nodeElt (X : XParams) : Nat → Ctx → Node → XM Term
  | 0, _, _ => xfail .internal
  | _ + 1, _, .text _ => xfail
  | n + 1, c, .elem ns nm as kids => do
      let iri := ns ++ nm
      if !nodeElementIRI iri || ns.isEmpty then xfail
      let (c', named) ← match elemCtx X c as with
        | .ok r => pure r
        | .error e => xfail e
      let idA := (named.find? fun p => p.1 == rdfID).map Prod.snd
      let nidA := (named.find? fun p => p.1 == rdfNodeID).map Prod.snd
      let aboutA := (named.find? fun p => p.1 == rdfAbout).map Prod.snd
      let props := named.filter fun p => !(p.1 == rdfID || p.1 == rdfNodeID || p.1 == rdfAbout)
      if ([idA, nidA, aboutA].filter Option.isSome).length > 1 then xfail
      if !(props.all fun p => propertyAttrIRI p.1) then xfail
      let subj ← match idA, nidA, aboutA with
        | some v, _, _ => idIri X c' v
        | _, some v, _ => xlabel v
        | _, _, some v => pure (Term.iri (X.P.resolve c'.base v))
        | none, none, none => xfresh
      if iri != rdfDescription then xemit subj (.iri rdfType) (.iri iri)
      propAttrs X c' subj props
      propList X n c' subj 1 kids
      pure subj

/-- Property attributes of a node element (6.2.11) or empty property element (6.2.22):
`rdf:type` gives a type triple with the resolved IRI, the others a literal. -/
def propAttrs (X : XParams) (c : Ctx) (s : Term) : List (Text × Text) → XM Unit
  | [] => pure ()
  | (i, v) :: r => do
      if i == rdfType then xemit s (.iri rdfType) (.iri (X.P.resolve c.base v))
      else xemit s (.iri i) (mkLit v c.lang c.dir)
      propAttrs X c s r

/-- 6.2.13 `propertyEltList ::= ws* (propertyElt ws*)*`, threading the li-counter of the
parent node element (6.4). -/
def propList (X : XParams) : Nat → Ctx → Term → Nat → List Node → XM Unit
  | 0, _, _, _, _ => xfail .internal
  | _ + 1, _, _, _, [] => pure ()
  | n + 1, c, s, li, .text t :: r => if isWsText t then propList X n c s li r else xfail
  | n + 1, c, s, li, e :: r => do
      let li' ← propElt X n c s li e
      propList X n c s li' r

/-- 6.2.14 `propertyElt` and its alternatives 6.2.15-6.2.22. -/
def propElt (X : XParams) : Nat → Ctx → Term → Nat → Node → XM Nat
  | 0, _, _, _, _ => xfail .internal
  | _ + 1, _, _, _, .text _ => xfail
  | n + 1, c, s, li, .elem ns nm as kids => do
      let iri0 := ns ++ nm
      if !propertyElementIRI iri0 || ns.isEmpty then xfail
      -- 6.2.14 / 6.4: rdf:li becomes rdf:_n, and the counter is incremented
      let (iri, li') := if iri0 == rdfLi then (rdfNs ++ (0x5F :: natText li), li + 1) else (iri0, li)
      let (c', named) ← match elemCtx X c as with
        | .ok r => pure r
        | .error e => xfail e
      let pa ← match sortAttrs named {} with
        | .ok r => pure r
        | .error e => xfail e
      let p := Term.iri iri
      let noValueAttrs := pa.resource.isNone && pa.nodeID.isNone && pa.datatype.isNone && pa.props.isEmpty
      match pa.parseType with
      | some pt =>
          if !noValueAttrs then xfail
          if pt == cps! "Resource" then do
            -- 6.2.18
            let b ← xfresh
            finish X c' pa ⟨s, p, b⟩
            propList X n c' b 1 kids
          else if pt == cps! "Collection" then do
            -- 6.2.20
            let some elts := nodeKids kids | xfail
            let items ← nodeSeq X n c' elts
            let cells ← items.mapM fun _ => xfresh
            match cells with
            | [] => finish X c' pa ⟨s, p, .iri rdfNil⟩
            | h :: _ => do
                finish X c' pa ⟨s, p, h⟩
                chain cells items
          else if pt == cps! "Triple" then do
            -- 6.2.19: attributes == set(parseTriple) only
            if pa.id.isSome || pa.ann.isSome then xfail
            let some [e] := nodeKids kids | xfail
            let saved ← get
            set { saved with out := [] }
            let _ ← nodeElt X n c' e
            let st ← get
            let inner := st.out.eraseDups
            set { st with out := saved.out }
            match inner with
            | [t] => xemit s p (.tt t.s t.p t.o)
            | _ => xfail
          else
            -- 6.2.17 (Literal) and 6.2.21 (any other value)
            finish X c' pa ⟨s, p, .lit (X.xmlLiteral kids) rdfXMLLiteral none none⟩
      | none =>
          match kids with
          | [] =>
              -- 6.2.22 emptyPropertyElt
              if noValueAttrs then finish X c' pa ⟨s, p, mkLit [] c'.lang c'.dir⟩
              else do
                if pa.resource.isSome && pa.nodeID.isSome then xfail
                if pa.datatype.isSome && (pa.resource.isSome || pa.nodeID.isSome) then xfail
                let r ← match pa.resource, pa.nodeID with
                  | some v, _ => pure (Term.iri (X.P.resolve c'.base v))
                  | _, some v => xlabel v
                  | none, none => xfresh
                propAttrs X c' r pa.props
                finish X c' pa ⟨s, p, r⟩
          | [.text t] =>
              -- 6.2.16 literalPropertyElt
              if pa.resource.isSome || pa.nodeID.isSome || !pa.props.isEmpty then xfail
              match pa.datatype with
              | some d => finish X c' pa ⟨s, p, .lit t (X.P.resolve c'.base d) none none⟩
              | none => finish X c' pa ⟨s, p, mkLit t c'.lang c'.dir⟩
          | _ =>
              -- 6.2.15 resourcePropertyElt: ws* nodeElement ws*
              if !noValueAttrs then xfail
              let some [e] := nodeKids kids | xfail
              let o ← nodeElt X n c' e
              finish X c' pa ⟨s, p, o⟩
      pure li'

/-- A list of node elements, in document order. -/
def nodeSeq (X : XParams) : Nat → Ctx → List Node → XM (List Term)
  | 0, _, _ => xfail .internal
  | _ + 1, _, [] => pure []
  | n + 1, c, e :: r => do
      let t ← nodeElt X n c e
      let ts ← nodeSeq X n c r
      pure (t :: ts)

end

/-! ## Grammar start (6.2.1, 6.2.8, 6.2.9) -/

mutual
def Node.size : Node → Nat
  | .text _ => 1
  | .elem _ _ _ ks => 1 + Node.sizeList ks
def Node.sizeList : List Node → Nat
  | [] => 1
  | k :: ks => Node.size k + Node.sizeList ks
end

/-- The graph of an RDF/XML document whose document element is `root`: production `doc`
(`rdf:RDF` with `attributes == set()` after the accessor attributes are removed, then
`nodeElementList`), or a single `nodeElement` (6.2.1). -/
def parse (X : XParams) (root : Node) : Except Err (List Triple) :=
  let fuel := 2 * root.size + 4
  let c0 : Ctx := { base := X.docBase, lang := [], dir := [], version := [] }
  let st0 : XState := { labels := [], next := 0, out := [], ids := [] }
  let run : XM Unit := match root with
    | .elem ns nm as kids =>
        if ns ++ nm == rdfRDF then do
          let (c', named) ← match elemCtx X c0 as with
            | .ok r => pure r
            | .error e => xfail e
          if !named.isEmpty then xfail
          let some elts := nodeKids kids | xfail
          let _ ← nodeSeq X fuel c' elts
          pure ()
        else do
          let _ ← nodeElt X fuel c0 root
          pure ()
    | .text _ => xfail
  match run.run st0 with
  | .ok (_, st) => .ok st.out.reverse
  | .error e => .error e

def conforms (X : XParams) (root : Node) : Bool := (parse X root).toBool

/-- Test parameters: naive resolution, "1.2" and "1.2-basic" as the 1.2 version labels, and a
placeholder serialisation for XML literals (no test below uses one). -/
def testX (base : Text) : XParams :=
  { P := testParamsBase base, docBase := base, xmlLiteral := fun _ => [],
    atLeast12 := fun v => v == cps! "1.2" || v == cps! "1.2-basic" }

/-- Language tags compared case-insensitively (RDF 1.2 Concepts: language tags are
case-insensitive); the outputs of the document's examples use lower case. -/
def lowerTags : Term → Term
  | .lit l d (some t) dir => .lit l d (some (t.map lowerC)) dir
  | .tt s p o => .tt (lowerTags s) (lowerTags p) (lowerTags o)
  | t => t

def normalize (g : List Triple) : List Triple :=
  g.map fun t => ⟨lowerTags t.s, lowerTags t.p, lowerTags t.o⟩

end Owl2Verify.SemWeb.Full.Rdf12Syntax.Xml
