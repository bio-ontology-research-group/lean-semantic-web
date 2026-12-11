import Owl2Verify.SemWeb.Full.OwlXml.Validate
import Owl2Verify.SemWeb.Full.OwlXml.Struct

/-!
# From XML to structural objects (Sections 3.1, 3.2, 5)

Part 5a of `Owl2Verify.SemWeb.Full.OwlXml`: the total, executable mapping `fromXml` from an
XML element tree to an `OntologyDocument` (or an error).  It performs, in the order of
Section 5 ("To get to the OWL Ontology an OWL 2 XML serialization ontology document describes
one must: Resolve all the IRIs and expand the abbreviated IRIs in the above described way"):

1. schema validation and the prose constraints (`validateDoc`, `proseErrors`);
2. resolution of every `xsd:anyURI` value against the in-scope base IRI (`xml:base`; XML Base),
   where `xml:base` on an element is itself resolved against the base of its parent and the
   base of the root is a parameter (the IRI of the document);
3. expansion of every abbreviated IRI with the `Prefix` elements of the document;
4. the element-by-element reading as structural objects.

Literals of datatype `xsd:anyURI` are NOT resolved: a `Literal` element's text is copied
verbatim (Section 3.1).

The recursive functions take a fuel; `fromXml` supplies `root.size + 1`, which exceeds the depth
of every tree, so the fuel error cannot occur from `fromXml`.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-- Mapping context: the in-scope base IRI and the declared prefixes (prefix name without the
colon, resolved prefix IRI). -/
structure Ctx where
  base : IRI
  prefixes : List (String × IRI)

/-- Error constructor. -/
def fail {α : Type} (k d : String) : R α := .error ⟨k, d⟩

/-- The IRI of `rdf:PlainLiteral`. -/
def rdfPlainLiteral : IRI := "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"

/-- An `xsd:anyURI` value (Section 3.1): `whiteSpace=collapse`, then "resolved against the
respective base IRI". -/
def anyURIValue (P : Params) (c : Ctx) (v : String) : R IRI :=
  let v := collapse v
  if P.isAnyURI v then pure (P.resolve c.base v) else fail "anyURI" v

/-- Expansion of an abbreviated IRI (Syntax 2.4 as invoked by Section 3.1): split at the first
`:` into prefix name and remainder, look up the declaration, concatenate the prefix IRI and the
remainder.  A prefix without declaration is an error (the standard prefixes of Syntax Table 2
are NOT built in: Section 3.1 requires every prefix to be declared, see the Observations). -/
def expandAbbrev (c : Ctx) (s : String) : R IRI :=
  if !PrefixedName.test s then fail "abbreviatedIRI" s
  else
    let pn := prefixOf s
    let rp := String.ofList (s.toList.drop (pn.toList.length + 1))
    match c.prefixes.find? (fun p => p.1 == pn) with
    | some p => pure (p.2 ++ rp)
    | none => fail "undeclared-prefix" s

/-- Enter an element: apply `xml:base` (resolved against the parent's base). -/
def Ctx.enter (P : Params) (c : Ctx) (attrs : List (QName × String)) : R Ctx :=
  match lookupAttr attrs (xmlAttr "base") with
  | none => pure c
  | some b => do
      let r ← anyURIValue P c b
      pure { c with base := r }

/-- The IRI of an entity element: "one, and exactly one, of an IRI attribute or an
abbreviatedIRI attribute MUST appear"; an `abbreviatedIRI` is replaced by the expanded IRI. -/
def entityIRI (P : Params) (c : Ctx) (attrs : List (QName × String)) (what : String) : R IRI :=
  match lookupAttr attrs (attrName "IRI"), lookupAttr attrs (attrName "abbreviatedIRI") with
  | some v, none => anyURIValue P c v
  | none, some a => expandAbbrev c a
  | _, _ => fail "iri-attribute-count" what

/-- Open an element of the OWL namespace: new context, name, attributes, element children. -/
def openElem (P : Params) (c : Ctx) : XNode → R (Ctx × QName × List (QName × String) × List XNode)
  | .text _ => fail "text-node" ""
  | .elem q attrs ks =>
      if q.ns != owlNs then fail "foreign-element" q.loc
      else do
        let c' ← c.enter P attrs
        pure (c', q, attrs, (XNode.elem q attrs ks).elemKids)

/-- `Individual := NamedIndividual | AnonymousIndividual`. -/
def parseInd (P : Params) (c : Ctx) (n : XNode) : R Individual := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks with
  | "NamedIndividual", [] => pure (.named (← entityIRI P c' attrs q.loc))
  | "AnonymousIndividual", [] =>
      match lookupAttr attrs (attrName "nodeID") with
      | some v => pure (.anon (collapse v))
      | none => fail "missing-attribute" "nodeID"
  | _, _ => fail "unexpected-element" q.loc

/-- `ObjectProperty` element. -/
def parseObjProp (P : Params) (c : Ctx) (n : XNode) : R IRI := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks with
  | "ObjectProperty", [] => entityIRI P c' attrs q.loc
  | _, _ => fail "unexpected-element" q.loc

/-- `ObjectPropertyExpression := ObjectProperty | ObjectInverseOf( ObjectProperty )`. -/
def parseOPE (P : Params) (c : Ctx) (n : XNode) : R OPE := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks with
  | "ObjectProperty", [] => pure (.prop (← entityIRI P c' attrs q.loc))
  | "ObjectInverseOf", [k] => pure (.inv (← parseObjProp P c' k))
  | _, _ => fail "unexpected-element" q.loc

/-- `DataProperty` element. -/
def parseDP (P : Params) (c : Ctx) (n : XNode) : R IRI := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks with
  | "DataProperty", [] => entityIRI P c' attrs q.loc
  | _, _ => fail "unexpected-element" q.loc

/-- `AnnotationProperty` element. -/
def parseAP (P : Params) (c : Ctx) (n : XNode) : R IRI := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks with
  | "AnnotationProperty", [] => entityIRI P c' attrs q.loc
  | _, _ => fail "unexpected-element" q.loc

/-- `Datatype` element. -/
def parseDatatype (P : Params) (c : Ctx) (n : XNode) : R IRI := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks with
  | "Datatype", [] => entityIRI P c' attrs q.loc
  | _, _ => fail "unexpected-element" q.loc

/-- `Class` element. -/
def parseClassName (P : Params) (c : Ctx) (n : XNode) : R IRI := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks with
  | "Class", [] => entityIRI P c' attrs q.loc
  | _, _ => fail "unexpected-element" q.loc

/-- `Literal` (Section 3.1: not resolved; Section 3.4 type `Literal`).  `xml:lang` (nonempty)
gives a language-tagged string; `datatypeIRI` (an `anyURI`, resolved) a typed literal; neither
a plain literal without language.  Both together are accepted only when the datatype is
`rdf:PlainLiteral` (the structural specification has no literal with both). -/
def parseLiteral (P : Params) (c : Ctx) (n : XNode) : R Literal := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks with
  | "Literal", [] =>
      let lex := n.textContent
      let lang := match lookupAttr attrs (xmlAttr "lang") with
        | some l => if l == "" then none else some l
        | none => none
      match lookupAttr attrs (attrName "datatypeIRI"), lang with
      | none, none => pure (.plain lex)
      | none, some l => pure (.lang lex l)
      | some d, none => pure (.typed lex (← anyURIValue P c' d))
      | some d, some l =>
          let dt ← anyURIValue P c' d
          if dt == rdfPlainLiteral then pure (.lang lex l)
          else fail "literal-lang-and-datatype" lex
  | _, _ => fail "unexpected-element" q.loc

/-- `FacetRestriction`: attribute `facet` (an `anyURI`) and one `Literal`. -/
def parseFacet (P : Params) (c : Ctx) (n : XNode) : R FacetRestriction := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks, lookupAttr attrs (attrName "facet") with
  | "FacetRestriction", [l], some f =>
      pure ⟨← anyURIValue P c' f, ← parseLiteral P c' l⟩
  | "FacetRestriction", _, _ => fail "malformed" "FacetRestriction"
  | _, _, _ => fail "unexpected-element" q.loc

/-- `DataRange` (Syntax 7), fuel on the nesting depth. -/
def parseDR (P : Params) : Nat → Ctx → XNode → R DataRange
  | 0, _, _ => fail "fuel" ""
  | f + 1, c, n => do
      let (c', q, attrs, ks) ← openElem P c n
      match q.loc, ks with
      | "Datatype", [] => pure (.datatype (← entityIRI P c' attrs q.loc))
      | "DataIntersectionOf", ks => pure (.intersection (DRs.ofList (← ks.mapM (parseDR P f c'))))
      | "DataUnionOf", ks => pure (.union (DRs.ofList (← ks.mapM (parseDR P f c'))))
      | "DataComplementOf", [k] => pure (.complement (← parseDR P f c' k))
      | "DataOneOf", ks => pure (.oneOf (← ks.mapM (parseLiteral P c')))
      | "DatatypeRestriction", dt :: fs =>
          pure (.restriction (← parseDatatype P c' dt) (← fs.mapM (parseFacet P c')))
      | _, _ => fail "unexpected-element" q.loc

/-- The attribute `cardinality`. -/
def cardinalityAttr (attrs : List (QName × String)) : R Nat :=
  match lookupAttr attrs (attrName "cardinality") with
  | none => fail "missing-attribute" "cardinality"
  | some v =>
      match parseNonNeg v with
      | some n => pure n
      | none => fail "invalid-attribute-value" v

/-- `ClassExpression` (Syntax 8), fuel on the nesting depth. -/
def parseCE (P : Params) : Nat → Ctx → XNode → R ClassExpr
  | 0, _, _ => fail "fuel" ""
  | f + 1, c, n => do
      let (c', q, attrs, ks) ← openElem P c n
      match q.loc, ks with
      | "Class", [] => pure (.cls (← entityIRI P c' attrs q.loc))
      | "ObjectIntersectionOf", ks => pure (.intersection (CEs.ofList (← ks.mapM (parseCE P f c'))))
      | "ObjectUnionOf", ks => pure (.union (CEs.ofList (← ks.mapM (parseCE P f c'))))
      | "ObjectComplementOf", [k] => pure (.complement (← parseCE P f c' k))
      | "ObjectOneOf", ks => pure (.oneOf (← ks.mapM (parseInd P c')))
      | "ObjectSomeValuesFrom", [p, k] => pure (.someValuesFrom (← parseOPE P c' p) (← parseCE P f c' k))
      | "ObjectAllValuesFrom", [p, k] => pure (.allValuesFrom (← parseOPE P c' p) (← parseCE P f c' k))
      | "ObjectHasValue", [p, i] => pure (.hasValue (← parseOPE P c' p) (← parseInd P c' i))
      | "ObjectHasSelf", [p] => pure (.hasSelf (← parseOPE P c' p))
      | "ObjectMinCardinality", [p] => pure (.minCard (← cardinalityAttr attrs) (← parseOPE P c' p))
      | "ObjectMinCardinality", [p, k] =>
          pure (.minCardQ (← cardinalityAttr attrs) (← parseOPE P c' p) (← parseCE P f c' k))
      | "ObjectMaxCardinality", [p] => pure (.maxCard (← cardinalityAttr attrs) (← parseOPE P c' p))
      | "ObjectMaxCardinality", [p, k] =>
          pure (.maxCardQ (← cardinalityAttr attrs) (← parseOPE P c' p) (← parseCE P f c' k))
      | "ObjectExactCardinality", [p] => pure (.exactCard (← cardinalityAttr attrs) (← parseOPE P c' p))
      | "ObjectExactCardinality", [p, k] =>
          pure (.exactCardQ (← cardinalityAttr attrs) (← parseOPE P c' p) (← parseCE P f c' k))
      | "DataSomeValuesFrom", ks@(_ :: _ :: _) =>
          match ks.reverse with
          | d :: ps => pure (.dataSomeValuesFrom (← ps.reverse.mapM (parseDP P c')) (← parseDR P f c' d))
          | [] => fail "malformed" "DataSomeValuesFrom"
      | "DataAllValuesFrom", ks@(_ :: _ :: _) =>
          match ks.reverse with
          | d :: ps => pure (.dataAllValuesFrom (← ps.reverse.mapM (parseDP P c')) (← parseDR P f c' d))
          | [] => fail "malformed" "DataAllValuesFrom"
      | "DataHasValue", [p, l] => pure (.dataHasValue (← parseDP P c' p) (← parseLiteral P c' l))
      | "DataMinCardinality", [p] => pure (.dataMinCard (← cardinalityAttr attrs) (← parseDP P c' p))
      | "DataMinCardinality", [p, d] =>
          pure (.dataMinCardQ (← cardinalityAttr attrs) (← parseDP P c' p) (← parseDR P f c' d))
      | "DataMaxCardinality", [p] => pure (.dataMaxCard (← cardinalityAttr attrs) (← parseDP P c' p))
      | "DataMaxCardinality", [p, d] =>
          pure (.dataMaxCardQ (← cardinalityAttr attrs) (← parseDP P c' p) (← parseDR P f c' d))
      | "DataExactCardinality", [p] => pure (.dataExactCard (← cardinalityAttr attrs) (← parseDP P c' p))
      | "DataExactCardinality", [p, d] =>
          pure (.dataExactCardQ (← cardinalityAttr attrs) (← parseDP P c' p) (← parseDR P f c' d))
      | _, _ => fail "unexpected-element" q.loc

/-- The IRI inside an `IRI` or `AbbreviatedIRI` element (annotation subjects and values,
domains and ranges of annotation properties); `none` if the element is something else. -/
def parseIRIElem (P : Params) (c : Ctx) (n : XNode) : R IRI := do
  let (c', q, _, ks) ← openElem P c n
  match q.loc, ks with
  | "IRI", [] => anyURIValue P c' n.textContent
  | "AbbreviatedIRI", [] => expandAbbrev c' n.textContent
  | _, _ => fail "unexpected-element" q.loc

/-- `AnnotationValue`: `IRI | AbbreviatedIRI | AnonymousIndividual | Literal`. -/
def parseAnnVal (P : Params) (c : Ctx) (n : XNode) : R AnnVal :=
  match n with
  | .text _ => fail "text-node" ""
  | .elem q _ _ =>
      match q.loc with
      | "IRI" => do pure (.iri (← parseIRIElem P c n))
      | "AbbreviatedIRI" => do pure (.iri (← parseIRIElem P c n))
      | "AnonymousIndividual" => do
          match (← parseInd P c n) with
          | .anon id => pure (.anon id)
          | .named i => pure (.iri i)
      | "Literal" => do pure (.lit (← parseLiteral P c n))
      | _ => fail "unexpected-element" q.loc

/-- `AnnotationSubject`: `IRI | AbbreviatedIRI | AnonymousIndividual`. -/
def parseAnnSubj (P : Params) (c : Ctx) (n : XNode) : R AnnSubj :=
  match n with
  | .text _ => fail "text-node" ""
  | .elem q _ _ =>
      match q.loc with
      | "IRI" => do pure (.iri (← parseIRIElem P c n))
      | "AbbreviatedIRI" => do pure (.iri (← parseIRIElem P c n))
      | "AnonymousIndividual" => do
          match (← parseInd P c n) with
          | .anon id => pure (.anon id)
          | .named i => pure (.iri i)
      | _ => fail "unexpected-element" q.loc

/-- `Annotation` (Syntax 10.1): leading annotations of the annotation, the property, the
value.  Fuel on the nesting depth. -/
def parseAnn (P : Params) : Nat → Ctx → XNode → R Annotation
  | 0, _, _ => fail "fuel" ""
  | f + 1, c, n => do
      let (c', q, _, ks) ← openElem P c n
      if q.loc != "Annotation" then fail "unexpected-element" q.loc
      else
        let anns := ks.takeWhile (fun k => k.qname.loc == "Annotation")
        match ks.dropWhile (fun k => k.qname.loc == "Annotation") with
        | [p, v] =>
            pure (.mk (Anns.ofList (← anns.mapM (parseAnn P f c'))) (← parseAP P c' p)
              (← parseAnnVal P c' v))
        | _ => fail "malformed" "Annotation"

/-- One of the six entity elements. -/
def parseEntity (P : Params) (c : Ctx) (n : XNode) : R Entity := do
  let (c', q, attrs, ks) ← openElem P c n
  let k? : Option EntityKind := match q.loc with
    | "Class" => some .cls
    | "Datatype" => some .datatype
    | "ObjectProperty" => some .objectProperty
    | "DataProperty" => some .dataProperty
    | "AnnotationProperty" => some .annotationProperty
    | "NamedIndividual" => some .namedIndividual
    | _ => none
  match k?, ks with
  | some k, [] => pure ⟨k, ← entityIRI P c' attrs q.loc⟩
  | _, _ => fail "unexpected-element" q.loc

/-- `SubObjectPropertyExpression`: `ObjectPropertyChain` element or an expression. -/
def parseSubOPE (P : Params) (c : Ctx) (n : XNode) : R SubOPE :=
  match n with
  | .text _ => fail "text-node" ""
  | .elem q _ _ =>
      if q.loc == "ObjectPropertyChain" then do
        let (c', _, _, ks) ← openElem P c n
        pure (.chain (← ks.mapM (parseOPE P c')))
      else do pure (.prop (← parseOPE P c n))

/-- The `Axiom` group (Syntax 9, 10): annotations first, then the arguments by element name;
fuel on the depth of nested expressions. -/
def parseAxiom (P : Params) (f : Nat) (c : Ctx) (n : XNode) : R Axiom := do
  let (c', q, _, ks0) ← openElem P c n
  let anns := ks0.takeWhile (fun k => k.qname.loc == "Annotation")
  let ks := ks0.dropWhile (fun k => k.qname.loc == "Annotation")
  let annsP ← anns.mapM (parseAnn P f c')
  let body : AxiomBody ← match q.loc, ks with
    | "Declaration", [e] => pure (.declaration (← parseEntity P c' e))
    | "SubClassOf", [a, b] => pure (.subClassOf (← parseCE P f c' a) (← parseCE P f c' b))
    | "EquivalentClasses", ks => pure (.equivalentClasses (← ks.mapM (parseCE P f c')))
    | "DisjointClasses", ks => pure (.disjointClasses (← ks.mapM (parseCE P f c')))
    | "DisjointUnion", k :: ks => pure (.disjointUnion (← parseClassName P c' k) (← ks.mapM (parseCE P f c')))
    | "SubObjectPropertyOf", [a, b] => pure (.subObjectPropertyOf (← parseSubOPE P c' a) (← parseOPE P c' b))
    | "EquivalentObjectProperties", ks => pure (.equivalentObjectProperties (← ks.mapM (parseOPE P c')))
    | "DisjointObjectProperties", ks => pure (.disjointObjectProperties (← ks.mapM (parseOPE P c')))
    | "InverseObjectProperties", [a, b] => pure (.inverseObjectProperties (← parseOPE P c' a) (← parseOPE P c' b))
    | "ObjectPropertyDomain", [a, b] => pure (.objectPropertyDomain (← parseOPE P c' a) (← parseCE P f c' b))
    | "ObjectPropertyRange", [a, b] => pure (.objectPropertyRange (← parseOPE P c' a) (← parseCE P f c' b))
    | "FunctionalObjectProperty", [a] => pure (.functionalObjectProperty (← parseOPE P c' a))
    | "InverseFunctionalObjectProperty", [a] => pure (.inverseFunctionalObjectProperty (← parseOPE P c' a))
    | "ReflexiveObjectProperty", [a] => pure (.reflexiveObjectProperty (← parseOPE P c' a))
    | "IrreflexiveObjectProperty", [a] => pure (.irreflexiveObjectProperty (← parseOPE P c' a))
    | "SymmetricObjectProperty", [a] => pure (.symmetricObjectProperty (← parseOPE P c' a))
    | "AsymmetricObjectProperty", [a] => pure (.asymmetricObjectProperty (← parseOPE P c' a))
    | "TransitiveObjectProperty", [a] => pure (.transitiveObjectProperty (← parseOPE P c' a))
    | "SubDataPropertyOf", [a, b] => pure (.subDataPropertyOf (← parseDP P c' a) (← parseDP P c' b))
    | "EquivalentDataProperties", ks => pure (.equivalentDataProperties (← ks.mapM (parseDP P c')))
    | "DisjointDataProperties", ks => pure (.disjointDataProperties (← ks.mapM (parseDP P c')))
    | "DataPropertyDomain", [a, b] => pure (.dataPropertyDomain (← parseDP P c' a) (← parseCE P f c' b))
    | "DataPropertyRange", [a, b] => pure (.dataPropertyRange (← parseDP P c' a) (← parseDR P f c' b))
    | "FunctionalDataProperty", [a] => pure (.functionalDataProperty (← parseDP P c' a))
    | "DatatypeDefinition", [a, b] => pure (.datatypeDefinition (← parseDatatype P c' a) (← parseDR P f c' b))
    | "HasKey", ce :: rest =>
        let ops := rest.takeWhile (fun k => k.qname.loc == "ObjectProperty" || k.qname.loc == "ObjectInverseOf")
        let dps := rest.dropWhile (fun k => k.qname.loc == "ObjectProperty" || k.qname.loc == "ObjectInverseOf")
        pure (.hasKey (← parseCE P f c' ce) (← ops.mapM (parseOPE P c')) (← dps.mapM (parseDP P c')))
    | "SameIndividual", ks => pure (.sameIndividual (← ks.mapM (parseInd P c')))
    | "DifferentIndividuals", ks => pure (.differentIndividuals (← ks.mapM (parseInd P c')))
    | "ClassAssertion", [a, b] => pure (.classAssertion (← parseCE P f c' a) (← parseInd P c' b))
    | "ObjectPropertyAssertion", [a, b, d] =>
        pure (.objectPropertyAssertion (← parseOPE P c' a) (← parseInd P c' b) (← parseInd P c' d))
    | "NegativeObjectPropertyAssertion", [a, b, d] =>
        pure (.negativeObjectPropertyAssertion (← parseOPE P c' a) (← parseInd P c' b) (← parseInd P c' d))
    | "DataPropertyAssertion", [a, b, d] =>
        pure (.dataPropertyAssertion (← parseDP P c' a) (← parseInd P c' b) (← parseLiteral P c' d))
    | "NegativeDataPropertyAssertion", [a, b, d] =>
        pure (.negativeDataPropertyAssertion (← parseDP P c' a) (← parseInd P c' b) (← parseLiteral P c' d))
    | "AnnotationAssertion", [a, b, d] =>
        pure (.annotationAssertion (← parseAP P c' a) (← parseAnnSubj P c' b) (← parseAnnVal P c' d))
    | "SubAnnotationPropertyOf", [a, b] => pure (.subAnnotationPropertyOf (← parseAP P c' a) (← parseAP P c' b))
    | "AnnotationPropertyDomain", [a, b] => pure (.annotationPropertyDomain (← parseAP P c' a) (← parseIRIElem P c' b))
    | "AnnotationPropertyRange", [a, b] => pure (.annotationPropertyRange (← parseAP P c' a) (← parseIRIElem P c' b))
    | _, _ => fail "unexpected-element" q.loc
  pure ⟨annsP, body⟩

/-- A `Prefix` element: `name` and `IRI` (an `anyURI`, resolved against the base in scope at the
`Prefix` element, i.e. that of the `Ontology` element). -/
def parsePrefix (P : Params) (c : Ctx) (n : XNode) : R PrefixDecl := do
  let (c', q, attrs, ks) ← openElem P c n
  match q.loc, ks, lookupAttr attrs (attrName "name"), lookupAttr attrs (attrName "IRI") with
  | "Prefix", [], some nm, some i => pure ⟨nm, ← anyURIValue P c' i⟩
  | _, _, _, _ => fail "malformed" "Prefix"

/-- An `Import` element: its text is an `anyURI`, resolved. -/
def parseImport (P : Params) (c : Ctx) (n : XNode) : R IRI := do
  let (c', q, _, ks) ← openElem P c n
  match q.loc, ks with
  | "Import", [] => anyURIValue P c' n.textContent
  | _, _ => fail "malformed" "Import"

/-- The mapping of the `Ontology` element, given the document base IRI. -/
def parseOntologyDoc (P : Params) (docBase : IRI) (f : Nat) (root : XNode) : R OntologyDocument := do
  let (c0, q, attrs, ks) ← openElem P ⟨docBase, []⟩ root
  if q.loc != "Ontology" then fail "root-not-ontology" q.loc
  else
    let prefs := ks.takeWhile (fun k => k.qname.loc == "Prefix")
    let r1 := ks.dropWhile (fun k => k.qname.loc == "Prefix")
    let imps := r1.takeWhile (fun k => k.qname.loc == "Import")
    let r2 := r1.dropWhile (fun k => k.qname.loc == "Import")
    let anns := r2.takeWhile (fun k => k.qname.loc == "Annotation")
    let axs := r2.dropWhile (fun k => k.qname.loc == "Annotation")
    let decls ← prefs.mapM (parsePrefix P c0)
    let c : Ctx := { c0 with prefixes := decls.map (fun d => (d.name, d.iri)) }
    let oi ← match lookupAttr attrs (attrName "ontologyIRI") with
      | none => pure none
      | some v => do pure (some (← anyURIValue P c0 v))
    let vi ← match lookupAttr attrs (attrName "versionIRI") with
      | none => pure none
      | some v => do pure (some (← anyURIValue P c0 v))
    let is ← imps.mapM (parseImport P c)
    let as ← anns.mapM (parseAnn P f c)
    let xs ← axs.mapM (parseAxiom P f c)
    pure ⟨decls, ⟨oi, vi, is, as, xs⟩⟩

/-- Executable XML-to-structure mapping (total): validate against the schema (Section 3.4) and
the prose constraints (Section 3.1), then map.  The first error is reported. -/
def fromXml (P : Params) (docBase : IRI) (root : XNode) : R OntologyDocument :=
  match validateDoc P root ++ proseErrors P root with
  | e :: _ => .error e
  | [] => parseOntologyDoc P docBase (root.size + 1) root

end Owl2Verify.SemWeb.Full.OwlXml
