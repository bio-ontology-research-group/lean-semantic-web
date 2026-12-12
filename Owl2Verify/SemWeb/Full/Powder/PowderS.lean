import Owl2Verify.SemWeb.Full.Powder.Base

/-!
# POWDER Formal Semantics: POWDER-S and the semantic extension

Translation of FORMAL sections 2.2, 3 (3.1-3.3), 4.3, 4.4, 4.5 and 4.6 (informative):

* the fragment of OWL used by POWDER-S (class names given by `rdf:nodeID` or IRI,
  `owl:hasValue` restrictions, `owl:intersectionOf`, `owl:unionOf`, `owl:complementOf`,
  `owl:someValuesFrom` a pattern-restricted datatype, `rdfs:subClassOf`, `owl:equivalentClass`,
  annotations) as abstract syntax (`CE`, `SAxiom`) rather than RDF/XML;
* the POWDER-BASE to POWDER-S transformation `toS` (FORMAL 2.2, 3, 4.3-4.5);
* interpretations of that fragment (`Interp`): a domain, the denotation of URI references,
  of literals, property extensions `IEXT` and class extensions, following RDF Semantics
  (2004) and OWL Semantics as far as the fragment needs;
* the semantic extension of FORMAL 4.3 (`SE`) for `wdrs:matchesregex` and
  `wdrs:notmatchesregex`, and the informative extension of FORMAL 4.6 (`SE2`) for
  `wdrs:hasIRI`.

"POWDER-S MAY be created directly" and different transforms may "produce syntactically
different but semantically equivalent OWL/RDF": `toS` is one such transform, following the
examples of the document as closely as the text permits; it is compared with them in the
example files.
-/

namespace Owl2Verify.SemWeb.Full.Powder

/-! ## Abstract syntax of POWDER-S -/

/-- A class identified by `rdf:nodeID` (local to the document) or by an IRI (`rdf:ID`,
`rdf:about`, `rdf:resource`). -/
inductive CName where
  | node (n : String)
  | iri (i : String)
  deriving Repr, DecidableEq

/-- OWL class expressions used by POWDER-S. -/
inductive CE where
  | named (c : CName)
  /-- `owl:Restriction` with `owl:onProperty p` and `owl:hasValue v`. -/
  | hasValue (p : String) (v : Value)
  | inter (es : List CE)
  | union (es : List CE)
  | compl (e : CE)
  /-- FORMAL 4.6: `owl:someValuesFrom` an `xsd:string` restricted by an `xsd:pattern`. -/
  | someDT (p : String) (pattern : String)
  deriving Repr

mutual
/-- Structural Boolean equality of class expressions (kernel-reducible). -/
def CE.beq : CE → CE → Bool
  | .named a, .named b => a == b
  | .hasValue p v, .hasValue q w => p == q && v == w
  | .inter as, .inter bs => CE.beqList as bs
  | .union as, .union bs => CE.beqList as bs
  | .compl a, .compl b => CE.beq a b
  | .someDT p a, .someDT q b => p == q && a == b
  | _, _ => false

def CE.beqList : List CE → List CE → Bool
  | [], [] => true
  | a :: as, b :: bs => CE.beq a b && CE.beqList as bs
  | _, _ => false
end

instance : BEq CE := ⟨CE.beq⟩

/-- POWDER-S statements. -/
inductive SAxiom where
  | equiv (c : CName) (e : CE)
  | sub (c : CName) (e : CE)
  /-- Annotation of a class (`wdrs:text`, `wdrs:logo`, `rdfs:seeAlso`, `rdfs:label`, ...). -/
  | annot (c : CName) (p : String) (v : Value)
  /-- Annotation of the `owl:Ontology rdf:about=""` header (FORMAL 2.2). -/
  | ontAnnot (p : String) (v : Value)
  deriving Repr, BEq

/-! ## The transformation POWDER-BASE → POWDER-S -/

/-- The regular expression as an `xsd:string` literal (FORMAL 4.3, `rdf:datatype=...#string`). -/
def reLit (r : String) : Value := .typed r xsdString

def matchesP : String := wdrs "matchesregex"
def notmatchesP : String := wdrs "notmatchesregex"

/-- FORMAL 4.3 "express includeregex and excluderegex as owl:hasValue restrictions on
wdrs:matchesregex and wdrs:notmatchesregex respectively and build up an OWL Class to represent
the IRI set". -/
def restrOf : IriConstraint → Option CE
  | .regex .include r => some (.hasValue matchesP (reLit r))
  | .regex .exclude r => some (.hasValue notmatchesP (reLit r))
  | _ => none

def irisetCE (s : IriSet) : CE := .inter (s.filterMap restrOf)

/-- FORMAL 4.3 "the union of wdrs:notmatchesregex restrictions is used to define the
complements of iriset classes".  For an `excluderegex` the complement uses `matchesregex` (the
text only shows include constraints; see Observations). -/
def notRestrOf : IriConstraint → Option CE
  | .regex .include r => some (.hasValue notmatchesP (reLit r))
  | .regex .exclude r => some (.hasValue matchesP (reLit r))
  | _ => none

def notCE (s : IriSet) : CE := .union (s.filterMap notRestrOf)

/-- FORMAL 3.1 "there must be only one IRI set generated for each DR, possibly using
owl:unionOf". -/
def scopeCE : List IriSet → CE
  | [s] => irisetCE s
  | ss => .union (ss.map irisetCE)

/-- The complement of a DR's scope: the intersection of the complements of its IRI sets. -/
def notScopeCE : List IriSet → CE
  | [s] => notCE s
  | ss => .inter (ss.map notCE)

/-- How a descriptor is rendered (FORMAL 3.2, 3.2.2, 3.2.4, 3.3). -/
inductive Rendered where
  | restriction (e : CE)
  | typeClass (c : String)
  | annotation (p : String) (v : Value)

/-- FORMAL 3.2.1 (property restrictions), 3.2.2 (`typeof`, and `rdf:type` used directly),
3.2.4 (`sha1sum`, `certified` as restrictions; `displaytext` → `wdrs:text`, `displayicon` →
`wdrs:logo`, `seealso`/`label`/`comment` and the rdfs terms used directly → annotations),
3.3 (`tag` → `wdrs:tag`).  `supportedby` inside a descriptor set is not covered by FORMAL; it
is rendered as a restriction on the object property `wdrs:supportedby` (DR A.2). -/
def renderDescriptor : Descriptor → Rendered
  | .prop p v =>
    if p == rdfType then
      (match v with
        | .res c => .typeClass c
        | _ => .restriction (.hasValue p v))
    else if p == rdfsSeeAlso || p == rdfsLabel || p == rdfsComment then .annotation p v
    else .restriction (.hasValue p v)
  | .typeof c => .typeClass c
  | .displaytext s l => .annotation (wdrs "text") (.plain s l)
  | .displayicon u => .annotation (wdrs "logo") (.res u)
  | .seealso u => .annotation rdfsSeeAlso (.res u)
  | .label s l => .annotation rdfsLabel (.plain s l)
  | .comment s l => .annotation rdfsComment (.plain s l)
  | .sha1sum s => .restriction (.hasValue (wdrs "sha1sum") (.plain s none))
  | .certified b => .restriction (.hasValue (wdrs "certified") (.plain b none))
  | .supportedby u => .restriction (.hasValue (wdrs "supportedby") (.res u))
  | .tag t => .restriction (.hasValue (wdrs "tag") (.plain t none))

def aboutsetName : CName := .node "aboutset"

/-- The class definition of a descriptor or tag set: `name rdfs:subClassOf [ intersectionOf
(aboutset? typeof-classes... restrictions...) ]` plus the annotations (FORMAL 3.2, 3.2.2, 4.5:
"subsuming all resource classes created by descriptorset elements under the resource class that
is created by the aboutregex element"). -/
def setAxioms (about : Bool) (name : CName) (items : List Descriptor) : List SAxiom :=
  let rs := items.map renderDescriptor
  let types := rs.filterMap fun | .typeClass c => some (CE.named (.iri c)) | _ => none
  let restr := rs.filterMap fun | .restriction e => some e | _ => none
  let anns := rs.filterMap fun | .annotation p v => some (SAxiom.annot name p v) | _ => none
  .sub name (.inter ((if about then [CE.named aboutsetName] else []) ++ types ++ restr)) :: anns

/-- Counters for generated node identifiers (`iriset_n`, `descriptorset_n`, `tagset_n`). -/
structure Ctr where
  iri : Nat := 0
  ds : Nat := 0
  tag : Nat := 0
  deriving Repr, DecidableEq

/-- FORMAL 3 / 4.4: the class of a descriptor set: "if a descriptorset element has an ID of its
own, this is used in the POWDER-S document" (`xml:id` → `rdf:ID`), `src` → the external IRI
(3.2.3), `include`/`node` → `rdf:nodeID` (DR 2.8.1), otherwise a fresh `descriptorset_n`. -/
def dsName (c : Ctr) (ds : DescriptorSet) : CName × Ctr :=
  match ds.src, ds.includeRef, ds.xmlId, ds.node with
  | some s, _, _, _ => (.iri s, c)
  | none, some n, _, _ => (.node n, c)
  | none, none, some i, _ => (.iri ("#" ++ i), c)
  | none, none, none, some n => (.node n, c)
  | none, none, none, none => (.node ("descriptorset_" ++ toString (c.ds + 1)), { c with ds := c.ds + 1 })

/-- Axioms and class names of the descriptor sets of a DR (definitions only for sets that are
not references). -/
def dsListAxioms (about : Bool) : Ctr → List DescriptorSet → List SAxiom × List CName × Ctr
  | c, [] => ([], [], c)
  | c, ds :: rest =>
    let (n, c1) := dsName c ds
    let here := if ds.isReference then [] else setAxioms about n ds.items
    let (axs, ns, c2) := dsListAxioms about c1 rest
    (here ++ axs, n :: ns, c2)

/-- Tag sets (FORMAL 3.3): `tagset_n`, no `aboutset` (FORMAL 4.5 names descriptor sets only). -/
def tagListAxioms : Ctr → List TagSet → List SAxiom × List CName × Ctr
  | c, [] => ([], [], c)
  | c, t :: rest =>
    let n := CName.node ("tagset_" ++ toString (c.tag + 1))
    let c1 := { c with tag := c.tag + 1 }
    let (axs, ns, c2) := tagListAxioms c1 rest
    (setAxioms false n t.items ++ axs, n :: ns, c2)

def irisetName (k : Nat) : CName := .node ("iriset_" ++ toString k)
def irisetNotName (k : Nat) : CName := .node ("iriset_" ++ toString k ++ "_not")

/-- FORMAL 3 (Examples 3-2, 3-4): an unordered DR.  Each IRI set becomes a class `iriset_n`
equivalent to its definition, subsumed by every descriptor and tag set class of the DR. -/
def drAxioms (about : Bool) (c : Ctr) (r : DR) : List SAxiom × Ctr :=
  let rec defs : Ctr → List IriSet → List SAxiom × List CName × Ctr
    | c, [] => ([], [], c)
    | c, s :: rest =>
      let n := irisetName (c.iri + 1)
      let (axs, ns, c') := defs { c with iri := c.iri + 1 } rest
      (.equiv n (irisetCE s) :: axs, n :: ns, c')
  let (isAx, isNames, c1) := defs c r.irisets
  let (dsAx, dsNames, c2) := dsListAxioms about c1 r.descriptorsets
  let (tgAx, tgNames, c3) := tagListAxioms c2 r.tagsets
  let subs := isNames.flatMap fun i => (dsNames ++ tgNames).map fun d => SAxiom.sub i (.named d)
  (isAx ++ dsAx ++ tgAx ++ subs, c3)

/-- FORMAL 3.1 (Examples 3-8, 3-8b): an ordered list of DRs.  "the intersection of the iriset
of the current DR and the 'not' irisets from all preceding DRs is subsumed under the
descriptorset (or tagset) of the current DR"; "the final DR in the list's 'iriset_not' is not
used and may safely be omitted". -/
def olAxioms (about : Bool) : Ctr → List CName → List DR → List SAxiom × Ctr
  | c, _, [] => ([], c)
  | c, prevNots, r :: rest =>
    let k := c.iri + 1
    let n := irisetName k
    let raw := scopeCE r.irisets
    let defn := if prevNots.isEmpty then raw else .inter (raw :: prevNots.map CE.named)
    let notAx := if rest.isEmpty then [] else [SAxiom.equiv (irisetNotName k) (notScopeCE r.irisets)]
    let c1 := { c with iri := k }
    let (dsAx, dsNames, c2) := dsListAxioms about c1 r.descriptorsets
    let (tgAx, tgNames, c3) := tagListAxioms c2 r.tagsets
    let subs := (dsNames ++ tgNames).map fun d => SAxiom.sub n (.named d)
    let (axs, c4) := olAxioms about c3 (prevNots ++ [irisetNotName k]) rest
    (.equiv n defn :: notAx ++ dsAx ++ tgAx ++ subs ++ axs, c4)

/-- FORMAL 2.2: attribution children become annotations of the ontology header; `src`
attributes become `rdf:resource`.  `aboutregex` becomes the class `aboutset` (FORMAL 4.5). -/
def attrAxioms : AttrItem → List SAxiom
  | .issuedby s => [.ontAnnot (wdrs "issuedby") (.res s)]
  | .issued v => [.ontAnnot (wdrs "issued") (.plain v none)]
  | .validfrom v => [.ontAnnot (wdrs "validfrom") (.plain v none)]
  | .validuntil v => [.ontAnnot (wdrs "validuntil") (.plain v none)]
  | .certifiedby s => [.ontAnnot (wdrs "certifiedby") (.res s)]
  | .supportedby s => [.ontAnnot (wdrs "supportedby") (.res s)]
  | .abouthosts _ => []
  | .aboutregex r => [.equiv aboutsetName (.inter [.hasValue matchesP (reLit r)])]
  | .other p v => [.ontAnnot p v]

/-- Items of the document body. -/
def itemsAxioms (about : Bool) : Ctr → List Item → List SAxiom
  | _, [] => []
  | c, .dr r :: rest =>
    let (axs, c') := drAxioms about c r
    axs ++ itemsAxioms about c' rest
  | c, .ol rs :: rest =>
    let (axs, c') := olAxioms about c [] rs
    axs ++ itemsAxioms about c' rest
  | c, .descriptorset ds :: rest =>
    -- FORMAL 4.4: direct descriptions: a class, no subsumption of an IRI group
    let (axs, _, c') := dsListAxioms about c [ds]
    axs ++ itemsAxioms about c' rest
  | c, .tagset t :: rest =>
    let (axs, _, c') := tagListAxioms c [t]
    axs ++ itemsAxioms about c' rest

/-- FORMAL 2-4.5: the POWDER-BASE to POWDER-S transformation.  `more` becomes `rdfs:seeAlso`
of the header (FORMAL 2.2 last paragraph). -/
def toS (d : Doc) : List SAxiom :=
  d.attribution.flatMap attrAxioms ++
  d.more.map (fun s => SAxiom.ontAnnot rdfsSeeAlso (.res s)) ++
  itemsAxioms d.aboutregex.isSome {} d.items

/-- The full transformation POWDER → POWDER-BASE → POWDER-S. -/
def powderToS (cp : CanonParams) (d : Doc) : List SAxiom := toS (toBase cp d)

/-! ## Interpretations -/

/-- An interpretation of the POWDER-S fragment over a domain `D`: `IS` interprets URI
references, `LV` literals, `IEXT p x y` is "⟨x, y⟩ ∈ IEXT(p)", `IC` interprets class names
(for `rdf:nodeID` names this folds in the blank-node assignment). -/
structure Interp (D : Type) where
  IS : String → D
  LV : Value → D
  IEXT : D → D → D → Prop
  IC : CName → D → Prop

/-- Denotation of a value: `rdf:resource` values are URI references. -/
def Interp.val {D : Type} (I : Interp D) : Value → D
  | .res i => I.IS i
  | v => I.LV v

mutual
/-- Class extension of a class expression.  `pat` decides whether a string is in the value
space of `xsd:string` restricted by an `xsd:pattern` (FORMAL 4.6). -/
def ext {D : Type} (I : Interp D) (pat : String → String → Bool) : CE → D → Prop
  | .named c, x => I.IC c x
  | .hasValue p v, x => I.IEXT (I.IS p) x (I.val v)
  | .inter es, x => extAll I pat es x
  | .union es, x => extAny I pat es x
  | .compl e, x => ¬ ext I pat e x
  | .someDT p pt, x => ∃ s, I.IEXT (I.IS p) x (I.LV (.typed s xsdString)) ∧ pat pt s = true

def extAll {D : Type} (I : Interp D) (pat : String → String → Bool) : List CE → D → Prop
  | [], _ => True
  | e :: es, x => ext I pat e x ∧ extAll I pat es x

def extAny {D : Type} (I : Interp D) (pat : String → String → Bool) : List CE → D → Prop
  | [], _ => False
  | e :: es, x => ext I pat e x ∨ extAny I pat es x
end

/-- Satisfaction of a POWDER-S statement.  Annotations "do not receive any further semantics"
(FORMAL 2.2). -/
def satAx {D : Type} (I : Interp D) (pat : String → String → Bool) : SAxiom → Prop
  | .equiv c e => ∀ x, I.IC c x ↔ ext I pat e x
  | .sub c e => ∀ x, I.IC c x → ext I pat e x
  | .annot _ _ _ => True
  | .ontAnnot _ _ => True

/-- An interpretation satisfies a POWDER-S document. -/
def satDoc {D : Type} (I : Interp D) (pat : String → String → Bool) (axs : List SAxiom) : Prop :=
  ∀ a ∈ axs, satAx I pat a

/-! ## The semantic extension (FORMAL 4.3, fragment `#SE`) -/

/-- FORMAL 4.3: "⟨x, reg⟩ is in IEXT(I(wdrs:matchesregex)) if and only if: reg conforms with
regular expression syntax, AND there exist literal sss^^xsd:string and URI reference uuu such
that: uuu and sss satisfy the 1:1 correspondence between URI refrences and their string
representation, as specified in Section 6.4 of the RDF Concepts document [URIREF]. sss matches
the regular expression reg, AND I(uuu)=x", and the same for `wdrs:notmatchesregex` with "sss
does not match".  URI references are modelled as their strings, so the 1:1 correspondence is the
identity and `sss = uuu`; the regular expression is the value of the `xsd:string` literal. -/
def SE {D : Type} (eng : RegexEngine) (I : Interp D) : Prop :=
  ∀ (x : D) (reg : String),
    (I.IEXT (I.IS matchesP) x (I.LV (reLit reg)) ↔
      (eng.wf reg = true ∧ ∃ u, eng.matchesRe reg u = true ∧ I.IS u = x)) ∧
    (I.IEXT (I.IS notmatchesP) x (I.LV (reLit reg)) ↔
      (eng.wf reg = true ∧ ∃ u, eng.matchesRe reg u = false ∧ I.IS u = x))

/-- FORMAL 4.3 "wdrs:matchesregex rdfs:range xsd:string" (and for notmatchesregex), with
`isString y` meaning y is in the value space of xsd:string. -/
def RangeOK {D : Type} (I : Interp D) (isString : D → Prop) : Prop :=
  ∀ x y, (I.IEXT (I.IS matchesP) x y ∨ I.IEXT (I.IS notmatchesP) x y) → isString y

mutual
/-- FORMAL 4.3 "Software can distinguish those RDF graphs to which the extended semantics apply
by testing for the appearance of either the wdrs:matchesregex or the wdrs:notmatchesregex
resource as the object of a triple" (in the abstract syntax: as the property of a hasValue
restriction). -/
def ceUsesExtension : CE → Bool
  | .hasValue p _ => p == matchesP || p == notmatchesP
  | .inter es => ceListUsesExtension es
  | .union es => ceListUsesExtension es
  | .compl e => ceUsesExtension e
  | _ => false

def ceListUsesExtension : List CE → Bool
  | [] => false
  | e :: es => ceUsesExtension e || ceListUsesExtension es
end

def usesExtension (axs : List SAxiom) : Bool :=
  axs.any fun
    | .equiv _ e => ceUsesExtension e
    | .sub _ e => ceUsesExtension e
    | _ => false

/-! ## The informative OWL 2 variant (FORMAL 4.6, fragment `#SE2`) -/

def hasIRIP : String := wdrs "hasIRI"
def xsdAnyURI : String := nsXsd ++ "anyURI"

/-- FORMAL 4.6: "⟨x, sss⟩ is in IEXT(I(wdrs:hasIRI)) if and only if there exists URI reference
uuu such that: uuu and sss satisfy the 1:1 correspondence ... AND I(uuu)=x", with the declared
range `xsd:anyURI` (the literal is read as an `xsd:anyURI` literal). -/
def SE2 {D : Type} (I : Interp D) : Prop :=
  ∀ (x : D) (s : String), I.IEXT (I.IS hasIRIP) x (I.LV (.typed s xsdAnyURI)) ↔ I.IS s = x

/-- FORMAL 4.6 "wdrs:hasIRI rdf:type owl:FunctionalProperty". -/
def Functional {D : Type} (I : Interp D) (p : String) : Prop :=
  ∀ x y z, I.IEXT (I.IS p) x y → I.IEXT (I.IS p) x z → y = z

/-- FORMAL 4.6: the OWL 2 form of a POWDER-BASE IRI set (Example 4-7): includes as
`someValuesFrom` a pattern-restricted datatype, excludes as their complement. -/
def irisetCE2 (s : IriSet) : CE :=
  .inter (s.filterMap fun
    | .regex .include r => some (.someDT hasIRIP r)
    | .regex .exclude r => some (.compl (.someDT hasIRIP r))
    | _ => none)

end Owl2Verify.SemWeb.Full.Powder
