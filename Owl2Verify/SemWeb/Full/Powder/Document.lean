import Owl2Verify.SemWeb.Full.Powder.Grouping

/-!
# POWDER: Description Resources — document structure, conformance, vocabulary

Translation of <https://www.w3.org/TR/powder-dr/> ("DR" below, W3C Recommendation,
1 September 2009) together with the errata page <https://www.w3.org/2007/powder/powder-errata>
(media-type `charset` parameter; removal of the range of `wdrs:describedby`).

* the abstract syntax of POWDER (and POWDER-BASE) documents: `attribution`, `dr`, `ol`,
  `iriset`, `descriptorset`, `tagset`, `more` (DR 2.1-2.8, Appendix A.1);
* the document conformance criteria (DR 2.9: "complies with the requirements set out in
  sections 2.1 - 2.8 plus sections 5.2 and 5.3") as a decidable check, with the
  datatype tests (`xsd:dateTime`, IRI syntax) and the knowledge whether an IRI names a class or
  property as parameters;
* the POWDER-S vocabulary of DR Appendix A.2, the media types (Appendices B, C and the
  erratum), the `describedby` relation (Appendix D, 4.1.4 and the erratum);
* temporal validity (DR 5.2) and error codes (DR 3.1).

The processor (`describe(u)`, DR 3) is in `Processor.lean`.
-/

namespace Owl2Verify.SemWeb.Full.Powder

/-! ## Namespaces (DR 1.2, FORMAL 1.1 Table 1) -/

def nsWdr : String := "http://www.w3.org/2007/05/powder#"
def nsWdrs : String := "http://www.w3.org/2007/05/powder-s#"
def nsRdf : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def nsRdfs : String := "http://www.w3.org/2000/01/rdf-schema#"
def nsOwl : String := "http://www.w3.org/2002/07/owl#"
def nsXsd : String := "http://www.w3.org/2001/XMLSchema#"

def wdrs (ln : String) : String := nsWdrs ++ ln
def rdfType : String := nsRdf ++ "type"
def rdfsSeeAlso : String := nsRdfs ++ "seeAlso"
def rdfsLabel : String := nsRdfs ++ "label"
def rdfsComment : String := nsRdfs ++ "comment"
def xsdString : String := nsXsd ++ "string"

/-! ## Abstract syntax (DR 2, Appendix A.1) -/

/-- The value of an RDF property in a descriptor set (DR 2.1: "only RDF properties that take
literals (including XML Literals) or values for the rdf:resource attribute so long as this does
not point to a blank node").  `blank` exists only so that the prohibition can be checked. -/
inductive Value where
  | plain (s : String) (lang : Option String)
  | typed (s : String) (dt : String)
  | res (iri : String)
  | xmlLiteral (s : String)
  | blank (id : String)
  deriving Repr, DecidableEq

/-- Child elements of `descriptorset` and `tagset` (DR 2.1, 2.6-2.8, 5.2, 5.3, A.1;
FORMAL 3.2, 3.3). -/
inductive Descriptor where
  /-- An RDF property from any vocabulary, including `rdf:type` and `rdfs:seeAlso/label/comment`
  written directly. -/
  | prop (p : String) (v : Value)
  | typeof (src : String)
  | displaytext (s : String) (lang : Option String)
  | displayicon (src : String)
  | seealso (src : String)
  | label (s : String) (lang : Option String)
  | comment (s : String) (lang : Option String)
  | sha1sum (s : String)
  | certified (b : String)
  | supportedby (src : String)
  | tag (s : String)
  deriving Repr, DecidableEq

/-- `descriptorset` with its attributes `src`, `include`, `node`, `xml:id` (A.1). -/
structure DescriptorSet where
  xmlId : Option String := none
  node : Option String := none
  includeRef : Option String := none
  src : Option String := none
  items : List Descriptor := []
  deriving Repr, DecidableEq

/-- `tagset` (DR 2.7): "At least 1 tag plus any number of seealso, label, comment". -/
structure TagSet where
  items : List Descriptor
  deriving Repr, DecidableEq

/-- `dr` (A.1): "iriset (1 or more) plus either 1 descriptorset, 1 tagset or both". -/
structure DR where
  irisets : List IriSet
  descriptorsets : List DescriptorSet := []
  tagsets : List TagSet := []
  deriving Repr, DecidableEq

/-- Child elements of `attribution` (DR 2.1, 2.3, 5.2, 5.3, A.1; FORMAL 2). -/
inductive AttrItem where
  | issuedby (src : String)
  | issued (v : String)
  | validfrom (v : String)
  | validuntil (v : String)
  | certifiedby (src : String)
  | supportedby (src : String)
  | abouthosts (v : String)
  /-- POWDER-BASE only (FORMAL 4.5). -/
  | aboutregex (v : String)
  /-- "Arbitrary OWL annotation properties that describe the POWDER document" (DR 2.1). -/
  | other (p : String) (v : Value)
  deriving Repr, DecidableEq

/-- Top-level content of `powder` other than `attribution` and `more` (A.1: "attribution,
dr, ol, descriptorset, tagset, more"). -/
inductive Item where
  | dr (d : DR)
  | ol (ds : List DR)
  | descriptorset (d : DescriptorSet)
  | tagset (t : TagSet)
  deriving Repr, DecidableEq

/-- A POWDER (or POWDER-BASE) document.  `attributions` lists every `attribution` element so
that "exactly one" can be checked. -/
structure Doc where
  attributions : List (List AttrItem)
  more : List String := []
  items : List Item
  deriving Repr, DecidableEq

/-- The (first) attribution's items. -/
def Doc.attribution (d : Doc) : List AttrItem := d.attributions.head?.getD []

/-- The `abouthosts` value, if any. -/
def Doc.abouthosts (d : Doc) : Option String :=
  d.attribution.findSome? fun | .abouthosts v => some v | _ => none

/-- The `aboutregex` value, if any (POWDER-BASE). -/
def Doc.aboutregex (d : Doc) : Option String :=
  d.attribution.findSome? fun | .aboutregex v => some v | _ => none

/-- All DRs, in document order (inside and outside ordered lists). -/
def Doc.allDRs (d : Doc) : List DR :=
  d.items.flatMap fun | .dr x => [x] | .ol xs => xs | _ => []

/-- All descriptor sets defined directly under `powder`. -/
def Doc.topDescriptorSets (d : Doc) : List DescriptorSet :=
  d.items.filterMap fun | .descriptorset x => some x | _ => none

/-! ## Document conformance (DR 2.9) -/

/-- Parameters of the conformance check: datatype and IRI tests delegated to XML Schema and
RFC 3987, and the RDF knowledge needed by FORMAL 3.2.1. -/
structure DocParams where
  isDateTime : String → Bool
  isIri : String → Bool
  /-- FORMAL 3.2.1: fillers "that do not identify either a class or a property". -/
  isClassOrProperty : String → Bool

/-- The kinds of requirement violations, each with its section. -/
inductive Violation where
  | attributionCount          -- DR 2.1 "MUST have exactly one attribution element"
  | issuedbyCount             -- DR 2.1 "Exactly one issuedby element MUST be included"
  | issuedbyNotIri            -- DR 2.1 "MUST use the src attribute to point to an RDF resource"
  | dateTimeLexical           -- DR 2.1 SHOULD / FORMAL 2.2 MUST "conformant with the XML dateTime"
  | optionalRepeated          -- A.1 issued, validfrom, validuntil, abouthosts "Optional"
  | srcNotIri                 -- FORMAL 2.2 "certifiedby and supportedby ... MUST have a src attribute that has an IRI"
  | drWithoutIriset           -- DR 2.1 "All Description Resources MUST contain at least one iriset"
  | irisetNotConformant       -- DR 2.1 "MUST NOT be empty and MUST NOT contain any elements from any other namespace"; GROUP 4
  | drWithoutDescription      -- DR 2.7 "A DR MUST contain at least one tagset or descriptorset element, or both"
  | emptyDescriptorSet        -- DR 2.1 "MUST NOT be empty"
  | blankNode                 -- DR 2.1 "Other RDF/XML constructs, particularly blank nodes, MUST NOT be included"
  | fillerIsClassOrProperty   -- FORMAL 3.2.1 fillers "do not identify either a class or a property"
  | tagInDescriptorSet        -- DR 2.7 "MUST NOT be used within a descriptorset"
  | tagsetWithoutTag          -- A.1 tag "At least 1 within a tagset"
  | onlyTagsetItems           -- A.1 tagset "At least 1 tag plus any number of seealso, label, comment"
  | olEmpty                   -- A.1 ol "At least 1 dr"
  | sha1sumRepeated           -- DR 5.2 "may only appear once in a descriptor set"
  | certifiedNotBoolean       -- DR 5.2 / A.1 "of type xsd:boolean"
  | includeUnresolved         -- DR 2.8.1: include names a descriptor set of the document
  | displayTooMany            -- DR 2.1 advisory: "no more than one displaytext and displayicon per DR"
  deriving Repr, DecidableEq

/-- `xsd:boolean` lexical space. -/
def isBooleanLex (s : String) : Bool := s == "true" || s == "false" || s == "1" || s == "0"

/-- DR 2.1/A.1 attribution checks. -/
def attributionViolations (pp : DocParams) (d : Doc) : List Violation :=
  let a := d.attribution
  let issuedbys := a.filterMap fun | .issuedby s => some s | _ => none
  let dates := a.filterMap fun
    | .issued v => some v | .validfrom v => some v | .validuntil v => some v | _ => none
  let count (p : AttrItem → Bool) := (a.filter p).length
  let optRep :=
    count (fun | .issued _ => true | _ => false) > 1 ||
    count (fun | .validfrom _ => true | _ => false) > 1 ||
    count (fun | .validuntil _ => true | _ => false) > 1 ||
    count (fun | .abouthosts _ => true | _ => false) > 1
  let srcs := a.filterMap fun | .certifiedby s => some s | .supportedby s => some s | _ => none
  (if d.attributions.length != 1 then [.attributionCount] else []) ++
  (if issuedbys.length != 1 then [.issuedbyCount] else []) ++
  (if issuedbys.all pp.isIri then [] else [.issuedbyNotIri]) ++
  (if dates.all pp.isDateTime then [] else [.dateTimeLexical]) ++
  (if optRep then [.optionalRepeated] else []) ++
  (if srcs.all pp.isIri then [] else [.srcNotIri])

/-- Is a descriptor set a reference (to another document or to a local one)? -/
def DescriptorSet.isReference (ds : DescriptorSet) : Bool := ds.src.isSome || ds.includeRef.isSome

/-- DR 2.1, 2.7, 5.2, FORMAL 3.2.1 checks on a descriptor set. -/
def descriptorSetViolations (pp : DocParams) (localNodes : List String) (ds : DescriptorSet) :
    List Violation :=
  (if ds.items.isEmpty && !ds.isReference then [.emptyDescriptorSet] else []) ++
  (if ds.items.any (fun | .prop _ (.blank _) => true | _ => false) then [.blankNode] else []) ++
  (if ds.items.any (fun | .prop _ (.res r) => pp.isClassOrProperty r | _ => false)
    then [.fillerIsClassOrProperty] else []) ++
  (if ds.items.any (fun | .tag _ => true | _ => false) then [.tagInDescriptorSet] else []) ++
  (if (ds.items.filter (fun | .sha1sum _ => true | _ => false)).length > 1
    then [.sha1sumRepeated] else []) ++
  (if ds.items.all (fun | .certified b => isBooleanLex b | _ => true) then []
    else [.certifiedNotBoolean]) ++
  (match ds.includeRef with
    | some n => if localNodes.contains n then [] else [.includeUnresolved]
    | none => [])

/-- A.1 tagset checks. -/
def tagSetViolations (t : TagSet) : List Violation :=
  (if t.items.any (fun | .tag _ => true | _ => false) then [] else [.tagsetWithoutTag]) ++
  (if t.items.all (fun
      | .tag _ => true | .seealso _ => true | .label _ _ => true | .comment _ _ => true
      | .prop p _ => p == rdfsSeeAlso || p == rdfsLabel || p == rdfsComment
      | _ => false) then [] else [.onlyTagsetItems])

/-- DR 2.1, 2.7 checks on a DR. -/
def drViolations (pp : DocParams) (localNodes : List String) (r : DR) : List Violation :=
  (if r.irisets.isEmpty then [.drWithoutIriset] else []) ++
  (if r.irisets.all xmlConformant then [] else [.irisetNotConformant]) ++
  (if r.descriptorsets.isEmpty && r.tagsets.isEmpty then [.drWithoutDescription] else []) ++
  r.descriptorsets.flatMap (descriptorSetViolations pp localNodes) ++
  r.tagsets.flatMap tagSetViolations ++
  (let disp := r.descriptorsets.flatMap (·.items)
   let nText := (disp.filter (fun | .displaytext _ none => true | _ => false)).length
   let nIcon := (disp.filter (fun | .displayicon _ => true | _ => false)).length
   if nText > 1 || nIcon > 1 then [.displayTooMany] else [])

/-- The `node` names of top-level descriptor sets (targets of `include`, DR 2.8.1). -/
def Doc.localNodes (d : Doc) : List String := d.topDescriptorSets.filterMap (·.node)

/-- DR 2.9 "A conformant POWDER document complies with the requirements set out in sections
2.1 - 2.8 plus sections 5.2 and 5.3": all violations of the document.  `displayTooMany` is
advisory ("strongly advised") and reported but not counted by `conformant`. -/
def docViolations (pp : DocParams) (d : Doc) : List Violation :=
  let nodes := d.localNodes
  attributionViolations pp d ++
  d.items.flatMap fun
    | .dr r => drViolations pp nodes r
    | .ol rs => (if rs.isEmpty then [.olEmpty] else []) ++ rs.flatMap (drViolations pp nodes)
    | .descriptorset ds => descriptorSetViolations pp nodes ds
    | .tagset t => tagSetViolations t

/-- DR 2.9 conformance (advisory items excluded). -/
def conformant (pp : DocParams) (d : Doc) : Bool :=
  (docViolations pp d).all (· == .displayTooMany)

/-- FORMAL 1 / GROUP 3: "POWDER-BASE ... merely a restricted form of POWDER that just has the
two possible child elements of iriset" (`includeregex`, `excluderegex`), and `aboutregex`
instead of `abouthosts`. -/
def IriSet.isBase (s : IriSet) : Bool := s.all fun | .regex _ _ => true | _ => false

def Doc.isBase (d : Doc) : Bool :=
  d.allDRs.all (·.irisets.all IriSet.isBase) &&
  d.attribution.all (fun | .abouthosts _ => false | _ => true)

/-! ## The POWDER-S vocabulary (DR Appendix A.2, FORMAL 4.3, 4.6, errata) -/

/-- Kinds of terms in DR A.2 ("Type" column). -/
inductive TermKind where
  | annotationProperty
  | datatypeProperty
  | objectProperty
  | classTerm
  deriving Repr, DecidableEq

/-- One row of DR A.2. -/
structure VocabTerm where
  name : String
  kind : TermKind
  domain : Option String := none
  range : Option String := none
  superClass : Option String := none
  section_ : String
  deriving Repr, DecidableEq

/-- DR Appendix A.2 "RDF/OWL Classes and Properties (in the wdrs namespace)", row by row.
Domains and ranges are those stated in the Notes column; `describedby` follows the erratum of
8 November 2010 (range removed, the 4.1.4 domain `rdf:Resource` kept as stated there). -/
def vocabularyA2 : List VocabTerm :=
  [ ⟨"issuedby", .annotationProperty, some "wdrs:Document", none, none, "2.2"⟩,
    ⟨"issued", .annotationProperty, none, some "xsd:dateTime", none, "2.2"⟩,
    ⟨"text", .annotationProperty, none, none, none, "2.2"⟩,
    ⟨"logo", .annotationProperty, none, some "xsd:anyURI", none, "2.2"⟩,
    ⟨"matchesregex", .datatypeProperty, none, some "xsd:string", none, "2.2"⟩,
    ⟨"notmatchesregex", .datatypeProperty, none, some "xsd:string", none, "2.2"⟩,
    ⟨"Processor", .classTerm, none, none, some "dcterms:Agent", "3"⟩,
    ⟨"Document", .classTerm, none, none, some "owl:Ontology", "3"⟩,
    ⟨"data_error", .datatypeProperty, some "wdrs:Document", none, none, "3"⟩,
    ⟨"proc_error", .datatypeProperty, some "wdrs:Processor", none, none, "3"⟩,
    ⟨"err_code", .datatypeProperty, none, some "xsd:nonNegativeInteger", none, "3"⟩,
    ⟨"describedby", .objectProperty, some "rdf:Resource", none, none, "4.1.3"⟩,
    ⟨"tag", .datatypeProperty, none, some "xsd:string", none, "2.7"⟩,
    ⟨"notknownto", .objectProperty, none, some "wdrs:Processor", none, "3"⟩,
    ⟨"authenticate", .objectProperty, some "dcterms:Agent foaf:Agent", some "rdfs:Resource",
      none, "5.1"⟩,
    ⟨"validfrom", .annotationProperty, none, some "xsd:dateTime", none, "5.2"⟩,
    ⟨"validuntil", .annotationProperty, none, some "xsd:dateTime", none, "5.2"⟩,
    ⟨"sha1sum", .datatypeProperty, none, some "xsd:base64Binary", none, "5.2"⟩,
    ⟨"certified", .datatypeProperty, none, some "xsd:boolean", none, "5.2"⟩,
    ⟨"certifiedby", .objectProperty, none, some "owl:Thing", none, "5.2"⟩,
    ⟨"supportedby", .objectProperty, none, some "owl:Thing", none, "5.3"⟩ ]

/-- FORMAL 4.3 declarations: "wdrs:matchesregex rdf:type owl:DatatypeProperty . wdrs:matchesregex
rdfs:range xsd:string ." and the same for `notmatchesregex`; FORMAL 4.6 (informative) for
`hasIRI`: DatatypeProperty, FunctionalProperty, range `xsd:anyURI`. -/
def formalDeclarations : List (String × String × String) :=
  [ (wdrs "matchesregex", rdfType, nsOwl ++ "DatatypeProperty"),
    (wdrs "matchesregex", nsRdfs ++ "range", xsdString),
    (wdrs "notmatchesregex", rdfType, nsOwl ++ "DatatypeProperty"),
    (wdrs "notmatchesregex", nsRdfs ++ "range", xsdString),
    (wdrs "hasIRI", rdfType, nsOwl ++ "DatatypeProperty"),
    (wdrs "hasIRI", rdfType, nsOwl ++ "FunctionalProperty"),
    (wdrs "hasIRI", nsRdfs ++ "range", nsXsd ++ "anyURI") ]

/-- DR 4.1.4 before the erratum: "We define the RDF property wdrs:describedby with a domain of
rdf:Resource and a range of wdrs:Document"; the erratum removes the range. -/
def describedbyRangeOriginal : Option String := some "wdrs:Document"
def describedbyRangeErrata : Option String := none

/-- DR 4.1.4 / Appendix D: the two names of the relation "have the same meaning". -/
def describedbyNames : List String :=
  [wdrs "describedby", "http://www.iana.org/assignments/relation/describedby"]

/-! ## Media types (DR 4.1, Appendices B and C, errata "mediaTypes") -/

/-- A media type registration, reduced to its formal fields. -/
structure MediaType where
  typeName : String
  subtypeName : String
  requiredParams : List String
  optionalParams : List String
  fileExtension : String
  macFileType : String
  deriving Repr, DecidableEq

/-- Appendix B as corrected by the erratum (optional parameter `charset`). -/
def mediaTypePowder : MediaType :=
  ⟨"application", "powder+xml", [], ["charset"], ".xml", "TEXT"⟩

/-- Appendix C as corrected by the erratum. -/
def mediaTypePowderS : MediaType :=
  ⟨"application", "powder-s+xml", [], ["charset"], ".rdf", "TEXT"⟩

/-- DR 4.1 "We define the following Media types for POWDER and POWDER-BASE documents:
application/powder+xml ... and for POWDER-S documents: application/powder-s+xml". -/
inductive Encoding where
  | powder
  | powderBase
  | powderS
  deriving Repr, DecidableEq

def Encoding.mediaType : Encoding → MediaType
  | .powder => mediaTypePowder
  | .powderBase => mediaTypePowder
  | .powderS => mediaTypePowderS

/-! ## Temporal validity (DR 5.2) -/

/-- DR 5.2 "A POWDER document is temporally valid unless: there is a validfrom element present
and today's date precedes it; there is a validuntil date and today's date is after the date
given."  The order on `xsd:dateTime` values is a parameter (`before a b`: a strictly precedes
b). -/
def temporallyValid (before : String → String → Bool) (today : String) (d : Doc) : Bool :=
  d.attribution.all fun
    | .validfrom v => !before today v
    | .validuntil v => !before v today
    | _ => true

/-! ## Error codes (DR 3.1) -/

/-- DR 3.1 "two distinct types: data errors and processing errors ... generic error codes 100
and 200 ... implementers free to define appropriate codes in the range 1xx and 2xx". -/
inductive ErrorType where
  | dataError
  | processingError
  deriving Repr, DecidableEq

/-- The error type of a code (none outside 100-299). -/
def errorTypeOf (code : Nat) : Option ErrorType :=
  if 100 ≤ code && code < 200 then some .dataError
  else if 200 ≤ code && code < 300 then some .processingError
  else none

/-- DR 3.1 "error 101 is raised when a candidate resource is within the scope of a DR that
refers to a descriptor set that, through an abouthosts restriction, cannot apply". -/
def errOutOfScopeDescriptorSet : Nat := 101

/-- DR 3.1 the reporting properties: `wdrs:data_error` (about the document), `wdrs:proc_error`
(about the processor), both with `wdrs:err_code`. -/
def errorProperty : ErrorType → String
  | .dataError => wdrs "data_error"
  | .processingError => wdrs "proc_error"

/-! ## Processor conformance clauses (DR 3.2), as data -/

/-- RFC 2119 strength. -/
inductive Strength where
  | must
  | should
  | may
  | shouldNot
  deriving Repr, DecidableEq

/-- DR 3.2, one entry per bullet.  The clauses with formal content are implemented in
`Processor.lean` (`describe`, `aboutFilter`, error 101). -/
def processorClauses : List (Strength × String) :=
  [ (.must, "include the ability to process POWDER-BASE documents"),
    (.should, "include the ability to process POWDER documents"),
    (.should, "return an informative message if passed a POWDER or POWDER-S document if these are not supported"),
    (.should, "be able to retrieve POWDER documents from the Web using HTTP"),
    (.may, "include the ability to process POWDER-S documents"),
    (.must, "check all POWDER documents used in returning a description of u for the presence of the abouthosts element"),
    (.must, "ignore all POWDER documents where abouthosts is present and the host component of u is not the same as, or is not a subdomain of, at least one of the hosts listed in abouthosts"),
    (.should, "return an error if, after this filtering, a DR in an available document refers to a descriptor set defined in one that is not available"),
    (.must, "the parameter names u and d MUST be used for the IRI of the resource to be described, and the data source"),
    (.may, "use one or more instances of the wdrs:describedby property to point to the POWDER document(s)"),
    (.should, "return other error messages, such as detecting that a POWDER document is invalid, unavailable over the network, etc."),
    (.shouldNot, "where IRI1 is in scope of a given DR and dereferencing it redirects to IRI2, automatically treat IRI2 as also being in scope of that DR") ]

end Owl2Verify.SemWeb.Full.Powder
