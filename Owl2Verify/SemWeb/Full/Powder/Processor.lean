import Owl2Verify.SemWeb.Full.Powder.PowderS

/-!
# POWDER: the POWDER Processor (DR 3, 3.1, 3.2; FORMAL 5)

DR 3: "If u is the URI or IRI of a resource, then as a minimum, a POWDER Processor MUST support
the function describe(u) by returning RDF triples that describe u."  FORMAL 5 specifies the
triples by SPARQL queries over the POWDER-S data.

`describe` below is an executable reading of DR 3 and 3.2 over POWDER or POWDER-BASE
documents (operational semantics): abouthosts filtering, unordered DRs, ordered lists with
first-match semantics, references to descriptor sets (`include`, `src`, with error 101), the
optional `d` parameter with a fragment naming a descriptor set (DR 2.5), the optional
`wdrs:describedby` triples, and the `wdrs:notknownto` answer.  What the triples are follows
FORMAL 5 (property values, `rdf:type` for `typeof`, and the annotations of the descriptor set).

Parameters: canonicalisation, the regular-expression engine, retrieval of external descriptor
sets (HTTP is out of scope), and the processor's own IRI.
-/

namespace Owl2Verify.SemWeb.Full.Powder

/-- An RDF triple with a resource subject: (subject, predicate, object). -/
abbrev Triple := String × String × Value

/-- Parameters of a processor. -/
structure ProcParams where
  cp : CanonParams
  eng : RegexEngine
  /-- Retrieval of an external descriptor set given by `src` (DR 2.6), with its document (for
  its abouthosts) — `none` when not available. -/
  resolve : String → Option (Doc × DescriptorSet)
  /-- The processor's IRI `ipp` (DR 3, `wdrs:notknownto`). -/
  ipp : String
  /-- DR 3.2 "MAY use one or more instances of the wdrs:describedby property". -/
  withDescribedby : Bool

/-- The result of `describe`: triples and errors (`(about, code)`, DR 3.1). -/
structure DescribeResult where
  triples : List Triple
  errors : List (String × Nat)
  deriving Repr, BEq

/-! ## abouthosts (DR 2.3, 2.5, 3.2; FORMAL 4.5) -/

/-- DR 3.2 "MUST ignore all POWDER documents where abouthosts is present and the host component
of u is not the same as, or is not a subdomain of, at least one of the hosts listed in
abouthosts".  For POWDER-BASE ("the references to abouthosts apply equally to aboutregex")
the IRI must match the aboutregex. -/
def aboutOk (pp : ProcParams) (d : Doc) (u : String) : Bool :=
  match d.abouthosts with
  | some hs =>
    match (splitIri u).host with
    | none => false
    | some h => (encodedItems pp.cp .hosts hs).any fun a => hostEndsWithLabels h.toList a.toList
  | none =>
    match d.aboutregex with
    | some r => pp.eng.matchesRe r u
    | none => true

/-! ## Triples of a descriptor set (FORMAL 5) -/

/-- FORMAL 5: "All the RDF triples with u as the subject" (the property restrictions and
`typeof` classes of the descriptor set), "All annotation triples known about the
descriptorset itself" and "Any rdf:seeAlso, rdfs:label, and rdfs:comment statements about the
descriptorset itself", all returned with u as subject. -/
def itemTriples (u : String) (items : List Descriptor) : List Triple :=
  items.map fun it =>
    match renderDescriptor it with
    | .restriction (.hasValue p v) => (u, p, v)
    | .restriction _ => (u, rdfType, .res "")   -- not produced by `renderDescriptor`
    | .typeClass c => (u, rdfType, .res c)
    | .annotation p v => (u, p, v)

/-- Error 100: generic data error, used for "a DR in an available document refers to a
descriptor set defined in one that is not available" (DR 3.2 SHOULD; no specific code is
given). -/
def errUnavailable : Nat := 100

/-- Triples of one descriptor set of a DR in scope, resolving references. -/
def dsTriples (pp : ProcParams) (doc : Doc) (docIri u : String) (ds : DescriptorSet) :
    DescribeResult :=
  match ds.src with
  | some s =>
    match pp.resolve s with
    | none => ⟨[], [(docIri, errUnavailable)]⟩
    | some (doc', ds') =>
      -- DR 2.6 "A POWDER processor MUST take full account of the abouthosts element in
      -- powder1.xml when processing the DRs in powder2.xml"; DR 3.1 error 101.
      if aboutOk pp doc' u then ⟨itemTriples u ds'.items, []⟩
      else ⟨[], [(docIri, errOutOfScopeDescriptorSet)]⟩
  | none =>
    match ds.includeRef with
    | some n =>
      match doc.topDescriptorSets.find? (·.node == some n) with
      | some ds' => ⟨itemTriples u ds'.items, []⟩
      | none => ⟨[], [(docIri, errUnavailable)]⟩
    | none => ⟨itemTriples u ds.items, []⟩

def DescribeResult.append (a b : DescribeResult) : DescribeResult :=
  ⟨a.triples ++ b.triples, a.errors ++ b.errors⟩

def DescribeResult.empty : DescribeResult := ⟨[], []⟩

def concatResults (rs : List DescribeResult) : DescribeResult :=
  rs.foldr DescribeResult.append DescribeResult.empty

/-- The description given by one DR (all its descriptor and tag sets). -/
def drDescription (pp : ProcParams) (doc : Doc) (docIri u : String) (r : DR) : DescribeResult :=
  concatResults (r.descriptorsets.map (dsTriples pp doc docIri u)) |>.append
    ⟨r.tagsets.flatMap (fun t => itemTriples u t.items), []⟩

/-- Is `u` in the scope of a DR? (DR 2.1: union of its IRI sets; GROUP 2.1.4 canonicalisation.) -/
def inScope (pp : ProcParams) (r : DR) (u : String) : Bool := memberAny pp.cp pp.eng r.irisets u

/-- DR 2.3 "If a given IRI is within the scope of the first DR in the list, then that DR
applies; if not, move on to the second DR ... An IRI can only be described by 0 or 1 DRs from
an ordered list." -/
def firstMatch (pp : ProcParams) (rs : List DR) (u : String) : Option DR :=
  rs.find? (inScope pp · u)

/-- Description of `u` by one document (DR 2.1 "Where those IRI sets overlap, the descriptions
are additive"; DR 2.3 ordered lists).  Direct descriptor sets apply only by explicit reference
(FORMAL 4.4), so they contribute nothing here. -/
def docDescription (pp : ProcParams) (docIri : String) (doc : Doc) (u : String) :
    DescribeResult :=
  if !aboutOk pp doc u then DescribeResult.empty
  else concatResults (doc.items.map fun
    | .dr r => if inScope pp r u then drDescription pp doc docIri u r else DescribeResult.empty
    | .ol rs => match firstMatch pp rs u with
      | some r => drDescription pp doc docIri u r
      | none => DescribeResult.empty
    | _ => DescribeResult.empty)

/-- Split `d` at the fragment identifier. -/
def splitFragment (d : String) : String × Option String :=
  let p := splitIri d
  ({ p with fragment := none }.toString, p.fragment)

/-- DR 2.5 / 3: the description of `u` by an explicitly referenced descriptor set
`doc#frag` (identified by `xml:id`), subject to the document's abouthosts ("the processor MUST
NOT apply the data in the document to that resource"). -/
def directDescription (pp : ProcParams) (docIri : String) (doc : Doc) (frag u : String) :
    DescribeResult :=
  match doc.topDescriptorSets.find? (·.xmlId == some frag) with
  | none => ⟨[], [(docIri, errUnavailable)]⟩
  | some ds =>
    if aboutOk pp doc u then ⟨itemTriples u ds.items, []⟩
    else ⟨[], [(docIri, errOutOfScopeDescriptorSet)]⟩

/-- DR 3 `describe(u)` and `describe(u, d)` over the documents available to the processor
(pairs of document IRI and document).  If nothing is found the answer is the single triple
`<u> wdrs:notknownto <ipp>` (DR 3, FORMAL 5). -/
def describe (pp : ProcParams) (docs : List (String × Doc)) (u : String) (d : Option String) :
    DescribeResult :=
  let perDoc : List (String × DescribeResult) :=
    match d with
    | none => docs.map fun (i, doc) => (i, docDescription pp i doc u)
    | some dref =>
      let (base, frag) := splitFragment dref
      (docs.filter (·.1 == base)).map fun (i, doc) =>
        (i, match frag with
          | some f => directDescription pp i doc f u
          | none => docDescription pp i doc u)
  let res := concatResults (perDoc.map (·.2))
  let sources := (perDoc.filter (!·.2.triples.isEmpty)).map (·.1)
  let db := if pp.withDescribedby then
      sources.map fun s => (u, wdrs "describedby", Value.res s) else []
  if res.triples.isEmpty && res.errors.isEmpty then
    ⟨[(u, wdrs "notknownto", .res pp.ipp)], []⟩
  else ⟨res.triples ++ db, res.errors⟩

/-- DR 3 "describe(u) SHOULD be the default function available by sending an HTTP GET request
to its IRI and including the candidate resource as the value for the parameter u ... URL-encoded
as defined by XForms 1.0": the request IRI.  URL-encoding is a parameter. -/
def requestIri (urlEncode : String → String) (ipp u : String) (d : Option String) : String :=
  ipp ++ "?u=" ++ urlEncode u ++ (match d with | some x => "&d=" ++ urlEncode x | none => "")

/-- DR 3 "The value for u may be replaced by the word 'referer', in which case the POWDER
Processor SHOULD return a description of the IRI given in the HTTP REFERER field". -/
def effectiveU (u : String) (referer : Option String) : Option String :=
  if u == "referer" then referer else some u

/-! ## FORMAL 5: the SPARQL characterisation -/

/-- FORMAL 5, the queries "SELECT ?p ?o WHERE { <u> ?p ?o }", "SELECT ?p ?o WHERE { <u>
rdf:type ?ds . ?ds ?p ?o . ?p rdf:type owl:AnnotationProperty . }" and the three rdfs
queries, over a set of triples `holds` (the POWDER-S data under the semantic extension,
together with whatever the processor knows); `isAnnotation p` stands for
`?p rdf:type owl:AnnotationProperty`.  The answer is the set of (p, o) pairs returned with
subject u. -/
def formalAnswer (holds : String → String → Value → Prop) (isAnnotation : String → Prop)
    (u p : String) (o : Value) : Prop :=
  holds u p o ∨
  (∃ ds, holds u rdfType (.res ds) ∧ holds ds p o ∧
    (isAnnotation p ∨ p = rdfsSeeAlso ∨ p = rdfsLabel ∨ p = rdfsComment))

/-- FORMAL 1.2: in applications that process POWDER-S, "conformance with this document means
that the software will implement the Semantic Extension defined in Section 4.3 such that the
results of the queries set out in Section 5 are indistinguishable from those returned from a
conformant POWDER Processor working purely with POWDER or POWDER-BASE".  Stated for a given
document set and candidate `u`, ignoring `describedby`/`notknownto`. -/
def indistinguishable (pp : ProcParams) (docs : List (String × Doc))
    (holds : String → String → Value → Prop) (isAnnotation : String → Prop) (u : String) : Prop :=
  ∀ p o, (u, p, o) ∈ (describe pp docs u none).triples ∧ p ≠ wdrs "describedby" ∧
      p ≠ wdrs "notknownto" ↔ formalAnswer holds isAnnotation u p o

end Owl2Verify.SemWeb.Full.Powder
