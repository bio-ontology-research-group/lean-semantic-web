import Owl2Verify.SemWeb.Full.DcTerms.Compare

/-!
  Owl2Verify.SemWeb.Full.DcTerms.Dcam
  The DCMI Abstract Model (DCMI Recommendation, 2007-06-04), as far as DCMI Metadata Terms
  relies on it: the resource model (2.1), the description set model (2.2), the vocabulary
  model (2.3), the notes (2.4), the value examples (4), the RDF correspondence (5, Table 1),
  the legacy terminology table (Appendix A), and the rules about literal and non-literal
  values that the terms document states in prose.

  Section 5 says: "this Recommendation does not explicitly define a formal semantics"; the
  semantics below (`World`, `SatDescriptionSet`) is the reading of the "it follows that"
  sentences of Section 2.3 and of the value surrogate definitions of 2.2, with the RDF
  correspondence of Table 1 checked against the RDF reading of `Rdfs`.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms
open V

/-! ## 2.1 The DCMI resource model -/

/-- 2.1/7 "literal": "An entity which uses a Unicode string as a lexical form, together with
    an optional language tag or datatype, to denote a resource". -/
structure Literal where
  lex : String
  lang : Option String := none
  datatype : Option Iri := none
  deriving DecidableEq, Repr

/-- "an optional language tag or datatype": not both (RDF 1.0 plain/typed literal). -/
def Literal.wf (l : Literal) : Bool := !(l.lang.isSome && l.datatype.isSome)

/-- 2.1 "Each value is a resource ... Therefore, each value is either a literal value or a
    non-literal value": a literal value "is a value which is a literal"; a non-literal value
    "is a value which is a physical, digital or conceptual entity" (an element of `E`). -/
inductive Value (E : Type) where
  | literal (l : Literal)
  | nonLiteral (e : E)
  deriving Repr

/-- 2.1 "Each property-value pair is made up of one property and one value." -/
structure PropertyValuePair (E : Type) where
  property : Iri
  value : Value E

/-- 2.1 "Each described resource is described using one or more property-value pairs." -/
structure DescribedResource (E : Type) where
  resource : E
  pairs : List (PropertyValuePair E)

/-- The "one or more" of 2.1. -/
def DescribedResource.wf {E : Type} (d : DescribedResource E) : Prop := d.pairs ≠ []

/-! ## 2.2 The DCMI description set model -/

/-- 2.2 "A value string is either a plain value string or a typed value string": a plain
    value string "may have an associated value string language that is an ISO language tag";
    a typed value string "has an associated syntax encoding scheme URI". -/
inductive ValueString where
  | plain (lit : String) (lang : Option String)
  | typed (lit : String) (ses : Iri)
  deriving DecidableEq, Repr

/-- 2.2 "A value surrogate is either a literal value surrogate or a non-literal value
    surrogate".  A literal value surrogate "is made up of exactly one value string"; a
    non-literal value surrogate "is made up of zero or one value URI ..., zero or one
    vocabulary encoding scheme URI ..., and zero or more value strings". -/
inductive ValueSurrogate where
  | literal (vs : ValueString)
  | nonLiteral (valueUri : Option Iri) (vesUri : Option Iri) (strings : List ValueString)
  deriving DecidableEq, Repr

/-- 2.2 "Each statement instantiates a property-value pair, and is made up of a property URI
    ... and a value surrogate." -/
structure Statement where
  propertyUri : Iri
  surrogate : ValueSurrogate
  deriving DecidableEq, Repr

/-- 2.2 "A description is made up of one or more statements (about one, and only one,
    resource) and zero or one described resource URI". -/
structure Description where
  statements : List Statement
  describedResourceUri : Option Iri := none
  deriving DecidableEq, Repr

/-- 2.2 "A description set is a set of one or more descriptions, each of which describes a
    single resource." -/
structure DescriptionSet where
  descriptions : List Description
  deriving DecidableEq, Repr

/-- The language tags accepted as "ISO language tag" (PARAMETER: the tag grammar is delegated
    to ISO 639 / BCP 47 and not modelled). -/
abbrev LangTagValid := String → Bool

/-- The "one or more" cardinalities of 2.2 and the language-tag constraint. -/
def DescriptionSet.wf (tagOk : LangTagValid) (ds : DescriptionSet) : Bool :=
  !ds.descriptions.isEmpty && ds.descriptions.all fun d =>
    !d.statements.isEmpty && d.statements.all fun st =>
      let strs := match st.surrogate with
        | .literal vs => [vs]
        | .nonLiteral _ _ ss => ss
      strs.all fun vs => match vs with
        | .plain _ (some t) => tagOk t
        | _ => true

/-! ## 2.3 The DCMI vocabulary model -/

/-- 2.3 "A term is a property (element), class, vocabulary encoding scheme, or syntax encoding
    scheme." -/
inductive TermKind where
  | property | cls | ves | ses
  deriving DecidableEq, Repr

/-- A vocabulary in the sense of 2.3 ("a set of one or more terms") with the relationships of
    2.3: has domain, has range, sub-class of, sub-property of, member of, instance of. -/
structure Vocabulary where
  terms : List (Iri × TermKind)
  hasDomain : List (Iri × Iri) := []
  hasRange : List (Iri × Iri) := []
  subClassOf : List (Iri × Iri) := []
  subPropertyOf : List (Iri × Iri) := []
  memberOf : List (Iri × Iri) := []
  instanceOf : List (Iri × Iri) := []

/-- The kind of a term of the terms document (Type of Term "datatype" is the syntax encoding
    scheme of the Abstract Model, Table 1). -/
def TermType.kind : TermType → TermKind
  | .property => .property
  | .cls => .cls
  | .datatype => .ses
  | .ves => .ves

/-- The DCMI Metadata Terms as a vocabulary of the Abstract Model, read off the HTML records
    (the formal relationships only: Subproperty Of, Subclass Of, Domain, Range, Member Of,
    Instance Of; "Domain Includes"/"Range Includes" are suggestions and not relationships of
    the model). -/
def vocabOf (ts : List TermRecord) : Vocabulary where
  terms := ts.map fun r => (r.iri, r.typeOfTerm.kind)
  hasDomain := ts.flatMap fun r => r.hasDomain.map (r.iri, ·)
  hasRange := ts.flatMap fun r => r.hasRange.map (r.iri, ·)
  subClassOf := ts.flatMap fun r => r.subClassOf.map (r.iri, ·)
  subPropertyOf := ts.flatMap fun r => r.subPropertyOf.map (r.iri, ·)
  memberOf := ts.flatMap fun r => r.memberOf.map (r.iri, ·)
  instanceOf := ts.flatMap fun r => r.instanceOf.map (r.iri, ·)

/-- The vocabulary of the document. -/
def dcVocab : Vocabulary := vocabOf htmlTerms

/-- A world for the Abstract Model: resources `R`, the property-value pairs that describe
    resources (`pv r p v`: "the property `p` with value `v` describes `r`"), class membership,
    membership in vocabulary encoding schemes, which resources are literals, and the
    denotation of URIs and literals. -/
structure World (R : Type) where
  pv : R → Iri → R → Prop
  instOf : R → Iri → Prop
  memberOfVes : R → Iri → Prop
  isLiteral : R → Prop
  denUri : Iri → R
  denLit : Literal → R

/-- The literal encoded by a value string: plain value strings are plain literals; typed value
    strings are typed literals whose datatype is the syntax encoding scheme (Table 1). -/
def ValueString.toLiteral : ValueString → Literal
  | .plain l t => { lex := l, lang := t }
  | .typed l s => { lex := l, datatype := some s }

/-- The conditions of 2.3, for a vocabulary `V`, in a world `W`:
    * has domain: "Where it is stated that a property has such a relationship with a class and
      the property is part of a property/value pair, it follows that the described resource is
      an instance of that class";
    * has range: "... it follows that the value is an instance of that class";
    * sub-class of: "all resources that are instances of the sub-class are also instances of
      the related class";
    * sub-property of: "whenever the sub-property is part of a property/value pair describing
      a resource, it follows that the resource is also described using a second property/value
      pair made up of the property and the value";
    * "Each syntax encoding scheme is a class (of literals)";
    * member of / instance of, where stated in the vocabulary, hold;
    * `rdfs:Literal` is the class of literals (the range used by the terms document; RDF
      Schema, not restated in the Abstract Model);
    * the denotation of literals is a literal (2.1). -/
structure Conds2_3 {R : Type} (V : Vocabulary) (W : World R) : Prop where
  domain : ∀ p c, (p, c) ∈ V.hasDomain → ∀ r v, W.pv r p v → W.instOf r c
  range : ∀ p c, (p, c) ∈ V.hasRange → ∀ r v, W.pv r p v → W.instOf v c
  subClass : ∀ c d, (c, d) ∈ V.subClassOf → ∀ x, W.instOf x c → W.instOf x d
  subProp : ∀ p q, (p, q) ∈ V.subPropertyOf → ∀ r v, W.pv r p v → W.pv r q v
  ses : ∀ s, (s, TermKind.ses) ∈ V.terms → ∀ x, W.instOf x s → W.isLiteral x
  member : ∀ x s, (x, s) ∈ V.memberOf → W.memberOfVes (W.denUri x) s
  inst : ∀ x c, (x, c) ∈ V.instanceOf → W.instOf (W.denUri x) c
  literalClass : ∀ x, W.instOf x rdfs_Literal ↔ W.isLiteral x
  denLitLiteral : ∀ l, W.isLiteral (W.denLit l)

/-- A statement is true of a described resource `r` in `W` (2.2): there is a value `v` with
    `pv r p v`; for a literal value surrogate, `v` is the literal its value string encodes
    (and so a literal); for a non-literal value surrogate, `v` is not a literal ("a
    non-literal value is a value which is a physical, digital or conceptual entity"), is the
    resource its value URI identifies if there is one, and is a member of its vocabulary
    encoding scheme if one is given.  Value strings of a non-literal value surrogate only
    "represent" the value and carry no truth condition. -/
def SatStatement {R : Type} (W : World R) (r : R) (st : Statement) : Prop :=
  ∃ v, W.pv r st.propertyUri v ∧
    match st.surrogate with
    | .literal vs => v = W.denLit vs.toLiteral
    | .nonLiteral u s _ =>
        ¬ W.isLiteral v ∧ (∀ x, u = some x → v = W.denUri x) ∧
        (∀ x, s = some x → W.memberOfVes v x)

/-- A description is true in `W`: some resource (the one its URI identifies, if there is
    one) makes all its statements true; by 2.4 "A literal value can not be the described
    resource in a separate description", the described resource is not a literal. -/
def SatDescription {R : Type} (W : World R) (d : Description) : Prop :=
  ∃ r, ¬ W.isLiteral r ∧ (∀ x, d.describedResourceUri = some x → r = W.denUri x) ∧
    ∀ st ∈ d.statements, SatStatement W r st

/-- A description set is true in `W` when the vocabulary conditions hold and every
    description is true. -/
def SatDescriptionSet {R : Type} (V : Vocabulary) (W : World R) (ds : DescriptionSet) : Prop :=
  Conds2_3 V W ∧ ∀ d ∈ ds.descriptions, SatDescription W d

/-- A description set is consistent with a vocabulary when it is true in some world. -/
def ConsistentWith (V : Vocabulary) (ds : DescriptionSet) : Prop :=
  ∃ (R : Type) (W : World R), SatDescriptionSet V W ds

/-! ## Literal and non-literal ranges -/

/-- The properties whose range (formal, "Range") is `rdfs:Literal`. -/
def literalRanged (V : Vocabulary) : List Iri :=
  (V.hasRange.filter (·.2 == rdfs_Literal)).map (·.1)

/-- The literal-range rule: a statement whose property has range `rdfs:Literal` with a
    non-literal value surrogate, in a description set. -/
def literalRangeViolations (V : Vocabulary) (ds : DescriptionSet) : List Statement :=
  ds.descriptions.flatMap fun d => d.statements.filter fun st =>
    (literalRanged V).contains st.propertyUri &&
      match st.surrogate with | .nonLiteral .. => true | .literal _ => false

/-- The rule is sound: a description set with a violation is true in no world (whatever the
    vocabulary otherwise says).  This is the formal content of a range of "literal" in
    DCMI Metadata Terms, Section 1 ("dcterms:date ... with a formal range of 'literal'"). -/
theorem violation_inconsistent (V : Vocabulary) (ds : DescriptionSet)
    (h : literalRangeViolations V ds ≠ []) : ¬ ConsistentWith V ds := by
  rintro ⟨R, W, hc, hd⟩
  obtain ⟨st, hst⟩ := List.exists_mem_of_ne_nil _ h
  simp only [literalRangeViolations, List.mem_flatMap, List.mem_filter] at hst
  obtain ⟨d, hdm, hstm, hcond⟩ := hst
  obtain ⟨r, _, _, hall⟩ := hd d hdm
  obtain ⟨v, hpv, hsur⟩ := hall st hstm
  simp only [Bool.and_eq_true] at hcond
  obtain ⟨hlit, hnl⟩ := hcond
  simp only [literalRanged, List.contains_iff_mem, List.mem_map, List.mem_filter] at hlit
  obtain ⟨⟨p, c⟩, ⟨hpc, hc'⟩, rfl⟩ := hlit
  simp only [beq_iff_eq] at hc'
  subst hc'
  have hv := (hc.literalClass v).1 (hc.range _ _ hpc r v hpv)
  cases hsur' : st.surrogate with
  | literal vs => rw [hsur'] at hnl; simp at hnl
  | nonLiteral u s ss =>
    rw [hsur'] at hsur
    exact hsur.1 hv

/-- Section 1 of the terms document: "there exists both a dc:date ... with no formal range
    and a corresponding dcterms:date ... with a formal range of 'literal'". -/
theorem date_ranges :
    (dcVocab.hasRange.filter (·.1 == dc_date)) = [] ∧
    (dcVocab.hasRange.filter (·.1 == dcterms_date)) = [(dcterms_date, rdfs_Literal)] := by
  decide +kernel

/-- The /elements/1.1/ properties have no formal attribute at all in the HTML page (no
    domain, range, sub-property, ...): "the fifteen-element Dublin Core" keeps its original
    informal semantics. -/
theorem elements_informal :
    section3Terms.all (fun r => r.subPropertyOf.isEmpty && r.hasDomain.isEmpty &&
      r.hasRange.isEmpty && r.rangeIncludes.isEmpty && r.domainIncludes.isEmpty &&
      r.subClassOf.isEmpty && r.equivalentProperty.isEmpty) = true := by decide +kernel

/-- The properties with a formal range of `rdfs:Literal` ("Has Range" rows): the 13
    title, identifier and date properties of /terms/; the 14th "Has Range" row is
    `dcam:memberOf` (range `dcam:VocabularyEncodingScheme`). -/
theorem literal_ranged_list :
    literalRanged dcVocab =
      [dcterms_alternative, dcterms_available, dcterms_bibliographicCitation,
       dcterms_created, dcterms_date, dcterms_dateAccepted, dcterms_dateCopyrighted,
       dcterms_dateSubmitted, dcterms_identifier, dcterms_issued, dcterms_modified,
       dcterms_title, dcterms_valid] ∧
    dcVocab.hasRange.length = 14 := by
  decide +kernel

/-- The usage note "This property is intended to be used with non-literal values." (in the
    Comment of 13 /terms/ properties).  The list is transcribed from the document; that each
    of the 13 Comments contains the sentence is checked below (`nonLiteral_note_present`); that
    no other Comment contains it was checked with an independent script (substring search on
    long texts is too costly for `decide`). -/
def nonLiteralNote : String := "This property is intended to be used with non-literal values."

def intendedNonLiteral : List Iri :=
  [dcterms_hasFormat, dcterms_hasPart, dcterms_hasVersion, dcterms_isFormatOf,
   dcterms_isPartOf, dcterms_isReferencedBy, dcterms_isReplacedBy, dcterms_isRequiredBy,
   dcterms_isVersionOf, dcterms_references, dcterms_replaces, dcterms_requires, dcterms_source]

/-- Each of the 13 Comments is the note with text before and after it (decomposition checked
    by evaluation). -/
theorem nonLiteral_note_present :
    t_hasFormat.comment = some (nonLiteralNote ++
      " This property is an inverse property of Is Format Of.") ∧
    t_hasPart.comment = some (nonLiteralNote ++
      " This property is an inverse property of Is Part Of.") ∧
    t_hasVersion.comment = some ("Changes in version imply substantive changes in content " ++
      "rather than differences in format. " ++ nonLiteralNote ++
      " This property is an inverse property of Is Version Of.") ∧
    t_isFormatOf.comment = some (nonLiteralNote ++
      " This property is an inverse property of Has Format.") ∧
    t_isPartOf.comment = some (nonLiteralNote ++
      " This property is an inverse property of Has Part.") ∧
    t_isReferencedBy.comment = some (nonLiteralNote ++
      " This property is an inverse property of References.") ∧
    t_isReplacedBy.comment = some (nonLiteralNote ++
      " This property is an inverse property of Replaces.") ∧
    t_isRequiredBy.comment = some (nonLiteralNote ++
      " This property is an inverse property of Requires.") ∧
    t_isVersionOf.comment = some ("Changes in version imply substantive changes in content " ++
      "rather than differences in format. " ++ nonLiteralNote ++
      " This property is an inverse property of Has Version.") ∧
    t_references.comment = some (nonLiteralNote ++
      " This property is an inverse property of Is Referenced By.") ∧
    t_replaces.comment = some (nonLiteralNote ++
      " This property is an inverse property of Is Replaced By.") ∧
    t_requires.comment = some (nonLiteralNote ++
      " This property is an inverse property of Is Required By.") ∧
    t_source.comment = some (nonLiteralNote ++ " The described resource may be derived from " ++
      "the related resource in whole or in part. Best practice is to identify the related " ++
      "resource by means of a URI or a string conforming to a formal identification system.") := by
  decide +kernel

/-- The non-literal usage notes are soft (the Abstract Model gives them no formal content);
    as a check of a description set they flag literal value surrogates. -/
def nonLiteralNoteFindings (ds : DescriptionSet) : List Statement :=
  ds.descriptions.flatMap fun d => d.statements.filter fun st =>
    intendedNonLiteral.contains st.propertyUri &&
      match st.surrogate with | .literal _ => true | _ => false

/-- The two rules never meet on one property: no literal-ranged property is "intended to be
    used with non-literal values", and every sub-property of a literal-ranged property is
    itself literal-ranged (so a range is never narrowed in a way that conflicts with a note). -/
theorem literal_rules_coherent :
    (literalRanged dcVocab).all (fun p => !intendedNonLiteral.contains p) = true ∧
    (dcVocab.subPropertyOf.filter fun e => (literalRanged dcVocab).contains e.2).all
      (fun e => (literalRanged dcVocab).contains e.1) = true := by
  decide +kernel

/-- Properties whose Comment recommends a URI and allows "a literal value" as fallback
    ("If this is not possible or feasible, a literal value that identifies ... may be
    provided"): creator, license, rightsHolder, subject (transcribed; `rights` says "a literal
    value (name, label, or short text) may be provided" and `language` allows "a literal value
    consisting of an IETF Best Current Practice 47 language tag"). -/
def literalFallback : List Iri :=
  [dcterms_creator, dcterms_license, dcterms_rightsHolder, dcterms_subject, dcterms_rights,
   dcterms_language]

/-- None of the literal-fallback properties has a formal range, so the fallback is allowed by
    the schemas; four of them have a non-literal "Range Includes" class. -/
theorem literal_fallback_unconstrained :
    literalFallback.all (fun p => !(dcVocab.hasRange.map (·.1)).contains p) = true ∧
    (literalFallback.filter fun p => htmlTerms.any fun r => r.iri == p && !r.rangeIncludes.isEmpty)
      = [dcterms_creator, dcterms_license, dcterms_rightsHolder, dcterms_rights,
         dcterms_language] := by
  decide +kernel

/-! ## 2.4 notes, 4 Values -/

/-- Section 4 "Values": the five examples of what a value is, with the kind of entity the text
    names ("a physical entity", "a conceptual entity", "a literal"). -/
inductive ValueKind where
  | physical | conceptual | physicalOrConceptual | literal
  deriving DecidableEq, Repr

def section4Examples : List (String × ValueKind) :=
  [("Dublin Core Creator: a person, organization or service", .physical),
   ("Dublin Core Date: a point (or range) in time", .conceptual),
   ("Dublin Core Coverage: a geographic region or country", .physical),
   ("Dublin Core Subject: a concept or a physical object or person", .physicalOrConceptual),
   ("FOAF name: a literal", .literal)]

/-- "Each of these entities is a resource": all five are values; four of the five are
    non-literal, so a value surrogate for them is non-literal. -/
theorem section4_nonliteral_count :
    (section4Examples.filter (·.2 != .literal)).length = 4 := by decide

/-! ## 5 Table 1 and Appendix A -/

/-- Section 5, Table 1, "DCMI Abstract Model semantics" (left column, right column). -/
def table1 : List (String × String) :=
  [("resource", "rdfs:Resource"), ("property or element", "rdf:Property"),
   ("class", "rdfs:Class"), ("syntax encoding scheme", "rdfs:Datatype"),
   ("has domain relationship", "rdfs:domain"), ("has range relationship", "rdfs:range"),
   ("sub-property of relationship", "rdfs:subPropertyOf"),
   ("sub-class of relationship", "rdfs:subClassOf"),
   ("plain value string", "Plain literal"), ("typed value string", "Typed literal")]

/-- Table 1 agrees with the slot-to-predicate map used in the comparison of the terms page
    with the schemas, and with the RDF classes of the types of term. -/
theorem table1_agrees :
    table1.lookup "has domain relationship" = some (iriName Slot.domain.pred) ∧
    table1.lookup "has range relationship" = some (iriName Slot.range.pred) ∧
    table1.lookup "sub-property of relationship" = some (iriName Slot.subPropertyOf.pred) ∧
    table1.lookup "sub-class of relationship" = some (iriName Slot.subClassOf.pred) ∧
    table1.lookup "property or element" = some (iriName TermType.property.rdfClass) ∧
    table1.lookup "class" = some (iriName TermType.cls.rdfClass) ∧
    table1.lookup "syntax encoding scheme" = some (iriName TermType.datatype.rdfClass) := by
  decide +kernel

/-- Section 7, "sub-property of (http://www.w3.org/2000/01/rdf-schema#SubPropertyOf)": the
    Terminology section prints the IRI with a capital S, unlike Table 1. -/
def terminologySubPropertyIri : String := "http://www.w3.org/2000/01/rdf-schema#SubPropertyOf"

theorem terminology_iri_differs :
    terminologySubPropertyIri ≠ (lookupPrefix "rdfs").getD "" ++ "subPropertyOf" ∧
    "http://www.w3.org/2000/01/rdf-schema#subPropertyOf" =
      (lookupPrefix "rdfs").getD "" ++ "subPropertyOf" := by decide +kernel

/-- Appendix A, Table 2: legacy DCMI Grammatical Principles term and the Abstract Model
    terms it roughly corresponds to. -/
def table2 : List (String × List String) :=
  [("vocabulary term", ["resource"]),
   ("element", ["property or element"]),
   ("element refinement", ["property with sub-property of relation"]),
   ("encoding scheme", ["syntax encoding scheme", "vocabulary encoding scheme"]),
   ("syntax encoding scheme", ["syntax encoding scheme"]),
   ("qualifier", ["property with sub-property of relation", "syntax encoding scheme",
      "vocabulary encoding scheme"]),
   ("vocabulary encoding scheme", ["vocabulary encoding scheme"])]

/-! ## Description sets as RDF -/

/-- Encoding of a description set as an RDF graph, following Table 1: a statement with a
    literal value surrogate gives a triple with a literal object; a non-literal value surrogate
    gives an IRI object (its value URI, otherwise a fresh blank node), a `dcam:memberOf` triple
    for its vocabulary encoding scheme URI, and one `rdf:value` triple per value string (the
    last two follow "Expressing Dublin Core metadata using RDF" [DCRDF], which the Abstract
    Model names as the other half of the formal semantics; DCRDF itself is not translated).
    Blank nodes are numbers above `noDt`: description `n` is `bnodeD n`, its `m`-th value
    `bnodeV n m`. -/
def ValueString.toObj : ValueString → Obj
  | .plain l t => .lit l (t.getD "") noDt
  | .typed l s => .lit l "" s

def bnodeD (n : Nat) : Iri := noDt + 1 + 1000 * n
def bnodeV (n m : Nat) : Iri := noDt + 1 + 1000 * n + m + 1

def statementTriples (subj vname : Iri) (st : Statement) : Graph :=
  match st.surrogate with
  | .literal vs => [⟨subj, st.propertyUri, vs.toObj⟩]
  | .nonLiteral u s ss =>
      let v := u.getD vname
      [⟨subj, st.propertyUri, .iri v⟩] ++ (s.toList.map fun x => ⟨v, dcam_memberOf, .iri x⟩) ++
        ss.map fun vs => ⟨v, rdf_value, vs.toObj⟩

def descriptionTriples (n : Nat) (d : Description) : Graph :=
  let subj := d.describedResourceUri.getD (bnodeD n)
  (d.statements.zipIdx).flatMap fun (st, m) => statementTriples subj (bnodeV n m) st

def DescriptionSet.toGraph (ds : DescriptionSet) : Graph :=
  (ds.descriptions.zipIdx).flatMap fun (d, n) => descriptionTriples n d

end Owl2Verify.SemWeb.Full.DcTerms
