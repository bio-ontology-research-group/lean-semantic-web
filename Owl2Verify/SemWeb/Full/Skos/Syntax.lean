/-!
  Owl2Verify.SemWeb.Full.Skos.Syntax
  SKOS Simple Knowledge Organization System Reference (W3C REC 18 Aug 2009):
  Sections 1.7.2 (URI abbreviations), 2 (namespace and vocabulary), Appendix A (labels),
  Appendix B.1 (SKOS-XL vocabulary), Appendix D (removed terms); RDF graphs used by the
  examples (Section 1.7.3).  Core Lean 4 only.
-/

namespace Owl2Verify.SemWeb.Full.Skos

/-! ## Namespaces (Table 1 of Section 1.7.2, Section 2, Appendix B.1) -/

/-- Section 1.7.2, Table 1 "URI Abbreviations" (`skos:`, `rdf:`, `rdfs:`, `owl:`), Appendix B.1
    (`skosxl:`), and the base URI `<http://example.org/ns/>` of the examples (Section 1.7.3). -/
inductive Ns where
  | skos | skosxl | rdf | rdfs | owl | base
  deriving DecidableEq, Repr

/-- Namespace URIs: "http://www.w3.org/2004/02/skos/core#" (Section 2),
    "http://www.w3.org/2008/05/skos-xl#" (B.1), Table 1 of 1.7.2, `@base <http://example.org/ns/>`. -/
def Ns.uri : Ns → String
  | .skos => "http://www.w3.org/2004/02/skos/core#"
  | .skosxl => "http://www.w3.org/2008/05/skos-xl#"
  | .rdf => "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
  | .rdfs => "http://www.w3.org/2000/01/rdf-schema#"
  | .owl => "http://www.w3.org/2002/07/owl#"
  | .base => "http://example.org/ns/"

/-! ## The SKOS vocabulary (Section 2, Table 1) -/

/-- Section 2, Table 1: the 32 URIs of the SKOS vocabulary. -/
inductive SkosV where
  | Concept | ConceptScheme | inScheme | hasTopConcept | topConceptOf
  | altLabel | hiddenLabel | prefLabel | notation
  | changeNote | definition | editorialNote | example | historyNote | note | scopeNote
  | broader | broaderTransitive | narrower | narrowerTransitive | related | semanticRelation
  | Collection | OrderedCollection | member | memberList
  | broadMatch | closeMatch | exactMatch | mappingRelation | narrowMatch | relatedMatch
  deriving DecidableEq, Repr

/-- Local names of the SKOS vocabulary (appended to the SKOS namespace URI). -/
def SkosV.name : SkosV → String
  | .Concept => "Concept" | .ConceptScheme => "ConceptScheme" | .inScheme => "inScheme"
  | .hasTopConcept => "hasTopConcept" | .topConceptOf => "topConceptOf"
  | .altLabel => "altLabel" | .hiddenLabel => "hiddenLabel" | .prefLabel => "prefLabel"
  | .notation => "notation" | .changeNote => "changeNote" | .definition => "definition"
  | .editorialNote => "editorialNote" | .example => "example" | .historyNote => "historyNote"
  | .note => "note" | .scopeNote => "scopeNote" | .broader => "broader"
  | .broaderTransitive => "broaderTransitive" | .narrower => "narrower"
  | .narrowerTransitive => "narrowerTransitive" | .related => "related"
  | .semanticRelation => "semanticRelation" | .Collection => "Collection"
  | .OrderedCollection => "OrderedCollection" | .member => "member"
  | .memberList => "memberList" | .broadMatch => "broadMatch" | .closeMatch => "closeMatch"
  | .exactMatch => "exactMatch" | .mappingRelation => "mappingRelation"
  | .narrowMatch => "narrowMatch" | .relatedMatch => "relatedMatch"

/-- All 32 members of the SKOS vocabulary, in the order of Table 1 of Section 2. -/
def SkosV.all : List SkosV :=
  [.Concept, .ConceptScheme, .inScheme, .hasTopConcept, .topConceptOf,
   .altLabel, .hiddenLabel, .prefLabel, .notation,
   .changeNote, .definition, .editorialNote, .example, .historyNote, .note, .scopeNote,
   .broader, .broaderTransitive, .narrower, .narrowerTransitive, .related, .semanticRelation,
   .Collection, .OrderedCollection, .member, .memberList,
   .broadMatch, .closeMatch, .exactMatch, .mappingRelation, .narrowMatch, .relatedMatch]

/-- The section that defines each URI (Table 1, column "Definition"). -/
def SkosV.section : SkosV → Nat
  | .Concept => 3
  | .ConceptScheme | .inScheme | .hasTopConcept | .topConceptOf => 4
  | .altLabel | .hiddenLabel | .prefLabel => 5
  | .notation => 6
  | .changeNote | .definition | .editorialNote | .example | .historyNote | .note
  | .scopeNote => 7
  | .broader | .broaderTransitive | .narrower | .narrowerTransitive | .related
  | .semanticRelation => 8
  | .Collection | .OrderedCollection | .member | .memberList => 9
  | .broadMatch | .closeMatch | .exactMatch | .mappingRelation | .narrowMatch
  | .relatedMatch => 10

/-- Vocabulary subsections 3.2, 4.2, ..., 10.2: the URIs listed under "Vocabulary" in each
    section. -/
def sectionVocabulary : Nat → List SkosV
  | 3 => [.Concept]
  | 4 => [.ConceptScheme, .inScheme, .hasTopConcept, .topConceptOf]
  | 5 => [.prefLabel, .altLabel, .hiddenLabel]
  | 6 => [.notation]
  | 7 => [.note, .changeNote, .definition, .editorialNote, .example, .historyNote, .scopeNote]
  | 8 => [.semanticRelation, .broader, .narrower, .related, .broaderTransitive,
          .narrowerTransitive]
  | 9 => [.Collection, .OrderedCollection, .member, .memberList]
  | 10 => [.mappingRelation, .closeMatch, .exactMatch, .broadMatch, .narrowMatch,
           .relatedMatch]
  | _ => []

/-- Appendix A: the rdfs:label-like "Label:" entry of each term, verbatim.  (Note the entry
    for `hasTopConcept` is the single word "label"; see Observations.) -/
def SkosV.appendixALabel : SkosV → String
  | .Concept => "Concept" | .ConceptScheme => "Concept Scheme" | .inScheme => "is in scheme"
  | .hasTopConcept => "label" | .topConceptOf => "is top concept in scheme"
  | .altLabel => "alternative label" | .hiddenLabel => "hidden label"
  | .prefLabel => "preferred label" | .notation => "notation"
  | .changeNote => "change note" | .definition => "definition"
  | .editorialNote => "editorial note" | .example => "example"
  | .historyNote => "history note" | .note => "note" | .scopeNote => "scope note"
  | .broader => "has broader" | .broaderTransitive => "has broader transitive"
  | .narrower => "has narrower" | .narrowerTransitive => "has narrower transitive"
  | .related => "has related" | .semanticRelation => "is in semantic relation with"
  | .Collection => "Collection" | .OrderedCollection => "Ordered Collection"
  | .member => "has member" | .memberList => "has member list"
  | .broadMatch => "has broader match" | .closeMatch => "has close match"
  | .exactMatch => "has exact match" | .mappingRelation => "is in mapping relation with"
  | .narrowMatch => "has narrower match" | .relatedMatch => "has related match"

/-- Table 1 lists exactly the 32 URIs, all with different local names. -/
theorem SkosV.all_length : SkosV.all.length = 32 := by decide

theorem SkosV.names_nodup : (SkosV.all.map SkosV.name).Nodup := by decide

/-- Every constructor occurs in `SkosV.all`. -/
theorem SkosV.mem_all (v : SkosV) : v ∈ SkosV.all := by cases v <;> decide

/-- Table 1, column "Definition": the sections 3-10 vocabulary lists partition the vocabulary
    and agree with the section recorded in Table 1. -/
theorem sectionVocabulary_agrees :
    (∀ v : SkosV, v ∈ sectionVocabulary v.section) ∧
    (sectionVocabulary 3 ++ sectionVocabulary 4 ++ sectionVocabulary 5 ++ sectionVocabulary 6 ++
      sectionVocabulary 7 ++ sectionVocabulary 8 ++ sectionVocabulary 9 ++
      sectionVocabulary 10).length = 32 := by
  refine ⟨fun v => ?_, by decide⟩
  cases v <;> decide

/-! ## The SKOS-XL vocabulary (Appendix B.1, Table 2) -/

/-- Appendix B.1, Table 2: the six URIs of the SKOS-XL vocabulary. -/
inductive XlV where
  | Label | literalForm | prefLabel | altLabel | hiddenLabel | labelRelation
  deriving DecidableEq, Repr

def XlV.name : XlV → String
  | .Label => "Label" | .literalForm => "literalForm" | .prefLabel => "prefLabel"
  | .altLabel => "altLabel" | .hiddenLabel => "hiddenLabel"
  | .labelRelation => "labelRelation"

def XlV.all : List XlV :=
  [.Label, .literalForm, .prefLabel, .altLabel, .hiddenLabel, .labelRelation]

/-- B.5: the "Label:" entries of the schema overview. -/
def XlV.appendixBLabel : XlV → String
  | .Label => "Label" | .literalForm => "literal form" | .prefLabel => "preferred label"
  | .altLabel => "alternative label" | .hiddenLabel => "hidden label"
  | .labelRelation => "label relation"

theorem XlV.all_length : XlV.all.length = 6 := by decide
theorem XlV.names_nodup : (XlV.all.map XlV.name).Nodup := by decide

/-! ## RDF, RDFS and OWL vocabulary used by the document -/

/-- RDF vocabulary used in the statements and examples. -/
inductive RdfV where
  | type | List | first | rest | nil
  deriving DecidableEq, Repr

/-- RDFS vocabulary used in the statements and examples. -/
inductive RdfsV where
  | label | subPropertyOf | subClassOf | domain | range
  deriving DecidableEq, Repr

/-- OWL vocabulary used in the statements and examples. -/
inductive OwlV where
  | Class | ObjectProperty | DatatypeProperty | AnnotationProperty | SymmetricProperty
  | TransitiveProperty | FunctionalProperty | inverseOf | disjointWith | differentFrom
  | sameAs | Ontology
  deriving DecidableEq, Repr

/-- The whole vocabulary a statement of the data model can mention. -/
inductive Voc where
  | skos (v : SkosV)
  | xl (v : XlV)
  | rdf (v : RdfV)
  | rdfs (v : RdfsV)
  | owl (v : OwlV)
  deriving DecidableEq, Repr

def Voc.ns : Voc → Ns
  | .skos _ => .skos | .xl _ => .skosxl | .rdf _ => .rdf | .rdfs _ => .rdfs | .owl _ => .owl

def Voc.name : Voc → String
  | .skos v => v.name
  | .xl v => v.name
  | .rdf .type => "type" | .rdf .List => "List" | .rdf .first => "first"
  | .rdf .rest => "rest" | .rdf .nil => "nil"
  | .rdfs .label => "label" | .rdfs .subPropertyOf => "subPropertyOf"
  | .rdfs .subClassOf => "subClassOf" | .rdfs .domain => "domain" | .rdfs .range => "range"
  | .owl .Class => "Class" | .owl .ObjectProperty => "ObjectProperty"
  | .owl .DatatypeProperty => "DatatypeProperty"
  | .owl .AnnotationProperty => "AnnotationProperty"
  | .owl .SymmetricProperty => "SymmetricProperty"
  | .owl .TransitiveProperty => "TransitiveProperty"
  | .owl .FunctionalProperty => "FunctionalProperty" | .owl .inverseOf => "inverseOf"
  | .owl .disjointWith => "disjointWith" | .owl .differentFrom => "differentFrom"
  | .owl .sameAs => "sameAs" | .owl .Ontology => "Ontology"

/-- The full URI string of a vocabulary item: namespace URI followed by the local name. -/
def Voc.uri (v : Voc) : String := v.ns.uri ++ v.name

/-! ## RDF terms and graphs -/

/-- RDF terms.  URIs of the vocabulary are `voc v` (a namespace plus a local name, Section 2:
    "All URIs in the SKOS vocabulary are constructed by appending a local name ... to the SKOS
    namespace URI"; the full URI string is `Voc.uri v`); `ex n` is a URI of the examples' base
    namespace `<http://example.org/ns/>` (Section 1.7.3), identified by a numeric code (each
    example file fixes the names; modelling note: numeric codes make equality tests cheap for
    the kernel).  `plain lex lang` is an RDF plain literal (Section 5.1: "a lexical form ... and
    an optional language tag"); `typed lex dt` is a typed literal (Section 6.5.1: "a UNICODE
    string combined with a datatype URI"; the datatype URI is a base-namespace code).
    Language tags are kept as written; they are compared up to ASCII case (`tagKey`,
    [RDF-CONCEPTS] 6.5, RFC 5646 2.1.1), and the interpretation identifies plain literals whose
    tags differ only in case (`Interp.iPlain_case`).  The well-formedness of a tag (the BCP 47
    grammar) is not checked: the examples only use well-formed tags. -/
inductive Term where
  | voc (v : Voc)
  | ex (n : Nat)
  | bnode (n : Nat)
  | plain (lex : String) (lang : Option String)
  | typed (lex : String) (dt : Nat)
  deriving DecidableEq, Repr

/-- An RDF triple (Section 1.7.1: statements "could be stated as RDF triples"). -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- A finite RDF graph (a list of triples; order and duplicates are immaterial to every
    definition below). -/
abbrev Graph := List Triple

/-- Is the term an RDF plain literal? -/
def Term.isPlain : Term → Bool
  | .plain _ _ => true
  | _ => false

/-- Is the term a typed literal? -/
def Term.isTyped : Term → Bool
  | .typed _ _ => true
  | _ => false

/-- Does the term carry a language tag? -/
def Term.hasTag : Term → Bool
  | .plain _ (some _) => true
  | _ => false

/-- The language tag of a plain literal (`some none`: plain literal without tag; `none`: not a
    plain literal). -/
def Term.langOf : Term → Option (Option String)
  | .plain _ g => some g
  | _ => none

/-! ## Language tags: case-insensitive comparison (Section 5.1, [BCP47], [RDF-CONCEPTS] 6.5)

  Section 5.1: "an optional language tag, which is a string of characters conforming to the
  syntax defined by [BCP47]".  [RDF-CONCEPTS] (2004) 6.5: plain literals have "optionally a
  language tag as defined by [RFC-3066], normalized to lowercase"; "the result of comparing two
  language tags should not be sensitive to the case of the original input".  RFC 5646 (BCP 47)
  2.1.1: "the uppercase US-ASCII letters in the range 'A' through 'Z' are always considered
  equivalent and mapped directly to their US-ASCII lowercase equivalents in the range 'a'
  through 'z'".  RDF 1.1 Concepts 3.3: "The value space of language tags is always in lower
  case."  So tags are compared after mapping 'A'-'Z' to 'a'-'z' (no other case folding). -/

/-- RFC 5646 2.1.1: US-ASCII 'A'..'Z' (code points 65..90) map to 'a'..'z'; every other
    character is unchanged. -/
def lowerC (c : Char) : Char :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c

/-- The comparison key of a language tag: its characters with ASCII letters lower-cased. -/
def tagKey (s : String) : List Char := s.toList.map lowerC

/-- [RDF-CONCEPTS] 6.5: the language tag "normalized to lowercase". -/
def normTag (s : String) : String := String.ofList (tagKey s)

/-- The tag is already in normal (lower-case) form. -/
def tagIsLower (s : String) : Bool := s.toList.all fun c => decide (lowerC c = c)

theorem normTag_toList (s : String) : (normTag s).toList = tagKey s := String.toList_ofList

theorem normTag_of_tagIsLower {s : String} (h : tagIsLower s = true) : normTag s = s := by
  unfold normTag tagKey
  have : s.toList.map lowerC = s.toList := by
    unfold tagIsLower at h
    rw [List.all_eq_true] at h
    conv => rhs; rw [← List.map_id s.toList]
    apply List.map_congr_left
    intro c hc; have := h c hc; simpa using this
  rw [this, String.ofList_toList]

/-- Optional tags compare equal up to case. -/
def tagKeyOpt (g : Option String) : Option (List Char) := g.map tagKey

theorem map_normTag_eq (g : Option String) : g.map normTag = (tagKeyOpt g).map String.ofList := by
  cases g <;> rfl

theorem map_normTag_toList (g : Option String) :
    (g.map normTag).map String.toList = tagKeyOpt g := by
  cases g <;> simp [tagKeyOpt, normTag_toList]

/-- The language tag of a plain literal, up to case (`some none`: plain literal without tag;
    `none`: not a plain literal). -/
def Term.langKey (t : Term) : Option (Option (List Char)) := t.langOf.map tagKeyOpt

/-- Lower-casing is idempotent. -/
theorem lowerC_idem (c : Char) : lowerC (lowerC c) = lowerC c := by
  by_cases h : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · have key : ∀ n, n < 26 →
        lowerC (lowerC (Char.ofNat (65 + n))) = lowerC (Char.ofNat (65 + n)) := by decide
    have hc : c = Char.ofNat (65 + (c.toNat - 65)) := by
      rw [show 65 + (c.toNat - 65) = c.toNat by omega, Char.ofNat_toNat]
    rw [hc]; exact key _ (by omega)
  · have : lowerC c = c := by simp [lowerC, h]
    rw [this, this]

theorem tagKey_normTag (s : String) : tagKey (normTag s) = tagKey s := by
  simp only [tagKey, normTag, String.toList_ofList, List.map_map]
  apply List.map_congr_left
  intro c _
  exact lowerC_idem c

theorem tagKeyOpt_normTag (g : Option String) : tagKeyOpt (g.map normTag) = tagKeyOpt g := by
  cases g <;> simp [tagKeyOpt, tagKey_normTag]

/-- The abstract-syntax form of a term ([RDF-CONCEPTS] 6.5): language tags in lower case. -/
def Term.norm : Term → Term
  | .plain l g => .plain l (g.map normTag)
  | t => t

/-- The term is in abstract-syntax (lower-case tag) form. -/
def Term.isNorm : Term → Bool
  | .plain _ (some t) => tagIsLower t
  | _ => true

theorem Term.norm_of_isNorm {t : Term} (h : t.isNorm = true) : t.norm = t := by
  cases t with
  | plain l g =>
    cases g with
    | none => rfl
    | some s => simp [Term.isNorm] at h; simp [Term.norm, normTag_of_tagIsLower h]
  | _ => rfl

def Triple.norm (t : Triple) : Triple := ⟨t.s.norm, t.p.norm, t.o.norm⟩

def Triple.isNorm (t : Triple) : Bool := t.s.isNorm && t.p.isNorm && t.o.isNorm

theorem Triple.norm_of_isNorm {t : Triple} (h : t.isNorm = true) : t.norm = t := by
  simp only [Triple.isNorm, Bool.and_eq_true] at h
  cases t
  simp [Triple.norm, Term.norm_of_isNorm h.1.1, Term.norm_of_isNorm h.1.2,
    Term.norm_of_isNorm h.2]

/-- RFC 5646 2.1.1: "the tag "I-AMI" is considered equivalent to that value "i-ami"". -/
example : tagKey "I-AMI" = tagKey "i-ami" ∧ normTag "I-AMI" = "i-ami" := by decide +kernel
/-- Tags of the examples: "en-GB" and "en-US" stay different; "ja-Hani" normalises to
    "ja-hani"; "en-GB" and "EN-gb" are the same tag. -/
example : tagKey "en-GB" ≠ tagKey "en-US" ∧ normTag "ja-Hani" = "ja-hani" ∧
    tagKey "en-GB" = tagKey "EN-gb" ∧ tagIsLower "ja-Hani" = false ∧
    tagIsLower "en" = true := by decide +kernel

/-- Two terms that are certainly different resources in every interpretation: plain literals
    with different lexical form or tag (tags compared up to case), and a plain against a typed
    literal (Section 6.5.4: "a typed literal does not have a language tag, and a plain literal
    does not have a datatype URI"). -/
def Term.defDistinct : Term → Term → Bool
  | .plain l g, .plain l' g' => !(decide (l = l') && decide (tagKeyOpt g = tagKeyOpt g'))
  | .plain _ _, .typed _ _ => true
  | .typed _ _, .plain _ _ => true
  | _, _ => false

/-- The RDF term denoted by a vocabulary item. -/
def Voc.term (v : Voc) : Term := .voc v

/-- Plain literal without language tag, and with language tag. -/
def lit (s : String) : Term := .plain s none
def litL (s : String) (l : String) : Term := .plain s (some l)

/-! ## RDF 1.1 reading of "RDF plain literal" (S12, S51)

  The document cites [RDF-CONCEPTS] of 2004, where a plain literal is a lexical form with an
  optional language tag.  RDF 1.1 Concepts 3.3 removes the name but keeps both forms: "Simple
  literals are syntactic sugar for abstract syntax literals with the datatype IRI
  http://www.w3.org/2001/XMLSchema#string.  Similarly, most concrete syntaxes represent
  language-tagged strings without the datatype IRI because it always equals
  http://www.w3.org/1999/02/22-rdf-syntax-ns#langString."  The RDF 1.1 literal forms are
  mapped to `Term` below; the class of RDF plain literals is then the class of literals whose
  datatype is `xsd:string` or `rdf:langString`, which is exactly what `Term.plain` covers. -/

/-- RDF 1.1 literals as written: a simple literal, a language-tagged string, an explicit
    `xsd:string` literal, or a literal with another datatype (a base-namespace code). -/
inductive Lit11 where
  | simple (lex : String)
  | langString (lex : String) (tag : String)
  | xsdString (lex : String)
  | other (lex : String) (dt : Nat)
  deriving DecidableEq, Repr

/-- RDF 1.1 Concepts 3.3: the simple literal "x" and "x"^^xsd:string are the same literal; a
    language-tagged string is an `rdf:langString`. -/
def Lit11.toTerm : Lit11 → Term
  | .simple l => .plain l none
  | .langString l t => .plain l (some t)
  | .xsdString l => .plain l none
  | .other l d => .typed l d

/-- RDF 1.1 reading of "the class of RDF plain literals": the datatype is `xsd:string` or
    `rdf:langString`. -/
def Lit11.isPlain11 : Lit11 → Bool
  | .other _ _ => false
  | _ => true

/-- The 2004 class of plain literals and the RDF 1.1 reading agree on every literal. -/
theorem Lit11.isPlain_toTerm (l : Lit11) : l.toTerm.isPlain = l.isPlain11 := by
  cases l <;> rfl

/-- "x" and "x"^^xsd:string are one term. -/
theorem Lit11.simple_eq_xsdString (l : String) :
    (Lit11.simple l).toTerm = (Lit11.xsdString l).toTerm := rfl

/-! ## URI abbreviations (Section 1.7.2) -/

/-- Section 1.7.2: "skos:Concept is an abbreviation of
    <http://www.w3.org/2004/02/skos/core#Concept>". -/
example : (Voc.skos .Concept).uri = "http://www.w3.org/2004/02/skos/core#Concept" := by
  decide +kernel

/-- Section 1.7.2: "<example> and <http://example.org/ns/example> are the same URI" (relative
    URIs are resolved against the base URI by concatenation). -/
def relUri (local_ : String) : String := Ns.base.uri ++ local_

example : relUri "example" = "http://example.org/ns/example" := by decide +kernel

/-- Appendix B.1: "skosxl:Label" expands to <http://www.w3.org/2008/05/skos-xl#Label>. -/
example : (Voc.xl .Label).uri = "http://www.w3.org/2008/05/skos-xl#Label" := by decide +kernel

/-- Convenience: a triple of a term, a vocabulary property and a term. -/
def tr (s : Term) (p : Voc) (o : Term) : Triple := ⟨s, p.term, o⟩

/-! ## Appendix D: removed vocabulary -/

/-- Appendix D: "those elements which have been removed from the recent version of the
    vocabulary are listed below." -/
def removedTerms : List String :=
  ["symbol", "prefSymbol", "altSymbol", "CollectableProperty", "subject", "isSubjectOf",
   "primarySubject", "isPrimarySubjectOf", "subjectIndicator"]

/-- None of the removed local names is in the current vocabulary (Appendix D). -/
theorem removedTerms_not_current :
    ∀ s ∈ removedTerms, s ∉ SkosV.all.map SkosV.name := by decide

end Owl2Verify.SemWeb.Full.Skos
