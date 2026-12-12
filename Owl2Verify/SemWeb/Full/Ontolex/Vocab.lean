/-!
  Owl2Verify.SemWeb.Full.Ontolex.Vocab
  Lexicon Model for Ontologies (OntoLex-lemon), W3C Ontology-Lexicon Community Group,
  Final Community Group Report, 10 May 2016 (https://www.w3.org/2016/05/ontolex/).
  This is a Community Group report, not a W3C Recommendation.

  Sections 2.2 (namespaces), 2.3 (conventions), and the vocabulary of Sections 3-7: every
  class and property for which the document gives a definition block ("URI: ..."), plus the
  inverse properties it names in "InverseOf:" lines.  RDF terms and graphs used by the
  examples.  Core Lean 4 only.
-/

namespace Owl2Verify.SemWeb.Full.Ontolex

/-! ## Section 2.2 Namespaces -/

/-- Section 2.2: "The model is available with the following sub-namespaces for the various
    modules of the overall model". -/
inductive Module where
  | ontolex | synsem | decomp | vartrans | lime
  deriving DecidableEq, Repr

/-- Section 2.2: the five module namespace URIs, verbatim. -/
def Module.ns : Module → String
  | .ontolex => "http://www.w3.org/ns/lemon/ontolex#"
  | .synsem => "http://www.w3.org/ns/lemon/synsem#"
  | .decomp => "http://www.w3.org/ns/lemon/decomp#"
  | .vartrans => "http://www.w3.org/ns/lemon/vartrans#"
  | .lime => "http://www.w3.org/ns/lemon/lime#"

/-- Section 2.2: "All modules may be imported from the following URL:
    http://www.w3.org/ns/lemon/all". -/
def allModulesUrl : String := "http://www.w3.org/ns/lemon/all"

/-- Section 2.3: the prefix declarations "assumed throughout all the examples" (the five lemon
    prefixes and the twelve prefixes of other models), as (prefix, namespace) pairs, verbatim
    and in document order. -/
def conventionPrefixes : List (String × String) :=
  [("ontolex", "http://www.w3.org/ns/lemon/ontolex#"),
   ("synsem", "http://www.w3.org/ns/lemon/synsem#"),
   ("decomp", "http://www.w3.org/ns/lemon/decomp#"),
   ("vartrans", "http://www.w3.org/ns/lemon/vartrans#"),
   ("lime", "http://www.w3.org/ns/lemon/lime#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("owl", "http://www.w3.org/2002/07/owl#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("skos", "http://www.w3.org/2004/02/skos#"),
   ("dbr", "http://dbpedia.org/resource/"),
   ("dbo", "http://dbpedia.org/ontology/"),
   ("void", "http://rdfs.org/ns/void#"),
   ("lexinfo", "http://www.lexinfo.net/ontology/2.0/lexinfo#"),
   ("semiotics", "http://www.ontologydesignpatterns.org/cp/owl/semiotics.owl#"),
   ("oils", "http://lemon-model.net/oils#"),
   ("dct", "http://purl.org/dc/terms/"),
   ("provo", "http://www.w3.org/ns/prov#")]

/-- The five lemon prefixes of Section 2.3 agree with the namespaces of Section 2.2. -/
theorem conventionPrefixes_agree_2_2 :
    (conventionPrefixes.take 5).map Prod.snd =
      [Module.ontolex, .synsem, .decomp, .vartrans, .lime].map Module.ns := by decide

/-! ## The lemon vocabulary (Sections 3-7) -/

/-- Kind of a vocabulary term, as stated in the heading of its definition block
    ("(Class)", "(Object Property)", "(Datatype Property)"). -/
inductive Kind where
  | cls | objProp | dataProp
  deriving DecidableEq, Repr

/-- Every term of the five modules that has a definition block in Sections 3-7, plus the
    inverse properties named in "InverseOf:" lines (isDenotedBy, isSenseOf, isReferenceOf,
    isEvokedBy, isLexicalizedSenseOf, isConceptOf), which have no block of their own.
    Constructors are in document order. -/
inductive Term where
  -- 3 Core (ontolex)
  | LexicalEntry | Word | MultiwordExpression | Affix
  | Form | lexicalForm | writtenRep | phoneticRep | representation | canonicalForm | otherForm
  | morphologicalPattern
  | denotes | isDenotedBy
  | LexicalSense | sense | isSenseOf | reference | isReferenceOf
  | usage
  | LexicalConcept | evokes | isEvokedBy | lexicalizedSense | isLexicalizedSenseOf
  | concept | isConceptOf | ConceptSet
  -- 4 synsem
  | SyntacticFrame | synBehavior | SyntacticArgument | synArg
  | OntoMap | ontoMapping | ontoCorrespondence | isA | subjOfProp | objOfProp | marker
  | submap | optional
  | condition | propertyDomain | propertyRange
  -- 5 decomp
  | subterm | Component | constituent | correspondsTo
  -- 6 vartrans
  | lexicalRel | senseRel | LexicoSemanticRelation | relates | source | target
  | LexicalRelation | category | SenseRelation | TerminologicalRelation
  | conceptRel | ConceptualRelation
  | Translation | translation | translatableAs | TranslationSet | trans
  -- 7 lime
  | Lexicon | entry | language | lexicalEntries | linguisticCatalog
  | LexicalizationSet | referenceDataset | lexiconDataset | lexicalizationModel | references
  | lexicalizations | avgNumOfLexicalizations | percentage
  | partition | resourceType
  | LexicalLinkset | conceptualDataset | concepts | links | avgNumOfLinks
  | ConceptualizationSet | conceptualizations | avgAmbiguity | avgSynonymy
  deriving DecidableEq, Repr

/-- The module (and namespace) of each term, from its "URI:" line. -/
def Term.module : Term → Module
  | .LexicalEntry | .Word | .MultiwordExpression | .Affix | .Form | .lexicalForm | .writtenRep
  | .phoneticRep | .representation | .canonicalForm | .otherForm | .morphologicalPattern
  | .denotes | .isDenotedBy | .LexicalSense | .sense | .isSenseOf | .reference
  | .isReferenceOf | .usage | .LexicalConcept | .evokes | .isEvokedBy | .lexicalizedSense
  | .isLexicalizedSenseOf | .concept | .isConceptOf | .ConceptSet => .ontolex
  | .SyntacticFrame | .synBehavior | .SyntacticArgument | .synArg | .OntoMap | .ontoMapping
  | .ontoCorrespondence | .isA | .subjOfProp | .objOfProp | .marker | .submap | .optional
  | .condition | .propertyDomain | .propertyRange => .synsem
  | .subterm | .Component | .constituent | .correspondsTo => .decomp
  | .lexicalRel | .senseRel | .LexicoSemanticRelation | .relates | .source | .target
  | .LexicalRelation | .category | .SenseRelation | .TerminologicalRelation | .conceptRel
  | .ConceptualRelation | .Translation | .translation | .translatableAs | .TranslationSet
  | .trans => .vartrans
  | .Lexicon | .entry | .language | .lexicalEntries | .linguisticCatalog | .LexicalizationSet
  | .referenceDataset | .lexiconDataset | .lexicalizationModel | .references
  | .lexicalizations | .avgNumOfLexicalizations | .percentage | .partition | .resourceType
  | .LexicalLinkset | .conceptualDataset | .concepts | .links | .avgNumOfLinks
  | .ConceptualizationSet | .conceptualizations | .avgAmbiguity | .avgSynonymy => .lime

/-- The kind given in each definition heading.  The six unblocked inverse properties are
    object properties (inverses of object properties). -/
def Term.kind : Term → Kind
  | .LexicalEntry | .Word | .MultiwordExpression | .Affix | .Form | .LexicalSense
  | .LexicalConcept | .ConceptSet | .SyntacticFrame | .SyntacticArgument | .OntoMap
  | .Component | .LexicoSemanticRelation | .LexicalRelation | .SenseRelation
  | .TerminologicalRelation | .ConceptualRelation | .Translation | .TranslationSet
  | .Lexicon | .LexicalizationSet | .LexicalLinkset | .ConceptualizationSet => .cls
  | .writtenRep | .phoneticRep | .representation | .optional | .language | .lexicalEntries
  | .references | .lexicalizations | .avgNumOfLexicalizations | .percentage | .concepts
  | .links | .avgNumOfLinks | .conceptualizations | .avgAmbiguity | .avgSynonymy => .dataProp
  | _ => .objProp

/-- Local name of each term (the part of the "URI:" line after the namespace). -/
def Term.name : Term → String
  | .LexicalEntry => "LexicalEntry" | .Word => "Word"
  | .MultiwordExpression => "MultiwordExpression" | .Affix => "Affix" | .Form => "Form"
  | .lexicalForm => "lexicalForm" | .writtenRep => "writtenRep" | .phoneticRep => "phoneticRep"
  | .representation => "representation" | .canonicalForm => "canonicalForm"
  | .otherForm => "otherForm" | .morphologicalPattern => "morphologicalPattern"
  | .denotes => "denotes" | .isDenotedBy => "isDenotedBy" | .LexicalSense => "LexicalSense"
  | .sense => "sense" | .isSenseOf => "isSenseOf" | .reference => "reference"
  | .isReferenceOf => "isReferenceOf" | .usage => "usage" | .LexicalConcept => "LexicalConcept"
  | .evokes => "evokes" | .isEvokedBy => "isEvokedBy" | .lexicalizedSense => "lexicalizedSense"
  | .isLexicalizedSenseOf => "isLexicalizedSenseOf" | .concept => "concept"
  | .isConceptOf => "isConceptOf" | .ConceptSet => "ConceptSet"
  | .SyntacticFrame => "SyntacticFrame" | .synBehavior => "synBehavior"
  | .SyntacticArgument => "SyntacticArgument" | .synArg => "synArg" | .OntoMap => "OntoMap"
  | .ontoMapping => "ontoMapping" | .ontoCorrespondence => "ontoCorrespondence" | .isA => "isA"
  | .subjOfProp => "subjOfProp" | .objOfProp => "objOfProp" | .marker => "marker"
  | .submap => "submap" | .optional => "optional" | .condition => "condition"
  | .propertyDomain => "propertyDomain" | .propertyRange => "propertyRange"
  | .subterm => "subterm" | .Component => "Component" | .constituent => "constituent"
  | .correspondsTo => "correspondsTo" | .lexicalRel => "lexicalRel" | .senseRel => "senseRel"
  | .LexicoSemanticRelation => "LexicoSemanticRelation" | .relates => "relates"
  | .source => "source" | .target => "target" | .LexicalRelation => "LexicalRelation"
  | .category => "category" | .SenseRelation => "SenseRelation"
  | .TerminologicalRelation => "TerminologicalRelation" | .conceptRel => "conceptRel"
  | .ConceptualRelation => "ConceptualRelation" | .Translation => "Translation"
  | .translation => "translation" | .translatableAs => "translatableAs"
  | .TranslationSet => "TranslationSet" | .trans => "trans" | .Lexicon => "Lexicon"
  | .entry => "entry" | .language => "language" | .lexicalEntries => "lexicalEntries"
  | .linguisticCatalog => "linguisticCatalog" | .LexicalizationSet => "LexicalizationSet"
  | .referenceDataset => "referenceDataset" | .lexiconDataset => "lexiconDataset"
  | .lexicalizationModel => "lexicalizationModel" | .references => "references"
  | .lexicalizations => "lexicalizations"
  | .avgNumOfLexicalizations => "avgNumOfLexicalizations" | .percentage => "percentage"
  | .partition => "partition" | .resourceType => "resourceType"
  | .LexicalLinkset => "LexicalLinkset" | .conceptualDataset => "conceptualDataset"
  | .concepts => "concepts" | .links => "links" | .avgNumOfLinks => "avgNumOfLinks"
  | .ConceptualizationSet => "ConceptualizationSet"
  | .conceptualizations => "conceptualizations" | .avgAmbiguity => "avgAmbiguity"
  | .avgSynonymy => "avgSynonymy"

/-- The full URI: module namespace followed by the local name (the "URI:" line). -/
def Term.uri (t : Term) : String := t.module.ns ++ t.name

/-- Does the document give this term its own definition block?  (False exactly for the six
    inverse properties that only occur in "InverseOf:" lines.) -/
def Term.hasBlock : Term → Bool
  | .isDenotedBy | .isSenseOf | .isReferenceOf | .isEvokedBy | .isLexicalizedSenseOf
  | .isConceptOf => false
  | _ => true

/-- The section in which each term is defined. -/
def Term.sec : Term → String
  | .LexicalEntry | .Word | .MultiwordExpression | .Affix => "3.1"
  | .Form | .lexicalForm | .writtenRep | .phoneticRep | .representation | .canonicalForm
  | .otherForm | .morphologicalPattern => "3.2"
  | .denotes | .isDenotedBy => "3.3"
  | .LexicalSense | .sense | .isSenseOf | .reference | .isReferenceOf => "3.4"
  | .usage => "3.5"
  | .LexicalConcept | .evokes | .isEvokedBy | .lexicalizedSense | .isLexicalizedSenseOf
  | .concept | .isConceptOf | .ConceptSet => "3.6"
  | .SyntacticFrame | .synBehavior | .SyntacticArgument | .synArg => "4.1"
  | .OntoMap | .ontoMapping | .ontoCorrespondence | .isA | .subjOfProp | .objOfProp
  | .marker => "4.2"
  | .submap | .optional => "4.3"
  | .condition | .propertyDomain | .propertyRange => "4.4"
  | .subterm => "5.1"
  | .Component | .constituent | .correspondsTo => "5.2"
  | .lexicalRel | .senseRel | .LexicoSemanticRelation | .relates | .source | .target
  | .LexicalRelation | .category | .SenseRelation | .TerminologicalRelation | .conceptRel
  | .ConceptualRelation => "6.1"
  | .Translation | .translation => "6.2.2"
  | .translatableAs => "6.2.3"
  | .TranslationSet | .trans => "6.2.4"
  | .Lexicon | .entry | .language | .lexicalEntries | .linguisticCatalog => "7.1"
  | .LexicalizationSet | .referenceDataset | .lexiconDataset | .lexicalizationModel
  | .references | .lexicalizations | .avgNumOfLexicalizations | .percentage => "7.2"
  | .partition | .resourceType => "7.3"
  | .LexicalLinkset | .conceptualDataset | .concepts | .links | .avgNumOfLinks => "7.4"
  | .ConceptualizationSet | .conceptualizations | .avgAmbiguity | .avgSynonymy => "7.5"

/-- All terms in document order. -/
def Term.all : List Term :=
  [.LexicalEntry, .Word, .MultiwordExpression, .Affix,
   .Form, .lexicalForm, .writtenRep, .phoneticRep, .representation, .canonicalForm, .otherForm,
   .morphologicalPattern, .denotes, .isDenotedBy,
   .LexicalSense, .sense, .isSenseOf, .reference, .isReferenceOf, .usage,
   .LexicalConcept, .evokes, .isEvokedBy, .lexicalizedSense, .isLexicalizedSenseOf,
   .concept, .isConceptOf, .ConceptSet,
   .SyntacticFrame, .synBehavior, .SyntacticArgument, .synArg,
   .OntoMap, .ontoMapping, .ontoCorrespondence, .isA, .subjOfProp, .objOfProp, .marker,
   .submap, .optional, .condition, .propertyDomain, .propertyRange,
   .subterm, .Component, .constituent, .correspondsTo,
   .lexicalRel, .senseRel, .LexicoSemanticRelation, .relates, .source, .target,
   .LexicalRelation, .category, .SenseRelation, .TerminologicalRelation,
   .conceptRel, .ConceptualRelation,
   .Translation, .translation, .translatableAs, .TranslationSet, .trans,
   .Lexicon, .entry, .language, .lexicalEntries, .linguisticCatalog,
   .LexicalizationSet, .referenceDataset, .lexiconDataset, .lexicalizationModel, .references,
   .lexicalizations, .avgNumOfLexicalizations, .percentage,
   .partition, .resourceType,
   .LexicalLinkset, .conceptualDataset, .concepts, .links, .avgNumOfLinks,
   .ConceptualizationSet, .conceptualizations, .avgAmbiguity, .avgSynonymy]

theorem Term.mem_all (t : Term) : t ∈ Term.all := by cases t <;> decide

/-- 89 terms: 83 with a definition block and 6 inverse properties without one. -/
theorem Term.all_length : Term.all.length = 89 := by decide

theorem Term.blocks_count : (Term.all.filter Term.hasBlock).length = 83 := by decide

/-- All URIs are distinct. -/
theorem Term.uris_nodup : (Term.all.map Term.uri).Nodup := by decide +kernel

/-- Per-module counts of terms (ontolex 28, synsem 16, decomp 4, vartrans 17, lime 24). -/
theorem Term.module_counts :
    (Term.all.filter (·.module == .ontolex)).length = 28 ∧
    (Term.all.filter (·.module == .synsem)).length = 16 ∧
    (Term.all.filter (·.module == .decomp)).length = 4 ∧
    (Term.all.filter (·.module == .vartrans)).length = 17 ∧
    (Term.all.filter (·.module == .lime)).length = 24 := by decide

/-- Per-kind counts (23 classes, 50 object properties, 16 datatype properties). -/
theorem Term.kind_counts :
    (Term.all.filter (·.kind == .cls)).length = 23 ∧
    (Term.all.filter (·.kind == .objProp)).length = 50 ∧
    (Term.all.filter (·.kind == .dataProp)).length = 16 := by decide

/-! ## Vocabulary of other models referred to by the axioms -/

/-- The external terms that occur in the axioms of the definition blocks ("SubClassOf:",
    "Domain:", "Range:", "SubPropertyOf:") and in the RDF/OWL machinery used by the examples. -/
inductive Ext where
  | rdfType | rdfsResource | rdfsLiteral | rdfsClass | rdfsLabel | rdfsSubPropertyOf
  | rdfLangString | rdfValue | rdfProperty | rdfsRange
  | owlThing | owlRestriction | owlOnProperty | owlHasValue | owlClass | owlOntology
  | semioticsExpression | semioticsMeaning | semioticsDenotes
  | skosConcept | skosConceptScheme | skosInScheme | skosDefinition
  | voidDataset | voidLinkset | voidSubset | voidVocabulary | voidTriples | voidEntities
  | voafVocabulary | voafClassNumber | voafPropertyNumber
  | xsdBoolean | xsdInteger | xsdDecimal | xsdLanguage
  | dctLanguage | dctSubject | dctDescription | dctCreator | dcSource
  /-- `rdf:_n`, the container membership properties used for component order (Section 5.2). -/
  | rdfN (n : Nat)
  deriving DecidableEq, Repr

/-! ## RDF terms and graphs (Section 2.3: "we require that instances of the model adhere to
    the RDF 1.1 specification") -/

/-- RDF terms as used by the examples.  `t` is a lemon term, `e` an external term listed in
    `Ext`; `n k` is an IRI of the examples (the default `:` namespace, DBpedia resources,
    LexInfo terms and so on), identified by a numeric code fixed in each example file
    (modelling note: numeric codes keep kernel equality tests cheap); `b k` a blank node.
    Literals: `lang lex tag` (rdf:langString, Section 2.3), `str lex` (simple literal),
    `int k` (xsd:integer, non-negative values only occur), `dec m k` (xsd:decimal m / 10^k),
    `bool v` (xsd:boolean). -/
inductive Node where
  | t (x : Term)
  | e (x : Ext)
  | n (k : Nat)
  | b (k : Nat)
  | lang (lex : String) (tag : String)
  | str (lex : String)
  | int (k : Nat)
  | dec (m : Nat) (k : Nat)
  | bool (v : Bool)
  deriving DecidableEq, Repr

instance : Coe Term Node := ⟨Node.t⟩

/-- An RDF triple. -/
structure Triple where
  s : Node
  p : Node
  o : Node
  deriving DecidableEq, Repr

/-- A finite RDF graph. -/
abbrev Graph := List Triple

/-- `rdf:type` as a node. -/
abbrev rdfType : Node := .e .rdfType

/-- Triple constructor. -/
def tr (s p o : Node) : Triple := ⟨s, p, o⟩

/-- `s a c`. -/
def ty (s c : Node) : Triple := ⟨s, rdfType, c⟩

/-- Is the node a literal? -/
def Node.isLit : Node → Bool
  | .lang .. | .str _ | .int _ | .dec .. | .bool _ => true
  | _ => false

/-! ## Section 2.3 language tags -/

/-- Section 2.3: "we require that language tags adhere to Best Common Practice 47, where tags
    are made up of a language code (based on ISO 639 codes part 1, 2, 3 or 5), optionally
    followed by a hyphen and a ISO 3166-1 country code. Language tags may also contain further
    subtags expressing e.g. the region, script or further variants."
    The full BCP 47 grammar and the ISO 639 / ISO 3166-1 code lists are delegated: they are a
    parameter of this structure. -/
structure LangTagSpec where
  /-- BCP 47 well-formedness (RFC 5646). -/
  bcp47 : String → Prop
  /-- Membership in ISO 639 parts 1, 2, 3 or 5. -/
  iso639 : String → Prop
  /-- Membership in ISO 3166-1 (alpha-2). -/
  iso3166 : String → Prop

/-- Split a character list at hyphens (structural recursion; kernel-reducible). -/
def splitHyphen : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitHyphen cs with
    | [] => [[c]]
    | w :: ws => if c = '-' then [] :: w :: ws else (c :: w) :: ws

/-- The subtags of a tag. -/
def subtags (s : String) : List (List Char) := splitHyphen s.toList

/-- ASCII letter test. -/
def isAsciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- The shape described in Section 2.3: a language code of 2 or 3 letters, optionally a
    2-letter country code, then any further subtags (shape only; the code lists are the
    parameters of `LangTagSpec`). -/
def tagShapeOk (s : String) : Bool :=
  match subtags s with
  | [] => false
  | l :: rest =>
    (l.length == 2 || l.length == 3) && l.all isAsciiAlpha &&
    rest.all (fun st => st.length ≥ 1 && st.all fun c => isAsciiAlpha c || c.isDigit)

/-- Section 2.3 requirement on a tag: BCP 47, with an ISO 639 primary subtag and, when the
    second subtag has two letters, an ISO 3166-1 code. -/
def LangTagSpec.conforms (P : LangTagSpec) (s : String) : Prop :=
  P.bcp47 s ∧ tagShapeOk s = true ∧ P.iso639 (String.ofList ((subtags s).headD [])) ∧
  (∀ c, (subtags s)[1]? = some c → c.length = 2 → P.iso3166 (String.ofList c))

/-- Primary language subtag (used for the "consistent with the language tags" check of 7.1). -/
def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Primary language subtag, ASCII-lower-cased (tags compare case-insensitively, BCP 47). -/
def primaryTag (s : String) : List Char := ((subtags s).headD []).map lowerAscii

/-- The tags used in the examples of Sections 3.2 and 7 have the shape of Section 2.3. -/
theorem example_tags_shape :
    ["en", "en-GB", "en-US", "en-US-fonipa", "en-GB-fonipa", "la", "de", "es", "it", "ja",
     "sv"].all tagShapeOk = true := by decide +kernel

theorem primaryTag_examples :
    primaryTag "en-US-fonipa" = primaryTag "en" ∧ primaryTag "EN-gb" = primaryTag "en" ∧
    primaryTag "de" ≠ primaryTag "en" := by decide +kernel

end Owl2Verify.SemWeb.Full.Ontolex
