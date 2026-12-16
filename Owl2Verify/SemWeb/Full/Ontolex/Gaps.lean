import Owl2Verify.SemWeb.Full.Ontolex.ExamplesVartransLime

/-!
  Owl2Verify.SemWeb.Full.Ontolex.Gaps
  Statements of the text that the other files leave out: the recommended language IRIs of
  7.1, the recommended relation between `lime:lexicalizations` and the number of senses (7.2),
  the way a lexicalization is expressed in RDFS and SKOS(-XL) (7.2), and the LexInfo
  definitions and axioms printed in 8.1 and 8.4.  The IRIs of other vocabularies are numeric
  node codes as in the examples; the code lists of ISO 639 and the SKOS property nodes are
  arguments.
-/

namespace Owl2Verify.SemWeb.Full.Ontolex.Gaps

open Owl2Verify.SemWeb.Full.Ontolex
open Term

private abbrev T (x : Term) : Node := Node.t x

/-! ### 7.1 language IRIs -/

def lexvoPrefix : String := "http://www.lexvo.org/id/iso639-3/"
def locPrefix : String := "http://id.loc.gov/vocabulary/iso639-1/"

/-- 7.1: "Lexvo.org codes should be of the form http://www.lexvo.org/id/iso639-3/xxx where xxx
is the 3-Letter ISO 639-3 code" (`iso6393`: the code list of ISO 639-3, an argument). -/
def lexvoIri (iso6393 : String → Bool) (s : String) : Bool :=
  lexvoPrefix.toList.isPrefixOf s.toList &&
    iso6393 (String.ofList (s.toList.drop lexvoPrefix.length))

/-- 7.1: "Library of Congress codes should be of the form
http://id.loc.gov/vocabulary/iso639-1/xx where xx is the 2-Letter ISO 639-1 code". -/
def locIri (iso6391 : String → Bool) (s : String) : Bool :=
  locPrefix.toList.isPrefixOf s.toList &&
    iso6391 (String.ofList (s.toList.drop locPrefix.length))

/-- 7.1: "it is recommended to use the Dublin Core language property with reference to either
Lexvo.org or The Library of Congress Vocabulary": `x` has a dct:language value and every value
is such an IRI (`iri k` is the IRI with code `k`). -/
def DctLanguageRecommended (iri : Nat → String) (iso6393 iso6391 : String → Bool) (g : Graph)
    (x : Node) : Bool :=
  let ls := objs g (.e .dctLanguage) x
  !ls.isEmpty && ls.all fun
    | .n k => lexvoIri iso6393 (iri k) || locIri iso6391 (iri k)
    | _ => false

/-- The IRIs of the example of 7.2 (nodes 324, 325), as printed ("http://lexvo.org/..." without
"www") and as the recommendation writes them. -/
def iriPrinted (k : Nat) : String :=
  if k = 324 then "http://id.loc.gov/vocabulary/iso639-1/ja"
  else if k = 325 then "http://lexvo.org/id/iso639-3/jpn" else ""

def iriRecommended (k : Nat) : String :=
  if k = 325 then "http://www.lexvo.org/id/iso639-3/jpn" else iriPrinted k

theorem exLexSet_language_iris :
    DctLanguageRecommended iriPrinted (· == "jpn") (· == "ja") ExamplesVartransLime.exLexSet
      (.n 320) = false ∧
    DctLanguageRecommended iriRecommended (· == "jpn") (· == "ja") ExamplesVartransLime.exLexSet
      (.n 320) = true := by
  decide +kernel

/-! ### 7.2 lexicalizations -/

/-- The senses of the entries of a lexicon. -/
def sensesOfLexicon (g : Graph) (lex : Node) : List Node :=
  dedup ((objs g (T entry) lex).flatMap fun e => objs g (T sense) e)

/-- 7.2: "This number [lime:lexicalizations] should in most cases be the same as the total
number of lexical senses defined in the lexicon." -/
def LexicalizationsAsSenses (g : Graph) (ls lex : Node) : Bool :=
  objs g (T lexicalizations) ls == [.int (sensesOfLexicon g lex).length]

/-- Pairs (resource, lexical entity) of a lexicalization expressed by the label properties
`props` ("In RDFS, a lexicalization is expressed via the property rdfs:label.  In SKOS(-XL), a
lexicalization is expressed via the skos(-xl):{pref,alt,hidden}Label properties"). -/
def labelLexicalizations (props : List Node) (g : Graph) : List (Node × Node) :=
  dedup (g.filterMap fun t => if props.contains t.p then some (t.s, t.o) else none)

def rdfsLexicalizations (g : Graph) : List (Node × Node) :=
  labelLexicalizations [.e .rdfsLabel] g

/-- `labels`: the three SKOS properties prefLabel, altLabel, hiddenLabel (SKOS), or the three
SKOS-XL ones (SKOS-XL), given as nodes. -/
def skosLexicalizations (labels : List Node) (g : Graph) : List (Node × Node) :=
  labelLexicalizations labels g

def exLex : Graph :=
  [ty (.n 1) (T Lexicon), tr (.n 1) (T entry) (.n 2), tr (.n 1) (T entry) (.n 3),
   tr (.n 2) (T sense) (.n 4), tr (.n 3) (T sense) (.n 5), tr (.n 3) (T sense) (.n 6),
   tr (.n 7) (T lexicalizations) (.int 3),
   tr (.n 10) (.e .rdfsLabel) (.lang "cat" "en"), tr (.n 11) (.n 20) (.lang "dog" "en")]

theorem lexicalizations_examples :
    (sensesOfLexicon exLex (.n 1)).length = 3 ∧ LexicalizationsAsSenses exLex (.n 7) (.n 1) = true ∧
    LexicalizationsAsSenses (tr (.n 7) (T lexicalizations) (.int 2) :: exLex.tail) (.n 7) (.n 1) = false ∧
    rdfsLexicalizations exLex = [(.n 10, .lang "cat" "en")] ∧
    skosLexicalizations [.n 20, .n 21, .n 22] exLex = [(.n 11, .lang "dog" "en")] := by
  decide +kernel

/-! ### 8.1, 8.4 LexInfo -/

/-- Node codes of the LexInfo terms and the external properties used by the definitions in 8.1. -/
def lexinfoPartOfSpeech : Node := .n 9001
def lexinfoPartOfSpeechClass : Node := .n 9002
def lexinfoMorphosyntacticProperty : Node := .n 9003
def lexinfoNounIndividual : Node := .n 9004      -- lexinfo:noun
def lexinfoNounPOS : Node := .n 9005
def lexinfoNoun : Node := .n 9006
def rdfsComment : Node := .n 9007
def dcrDatcat : Node := .n 9008
def isocat1345 : Node := .n 9009
def isocat396 : Node := .n 9010
def isocat1333 : Node := .n 9011

/-- 8.1: the definitions of `lexinfo:partOfSpeech` and of the part of speech "noun" as printed. -/
def lexinfoDefinitions : Graph :=
  [tr lexinfoPartOfSpeech (.e .rdfsLabel) (.lang "part of speech" "en"),
   tr lexinfoPartOfSpeech rdfsComment
     (.lang "A category assigned to a word based on its grammatical and semantic properties." "en"),
   tr lexinfoPartOfSpeech dcrDatcat isocat1345, tr lexinfoPartOfSpeech dcrDatcat isocat396,
   tr lexinfoPartOfSpeech (.e .rdfsRange) lexinfoPartOfSpeechClass,
   tr lexinfoPartOfSpeech (.e .rdfsSubPropertyOf) lexinfoMorphosyntacticProperty,
   ty lexinfoNounIndividual lexinfoPartOfSpeechClass, ty lexinfoNounIndividual lexinfoNounPOS,
   tr lexinfoNounIndividual (.e .rdfsLabel) (.lang "noun" "en"),
   tr lexinfoNounIndividual rdfsComment
     (.lang "Part of speech used to express the name of a person, place, action or thing." "en"),
   tr lexinfoNounIndividual dcrDatcat isocat1333]

/-- 8.1: "The following morpho-syntactic properties are defined in the lexinfo ontology". -/
def morphosyntacticProperties : List String :=
  ["Animacy", "Aspect", "Case", "Cliticness", "Definiteness", "Degree", "Finiteness", "Gender",
   "Modification Type", "Mood", "Negative", "Number", "Part of speech", "Person", "Tense", "Voice"]

theorem morphosyntacticProperties_count : morphosyntacticProperties.length = 16 := by decide

/-- 8.1: "Noun ≡ ∃ partOfSpeech.NounPOS". -/
def axNoun : Ax := .equivClass lexinfoNoun (.minQ 1 lexinfoPartOfSpeech (.named lexinfoNounPOS))

/-- 8.1: "It is recommended to use both the rdf:type statement as well as the
lexinfo:partOfSpeech": `x` has the type `cls` iff it has the part of speech `pos`, both stated. -/
def TypeAndPartOfSpeech (g : Graph) (cls pos x : Node) : Bool :=
  g.contains (ty x cls) && g.contains (tr x lexinfoPartOfSpeech pos)

theorem geneesmiddel_both :
    TypeAndPartOfSpeech [ty (.n 1) lexinfoNoun, tr (.n 1) lexinfoPartOfSpeech lexinfoNounIndividual]
      lexinfoNoun lexinfoNounIndividual (.n 1) = true ∧
    TypeAndPartOfSpeech [tr (.n 1) lexinfoPartOfSpeech lexinfoNounIndividual]
      lexinfoNoun lexinfoNounIndividual (.n 1) = false := by
  decide +kernel

/-- 8.4: "TransitiveFrame ≡ VerbFrame ⊓ (=1 subject ⊓ =1 directObject)", with the four LexInfo
terms as arguments. -/
def TransitiveFrameAxiom (I : Interp) (transitiveFrame verbFrame subject directObject : Node) :
    Prop :=
  ∀ x, I.inst transitiveFrame x ↔
    (I.inst verbFrame x ∧ (CE.exactQ 1 subject .top).sem I x ∧
      (CE.exactQ 1 directObject .top).sem I x)

/-- The closed-world reading of the right-hand side of 8.4 at a node of a graph. -/
def transitiveFrameCheck (g : Graph) (verbFrame subject directObject x : Node) : Bool :=
  g.contains (ty x verbFrame) && ceCheck g (.exactQ 1 subject .top) x &&
    ceCheck g (.exactQ 1 directObject .top) x

theorem transitiveFrameCheck_example :
    transitiveFrameCheck [ty (.n 1) (.n 50), tr (.n 1) (.n 51) (.n 2), tr (.n 1) (.n 52) (.n 3)]
      (.n 50) (.n 51) (.n 52) (.n 1) = true ∧
    transitiveFrameCheck [ty (.n 1) (.n 50), tr (.n 1) (.n 51) (.n 2)]
      (.n 50) (.n 51) (.n 52) (.n 1) = false := by
  decide +kernel

/-! ### 10.1 SKOS concepts and entries -/

/-- 10.1: "We recommend to use the property evokes and its inverse isEvokedBy to relate a
skos:Concept to a lexical entry": every triple between a skos:Concept and a lexical entry
uses `isEvokedBy` (concept to entry) or `evokes` (entry to concept). -/
def LinksByEvokes (g : Graph) : Bool :=
  g.all fun t =>
    (!(g.contains (ty t.s (.e .skosConcept)) && g.contains (ty t.o (T LexicalEntry))) ||
        t.p == T isEvokedBy) &&
    (!(g.contains (ty t.s (T LexicalEntry)) && g.contains (ty t.o (.e .skosConcept))) ||
        t.p == T evokes || t.p == rdfType)

/-- The printed example links the concept to the entry by `lexicalizedSense` as well, so it does
not follow the recommendation it illustrates; without that triple it does (Observation 16). -/
theorem exFinancial_recommendation :
    LinksByEvokes ExamplesVartransLime.exFinancial = false ∧
    LinksByEvokes (ExamplesVartransLime.exFinancial.filter (·.p != T lexicalizedSense)) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Ontolex.Gaps
