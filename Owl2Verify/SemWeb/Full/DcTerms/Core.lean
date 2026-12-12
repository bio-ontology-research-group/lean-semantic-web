import Owl2Verify.SemWeb.Full.DcTerms.Iris

/-!
  Owl2Verify.SemWeb.Full.DcTerms.Core
  Shared machinery for the translation of "DCMI Metadata Terms" (DCMI Recommendation,
  2020-01-20), its four RDF schemas, the parts of the "DCMI Abstract Model" (DCMI
  Recommendation, 2007-06-04) that the terms document relies on, and (secondary) the
  "FOAF Vocabulary Specification 0.99" (Namespace Document, 14 January 2014) with its RDF/OWL
  file.  Core Lean 4 only.

  Contents
  1. IRIs as prefixed names, the prefix table and `expand`.
  2. RDF terms, triples and graphs (the schema files are lists of triples).
  3. The term record of the HTML document ("minimal" and "additional" attributes, Section 1).
  4. Small list and string utilities (membership, set comparison, whitespace and Markdown-link
     normalisation, substring test) used by the slot-by-slot comparisons.

  Modelling notes (whole translation)
  * IRIs are numbered constants (`Iris`, namespace `V`); `iriName` gives the IRI string.
    Where an IRI starts with one of the namespaces of `prefixes` and the rest contains no `/`,
    `#` or `?`, its string is a prefixed name ("dcterms:title"); all other IRIs (the
    `rdfs:seeAlso` URLs, the namespace IRIs themselves) are kept in full.  `expand` maps a
    prefixed name back; the URI field of every HTML record is kept as printed and checked
    against the numbering (`DcTerms.Compare.html_uris_expand`).
  * Literals carry lexical form, language tag ("" if none) and datatype ("" for a plain or
    language-tagged literal, RDF 1.0 terminology as in the Abstract Model).
  * Blank nodes do not occur in the four DCMI schemas or in the FOAF file; example data graphs
    use subject strings beginning with "_:" for blank nodes.
  * The HTML pages were converted to data by a script that reads the table cells of the saved
    pages; HTML rendering collapses runs of white space, so the HTML strings have single
    spaces.  Turtle and RDF/XML were converted by a second script (a small Turtle reader and an
    RDF/XML reader for the subset used).  Both scripts are under the scratch directory.
-/

namespace Owl2Verify.SemWeb.Full.DcTerms

/-! ## 1. IRIs and prefixes -/

/-- The prefix table.  The first four entries are the four DCMI namespaces of Section 1
    ("The four DCMI namespaces are: ..."); the others are the namespaces used by the schemas
    and the FOAF file. -/
def prefixes : List (String × String) :=
  [("dc", "http://purl.org/dc/elements/1.1/"),
   ("dcterms", "http://purl.org/dc/terms/"),
   ("dcmitype", "http://purl.org/dc/dcmitype/"),
   ("dcam", "http://purl.org/dc/dcam/"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("owl", "http://www.w3.org/2002/07/owl#"),
   ("skos", "http://www.w3.org/2004/02/skos/core#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("foaf", "http://xmlns.com/foaf/0.1/"),
   ("vs", "http://www.w3.org/2003/06/sw-vocab-status/ns#"),
   ("wot", "http://xmlns.com/wot/0.1/"),
   ("schema", "http://schema.org/"),
   ("geo", "http://www.w3.org/2003/01/geo/wgs84_pos#"),
   ("contact", "http://www.w3.org/2000/10/swap/pim/contact#")]

/-- Look a prefix up. -/
def lookupPrefix (p : String) : Option String :=
  (prefixes.find? (fun e => e.1 == p)).map (·.2)

/-- Split a character list at its first ':' (none if there is no ':'). -/
def splitColon : List Char → Option (List Char × List Char)
  | [] => none
  | ':' :: cs => some ([], cs)
  | c :: cs => (splitColon cs).map fun (p, r) => (c :: p, r)

/-- Expand a prefixed name; strings with no known prefix are returned unchanged. -/
def expand (i : String) : String :=
  match splitColon i.toList with
  | some (p, rest) =>
      match lookupPrefix (String.ofList p) with
      | some ns => ns ++ String.ofList rest
      | none => i
  | none => i

/-- The namespace part (prefix) of a prefixed name. -/
def prefixOf (i : String) : String :=
  match splitColon i.toList with
  | some (p, _) => String.ofList p
  | none => ""

/-- The local part of a prefixed name. -/
def localOf (i : String) : String :=
  match splitColon i.toList with
  | some (_, r) => String.ofList r
  | none => i

example : expand "dcterms:abstract" = "http://purl.org/dc/terms/abstract" ∧
    expand "https://x.org/y" = "https://x.org/y" ∧ prefixOf "dc:title" = "dc" := by
  decide +kernel

/-! ## 2. RDF terms, triples, graphs -/

/-- The datatype slot of a literal without datatype (plain or language-tagged); a number that
    no IRI has. -/
def noDt : Iri := 999999

theorem noDt_fresh : iriTable.length ≤ noDt := by decide +kernel

/-- Objects of triples: IRIs or literals (lexical form, language tag, datatype IRI). -/
inductive Obj where
  | iri (i : Iri)
  | lit (lex : String) (lang : String) (dt : Iri)
  deriving DecidableEq, Repr, Inhabited

/-- A triple.  Subjects and predicates are IRIs (blank nodes of examples are numbers above
    `noDt`). -/
structure Triple where
  s : Iri
  p : Iri
  o : Obj
  deriving DecidableEq, Repr, Inhabited

/-- A graph: a finite list of triples. -/
abbrev Graph := List Triple

/-- `rdf:type`. -/
def rdfType : Iri := V.rdf_type

namespace Graph
/-- Objects of `s p _`. -/
def objs (g : Graph) (s p : Iri) : List Obj :=
  g.filterMap fun t => if t.s == s && t.p == p then some t.o else none
/-- IRI objects of `s p _`. -/
def iriObjs (g : Graph) (s p : Iri) : List Iri :=
  (g.objs s p).filterMap fun o => match o with | .iri i => some i | _ => none
/-- Lexical forms of literal objects of `s p _`. -/
def litObjs (g : Graph) (s p : Iri) : List String :=
  (g.objs s p).filterMap fun o => match o with | .lit l _ _ => some l | _ => none
/-- Subjects of the graph, without repetition. -/
def subjects (g : Graph) : List Iri :=
  g.foldl (fun acc t => if acc.contains t.s then acc else acc ++ [t.s]) []
/-- Triples with predicate `p`. -/
def withPred (g : Graph) (p : Iri) : Graph := g.filter (·.p == p)
/-- Subjects `s` with `s rdf:type c`. -/
def instancesOf (g : Graph) (c : Iri) : List Iri :=
  (g.filter fun t => t.p == rdfType && t.o == .iri c).map (·.s)
end Graph

/-! ## 3. The term record of the HTML document (Section 1) -/

/-- Section 1, "Type of Term": "The type of term: property, class, datatype, or vocabulary
    encoding scheme." -/
inductive TermType where
  | property
  | cls
  | datatype
  | ves
  deriving DecidableEq, Repr

/-- The RDF class that each type of term corresponds to in the schemas (`rdf:type` object);
    the Abstract Model, Table 1, gives property = `rdf:Property`, class = `rdfs:Class`,
    syntax encoding scheme = `rdfs:Datatype`; vocabulary encoding scheme =
    `dcam:VocabularyEncodingScheme` is the class of that name in the /dcam/ namespace. -/
def TermType.rdfClass : TermType → Iri
  | .property => V.rdf_Property
  | .cls => V.rdfs_Class
  | .datatype => V.rdfs_Datatype
  | .ves => V.dcam_VocabularyEncodingScheme

/-- One term of the document, with the minimal attributes (Name, Label, URI, Definition, Type
    of Term) and the additional attributes (Comment, See, Subproperty Of, Subclass Of, Domain,
    Domain Includes, Range, Range Includes, Member Of, Instance Of, Equivalent Property) of
    Section 1, and the "Note" row that the /elements/1.1/ terms carry.  "Superclass Of" is
    defined in Section 1 but used by no term; it is kept as a field for completeness.
    `sec` is the section (2-8) in which the term is specified.  `uri` is the URI exactly as
    printed and `iri` its number; all IRI-valued attributes (including See) are numbers. -/
structure TermRecord where
  sec : Nat
  name : String
  iri : Iri
  uri : String
  label : String
  definition : String
  typeOfTerm : TermType
  comment : Option String := none
  see : List Iri := []
  subPropertyOf : List Iri := []
  superClassOf : List Iri := []
  subClassOf : List Iri := []
  hasDomain : List Iri := []
  domainIncludes : List Iri := []
  hasRange : List Iri := []
  rangeIncludes : List Iri := []
  memberOf : List Iri := []
  instanceOf : List Iri := []
  equivalentProperty : List Iri := []
  note : Option String := none
  deriving Repr

/-! ## 4. Utilities -/

/-- Set inclusion of lists. -/
def subsetL {α : Type} [BEq α] (a b : List α) : Bool := a.all fun x => b.contains x
/-- Set equality of lists. -/
def sameSet {α : Type} [BEq α] (a b : List α) : Bool := subsetL a b && subsetL b a
/-- Distinct elements, first occurrence kept. -/
def dedup {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-! Text is processed as UTF-8 bytes (`bytes`): the kernel evaluates byte lists of string
    literals cheaply, while `String.toList` is too costly for `decide` on long texts.  All the
    patterns below are ASCII, so byte-level and character-level processing agree. -/

/-- The UTF-8 bytes of a string. -/
def bytes (s : String) : List UInt8 := s.toByteArray.data.toList

/-- Is `p` a prefix of `l`? -/
def isPrefixB : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixB as bs

/-- Split a text into sentences: a sentence ends with "." followed by a space (the "." is kept,
    the spaces after it are dropped: `skip` is true while dropping them); `cur` is the reversed
    current sentence. -/
def sentencesAux : List UInt8 → List UInt8 → Bool → List (List UInt8)
  | [], cur, _ => if cur.isEmpty then [] else [cur.reverse]
  | 32 :: rest, cur, true => sentencesAux rest cur true
  | 46 :: 32 :: rest, cur, _ => (46 :: cur).reverse :: sentencesAux rest [] true
  | c :: rest, cur, _ => sentencesAux rest (c :: cur) false

/-- The sentences of a text. -/
def sentences (s : String) : List (List UInt8) := sentencesAux (bytes s) [] true

/-- Does the text contain the sentence `sent` (exactly, as one of its sentences)? -/
def hasSentence (s sent : String) : Bool := (sentences s).contains (bytes sent)

/-- Does one of the sentences of the text begin with `pre`? -/
def hasSentencePrefix (s pre : String) : Bool := (sentences s).any (isPrefixB (bytes pre))

/-- Collapse every run of white space (space, newline, tab) to one space. -/
def collapseWsB : List UInt8 → Bool → List UInt8
  | [], _ => []
  | c :: cs, prevSpace =>
      if c == 32 || c == 10 || c == 9 then
        (if prevSpace then collapseWsB cs true else 32 :: collapseWsB cs true)
      else c :: collapseWsB cs false

/-- Markdown link removal, part 1: the target "(url)" after "]" is dropped (`inTarget` is
    true while inside a target).  The schema files carry comments with Markdown links
    ("[[TGN](url)]", "[second property](url)") where the HTML page shows hyperlinked text
    ("[TGN]", "second property"). -/
def stripMdB : List UInt8 → Bool → List UInt8
  | [], _ => []
  | 41 :: cs, true => stripMdB cs false
  | _ :: cs, true => stripMdB cs true
  | 93 :: 40 :: cs, false => 93 :: stripMdB cs true
  | c :: cs, false => c :: stripMdB cs false

/-- Markdown link removal, part 2: square brackets are dropped (on both sides of the
    comparison, so "[TGN]" and "[[TGN](url)]" agree). -/
def dropBracketsB (l : List UInt8) : List UInt8 := l.filter fun c => c != 91 && c != 93

/-- Drop leading and trailing spaces. -/
def trimB (l : List UInt8) : List UInt8 :=
  ((l.dropWhile (· == 32)).reverse.dropWhile (· == 32)).reverse

/-- The normalisation used to compare text slots of the HTML page with the schema files:
    Markdown links removed, white space collapsed. -/
def normText (s : String) : List UInt8 :=
  trimB (collapseWsB (dropBracketsB (stripMdB (bytes s) false)) false)

example : normText "see [[TGN](https://x.org/tgn)].  Next" = normText "see [TGN]. Next" ∧
    normText "A [second property](/x/#y) with" = normText "A second property with" := by
  decide +kernel

example : hasSentence "One. This property is intended.  Two." "This property is intended." ∧
    hasSentencePrefix "A. If this is it. B." "If this" := by decide +kernel

end Owl2Verify.SemWeb.Full.DcTerms
