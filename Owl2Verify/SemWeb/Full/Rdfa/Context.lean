/-
RDFa Core 1.1 - Third Edition, part 3: RDFa Initial Contexts (section 9), the XML+RDFa host
language of section 4.3, and the RDFa Vocabulary (appendix B) as data with its integrity
conditions.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Sequence

namespace Owl2Verify.SemWeb.Full.Rdfa

/-! ## Initial contexts (section 9) -/

def rdfaPrefix : IRI := (cs% "http://www.w3.org/ns/rdfa#prefix")
def rdfaTerm : IRI := (cs% "http://www.w3.org/ns/rdfa#term")
def rdfaUri : IRI := (cs% "http://www.w3.org/ns/rdfa#uri")
def rdfaVocabulary : IRI := (cs% "http://www.w3.org/ns/rdfa#vocabulary")

/-- §9: "Such a context is a collection of terms, prefix mappings, and/or a default vocabulary
declaration." -/
structure InitialContextData where
  prefixes : List (Str × IRI)
  terms : List (Str × IRI)
  vocab : Option IRI
  deriving Repr, DecidableEq

/-- Objects of the triples with a given subject and predicate. -/
def objectsOf (g : Graph) (s : Resource) (p : IRI) : List Term :=
  g.filterMap (fun t => if t.s == s && t.p == .iri p then some t.o else none)

/-- The lexical form of a literal object ("object literal"); `none` for a resource. -/
def Term.literalValue : Term → Option Str
  | .lit (.plain s _) => some s
  | .lit (.typed s _) => some s
  | .res _ => none

/-- Distinct subjects of a graph, in order of first occurrence. -/
def subjectsOf (g : Graph) : List Resource :=
  g.foldl (fun acc t => if acc.contains t.s then acc else acc ++ [t.s]) []

/-- §9: "For every subject with a pair of predicates that have the values rdfa:prefix and
rdfa:uri, create a key-value mapping from the rdfa:prefix object literal (the key) to the
rdfa:uri object literal (the value). Add this mapping to the list of IRI mappings of the
initial evaluation context, after transforming the 'prefix' component to lower-case."
Conditions (§9 Note): "The object literal for the rdfa:uri predicate MUST be an absolute IRI",
"The object literal for the rdfa:prefix predicate must match the production for prefix", "If
one of the objects is not a literal, does not match its associated production, ... or if
there are additional rdfa:uri or rdfa:term predicates sharing the same subject, an RDFa
Processor MUST NOT create the associated mapping." -/
def extractPrefixes (h : Host) (g : Graph) : List (Str × IRI) :=
  (subjectsOf g).flatMap (fun s =>
    match objectsOf g s rdfaUri with
    | [u] =>
      match u.literalValue with
      | some uv =>
        if h.isAbsIRI uv && (objectsOf g s rdfaTerm).length ≤ 1 then
          (objectsOf g s rdfaPrefix).filterMap (fun p =>
            match p.literalValue with
            | some pv => if h.isNCName pv then some (h.lower pv, uv) else none
            | none => none)
        else []
      | none => []
    | _ => [])

/-- §9: "For every subject with a pair of predicates that have the values rdfa:term and
rdfa:uri, create a key-value mapping from the rdfa:term object literal (the key) to the
rdfa:uri object literal (the value). Add this mapping to the term mappings of the initial
evaluation context." Conditions: uri absolute, "The object literal for the rdfa:term predicate
MUST match the production for term", no additional rdfa:uri or rdfa:term on the subject. -/
def extractTerms (h : Host) (g : Graph) : List (Str × IRI) :=
  (subjectsOf g).flatMap (fun s =>
    match objectsOf g s rdfaUri, objectsOf g s rdfaTerm with
    | [u], [t] =>
      match u.literalValue, t.literalValue with
      | some uv, some tv => if h.isAbsIRI uv && h.isTerm tv then [(tv, uv)] else []
      | _, _ => []
    | _, _ => [])

/-- §9: "For an extracted triple that has a predicate of rdfa:vocabulary, define the default
vocabulary of the initial evaluation context to be the object literal of the rdfa:vocabulary
predicate." "The object literal for the rdfa:vocabulary predicate MUST be an absolute IRI";
"if there is more than one rdfa:vocabulary predicate ... MUST NOT create the associated
mapping." -/
def extractVocab (h : Host) (g : Graph) : Option IRI :=
  match g.filter (fun t => t.p == .iri rdfaVocabulary) with
  | [t] =>
    match t.o.literalValue with
    | some v => if h.isAbsIRI v then some v else none
    | none => none
  | _ => none

/-- §9: evaluation of an initial context document: from the triples extracted from it (parsing
the document is delegated: "Parse the content (according to the processing rules for that
document type) and extract the triples"). -/
def initialContextOf (h : Host) (g : Graph) : InitialContextData :=
  { prefixes := extractPrefixes h g, terms := extractTerms h g, vocab := extractVocab h g }

/-- Install an initial context in a host (§4.2 "The Host Language MAY specify an initial
context"). -/
def Host.withContext (h : Host) (ic : InitialContextData) : Host :=
  { h with initPrefixes := ic.prefixes, initTerms := ic.terms, initVocab := ic.vocab }

/-! ### The RDFa 1.1 initial context document

The triples carrying `rdfa:prefix`, `rdfa:term` and `rdfa:uri` of
http://www.w3.org/2011/rdfa-context/rdfa-1.1 as served on the day of translation (the live
document, last updated 2020-05-09; it is newer than the Recommendation). Each mapping is a
blank node `_:cN`; descriptive triples (`dcterms:description`, `rdfs:isDefinedBy`, types) are
omitted. -/

def ctxP (b p u : Str) : Graph :=
  [⟨.bnode (.named b), .iri rdfaPrefix, .lit (.plain p none)⟩, ⟨.bnode (.named b), .iri rdfaUri, .lit (.plain u none)⟩]
def ctxT (b t u : Str) : Graph :=
  [⟨.bnode (.named b), .iri rdfaTerm, .lit (.plain t none)⟩, ⟨.bnode (.named b), .iri rdfaUri, .lit (.plain u none)⟩]

/-- The RDFa 1.1 initial context triples (46 prefix mappings, 3 term mappings). -/
def rdfa11ContextGraph : Graph :=
  ctxP (cs% "c1") (cs% "as") (cs% "https://www.w3.org/ns/activitystreams#") ++
  ctxP (cs% "c2") (cs% "csvw") (cs% "http://www.w3.org/ns/csvw#") ++
  ctxP (cs% "c3") (cs% "dcat") (cs% "http://www.w3.org/ns/dcat#") ++
  ctxP (cs% "c4") (cs% "dqv") (cs% "http://www.w3.org/ns/dqv#") ++
  ctxP (cs% "c5") (cs% "duv") (cs% "https://www.w3.org/ns/duv#") ++
  ctxP (cs% "c6") (cs% "grddl") (cs% "http://www.w3.org/2003/g/data-view#") ++
  ctxP (cs% "c7") (cs% "jsonld") (cs% "http://www.w3.org/ns/json-ld#") ++
  ctxP (cs% "c8") (cs% "ldp") (cs% "http://www.w3.org/ns/ldp#") ++
  ctxP (cs% "c9") (cs% "ma") (cs% "http://www.w3.org/ns/ma-ont#") ++
  ctxP (cs% "c10") (cs% "oa") (cs% "http://www.w3.org/ns/oa#") ++
  ctxP (cs% "c11") (cs% "odrl") (cs% "http://www.w3.org/ns/odrl/2/") ++
  ctxP (cs% "c12") (cs% "org") (cs% "http://www.w3.org/ns/org#") ++
  ctxP (cs% "c13") (cs% "owl") (cs% "http://www.w3.org/2002/07/owl#") ++
  ctxP (cs% "c14") (cs% "prov") (cs% "http://www.w3.org/ns/prov#") ++
  ctxP (cs% "c15") (cs% "qb") (cs% "http://purl.org/linked-data/cube#") ++
  ctxP (cs% "c16") (cs% "rdf") (cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#") ++
  ctxP (cs% "c17") (cs% "rdfa") (cs% "http://www.w3.org/ns/rdfa#") ++
  ctxP (cs% "c18") (cs% "rdfs") (cs% "http://www.w3.org/2000/01/rdf-schema#") ++
  ctxP (cs% "c19") (cs% "rif") (cs% "http://www.w3.org/2007/rif#") ++
  ctxP (cs% "c20") (cs% "rr") (cs% "http://www.w3.org/ns/r2rml#") ++
  ctxP (cs% "c21") (cs% "sd") (cs% "http://www.w3.org/ns/sparql-service-description#") ++
  ctxP (cs% "c22") (cs% "skos") (cs% "http://www.w3.org/2004/02/skos/core#") ++
  ctxP (cs% "c23") (cs% "skosxl") (cs% "http://www.w3.org/2008/05/skos-xl#") ++
  ctxP (cs% "c24") (cs% "ssn") (cs% "http://www.w3.org/ns/ssn/") ++
  ctxP (cs% "c25") (cs% "sosa") (cs% "http://www.w3.org/ns/sosa/") ++
  ctxP (cs% "c26") (cs% "time") (cs% "http://www.w3.org/2006/time#") ++
  ctxP (cs% "c27") (cs% "void") (cs% "http://rdfs.org/ns/void#") ++
  ctxP (cs% "c28") (cs% "wdr") (cs% "http://www.w3.org/2007/05/powder#") ++
  ctxP (cs% "c29") (cs% "wdrs") (cs% "http://www.w3.org/2007/05/powder-s#") ++
  ctxP (cs% "c30") (cs% "xhv") (cs% "http://www.w3.org/1999/xhtml/vocab#") ++
  ctxP (cs% "c31") (cs% "xml") (cs% "http://www.w3.org/XML/1998/namespace") ++
  ctxP (cs% "c32") (cs% "xsd") (cs% "http://www.w3.org/2001/XMLSchema#") ++
  ctxP (cs% "c33") (cs% "cc") (cs% "http://creativecommons.org/ns#") ++
  ctxP (cs% "c34") (cs% "ctag") (cs% "http://commontag.org/ns#") ++
  ctxP (cs% "c35") (cs% "dc") (cs% "http://purl.org/dc/terms/") ++
  ctxP (cs% "c36") (cs% "dcterms") (cs% "http://purl.org/dc/terms/") ++
  ctxP (cs% "c37") (cs% "dc11") (cs% "http://purl.org/dc/elements/1.1/") ++
  ctxP (cs% "c38") (cs% "foaf") (cs% "http://xmlns.com/foaf/0.1/") ++
  ctxP (cs% "c39") (cs% "gr") (cs% "http://purl.org/goodrelations/v1#") ++
  ctxP (cs% "c40") (cs% "ical") (cs% "http://www.w3.org/2002/12/cal/icaltzd#") ++
  ctxP (cs% "c41") (cs% "og") (cs% "http://ogp.me/ns#") ++
  ctxP (cs% "c42") (cs% "rev") (cs% "http://purl.org/stuff/rev#") ++
  ctxP (cs% "c43") (cs% "sioc") (cs% "http://rdfs.org/sioc/ns#") ++
  ctxP (cs% "c44") (cs% "v") (cs% "http://rdf.data-vocabulary.org/#") ++
  ctxP (cs% "c45") (cs% "vcard") (cs% "http://www.w3.org/2006/vcard/ns#") ++
  ctxP (cs% "c46") (cs% "schema") (cs% "http://schema.org/") ++
  ctxT (cs% "c47") (cs% "describedby") (cs% "http://www.w3.org/2007/05/powder-s#describedby") ++
  ctxT (cs% "c48") (cs% "license") (cs% "http://www.w3.org/1999/xhtml/vocab#license") ++
  ctxT (cs% "c49") (cs% "role") (cs% "http://www.w3.org/1999/xhtml/vocab#role")


/-! ## XML+RDFa (section 4.3) -/

/-- §4.3 "When an RDFa Processor processes an XML+RDFa document, it does so via the following
initial context: There are default terms (e.g., describedby, license, and role), defined in
http://www.w3.org/2011/rdfa-context/rdfa-1.1. There are default prefix mappings (e.g., dc) ...
There is no default vocabulary IRI. The base can be set using the @xml:base attribute ... The
current language can be set using @xml:lang attribute." IRI resolution and XML literal
serialisation are parameters; `ic` is the initial context (by default the one above). -/
def xmlRdfaHost (resolve : IRI → Str → IRI) (xmlLiteral : Attrs → List Node → Str)
    (ic : InitialContextData) : Host :=
  { resolve := resolve, xmlLiteral := xmlLiteral
    initPrefixes := ic.prefixes, initTerms := ic.terms, initVocab := none
    updateBase := fun b as => match as.get? (cs% "xml:base") with
      | some v => resolve b v
      | none => b }

/-- XML 1.0 production [2] `Char`: "#x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] |
[#x10000-#x10FFFF]". -/
def xmlChar (c : Char) : Bool :=
  c.toNat == 0x9 || c.toNat == 0xA || c.toNat == 0xD || inRange c 0x20 0xD7FF ||
  inRange c 0xE000 0xFFFD || inRange c 0x10000 0x10FFFF

/-- XML 1.0 production [5] `Name ::= NameStartChar (NameChar)*`, with the host's character classes. -/
def Host.isXmlName (h : Host) : List Char → Bool
  | [] => false
  | c :: cs => h.nameStartChar c && cs.all h.nameChar

/-- §4.3 "The document MUST be well-formed as defined in [XML10-4e]", on a tree: the well-formedness
constraints that remain meaningful after parsing are checked (names match `Name`; "Unique Att
Spec": no attribute appears twice on an element; "No < in Attribute Values"; every character
matches `Char`). Returns descriptions of the violations; an empty list means well-formed. Syntax
that exists only in the serialisation (tag matching, entity declarations) cannot be violated by a
tree. Namespace well-formedness (Namespaces in XML) is a separate specification and not checked. -/
def noDupStr : List Str → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupStr xs

mutual
def xmlWfNode (h : Host) : Node → List Str
  | .text s => if s.all xmlChar then [] else [cs% "text contains a character outside the XML Char production"]
  | .element n as cs =>
    (if h.isXmlName n then [] else [(cs% "element name is not an XML Name: ") ++ n]) ++
    (as.filterMap (fun kv => if h.isXmlName kv.1 then none else some ((cs% "attribute name is not an XML Name: ") ++ kv.1))) ++
    (if noDupStr (as.map (·.1)) then [] else [cs% "duplicate attribute on element"]) ++
    (as.filterMap (fun kv => if kv.2.contains '<' then some ((cs% "'<' in the value of attribute ") ++ kv.1) else none)) ++
    xmlWfList h cs
def xmlWfList (h : Host) : List Node → List Str
  | [] => []
  | n :: ns => xmlWfNode h n ++ xmlWfList h ns
end

/-- The XML+RDFa host of §4.3 that also reports `rdfa:DocumentError` for a tree that is not
well-formed XML (§4.3 "MUST be well-formed"; §7.6 "A rdfa:DocumentError MUST be generated when the
document fails to be fully processed as a result of non-conformant Host Language markup"). -/
def xmlRdfaHostChecked (resolve : IRI → Str → IRI) (xmlLiteral : Attrs → List Node → Str)
    (ic : InitialContextData) : Host :=
  let h := xmlRdfaHost resolve xmlLiteral ic
  { h with documentErrors := xmlWfNode h }

/-! ## The RDFa Vocabulary (appendix B) -/

def rdfsClass : IRI := (cs% "http://www.w3.org/2000/01/rdf-schema#Class")
def rdfsSubClassOf : IRI := (cs% "http://www.w3.org/2000/01/rdf-schema#subClassOf")
def rdfsSubPropertyOf : IRI := (cs% "http://www.w3.org/2000/01/rdf-schema#subPropertyOf")
def rdfsDomain : IRI := (cs% "http://www.w3.org/2000/01/rdf-schema#domain")
def rdfProperty : IRI := (cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#Property")
def owlClass : IRI := (cs% "http://www.w3.org/2002/07/owl#Class")
def owlOntology : IRI := (cs% "http://www.w3.org/2002/07/owl#Ontology")
def owlDatatypeProperty : IRI := (cs% "http://www.w3.org/2002/07/owl#DatatypeProperty")
def owlObjectProperty : IRI := (cs% "http://www.w3.org/2002/07/owl#ObjectProperty")
def owlEquivalentClass : IRI := (cs% "http://www.w3.org/2002/07/owl#equivalentClass")
def owlEquivalentProperty : IRI := (cs% "http://www.w3.org/2002/07/owl#equivalentProperty")

/-- An `rdfa:` IRI. -/
def rdfa (local_ : Str) : Resource := .iri (rdfaNS ++ local_)

def vt (s p : Resource) (o : Resource) : Triple := ⟨s, p, .res o⟩
def vd (s : Resource) (d : Str) : Triple := ⟨s, .iri dcDescription, .lit (.plain d none)⟩

/-- Appendix B.1 "Term and Prefix Assignments" (Example 135), as intended: the Turtle as
printed has stray full stops after the `dc:description` of rdfa:PrefixMapping and
rdfa:TermMapping (see Observations); the `rdfs:subClassOf` triples are read as belonging to
those subjects. -/
def vocabB1 : Graph :=
  [ vt (.iri rdfaNS) (.iri rdfType) (.iri owlOntology),
    vt (rdfa (cs% "PrefixOrTermMapping")) (.iri rdfType) (.iri rdfsClass),
    vt (rdfa (cs% "PrefixOrTermMapping")) (.iri rdfType) (.iri owlClass),
    vd (rdfa (cs% "PrefixOrTermMapping")) (cs% "The top level class for prefix or term mappings."),
    vd (rdfa (cs% "PrefixMapping")) (cs% "The class for prefix mappings."),
    vt (rdfa (cs% "PrefixMapping")) (.iri rdfsSubClassOf) (rdfa (cs% "PrefixOrTermMapping")),
    vd (rdfa (cs% "TermMapping")) (cs% "The class for term mappings."),
    vt (rdfa (cs% "TermMapping")) (.iri rdfsSubClassOf) (rdfa (cs% "PrefixOrTermMapping")),
    vt (rdfa (cs% "prefix")) (.iri rdfType) (.iri rdfProperty),
    vt (rdfa (cs% "prefix")) (.iri rdfType) (.iri owlDatatypeProperty),
    vt (rdfa (cs% "prefix")) (.iri rdfsDomain) (rdfa (cs% "PrefixMapping")),
    vd (rdfa (cs% "prefix")) (cs% "Defines a prefix mapping for an IRI; the value is supposed to be a NMTOKEN."),
    vt (rdfa (cs% "term")) (.iri rdfType) (.iri rdfProperty),
    vt (rdfa (cs% "term")) (.iri rdfType) (.iri owlDatatypeProperty),
    vt (rdfa (cs% "term")) (.iri rdfsDomain) (rdfa (cs% "TermMapping")),
    vd (rdfa (cs% "term")) (cs% "Defines a term mapping for an IRI; the value is supposed to be a NMTOKEN."),
    vt (rdfa (cs% "uri")) (.iri rdfType) (.iri rdfProperty),
    vt (rdfa (cs% "uri")) (.iri rdfType) (.iri owlDatatypeProperty),
    vt (rdfa (cs% "uri")) (.iri rdfsDomain) (rdfa (cs% "PrefixOrTermMapping")),
    vd (rdfa (cs% "uri")) (cs% "Defines the IRI for either a prefix or a term mapping; the value is supposed to be an absolute IRI."),
    vt (rdfa (cs% "vocabulary")) (.iri rdfType) (.iri rdfProperty),
    vt (rdfa (cs% "vocabulary")) (.iri rdfType) (.iri owlDatatypeProperty),
    vd (rdfa (cs% "vocabulary")) (cs% "Defines an IRI to be used as a default vocabulary; the value is can be any string; for documentation purposes it is advised to use the string 'true' or 'True'.") ]

/-- Appendix B.2 "Processor Graph Reporting" (Example 137). The printed Turtle uses the
undeclared prefix `dcterms:` for some descriptions; it is read as `dc:` (both
http://purl.org/dc/terms/). -/
def vocabB2 : Graph :=
  [ vt (rdfa (cs% "PGClass")) (.iri rdfType) (.iri rdfsClass),
    vt (rdfa (cs% "PGClass")) (.iri rdfType) (.iri owlClass),
    vd (rdfa (cs% "PGClass")) (cs% "The top level class of the hierarchy."),
    vd (rdfa (cs% "Error")) (cs% "The class for all error conditions."),
    vt (rdfa (cs% "Error")) (.iri rdfsSubClassOf) (rdfa (cs% "PGClass")),
    vd (rdfa (cs% "Warning")) (cs% "The class for all warnings."),
    vt (rdfa (cs% "Warning")) (.iri rdfsSubClassOf) (rdfa (cs% "PGClass")),
    vd (rdfa (cs% "Info")) (cs% "The class for all informations."),
    vt (rdfa (cs% "Info")) (.iri rdfsSubClassOf) (rdfa (cs% "PGClass")),
    vd (rdfa (cs% "DocumentError")) (cs% "An error condition to be used when the document fails to be fully processed as a result of non-conformant host language markup."),
    vt (rdfa (cs% "DocumentError")) (.iri rdfsSubClassOf) (rdfa (cs% "Error")),
    vd (rdfa (cs% "VocabReferenceError")) (cs% "A warning to be used when the value of a @vocab attribute cannot be dereferenced, hence the vocabulary expansion cannot be completed."),
    vt (rdfa (cs% "VocabReferenceError")) (.iri rdfsSubClassOf) (rdfa (cs% "Warning")),
    vd (rdfa (cs% "UnresolvedTerm")) (cs% "A warning to be used when a Term fails to be resolved."),
    vt (rdfa (cs% "UnresolvedTerm")) (.iri rdfsSubClassOf) (rdfa (cs% "Warning")),
    vd (rdfa (cs% "UnresolvedCURIE")) (cs% "A warning to be used when a CURIE prefix fails to be resolved."),
    vt (rdfa (cs% "UnresolvedCURIE")) (.iri rdfsSubClassOf) (rdfa (cs% "Warning")),
    vt (rdfa (cs% "context")) (.iri rdfType) (.iri owlObjectProperty),
    vt (rdfa (cs% "context")) (.iri rdfType) (.iri rdfProperty),
    vd (rdfa (cs% "context")) (cs% "Provides extra context for the error, e.g., http response, an XPointer/XPath information, or simply the IRI that created the error."),
    vt (rdfa (cs% "context")) (.iri rdfsDomain) (rdfa (cs% "PGClass")) ]

/-- The class `rdfa:PrefixRedefinition` of the live RDFa vocabulary (https://www.w3.org/ns/rdfa),
used by HTML+RDFa §3.1: "a warning; to be used when a prefix, either from the initial context or
inherited from an ancestor node, is redefined in an element". It is not part of Appendix B of RDFa
Core. -/
def vocabPrefixRedefinition : Graph :=
  [ vt (rdfa (cs% "PrefixRedefinition")) (.iri rdfsSubClassOf) (rdfa (cs% "Warning")) ]

/-- Appendix B.3 "Term for vocabulary expansion" (Example 138). -/
def vocabB3 : Graph :=
  [ vt (rdfa (cs% "usesVocabulary")) (.iri rdfType) (.iri owlObjectProperty),
    vt (rdfa (cs% "usesVocabulary")) (.iri rdfType) (.iri rdfProperty),
    vd (rdfa (cs% "usesVocabulary")) (cs% "Provides a relationship between the host document and a vocabulary defined using the @vocab facility of RDFa1.1.") ]

/-- Appendix B: "The IRI of the vocabulary is http://www.w3.org/ns/rdfa#". -/
def rdfaVocabularyGraph : Graph := vocabB1 ++ vocabB2 ++ vocabB3

/-- Direct superclasses of a class in a vocabulary graph. -/
def superClasses (g : Graph) (c : Resource) : List Resource :=
  g.filterMap (fun t => if t.s == c && t.p == .iri rdfsSubClassOf then
    (match t.o with | .res r => some r | .lit _ => none) else none)

/-- `c` reaches `d` by `rdfs:subClassOf` within `fuel` steps. -/
def subClassReach (g : Graph) (d : Resource) : Nat → Resource → Bool
  | 0, c => c == d
  | n + 1, c => c == d || (superClasses g c).any (subClassReach g d n)

/-- Integrity condition (B.2 with §7.6.2 "The top level classes are rdfa:Error, rdfa:Warning,
and rdfa:Info"): every processor graph class of the model is a subclass of rdfa:PGClass. -/
def pgClassesUnderPGClass : Bool :=
  [PGClass.Error, .Warning, .Info, .DocumentError, .VocabReferenceError, .UnresolvedTerm,
   .UnresolvedCURIE].all (fun c => subClassReach rdfaVocabularyGraph (rdfa (cs% "PGClass")) 3 (.iri c.iri))

/-- Integrity condition (§7.6: the two mandatory warnings "when a CURIE prefix fails to be
resolved" and "when a Term fails to be resolved" are rdfa:Warning): -/
def mandatoryWarningsAreWarnings : Bool :=
  [PGClass.UnresolvedTerm, .UnresolvedCURIE].all
    (fun c => subClassReach rdfaVocabularyGraph (rdfa (cs% "Warning")) 2 (.iri c.iri))

/-- Integrity condition: every property of the vocabulary used by §9 (prefix, term, uri,
vocabulary) and §7.5 step 2 (usesVocabulary) is declared an `rdf:Property`. -/
def usedPropertiesDeclared : Bool :=
  [(cs% "prefix"), (cs% "term"), (cs% "uri"), (cs% "vocabulary"), (cs% "usesVocabulary"), (cs% "context")].all (fun p =>
    rdfaVocabularyGraph.contains (vt (rdfa p) (.iri rdfType) (.iri rdfProperty)))

end Owl2Verify.SemWeb.Full.Rdfa
