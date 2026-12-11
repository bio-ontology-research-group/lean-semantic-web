import Owl2Verify.SemWeb.Full.RdfSchema.Vocab

/-!
  Owl2Verify.SemWeb.Full.RdfSchema.Docs

  The two published namespace documents, transcribed triple by triple from the Turtle served
  at http://www.w3.org/2000/01/rdf-schema and http://www.w3.org/1999/02/22-rdf-syntax-ns
  (content negotiation, fetched 11 Dec 2026; saved as `rdfs.ttl`, `rdf.ttl`).
  A Turtle block `s p1 o1 ; p2 o2 .` is `blk s [(p1,o1),(p2,o2)]`; `a` is `rdf:type`.
  The transcription was checked against the saved files by an external script
  (`Tp.show` below prints the expanded triples; see the coverage file).
-/

namespace Owl2Verify.SemWeb.Full.RdfSchema

/-- `s p1 o1 ; p2 o2 ; ... .` -/
def blk (s : N) (po : List (N × N)) : List Tp := po.map fun x => tp s x.1 x.2

/-- Namespace IRIs as nodes. -/
def rdfsDocIri : N := .ext rdfsNS
def rdfDocIri : N := .ext rdfNS
def owlOntology : N := .ext "http://www.w3.org/2002/07/owl#Ontology"
def dcTitle : N := .ext "http://purl.org/dc/elements/1.1/title"
def dcDate : N := .ext "http://purl.org/dc/elements/1.1/date"
def dcDescription : N := .ext "http://purl.org/dc/elements/1.1/description"

/-- The document at http://www.w3.org/2000/01/rdf-schema, in file order. -/
def docRdfs : List Tp :=
  blk rdfsDocIri [(S.type, owlOntology), (dcTitle, .lit "The RDF Schema vocabulary (RDFS)")] ++
  blk S.Resource [(S.type, S.Class), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "Resource"),
    (S.comment, .lit "The class resource, everything.")] ++
  blk S.Class [(S.type, S.Class), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "Class"),
    (S.comment, .lit "The class of classes."), (S.subClassOf, S.Resource)] ++
  blk S.subClassOf [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri),
    (S.label, .lit "subClassOf"), (S.comment, .lit "The subject is a subclass of a class."),
    (S.range, S.Class), (S.domain, S.Class)] ++
  blk S.subPropertyOf [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri),
    (S.label, .lit "subPropertyOf"),
    (S.comment, .lit "The subject is a subproperty of a property."),
    (S.range, S.Property), (S.domain, S.Property)] ++
  blk S.comment [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "comment"),
    (S.comment, .lit "A description of the subject resource."), (S.domain, S.Resource),
    (S.range, S.Literal)] ++
  blk S.label [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "label"),
    (S.comment, .lit "A human-readable name for the subject."), (S.domain, S.Resource),
    (S.range, S.Literal)] ++
  blk S.domain [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "domain"),
    (S.comment, .lit "A domain of the subject property."), (S.range, S.Class),
    (S.domain, S.Property)] ++
  blk S.range [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "range"),
    (S.comment, .lit "A range of the subject property."), (S.range, S.Class),
    (S.domain, S.Property)] ++
  blk S.seeAlso [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "seeAlso"),
    (S.comment, .lit "Further information about the subject resource."),
    (S.range, S.Resource), (S.domain, S.Resource)] ++
  blk S.isDefinedBy [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri),
    (S.subPropertyOf, S.seeAlso), (S.label, .lit "isDefinedBy"),
    (S.comment, .lit "The definition of the subject resource."), (S.range, S.Resource),
    (S.domain, S.Resource)] ++
  blk S.Literal [(S.type, S.Class), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "Literal"),
    (S.comment, .lit "The class of literal values, eg. textual strings and integers."),
    (S.subClassOf, S.Resource)] ++
  blk S.Container [(S.type, S.Class), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "Container"),
    (S.subClassOf, S.Resource), (S.comment, .lit "The class of RDF containers.")] ++
  blk S.CMP [(S.type, S.Class), (S.isDefinedBy, rdfsDocIri),
    (S.label, .lit "ContainerMembershipProperty"),
    (S.comment, .lit "The class of container membership properties, rdf:_1, rdf:_2, ..., all of which are sub-properties of 'member'."),
    (S.subClassOf, S.Property)] ++
  blk S.member [(S.type, S.Property), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "member"),
    (S.comment, .lit "A member of the subject resource."), (S.domain, S.Resource),
    (S.range, S.Resource)] ++
  blk S.Datatype [(S.type, S.Class), (S.isDefinedBy, rdfsDocIri), (S.label, .lit "Datatype"),
    (S.comment, .lit "The class of RDF datatypes."), (S.subClassOf, S.Class)] ++
  blk rdfsDocIri [(S.seeAlso, .ext "http://www.w3.org/2000/01/rdf-schema-more")]

/-- The document at http://www.w3.org/1999/02/22-rdf-syntax-ns, in file order. -/
def docRdf : List Tp :=
  blk rdfDocIri [(S.type, owlOntology), (dcTitle, .lit "The RDF Concepts Vocabulary (RDF)"),
    (dcDate, .lit "2019-12-16"),
    (dcDescription, .lit "This is the RDF Schema for the RDF vocabulary terms in the RDF Namespace, defined in RDF 1.1 Concepts.")] ++
  blk S.HTML [(S.type, S.Datatype), (S.subClassOf, S.Literal), (S.isDefinedBy, rdfDocIri),
    (S.seeAlso, .ext "http://www.w3.org/TR/rdf11-concepts/#section-html"),
    (S.label, .lit "HTML"),
    (S.comment, .lit "The datatype of RDF literals storing fragments of HTML content")] ++
  blk S.langString [(S.type, S.Datatype), (S.subClassOf, S.Literal), (S.isDefinedBy, rdfDocIri),
    (S.seeAlso, .ext "http://www.w3.org/TR/rdf11-concepts/#section-Graph-Literal"),
    (S.label, .lit "langString"),
    (S.comment, .lit "The datatype of language-tagged string values")] ++
  blk S.PlainLiteral [(S.type, S.Datatype), (S.isDefinedBy, rdfDocIri),
    (S.subClassOf, S.Literal), (S.seeAlso, .ext "http://www.w3.org/TR/rdf-plain-literal/"),
    (S.label, .lit "PlainLiteral"),
    (S.comment, .lit "The class of plain (i.e. untyped) literal values, as used in RIF and OWL 2")] ++
  blk S.type [(S.type, S.Property), (S.isDefinedBy, rdfDocIri), (S.label, .lit "type"),
    (S.comment, .lit "The subject is an instance of a class."), (S.range, S.Class),
    (S.domain, S.Resource)] ++
  blk S.Property [(S.type, S.Class), (S.isDefinedBy, rdfDocIri), (S.label, .lit "Property"),
    (S.comment, .lit "The class of RDF properties."), (S.subClassOf, S.Resource)] ++
  blk S.Statement [(S.type, S.Class), (S.isDefinedBy, rdfDocIri), (S.label, .lit "Statement"),
    (S.subClassOf, S.Resource), (S.comment, .lit "The class of RDF statements.")] ++
  blk S.subject [(S.type, S.Property), (S.isDefinedBy, rdfDocIri), (S.label, .lit "subject"),
    (S.comment, .lit "The subject of the subject RDF statement."), (S.domain, S.Statement),
    (S.range, S.Resource)] ++
  blk S.predicate [(S.type, S.Property), (S.isDefinedBy, rdfDocIri),
    (S.label, .lit "predicate"),
    (S.comment, .lit "The predicate of the subject RDF statement."), (S.domain, S.Statement),
    (S.range, S.Resource)] ++
  blk S.object [(S.type, S.Property), (S.isDefinedBy, rdfDocIri), (S.label, .lit "object"),
    (S.comment, .lit "The object of the subject RDF statement."), (S.domain, S.Statement),
    (S.range, S.Resource)] ++
  blk S.Bag [(S.type, S.Class), (S.isDefinedBy, rdfDocIri), (S.label, .lit "Bag"),
    (S.comment, .lit "The class of unordered containers."), (S.subClassOf, S.Container)] ++
  blk S.Seq [(S.type, S.Class), (S.isDefinedBy, rdfDocIri), (S.label, .lit "Seq"),
    (S.comment, .lit "The class of ordered containers."), (S.subClassOf, S.Container)] ++
  blk S.Alt [(S.type, S.Class), (S.isDefinedBy, rdfDocIri), (S.label, .lit "Alt"),
    (S.comment, .lit "The class of containers of alternatives."),
    (S.subClassOf, S.Container)] ++
  blk S.value [(S.type, S.Property), (S.isDefinedBy, rdfDocIri), (S.label, .lit "value"),
    (S.comment, .lit "Idiomatic property used for structured values."),
    (S.domain, S.Resource), (S.range, S.Resource)] ++
  blk S.RList [(S.type, S.Class), (S.isDefinedBy, rdfDocIri), (S.label, .lit "List"),
    (S.comment, .lit "The class of RDF Lists."), (S.subClassOf, S.Resource)] ++
  blk S.nil [(S.type, S.RList), (S.isDefinedBy, rdfDocIri), (S.label, .lit "nil"),
    (S.comment, .lit "The empty list, with no items in it. If the rest of a list is nil then the list has no more items in it.")] ++
  blk S.first [(S.type, S.Property), (S.isDefinedBy, rdfDocIri), (S.label, .lit "first"),
    (S.comment, .lit "The first item in the subject RDF list."), (S.domain, S.RList),
    (S.range, S.Resource)] ++
  blk S.rest [(S.type, S.Property), (S.isDefinedBy, rdfDocIri), (S.label, .lit "rest"),
    (S.comment, .lit "The rest of the subject RDF list after the first item."),
    (S.domain, S.RList), (S.range, S.RList)] ++
  blk S.XMLLiteral [(S.type, S.Datatype), (S.subClassOf, S.Literal),
    (S.isDefinedBy, rdfDocIri), (S.label, .lit "XMLLiteral"),
    (S.comment, .lit "The datatype of XML literal values.")] ++
  blk S.JSON [(S.type, S.Datatype), (S.label, .lit "JSON"),
    (S.comment, .lit "The datatype of RDF literals storing JSON content."),
    (S.subClassOf, S.Literal), (S.isDefinedBy, rdfDocIri),
    (S.seeAlso, .ext "https://www.w3.org/TR/json-ld11/#the-rdf-json-datatype")] ++
  blk S.CompoundLiteral [(S.type, S.Class), (S.label, .lit "CompoundLiteral"),
    (S.comment, .lit "A class representing a compound literal."),
    (S.subClassOf, S.Resource), (S.isDefinedBy, rdfDocIri),
    (S.seeAlso, .ext "https://www.w3.org/TR/json-ld11/#the-rdf-compoundliteral-class-and-the-rdf-language-and-rdf-direction-properties")] ++
  blk S.language [(S.type, S.Property), (S.label, .lit "language"),
    (S.comment, .lit "The language component of a CompoundLiteral."),
    (S.domain, S.CompoundLiteral), (S.isDefinedBy, rdfDocIri),
    (S.seeAlso, .ext "https://www.w3.org/TR/json-ld11/#the-rdf-compoundliteral-class-and-the-rdf-language-and-rdf-direction-properties")] ++
  blk S.direction [(S.type, S.Property), (S.label, .lit "direction"),
    (S.comment, .lit "The base direction component of a CompoundLiteral."),
    (S.domain, S.CompoundLiteral), (S.isDefinedBy, rdfDocIri),
    (S.seeAlso, .ext "https://www.w3.org/TR/json-ld11/#the-rdf-compoundliteral-class-and-the-rdf-language-and-rdf-direction-properties")]

/-- Both documents. -/
def docAll : List Tp := docRdfs ++ docRdf

/-- The five predicates whose triples carry the schema: `rdf:type`, `rdfs:domain`,
    `rdfs:range`, `rdfs:subClassOf`, `rdfs:subPropertyOf`. -/
def structPreds : List N := [S.type, S.domain, S.range, S.subClassOf, S.subPropertyOf]

/-- Triples of the namespace documents on the five schema predicates, excluding the two
    `owl:Ontology` header triples. -/
def docStruct : List Tp :=
  (docAll.filter fun t => structPreds.contains t.p).filter fun t => t.o != owlOntology

/-! ## Printing (used by the external transcription check) -/

def N.show : N → String
  | .lit s => "\"" ++ s ++ "\""
  | n => match n.iri with | some i => "<" ++ i ++ ">" | none => "?"

def Tp.show (t : Tp) : String := t.s.show ++ " " ++ t.p.show ++ " " ++ t.o.show

end Owl2Verify.SemWeb.Full.RdfSchema
