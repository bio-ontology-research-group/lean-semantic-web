import Owl2Verify.SemWeb.Full.OboFormat.Structure

/-!
# OBO Flat File Format 1.4: a small OWL 2 axiom datatype (target of §5)

Only the OWL 2 constructs that occur on the right-hand sides of the tables of §5 and §7 are
represented.  Axioms are printed in OWL 2 functional-style syntax with the prefixes that §5.0.4
declares ("The following prefixes are assumed to be pre-declared"); checks compare printed text
(the nested class-expression type has no derived decidable equality).

Also here: §5.8 "Translation of Annotation Vocabulary" as data.
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

/-- A full IRI. -/
abbrev IRI := Text

/-- A literal: lexical form and datatype IRI. -/
structure Lit where
  lex : Text
  dt : IRI
  deriving DecidableEq, Repr

/-- An annotation value. -/
inductive AVal
  | iri (i : IRI)
  | lit (l : Lit)
  deriving DecidableEq, Repr

/-- An annotation `Annotation(P V)` (no nested annotations are produced by §5.7). -/
structure Ann where
  prop : IRI
  val : AVal
  deriving DecidableEq, Repr

/-- Class expressions used in §5.2, §5.3, §5.10, §7. -/
inductive CE
  | cls (i : IRI)
  | and (l : List CE)
  | or (l : List CE)
  | not (x : CE)
  | some (p : IRI) (x : CE)
  | all (p : IRI) (x : CE)
  | hasValue (p : IRI) (a : IRI)
  | exact (n : Nat) (p : IRI) (x : CE)
  | min (n : Nat) (p : IRI) (x : CE)
  | max (n : Nat) (p : IRI) (x : CE)
  deriving Repr

/-- Axioms used in §5 and §7. -/
inductive Axiom
  | declClass (i : IRI)
  | declObjProp (i : IRI)
  | declAnnProp (i : IRI)
  | declInd (i : IRI)
  | subClassOf (as : List Ann) (sub sup : CE)
  | equivClasses (as : List Ann) (l : List CE)
  | disjointClasses (as : List Ann) (l : List CE)
  /-- `SubObjectPropertyOf`; a chain of length one is a plain property -/
  | subObjProp (as : List Ann) (chain : List IRI) (sup : IRI)
  | subAnnProp (as : List Ann) (sub sup : IRI)
  | equivObjProps (as : List Ann) (p q : IRI)
  | disjointObjProps (as : List Ann) (p q : IRI)
  | inverseProps (as : List Ann) (p q : IRI)
  | domain (as : List Ann) (p : IRI) (c : CE)
  | range (as : List Ann) (p : IRI) (c : CE)
  | transitive (as : List Ann) (p : IRI)
  | reflexive (as : List Ann) (p : IRI)
  | symmetric (as : List Ann) (p : IRI)
  | asymmetric (as : List Ann) (p : IRI)
  | functional (as : List Ann) (p : IRI)
  | invFunctional (as : List Ann) (p : IRI)
  | classAssertion (as : List Ann) (c : CE) (a : IRI)
  | objPropAssertion (as : List Ann) (p a b : IRI)
  | annAssertion (as : List Ann) (p : IRI) (s : IRI) (v : AVal)
  /-- an axiom of an `owl-axioms` clause that the functional-syntax parameter returned as text -/
  | raw (t : Text)
  deriving Repr

/-- An ontology: IRI, version IRI, imports, ontology annotations, axioms. -/
structure Ontology where
  iri : Option IRI
  version : Option IRI
  imports : List IRI
  anns : List Ann
  axioms : List Axiom
  deriving Repr

/-! ## Namespaces -/

/-- The OBO Library PURL namespace `http://purl.obolibrary.org/obo/`. -/
def oboNS : Text := obo! "http://purl.obolibrary.org/obo/"
def xsdNS : Text := obo! "http://www.w3.org/2001/XMLSchema#"
def owlNS : Text := obo! "http://www.w3.org/2002/07/owl#"
def oboInOwlNS : Text := obo! "http://www.geneontology.org/formats/oboInOwl#"
def xmlNS : Text := obo! "http://www.w3.org/XML/1998/namespace"
def rdfNS : Text := obo! "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def dcNS : Text := obo! "http://purl.org/dc/elements/1.1/"
def rdfsNS : Text := obo! "http://www.w3.org/2000/01/rdf-schema#"

/-- §5.0.4 "Prefixes": "The following prefixes are assumed to be pre-declared". -/
def predeclaredPrefixes : List (Text × Text) :=
  [(obo! "xsd", xsdNS), (obo! "owl", owlNS), ([], oboNS), (obo! "oboInOwl", oboInOwlNS),
   (obo! "xml", xmlNS), (obo! "rdf", rdfNS), (obo! "dc", dcNS), (obo! "rdfs", rdfsNS)]

/-- `xsd:string`. -/
def xsdString : IRI := xsdNS ++ obo! "string"
/-- `xsd:boolean`. -/
def xsdBoolean : IRI := xsdNS ++ obo! "boolean"

/-- A plain string literal. -/
def strLit (t : Text) : AVal := .lit ⟨t, xsdString⟩

/-! ## §5.8 Translation of annotation vocabulary -/

/-- §5.8 table "Translation of identifiers - hardcoded values", one entry per row, in the order
printed (prefixes expanded as in §5.0.4; `obo:` is `http://purl.obolibrary.org/obo/`). -/
def vocabularyTable : List (Text × IRI) :=
  [(obo! "is_obsolete", owlNS ++ obo! "deprecated"),
   (obo! "name", rdfsNS ++ obo! "label"),
   (obo! "comment", rdfsNS ++ obo! "comment"),
   (obo! "remark", rdfsNS ++ obo! "comment"),
   (obo! "date", dcNS ++ obo! "date"),
   (obo! "expand_expression_to", oboNS ++ obo! "IAO_0000424"),
   (obo! "expand_assertion_to", oboNS ++ obo! "IAO_0000425"),
   (obo! "definition", oboNS ++ obo! "IAO_0000115"),
   (obo! "is_anti_symmetric", oboNS ++ obo! "IAO_0000427"),
   (obo! "replaced_by", oboNS ++ obo! "IAO_0100001"),
   (obo! "consider", oboInOwlNS ++ obo! "consider"),
   (obo! "hasScope", oboInOwlNS ++ obo! "hasScope"),
   (obo! "synonym-type", oboInOwlNS ++ obo! "hasSynonymType"),
   (obo! "exactSynonym", oboInOwlNS ++ obo! "hasExactSynonym"),
   (obo! "narrowSynonym", oboInOwlNS ++ obo! "hasNarrowSynonym"),
   (obo! "broadSynonym", oboInOwlNS ++ obo! "hasBroadSynonym"),
   (obo! "relatedSynonym", oboInOwlNS ++ obo! "hasRelatedSynonym"),
   (obo! "synonymtypedef", oboInOwlNS ++ obo! "SynonymTypeProperty"),
   (obo! "xref", oboInOwlNS ++ obo! "hasDbXref"),
   (obo! "subsetdef", oboInOwlNS ++ obo! "SubsetProperty"),
   (obo! "subset", oboInOwlNS ++ obo! "inSubset"),
   (obo! "alt_id", oboInOwlNS ++ obo! "hasAlternativeId"),
   (obo! "shorthand", oboInOwlNS ++ obo! "shorthand"),
   (obo! "created_by", dcNS ++ obo! "creator"),
   (obo! "creation_date", dcNS ++ obo! "date")]

/-! ## Printing in functional-style syntax -/

/-- Characters allowed in the local part of an abbreviated IRI when printing (a conservative
subset of SPARQL `PN_LOCAL`). -/
def localOk (t : Text) : Bool :=
  !t.isEmpty && t.all fun c => isAlphaChar c || isDigit c || c == cUnderscore || c == 45

/-- Print an IRI, abbreviated with a §5.0.4 prefix when possible. -/
def showIRI (i : IRI) : Text :=
  let rec go : List (Text × Text) → Text
    | [] => [60] ++ i ++ [62]
    | (p, ns) :: r =>
      match dropPrefix? ns i with
      | some l => if localOk l then p ++ [cColon] ++ l else go r
      | none => go r
  go predeclaredPrefixes

/-- Escape `"` and `\` in a literal. -/
def escLit : Text → Text
  | [] => []
  | c :: r => if c == cQuote || c == cBackslash then cBackslash :: c :: escLit r else c :: escLit r

/-- Print a literal (`"..."` for `xsd:string`). -/
def showLit (l : Lit) : Text :=
  [cQuote] ++ escLit l.lex ++ [cQuote] ++ (if l.dt == xsdString then [] else obo! "^^" ++ showIRI l.dt)

/-- Print an annotation value. -/
def showAVal : AVal → Text
  | .iri i => showIRI i
  | .lit l => showLit l

/-- Print annotations, each followed by a space. -/
def showAnns (as : List Ann) : Text :=
  as.foldr (fun a acc => obo! "Annotation(" ++ showIRI a.prop ++ [cSpace] ++ showAVal a.val ++ obo! ") " ++ acc) []

/-- `name(args)`. -/
def fn (name : Text) (args : List Text) : Text := name ++ [40] ++ joinWith [cSpace] args ++ [41]

mutual
/-- Print a class expression. -/
def showCE : CE → Text
  | .cls i => showIRI i
  | .and l => obo! "ObjectIntersectionOf(" ++ showCEs l ++ [41]
  | .or l => obo! "ObjectUnionOf(" ++ showCEs l ++ [41]
  | .not x => obo! "ObjectComplementOf(" ++ showCE x ++ [41]
  | .some p x => obo! "ObjectSomeValuesFrom(" ++ showIRI p ++ [cSpace] ++ showCE x ++ [41]
  | .all p x => obo! "ObjectAllValuesFrom(" ++ showIRI p ++ [cSpace] ++ showCE x ++ [41]
  | .hasValue p a => obo! "ObjectHasValue(" ++ showIRI p ++ [cSpace] ++ showIRI a ++ [41]
  | .exact n p x => obo! "ObjectExactCardinality(" ++ natText n ++ [cSpace] ++ showIRI p ++ [cSpace] ++ showCE x ++ [41]
  | .min n p x => obo! "ObjectMinCardinality(" ++ natText n ++ [cSpace] ++ showIRI p ++ [cSpace] ++ showCE x ++ [41]
  | .max n p x => obo! "ObjectMaxCardinality(" ++ natText n ++ [cSpace] ++ showIRI p ++ [cSpace] ++ showCE x ++ [41]
/-- Print a list of class expressions separated by spaces. -/
def showCEs : List CE → Text
  | [] => []
  | [x] => showCE x
  | x :: xs => showCE x ++ [cSpace] ++ showCEs xs
end

/-- `Name(annotations args)`. -/
def axFn (name : Text) (as : List Ann) (args : List Text) : Text :=
  name ++ [40] ++ showAnns as ++ joinWith [cSpace] args ++ [41]

/-- Print an axiom in functional-style syntax. -/
def Axiom.show : Axiom → Text
  | .declClass i => obo! "Declaration(Class(" ++ showIRI i ++ obo! "))"
  | .declObjProp i => obo! "Declaration(ObjectProperty(" ++ showIRI i ++ obo! "))"
  | .declAnnProp i => obo! "Declaration(AnnotationProperty(" ++ showIRI i ++ obo! "))"
  | .declInd i => obo! "Declaration(NamedIndividual(" ++ showIRI i ++ obo! "))"
  | .subClassOf as a b => axFn (obo! "SubClassOf") as [showCE a, showCE b]
  | .equivClasses as l => axFn (obo! "EquivalentClasses") as [showCEs l]
  | .disjointClasses as l => axFn (obo! "DisjointClasses") as [showCEs l]
  | .subObjProp as [p] q => axFn (obo! "SubObjectPropertyOf") as [showIRI p, showIRI q]
  | .subObjProp as ch q =>
    axFn (obo! "SubObjectPropertyOf") as [fn (obo! "ObjectPropertyChain") (ch.map showIRI), showIRI q]
  | .subAnnProp as p q => axFn (obo! "SubAnnotationPropertyOf") as [showIRI p, showIRI q]
  | .equivObjProps as p q => axFn (obo! "EquivalentObjectProperties") as [showIRI p, showIRI q]
  | .disjointObjProps as p q => axFn (obo! "DisjointObjectProperties") as [showIRI p, showIRI q]
  | .inverseProps as p q => axFn (obo! "InverseObjectProperties") as [showIRI p, showIRI q]
  | .domain as p c => axFn (obo! "ObjectPropertyDomain") as [showIRI p, showCE c]
  | .range as p c => axFn (obo! "ObjectPropertyRange") as [showIRI p, showCE c]
  | .transitive as p => axFn (obo! "TransitiveObjectProperty") as [showIRI p]
  | .reflexive as p => axFn (obo! "ReflexiveObjectProperty") as [showIRI p]
  | .symmetric as p => axFn (obo! "SymmetricObjectProperty") as [showIRI p]
  | .asymmetric as p => axFn (obo! "AsymmetricObjectProperty") as [showIRI p]
  | .functional as p => axFn (obo! "FunctionalObjectProperty") as [showIRI p]
  | .invFunctional as p => axFn (obo! "InverseFunctionalObjectProperty") as [showIRI p]
  | .classAssertion as c a => axFn (obo! "ClassAssertion") as [showCE c, showIRI a]
  | .objPropAssertion as p a b => axFn (obo! "ObjectPropertyAssertion") as [showIRI p, showIRI a, showIRI b]
  | .annAssertion as p s v => axFn (obo! "AnnotationAssertion") as [showIRI p, showIRI s, showAVal v]
  | .raw t => t

/-- Print the axioms of an ontology. -/
def Ontology.shows (o : Ontology) : List Text := o.axioms.map Axiom.show

/-- The printer abbreviates with the §5.0.4 prefixes. -/
example :
    (Axiom.subClassOf [] (.cls (oboNS ++ obo! "GO_0000085"))
      (.some (oboNS ++ obo! "BFO_0000050") (.cls (oboNS ++ obo! "GO_0051329")))).show =
      obo! "SubClassOf(:GO_0000085 ObjectSomeValuesFrom(:BFO_0000050 :GO_0051329))" ∧
    (Axiom.annAssertion [⟨oboInOwlNS ++ obo! "hasDbXref", strLit (obo! "x")⟩] (rdfsNS ++ obo! "label")
      (obo! "http://x.org/a#b") (strLit (obo! "a \"b\""))).show =
      obo! "AnnotationAssertion(Annotation(oboInOwl:hasDbXref \"x\") rdfs:label <http://x.org/a#b> \"a \\\"b\\\"\")" := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OboFormat
