/-!
  LeanSemanticWeb.Specs.LabOp.Basic

  Laboratory Open Protocol language (LabOP), Version 1.0.0-alpha (the LaTeX source of the
  specification, repository Bioprotocols/labop-specification, commit 8bde3ce of 16 January 2023;
  the title page gives the date "TBD, 2021"). Sections 1 to 3 and 6:

  * §2.1 requirement levels, §2.2 cardinalities and aggregation kinds, §2.3 naming conventions;
  * §3.1 URIs of top-level and child objects, §3.1.1 compliant URIs;
  * §3.2 namespaces, §3.3 primitive data types;
  * the document model used by all later sections (objects, property values, documents);
  * §6 serialisation formats.

  Section numbers follow the order of the source files (1 Purpose, 2 Conventions, 3 SBOL Imports,
  4 Imported UML Classes, 5 LabOP Data Model, 6 Serialization); the document sets
  `secnumdepth` to 5, so that paragraphs and subparagraphs are numbered too.

  Character strings are `List Char`, written with the `lcs%` macro (a local copy of the macro
  used by the other modules), because the kernel evaluates `String` literals slowly.
-/

namespace LeanSemanticWeb.Specs.LabOp

/-- Character strings: lists of Unicode characters. -/
abbrev Str := List Char

/-- `lcs% "abc"` is the list of characters `['a', 'b', 'c']`. -/
scoped syntax "lcs%" str : term

open Lean in
scoped macro_rules
  | `(lcs% $s:str) => do
    let elems : Array (TSyntax `term) := s.getString.toList.toArray.map fun c => ⟨Syntax.mkCharLit c⟩
    `(([$elems,*] : List Char))

/-- §3.1, §3.3 "Uniform Resource Identifier": represented by its character string. Whether a
string is a syntactically valid URI is delegated to RFC 3986. -/
abbrev URI := Str

/-! ## §2.1 Terminology conventions -/

/-- §2.1 The five requirement levels of RFC 2119 as the section lists them. -/
inductive Level where
  | must | mustNot | should | shouldNot | may
  deriving DecidableEq, Repr

/-- §2.1 The key words and the level each stands for: "MUST", "REQUIRED", "SHALL" are an absolute
requirement; "MUST NOT", "SHALL NOT" an absolute prohibition; "SHOULD", "RECOMMENDED";
"SHOULD NOT", "NOT RECOMMENDED"; "MAY", "OPTIONAL". -/
def keywordLevel : List (Str × Level) :=
  [ (lcs% "MUST", .must), (lcs% "REQUIRED", .must), (lcs% "SHALL", .must),
    (lcs% "MUST NOT", .mustNot), (lcs% "SHALL NOT", .mustNot),
    (lcs% "SHOULD", .should), (lcs% "RECOMMENDED", .should),
    (lcs% "SHOULD NOT", .shouldNot), (lcs% "NOT RECOMMENDED", .shouldNot),
    (lcs% "MAY", .may), (lcs% "OPTIONAL", .may) ]

/-- §2.1 Only the upper-case key words carry a level; the lower-case "shall" of §4.7 is not one
of them. -/
def levelOf (w : Str) : Option Level := keywordLevel.lookup w

/-! ## §2.2 UML diagram conventions -/

/-- §2.2 A restriction on data cardinality: a lower bound and an optional upper bound. -/
structure Card where
  lo : Nat
  hi : Option Nat
  deriving DecidableEq, Repr

/-- §2.2 "1 - REQUIRED: there MUST be exactly one value for this property." -/
def Card.required : Card := ⟨1, some 1⟩
/-- §2.2 "0…1 - OPTIONAL: there MAY be a single value for this property, or it MAY be absent." -/
def Card.optional : Card := ⟨0, some 1⟩
/-- §2.2 "0…* - zero or more". -/
def Card.zeroOrMore : Card := ⟨0, none⟩
/-- §2.2 "1…* - REQUIRED, one or more". -/
def Card.oneOrMore : Card := ⟨1, none⟩
/-- §2.2 "n…* - at least: there MUST be at least n values for this property." -/
def Card.atLeast (n : Nat) : Card := ⟨n, none⟩

/-- §2.2 Does a number of values satisfy the restriction? -/
def Card.admits (c : Card) (n : Nat) : Bool :=
  decide (c.lo ≤ n) && (match c.hi with | none => true | some h => decide (n ≤ h))

/-- §2.2 The two kinds of association: "Open-faced diamonds indicate shared aggregation, also
known as a reference"; "filled diamonds indicate composite aggregation, also known as a
part-whole relationship, in which the value of the association property MUST NOT exist
independently of its owner." -/
inductive Aggregation where
  | shared | composite
  deriving DecidableEq, Repr

/-! ## §3.2 Namespaces, §3.3 primitive data types -/

/-- §3.2 "The LabOP namespace, which is http://bioprotocols.org/labop/v1#". -/
def labopNS : URI := lcs% "http://bioprotocols.org/labop/v1#"
/-- §3.2 "the subset used by LabOP is defined within a sibling namespace,
http://bioprotocols.org/uml/v251#". -/
def umlNS : URI := lcs% "http://bioprotocols.org/uml/v251#"
/-- §3.2 "the SBOL 3 namespace http://sbols.org/v3#". -/
def sbolNS : URI := lcs% "http://sbols.org/v3#"
/-- §3.2, §3.6.1, §3.7 "the PROV-O ontology (https://www.w3.org/ns/prov#)", as printed three
times. (PROV-O itself and SBOL 3 use `http://www.w3.org/ns/prov#`.) -/
def provNS : URI := lcs% "https://www.w3.org/ns/prov#"
/-- §3.8 "The Ontology of Units of Measure (OM)
(http://www.ontology-of-units-of-measure.org/resource/om-2)"; the term namespace adds `/`. -/
def omNS : URI := lcs% "http://www.ontology-of-units-of-measure.org/resource/om-2/"
def xsdNS : URI := lcs% "http://www.w3.org/2001/XMLSchema#"
def rdfTypeURI : URI := lcs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

/-- The five namespaces whose classes the specification uses. -/
inductive Ns where
  | labop | uml | sbol | prov | om
  deriving DecidableEq, Repr

/-- §3.2 The namespace URI of each prefix. -/
def Ns.uri : Ns → URI
  | .labop => labopNS | .uml => umlNS | .sbol => sbolNS | .prov => provNS | .om => omNS

/-- A class: namespace and local name. -/
structure ClassId where
  ns : Ns
  name : Str
  deriving DecidableEq, Repr

/-- §3.2 "the URI of the type Protocol is http://bioprotocols.org/labop/v1#Protocol. This
convention is assumed throughout the specification." -/
def ClassId.uri (c : ClassId) : URI := c.ns.uri ++ c.name

/-- A property: namespace and local name. -/
structure PropId where
  ns : Ns
  name : Str
  deriving DecidableEq, Repr

def PropId.uri (p : PropId) : URI := p.ns.uri ++ p.name

/-- §3.3 The five "primitive" data types. -/
inductive Prim where
  | string | integer | long | float | boolean
  deriving DecidableEq, Repr

/-- §3.3 The formal type of each primitive: the XML Schema datatype. -/
def Prim.datatype : Prim → URI
  | .string => xsdNS ++ lcs% "string"
  | .integer => xsdNS ++ lcs% "integer"
  | .long => xsdNS ++ lcs% "long"
  | .float => xsdNS ++ lcs% "float"
  | .boolean => xsdNS ++ lcs% "boolean"

/-- §3.3 All primitives, in document order. -/
def Prim.all : List Prim := [.string, .integer, .long, .float, .boolean]

/-- A property value: a literal with its datatype, or a URI. ("In addition to the simple types
listed above, LabOP also uses objects with types Uniform Resource Identifier (URI).") -/
inductive Value where
  | lit (datatype : URI) (lex : Str)
  | ref (u : URI)
  deriving DecidableEq, Repr

/-- §3.3 "The term literal is used to denote an object that can be any of the five types listed
above." Lexical validity of each datatype is delegated to XML Schema. -/
def Value.isLiteral : Value → Bool
  | .lit dt _ => Prim.all.any fun p => decide (p.datatype = dt)
  | .ref _ => false

/-! ## Documents -/

/-- An object of a document: its URI, the classes named by its `rdfType` statements, and its
other property statements. -/
structure Obj where
  uri : URI
  types : List ClassId
  props : List (PropId × Value)
  deriving DecidableEq, Repr

/-- A LabOP document: the objects it describes. By the closure assumption of §3.5 a statement
that is not listed is false. -/
abbrev Doc := List Obj

/-- The values an object has for a property. -/
def Obj.values (o : Obj) (p : PropId) : List Value :=
  (o.props.filter fun pv => decide (pv.1 = p)).map (·.2)

/-- The object with a given URI, if the document describes it. -/
def Doc.lookup (d : Doc) (u : URI) : Option Obj := d.find? fun o => decide (o.uri = u)

/-- §3.1 "Every Identified object's URI MUST be globally unique among all other Identified
object URIs" (checked within one document; the rest of the world is out of reach). -/
def Doc.urisUnique (d : Doc) : Bool := decide ((d.map (·.uri)).Nodup)

/-! ## §3.1 Uniform Resource Identifiers -/

/-- Append a path segment after a `/`. -/
def slash (base seg : Str) : Str := base ++ '/' :: seg

/-- §3.1 rule 1 "A TopLevel URL MUST use the following pattern: [namespace]/[local]/[displayId],
where namespace and displayId are required fragments, and the local fragment is an optional
relative path" (given as its list of segments, empty when absent). -/
def topLevelUrl (ns : Str) (loc : List Str) (displayId : Str) : URI :=
  slash (loc.foldl slash ns) displayId

/-- §3.1 rule 2, read literally as a statement about strings: "A TopLevel object's URL MUST NOT
be included as prefix for any other TopLevel object." -/
def prefixConflictLiteral (a b : URI) : Bool := decide (a ≠ b) && a.isPrefixOf b

/-- §3.1 rule 2, read by path segments, which is what the example shows
(`…/calibration_2018` against `…/calibration_2018/run102`). -/
def prefixConflictPath (a b : URI) : Bool := (a ++ ['/']).isPrefixOf b

/-- §3.1 rule 2 for a set of TopLevel URLs, under a chosen reading. -/
def prefixFree (conflict : URI → URI → Bool) (urls : List URI) : Bool :=
  urls.all fun a => urls.all fun b => !conflict a b

/-- §3.1 rule 3 "The URL of any child or nested object MUST use the following pattern:
[parent]/[displayId], where parent is the URL of its parent object." -/
def childUrl (parent : URI) (displayId : Str) : URI := slash parent displayId

/-- §3.1 rule 3 "Multiple layers of child objects are allowed using the same [parent]/[displayId]
pattern recursively." -/
def nestedChildUrl (top : URI) (displayIds : List Str) : URI := displayIds.foldl childUrl top

/-- §3.1.1 "Compliant URIs for TopLevel objects MUST conform to the following pattern:
⟨namespace⟩/⟨collection_structure⟩/⟨displayId⟩"; the collection structure "may consist of an
arbitrary number of delimiter-separated layers" or be omitted. -/
def compliantTopLevelUri (ns : Str) (collection : List Str) (displayId : Str) : URI :=
  topLevelUrl ns collection displayId

/-- §3.1.1 "The ⟨namespace⟩ token MAY further decompose into ⟨domain⟩/⟨root⟩ tokens"; the root
may be omitted or have several layers. -/
def namespaceOf (domain : Str) (root : List Str) : Str := root.foldl slash domain

/-- Decimal digits of a number (most significant first), with fuel. -/
def digitsAux : Nat → Nat → Str → Str
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := Char.ofNat (48 + n % 10) :: acc
    if n / 10 = 0 then acc' else digitsAux fuel (n / 10) acc'

/-- Decimal representation of a counter. -/
def digits (n : Nat) : Str := digitsAux (n + 1) n []

/-- §3.1.1 "Child objects of TopLevel objects with compliant URIs MUST conform to the following
pattern: ⟨parent_uri⟩/⟨child_type⟩⟨child_type_counter⟩". -/
def compliantChildUri (parent : URI) (childType : Str) (counter : Nat) : URI :=
  slash parent (childType ++ digits counter)

/-- §3.1.1 "The ⟨child_type_counter⟩ of a new object SHOULD be calculated at time of object
creation as 1 + the maximum ⟨child_type_counter⟩ for each ⟨child_type⟩ object in the parent";
"numbering is independent for each type". The argument lists the counters already used for this
child type in the parent. -/
def nextCounter (used : List Nat) : Nat := 1 + used.foldl max 0

/-! ## §6 Serialization -/

/-- §6 The four RDF serialisation formats named. -/
inductive Format where
  | rdfXml | nTriples | jsonLd | turtle
  deriving DecidableEq, Repr

def Format.all : List Format := [.rdfXml, .nTriples, .jsonLd, .turtle]

/-- §6 "All LabOP libraries SHOULD support at least RDF/XML, N-Triples, JSON-LD, and Turtle." -/
def libraryFormatsOk (supported : List Format) : Bool := Format.all.all (supported.contains ·)

/-- §6 "Other LabOP tools SHOULD support at least one of these four formats." -/
def toolFormatsOk (supported : List Format) : Bool := Format.all.any (supported.contains ·)

end LeanSemanticWeb.Specs.LabOp
