/-!
  Owl2Verify.SemWeb.Full.RdfSchema.Vocab

  RDF Schema 1.1 (W3C Recommendation 25 February 2014, https://www.w3.org/TR/rdf-schema/),
  Sections 1, 2, 3, 5 and 6, as data.

  * Vocabulary: every term of the `rdf:` and `rdfs:` namespaces that the document or the
    published namespace documents mention, with its IRI (Section 1: "prefix:suffix ... the IRI
    associated with the prefix concatenated with the suffix"), plus the infinite family `rdf:_n`.
  * `specStmts`: every statement with formal content of Sections 2, 3 and 5, as triples.
  * `tab61`, `tab62`: the two summary tables of Section 6, row by row.

  The two namespace documents are in `Docs.lean`; comparisons are in `Compare.lean`.
  Self-contained: imports nothing.
-/

namespace Owl2Verify.SemWeb.Full.RdfSchema

/-! ## Section 1: namespaces and IRIs -/

/-- Section 1: "http://www.w3.org/2000/01/rdf-schema#", prefix `rdfs:`. -/
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
/-- Section 1: "http://www.w3.org/1999/02/22-rdf-syntax-ns#", prefix `rdf:`. -/
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

/-- Terms of the `rdf:` namespace named by the document (Sections 2, 3, 5, 6) or by the
    published namespace document (the last five are only in the namespace document). -/
inductive RdfName where
  | langString | HTML | XMLLiteral | Property | type | Bag | Seq | Alt | List | first | rest | nil
  | Statement | subject | predicate | object | value
  | PlainLiteral | JSON | CompoundLiteral | language | direction
  deriving DecidableEq, Repr

/-- Terms of the `rdfs:` namespace named by the document (Sections 2, 3, 5, 6). -/
inductive RdfsName where
  | Resource | Class | Literal | Datatype | range | domain | subClassOf | subPropertyOf | label
  | comment | Container | ContainerMembershipProperty | member | seeAlso | isDefinedBy
  deriving DecidableEq, Repr

/-- Nodes of the graphs of this module: IRIs of the two namespaces, container membership
    properties `rdf:_n` (`rdfn n`), any other IRI (`ext`), and plain literals (`lit`). -/
inductive N where
  | rdf (x : RdfName)
  | rdfs (x : RdfsName)
  | rdfn (n : Nat)
  | ext (iri : String)
  | lit (s : String)
  deriving DecidableEq, Repr

/-- An RDF triple of this module. -/
structure Tp where
  s : N
  p : N
  o : N
  deriving DecidableEq, Repr

/-- Local name of an `rdf:` term. -/
def RdfName.localName : RdfName → String
  | .langString => "langString" | .HTML => "HTML" | .XMLLiteral => "XMLLiteral"
  | .Property => "Property" | .type => "type" | .Bag => "Bag" | .Seq => "Seq" | .Alt => "Alt"
  | .List => "List" | .first => "first" | .rest => "rest" | .nil => "nil"
  | .Statement => "Statement" | .subject => "subject" | .predicate => "predicate"
  | .object => "object" | .value => "value" | .PlainLiteral => "PlainLiteral"
  | .JSON => "JSON" | .CompoundLiteral => "CompoundLiteral" | .language => "language"
  | .direction => "direction"

/-- Local name of an `rdfs:` term. -/
def RdfsName.localName : RdfsName → String
  | .Resource => "Resource" | .Class => "Class" | .Literal => "Literal"
  | .Datatype => "Datatype" | .range => "range" | .domain => "domain"
  | .subClassOf => "subClassOf" | .subPropertyOf => "subPropertyOf" | .label => "label"
  | .comment => "comment" | .Container => "Container"
  | .ContainerMembershipProperty => "ContainerMembershipProperty" | .member => "member"
  | .seeAlso => "seeAlso" | .isDefinedBy => "isDefinedBy"

def rdfNames : List RdfName :=
  [.langString, .HTML, .XMLLiteral, .Property, .type, .Bag, .Seq, .Alt, .List, .first, .rest,
   .nil, .Statement, .subject, .predicate, .object, .value, .PlainLiteral, .JSON,
   .CompoundLiteral, .language, .direction]

def rdfsNames : List RdfsName :=
  [.Resource, .Class, .Literal, .Datatype, .range, .domain, .subClassOf, .subPropertyOf,
   .label, .comment, .Container, .ContainerMembershipProperty, .member, .seeAlso,
   .isDefinedBy]

theorem rdfNames_complete (x : RdfName) : x ∈ rdfNames := by cases x <;> decide
theorem rdfsNames_complete (x : RdfsName) : x ∈ rdfsNames := by cases x <;> decide

/-- Section 5.1.5: "rdf:_nnn where nnn is the decimal representation of an integer greater
    than 0 with no leading zeros". -/
def cmpIri (n : Nat) : String := rdfNS ++ "_" ++ toString n

/-- The IRI of a node (`none` for a literal). -/
def N.iri : N → Option String
  | .rdf x => some (rdfNS ++ x.localName)
  | .rdfs x => some (rdfsNS ++ x.localName)
  | .rdfn n => some (cmpIri n)
  | .ext i => some i
  | .lit _ => none

/-! ### Parsing container membership IRIs -/

def digitVal (c : Char) : Option Nat :=
  if c.toNat ≥ 48 ∧ c.toNat ≤ 57 then some (c.toNat - 48) else none

/-- Decimal numeral with no leading zero and value greater than 0 (Section 5.1.5). -/
def parseCmpSuffix (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | c :: _ =>
    if c = '0' then none
    else
      cs.foldl (fun acc d => match acc, digitVal d with
        | some a, some v => some (a * 10 + v)
        | _, _ => none) (some 0)

/-- Strip a prefix from a list of characters. -/
def stripPrefix : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then stripPrefix as bs else none

/-- Interpret an IRI string as a node of this module. -/
def N.ofIri (s : String) : N :=
  let cs := s.toList
  match stripPrefix rdfNS.toList cs with
  | some l =>
    match rdfNames.find? (fun x => x.localName.toList = l) with
    | some x => .rdf x
    | none =>
      match l with
      | '_' :: r => match parseCmpSuffix r with
        | some n => .rdfn n
        | none => .ext s
      | _ => .ext s
  | none =>
    match stripPrefix rdfsNS.toList cs with
    | some l =>
      match rdfsNames.find? (fun x => x.localName.toList = l) with
      | some x => .rdfs x
      | none => .ext s
    | none => .ext s

/-- Section 1: a prefixed name `prefix:suffix` is the prefix IRI followed by the suffix. -/
def expand (pre : String) (suffix : String) : Option String :=
  if pre = "rdf" then some (rdfNS ++ suffix)
  else if pre = "rdfs" then some (rdfsNS ++ suffix)
  else none

/-! ## Short names -/

namespace S
abbrev langString : N := .rdf .langString
abbrev HTML : N := .rdf .HTML
abbrev XMLLiteral : N := .rdf .XMLLiteral
abbrev Property : N := .rdf .Property
abbrev type : N := .rdf .type
abbrev Bag : N := .rdf .Bag
abbrev Seq : N := .rdf .Seq
abbrev Alt : N := .rdf .Alt
/-- `rdf:List` -/
abbrev RList : N := .rdf .List
abbrev first : N := .rdf .first
abbrev rest : N := .rdf .rest
abbrev nil : N := .rdf .nil
abbrev Statement : N := .rdf .Statement
abbrev subject : N := .rdf .subject
abbrev predicate : N := .rdf .predicate
abbrev object : N := .rdf .object
abbrev value : N := .rdf .value
abbrev PlainLiteral : N := .rdf .PlainLiteral
abbrev JSON : N := .rdf .JSON
abbrev CompoundLiteral : N := .rdf .CompoundLiteral
abbrev language : N := .rdf .language
abbrev direction : N := .rdf .direction
abbrev Resource : N := .rdfs .Resource
abbrev Class : N := .rdfs .Class
abbrev Literal : N := .rdfs .Literal
abbrev Datatype : N := .rdfs .Datatype
abbrev range : N := .rdfs .range
abbrev domain : N := .rdfs .domain
abbrev subClassOf : N := .rdfs .subClassOf
abbrev subPropertyOf : N := .rdfs .subPropertyOf
abbrev label : N := .rdfs .label
abbrev comment : N := .rdfs .comment
abbrev Container : N := .rdfs .Container
/-- `rdfs:ContainerMembershipProperty` -/
abbrev CMP : N := .rdfs .ContainerMembershipProperty
abbrev member : N := .rdfs .member
abbrev seeAlso : N := .rdfs .seeAlso
abbrev isDefinedBy : N := .rdfs .isDefinedBy
/-- `rdf:_n` -/
abbrev cmp (n : Nat) : N := .rdfn n
end S

/-- Triple constructor. -/
def tp (s p o : N) : Tp := ⟨s, p, o⟩

/-! ## Sections 2, 3, 5: the statements of the text as triples -/

/-- One statement of the text: section number, verbatim quote (whitespace normalised), the
    triples it states, and whether the enclosing section is marked normative.  Sections 2.6,
    2.7, 4, 5.1, 5.2, 5.3 and 6 are marked "This section is non-normative." in the document. -/
structure Stmt where
  sec : String
  quote : String
  triples : List Tp
  normative : Bool

open S in
/-- Every statement of Sections 2, 3 and 5 whose content is a fixed triple.  Statements that
    quantify over all classes, all properties or all `rdf:_n` are in `Semantics.lean`. -/
def specStmts : List Stmt := [
  ⟨"2.1", "rdfs:Resource is an instance of rdfs:Class.", [tp Resource type Class], true⟩,
  ⟨"2.2", "rdfs:Class is an instance of rdfs:Class.", [tp Class type Class], true⟩,
  ⟨"2.3", "rdfs:Literal is an instance of rdfs:Class.", [tp Literal type Class], true⟩,
  ⟨"2.3", "rdfs:Literal is a subclass of rdfs:Resource.", [tp Literal subClassOf Resource], true⟩,
  ⟨"2.4", "rdfs:Datatype is both an instance of and a subclass of rdfs:Class.",
    [tp Datatype type Class, tp Datatype subClassOf Class], true⟩,
  ⟨"2.5", "rdf:langString is an instance of rdfs:Datatype and a subclass of rdfs:Literal.",
    [tp langString type Datatype, tp langString subClassOf Literal], true⟩,
  ⟨"2.6", "rdf:HTML is an instance of rdfs:Datatype and a subclass of rdfs:Literal.",
    [tp HTML type Datatype, tp HTML subClassOf Literal], false⟩,
  ⟨"2.7", "rdf:XMLLiteral is an instance of rdfs:Datatype and a subclass of rdfs:Literal.",
    [tp XMLLiteral type Datatype, tp XMLLiteral subClassOf Literal], false⟩,
  ⟨"2.8", "rdf:Property is an instance of rdfs:Class.", [tp Property type Class], true⟩,
  ⟨"3.1", "rdfs:range is an instance of rdf:Property", [tp range type Property], true⟩,
  ⟨"3.1", "The rdfs:range of rdfs:range is the class rdfs:Class.", [tp range range Class], true⟩,
  ⟨"3.1", "The rdfs:domain of rdfs:range is the class rdf:Property.",
    [tp range domain Property], true⟩,
  ⟨"3.2", "rdfs:domain is an instance of rdf:Property", [tp domain type Property], true⟩,
  ⟨"3.2", "The rdfs:domain of rdfs:domain is the class rdf:Property.",
    [tp domain domain Property], true⟩,
  ⟨"3.2", "The rdfs:range of rdfs:domain is the class rdfs:Class.",
    [tp domain range Class], true⟩,
  ⟨"3.3", "rdf:type is an instance of rdf:Property", [tp type type Property], true⟩,
  ⟨"3.3", "The rdfs:domain of rdf:type is rdfs:Resource.", [tp type domain Resource], true⟩,
  ⟨"3.3", "The rdfs:range of rdf:type is rdfs:Class.", [tp type range Class], true⟩,
  ⟨"3.4", "The property rdfs:subClassOf is an instance of rdf:Property",
    [tp subClassOf type Property], true⟩,
  ⟨"3.4", "The rdfs:domain of rdfs:subClassOf is rdfs:Class.",
    [tp subClassOf domain Class], true⟩,
  ⟨"3.4", "The rdfs:range of rdfs:subClassOf is rdfs:Class.", [tp subClassOf range Class], true⟩,
  ⟨"3.5", "The property rdfs:subPropertyOf is an instance of rdf:Property",
    [tp subPropertyOf type Property], true⟩,
  ⟨"3.5", "The rdfs:domain of rdfs:subPropertyOf is rdf:Property.",
    [tp subPropertyOf domain Property], true⟩,
  ⟨"3.5", "The rdfs:range of rdfs:subPropertyOf is rdf:Property.",
    [tp subPropertyOf range Property], true⟩,
  ⟨"3.6", "rdfs:label is an instance of rdf:Property", [tp label type Property], true⟩,
  ⟨"3.6", "The rdfs:domain of rdfs:label is rdfs:Resource.", [tp label domain Resource], true⟩,
  ⟨"3.6", "The rdfs:range of rdfs:label is rdfs:Literal.", [tp label range Literal], true⟩,
  ⟨"3.7", "rdfs:comment is an instance of rdf:Property", [tp comment type Property], true⟩,
  ⟨"3.7", "The rdfs:domain of rdfs:comment is rdfs:Resource.",
    [tp comment domain Resource], true⟩,
  ⟨"3.7", "The rdfs:range of rdfs:comment is rdfs:Literal.", [tp comment range Literal], true⟩,
  ⟨"5.1.1", "The rdfs:Container class is a super-class of the RDF Container classes, i.e. rdf:Bag, rdf:Seq, rdf:Alt.",
    [tp Container type Class, tp Bag subClassOf Container, tp Seq subClassOf Container,
     tp Alt subClassOf Container], false⟩,
  ⟨"5.1.2", "The rdf:Bag class is the class of RDF 'Bag' containers. It is a subclass of rdfs:Container.",
    [tp Bag type Class, tp Bag subClassOf Container], false⟩,
  ⟨"5.1.3", "The rdf:Seq class is the class of RDF 'Sequence' containers. It is a subclass of rdfs:Container.",
    [tp Seq type Class, tp Seq subClassOf Container], false⟩,
  ⟨"5.1.4", "The rdf:Alt class is the class of RDF 'Alternative' containers. It is a subclass of rdfs:Container.",
    [tp Alt type Class, tp Alt subClassOf Container], false⟩,
  ⟨"5.1.5", "rdfs:ContainerMembershipProperty is a subclass of rdf:Property.",
    [tp CMP type Class, tp CMP subClassOf Property], false⟩,
  ⟨"5.1.6", "rdfs:member is an instance of rdf:Property", [tp member type Property], false⟩,
  ⟨"5.1.6", "The rdfs:domain of rdfs:member is rdfs:Resource.",
    [tp member domain Resource], false⟩,
  ⟨"5.1.6", "The rdfs:range of rdfs:member is rdfs:Resource.",
    [tp member range Resource], false⟩,
  ⟨"5.2.1", "rdf:List is an instance of rdfs:Class", [tp RList type Class], false⟩,
  ⟨"5.2.2", "rdf:first is an instance of rdf:Property", [tp first type Property], false⟩,
  ⟨"5.2.2", "The rdfs:domain of rdf:first is rdf:List.", [tp first domain RList], false⟩,
  ⟨"5.2.2", "The rdfs:range of rdf:first is rdfs:Resource.", [tp first range Resource], false⟩,
  ⟨"5.2.3", "rdf:rest is an instance of rdf:Property", [tp rest type Property], false⟩,
  ⟨"5.2.3", "The rdfs:domain of rdf:rest is rdf:List.", [tp rest domain RList], false⟩,
  ⟨"5.2.3", "The rdfs:range of rdf:rest is rdf:List.", [tp rest range RList], false⟩,
  ⟨"5.2.4", "The resource rdf:nil is an instance of rdf:List", [tp nil type RList], false⟩,
  ⟨"5.3.1", "rdf:Statement is an instance of rdfs:Class.", [tp Statement type Class], false⟩,
  ⟨"5.3.2", "rdf:subject is an instance of rdf:Property", [tp subject type Property], false⟩,
  ⟨"5.3.2", "The rdfs:domain of rdf:subject is rdf:Statement.",
    [tp subject domain Statement], false⟩,
  ⟨"5.3.2", "The rdfs:range of rdf:subject is rdfs:Resource.",
    [tp subject range Resource], false⟩,
  ⟨"5.3.3", "rdf:predicate is an instance of rdf:Property", [tp predicate type Property], false⟩,
  ⟨"5.3.3", "The rdfs:domain of rdf:predicate is rdf:Statement and the rdfs:range is rdfs:Resource.",
    [tp predicate domain Statement, tp predicate range Resource], false⟩,
  ⟨"5.3.4", "rdf:object is an instance of rdf:Property", [tp object type Property], false⟩,
  ⟨"5.3.4", "The rdfs:domain of rdf:object is rdf:Statement. The rdfs:range of rdf:object is rdfs:Resource.",
    [tp object domain Statement, tp object range Resource], false⟩,
  ⟨"5.4.1", "rdfs:seeAlso is an instance of rdf:Property", [tp seeAlso type Property], true⟩,
  ⟨"5.4.1", "The rdfs:domain of rdfs:seeAlso is rdfs:Resource. The rdfs:range of rdfs:seeAlso is rdfs:Resource.",
    [tp seeAlso domain Resource, tp seeAlso range Resource], true⟩,
  ⟨"5.4.2", "rdfs:isDefinedBy is an instance of rdf:Property", [tp isDefinedBy type Property], true⟩,
  ⟨"5.4.2", "rdfs:isDefinedBy is a subproperty of rdfs:seeAlso.",
    [tp isDefinedBy subPropertyOf seeAlso], true⟩,
  ⟨"5.4.2", "The rdfs:domain of rdfs:isDefinedBy is rdfs:Resource. The rdfs:range of rdfs:isDefinedBy is rdfs:Resource.",
    [tp isDefinedBy domain Resource, tp isDefinedBy range Resource], true⟩,
  ⟨"5.4.3", "rdf:value is an instance of rdf:Property", [tp value type Property], true⟩,
  ⟨"5.4.3", "The rdfs:domain of rdf:value is rdfs:Resource. The rdfs:range of rdf:value is rdfs:Resource.",
    [tp value domain Resource, tp value range Resource], true⟩]

/-- Statements of the closing paragraph of Section 6 about `rdf:_n`: "each of which is both a
    sub-property of rdfs:member and an instance of the class rdfs:ContainerMembershipProperty"
    (and Section 5.1.5 for n ≥ 1). -/
def specCmpStmt (n : Nat) : List Tp :=
  [tp (S.cmp n) S.type S.CMP, tp (S.cmp n) S.subPropertyOf S.member]

/-- The graph of all fixed-triple statements, with `rdf:_1 .. rdf:_k` instantiated. -/
def specGraph (k : Nat) : List Tp :=
  specStmts.flatMap Stmt.triples ++ (List.range k).flatMap (fun i => specCmpStmt (i + 1))

/-! ## Section 6 tables -/

/-- Section 6.1 "RDF classes": class name and comment, row by row. -/
def tab61 : List (N × String) := [
  (S.Resource, "The class resource, everything."),
  (S.Literal, "The class of literal values, e.g. textual strings and integers."),
  (S.langString, "The class of language-tagged string literal values."),
  (S.HTML, "The class of HTML literal values."),
  (S.XMLLiteral, "The class of XML literal values."),
  (S.Class, "The class of classes."),
  (S.Property, "The class of RDF properties."),
  (S.Datatype, "The class of RDF datatypes."),
  (S.Statement, "The class of RDF statements."),
  (S.Bag, "The class of unordered containers."),
  (S.Seq, "The class of ordered containers."),
  (S.Alt, "The class of containers of alternatives."),
  (S.Container, "The class of RDF containers."),
  (S.CMP, "The class of container membership properties, rdf:_1, rdf:_2, ..., all of which are sub-properties of 'member'."),
  (S.RList, "The class of RDF Lists.")]

/-- Section 6.2 "RDF properties": property, comment, domain, range, row by row. -/
def tab62 : List (N × String × N × N) := [
  (S.type, "The subject is an instance of a class.", S.Resource, S.Class),
  (S.subClassOf, "The subject is a subclass of a class.", S.Class, S.Class),
  (S.subPropertyOf, "The subject is a subproperty of a property.", S.Property, S.Property),
  (S.domain, "A domain of the subject property.", S.Property, S.Class),
  (S.range, "A range of the subject property.", S.Property, S.Class),
  (S.label, "A human-readable name for the subject.", S.Resource, S.Literal),
  (S.comment, "A description of the subject resource.", S.Resource, S.Literal),
  (S.member, "A member of the subject resource.", S.Resource, S.Resource),
  (S.first, "The first item in the subject RDF list.", S.RList, S.Resource),
  (S.rest, "The rest of the subject RDF list after the first item.", S.RList, S.RList),
  (S.seeAlso, "Further information about the subject resource.", S.Resource, S.Resource),
  (S.isDefinedBy, "The definition of the subject resource.", S.Resource, S.Resource),
  (S.value, "Idiomatic property used for structured values.", S.Resource, S.Resource),
  (S.subject, "The subject of the subject RDF statement.", S.Statement, S.Resource),
  (S.predicate, "The predicate of the subject RDF statement.", S.Statement, S.Resource),
  (S.object, "The object of the subject RDF statement.", S.Statement, S.Resource)]

/-- The triples a row of Table 6.1 states: the named class is an `rdfs:Class`. -/
def tab61Triples : List Tp := tab61.map fun r => tp r.1 S.type S.Class

/-- The triples the rows of Table 6.2 state: instance of `rdf:Property`, domain, range. -/
def tab62Triples : List Tp :=
  tab62.flatMap fun r => [tp r.1 S.type S.Property, tp r.1 S.domain r.2.2.1, tp r.1 S.range r.2.2.2]

end Owl2Verify.SemWeb.Full.RdfSchema
