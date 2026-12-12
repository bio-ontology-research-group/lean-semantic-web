import Owl2Verify.SemWeb.Full.OrgDcat.Core

/-!
  Owl2Verify.SemWeb.Full.OrgDcat.Check
  Validation machinery shared by the ORG and DCAT parts: datatype oracle (a PARAMETER),
  constraint reading of class expressions over graphs, generic checks derived from an
  `Ontology`, and the generic notions of conformance and profile.

  Modelling note.  The vocabularies state domains, ranges, cardinalities and keys as OWL
  axioms, which under OWL semantics are ENTAILMENTS (e.g. a domain axiom types the subject)
  and never "violations".  The task asks for the prose usage constraints as checks over RDF
  graphs, so this file gives the closed-world "constraint reading": a domain/range axiom is
  checked against the explicit typing of the graph closed under subclass, subproperty, inverse,
  chain and similar rules but NOT under domain/range inference (`closureNoDR`).  Both readings
  are available: `closure` (entailment) and `checkAll` (constraint).
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat

/-! ## Datatype oracle (parameter) -/

/-- PARAMETER.  The datatype map of the specifications (XML Schema value spaces) is delegated
    to [XMLSCHEMA11-2].  `isDatatype c` says that `c` names a datatype (so that its members are
    literals); `inSpace l c` says that the literal term `l` belongs to the value space of `c`. -/
structure Datatypes where
  isDatatype : IRI → Bool
  inSpace : Term → IRI → Bool
  /-- Classes whose instances need not be explicitly typed (external classes such as
      `foaf:Agent`, whose typing the specifications' examples leave implicit): a non-literal
      satisfies such a class. -/
  implicitOk : IRI → Bool
  /-- Classes (not datatypes) that the specification says admit literal members, and which
      literals.  Under the RDF-based semantics a class extension may contain literals; the
      constraint reading below excludes literals from a non-datatype class unless the text says
      otherwise (second correction pass: DCAT 6.16.1, `locn:Geometry` "allows for any type of
      geometry specification. E.g., the geometry could be encoded by a literal").  Default: none. -/
  literalOk : IRI → Term → Bool := fun _ _ => false

private def isDecimalLex (s : String) : Bool :=
  let cs := s.toList
  let cs := match cs with
    | '+' :: r => r
    | '-' :: r => r
    | r => r
  let sp := cs.span Char.isDigit
  match sp.2 with
  | [] => !sp.1.isEmpty
  | '.' :: fr => (!sp.1.isEmpty || !fr.isEmpty) && fr.all Char.isDigit
  | _ => false

private def isHexLower (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

private def isHexAny (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- A small lexical approximation of the datatype map, sufficient for the specifications'
    examples (SIMPLIFIED: lexical forms of dates, durations and doubles are not validated, only
    the datatype IRI is compared; `xsd:decimal`, `xsd:nonNegativeInteger`, `xsd:hexBinary` are
    checked lexically). -/
def basicDatatypes : Datatypes where
  implicitOk _ := false
  isDatatype c := ["rdfs:Literal", "xsd:string", "xsd:decimal", "xsd:double", "xsd:integer",
    "xsd:nonNegativeInteger", "xsd:duration", "xsd:hexBinary", "xsd:date", "xsd:dateTime",
    "xsd:gYear", "xsd:gYearMonth", "xsd:anyURI"].contains c
  inSpace l c := match l with
    | .lit lex dt lang =>
      match c with
      | "rdfs:Literal" => true
      | "xsd:string" => dt == "xsd:string" && lang == ""
      | "xsd:decimal" =>
          ["xsd:decimal", "xsd:integer", "xsd:nonNegativeInteger"].contains dt && isDecimalLex lex
      | "xsd:double" => dt == "xsd:double"
      | "xsd:integer" => ["xsd:integer", "xsd:nonNegativeInteger"].contains dt && isDecimalLex lex
      | "xsd:nonNegativeInteger" =>
          ["xsd:integer", "xsd:nonNegativeInteger"].contains dt && !lex.isEmpty &&
            lex.all Char.isDigit
      | "xsd:duration" => dt == "xsd:duration" && lex.startsWith "P"
      | "xsd:hexBinary" => dt == "xsd:hexBinary" && lex.length % 2 == 0 && lex.all isHexAny
      | "xsd:date" => dt == "xsd:date"
      | "xsd:dateTime" => dt == "xsd:dateTime"
      | "xsd:gYear" => dt == "xsd:gYear"
      | "xsd:gYearMonth" => dt == "xsd:gYearMonth"
      | "xsd:anyURI" => dt == "xsd:anyURI"
      | _ => false
    | _ => false

/-- Lowercase hexadecimal lexical form (used for `spdx:checksumValue`). -/
def isLowerHex (s : String) : Bool := !s.isEmpty && s.length % 2 == 0 && s.toList.all isHexLower

/-! ## Constraint reading of class expressions -/

/-- Remove duplicates, keeping first occurrences. -/
def dedup {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Constraint reading of a class expression on a term `x` in graph `g` (which should be a
    closure).  A named class that is a datatype holds of literals in its value space; any other
    named class holds of non-literals explicitly typed, and of the literals the oracle's
    `literalOk` admits for it; `rdfs:Resource` holds of everything. -/
def ClassExpr.holds (D : Datatypes) (g : Graph) : ClassExpr → Term → Bool
  | .named c, x =>
      if c == "rdfs:Resource" then true
      else if D.isDatatype c then x.isLit && D.inSpace x c
      else if x.isLit then D.literalOk c x
      else D.implicitOk c || g.isA x c
  | .union a b, x => a.holds D g x || b.holds D g x
  | .inter a b, x => a.holds D g x && b.holds D g x
  | .allValuesFrom p c, x => (g.objs x p).all (fun y => c.holds D g y)
  | .card p n, x => (dedup (g.objs x p)).length == n

/-- A reported violation. -/
structure Violation where
  kind : String
  subject : Term
  detail : String
  deriving DecidableEq, Repr

/-- Domain and range axioms as constraints: every triple whose predicate has a stated domain
    (range) must have a subject (object) satisfying it in the explicitly typed closure. -/
def checkDomainRangeOn (D : Datatypes) (o : Ontology) (cl : Graph) : List Violation :=
  o.flatMap fun ax => match ax with
    | .domain p e => cl.filterMap fun t =>
        if t.p == p && !(e.holds D cl t.s) then some ⟨"domain", t.s, p⟩ else none
    | .range p e => cl.filterMap fun t =>
        if t.p == p && !(e.holds D cl t.o) then some ⟨"range", t.o, p⟩ else none
    | _ => []

def checkDomainRange (D : Datatypes) (o : Ontology) (g : Graph) : List Violation :=
  checkDomainRangeOn D o (closureNoDR o g)

/-- `subClassOf`/`equivClass` axioms with a non-named right-hand side (restrictions) as
    constraints on the instances of the left-hand class. -/
def checkClassRestrictionsOn (D : Datatypes) (o : Ontology) (cl : Graph) : List Violation :=
  let chk (c : IRI) (e : ClassExpr) : List Violation :=
    (cl.filterMap fun t =>
      if t.p == rdfType && t.o == .iri c && !(e.holds D cl t.s) then
        some ⟨"restriction", t.s, c⟩ else none)
  o.flatMap fun ax => match ax with
    | .subClassOf c e => match e with
        | .named _ => []
        | _ => chk c e
    | .equivClass c e => match e with
        | .named _ => []
        | _ => chk c e
    | _ => []

def checkClassRestrictions (D : Datatypes) (o : Ontology) (g : Graph) : List Violation :=
  checkClassRestrictionsOn D o (closureNoDR o g)

/-- Functional properties: distinct values for one subject are reported (under OWL they would
    entail `owl:sameAs`; here distinct names are reported). -/
def checkFunctionalOn (o : Ontology) (cl : Graph) : List Violation :=
  o.flatMap fun ax => match ax with
    | .functional p => cl.filterMap fun t =>
        if t.p == p && (dedup (cl.objs t.s p)).length > 1 then some ⟨"functional", t.s, p⟩ else none
    | _ => []

def checkFunctional (o : Ontology) (g : Graph) : List Violation :=
  checkFunctionalOn o (closureNoDR o g)

/-- Inverse functional properties: distinct subjects sharing one value are reported. -/
def checkInverseFunctionalOn (o : Ontology) (cl : Graph) : List Violation :=
  o.flatMap fun ax => match ax with
    | .inverseFunctional p => cl.filterMap fun t =>
        if t.p == p && (dedup (cl.subjs p t.o)).length > 1 then some ⟨"inverseFunctional", t.o, p⟩
        else none
    | _ => []

def checkInverseFunctional (o : Ontology) (g : Graph) : List Violation :=
  checkInverseFunctionalOn o (closureNoDR o g)

/-- Keys: two distinct IRI-named instances of the class sharing a value of every key property. -/
def checkKeysOn (o : Ontology) (cl : Graph) : List Violation :=
  o.flatMap fun ax => match ax with
    | .hasKey c ps =>
        let xs := dedup (cl.subjs rdfType (.iri c))
        xs.flatMap fun x => xs.filterMap fun y =>
          if x != y && !x.isBnode && !y.isBnode &&
              ps.all (fun p => (cl.objs x p).any (fun v => (cl.objs y p).contains v))
          then some ⟨"key", x, c⟩ else none
    | _ => []

def checkKeys (o : Ontology) (g : Graph) : List Violation :=
  checkKeysOn o (closureNoDR o g)

/-- Disjointness: a term typed in two disjoint classes. -/
def checkDisjointOn (o : Ontology) (cl : Graph) : List Violation :=
  o.flatMap fun ax => match ax with
    | .disjointClasses c d => (cl.subjs rdfType (.iri c)).filterMap fun x =>
        if cl.isA x d then some ⟨"disjoint", x, c ++ "/" ++ d⟩ else none
    | _ => []

def checkDisjoint (o : Ontology) (g : Graph) : List Violation :=
  checkDisjointOn o (closureNoDR o g)

/-- All generic checks. -/
def checkAll (D : Datatypes) (o : Ontology) (g : Graph) : List Violation :=
  let cl := closureNoDR o g
  checkDomainRangeOn D o cl ++ checkClassRestrictionsOn D o cl ++ checkFunctionalOn o cl ++
    checkInverseFunctionalOn o cl ++ checkKeysOn o cl ++ checkDisjointOn o cl

/-! ## Conformance and profiles (generic) -/

/-- Conformance clause "uses terms ... in a way consistent with their semantics as declared"
    (ORG §3 item 1; DCAT §4 "All classes and properties defined in DCAT are used in a way
    consistent with the semantics declared"): the graph has a model together with the
    vocabulary axioms.  The other clauses are judgements ("could reasonably be used",
    "access to data is organized into datasets ...") that have no formal content and are not
    modelled. -/
def Conformant (o : Ontology) (g : Graph) : Prop := Consistent o g

/-- A profile adds constraints to the vocabulary (ORG §3, DCAT §4): extra axioms (sub-classes,
    sub-properties, new terms, cardinalities), a minimum set of required terms, and controlled
    value sets for properties.  Access-mechanism requirements are not data and not modelled. -/
structure Profile where
  extraAxioms : Ontology
  requiredTerms : List IRI
  allowedValues : IRI → Option (List Term)

/-- A graph conforms to a profile: consistent with the vocabulary plus extra axioms, uses all
    required terms (as predicate or class), and all values of a controlled property lie in the
    allowed set. -/
def Profile.Conforms (P : Profile) (o : Ontology) (g : Graph) : Prop :=
  Conformant (o ++ P.extraAxioms) g
  ∧ (∀ r ∈ P.requiredTerms, ∃ t ∈ g, t.p = r ∨ (t.p = rdfType ∧ t.o = .iri r))
  ∧ (∀ t ∈ g, ∀ vs, P.allowedValues t.p = some vs → t.o ∈ vs)

theorem models_append_left {α : Type} (I : Interp α) (o o' : Ontology)
    (h : Models (o ++ o') I) : Models o I :=
  fun ax hax => h ax (List.mem_append_left _ hax)

/-- "A data catalog that conforms to the profile also conforms to DCAT" (DCAT §4); likewise for
    ORG profiles: a profile only adds constraints. -/
theorem Profile.conforms_base (P : Profile) (o : Ontology) (g : Graph) :
    P.Conforms o g → Conformant o g := by
  intro ⟨⟨α, I, hm, hg⟩, _, _⟩
  exact ⟨α, I, models_append_left I o _ hm, hg⟩

end Owl2Verify.SemWeb.Full.OrgDcat
