/-!
  Owl2Verify.SemWeb.Full.DcatAp.Core

  Shared machinery for the Lean translation of **DCAT-AP 3.0** (SEMIC Recommendation, published
  2024-06-14, https://semiceu.github.io/DCAT-AP/releases/3.0.0/) and of its published SHACL
  shapes.  Core Lean 4 only.

  Contents
  1. RDF graphs (terms, triples) with IRIs written as prefixed names, and the prefix table of
     section "Used Prefixes" (`prefixes`, `expand`).
  2. A tiny regular-expression matcher for the subset of XPath regular expressions used by the
     shapes (`^`, `$`, `.`, `*`, literal characters, `\` escapes).  General regular expressions
     are a parameter (`Params.regex`); `simpleRegex` is one instance.
  3. Lexical well-formedness of datatypes: a parameter (`Params.lexOK`), with a lexical
     approximation `basicLexOK` for the XSD types used by DCAT-AP.
  4. The SHACL Core fragment used by the DCAT-AP shapes (targets by class, property shapes with
     predicate or inverse paths, `sh:minCount`, `sh:maxCount`, `sh:nodeKind`, `sh:datatype`,
     `sh:class`, `sh:node`, `sh:or`, `sh:hasValue`, `sh:pattern`, severities) with an executable
     validator following SHACL 1.0 (W3C Recommendation 2017).  Shapes that share an IRI are
     merged, as in an RDF shapes graph built from several files.

  Modelling notes
  * IRIs are strings, abbreviated with the prefixes of the document where possible; IRIs outside
    those namespaces are written in full.  IRI comparison is string equality.
  * The validator uses fuel for nested `sh:node`/`sh:or` references (8 levels by default; the
    deepest nesting in the published shapes is 3).  When fuel runs out a nested shape is taken to
    conform.
  * `sh:class` follows SHACL: the value has an `rdf:type` whose `rdfs:subClassOf*` chain *in the
    data graph* reaches the class (no RDFS entailment beyond that).
-/

namespace Owl2Verify.SemWeb.Full.DcatAp

/-! ## 1. RDF graphs -/

/-- An IRI, written as a prefixed name when its namespace is in `prefixes`, else in full. -/
abbrev IRI := String

/-- RDF terms.  Literals carry lexical form, datatype IRI and language tag ("" if none). -/
inductive Term where
  | iri (s : IRI)
  | bnode (s : String)
  | lit (lex : String) (dt : IRI) (lang : String)
  deriving DecidableEq, Repr

/-- An RDF triple. -/
structure Triple where
  s : Term
  p : IRI
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph as a finite list of triples. -/
abbrev Graph := List Triple

def rdfType : IRI := "rdf:type"
def rdfsSubClassOf : IRI := "rdfs:subClassOf"

def Term.isIri : Term → Bool | .iri _ => true | _ => false
def Term.isBnode : Term → Bool | .bnode _ => true | _ => false
def Term.isLit : Term → Bool | .lit .. => true | _ => false
def Term.lang : Term → String | .lit _ _ l => l | _ => ""

/-- Triple with IRI subject and object. -/
def tr (s p o : String) : Triple := ⟨.iri s, p, .iri o⟩
/-- Typing triple `s rdf:type c`. -/
def ty (s c : String) : Triple := ⟨.iri s, rdfType, .iri c⟩
/-- Triple with a literal object. -/
def tl (s p : String) (o : Term) : Triple := ⟨.iri s, p, o⟩
/-- Typed literal. -/
def lt (lex dt : String) : Term := .lit lex dt ""
/-- Language-tagged string. -/
def ls (lex lang : String) : Term := .lit lex "rdf:langString" lang

namespace Graph
/-- Objects of `s p ?o`. -/
def objs (g : Graph) (s : Term) (p : IRI) : List Term :=
  g.filterMap fun t => if t.s == s && t.p == p then some t.o else none
/-- Subjects of `?s p o`. -/
def subjs (g : Graph) (p : IRI) (o : Term) : List Term :=
  g.filterMap fun t => if t.o == o && t.p == p then some t.s else none
/-- `s rdf:type c` is in the graph (explicit typing, no inference). -/
def isA (g : Graph) (s : Term) (c : IRI) : Bool := g.contains ⟨s, rdfType, .iri c⟩
/-- All nodes explicitly typed with `c`. -/
def instancesOf (g : Graph) (c : IRI) : List Term :=
  (g.filterMap fun t => if t.p == rdfType && t.o == .iri c then some t.s else none).eraseDups
end Graph

/-- Section "Used Prefixes": the 17 prefixes of the document. -/
def prefixes : List (String × String) :=
  [("adms", "http://www.w3.org/ns/adms#"), ("dcat", "http://www.w3.org/ns/dcat#"),
   ("dcatap", "http://data.europa.eu/r5r/"), ("dct", "http://purl.org/dc/terms/"),
   ("dctype", "http://purl.org/dc/dcmitype/"), ("foaf", "http://xmlns.com/foaf/0.1/"),
   ("locn", "http://www.w3.org/ns/locn#"), ("odrl", "http://www.w3.org/ns/odrl/2/"),
   ("owl", "http://www.w3.org/2002/07/owl#"), ("prov", "http://www.w3.org/ns/prov#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("skos", "http://www.w3.org/2004/02/skos/core#"), ("spdx", "http://spdx.org/rdf/terms#"),
   ("time", "http://www.w3.org/2006/time#"), ("vcard", "http://www.w3.org/2006/vcard/ns#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#")]

/-- Split a character list at the first `:`. -/
def splitColon : List Char → Option (List Char × List Char)
  | [] => none
  | ':' :: rest => some ([], rest)
  | c :: rest => (splitColon rest).map fun (a, b) => (c :: a, b)

/-- Expand a prefixed name with `prefixes`; anything else is returned unchanged. -/
def expand (s : IRI) : String :=
  match splitColon s.toList with
  | some (p, loc) =>
      match prefixes.lookup (String.ofList p) with
      | some ns => ns ++ String.ofList loc
      | none => s
  | none => s

theorem prefixes_count : prefixes.length = 17 := by decide

/-! ## 2. Regular expressions (subset) -/

/-- An atom of the regular-expression subset: a character or `.`. -/
inductive RAtom where
  | ch (c : Char)
  | any
  deriving DecidableEq, Repr

def RAtom.ok : RAtom → Char → Bool
  | .ch c, d => c == d
  | .any, _ => true

/-- One item: an atom, or an atom under `*`. -/
inductive RItem where
  | one (a : RAtom)
  | star (a : RAtom)
  deriving DecidableEq, Repr

def atomOf (c : Char) : RAtom := if c == '.' then .any else .ch c

/-- Parse the body of a pattern (without anchors). -/
def parseItems : List Char → List RItem
  | [] => []
  | '\\' :: c :: '*' :: rest => .star (.ch c) :: parseItems rest
  | '\\' :: c :: rest => .one (.ch c) :: parseItems rest
  | c :: '*' :: rest => .star (atomOf c) :: parseItems rest
  | c :: rest => .one (atomOf c) :: parseItems rest

/-- Greedy-free star: try the continuation `k` at every split. -/
def starMatch (ok : Char → Bool) (k : List Char → Bool) : List Char → Bool
  | [] => k []
  | c :: cs => k (c :: cs) || (ok c && starMatch ok k cs)

/-- Match the items at the start of the input; `endAnch` requires the input to be consumed. -/
def matchHere (endAnch : Bool) : List RItem → List Char → Bool
  | [], s => !endAnch || s.isEmpty
  | .star a :: rest, s => starMatch a.ok (matchHere endAnch rest) s
  | .one a :: rest, c :: cs => a.ok c && matchHere endAnch rest cs
  | .one _ :: _, [] => false

/-- Unanchored search: try every suffix. -/
def searchFrom (endAnch : Bool) (items : List RItem) : List Char → Bool
  | [] => matchHere endAnch items []
  | c :: cs => matchHere endAnch items (c :: cs) || searchFrom endAnch items cs

/-- Drop a final `$`, reporting whether it was there. -/
def dropDollar (cs : List Char) : List Char × Bool :=
  match cs.reverse with
  | '$' :: r => (r.reverse, true)
  | _ => (cs, false)

/-- The regular-expression subset: `^` anchors at the start, `$` at the end, `.` is any
    character, `x*` repetition, `\x` a literal `x`.  This is an instance of the parameter
    `Params.regex`, sufficient for the three patterns of the published shapes. -/
def simpleRegex (pat s : String) : Bool :=
  match pat.toList with
  | '^' :: body => let (b, e) := dropDollar body; matchHere e (parseItems b) s.toList
  | body => let (b, e) := dropDollar body; searchFrom e (parseItems b) s.toList

example : simpleRegex "^https://sws.geonames.org" "https://sws.geonames.org/734077" = true := by
  decide
example : simpleRegex "^https://sws.geonames.org" "https://www.geonames.org/390903" = false := by
  decide
example : simpleRegex "^http.*://www.iana.org/assignments/media-types/"
    "https://www.iana.org/assignments/media-types/text/csv" = true := by decide
example : simpleRegex "b.d$" "abcd" = true := by decide
example : simpleRegex "b.d$" "abcde" = false := by decide

/-! ## 3. Lexical forms (parameter and approximation) -/

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isHex (c : Char) : Bool := isDigit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
def allDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all isDigit

/-- `YYYY-MM-DD` (no time zone). -/
def dateShape : List Char → Bool
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
      [y1, y2, y3, y4, m1, m2, d1, d2].all isDigit
  | _ => false

/-- `YYYY-MM-DDThh:mm:ss` followed by anything (fractions, zone). -/
def dateTimeShape : List Char → Bool
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: 'T' :: h1 :: h2 :: ':' ::
      n1 :: n2 :: ':' :: s1 :: s2 :: _ =>
      [y1, y2, y3, y4, m1, m2, d1, d2, h1, h2, n1, n2, s1, s2].all isDigit
  | _ => false

/-- A lexical approximation of the XSD datatypes used by DCAT-AP (`xsd:date`, `xsd:dateTime`,
    `xsd:gYear`, `xsd:gYearMonth`, `xsd:decimal`, `xsd:nonNegativeInteger`, `xsd:hexBinary`,
    `xsd:duration`); other datatypes are accepted.  Ranges of days and months, time zones and
    the full duration grammar are not checked: modelling note, the real lexical spaces are
    delegated to XML Schema 1.1 Part 2 through `Params.lexOK`. -/
def basicLexOK (dt lex : String) : Bool :=
  let cs := lex.toList
  if dt == "xsd:date" then dateShape cs
  else if dt == "xsd:dateTime" then dateTimeShape cs
  else if dt == "xsd:gYear" then cs.length == 4 && allDigits cs
  else if dt == "xsd:gYearMonth" then
    (match cs with
     | [y1, y2, y3, y4, '-', m1, m2] => [y1, y2, y3, y4, m1, m2].all isDigit
     | _ => false)
  else if dt == "xsd:nonNegativeInteger" then allDigits cs
  else if dt == "xsd:decimal" then
    (let body := match cs with | '-' :: r => r | '+' :: r => r | r => r
     !body.isEmpty && body.all (fun c => isDigit c || c == '.') && (body.filter (· == '.')).length ≤ 1
       && body.any isDigit)
  else if dt == "xsd:hexBinary" then cs.all isHex && cs.length % 2 == 0
  else if dt == "xsd:duration" then
    (match cs with | 'P' :: r => !r.isEmpty | '-' :: 'P' :: r => !r.isEmpty | _ => false)
  else true

example : basicLexOK "xsd:date" "2023-03-21" = true := by decide
example : basicLexOK "xsd:date" "2023-3-21" = false := by decide
example : basicLexOK "xsd:hexBinary" "0aFF" = true := by decide

/-- The parameters delegated to other specifications. -/
structure Params where
  /-- Lexical-space membership of a literal for a datatype (XML Schema 1.1 Part 2). -/
  lexOK : IRI → String → Bool
  /-- XPath/XQuery regular-expression matching (`fn:matches` without flags). -/
  regex : String → String → Bool

/-- The instance used in the checks: lexical approximation and the regex subset. -/
def basicParams : Params := ⟨basicLexOK, simpleRegex⟩

/-! ## 4. SHACL Core fragment -/

/-- `sh:nodeKind` values. -/
inductive NodeKind where
  | iri | blankNode | literal | blankNodeOrIRI | blankNodeOrLiteral | iriOrLiteral
  deriving DecidableEq, Repr

def NodeKind.ok : NodeKind → Term → Bool
  | .iri, t => t.isIri
  | .blankNode, t => t.isBnode
  | .literal, t => t.isLit
  | .blankNodeOrIRI, t => t.isBnode || t.isIri
  | .blankNodeOrLiteral, t => t.isBnode || t.isLit
  | .iriOrLiteral, t => t.isIri || t.isLit

/-- `sh:severity` values (default `sh:Violation`). -/
inductive Severity where
  | violation | warning | info
  deriving DecidableEq, Repr

/-- Property paths used by the shapes: a predicate or `sh:inversePath` of a predicate. -/
inductive Path where
  | pred (p : IRI)
  | inv (p : IRI)
  deriving DecidableEq, Repr

/-- A shape: node shape when `path = none`, property shape otherwise.  Every list field holds
    the values of one SHACL parameter (each value is a separate constraint).  Shapes are numbered
    (`id`, shared across files for named shapes, whose IRI fragment is kept in `name`): the
    numbering is a modelling device so that the kernel can compare identifiers quickly.  `ignored` lists
    predicates in the `sh:` namespace that are not SHACL terms (a SHACL processor ignores
    them); `doc` is the `rdfs:seeAlso` link to the row of the document, where the shapes give
    one. -/
structure Shape where
  id : Nat
  name : String := ""
  targetClass : List IRI := []
  path : Option Path := none
  property : List Nat := []
  nodeKind : Option NodeKind := none
  datatype : List IRI := []
  class_ : List IRI := []
  node : List Nat := []
  or_ : List (List Nat) := []
  hasValue : List Term := []
  pattern : List String := []
  minCount : Option Nat := none
  maxCount : Option Nat := none
  severity : Severity := .violation
  closed : Bool := false
  ignored : List IRI := []
  doc : String := ""
  deriving Repr

/-- A shapes graph: the shapes of one or more files. -/
abbrev ShapesGraph := List Shape

/-- A validation result (SHACL 3.6). -/
structure Result where
  focus : Term
  path : Option Path
  value : Option Term
  component : String
  source : Nat
  severity : Severity
  deriving DecidableEq, Repr

/-- Reflexive-transitive `rdfs:subClassOf` closure in the data graph, with fuel. -/
def superClasses (g : Graph) : Nat → Term → List Term
  | 0, t => [t]
  | n + 1, t => t :: (g.objs t rdfsSubClassOf).flatMap (superClasses g n)

/-- SHACL instance (SHACL 1.0, 2.1.3.1 "SHACL instance"): some `rdf:type` of `v` has `c` among
    its `rdfs:subClassOf*` super-classes in the data graph. -/
def isInstance (g : Graph) (v : Term) (c : IRI) : Bool :=
  (g.objs v rdfType).any fun t => (superClasses g g.length t).contains (.iri c)

/-- Value nodes of a path. -/
def pathValues (g : Graph) (f : Term) : Path → List Term
  | .pred p => (g.objs f p).eraseDups
  | .inv p => (g.subjs p f).eraseDups

/-- The shapes with a given identifier (several when files share an IRI: merged). -/
def lookup (S : ShapesGraph) (i : Nat) : List Shape := S.filter (·.id == i)

/-- `sh:datatype` (SHACL 4.1.2): a literal with that datatype and a well-formed lexical form. -/
def datatypeOK (P : Params) (d : IRI) : Term → Bool
  | .lit lex dt _ => dt == d && P.lexOK d lex
  | _ => false

/-- `sh:pattern` (SHACL 4.4.3): not a blank node, and the string form matches. -/
def patternOK (P : Params) (pat : String) : Term → Bool
  | .iri s => P.regex pat (expand s)
  | .lit lex _ _ => P.regex pat lex
  | .bnode _ => false

/-- Results of validating focus node `f` against shape `sh` (SHACL 3.4, 4.x), with fuel for
    nested shapes.  Constraint components are named as in SHACL. -/
def shapeResults (P : Params) (S : ShapesGraph) (g : Graph) : Nat → Term → Shape → List Result
  | 0, _, _ => []
  | n + 1, f, sh =>
    let vs := match sh.path with
      | none => [f]
      | some p => pathValues g f p
    let mk := fun (comp : String) (v : Option Term) =>
      ({ focus := f, path := sh.path, value := v, component := comp, source := sh.id,
         severity := sh.severity } : Result)
    let conforms := fun (v : Term) (r : Nat) =>
      (lookup S r).all fun s' => (shapeResults P S g n v s').isEmpty
    let card :=
      (match sh.path, sh.minCount with
       | some _, some m => if vs.length < m then [mk "sh:MinCountConstraintComponent" none] else []
       | _, _ => []) ++
      (match sh.path, sh.maxCount with
       | some _, some m => if vs.length > m then [mk "sh:MaxCountConstraintComponent" none] else []
       | _, _ => [])
    let perValue := vs.flatMap fun v =>
      (match sh.nodeKind with
       | some k => if k.ok v then [] else [mk "sh:NodeKindConstraintComponent" (some v)]
       | none => []) ++
      (sh.datatype.filterMap fun d =>
        if datatypeOK P d v then none else some (mk "sh:DatatypeConstraintComponent" (some v))) ++
      (sh.class_.filterMap fun c =>
        if isInstance g v c then none else some (mk "sh:ClassConstraintComponent" (some v))) ++
      (sh.node.filterMap fun r =>
        if conforms v r then none else some (mk "sh:NodeConstraintComponent" (some v))) ++
      (sh.or_.filterMap fun l =>
        if l.any (conforms v) then none else some (mk "sh:OrConstraintComponent" (some v))) ++
      (sh.pattern.filterMap fun pt =>
        if patternOK P pt v then none else some (mk "sh:PatternConstraintComponent" (some v)))
    let hv := sh.hasValue.filterMap fun h =>
      if vs.contains h then none else some (mk "sh:HasValueConstraintComponent" none)
    let props := sh.property.flatMap fun r =>
      (lookup S r).flatMap fun ps => shapeResults P S g n f ps
    card ++ perValue ++ hv ++ props

/-- Focus nodes of `sh:targetClass` (SHACL 2.1.3.3): SHACL instances of the target classes
    among the subjects of `rdf:type` triples. -/
def focusNodes (g : Graph) (sh : Shape) : List Term :=
  let typed := (g.filterMap fun t => if t.p == rdfType then some t.s else none).eraseDups
  sh.targetClass.flatMap fun c => typed.filter fun v => isInstance g v c

/-- Identifiers of shapes that have a target. -/
def targetedIds (S : ShapesGraph) : List Nat :=
  ((S.filter fun s => !s.targetClass.isEmpty).map (·.id)).eraseDups

/-- The validation report (SHACL 3.6): for every targeted shape (merged by identifier) and every
    focus node of it, the results of validating the node against all records of that shape. -/
def validateN (P : Params) (S : ShapesGraph) (g : Graph) (fuel : Nat) : List Result :=
  (targetedIds S).flatMap fun i =>
    let rs := lookup S i
    (rs.flatMap (focusNodes g)).eraseDups.flatMap fun f => rs.flatMap (shapeResults P S g fuel f)

/-- Validation with 8 levels of fuel. -/
def validate (P : Params) (S : ShapesGraph) (g : Graph) : List Result := validateN P S g 8

/-- Conformance (SHACL 3.6.2 `sh:conforms`): no result of any severity. -/
def conforms (P : Params) (S : ShapesGraph) (g : Graph) : Bool := (validate P S g).isEmpty

/-- Only the results of severity `sh:Violation`. -/
def violations (P : Params) (S : ShapesGraph) (g : Graph) : List Result :=
  (validate P S g).filter (·.severity == .violation)

/-- A property shape without any constraint parameter produces no result, whatever the data
    (SHACL 2.1: shapes have constraints only through constraint parameters). -/
theorem noConstraint_noResults (P : Params) (S : ShapesGraph) (g : Graph) (n : Nat) (f : Term)
    (sh : Shape) (h1 : sh.minCount = none) (h2 : sh.maxCount = none) (h3 : sh.nodeKind = none)
    (h4 : sh.datatype = []) (h5 : sh.class_ = []) (h6 : sh.node = []) (h7 : sh.or_ = [])
    (h8 : sh.pattern = []) (h9 : sh.hasValue = []) (h10 : sh.property = []) :
    shapeResults P S g n f sh = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [shapeResults, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    cases sh.path <;> simp

/-! Small sanity checks of the validator. -/

private def tShape : ShapesGraph :=
  [{ id := 1, targetClass := ["ex:C"], property := [2] },
   { id := 2, path := some (.pred "ex:p"), minCount := some 1, maxCount := some 1,
     nodeKind := some .literal }]

example : (validate basicParams tShape [ty "a" "ex:C", tl "a" "ex:p" (lt "1" "xsd:string")]).length
    = 0 := by decide
example : (validate basicParams tShape [ty "a" "ex:C"]).map (·.component)
    = ["sh:MinCountConstraintComponent"] := by decide
example : (validate basicParams tShape [ty "a" "ex:C", tr "a" "ex:p" "b"]).map (·.component)
    = ["sh:NodeKindConstraintComponent"] := by decide
/-- Merging: a second record of `P` adds a constraint. -/
example : (validate basicParams (tShape ++ [{ id := 2, path := some (.pred "ex:p"), datatype := ["xsd:date"] }])
    [ty "a" "ex:C", tl "a" "ex:p" (lt "1" "xsd:string")]).map (·.component)
    = ["sh:DatatypeConstraintComponent"] := by decide
/-- `sh:class` uses `rdfs:subClassOf` triples of the data graph. -/
example : isInstance [ty "a" "ex:D", tr "ex:D" "rdfs:subClassOf" "ex:C"] (.iri "a") "ex:C" = true := by
  decide

end Owl2Verify.SemWeb.Full.DcatAp
