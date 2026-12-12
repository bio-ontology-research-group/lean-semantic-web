/-!
  Owl2Verify.SemWeb.Full.Rml.Rdf

  Lean translation of the RML family of specifications (W3C Knowledge Graph Construction
  Community Group), part 1: the RDF data model as RML-Core uses it, the RML vocabulary of all
  five modules as data, string helpers, the n-ary Cartesian product (RML-Core §13), string
  templates (RML-Core §7.1.3) and the IRI-safe / URI-safe versions of a string (§8.3.1).

  Sources (saved under `semweb-audit-scratch/full/rml/src/`):
  * RML-Core, Draft Community Group Report 16 March 2026 (`rml-core.html`);
  * RML-IO, Draft Community Group Report 16 March 2026 (`rml-io.html`);
  * RML-CC, Draft Community Group Report 25 February 2025 (`rml-cc.html`);
  * RML-FNML, Draft Community Group Report 07 December 2026 (`rml-fnml.html`);
  * RML-star, Draft Community Group Report 10 May 2023 (`rml-star.html`);
  * RML (rml.io) Unofficial Draft 20 June 2024, v1.1.2, for comparison (`rml-original.html`).

  The RFC 3987 `ucschar`/`iunreserved` table and the percent-encoding helper are copied (not
  imported) from `Owl2Verify/SemWeb/Full/R2rml/Core.lean`.
-/

namespace Owl2Verify.SemWeb.Full.Rml

/-! ## String helpers (kernel-reducible, copied from the R2RML translation) -/

def strStartsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList
def strEndsWith (s p : String) : Bool := p.toList.reverse.isPrefixOf s.toList.reverse

/-- Split a character list at every occurrence of `sep`. -/
def splitChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitChar sep cs with
    | [] => [[c]]
    | hd :: tl => if c = sep then [] :: hd :: tl else (c :: hd) :: tl

/-- Order-preserving duplicate removal: first occurrence kept. -/
def nub {α : Type} [DecidableEq α] : List α → List α → List α
  | [], _ => []
  | a :: as, seen => if a ∈ seen then nub as seen else a :: nub as (a :: seen)

def nub' {α : Type} [DecidableEq α] (l : List α) : List α := nub l []

/-! ## §14.1 RDF terminology (RDF 1.1 Concepts), extended with quoted triples (RML-star) -/

/-- RML-Core §8 "An RDF term is either an IRI, a blank node, or a literal."  Literals are RDF
    1.1 literals: a lexical form, a datatype IRI and, for `rdf:langString`, a language tag.
    The constructor `quoted` is the RDF-star *quoted triple* (RML-star §2.1, [RDF-star]); it is
    never produced by RML-Core term maps, only by star maps (RML-star §4). -/
inductive Term where
  | iri (s : String)
  | bnode (id : String)
  | lit (lex : String) (dt : String) (lang : Option String)
  | quoted (s p o : Term)
  deriving DecidableEq, Repr, Inhabited

def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNs : String := "http://www.w3.org/2000/01/rdf-schema#"
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
/-- RML-Core §3.2: "uses namespace IRI: http://w3id.org/rml/". -/
def rmlNs : String := "http://w3id.org/rml/"
def rdf (l : String) : String := rdfNs ++ l
def xsd (l : String) : String := xsdNs ++ l
def rml (l : String) : String := rmlNs ++ l
def rdfType : String := rdf "type"

namespace Term
def isIRI : Term → Bool | .iri _ => true | _ => false
def isBNode : Term → Bool | .bnode _ => true | _ => false
def isLiteral : Term → Bool | .lit .. => true | _ => false
def isQuoted : Term → Bool | .quoted .. => true | _ => false
/-- A simple literal (`xsd:string`). -/
def str (s : String) : Term := .lit s (xsd "string") none
/-- A language-tagged string (`rdf:langString`). -/
def langStr (s tag : String) : Term := .lit s (rdf "langString") (some tag)
def typed (s dt : String) : Term := .lit s dt none
/-- No quoted triple occurs anywhere in the term (plain RDF 1.1 term). -/
def isPlainRdf : Term → Bool
  | .quoted .. => false
  | _ => true
end Term

/-- §14.1 RDF triple (subject, predicate, object). -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr

/-- §14.1 RDF graph: a set of triples, as a duplicate-free list (§12.1.1 "RDF graphs MUST NOT
    contain duplicate triples"). -/
abbrev Graph := List Triple

/-- Insert with set semantics (§12.1.1 "Adding multiple identical triples to the same graph has
    the same effect as adding it once"). -/
def Graph.insert (g : Graph) (t : Triple) : Graph := if t ∈ g then g else g ++ [t]

theorem Graph.insert_idem (g : Graph) (t : Triple) : (g.insert t).insert t = g.insert t := by
  unfold Graph.insert
  by_cases h : t ∈ g
  · simp [h]
  · simp [h]

theorem Graph.insert_ne_nil (g : Graph) (t : Triple) : g.insert t ≠ [] := by
  unfold Graph.insert
  by_cases h : t ∈ g
  · simp only [h, ite_true]; intro hg; subst hg; simp at h
  · simp [h]

/-- §14.1 RDF dataset: a default graph and named graphs.  RML-Core §10: graph names are IRIs
    ("IRI-named named graphs") or blank nodes ("blank node named named graphs").
    §10.1 Scope of blank nodes: blank node identifiers are local to one graph; keeping each
    graph as its own triple list realises that scoping. -/
structure Dataset where
  dflt : Graph
  named : List (Term × Graph)
  deriving Repr

def Dataset.empty : Dataset := ⟨[], []⟩

/-- Add to named graph `n`, creating it first if it does not yet exist (§12.1.1 step 4). -/
def addNamed : List (Term × Graph) → Term → Triple → List (Term × Graph)
  | [], n, t => [(n, [t])]
  | (m, g) :: rest, n, t => if m = n then (m, g.insert t) :: rest else (m, g) :: addNamed rest n t

def Dataset.addDefault (d : Dataset) (t : Triple) : Dataset := { d with dflt := d.dflt.insert t }
def Dataset.addToNamed (d : Dataset) (n : Term) (t : Triple) : Dataset :=
  { d with named := addNamed d.named n t }

/-- Every named graph of the dataset is non-empty (§12 note: "RML cannot generate such output
    datasets" with empty named graphs). -/
def Dataset.NoEmptyNamed (d : Dataset) : Prop := ∀ p ∈ d.named, p.2 ≠ []

theorem addNamed_noEmpty (l : List (Term × Graph)) (n : Term) (t : Triple)
    (h : ∀ p ∈ l, p.2 ≠ []) : ∀ p ∈ addNamed l n t, p.2 ≠ [] := by
  induction l with
  | nil => intro p hp; simp [addNamed] at hp; subst hp; simp
  | cons hd tl ih =>
    intro p hp
    unfold addNamed at hp
    by_cases hm : hd.1 = n
    · simp only [hm, ite_true, List.mem_cons] at hp
      cases hp with
      | inl hp => subst hp; exact Graph.insert_ne_nil _ _
      | inr hp => exact h p (List.mem_cons_of_mem _ hp)
    · simp only [hm, ite_false, List.mem_cons] at hp
      cases hp with
      | inl hp => subst hp; exact h hd (List.mem_cons_self ..)
      | inr hp => exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hp

/-- The named graph with name `n`, if any. -/
def Dataset.graph? (d : Dataset) (n : Term) : Option Graph := (d.named.find? (·.1 = n)).map (·.2)

/-- All quads of a dataset (default graph quads carry `none`), for comparisons. -/
def Dataset.quads (d : Dataset) : List (Triple × Option Term) :=
  d.dflt.map (fun t => (t, none)) ++ (d.named.map (fun (n, g) => g.map (fun t => (t, some n)))).flatten

/-- Two datasets contain the same quads (set equality on quads). -/
def Dataset.sameQuads (d e : Dataset) : Bool :=
  d.quads.all (fun q => q ∈ e.quads) && e.quads.all (fun q => q ∈ d.quads)

/-! ## RML-Core §13 Definitions: n-ary Cartesian product -/

/-- §13 "Given set X₁, ..., Xₙ, the n-ary Cartesian product ... is defined as the set of all
    ordered lists of n elements (x₁, ..., xₙ) such that xₙ belongs to Xₙ."  Order: the first
    component varies slowest (as in the §13 example). -/
def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => (xs.map (fun x => (cartesian rest).map (fun p => x :: p))).flatten

/-- Every element of the product has one component per factor. -/
theorem cartesian_length_mem {α : Type} (ls : List (List α)) :
    ∀ p ∈ cartesian ls, p.length = ls.length := by
  induction ls with
  | nil => intro p hp; simp [cartesian] at hp; subst hp; rfl
  | cons xs rest ih =>
    intro p hp
    simp only [cartesian, List.mem_flatten, List.mem_map] at hp
    obtain ⟨l, ⟨x, _, rfl⟩, hl⟩ := hp
    simp only [List.mem_map] at hl
    obtain ⟨q, hq, rfl⟩ := hl
    simp [ih q hq]

/-- The product is empty as soon as one factor is empty. -/
theorem cartesian_nil_factor {α : Type} (ls : List (List α)) (h : [] ∈ ls) :
    cartesian ls = [] := by
  induction ls with
  | nil => simp at h
  | cons xs rest ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl h => subst h; simp [cartesian]
    | inr h => simp [cartesian, ih h]

/-! ## RML vocabulary (RML-Core §3.2 and the vocabulary of the four other modules) -/

/-- The module that defines a vocabulary term. -/
inductive Module where
  | core | io | cc | fnml | star
  deriving DecidableEq, Repr

inductive VocabKind where
  | cls | prop | other
  deriving DecidableEq, Repr

/-- One vocabulary entry: local name (after `rml:`), kind, defining module. -/
structure VocabEntry where
  name : String
  kind : VocabKind
  module : Module
  deriving DecidableEq, Repr

private def cls (m : Module) (l : String) : VocabEntry := ⟨l, .cls, m⟩
private def prp (m : Module) (l : String) : VocabEntry := ⟨l, .prop, m⟩
private def oth (m : Module) (l : String) : VocabEntry := ⟨l, .other, m⟩

/-- RML-Core vocabulary.  Classes: the ten listed in §3.2, plus `rml:Iterable`,
    `rml:AbstractLogicalSource` (§5), `rml:ExpressionMap` (§7.1), `rml:DatatypeMap` (§8),
    `rml:LanguageMap` (§8.5), `rml:ChildMap`, `rml:ParentMap` (§9.2) and
    `rml:ReferencingObjectMap` (the name used in §9.1, see Observation 4).  Properties: every
    `rml:` property used by a normative clause of RML-Core, plus `rml:baseIRI` (Example 5).
    Other terms: term types (§8.4, §12.2) and `rml:defaultGraph` (§10). -/
def coreVocab : List VocabEntry :=
  [ "TriplesMap", "LogicalSource", "TermMap", "SubjectMap", "PredicateMap", "ObjectMap",
    "GraphMap", "PredicateObjectMap", "RefObjectMap", "Join",
    "Iterable", "AbstractLogicalSource", "ExpressionMap", "DatatypeMap", "LanguageMap",
    "ChildMap", "ParentMap", "ReferencingObjectMap" ].map (cls .core) ++
  [ "logicalSource", "subjectMap", "subject", "predicateObjectMap", "predicateMap", "predicate",
    "objectMap", "object", "class", "constant", "reference", "template", "termType",
    "languageMap", "language", "datatypeMap", "datatype", "parentTriplesMap", "joinCondition",
    "childMap", "parentMap", "child", "parent", "graphMap", "graph", "referenceFormulation",
    "iterator", "baseIRI" ].map (prp .core) ++
  [ "IRI", "URI", "UnsafeIRI", "UnsafeURI", "BlankNode", "Literal", "defaultGraph" ].map (oth .core)

/-- RML-IO vocabulary (§3, §3.1.1, §3.2, §3.3, §4, §6). `rml:RelativePathSource` is used in the
    RML-Core examples only (Observation 12). -/
def ioVocab : List VocabEntry :=
  [ "LogicalSource", "Source", "ReferenceFormulation", "Namespace", "XPathReferenceFormulation",
    "FilePath", "RelativePathSource", "LogicalTarget", "Target", "Encoding", "Compression",
    "Mode" ].map (cls .io) ++
  [ "source", "referenceFormulation", "iterator", "namespace", "namespacePrefix",
    "namespaceURL", "encoding", "null", "compression", "root", "path", "target",
    "serialization", "mode", "logicalTarget" ].map (prp .io) ++
  [ "CSV", "JSONPath", "XPath", "SQL2008Query", "SQL2008Table", "none", "gzip", "zip", "tarxz",
    "targz", "UTF-8", "UTF-16", "CurrentWorkingDirectory", "MappingDirectory", "Read",
    "ReadWrite", "Write", "WriteRead", "Append", "AppendRead" ].map (oth .io)

/-- RML-CC vocabulary (§5). -/
def ccVocab : List VocabEntry :=
  [ cls .cc "GatherMap", cls .cc "Strategy", prp .cc "gather", prp .cc "strategy",
    prp .cc "gatherAs", prp .cc "allowEmptyListAndContainer", oth .cc "append",
    oth .cc "cartesianProduct" ]

/-- RML-FNML vocabulary (§3, §4). -/
def fnmlVocab : List VocabEntry :=
  [ "FunctionExecution", "Input", "ReturnMap", "FunctionMap", "ParameterMap" ].map (cls .fnml) ++
  [ "functionExecution", "returnMap", "return", "condition", "functionMap", "function", "input",
    "parameterMap", "parameter", "inputValueMap", "inputValue" ].map (prp .fnml)

/-- RML-star vocabulary (§3, §3.1). -/
def starVocab : List VocabEntry :=
  [ cls .star "StarMap", cls .star "AssertedTriplesMap", cls .star "NonAssertedTriplesMap",
    prp .star "quotedTriplesMap" ]

def rmlVocabulary : List VocabEntry := coreVocab ++ ioVocab ++ ccVocab ++ fnmlVocab ++ starVocab

/-- RML-Core §3.2 "The RML vocabulary is the set of IRIs defined in this specification that start
    with the rml: as prefix". -/
def rmlVocabularyIRIs : List String := nub' (rmlVocabulary.map (fun e => rml e.name))

def isRmlVocab (s : String) : Bool := rmlVocabularyIRIs.contains s

/-! ## RML-Core §8.3.1 IRI-safe and URI-safe versions of a string -/

/-- RFC 3987 `ucschar` (copied from the R2RML translation). -/
def isUcschar (n : Nat) : Bool :=
  (0xA0 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
  (n ≥ 0x10000 && n ≤ 0xEFFFD && n % 0x10000 ≤ 0xFFFD &&
    !(n / 0x10000 == 0xE && n % 0x10000 < 0x1000))

/-- RFC 3986 `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"` (ASCII only). -/
def isUnreserved (c : Char) : Bool :=
  (c.isAlpha && c.toNat < 128) || c.isDigit || c == '-' || c == '.' || c == '_' || c == '~'

/-- RFC 3987 `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`. -/
def isIunreserved (c : Char) : Bool := isUnreserved c || isUcschar c.toNat

def hexUpper (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Percent-encode one octet (upper-case hex digits). -/
def pctOctet (b : UInt8) : String :=
  "%" ++ (hexUpper (b.toNat / 16)).toString ++ (hexUpper (b.toNat % 16)).toString

/-- Apply "Convert the character to a sequence of one or more octets using UTF-8; Percent-encode
    each octet" to every character not accepted by `keep`. -/
def pctEncodeExcept (keep : Char → Bool) (s : String) : String :=
  String.join (s.toList.map fun c =>
    if keep c then c.toString else String.join ((String.utf8EncodeChar c).map pctOctet))

/-- §8.3.1 "The IRI-safe version of a string is obtained by applying the following
    transformation to any character that is not in the iunreserved production in [RFC3987]". -/
def iriSafe (s : String) : String := pctEncodeExcept isIunreserved s

/-- §8.3.1 "The URI-safe version of a string is obtained by applying the following
    transformation to any character that is not in the unreserved production in [RFC3986]". -/
def uriSafe (s : String) : String := pctEncodeExcept isUnreserved s

/-- Every character kept by URI-safe encoding is kept by IRI-safe encoding. -/
theorem unreserved_sub_iunreserved (c : Char) (h : isUnreserved c = true) :
    isIunreserved c = true := by
  simp [isIunreserved, h]

/-! ## RML-Core §7.1.3 String templates -/

/-- A parsed string template: literal characters and reference expressions enclosed in
    unescaped curly braces. -/
inductive Seg where
  | lit (c : Char)
  | ref (r : String)
  deriving DecidableEq, Repr

/-- Parser for §7.1.3 "valid string templates":
    * "Pairs of unescaped curly braces MUST enclose valid reference expressions" (validity of
      the enclosed expression is checked against the reference formulation separately);
    * "Curly braces that do not enclose reference expressions MUST be escaped by a backslash
      character (\). This also applies to curly braces within reference expressions.";
    * "Backslash characters (\) MUST be escaped by preceding them with another backslash
      character ... This also applies to backslashes within reference expressions."
    `acc = some cs` means we are inside a pair of braces with reversed contents `cs`.
    Returns `none` for an invalid template. -/
def parseTplAux : List Char → Option (List Char) → Option (List Seg)
  | [], none => some []
  | [], some _ => none
  | '\\' :: c :: cs, acc =>
    if c = '{' ∨ c = '}' ∨ c = '\\' then
      match acc with
      | none => (parseTplAux cs none).map (Seg.lit c :: ·)
      | some a => parseTplAux cs (some (c :: a))
    else none
  | ['\\'], _ => none
  | '{' :: cs, none => parseTplAux cs (some [])
  | '{' :: _, some _ => none
  | '}' :: cs, some a => (parseTplAux cs none).map (Seg.ref (String.ofList a.reverse) :: ·)
  | '}' :: _, none => none
  | c :: cs, none => (parseTplAux cs none).map (Seg.lit c :: ·)
  | c :: cs, some a => parseTplAux cs (some (c :: a))

def parseTemplate (s : String) : Option (List Seg) := parseTplAux s.toList none

/-- §7.1.3 "The reference expression set of a template expression is the set of reference
    expressions enclosed in unescaped curly braces in the string template" (first-occurrence
    order). -/
def Seg.refs (segs : List Seg) : List String :=
  nub' (segs.filterMap fun | .ref r => some r | .lit _ => none)

/-- §7.1.3 "There SHOULD be at least one pair of unescaped curly braces." -/
def templateShould (segs : List Seg) : Bool := !(Seg.refs segs).isEmpty

/-- Index of `a` in `l` (or `l.length`). -/
def idxOf {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | b :: bs => if a = b then 0 else idxOf a bs + 1

/-- Fill the template for one element `product` of the Cartesian product, applying the
    reference value transforming function `f` (§7.1.3 step 4). -/
def fillTemplate (segs : List Seg) (refs : List String) (product : List String)
    (f : String → String) : String :=
  String.join (segs.map fun
    | .lit c => c.toString
    | .ref r => f (product.getD (idxOf r refs) ""))

/-- §7.1.3 "The template value when evaluating a string template for a given logical iteration"
    — the six-step algorithm.  `refValue r` gives the reference value of `r` already converted
    to natural RDF lexical forms (step 2.3.1) and with null values removed.  `none` is the
    algorithm's NULL (step 2.2: some reference value is an empty list).  Each occurrence of the
    same reference expression takes the same component of the product (the product ranges over
    the reference expression *set*; Observation 6). -/
def templateValue (segs : List Seg) (refValue : String → List String) (f : String → String) :
    Option (List String) :=
  let result := Seg.refs segs
  let values := result.map refValue
  if values.any List.isEmpty then none
  else some ((cartesian values).map fun product => fillTemplate segs result product f)

end Owl2Verify.SemWeb.Full.Rml
