/-
OWL 2 RL in RIF (Second Edition), W3C Working Group Note 5 February 2013 -- Lean translation,
part 1: the shared vocabulary.

* the IRIs that occur in the rule sets (prefixes of Section 4: rdf, rdfs, owl, xsd), as an
  enumeration `V` (rdf/rdfs/owl terms) and `Dt` (the 32 datatypes of OWL 2 RL, OWL 2 Profiles
  Section 4.2.1, which are exactly the datatypes the rule set names);
* generalized RDF terms ("bnodes and literals are allowed in all positions", OWL 2 Profiles 4.3;
  "generalized RDF graph", RIF RDF and OWL Compatibility), triples and finite graphs;
* RDF lists in the sense of RIF RDF and OWL Compatibility 3.2.1.2 ("an element l1 refers to an
  RDF list (y1,...,yn)"), computed on a finite graph;
* the datatype map, a PARAMETER (value spaces and data-value identity are delegated to
  XML Schema / RIF-DTB), with a small concrete instance used by the checks.

Modelling notes. User IRIs such as eg:p are `Term.ex n`; blank nodes are `Term.b n`. A literal
carries its lexical form and one of the 32 datatypes (a plain literal with a language tag is
`lit "abc@en" .PlainLiteral`); literals of other datatypes (xsd:date, ...) are not represented.
-/

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-- The rdf:, rdfs: and owl: IRIs used by OWL 2 Profiles Tables 4-9 and by the RIF rule sets of
Appendices 7 and 8 (prefix declarations of Section 4). -/
inductive V where
  -- rdf:
  | rdf_type | rdf_first | rdf_rest | rdf_nil
  -- rdfs:
  | rdfs_subClassOf | rdfs_subPropertyOf | rdfs_domain | rdfs_range | rdfs_label
  | rdfs_comment | rdfs_seeAlso | rdfs_isDefinedBy | rdfs_Datatype
  -- owl:
  | owl_sameAs | owl_differentFrom | owl_AllDifferent | owl_members | owl_distinctMembers
  | owl_AnnotationProperty | owl_deprecated | owl_versionInfo | owl_priorVersion
  | owl_backwardCompatibleWith | owl_incompatibleWith
  | owl_FunctionalProperty | owl_InverseFunctionalProperty | owl_IrreflexiveProperty
  | owl_SymmetricProperty | owl_AsymmetricProperty | owl_TransitiveProperty
  | owl_propertyChainAxiom | owl_equivalentProperty | owl_propertyDisjointWith
  | owl_AllDisjointProperties | owl_inverseOf | owl_hasKey | owl_sourceIndividual
  | owl_assertionProperty | owl_targetIndividual | owl_targetValue
  | owl_Thing | owl_Nothing | owl_Class | owl_intersectionOf | owl_unionOf | owl_complementOf
  | owl_someValuesFrom | owl_onProperty | owl_allValuesFrom | owl_hasValue
  | owl_maxCardinality | owl_maxQualifiedCardinality | owl_onClass | owl_oneOf
  | owl_equivalentClass | owl_disjointWith | owl_AllDisjointClasses
  | owl_ObjectProperty | owl_DatatypeProperty
deriving DecidableEq, Repr

/-- OWL 2 Profiles 4.2.1: "OWL 2 RL supports the following datatypes" (32 entries, in the
order of that list). The same 32 IRIs occur in the dt-type1 facts of Appendix 7. -/
inductive Dt where
  | PlainLiteral | XMLLiteral | Literal | decimal | integer | nonNegativeInteger
  | nonPositiveInteger | positiveInteger | negativeInteger | long | int | short | byte
  | unsignedLong | unsignedInt | unsignedShort | unsignedByte | float | double | string
  | normalizedString | token | language | Name | NCName | NMTOKEN | boolean | hexBinary
  | base64Binary | anyURI | dateTime | dateTimeStamp
deriving DecidableEq, Repr

/-- OWL 2 Profiles 4.2.1, the list of supported datatypes, transcribed in document order. -/
def owl2rlDatatypes : List Dt :=
  [.PlainLiteral, .XMLLiteral, .Literal, .decimal, .integer, .nonNegativeInteger,
   .nonPositiveInteger, .positiveInteger, .negativeInteger, .long, .int, .short, .byte,
   .unsignedLong, .unsignedInt, .unsignedShort, .unsignedByte, .float, .double, .string,
   .normalizedString, .token, .language, .Name, .NCName, .NMTOKEN, .boolean, .hexBinary,
   .base64Binary, .anyURI, .dateTime, .dateTimeStamp]

example : owl2rlDatatypes.length = 32 := by decide

/-- A generalized RDF term (OWL 2 Profiles 4.3: "bnodes and literals are allowed in all
positions"). -/
inductive Term where
  /-- an rdf:/rdfs:/owl: IRI -/
  | v (x : V)
  /-- a datatype IRI (rdf:PlainLiteral, rdfs:Literal, xsd:...) -/
  | dt (d : Dt)
  /-- any other IRI (eg:p, ex:a, ...), numbered -/
  | ex (n : Nat)
  /-- a blank node -/
  | b (n : Nat)
  /-- a literal: lexical form and datatype -/
  | lit (lex : String) (d : Dt)
deriving DecidableEq, Repr

instance : Inhabited Term := ⟨.b 0⟩

/-- Is the term a literal? -/
def Term.isLit : Term → Bool
  | .lit _ _ => true
  | _ => false

/-- A generalized triple T(s, p, o) / RIF frame s[p->o]. -/
abbrev Triple := Term × Term × Term

/-- A finite (generalized) RDF graph. -/
abbrev Graph := List Triple

/-- Membership test for triples (Bool). -/
def Graph.has (G : Graph) (t : Triple) : Bool := G.contains t

/-- Add triples without duplicates. -/
def Graph.addAll (G : Graph) (ts : List Triple) : Graph :=
  ts.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) G

/-- All terms occurring in a graph (the "vocabulary" of the graph). -/
def Graph.terms (G : Graph) : List Term :=
  G.foldl (fun acc t =>
    let add := fun (a : List Term) (x : Term) => if a.contains x then a else a ++ [x]
    add (add (add acc t.1) t.2.1) t.2.2) []

/-- Literals occurring in a graph. -/
def Graph.literals (G : Graph) : List Term := G.terms.filter Term.isLit

/-! ## RDF lists (RIF RDF and OWL Compatibility 3.2.1.2) -/

/-- "an element l1 refers to an RDF list (y1,...,yn) if l1 = IS(rdf:nil), in case n = 0;
otherwise, there are l2, ..., ln such that <l1,y1> in IEXT(rdf:first), <l1,l2> in IEXT(rdf:rest),
..., <ln,IS(rdf:nil)> in IEXT(rdf:rest)". All lists a node refers to in a finite graph; "there
may be several lists referred to by l1". Fuel bounds the length (cyclic rdf:rest chains). -/
def listsOf (G : Graph) : Nat → Term → List (List Term)
  | 0, _ => []
  | f + 1, h =>
    (if h = .v .rdf_nil then [[]] else []) ++
    (G.filter (fun t => t.1 = h ∧ t.2.1 = .v .rdf_first)).flatMap (fun t1 =>
      (G.filter (fun t => t.1 = h ∧ t.2.1 = .v .rdf_rest)).flatMap (fun t2 =>
        (listsOf G f t2.2.2).map (fun l => t1.2.2 :: l)))

/-- The lists a node refers to, with fuel `G.length + 1` (enough for every acyclic list). -/
def lists (G : Graph) (h : Term) : List (List Term) := listsOf G (G.length + 1) h

/-- Build the triples of an RDF list with blank nodes `b k, b (k+1), ...` as cells
(Table 3 of OWL 2 Profiles read as a generator). Returns the head and the triples. -/
def mkList : Nat → List Term → Term × Graph
  | _, [] => (.v .rdf_nil, [])
  | k, x :: xs =>
    let r := mkList (k + 1) xs
    (.b k, (.b k, .v .rdf_first, x) :: (.b k, .v .rdf_rest, r.1) :: r.2)

example : lists (mkList 100 [.ex 1, .ex 2]).2 (.b 100) = [[.ex 1, .ex 2]] := by decide

/-! ## The datatype map (parameter) -/

/-- The datatype facts the rules depend on, delegated to XML Schema / RIF-DTB / the OWL 2
datatype map. A literal is given by its lexical form and datatype.
* `wellTyped l d`: the literal has a data value (in the value space of its datatype);
* `inVS l d t`: the data value of the literal is in the value space of datatype `t`;
* `sameVal`: two literals have the same data value (RIF: they denote the same object). -/
structure DtMap where
  wellTyped : String → Dt → Bool
  inVS : String → Dt → Dt → Bool
  sameVal : String → Dt → String → Dt → Bool

/-- Term identity as seen by RIF (RIF RDF and OWL Compatibility: literals denote their data
values, so two well-typed literals with the same value are the same object); syntactic identity
for all other terms. -/
def DtMap.teq (dm : DtMap) : Term → Term → Bool
  | .lit l d, .lit l' d' =>
    if dm.wellTyped l d && dm.wellTyped l' d' then dm.sameVal l d l' d'
    else decide (Term.lit l d = Term.lit l' d')
  | x, y => decide (x = y)

/-! ### A small concrete datatype map (for the checks only) -/

/-- Decimal digits. -/
def isDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit

/-- Value of a digit string. -/
def digitsVal (cs : List Char) : Nat :=
  cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- Integer lexical forms: optional sign, digits (XML Schema xsd:integer). -/
def parseInt (s : String) : Option Int :=
  match s.toList with
  | '-' :: cs => if isDigits cs then some (-(digitsVal cs : Int)) else none
  | '+' :: cs => if isDigits cs then some (digitsVal cs : Int) else none
  | cs => if isDigits cs then some (digitsVal cs : Int) else none

/-- The integer-derived datatypes and their ranges (XML Schema 1.1 Part 2, 3.4.13-3.4.25);
only the cases used in the checks are bounded precisely: byte and unsignedByte. -/
def intRange : Dt → Option (Int → Bool)
  | .integer | .decimal => some (fun _ => true)
  | .nonNegativeInteger | .unsignedLong | .unsignedInt | .unsignedShort => some (fun i => 0 ≤ i)
  | .unsignedByte => some (fun i => 0 ≤ i ∧ i ≤ 255)
  | .nonPositiveInteger => some (fun i => i ≤ 0)
  | .positiveInteger => some (fun i => 0 < i)
  | .negativeInteger => some (fun i => i < 0)
  | .long | .int | .short => some (fun _ => true)
  | .byte => some (fun i => -128 ≤ i ∧ i ≤ 127)
  | _ => none

/-- The data value of a literal in the toy map: integers for the integer family and decimal,
strings for xsd:string and rdf:PlainLiteral; every other datatype has no values here. -/
inductive ToyVal where
  | int (i : Int)
  | str (s : String)
deriving DecidableEq

/-- Data value of a literal under the toy map. -/
def toyValue (l : String) : Dt → Option ToyVal
  | .string | .PlainLiteral => some (.str l)
  | d => match intRange d, parseInt l with
    | some ok, some i => if ok i then some (.int i) else none
    | _, _ => none

/-- Is a toy value in the value space of a datatype? rdfs:Literal contains all values. -/
def toyIn : ToyVal → Dt → Bool
  | _, .Literal => true
  | .str _, .string | .str _, .PlainLiteral => true
  | .int i, d => match intRange d with
    | some ok => ok i
    | none => false
  | _, _ => false

/-- The toy datatype map used by the checks. It is an instance of the parameter, not a claim
about XML Schema beyond the integer and string cases. -/
def toyDt : DtMap where
  wellTyped l d := (toyValue l d).isSome
  inVS l d t := match toyValue l d with
    | some v => toyIn v t
    | none => false
  sameVal l d l' d' := match toyValue l d, toyValue l' d' with
    | some v, some v' => decide (v = v')
    | _, _ => false

example : toyDt.teq (.lit "1" .integer) (.lit "01" .integer) = true := by decide
example : toyDt.teq (.lit "1" .integer) (.lit "1" .string) = false := by decide
example : toyDt.inVS "300" .integer .unsignedByte = false := by decide

end Owl2Verify.SemWeb.Full.OwlRlRif
