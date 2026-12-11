/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Basic

  SPARQL 1.1 Query Language (W3C Recommendation 21 March 2013,
  https://www.w3.org/TR/sparql11-query/), sections 1.2 (document conventions and
  terminology) and the data structures that sections 2 to 14 talk about: RDF terms,
  triples, graphs, RDF datasets (section 13), solution mappings and result tables (1.2.3),
  multisets, and exact rational numbers used by the local expression evaluator.

  Strings. All character data (IRIs, lexical forms, labels, variable names, request
  strings) is `List Char` (`Str`), written with the `k!"..."` macro. Kernel evaluation of
  `String` values goes through UTF-8 encoding and is far too slow for `decide` checks of
  whole queries; character lists are the same mathematical object.

  This module is self-contained: it does not import the section 15-19 modules
  (`SparqlExpressions`) or the section 18 module (`SparqlAlgebra`), which are developed
  in parallel. Names follow theirs where the concept is the same (`IRI`, `Literal`,
  `Term`, `Triple`, `Graph`, `Dataset`, `Mu`).

  Blank nodes carry string labels. Labels that a query or the harness generates start
  with a dot (".q", ".a", ".d", ".m", ".c"), which no BLANK_NODE_LABEL can start with,
  so generated labels never clash with labels written in data.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-- `k!"abc"` is the character list `['a', 'b', 'c']`, built at elaboration time, so that
kernel evaluation (`decide`) never decodes UTF-8 strings (a performance device, no semantic
content). -/
macro:max "k!" s:str : term => do
  let cs := s.getString.toList
  let elems ← cs.toArray.mapM fun c => `(Char.ofNat $(Lean.quote c.toNat))
  `([$elems,*])

/-- Character strings (see the module comment). -/
abbrev Str := List Char

/-- Decimal digits of a natural number (structural on a fuel equal to the number). -/
def natChars (n : Nat) : Str :=
  let rec go : Nat → Nat → Str → Str
    | 0, _, acc => acc
    | fuel + 1, m, acc =>
      let acc' := Char.ofNat (48 + m % 10) :: acc
      if m < 10 then acc' else go fuel (m / 10) acc'
  go (n + 1) n []

/-! ## 1.2.1 Namespaces -/

/-- 1.2.1 "examples assume the following namespace prefix bindings unless otherwise
stated" (the table of five prefixes). -/
def conventionPrefixes : List (Str × Str) :=
  [ (k!"rdf", k!"http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
    (k!"rdfs", k!"http://www.w3.org/2000/01/rdf-schema#"),
    (k!"xsd", k!"http://www.w3.org/2001/XMLSchema#"),
    (k!"fn", k!"http://www.w3.org/2005/xpath-functions#"),
    (k!"sfn", k!"http://www.w3.org/ns/sparql#") ]

/-! ## 1.2.4 Terminology -/

/-- 1.2.4 "The SPARQL language includes IRIs, a subset of RDF URI References that omits
spaces." IRIs are represented by their (absolute) string form. -/
abbrev IRI := Str

/-- 1.2.4 literal, lexical form, plain literal, language tag, typed literal, datatype IRI
(terms of RDF Concepts). A literal has a lexical form and optionally a language tag (plain
literal with language tag) or a datatype IRI (typed literal). -/
structure Literal where
  lex : Str
  dt : Option IRI := none
  lang : Option Str := none
  deriving DecidableEq, Repr

/-- RDF 1.0: a literal has a language tag or a datatype IRI, not both. -/
def Literal.WF (l : Literal) : Prop := ¬ (l.dt.isSome ∧ l.lang.isSome)

/-- 1.2.4 "RDF Term, which includes IRIs, blank nodes and literals". -/
inductive Term where
  | iri (i : IRI)
  | lit (l : Literal)
  | bnode (label : Str)
  deriving DecidableEq, Repr

/-- 1.2.4 "Simple Literal, which covers literals without language tag or datatype IRI". -/
def Literal.isSimple (l : Literal) : Bool := l.dt.isNone && l.lang.isNone

/-- A term is a simple literal (1.2.4). -/
def Term.isSimpleLiteral : Term → Bool
  | .lit l => l.isSimple
  | _ => false

def Term.isIRI : Term → Bool | .iri _ => true | _ => false
def Term.isLit : Term → Bool | .lit _ => true | _ => false
def Term.isBNode : Term → Bool | .bnode _ => true | _ => false

/-- 4.1.1 "RDF URI references containing "<", ">", '"' (double quote), space, "{", "}",
"|", "\", "^", and "`" are not IRIs." -/
def notIRIChars : List Char := ['<', '>', '"', ' ', '{', '}', '|', '\\', '^', '`']

/-- 4.1.1: an RDF URI reference is a SPARQL IRI only if it avoids `notIRIChars`.
(The full RFC 3987 syntax is a parameter, see `Params.isIRIRef`.) -/
def isSparqlIRIChars (s : Str) : Bool := s.all fun c => !notIRIChars.contains c

/-- 4.1.1 "The behavior of a SPARQL query against RDF statements composed of such RDF URI
references is not defined": a graph is in scope of the specification only if all its IRIs
pass `isSparqlIRIChars`. -/
def Term.inScope : Term → Bool
  | .iri i => isSparqlIRIChars i
  | .lit l => match l.dt with | some d => isSparqlIRIChars d | none => true
  | .bnode _ => true

/-! ## XML Schema and RDF vocabulary IRIs used throughout -/

def xsdNs : Str := k!"http://www.w3.org/2001/XMLSchema#"
def rdfNs : Str := k!"http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xsdInteger : IRI := xsdNs ++ k!"integer"
def xsdDecimal : IRI := xsdNs ++ k!"decimal"
def xsdDouble : IRI := xsdNs ++ k!"double"
def xsdFloat : IRI := xsdNs ++ k!"float"
def xsdBoolean : IRI := xsdNs ++ k!"boolean"
def xsdString : IRI := xsdNs ++ k!"string"
def xsdDateTime : IRI := xsdNs ++ k!"dateTime"
def xsdDate : IRI := xsdNs ++ k!"date"
/-- 4.2.4 "the IRI http://www.w3.org/1999/02/22-rdf-syntax-ns#type". -/
def rdfType : IRI := rdfNs ++ k!"type"
/-- 4.2.3 "The form "()" is an alternative for the IRI
http://www.w3.org/1999/02/22-rdf-syntax-ns#nil". -/
def rdfNil : IRI := rdfNs ++ k!"nil"
def rdfFirst : IRI := rdfNs ++ k!"first"
def rdfRest : IRI := rdfNs ++ k!"rest"

/-! ## Graphs (RDF Concepts, used in sections 2-13) -/

/-- An RDF triple (subject, predicate, object). -/
abbrev Triple := Term × Term × Term

/-- An RDF graph: a list read as a set of triples. -/
abbrev Graph := List Triple

/-- Set equality of graphs (lists read as sets). -/
def Graph.setEq (g h : Graph) : Bool := g.all (h.contains ·) && h.all (g.contains ·)

/-- Blank node labels of a graph. -/
def Graph.bnodes (g : Graph) : List Str :=
  (g.flatMap fun (s, p, o) => [s, p, o].filterMap fun | .bnode b => some b | _ => none).eraseDups

/-- Rename a term's blank node by a finite map (identity outside the map). -/
def Term.renameB (f : List (Str × Str)) : Term → Term
  | .bnode b => .bnode ((f.lookup b).getD b)
  | t => t

def Triple.renameB (f : List (Str × Str)) : Triple → Triple
  | (s, p, o) => (s.renameB f, p.renameB f, o.renameB f)

/-- A list of pairs is a bijection on its first and second components. -/
def isBijection (f : List (Str × Str)) : Bool :=
  (f.map Prod.fst).eraseDups.length == f.length && (f.map Prod.snd).eraseDups.length == f.length

/-- Graph isomorphism (RDF Concepts "graph equivalence") witnessed by a given bijection
between the blank nodes of `g` and those of `h`. -/
def Graph.isoBy (f : List (Str × Str)) (g h : Graph) : Bool :=
  isBijection f && g.bnodes.all (fun b => (f.lookup b).isSome) &&
  Graph.setEq (g.map (Triple.renameB f)) h

/-- RDF merge (RDF Semantics, used in 13.1 and 13.2): union of the graphs after
standardising blank nodes apart. Graph number `i` of the list has its blank node `b`
renamed to ".m<i>.<b>". The merge is defined up to isomorphism; this picks one
representative. -/
def Graph.mergeAll (gs : List Graph) : Graph :=
  let rec go : Nat → List Graph → Graph
    | _, [] => []
    | i, g :: r =>
      (g.map fun (s, p, o) =>
        let rn : Term → Term := fun | .bnode b => .bnode (k!".m" ++ natChars i ++ k!"." ++ b) | t => t
        (rn s, rn p, rn o)) ++ go (i + 1) r
  (go 0 gs).eraseDups

/-! ## Section 13: RDF Dataset -/

/-- 13 "An RDF Dataset comprises one graph, the default graph, which does not have a name,
and zero or more named graphs, where each named graph is identified by an IRI." -/
structure Dataset where
  dflt : Graph
  named : List (IRI × Graph)

/-- 13 "each named graph is identified by an IRI": names are distinct. -/
def Dataset.WF (d : Dataset) : Prop := (d.named.map Prod.fst).Nodup

/-- 13.3 / 18.6 "D[i]: The graph with IRI i in dataset D". -/
def Dataset.get? (d : Dataset) (i : IRI) : Option Graph := d.named.lookup i

/-- A dataset with only a default graph (the setting of sections 2 to 12: "all queries have
been shown executed against a single graph, the default graph of an RDF dataset as the
active graph"). -/
def Dataset.ofGraph (g : Graph) : Dataset := ⟨g, []⟩

/-! ## 1.2.3 Result Descriptions; solution mappings -/

/-- Query variables (4.1.3: the name without "?" or "$"). Variables generated by the
translation (fresh variables of 18.2.2.4, aggregate variables agg[i]) start with a dot,
which no VARNAME can contain at its start, so they never clash with query variables. -/
abbrev Var := Str

/-- A variable is a named (query) variable, not a generated one. -/
def Var.isNamed (v : Var) : Bool := v.head? != some '.'

/-- 1.2.3 "A 'binding' is a pair (variable, RDF term)." -/
abbrev Binding := Var × Term

/-- A solution mapping: a finite set of bindings with distinct variables ("Variables are
not required to be bound in a solution"). -/
abbrev Mu := List Binding

/-- Value of a variable in a solution (partial). -/
def Mu.get (μ : Mu) (v : Var) : Option Term := μ.lookup v

/-- Domain of a solution mapping. -/
def Mu.dom (μ : Mu) : List Var := μ.map Prod.fst

/-- Insert a binding keeping the list sorted by variable. -/
def Mu.insertSorted (b : Binding) : Mu → Mu
  | [] => [b]
  | c :: r => if decide (b.1 < c.1) then b :: c :: r else c :: Mu.insertSorted b r

/-- Canonical form of a solution mapping (sorted by variable), so that equality of
canonical forms is equality of partial functions. -/
def Mu.norm (μ : Mu) : Mu := μ.foldr Mu.insertSorted []

/-- 1.2.3 Result table: column headers (variables) and rows; `none` is an empty cell
("variable z is not bound to an RDF term"). -/
structure ResultTable where
  vars : List Var
  rows : List (List (Option Term))

/-- The solution mapping a table row describes. -/
def ResultTable.rowMu (vars : List Var) (row : List (Option Term)) : Mu :=
  ((vars.zip row).filterMap fun (v, o) => o.map fun t => (v, t)).foldr Mu.insertSorted []

/-- The solutions of a result table, in canonical form. -/
def ResultTable.mus (t : ResultTable) : List Mu := t.rows.map (ResultTable.rowMu t.vars)

/-! ## Multisets as lists -/

/-- Multiset equality of lists (same elements with the same multiplicities). -/
def permB {α} [DecidableEq α] : List α → List α → Bool
  | [], l => l.isEmpty
  | a :: r, l => l.contains a && permB r (l.erase a)

/-- Multiset equality of solution multisets, each solution compared as a partial function. -/
def musEq (a b : List Mu) : Bool := permB (a.map Mu.norm) (b.map Mu.norm)

/-- Rename blank nodes inside solutions. -/
def Mu.renameB (f : List (Str × Str)) (μ : Mu) : Mu := μ.map fun (v, t) => (v, t.renameB f)

/-- A result multiset equals a printed table up to blank node relabelling `f` ("the
labels in the results only indicate whether RDF terms in the solutions are the same or
different", 2.4). -/
def musEqUpTo (f : List (Str × Str)) (a : List Mu) (t : ResultTable) : Bool :=
  isBijection f && musEq (a.map (Mu.renameB f)) t.mus

/-! ## Exact numbers (values of xsd:integer and xsd:decimal literals) -/

/-- An exact rational number num/den with den > 0, in lowest terms. -/
structure Q where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

/-- Normalising constructor. -/
def Q.make (n : Int) (d : Nat) : Q :=
  if d = 0 then ⟨0, 1⟩ else
  let g := Nat.gcd n.natAbs d
  ⟨n / (g : Int), d / g⟩

def Q.ofInt (n : Int) : Q := ⟨n, 1⟩
def Q.add (a b : Q) : Q := Q.make (a.num * b.den + b.num * a.den) (a.den * b.den)
def Q.neg (a : Q) : Q := ⟨-a.num, a.den⟩
def Q.sub (a b : Q) : Q := Q.add a b.neg
def Q.mul (a b : Q) : Q := Q.make (a.num * b.num) (a.den * b.den)
/-- Division; `none` for division by zero (an error in 17.3 for xsd:decimal). -/
def Q.div (a b : Q) : Option Q :=
  if b.num = 0 then none
  else
    let n := a.num * b.den
    let d := a.den * b.num.natAbs
    some (Q.make (if b.num < 0 then -n else n) d)
def Q.lt (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)
def Q.isInt (a : Q) : Bool := a.den == 1

/-- Decimal digits of a character list; `none` if empty or not all digits. -/
def digitsVal : List Char → Option Nat
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) (some 0)

/-- Optional sign. -/
def splitSign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | cs => (false, cs)

/-- Value of an xsd:integer lexical form "[+-]?[0-9]+". -/
def parseIntegerLex (s : Str) : Option Q :=
  let (neg, r) := splitSign s
  (digitsVal r).map fun n => Q.ofInt (if neg then -(n : Int) else n)

/-- Value of an xsd:decimal lexical form "[+-]?[0-9]*(.[0-9]*)?" with at least one digit. -/
def parseDecimalLex (s : Str) : Option Q :=
  let (neg, r) := splitSign s
  let ip := r.takeWhile (· ≠ '.')
  let rest := r.dropWhile (· ≠ '.')
  let fp := rest.drop 1
  if ip.isEmpty && fp.isEmpty then none else
  let iv := if ip.isEmpty then some 0 else digitsVal ip
  let fv := if fp.isEmpty then some 0 else digitsVal fp
  match iv, fv with
  | some i, some f =>
    let q := Q.make ((i * 10 ^ fp.length + f : Nat) : Int) (10 ^ fp.length)
    some (if neg then q.neg else q)
  | _, _ => none

/-- Canonical xsd:decimal lexical form of an exact value whose denominator divides a power
of ten (at most 30 fractional digits); `none` otherwise. Integral values print with ".0"
(XML Schema 1.0 canonical form). -/
def Q.decimalLex (q : Q) : Option Str :=
  let rec findK : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, k => if (10 ^ k) % q.den == 0 then some k else findK fuel (k + 1)
  match findK 31 0 with
  | none => none
  | some k =>
    let scaled := q.num.natAbs * (10 ^ k / q.den)
    let ip := scaled / 10 ^ k
    let fp := scaled % 10 ^ k
    let fs := natChars fp
    let fsPad := (List.replicate (k - fs.length) '0') ++ fs
    let fsTrim := (fsPad.reverse.dropWhile (· == '0')).reverse
    let frac := if fsTrim.isEmpty then ['0'] else fsTrim
    some ((if q.num < 0 then ['-'] else []) ++ natChars ip ++ ['.'] ++ frac)

/-- Canonical xsd:integer lexical form. -/
def Q.integerLex (q : Q) : Str :=
  (if q.num < 0 then ['-'] else []) ++ natChars q.num.natAbs

end Owl2Verify.SemWeb.Full.SparqlQueryForms
