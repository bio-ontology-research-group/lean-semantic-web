import Owl2Verify.SemWeb.Full.SparqlQueryForms.Lexer

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Syntax

  SPARQL 1.1 Query Language, section 4 "SPARQL Syntax" and the syntax of section 9.1:

  * 4.1.1 IRIs: IRI references and prefixed names, 4.1.1.1 the prefixed-name mapping,
    4.1.1.2 relative IRIs resolved with the basic algorithm of RFC 3986 section 5.2
    (implemented here: 5.2.1 parse, 5.2.2 transform, 5.2.3 merge, 5.2.4
    remove_dot_segments, 5.3 recomposition) and the base IRI determination of RFC 3986
    5.1.1-5.1.4;
  * 4.1.2 literal syntax and its abbreviations (integers, decimals, doubles, booleans);
  * 4.1.3 query variables ("$abc and ?abc identify the same variable");
  * 4.1.4 blank node syntax (labels, `[]`, `[ :p :v ]`) with allocation of fresh labels;
  * 4.2.1 predicate-object lists, 4.2.2 object lists, 4.2.3 collections, 4.2.4 the keyword
    `a`, all as one expansion function from the surface syntax of a TriplesSameSubject to
    triple patterns;
  * 9.1 property path syntax forms;
  * the abstract syntax of queries that the parser produces and section 18 starts from
    (group graph patterns and their elements, query levels, query forms).
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## 4.1.1.2 Relative IRIs: RFC 3986 section 5.2 -/

/-- RFC 3986 components of a URI reference (5.2.1, Appendix B). -/
structure URIRef where
  scheme : Option Str
  authority : Option Str
  path : Str
  query : Option Str
  fragment : Option Str
  deriving DecidableEq, Repr

/-- Split a list at the first character satisfying `p`. -/
def splitAt (p : Char → Bool) (s : Str) : Str × Str := (s.takeWhile (!p ·), s.dropWhile (!p ·))

/-- RFC 3986 Appendix B: "^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?" -/
def parseURIRef (s : Str) : URIRef :=
  let (sch, r1) := splitAt (fun c => c == ':' || c == '/' || c == '?' || c == '#') s
  let (scheme, r2) := match r1 with
    | ':' :: rest => if sch.isEmpty then (none, s) else (some sch, rest)
    | _ => (none, s)
  let (authority, r3) := match r2 with
    | '/' :: '/' :: rest =>
      let (a, r) := splitAt (fun c => c == '/' || c == '?' || c == '#') rest
      (some a, r)
    | _ => (none, r2)
  let (path, r4) := splitAt (fun c => c == '?' || c == '#') r3
  let (query, r5) := match r4 with
    | '?' :: rest => let (q, r) := splitAt (· == '#') rest; (some q, r)
    | _ => (none, r4)
  let fragment := match r5 with
    | '#' :: rest => some rest
    | _ => none
  ⟨scheme, authority, path, query, fragment⟩

/-- Remove the last segment and its preceding "/" (if any) from the output buffer. -/
def dropLastSegment (out : Str) : Str :=
  let r := out.reverse
  let r' := r.dropWhile (· != '/')
  (r'.drop 1).reverse

/-- RFC 3986 5.2.4 remove_dot_segments; fuel is the input length + 1 (every step removes
at least one character from the input). -/
def removeDotSegments (input : Str) : Str :=
  let rec go : Nat → Str → Str → Str
    | 0, _, out => out
    | fuel + 1, inp, out =>
      match inp with
      | [] => out
      -- A. If the input buffer begins with a prefix of "../" or "./"
      | '.' :: '.' :: '/' :: rest => go fuel rest out
      | '.' :: '/' :: rest => go fuel rest out
      -- B. "/./" or "/." (complete segment)
      | '/' :: '.' :: '/' :: rest => go fuel ('/' :: rest) out
      | ['/', '.'] => go fuel ['/'] out
      -- C. "/../" or "/.." (complete segment)
      | '/' :: '.' :: '.' :: '/' :: rest => go fuel ('/' :: rest) (dropLastSegment out)
      | ['/', '.', '.'] => go fuel ['/'] (dropLastSegment out)
      -- D. "." or ".."
      | ['.'] => out
      | ['.', '.'] => out
      -- E. move the first path segment to the output buffer
      | c :: rest =>
        let seg := c :: rest.takeWhile (· != '/')
        go fuel (inp.drop seg.length) (out ++ seg)
  go (input.length + 1) input []

/-- RFC 3986 5.2.3 Merge Paths. -/
def mergePaths (base : URIRef) (refPath : Str) : Str :=
  if base.authority.isSome && base.path.isEmpty then '/' :: refPath
  else (dropLastSegment base.path ++ ['/']) ++ refPath

/-- RFC 3986 5.2.2 Transform References (strict parser). -/
def transformRef (base r : URIRef) : URIRef :=
  if r.scheme.isSome then
    { r with path := removeDotSegments r.path }
  else if r.authority.isSome then
    { r with scheme := base.scheme, path := removeDotSegments r.path }
  else if r.path.isEmpty then
    { scheme := base.scheme, authority := base.authority, path := base.path,
      query := if r.query.isSome then r.query else base.query, fragment := r.fragment }
  else if r.path.head? == some '/' then
    { scheme := base.scheme, authority := base.authority, path := removeDotSegments r.path,
      query := r.query, fragment := r.fragment }
  else
    { scheme := base.scheme, authority := base.authority,
      path := removeDotSegments (mergePaths base r.path), query := r.query,
      fragment := r.fragment }

/-- RFC 3986 5.3 Component Recomposition. -/
def URIRef.recompose (u : URIRef) : Str :=
  (match u.scheme with | some s => s ++ [':'] | none => []) ++
  (match u.authority with | some a => ['/', '/'] ++ a | none => []) ++ u.path ++
  (match u.query with | some q => '?' :: q | none => []) ++
  (match u.fragment with | some f => '#' :: f | none => [])

/-- 4.1.1.2 "Relative IRIs are combined with base IRIs as per Uniform Resource Identifier
(URI): Generic Syntax [RFC3986] using only the basic algorithm in section 5.2. Neither
Syntax-Based Normalization nor Scheme-Based Normalization ... are performed." -/
def resolveRef (base ref : Str) : Str :=
  (transformRef (parseURIRef base) (parseURIRef ref)).recompose

/-- An IRI reference is absolute (has a scheme). -/
def isAbsoluteIRI (s : Str) : Bool := (parseURIRef s).scheme.isSome

/-- 4.1.1.2 "The BASE keyword defines the Base IRI used to resolve relative IRIs per RFC3986
section 5.1.1 ... 5.1.2 Base URI from the Encapsulating Entity ... 5.1.3 ... Retrieval URI
... If none of the above specifies the Base URI, the default Base URI (section 5.1.4) is
used." The first available base, in this order. -/
def determineBase (embedded encapsulating retrieval : Option IRI) (default : IRI) : IRI :=
  (embedded <|> encapsulating <|> retrieval).getD default

/-! ## 4.1.1 IRI syntax and 4.1.1.1 prefixed names -/

/-- [136] iri ::= IRIREF | PrefixedName, before expansion. -/
inductive IriS where
  /-- An IRIREF without its delimiters (relative or absolute). -/
  | ref (r : Str)
  /-- A prefixed name: prefix label and (unescaped) local part, both possibly empty. -/
  | pname (pfx loc : Str)
  deriving DecidableEq, Repr

/-- The prologue in effect: BASE and PREFIX declarations ([4]-[6]). -/
structure Prologue where
  base : Option IRI := none
  prefixes : List (Str × IRI) := []
  /-- The IRI references written in BASE declarations, in order (for 19.5). -/
  baseDecls : List Str := []
  deriving Repr

/-- 4.1.1.1 "A prefixed name is mapped to an IRI by concatenating the IRI associated with
the prefix and the local part." 4.1.1.2 relative IRI references are resolved against the
base; the result of a prefixed name is not resolved again (the prefix IRI was resolved when
it was declared). An undeclared prefix or a relative IRI without a base is an error. -/
def Prologue.expandIri (pr : Prologue) : IriS → Except Str IRI
  | .ref r =>
    if isAbsoluteIRI r then .ok (resolveRef r r)
    else match pr.base with
      | some b => .ok (resolveRef b r)
      | none => .error (k!"relative IRI without base: " ++ r)
  | .pname p l =>
    match pr.prefixes.lookup p with
    | some ns => .ok (ns ++ l)
    | none => .error (k!"undeclared prefix: " ++ p)

/-- [5] BaseDecl: a BASE IRI reference is itself resolved against the base in effect. -/
def Prologue.addBase (pr : Prologue) (r : Str) : Prologue :=
  { pr with base := some (match pr.base with | some b => resolveRef b r | none => r),
             baseDecls := pr.baseDecls ++ [r] }

/-- [6] PrefixDecl: the IRI of a prefix is resolved against the base in effect. A later
declaration of the same prefix shadows the earlier one (`lookup` finds the latest), which
is what implementations do; 19.5 forbids re-declaration (`Prologue.redeclares`). -/
def Prologue.addPrefix (pr : Prologue) (p : Str) (r : Str) : Except Str Prologue := do
  let i ← pr.expandIri (.ref r)
  return { pr with prefixes := (p, i) :: pr.prefixes }

/-! ## 4.1.2 Literals, 4.1.3 variables, 4.1.4 blank nodes: surface terms -/

/-- The numeric literal tokens of 4.1.2 ("INTEGER, DECIMAL, DOUBLE"). -/
inductive NumKind where
  | integer | decimal | double
  deriving DecidableEq, Repr

/-- [106] VarOrTerm and [109] GraphTerm before expansion. -/
inductive TermS where
  /-- 4.1.3 a variable (name without "?" or "$"). -/
  | var (v : Str)
  | iri (i : IriS)
  /-- [129] RDFLiteral ::= String ( LANGTAG | ( '^^' iri ) )? -/
  | lit (lex : Str) (lang : Option Str) (dt : Option IriS)
  /-- [130] NumericLiteral, with the text of the token (including a sign). -/
  | num (k : NumKind) (text : Str)
  /-- [134] BooleanLiteral, with the text of the token. -/
  | bool (text : Str)
  /-- [138] BLANK_NODE_LABEL (the label after "_:"). -/
  | bnode (label : Str)
  /-- [138] ANON "[]". -/
  | anon
  /-- [109] NIL "()". -/
  | nil
  deriving DecidableEq, Repr

/-- An RDF term or a variable ("RDF-T ∪ V"). -/
inductive TV where
  | var (v : Var)
  | term (t : Term)
  deriving DecidableEq, Repr

/-- How blank node syntax is read. 4.1.4 "Blank nodes in graph patterns act as variables,
not as references to specific blank nodes in the data being queried": in a query a label
`abc` becomes the pattern blank node ".labc" and an allocated one ".b<n>". The data reader
of the examples keeps labels as written and allocates ".d<n>". -/
structure BNodeMode where
  ofLabel : Str → Term
  fresh : Nat → Term

/-- Blank nodes of a query pattern (4.1.4, 18.3.1: they are matched by an RDF instance
mapping σ, i.e. they act as variables that are not part of the solutions). -/
def queryBNodes : BNodeMode :=
  ⟨fun l => .bnode (k!".l" ++ l), fun n => .bnode (k!".b" ++ natChars n)⟩

/-- 4.1.2 "integers can be written directly ... and are interpreted as typed literals of
datatype xsd:integer; decimal numbers for which there is '.' in the number but no exponent
are interpreted as xsd:decimal; and numbers with exponents are interpreted as xsd:double.
Values of type xsd:boolean can also be written as true or false." and "Tokens matching the
productions INTEGER, DECIMAL, DOUBLE and BooleanLiteral are equivalent to a typed literal
with the lexical value of the token and the corresponding datatype". -/
def numLiteral (k : NumKind) (text : Str) : Literal :=
  ⟨text, some (match k with
    | .integer => xsdInteger | .decimal => xsdDecimal | .double => xsdDouble), none⟩

/-- Expansion of a surface term, allocating blank nodes from counter `n`. 4.2.3 "The form
"()" is an alternative for the IRI http://www.w3.org/1999/02/22-rdf-syntax-ns#nil." -/
def TermS.expand (pr : Prologue) (bm : BNodeMode) (n : Nat) : TermS → Except Str (TV × Nat)
  | .var v => .ok (.var v, n)
  | .iri i => do return (.term (.iri (← pr.expandIri i)), n)
  | .lit lex lang dt => do
    match dt with
    | some d => return (.term (.lit ⟨lex, some (← pr.expandIri d), none⟩), n)
    | none => return (.term (.lit ⟨lex, none, lang⟩), n)
  | .num k t => .ok (.term (.lit (numLiteral k t)), n)
  | .bool t => .ok (.term (.lit ⟨t, some xsdBoolean, none⟩), n)
  | .bnode l => .ok (.term (bm.ofLabel l), n)
  | .anon => .ok (.term (bm.fresh n), n + 1)
  | .nil => .ok (.term (.iri rdfNil), n)

/-! ## 9.1 Property path syntax -/

/-- 9.1 Property path syntax forms, before IRI expansion:
iri (PredicatePath), ^elt (InversePath), elt1 / elt2 (SequencePath), elt1 | elt2
(AlternativePath), elt* (ZeroOrMorePath), elt+ (OneOrMorePath), elt? (ZeroOrOnePath),
!iri, !(iri1| ...|irin), !^iri, !(^iri1| ...|^irin), mixed (NegatedPropertySet), and
(elt) (group, which needs no constructor). `none` in a negated set stands for `a`. -/
inductive PathS where
  | iri (i : IriS)
  | a
  | inv (p : PathS)
  | seq (p q : PathS)
  | alt (p q : PathS)
  | zeroOrMore (p : PathS)
  | oneOrMore (p : PathS)
  | zeroOrOne (p : PathS)
  /-- (inverse?, iri or `a`) items of a negated property set. -/
  | nps (items : List (Bool × Option IriS))
  deriving DecidableEq, Repr

/-- Property path syntax with IRIs expanded ("iri is either an IRI written in full or
abbreviated by a prefixed name, or the keyword a"). -/
inductive PathX where
  | iri (i : IRI)
  | inv (p : PathX)
  | seq (p q : PathX)
  | alt (p q : PathX)
  | zeroOrMore (p : PathX)
  | oneOrMore (p : PathX)
  | zeroOrOne (p : PathX)
  | nps (items : List (Bool × IRI))
  deriving DecidableEq, Repr

/-- Expand the IRIs of a path. -/
def PathS.expand (pr : Prologue) : PathS → Except Str PathX
  | .iri i => .iri <$> pr.expandIri i
  | .a => .ok (.iri rdfType)
  | .inv p => .inv <$> p.expand pr
  | .seq p q => do return .seq (← p.expand pr) (← q.expand pr)
  | .alt p q => do return .alt (← p.expand pr) (← q.expand pr)
  | .zeroOrMore p => .zeroOrMore <$> p.expand pr
  | .oneOrMore p => .oneOrMore <$> p.expand pr
  | .zeroOrOne p => .zeroOrOne <$> p.expand pr
  | .nps items => .nps <$> items.mapM fun (isInv, o) => do
      match o with
      | some i => (isInv, ·) <$> pr.expandIri i
      | none => pure (isInv, rdfType)

/-! ## 4.2 Triple patterns and their abbreviations -/

/-- [78] Verb / [84] VerbPath / [85] VerbSimple before expansion. -/
inductive VerbS where
  | var (v : Str)
  | path (p : PathS)
  deriving DecidableEq, Repr

/-- [104] GraphNode / [105] GraphNodePath before expansion: a term, a collection
"( element1 element2 ... )" ([102]) or a blank node property list "[ :p :v ]" ([99]). -/
inductive NodeS where
  | term (t : TermS)
  | coll (items : List NodeS)
  | bprops (pl : List (VerbS × List NodeS))
  deriving Repr

/-- [75]/[81] TriplesSameSubject(Path): a subject node and a (possibly empty, when the
subject is a TriplesNode) property list. -/
structure TriplesSS where
  subj : NodeS
  pl : List (VerbS × List NodeS)
  deriving Repr

/-- The predicate of an expanded triple pattern: a variable, or a property path (an IRI is
the path of length one). -/
inductive Pred where
  | var (v : Var)
  | path (p : PathX)
  deriving DecidableEq, Repr

/-- A triple pattern or property path pattern after expansion of section 4. -/
abbrev PTriple := TV × Pred × TV

/-- Expansion state: the prologue, the blank node mode, and the next fresh number. -/
structure ExpCtx where
  pr : Prologue
  bm : BNodeMode

mutual
/-- Expand a node. 4.1.4 "The [:p :v] construct ... creates a blank node label which is used
as the subject of all contained predicate-object pairs. The created blank node can also be
used in further triple patterns in the subject and object positions." 4.2.3 "When used with
collection elements, such as (1 ?x 3 4), triple patterns with blank nodes are allocated for
the collection. The blank node at the head of the collection can be used as a subject or
object in other triple patterns." -/
def expandNode (c : ExpCtx) : NodeS → Nat → Except Str (TV × List PTriple × Nat)
  | .term t, n => do let (tv, n') ← t.expand c.pr c.bm n; return (tv, [], n')
  | .coll items, n => expandColl c items n
  | .bprops pl, n => do
    let b : TV := .term (c.bm.fresh n)
    let (ts, n') ← expandPL c b pl (n + 1)
    return (b, ts, n')

/-- 4.2.3 the collection cells: each element gets a fresh cell blank node, allocated before
the element itself, with `rdf:first` the element and `rdf:rest` the next cell, the last
cell's `rdf:rest` being `rdf:nil`. "The blank nodes allocated by the collection syntax do
not occur elsewhere in the query." -/
def expandColl (c : ExpCtx) : List NodeS → Nat → Except Str (TV × List PTriple × Nat)
  | [], n => .ok (.term (.iri rdfNil), [], n)
  | item :: rest, n => do
    let cell : TV := .term (c.bm.fresh n)
    let (it, ts1, n1) ← expandNode c item (n + 1)
    let (nxt, ts2, n2) ← expandColl c rest n1
    return (cell,
      [((cell, .path (.iri rdfFirst), it) : PTriple)] ++ ts1 ++
        [((cell, .path (.iri rdfRest), nxt) : PTriple)] ++ ts2,
      n2)

/-- 4.2.1 "Triple patterns with a common subject can be written so that the subject is only
written once and is used for more than one triple pattern by employing the ";" notation."
4.2.2 "If triple patterns share both subject and predicate, the objects may be separated by
","." -/
def expandPL (c : ExpCtx) (s : TV) : List (VerbS × List NodeS) → Nat →
    Except Str (List PTriple × Nat)
  | [], n => .ok ([], n)
  | (v, objs) :: rest, n => do
    let p : Pred ← match v with
      | .var x => pure (Pred.var x)
      | .path ps => Pred.path <$> ps.expand c.pr
    let (ts1, n1) ← expandObjs c s p objs n
    let (ts2, n2) ← expandPL c s rest n1
    return (ts1 ++ ts2, n2)

/-- The object list of one predicate. -/
def expandObjs (c : ExpCtx) (s : TV) (p : Pred) : List NodeS → Nat →
    Except Str (List PTriple × Nat)
  | [], n => .ok ([], n)
  | o :: rest, n => do
    let (ot, ts1, n1) ← expandNode c o n
    let (ts2, n2) ← expandObjs c s p rest n1
    return ((s, p, ot) :: ts1 ++ ts2, n2)
end

/-- Expand a TriplesSameSubject(Path) into triple patterns. -/
def expandTSS (c : ExpCtx) (t : TriplesSS) (n : Nat) : Except Str (List PTriple × Nat) := do
  let (s, ts1, n1) ← expandNode c t.subj n
  let (ts2, n2) ← expandPL c s t.pl n1
  return (ts1 ++ ts2, n2)

/-! ## Expressions (abstract syntax) -/

/-- Expressions after IRI and literal expansion, parametrised by the pattern type `P` of
EXISTS (a group graph pattern in syntax, an algebra expression after translation).
Operators keep their grammar spelling; built-in calls ([121]) keep the keyword spelling. -/
inductive Expr (P : Type) where
  | var (v : Var)
  | const (t : Term)
  /-- '||', '&&', '=', '!=', '<', '>', '<=', '>=', '+', '-', '*', '/' -/
  | bin (op : Str) (a b : Expr P)
  /-- '!', '+', '-' (UnaryExpression) -/
  | un (op : Str) (a : Expr P)
  /-- IN / NOT IN ([114]) -/
  | inE (negated : Bool) (a : Expr P) (l : List (Expr P))
  /-- A BuiltInCall other than aggregates and EXISTS. -/
  | call (name : Str) (args : List (Expr P))
  /-- [70] FunctionCall: an IRI applied to arguments, with DISTINCT for custom aggregates. -/
  | func (f : IRI) (distinct : Bool) (args : List (Expr P))
  /-- EXISTS / NOT EXISTS ([125], [126]). -/
  | exists (negated : Bool) (p : P)
  /-- [127] Aggregate: name, DISTINCT, argument (`none` for COUNT( * )), separator. -/
  | agg (name : Str) (distinct : Bool) (arg : Option (Expr P)) (sep : Option Str)
  deriving Repr

/-! ## Query abstract syntax -/

/-- DISTINCT / REDUCED of a SELECT clause. -/
inductive SelMod where
  | none | distinct | reduced
  deriving DecidableEq, Repr

mutual
/-- [53] GroupGraphPattern ::= '{' ( SubSelect | GroupGraphPatternSub ) '}' -/
inductive GGP where
  | group (els : List Elem)
  | sub (q : Sel)

/-- The elements of [54] GroupGraphPatternSub: TriplesBlock and the forms of [56]
GraphPatternNotTriples. -/
inductive Elem where
  /-- [55] TriplesBlock, after the expansion of section 4. -/
  | triples (ts : List PTriple)
  /-- [67] GroupOrUnionGraphPattern (one alternative: a nested group). -/
  | union (alts : List GGP)
  | optional (p : GGP)
  | minus (p : GGP)
  | graph (g : TV) (p : GGP)
  | service (silent : Bool) (g : TV) (p : GGP)
  | filter (e : Expr GGP)
  | bind (e : Expr GGP) (v : Var)
  /-- [61] InlineData: variables and rows, `none` for UNDEF. -/
  | values (vars : List Var) (rows : List (List (Option Term)))

/-- A SELECT item: a variable, or (expr AS var). -/
inductive SelItem where
  | var (v : Var)
  | as (e : Expr GGP) (v : Var)

/-- [20] GroupCondition: an expression, or (expr AS var). -/
inductive GroupCond where
  | expr (e : Expr GGP)
  | as (e : Expr GGP) (v : Var)

/-- [24] OrderCondition: ascending (true) or descending, and the expression. -/
inductive OrderCond where
  | mk (asc : Bool) (e : Expr GGP)

/-- A query level ([7]/[8]): SELECT clause (star or items), WHERE, solution modifiers and
trailing VALUES. -/
inductive Sel where
  | mk (m : SelMod) (star : Bool) (items : List SelItem) (wher : GGP)
      (groupBy : List GroupCond) (having : List (Expr GGP)) (orderBy : List OrderCond)
      (limit offset : Option Nat) (values : Option (List Var × List (List (Option Term))))
end

/-- The four query forms ([7], [10], [11], [12]). -/
inductive QueryForm where
  | select
  /-- CONSTRUCT with its template (CONSTRUCT WHERE uses the pattern as template). -/
  | construct (template : List PTriple)
  | ask
  /-- DESCRIBE with its targets; `star` for DESCRIBE *. -/
  | describe (targets : List TV) (star : Bool)

/-- A parsed query: prologue, form, dataset clauses ([13]-[16]) and the top query level. -/
structure Query where
  prologue : Prologue
  form : QueryForm
  fromIris : List IRI
  fromNamed : List IRI
  level : Sel

end Owl2Verify.SemWeb.Full.SparqlQueryForms
