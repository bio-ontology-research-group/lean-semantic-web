import Owl2Verify.SemWeb.Full.SparqlQueryForms.Rules

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Harness

  Test instance of the parameters and helpers for stating the document's worked examples
  as `decide` checks: data strings are read with `readData`, query strings are parsed and
  run, and the printed result tables are compared as multisets of solutions (order is not
  significant for the examples of sections 2 to 14, none of which uses ORDER BY).
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## A toy REGEX (parameter instance) -/

/-- Regular expression metacharacters (XPath F&O 7.6.1); the toy matcher only accepts
patterns without them, apart from a leading '^'. -/
def regexMeta : List Char := ['.', '*', '+', '?', '(', ')', '[', ']', '{', '}', '|', '\\', '$', '^']

/-- Toy instance of the REGEX parameter: literal patterns with an optional leading '^'
anchor, flag "i" for ASCII case-insensitive matching; anything else is an error. This is
enough for the patterns "^SPARQL", "web" (flag "i") and "Smith" of the examples. -/
def toyRegex (text pat flags : Str) : Option Bool :=
  let ci := flags == k!"i"
  if !(flags.isEmpty || ci) then none else
  let norm : Str → Str := fun s => if ci then s.map lowChar else s
  match pat with
  | '^' :: rest => if rest.any (regexMeta.contains ·) then none
                   else some (isPrefixOfL (norm rest) (norm text))
  | p => if p.any (regexMeta.contains ·) then none else some (isInfixOfL (norm p) (norm text))

/-- The parameter instance of the examples: toy REGEX, no extension functions, no graphs
to retrieve, the given default dataset, every dataset description accepted, failing
SERVICE, empty DESCRIBE. -/
def P0 : Params where
  regex := toyRegex
  extFun := fun _ _ => none
  retrieve := fun _ => none
  serviceDataset := ⟨[], []⟩
  protocolDataset := none
  accepts := fun _ _ => true
  service := fun _ _ => none
  describe := fun _ _ => []

/-- Parameters with a given default dataset (the "dataset that the query service would use"). -/
def withDataset (d : Dataset) : Params := { P0 with serviceDataset := d }

/-! ## Running examples -/

/-- Read the data, run a SELECT query on the data as default graph. -/
def selectOn (data q : Str) : Except Str (List Mu) := do
  let g ← readData data
  match ← runString (withDataset ⟨g, []⟩) q with
  | .select s => return s
  | _ => throw k!"not a SELECT result"

/-- Run a SELECT query with given parameters. -/
def selectWith (P : Params) (q : Str) : Except Str (List Mu) := do
  match ← runString P q with
  | .select s => return s
  | _ => throw k!"not a SELECT result"

/-- A result multiset equals a printed table (as multisets of solutions). -/
def resIs (r : Except Str (List Mu)) (t : ResultTable) : Bool :=
  match r with
  | .ok s => musEq s t.mus
  | .error _ => false

/-- A result multiset equals a printed table up to the blank node relabelling `f`. -/
def resIsUpTo (f : List (Str × Str)) (r : Except Str (List Mu)) (t : ResultTable) : Bool :=
  match r with
  | .ok s => musEqUpTo f s t
  | .error _ => false

/-- The query fails (parse error, translation error or evaluation error). -/
def isErr {α} : Except Str α → Bool
  | .ok _ => false
  | .error _ => true

/-- The computation succeeds. -/
def isOk {α} : Except Str α → Bool
  | .ok _ => true
  | .error _ => false

/-- Run a CONSTRUCT query on the data. -/
def constructOn (data q : Str) : Except Str Graph := do
  let g ← readData data
  match ← runString (withDataset ⟨g, []⟩) q with
  | .graph h => return h
  | _ => throw k!"not a graph result"

/-! ## Terms of printed results -/

def iri (s : Str) : Option Term := some (.iri s)
def slit (s : Str) : Option Term := some (.lit ⟨s, none, none⟩)
def llit (s l : Str) : Option Term := some (.lit ⟨s, none, some l⟩)
def ilit (s : Str) : Option Term := some (.lit ⟨s, some xsdInteger, none⟩)
def dlit (s : Str) : Option Term := some (.lit ⟨s, some xsdDecimal, none⟩)
def tlit (s d : Str) : Option Term := some (.lit ⟨s, some d, none⟩)
def bnd (s : Str) : Option Term := some (.bnode s)
def unb : Option Term := none

/-! ## Pattern-level helpers -/

/-- The triple patterns of the top group of the WHERE clause of a query. -/
def whereTriples (q : Str) : List PTriple :=
  match parseQuery q with
  | .ok qu =>
    match qu.level with
    | .mk _ _ _ (.group els) _ _ _ _ _ _ => els.flatMap fun | .triples ts => ts | _ => []
    | _ => []
  | .error _ => []

/-- Rename blank nodes inside a term-or-variable. -/
def TV.renameB (f : List (Str × Str)) : TV → TV
  | .term t => .term (t.renameB f)
  | v => v

/-- Two lists of triple patterns are the same set up to the blank node bijection `f`
(4.1.4 "allocate a unique blank node label (here "b57")": the printed labels are examples). -/
def ptIsoBy (f : List (Str × Str)) (a b : List PTriple) : Bool :=
  isBijection f &&
  let a' := a.map fun (s, p, o) => (s.renameB f, p, o.renameB f)
  a'.all (b.contains ·) && b.all (a'.contains ·) && a'.length == b.length

/-- Prefix declarations shared by the section 4 examples. -/
def pfx4 : Str := k!"PREFIX : <http://example.org/ns#> PREFIX foaf: <http://xmlns.com/foaf/0.1/> PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> "

/-- The triple patterns of a group written in the section 4 examples (with `pfx4`). -/
def pat4 (body : Str) : List PTriple := whereTriples (pfx4 ++ k!"SELECT * WHERE { " ++ body ++ k!" }")

/-- A pattern blank node written with label `l` in a query. -/
def qb (l : Str) : Str := k!".l" ++ l

/-- An allocated pattern blank node number `n`. -/
def ab (n : Nat) : Str := k!".b" ++ natChars n

end Owl2Verify.SemWeb.Full.SparqlQueryForms
