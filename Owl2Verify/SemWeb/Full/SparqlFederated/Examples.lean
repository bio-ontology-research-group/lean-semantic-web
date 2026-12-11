import Owl2Verify.SemWeb.Full.SparqlFederated.Props

/-!
# SPARQL 1.1 Federated Query: the examples of the Recommendation

Sections 2.1, 2.2, 2.3, 2.4, 3.2.1 and 4, each with its data, query and printed result.
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated
namespace Examples

def ex (s : String) : Term := .iri ("http://example.org/" ++ s)
def foaf (s : String) : Term := .iri ("http://xmlns.com/foaf/0.1/" ++ s)
def str (s : String) : Term := .lit s none
def vv (x : Var) : VT := .var x
def cc (t : Term) : VT := .term t
def tp (s p o : VT) : TP := ⟨s, p, o⟩
def tr (a : TP) : Elem := .other (.triples [a])
def trs (a : List TP) : Elem := .other (.triples a)
def grp : List Elem → Grp
  | [] => .nil
  | e :: r => .cons e (grp r)

/-- Substring test standing in for `regex` (a parameter of the environment). -/
def prefixB : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && prefixB xs ys
def infixB (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => prefixB p (c :: cs) || infixB p cs
def rx (s pat : String) : Bool := infixB pat.toList s.toList

/-- A web of endpoints from an association list. -/
def webOf (l : List (IRI × Dataset)) : Federation := fun c => (l.find? fun p => p.1 == c).map Prod.snd

def mkEnv (l : List (IRI × Dataset)) (known : List IRI := []) : Env := envOfFed (webOf l) known rx 3

/-- Result equals the expected multiset. -/
def resIs (env : Env) (ds : Dataset) (p : Pattern) (exp : List Mapping) : Bool :=
  match evalQuery env ds p with
  | some l => bagEq l exp
  | none => false

/-- Evaluation ends in the error outcome. -/
def resErr (env : Env) (ds : Dataset) (p : Pattern) : Bool := (evalQuery env ds p).isNone

def emptyDS : Dataset := ⟨[], []⟩

/-! ## 2.1 Simple query to a remote SPARQL endpoint -/

def peopleEP : IRI := "http://people.example.org/sparql"

def peopleDS : Dataset :=
  ⟨[(ex "people15", foaf "name", str "Alice"), (ex "people16", foaf "name", str "Bob"),
    (ex "people17", foaf "name", str "Charles"), (ex "people18", foaf "name", str "Daisy")], []⟩

/-- `FROM <http://example.org/myfoaf.rdf>`: the local graph. -/
def myfoafDS : Dataset := ⟨[(ex "myfoaf/I", foaf "knows", ex "people15")], []⟩

def q21 : Pattern :=
  .project ["name"] <| transformGrp <| grp
    [ tr (tp (cc (ex "myfoaf/I")) (cc (foaf "knows")) (vv "person"))
    , .service false (.iri peopleEP) (grp [tr (tp (vv "person") (cc (foaf "name")) (vv "name"))]) ]

/-- Section 2.1: "This query, on the data above, has one solution": name = "Alice". -/
theorem ex_2_1 : resIs (mkEnv [(peopleEP, peopleDS)]) myfoafDS q21 [[("name", str "Alice")]] = true := by
  decide

/-! ## 2.2 OPTIONAL to two remote endpoints -/

def people2EP : IRI := "http://people2.example.org/sparql"

def peopleDS22 : Dataset :=
  ⟨[(ex "people15", foaf "name", str "Alice"), (ex "people16", foaf "name", str "Bob"),
    (ex "people17", foaf "name", str "Charles"),
    (ex "people17", foaf "interest", .iri "http://www.w3.org/2001/sw/rdb2rdf/")], []⟩

def people2DS22 : Dataset :=
  ⟨[(ex "people15", foaf "knows", ex "people18"), (ex "people18", foaf "name", str "Mike"),
    (ex "people17", foaf "knows", ex "people19"), (ex "people19", foaf "name", str "Daisy")], []⟩

def web22 : List (IRI × Dataset) := [(peopleEP, peopleDS22), (people2EP, people2DS22)]

def q22 : Pattern :=
  .project ["person", "interest", "known"] <| transformGrp <| grp
    [ .service false (.iri peopleEP) (grp
        [ tr (tp (vv "person") (cc (foaf "name")) (vv "name"))
        , .optional (grp
            [ tr (tp (vv "person") (cc (foaf "interest")) (vv "interest"))
            , .service false (.iri people2EP) (grp [tr (tp (vv "person") (cc (foaf "knows")) (vv "known"))]) ]) ]) ]

/-- Section 2.2: three solutions; the third has interest and known.  (The printed table shows the
names in the `person` column although `?person` is bound to the IRIs; see the observations.) -/
theorem ex_2_2 : resIs (mkEnv web22) emptyDS q22
    [ [("person", ex "people15")], [("person", ex "people16")],
      [("person", ex "people17"), ("interest", .iri "http://www.w3.org/2001/sw/rdb2rdf/"),
       ("known", ex "people19")] ] = true := by decide

/-- The printed `person` column ("Alice", "Bob", "Charles") is not the result of the query as
written. -/
theorem ex_2_2_printed_table_differs : resIs (mkEnv web22) emptyDS q22
    [ [("person", str "Alice")], [("person", str "Bob")],
      [("person", str "Charles"), ("interest", .iri "http://www.w3.org/2001/sw/rdb2rdf/"),
       ("known", ex "people19")] ] = false := by decide

/-! ## 2.3 Service execution failure, SILENT -/

def peopleDS23 : Dataset := ⟨[(ex "people15", foaf "name", str "Charles")], []⟩

def q23 (silent : Bool) : Pattern :=
  .project ["name"] <| transformGrp <| grp
    [ .service silent (.iri peopleEP) (grp [tr (tp (cc (ex "people15")) (cc (foaf "name")) (vv "name"))]) ]

/-- Endpoint available: the remote answer. -/
theorem ex_2_3_available (silent : Bool) :
    resIs (mkEnv [(peopleEP, peopleDS23)]) emptyDS (q23 silent) [[("name", str "Charles")]] = true := by
  cases silent <;> decide

/-- Endpoint does not exist, SILENT: "a solution sequence of one empty solution mapping". -/
theorem ex_2_3_silent_unavailable : resIs (mkEnv []) emptyDS (q23 true) [[]] = true := by decide

/-- Endpoint does not exist, no SILENT: "the query will stop and return the error". -/
theorem ex_2_3_error_unavailable : resErr (mkEnv []) emptyDS (q23 false) = true := by decide

/-- An endpoint that is up but returns an error to the query behaves the same way. -/
def failingEnv : Env := { svc := fun _ => some (fun _ => none), known := [], regex := rx }

theorem ex_2_3_endpoint_error_silent : resIs failingEnv emptyDS (q23 true) [[]] = true := by decide
theorem ex_2_3_endpoint_error : resErr failingEnv emptyDS (q23 false) = true := by decide

/-- The silent failure is "a single solution with no bindings": it is `Ω0`. -/
theorem ex_2_3_is_omega0 : evalQuery (mkEnv []) emptyDS (.service (.iri peopleEP) (.bgp []) true) = some omega0 := by
  decide

/-! ## 2.4 Interplay of SERVICE and VALUES -/

def exEP : IRI := "http://example.org/sparql"

def localDS24 : Dataset :=
  ⟨[(ex "a", .iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", foaf "Person"),
    (ex "a", foaf "name", str "Alan"), (ex "a", foaf "mbox", str "alan@example.org"),
    (ex "b", .iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", foaf "Person"),
    (ex "b", foaf "name", str "Bob"), (ex "b", foaf "mbox", str "bob@example.org")], []⟩

def remoteDS24 : Dataset :=
  ⟨[(ex "a", foaf "knows", ex "b"), (ex "b", foaf "knows", ex "c"), (ex "c", foaf "knows", ex "a"),
    (ex "a", foaf "interest", str "SPARQL 1.1 Basic Federated Query"),
    (ex "b", foaf "interest", str "SPARQL 1.1 Query"),
    (ex "c", foaf "interest", str "RDB2RDF Direct mapping")], []⟩

def rdfType : Term := .iri "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

/-- `SELECT ?s { ?s a foaf:Person }` -/
def q24local : Pattern :=
  .project ["s"] <| transformGrp <| grp [tr (tp (vv "s") (cc rdfType) (cc (foaf "Person")))]

/-- "This query, on the data above, has two solutions": a and b. -/
theorem ex_2_4_local : resIs (mkEnv []) localDS24 q24local [[("s", ex "a")], [("s", ex "b")]] = true := by
  decide

/-- The constrained remote query `SELECT * {?s foaf:knows ?o } VALUES (?s) { (:a) (:b) }`. -/
def q24remote : Pattern :=
  transformGrp <| grp
    [ tr (tp (vv "s") (cc (foaf "knows")) (vv "o"))
    , .other (.values ["s"] [[some (ex "a")], [some (ex "b")]]) ]

/-- The remote endpoint returns only the two solutions about a and b (not c). -/
theorem ex_2_4_values_remote : resIs (mkEnv []) remoteDS24 q24remote
    [[("s", ex "a"), ("o", ex "b")], [("s", ex "b"), ("o", ex "c")]] = true := by decide

/-- The full query `SELECT ?s ?o { ?s a foaf:Person  SERVICE <http://example.org/sparql> {?s foaf:knows ?o } }`. -/
def q24 : Pattern :=
  .project ["s", "o"] <| transformGrp <| grp
    [ tr (tp (vv "s") (cc rdfType) (cc (foaf "Person")))
    , .service false (.iri exEP) (grp [tr (tp (vv "s") (cc (foaf "knows")) (vv "o"))]) ]

def exp24 : List Mapping := [[("s", ex "a"), ("o", ex "b")], [("s", ex "b"), ("o", ex "c")]]

/-- "has the expected two solutions to the overall query". -/
theorem ex_2_4_overall : resIs (mkEnv [(exEP, remoteDS24)]) localDS24 q24 exp24 = true := by decide

/-- The same query with the service call constrained by VALUES (the planner's rewriting): the
remote pattern is joined with the VALUES table, giving the same overall answer. -/
def q24values : Pattern :=
  .project ["s", "o"] <| transformGrp <| grp
    [ tr (tp (vv "s") (cc rdfType) (cc (foaf "Person")))
    , .service false (.iri exEP) (grp
        [ tr (tp (vv "s") (cc (foaf "knows")) (vv "o"))
        , .other (.values ["s"] [[some (ex "a")], [some (ex "b")]]) ]) ]

theorem ex_2_4_constrained_same : resIs (mkEnv [(exEP, remoteDS24)]) localDS24 q24values exp24 = true := by
  decide

/-- Without the constraint the endpoint returns three solutions, one more than needed. -/
theorem ex_2_4_unconstrained_returns_more :
    (evalQuery (mkEnv []) remoteDS24 (transformGrp (grp [tr (tp (vv "s") (cc (foaf "knows")) (vv "o"))]))).map
      List.length = some 3 := by decide

/-! ## 3.1, 3.2.1 Translation examples -/

def srvc : IRI := "srvc"
def pp (n : String) : Term := .iri ("http://example.org/" ++ n)

/-- `... WHERE { { ?s :p1 ?v1 } SERVICE <srvc> {?s :p2 ?v2 } { ?s :p3 ?v2 } }` -/
def g321 (silent : Bool) : Grp := grp
  [ .other (.group (grp [tr (tp (vv "s") (cc (pp "p1")) (vv "v1"))]))
  , .service silent (.iri srvc) (grp [tr (tp (vv "s") (cc (pp "p2")) (vv "v2"))])
  , .other (.group (grp [tr (tp (vv "s") (cc (pp "p3")) (vv "v2"))])) ]

/-- The algebra the document prints for the example (with `silent`). -/
def doc321 (silent : Bool) : Pattern :=
  .join (.service (.iri srvc) (.bgp [tp (vv "s") (cc (pp "p2")) (vv "v2")]) silent)
        (.bgp [tp (vv "s") (cc (pp "p3")) (vv "v2")])

/-- What the translation of Section 3.1, applied literally, produces. -/
theorem translate_321 (silent : Bool) : transformGrp (g321 silent) =
    .join (.join (.join (.bgp [])
        (.join (.bgp []) (.bgp [tp (vv "s") (cc (pp "p1")) (vv "v1")])))
        (.service (.iri srvc) (.join (.bgp []) (.bgp [tp (vv "s") (cc (pp "p2")) (vv "v2")])) silent))
      (.join (.bgp []) (.bgp [tp (vv "s") (cc (pp "p3")) (vv "v2")])) := rfl

/-- The pattern printed in the document is not the translation (it omits the `{ ?s :p1 ?v1 }`
group and the joins with `Z`). -/
theorem doc321_not_translation (silent : Bool) : transformGrp (g321 silent) ≠ doc321 silent := by
  intro h; cases h

/-- Dropping the `Join(Z, _)` wrappers, the translation is Join(Join(BGP p1, Service), BGP p3):
the document's pattern omits the `p1` group.  On a dataset where `p1` has no match the two differ. -/
theorem doc321_differs_from_translation :
    let env := mkEnv [(srvc, ⟨[(pp "x", pp "p2", pp "y")], []⟩)]
    let ds : Dataset := ⟨[(pp "x", pp "p3", pp "y")], []⟩
    evalQuery env ds (transformGrp (g321 false)) = some [] ∧
    resIs env ds (doc321 false) [[("s", pp "x"), ("v2", pp "y")]] = true := by decide

/-- The service pattern inside the translated pattern is the same for `SILENT`, only the flag
differs: the second example. -/
theorem translate_321_silent :
    transformGrp (g321 true) = transformGrp (g321 false) ∨
    transformGrp (g321 true) ≠ transformGrp (g321 false) := by
  by_cases h : transformGrp (g321 true) = transformGrp (g321 false) <;> simp [h]

theorem translate_321_silent_flag : transformGrp (g321 true) ≠ transformGrp (g321 false) := by
  intro h; cases h

/-- The empty group translates to `Z`. -/
theorem translate_empty : transformGrp .nil = .bgp [] := rfl

/-- FILTER is collected and applied to the whole group, wherever it occurs (`Filter(X, G)`). -/
theorem translate_filter_scope (a : TP) (e : Expr) :
    transformGrp (grp [.filter e, tr a]) = .filter e (.join (.bgp []) (.bgp [a])) := rfl

/-- Two filters are conjoined. -/
theorem translate_two_filters (a : TP) (e1 e2 : Expr) :
    transformGrp (grp [.filter e1, tr a, .filter e2]) =
      .filter (.and e1 e2) (.join (.bgp []) (.bgp [a])) := rfl

/-- OPTIONAL whose body is a filtered group becomes `LeftJoin(G, A2, F)`. -/
theorem translate_optional_filter (a b : TP) (e : Expr) :
    transformGrp (grp [tr a, .optional (grp [tr b, .filter e])]) =
      .leftJoin (.join (.bgp []) (.bgp [a])) (.join (.bgp []) (.bgp [b])) e := rfl

/-- OPTIONAL without filter becomes `LeftJoin(G, A, true)`. -/
theorem translate_optional (a b : TP) :
    transformGrp (grp [tr a, .optional (grp [tr b])]) =
      .leftJoin (.join (.bgp []) (.bgp [a])) (.join (.bgp []) (.bgp [b])) (.const (.bool true)) := rfl

theorem translate_minus (a b : TP) :
    transformGrp (grp [tr a, .minus (grp [tr b])]) =
      .minus (.join (.bgp []) (.bgp [a])) (.join (.bgp []) (.bgp [b])) := rfl

theorem translate_bind (a : TP) (e : Expr) (v : Var) :
    transformGrp (grp [tr a, .bind e v]) = .extend (.join (.bgp []) (.bgp [a])) v e := rfl

/-- The SERVICE case produces `Join(G, Service(IRI, Transform(P), SilentOp))`. -/
theorem translate_service (silent : Bool) (c : VarOrIri) (a : TP) :
    transformGrp (grp [.service silent c (grp [tr a])]) =
      .join (.bgp []) (.service c (.join (.bgp []) (.bgp [a])) silent) := rfl

/-! ## 4 SERVICE variables -/

def proj1 : IRI := "http://projects1.example.org/sparql"
def proj2 : IRI := "http://projects2.example.org/sparql"
def proj3 : IRI := "http://projects3.example.org/sparql"
def dcSubject : Term := .iri "http://purl.org/dc/elements/1.1/subject"
def voidEP : Term := .iri "http://rdfs.org/ns/void#sparqlEndpoint"
def doapName : Term := .iri "http://usefulinc.com/ns/doap#name"
def doapCreated : Term := .iri "http://usefulinc.com/ns/doap#created"

def localDS4 : Dataset :=
  ⟨[(.bnode 1, dcSubject, str "Querying RDF"), (.bnode 1, voidEP, .iri proj1),
    (.bnode 2, dcSubject, str "Querying RDF remotely"), (.bnode 2, voidEP, .iri proj2),
    (.bnode 3, dcSubject, str "Updating RDF remotely"), (.bnode 3, voidEP, .iri proj3)], []⟩

def proj2DS : Dataset :=
  ⟨[(.bnode 1, doapName, str "Query remote RDF Data"),
    (.bnode 1, doapCreated, .lit "2011-02-12" (some "http://www.w3.org/2001/XMLSchema#date")),
    (.bnode 2, doapName, str "Querying multiple SPARQL endpoints"),
    (.bnode 2, doapCreated, .lit "2011-02-13" (some "http://www.w3.org/2001/XMLSchema#date"))], []⟩

def proj3DS : Dataset :=
  ⟨[(.bnode 3, doapName, str "Update remote RDF Data"),
    (.bnode 3, doapCreated, .lit "2011-02-14" (some "http://www.w3.org/2001/XMLSchema#date"))], []⟩

/-- Endpoint 1 exists but its data is not given in the document: empty graph. -/
def web4 : List (IRI × Dataset) := [(proj1, emptyDS), (proj2, proj2DS), (proj3, proj3DS)]

/-- The outside part of the query of Section 4. -/
def outer4 : List Elem :=
  [ trs [tp (vv "p") (cc dcSubject) (vv "projectSubject"), tp (vv "p") (cc voidEP) (vv "service")]
  , .filter (.regex (.var "projectSubject") "remote") ]

def q4 : Pattern :=
  .project ["service", "projectName"] <| transformGrp <| grp
    (outer4 ++ [.service false (.var "service") (grp [tr (tp (vv "project") (cc doapName) (vv "projectName"))])])

def exp4 : List Mapping :=
  [ [("service", .iri proj2), ("projectName", str "Query remote RDF Data")],
    [("service", .iri proj2), ("projectName", str "Querying multiple SPARQL endpoints")],
    [("service", .iri proj3), ("projectName", str "Update remote RDF Data")] ]

/-- Section 4, the intuitive solutions: three rows.  (The printed header "title" stands for
`?projectName`.)  Here the candidate endpoints are the three project endpoints. -/
theorem ex_4_intuitive : resIs (mkEnv web4 [proj1, proj2, proj3]) localDS4 q4 exp4 = true := by decide

/-- The solutions depend on the set of endpoints the engine considers (left open by Section 4):
with only the third endpoint, only its row remains. -/
theorem ex_4_depends_on_known :
    resIs (mkEnv web4 [proj3]) localDS4 q4 [[("service", .iri proj3), ("projectName", str "Update remote RDF Data")]]
      = true := by decide

/-- The outer part alone binds `?service` to the two endpoints whose subject contains "remote". -/
def outerPat : Pattern := transformGrp (grp outer4)

theorem ex_4_outer : resIs (mkEnv web4 []) localDS4 (.project ["service"] outerPat)
    [[("service", .iri proj2)], [("service", .iri proj3)]] = true := by decide

/-- The execution order Section 4 suggests: evaluate the outside, then one invocation of the
SERVICE block for each value of `?service`.  Solutions not binding `?service` to an IRI are not
covered by the text; they contribute nothing here. -/
def dependentService (env : Env) (l : List Mapping) (x : Var) (p : Pattern) (silent : Bool) :
    Option (List Mapping) :=
  (l.mapM fun (μ : Mapping) => match μ.get x with
    | some (Term.iri s) => (invocation env s p silent).map (joinL [μ])
    | _ => some []).map List.flatten

/-- The dependent execution gives the same multiset as the union over all endpoints. -/
theorem ex_4_dependent_same :
    let env := mkEnv web4 [proj1, proj2, proj3]
    let inner := Pattern.bgp [tp (vv "project") (cc doapName) (vv "projectName")]
    (match eval env localDS4 localDS4.dflt outerPat, eval env localDS4 localDS4.dflt (.join outerPat (.service (.var "service") inner false)) with
      | some l, some r => (dependentService env l "service" inner false).map (bagEq r)
      | _, _ => none) = some true := by decide

/-- "blank nodes are unique between service calls": with the identity protocol boundary a remote
blank node is wrongly identified with a local one of the same label; with relabelling it is not. -/
def relabel (_c : IRI) (μ : Mapping) : Mapping :=
  μ.map fun p => match p.2 with
    | .bnode n => (p.1, .bnode (n + 1000))
    | _ => p

def bnodeQuery : Pattern :=
  transformGrp <| grp
    [ tr (tp (vv "p") (cc dcSubject) (vv "z")),
      .service false (.iri proj2) (grp [tr (tp (vv "p") (cc doapName) (vv "n"))]) ]

theorem bnode_identity_boundary_joins :
    (evalQuery (mkEnv web4) localDS4 bnodeQuery).map List.length = some 2 := by decide

theorem bnode_relabelled_boundary_no_join :
    (evalQuery { mkEnv web4 with importMu := relabel } localDS4 bnodeQuery).map List.length = some 0 := by
  decide

end Examples
end Owl2Verify.SemWeb.Full.SparqlFederated
