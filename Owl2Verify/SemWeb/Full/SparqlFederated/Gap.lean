import Owl2Verify.SemWeb.Full.SparqlFederated.Grammar
import Owl2Verify.SemWeb.Full.SparqlFederated.Bounded
/-!
# SPARQL 1.1 Federated Query: arguments and completeness facts added to close gaps

* 1.1.3 "IRI" is a term of SPARQL 1.1 Query (which refers to RFC 3987): the IRI syntax is an
  argument `isIri`, and `Pattern.iris`, `Dataset.iris` collect the IRIs a query or a dataset
  mentions.
* 5 Conformance of query strings: the lexer and the nonterminals of SPARQL 1.1 Query that the
  token stream abstracts are one argument `tokenise`.
* Supplement 2.2: the service-safeness checking algorithm is complete as well as sound.
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated

/-! ## IRIs as an argument (1.1.3) -/

/-- IRIs of a term (datatype IRIs of literals included). -/
def Term.iris : Term → List IRI
  | .iri c => [c]
  | .lit _ (some d) => [d]
  | _ => []

def VT.iris : VT → List IRI
  | .term t => t.iris
  | .var _ => []

def TP.iris (tp : TP) : List IRI := tp.s.iris ++ tp.p.iris ++ tp.o.iris

def VarOrIri.iris : VarOrIri → List IRI
  | .iri c => [c]
  | .var _ => []

def Expr.iris : Expr → List IRI
  | .const t => t.iris
  | .var _ => []
  | .bound _ => []
  | .isIRI e => e.iris
  | .isBlank e => e.iris
  | .isLiteral e => e.iris
  | .eq a b => a.iris ++ b.iris
  | .not e => e.iris
  | .and a b => a.iris ++ b.iris
  | .or a b => a.iris ++ b.iris
  | .regex e _ => e.iris

def Mapping.iris (μ : Mapping) : List IRI := μ.flatMap fun p => p.2.iris

/-- All IRIs mentioned by a pattern: in triple patterns, expressions, VALUES rows, graph names
and service endpoints. -/
def Pattern.iris : Pattern → List IRI
  | .bgp ts => ts.flatMap TP.iris
  | .join a b => a.iris ++ b.iris
  | .leftJoin a b e => a.iris ++ b.iris ++ e.iris
  | .union a b => a.iris ++ b.iris
  | .minus a b => a.iris ++ b.iris
  | .filter e a => e.iris ++ a.iris
  | .extend a _ e => a.iris ++ e.iris
  | .table rows => rows.flatMap Mapping.iris
  | .graph c a => c.iris ++ a.iris
  | .service c a _ => c.iris ++ a.iris
  | .project _ a => a.iris

/-- IRIs mentioned by a dataset (triples and graph names). -/
def Dataset.iris (ds : Dataset) : List IRI :=
  (ds.graphs.flatMap fun g => g.flatMap fun t => t.1.iris ++ t.2.1.iris ++ t.2.2.iris) ++
    ds.named.map Prod.fst

/-- Every IRI of the pattern satisfies the IRI syntax `isIri` (an argument: RFC 3987). -/
def Pattern.IrisValid (isIri : IRI → Bool) (p : Pattern) : Prop := ∀ c ∈ p.iris, isIri c = true

/-- Every IRI of the dataset satisfies the IRI syntax `isIri`. -/
def Dataset.IrisValid (isIri : IRI → Bool) (ds : Dataset) : Prop := ∀ c ∈ ds.iris, isIri c = true

/-- With the toy syntax "starts with http://", a query to a service has a valid endpoint IRI. -/
theorem iris_example :
    (Pattern.service (.iri "http://people.example.org/sparql")
      (.bgp [⟨.var "p", .term (.iri "http://xmlns.com/foaf/0.1/name"), .var "n"⟩]) false).iris =
      ["http://people.example.org/sparql", "http://xmlns.com/foaf/0.1/name"] := by
  decide

/-! ## 5 Conformance of query strings -/

/-- 5 (with the grammar rules [53]-[68] of SPARQL 1.1 Query): a query string conforms when the
tokeniser (the lexer and the nonterminals of the rest of the query grammar, an argument)
yields a token sequence that parses as a group graph pattern. -/
def ConformsString (tokenise : String → Option (List Grammar.Tok)) (s : String) : Prop :=
  ∃ toks, tokenise s = some toks ∧ Grammar.ConformsGGP toks

/-! ## Supplement 2.2: the safeness checking algorithm is complete -/

theorem svcOKb_complete {okb : Pattern → Var → Bool} {ok : Pattern → Var → Prop}
    (h : ∀ v x, ok v x → okb v x = true) :
    ∀ (P : Pattern) (anc : List Pattern), SvcOK ok anc P → SvcOKb okb anc P = true := by
  intro P
  induction P with
  | bgp => intro anc _; rfl
  | table => intro anc _; rfl
  | join a b iha ihb =>
    intro anc hh; simp only [SvcOKb, Bool.and_eq_true]; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | leftJoin a b e iha ihb =>
    intro anc hh; simp only [SvcOKb, Bool.and_eq_true]; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | union a b iha ihb =>
    intro anc hh; simp only [SvcOKb, Bool.and_eq_true]; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | minus a b iha ihb =>
    intro anc hh; simp only [SvcOKb, Bool.and_eq_true]; exact ⟨iha _ hh.1, ihb _ hh.2⟩
  | filter e a iha => intro anc hh; exact iha _ hh
  | extend a v e iha => intro anc hh; exact iha _ hh
  | graph c a iha => intro anc hh; exact iha _ hh
  | project W a iha => intro anc hh; exact iha _ hh
  | service c a s iha =>
    intro anc hh
    simp only [SvcOKb, Bool.and_eq_true]
    refine ⟨?_, iha _ hh.2⟩
    cases c with
    | iri _ => rfl
    | var x =>
      obtain ⟨⟨v, hv, hok⟩, hs⟩ := hh.1
      simp only [Bool.and_eq_true, List.any_eq_true]
      exact ⟨⟨v, hv, h v x hok⟩, iha _ hs⟩

/-- The algorithm decides service-safeness: it accepts exactly the service-safe patterns. -/
theorem safeB_iff (P : Pattern) : safeB P = true ↔ ServiceSafe P :=
  ⟨safeB_sound, fun h => svcOKb_complete (fun v x hx => by simpa using hx) P [] h⟩

end Owl2Verify.SemWeb.Full.SparqlFederated
