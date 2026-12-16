import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Regimes

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Gap

  Delegated notions as explicit arguments and the documentation obligations of
  SPARQL 1.1 Entailment Regimes: IRI syntax (§1.1.3), the SPARQL grammar
  ("Legal Queries: Any legal SPARQL query"), and the duties to document datatype
  maps (§5.1) and incomplete reasoning (§7.3.2).
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-! ## §1.1.3 IRIs: the syntax of RFC 3987 as an argument -/

/-- §1.1.3 "I is the set of all IRIs": which strings are IRIs is the syntax of RFC 3987, an
argument `isIri`. -/
def Graph.irisValid (isIri : String → Prop) (G : Graph) : Prop :=
  ∀ t ∈ G.terms, ∀ i, t = Term.iri i → isIri i

/-- The same for the datatype IRIs of typed literals. -/
def Graph.datatypeIrisValid (isIri : String → Prop) (G : Graph) : Prop :=
  ∀ t ∈ G.terms, ∀ l dt, t = Term.lit (Literal.typed l dt) → isIri dt

/-- A graph is a legal RDF graph over the IRI syntax `isIri`: well-formed triples with legal IRIs
(also the datatype IRIs). -/
def Graph.legal (isIri : String → Prop) (G : Graph) : Prop :=
  G.wellFormed = true ∧ G.irisValid isIri ∧ G.datatypeIrisValid isIri

/-! ## "Legal Queries: Any legal SPARQL query": the SPARQL grammar as an argument -/

/-- §2 and the regimes' Legal Queries row: the queries are those of the SPARQL 1.1 Query grammar,
given here as the argument `sparqlLegal` over the basic graph patterns of the query. -/
def anyLegalQueryWith (sparqlLegal : List BGP → Prop) : List BGP → Graph → Prop :=
  fun Q _ => sparqlLegal Q

/-- The built-in `anyLegalQuery` is the instance whose grammar is the position condition on
triple patterns (predicates in I ∪ V). -/
theorem anyLegalQuery_eq_with :
    anyLegalQuery = anyLegalQueryWith (fun Q => ∀ B ∈ Q, ∀ tp ∈ B, tp.legal = true) := rfl

/-! ## §5.1 documentation obligation of D-entailment -/

/-- §5.1 "Systems MUST provide a means to determine which datatype map they assume and whether
they impose any limits on datatype lexical forms; such information could, for example, be listed
in supporting documentation."  The means is a record: the datatype map and, per datatype IRI, the
lexical forms the system accepts. -/
structure SystemDatatypeInfo (Val : Type) where
  datatypeMap : DatatypeMap Val
  acceptedLexical : IRI → String → Prop

/-- The information is correct for the setup `C`: it states the datatype map the system assumes,
and the accepted lexical forms are lexical forms of the datatype (a limit only narrows the
lexical space). -/
def SystemDatatypeInfo.Describes {Val : Type} (I : SystemDatatypeInfo Val) (C : CanonicalSetup Val) :
    Prop :=
  I.datatypeMap = C.D ∧
    ∀ dt d, C.D.lookup dt = some d → ∀ l, I.acceptedLexical dt l → d.lexical l

/-- A system without limits describes its setup by the setup itself. -/
theorem describes_unlimited {Val : Type} (C : CanonicalSetup Val) :
    (SystemDatatypeInfo.mk C.D (fun dt l => ∃ d, C.D.lookup dt = some d ∧ d.lexical l)).Describes C := by
  refine ⟨rfl, ?_⟩
  intro dt d hd l ⟨d', hd', hl⟩
  rw [hd] at hd'; cases hd'; exact hl

/-! ## §7.3.2 documentation of incomplete reasoning -/

/-- §7.3.2 "Systems SHOULD state in their accompanying documentation when incomplete reasoning is
used": a system's description says whether its reasoning regarding literals is incomplete and
carries the statement. -/
structure ReasoningDocumentation where
  incompleteReasoning : Bool
  statement : Option String

def ReasoningDocumentation.Complies (d : ReasoningDocumentation) : Prop :=
  d.incompleteReasoning = true → d.statement.isSome = true

/-- A system that returns only explicitly asserted literal values and says so complies; one that
does so silently does not. -/
theorem documented_incomplete_complies :
    (ReasoningDocumentation.mk true (some "only asserted literal values")).Complies ∧
    ¬ (ReasoningDocumentation.mk true none).Complies := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have := h rfl
  simp at this

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
