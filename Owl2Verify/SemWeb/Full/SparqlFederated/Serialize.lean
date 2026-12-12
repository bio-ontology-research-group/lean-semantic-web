import Owl2Verify.SemWeb.Full.SparqlFederated.Props

/-!
# SPARQL 1.1 Federated Query: "Q is the serialization of P in SPARQL syntax" (Section 3.2)

Section 3.2 sends `SELECT * WHERE Q` to the endpoint, "where Q is the serialization of P in
SPARQL syntax".  The document does not say which serialisation; the requirement it relies on is
that the endpoint, translating `Q` back with Section 3.1 (SPARQL 1.1 Query 18.2), evaluates the
same thing as `P`.  `serialize` maps an algebra expression to a group graph pattern (abstract
syntax, `Grp`), and `serialize_sound` proves that requirement for every pattern built without
`Service` and `Table` (both have their own reason, see the notes on `NoSvcTable`).

The string level (printing tokens with whitespace, prefixes, escapes) is the lexer, a parameter.
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated

/-- Section 3.2: a group graph pattern for an algebra expression.  Every sub-expression is put
in its own nested group, so that the FILTER scoping of Section 3.1 cannot merge filters of
different sub-expressions. -/
def serialize : Pattern → Grp
  | .bgp ts => .cons (.other (.triples ts)) .nil
  | .join a b => .cons (.other (.group (serialize a))) (.cons (.other (.group (serialize b))) .nil)
  | .leftJoin a b e =>
      .cons (.other (.group (serialize a)))
        (.cons (.optional (.cons (.other (.group (serialize b))) (.cons (.filter e) .nil))) .nil)
  | .union a b => .cons (.other (.union (serialize a) (serialize b))) .nil
  | .minus a b => .cons (.other (.group (serialize a))) (.cons (.minus (serialize b)) .nil)
  | .filter e a => .cons (.other (.group (serialize a))) (.cons (.filter e) .nil)
  | .extend a v e => .cons (.other (.group (serialize a))) (.cons (.bind e v) .nil)
  | .table rows =>
      -- VALUES with the variables of all rows, in order of first occurrence
      let vs := (rows.flatMap Mapping.dom).eraseDups
      .cons (.other (.values vs (rows.map fun μ => vs.map μ.get))) .nil
  | .graph c a => .cons (.other (.graph c (serialize a))) .nil
  | .service c a s => .cons (.service s c (serialize a)) .nil
  | .project W a => .cons (.other (.subSelect (some W) (serialize a))) .nil

/-- Patterns without `Service` and without `Table`.  `Service` is excluded because the endpoint
of a nested SERVICE receives the re-translated pattern, which is equivalent but not identical,
and `Env.svc` is an arbitrary function of the pattern; `Table` because a VALUES block lists the
bindings of a row in the order of its variable list, so the rows come back equal as mappings but
not as association lists. -/
def Pattern.NoSvcTable : Pattern → Bool
  | .bgp _ => true
  | .join a b | .leftJoin a b _ | .union a b | .minus a b => a.NoSvcTable && b.NoSvcTable
  | .filter _ a | .extend a _ _ | .graph _ a | .project _ a => a.NoSvcTable
  | .table _ => false
  | .service _ _ _ => false

/-- Section 3.2, the requirement on the serialisation: translating `Q` back (Section 3.1) and
evaluating gives exactly the evaluation of `P`, in every environment, dataset and active graph. -/
theorem serialize_sound (env : Env) (ds : Dataset) :
    ∀ (p : Pattern), p.NoSvcTable = true → ∀ g : Graph,
      eval env ds g (transformGrp (serialize p)) = eval env ds g p := by
  intro p
  induction p with
  | bgp ts => intro _ g; exact eval_join_Z env ds g _
  | join a b iha ihb =>
    intro h g
    simp only [Pattern.NoSvcTable, Bool.and_eq_true] at h
    show eval env ds g (.join (.join (.bgp []) (transformGrp (serialize a))) (transformGrp (serialize b))) = _
    have ha := iha h.1 g; have hb := ihb h.2 g
    have hz := eval_join_Z env ds g (transformGrp (serialize a))
    simp only [eval] at hz ⊢
    rw [hz, ha, hb]
  | leftJoin a b e iha ihb =>
    intro h g
    simp only [Pattern.NoSvcTable, Bool.and_eq_true] at h
    show eval env ds g (.leftJoin (.join (.bgp []) (transformGrp (serialize a)))
      (.join (.bgp []) (transformGrp (serialize b))) e) = _
    have ha := iha h.1 g; have hb := ihb h.2 g
    have hza := eval_join_Z env ds g (transformGrp (serialize a))
    have hzb := eval_join_Z env ds g (transformGrp (serialize b))
    rw [eval, hza, hzb, ha, hb, eval]
  | union a b iha ihb =>
    intro h g
    simp only [Pattern.NoSvcTable, Bool.and_eq_true] at h
    show eval env ds g (.join (.bgp []) (.union (transformGrp (serialize a)) (transformGrp (serialize b)))) = _
    rw [eval_join_Z, eval, iha h.1 g, ihb h.2 g, eval]
  | minus a b iha ihb =>
    intro h g
    simp only [Pattern.NoSvcTable, Bool.and_eq_true] at h
    show eval env ds g (.minus (.join (.bgp []) (transformGrp (serialize a))) (transformGrp (serialize b))) = _
    rw [eval, eval_join_Z, iha h.1 g, ihb h.2 g, eval]
  | filter e a iha =>
    intro h g
    show eval env ds g (.filter (conj e []) (.join (.bgp []) (transformGrp (serialize a)))) = _
    rw [eval, eval_join_Z, iha h g, conj, eval]
  | extend a v e iha =>
    intro h g
    show eval env ds g (.extend (.join (.bgp []) (transformGrp (serialize a))) v e) = _
    rw [eval, eval_join_Z, iha h g, eval]
  | table rows => intro h; simp [Pattern.NoSvcTable] at h
  | graph c a iha =>
    intro h g
    show eval env ds g (.join (.bgp []) (.graph c (transformGrp (serialize a)))) = _
    rw [eval_join_Z]
    cases c with
    | iri c =>
      simp only [eval]
      cases ds.graphOf c with
      | none => rfl
      | some g' => exact iha h g'
    | var x =>
      simp only [eval]
      have : (fun p : IRI × Graph => (eval env ds p.2 (transformGrp (serialize a))).map (joinL [[(x, Term.iri p.1)]])) =
          (fun p : IRI × Graph => (eval env ds p.2 a).map (joinL [[(x, Term.iri p.1)]])) := by
        funext p; rw [iha h p.2]
      rw [this]
  | service c a s _ => intro h; simp [Pattern.NoSvcTable] at h
  | project W a iha =>
    intro h g
    show eval env ds g (.join (.bgp []) (.project W (transformGrp (serialize a)))) = _
    rw [eval_join_Z, eval, iha h g, eval]

/-- The serialisation of the 3.2.1 SERVICE example body (`BGP(?s :p2 ?v2)`) is the group
`{ ?s :p2 ?v2 }`. -/
example (t : TP) : serialize (.bgp [t]) = .cons (.other (.triples [t])) .nil := rfl

/-- A filter inside an OPTIONAL survives the round trip as the LeftJoin condition. -/
example (a b : TP) (e : Expr) :
    transformGrp (serialize (.leftJoin (.bgp [a]) (.bgp [b]) e)) =
      .leftJoin (.join (.bgp []) (.join (.bgp []) (.bgp [a])))
        (.join (.bgp []) (.join (.bgp []) (.bgp [b]))) e := rfl

end Owl2Verify.SemWeb.Full.SparqlFederated
