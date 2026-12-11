/-
RDFa Core 1.1 - Third Edition, part 4: RDFa Vocabulary Expansion (sections 7.7, 10, 10.1,
10.1.1, 10.2) as a parameterised rule set, and, because the task brief asks for it, the
property copying post-processing step (`rdfa:copy`, `rdfa:Pattern`), which is NOT part of
RDFa Core: it is defined in HTML+RDFa 1.1 (Second Edition) §3.5 and §3.5.1.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Context

namespace Owl2Verify.SemWeb.Full.Rdfa

/-! ## Vocabulary graph (section 10.1) -/

/-- §10.1: "A vocabulary graph is created as follows: Each object IRI in the output graph that
has a subject the current document (base) IRI and a predicate of rdfa:usesVocabulary is
dereferenced. If the dereferencing yields the serialization of an RDF graph, that
serialization is parsed and the resulting graph is merged with the vocabulary graph."
Dereferencing and parsing are a PARAMETER `deref` (`none`: no RDF graph obtained). A failed
dereference yields an `rdfa:VocabReferenceError` message (B.2: "A warning to be used when the
value of a @vocab attribute cannot be dereferenced"). Merging is modelled as union; blank
nodes of different vocabulary documents are assumed to be apart (a property of `deref`). -/
def vocabularyGraph (deref : IRI → Option Graph) (base : IRI) (g : Graph) : Graph × List Message :=
  g.foldl (fun acc t =>
    if t.s == .iri base && t.p == .iri rdfaUsesVocabulary then
      match t.o with
      | .res (.iri v) =>
        match deref v with
        | some vg => (acc.1 ++ vg, acc.2)
        | none => (acc.1, acc.2 ++ [⟨.VocabReferenceError, (cs% "vocabulary could not be dereferenced"), v⟩])
      | _ => acc
    else acc) ([], [])

/-! ## RDFa Vocabulary Entailment (section 10.1.1) -/

/-- §10.1.1 "practical implementations may rely on a subset of the OWL 2 RL Profile's
entailment expressed in rules ... prp-spo1, prp-eqp1, prp-eqp2, cax-sco, cax-eqc1, and
cax-eqc2." The rule bodies are those of OWL 2 Profiles §4.3 (Tables 5 and 7):
- prp-spo1: T(?p1, rdfs:subPropertyOf, ?p2), T(?x, ?p1, ?y) ⟹ T(?x, ?p2, ?y)
- prp-eqp1: T(?p1, owl:equivalentProperty, ?p2), T(?x, ?p1, ?y) ⟹ T(?x, ?p2, ?y)
- prp-eqp2: T(?p1, owl:equivalentProperty, ?p2), T(?x, ?p2, ?y) ⟹ T(?x, ?p1, ?y)
- cax-sco: T(?c1, rdfs:subClassOf, ?c2), T(?x, rdf:type, ?c1) ⟹ T(?x, rdf:type, ?c2)
- cax-eqc1: T(?c1, owl:equivalentClass, ?c2), T(?x, rdf:type, ?c1) ⟹ T(?x, rdf:type, ?c2)
- cax-eqc2: T(?c1, owl:equivalentClass, ?c2), T(?x, rdf:type, ?c2) ⟹ T(?x, rdf:type, ?c1) -/
inductive RuleId where
  | prpSpo1 | prpEqp1 | prpEqp2 | caxSco | caxEqc1 | caxEqc2
  /-- the schema rules of OWL 2 RL Table 9 over the same five terms, used by the stronger regime
  of §10.1.1 ("Processors may, of course, choose to follow more powerful entailment regimes"):
  scm-sco: T(?c1, rdfs:subClassOf, ?c2), T(?c2, rdfs:subClassOf, ?c3) ⟹ T(?c1, rdfs:subClassOf, ?c3);
  scm-eqc1: T(?c1, owl:equivalentClass, ?c2) ⟹ both subclass triples;
  scm-eqc2: both subclass triples ⟹ T(?c1, owl:equivalentClass, ?c2); scm-spo, scm-eqp1,
  scm-eqp2: the same for properties. -/
  | scmSco | scmEqc1 | scmEqc2 | scmSpo | scmEqp1 | scmEqp2
  deriving DecidableEq, Repr

/-- The consequences of one rule applied to one schema triple `ax` over the graph `T`. -/
def applyRule (T : Graph) (r : RuleId) (ax : Triple) : Graph :=
  match ax.o with
  | .lit _ => []
  | .res c2 =>
    let c1 := ax.s
    match r with
    | .prpSpo1 => if ax.p == .iri rdfsSubPropertyOf then
        T.filterMap (fun t => if t.p == c1 then some ⟨t.s, c2, t.o⟩ else none) else []
    | .prpEqp1 => if ax.p == .iri owlEquivalentProperty then
        T.filterMap (fun t => if t.p == c1 then some ⟨t.s, c2, t.o⟩ else none) else []
    | .prpEqp2 => if ax.p == .iri owlEquivalentProperty then
        T.filterMap (fun t => if t.p == c2 then some ⟨t.s, c1, t.o⟩ else none) else []
    | .caxSco => if ax.p == .iri rdfsSubClassOf then
        T.filterMap (fun t => if t.p == .iri rdfType && t.o == .res c1 then
          some ⟨t.s, .iri rdfType, .res c2⟩ else none) else []
    | .caxEqc1 => if ax.p == .iri owlEquivalentClass then
        T.filterMap (fun t => if t.p == .iri rdfType && t.o == .res c1 then
          some ⟨t.s, .iri rdfType, .res c2⟩ else none) else []
    | .caxEqc2 => if ax.p == .iri owlEquivalentClass then
        T.filterMap (fun t => if t.p == .iri rdfType && t.o == .res c2 then
          some ⟨t.s, .iri rdfType, .res c1⟩ else none) else []
    | .scmSco => if ax.p == .iri rdfsSubClassOf then
        T.filterMap (fun t => if t.p == .iri rdfsSubClassOf && t.s == c2 then
          some ⟨c1, .iri rdfsSubClassOf, t.o⟩ else none) else []
    | .scmEqc1 => if ax.p == .iri owlEquivalentClass then
        [⟨c1, .iri rdfsSubClassOf, .res c2⟩, ⟨c2, .iri rdfsSubClassOf, .res c1⟩] else []
    | .scmEqc2 => if ax.p == .iri rdfsSubClassOf && T.contains ⟨c2, .iri rdfsSubClassOf, .res c1⟩ then
        [⟨c1, .iri owlEquivalentClass, .res c2⟩] else []
    | .scmSpo => if ax.p == .iri rdfsSubPropertyOf then
        T.filterMap (fun t => if t.p == .iri rdfsSubPropertyOf && t.s == c2 then
          some ⟨c1, .iri rdfsSubPropertyOf, t.o⟩ else none) else []
    | .scmEqp1 => if ax.p == .iri owlEquivalentProperty then
        [⟨c1, .iri rdfsSubPropertyOf, .res c2⟩, ⟨c2, .iri rdfsSubPropertyOf, .res c1⟩] else []
    | .scmEqp2 => if ax.p == .iri rdfsSubPropertyOf && T.contains ⟨c2, .iri rdfsSubPropertyOf, .res c1⟩ then
        [⟨c1, .iri owlEquivalentProperty, .res c2⟩] else []

def allRules : List RuleId := [.prpSpo1, .prpEqp1, .prpEqp2, .caxSco, .caxEqc1, .caxEqc2]

/-- The six schema rules of the stronger regime (OWL 2 RL Table 9 over the five terms of §10.1.1). -/
def schemaRules : List RuleId := [.scmSco, .scmEqc1, .scmEqc2, .scmSpo, .scmEqp1, .scmEqp2]

/-- The stronger regime: the six rules of §10.1.1 and the schema rules. -/
def strongerRules : List RuleId := allRules ++ schemaRules

/-- One round of all rules on `T` (the parameter `rules` selects the rule set; §10.1.1
"Processors may, of course, choose to follow more powerful entailment regimes"). -/
def ruleRound (rules : List RuleId) (T : Graph) : Graph :=
  T.flatMap (fun ax => rules.flatMap (fun r => applyRule T r ax))

/-- Add triples not yet present (keeping the list duplicate-free). -/
def addNew (T : Graph) (new : Graph) : Graph :=
  new.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) T

/-- Closure under the rules, iterated at most `fuel` times (modelling note: the closure only
contains triples over the terms of `T`, so `fuel` at least the number of such triples reaches
the least fixpoint; the loop stops as soon as a round adds nothing). -/
def closure (rules : List RuleId) : Nat → Graph → Graph
  | 0, T => T
  | n + 1, T =>
    let T' := addNew T (ruleRound rules T)
    if T'.length == T.length then T else closure rules n T'

/-- All distinct terms of a graph (used for the fuel bound). -/
def termsOf (g : Graph) : List Term :=
  g.foldl (fun acc t =>
    let acc := if acc.contains (.res t.s) then acc else acc ++ [.res t.s]
    let acc := if acc.contains (.res t.p) then acc else acc ++ [.res t.p]
    if acc.contains t.o then acc else acc ++ [t.o]) []

/-- A sufficient fuel: one round per possible new triple, plus one. -/
def defaultFuel (g : Graph) : Nat := (termsOf g).length ^ 3 + 1

/-- §10.1 "Vocabulary expansion is then performed as follows: The processor operates on the
merge of the default and vocabulary graphs using RDFa Vocabulary Entailment. Add the new
triples inferred from the output graph using this entailment to the (expanded) output graph.
The processor SHOULD NOT add the triples appearing in the vocabulary graph only."
Returns the expanded output graph and the processor messages. -/
def vocabExpand (deref : IRI → Option Graph) (base : IRI) (g : Graph)
    (rules : List RuleId := allRules) : Graph × List Message :=
  let (vg, ms) := vocabularyGraph deref base g
  let merged := addNew g vg
  let c := closure rules (defaultFuel merged) merged
  (addNew g (c.filter (fun t => !vg.contains t)), ms)

/-- §10.2: "If an RDFa processor provides vocabulary expansion, it MUST NOT be performed by
default. Instead, the processor MUST provide an option, vocab_expansion, which, when used,
instructs the RDFa processor to perform a vocabulary expansion before returning the output
graph." -/
def processWithOptions (h : Host) (base : IRI) (root : Node) (deref : IRI → Option Graph)
    (vocab_expansion : Bool := false) (o : Options := {}) : Result :=
  let r := process h base root o
  if vocab_expansion then
    let (g', ms) := vocabExpand deref base r.output
    { r with output := g', messages := r.messages ++ ms }
  else r

/-! ### Structural facts -/

theorem mem_addNew_left (T new : Graph) (t : Triple) (h : t ∈ T) : t ∈ addNew T new := by
  unfold addNew
  induction new generalizing T with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.foldl]
    apply ih
    split
    · exact h
    · exact List.mem_append_left _ h

theorem mem_closure (rules : List RuleId) (n : Nat) (T : Graph) (t : Triple) (h : t ∈ T) :
    t ∈ closure rules n T := by
  induction n generalizing T with
  | zero => simpa [closure] using h
  | succ n ih =>
    simp only [closure]
    split
    · exact h
    · exact ih _ (mem_addNew_left _ _ _ h)

/-- Vocabulary expansion only adds triples: the output graph is contained in its expansion. -/
theorem vocabExpand_extends (deref : IRI → Option Graph) (base : IRI) (g : Graph)
    (rules : List RuleId) (t : Triple) (h : t ∈ g) : t ∈ (vocabExpand deref base g rules).1 := by
  unfold vocabExpand
  exact mem_addNew_left _ _ _ h

/-- §10.2: without `vocab_expansion` the result is the plain output graph. -/
theorem no_expansion_by_default (h : Host) (base : IRI) (root : Node) (deref : IRI → Option Graph)
    (o : Options) : (processWithOptions h base root deref false o).output = (process h base root o).output := rfl

/-! ## Property copying (HTML+RDFa 1.1 §3.5.1; not part of RDFa Core) -/

def rdfaCopy : IRI := rdfaNS ++ (cs% "copy")
def rdfaPattern : IRI := rdfaNS ++ (cs% "Pattern")

/-- HTML+RDFa §3.5.1 rule pattern-copy: "If output graph contains ?subject rdfa:copy ?target,
?target rdf:type rdfa:Pattern, ?target ?predicate ?object then add ?subject ?predicate ?object". -/
def patternCopyRound (G : Graph) : Graph :=
  G.flatMap (fun c =>
    if c.p == .iri rdfaCopy then
      match c.o with
      | .res t =>
        if G.contains ⟨t, .iri rdfType, .res (.iri rdfaPattern)⟩ then
          G.filterMap (fun x => if x.s == t then some ⟨c.s, x.p, x.o⟩ else none)
        else []
      | .lit _ => []
    else [])

/-- "Run the following rule for each rdfa:copy statement in the output graph, and for each new
rdfa:copy statement added as a result of property copying until no new triples are added";
"A processor should cease the pattern-copy rule when no unique triples are generated."
(`fuel` bounds the rounds, as in `closure`.) -/
def patternCopy : Nat → Graph → Graph
  | 0, G => G
  | n + 1, G =>
    let G' := addNew G (patternCopyRound G)
    if G'.length == G.length then G else patternCopy n G'

/-- HTML+RDFa §3.5.1 rule pattern-clean: "If output graph contains ?subject rdfa:copy ?target,
?target rdf:type rdfa:Pattern, ?target ?predicate ?object then remove ?subject rdfa:copy
?target, ?subject rdf:type rdfa:Pattern, ?target ?predicate ?object". -/
def patternClean (G : Graph) : Graph :=
  let uses : List (Resource × Resource) := G.filterMap (fun c =>
    if c.p == .iri rdfaCopy then
      match c.o with
      | .res t => if G.contains ⟨t, .iri rdfType, .res (.iri rdfaPattern)⟩ then some (c.s, t) else none
      | .lit _ => none
    else none)
  G.filter (fun x => !(uses.any (fun st =>
    x == ⟨st.1, .iri rdfaCopy, .res st.2⟩ ||
    x == ⟨st.1, .iri rdfType, .res (.iri rdfaPattern)⟩ ||
    x.s == st.2)))

/-- HTML+RDFa §3.5.1: property copying applied to an output graph. -/
def propertyCopying (G : Graph) : Graph := patternClean (patternCopy (defaultFuel G) G)

end Owl2Verify.SemWeb.Full.Rdfa
