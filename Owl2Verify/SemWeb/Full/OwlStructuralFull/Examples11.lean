import Owl2Verify.SemWeb.Full.OwlStructuralFull.Semantics

/-!
# OWL 2 Structural Specification: validation of Section 11 and of the prose semantics

Part 7 of `Owl2Verify.SemWeb.Full.OwlStructuralFull`: the worked examples of Section 11, the
headline findings of the earlier fragment audit (`Owl2Verify/SemWeb/OwlStructural.lean`,
OWLSTRUCT-1 and OWLSTRUCT-4) re-stated against the full model, erratum 6, and a few entailments
that the document states in prose.
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull.Examples11

open Owl2Verify.SemWeb.Full.OwlStructuralFull

/-- Example IRIs `a:x`. -/
def a (x : String) : IRI := ⟨"a:" ++ x⟩
/-- Named object property `a:x`. -/
def op (x : String) : ObjectPropertyExpression := .ObjectProperty (a x)
/-- Named individual `a:x`. -/
def ni (x : String) : Individual := .NamedIndividual (a x)
/-- Anonymous individual `_:x`. -/
def an (x : String) : Individual := .AnonymousIndividual ("_:" ++ x)

/-! ## §11.1 simple object properties: the hasUncle example -/

/-- The three axioms of the §11.1 example. -/
def uncleAx : List Axiom :=
  [.SubObjectPropertyOf [] (.ObjectPropertyChain [op "hasFather", op "hasBrother"]) (op "hasUncle"),
   .SubObjectPropertyOf [] (.ope (op "hasUncle")) (op "hasRelative"),
   .SubObjectPropertyOf [] (.ope (op "hasBiologicalFather")) (op "hasFather")]

/-- "a:hasUncle ... is not simple. Consequently, the object property a:hasRelative is not simple
either ... In contrast, the object property a:hasBiologicalFather is simple, and so is
a:hasFather." -/
theorem uncle_simple_decide :
    simpleB .literal uncleAx 10 (op "hasUncle") = some false ∧
    simpleB .literal uncleAx 10 (op "hasRelative") = some false ∧
    simpleB .literal uncleAx 10 (op "hasBiologicalFather") = some true ∧
    simpleB .literal uncleAx 10 (op "hasFather") = some true := by decide

theorem uncle_simple :
    ¬ Simple .literal uncleAx (op "hasUncle") ∧ ¬ Simple .literal uncleAx (op "hasRelative") ∧
    Simple .literal uncleAx (op "hasBiologicalFather") ∧ Simple .literal uncleAx (op "hasFather") := by
  obtain ⟨h1, h2, h3, h4⟩ := uncle_simple_decide
  rw [simpleB_correct h1, simpleB_correct h2, simpleB_correct h3, simpleB_correct h4]
  decide

/-! ## §11.2 Restriction on Datatypes: the SSN / TIN / TaxNumber example -/

/-- The datatype definitions of the §11.2 example (declarations omitted; they add no edges). -/
def taxAx : List Axiom :=
  [.DatatypeDefinition [] (a "SSN") (.DatatypeRestriction (xsd "string")
      [(xsd "pattern", ⟨"[0-9]{3}-[0-9]{2}-[0-9]{4}", xsd "string"⟩)]),
   .DatatypeDefinition [] (a "TIN") (.DatatypeRestriction (xsd "string")
      [(xsd "pattern", ⟨"[0-9]{11}", xsd "string"⟩)]),
   .DatatypeDefinition [] (a "TaxNumber") (.DataUnionOf [.Datatype (a "SSN"), .Datatype (a "TIN")])]

/-- "if an axiom defining a:SSN in terms of a:TIN and a:TaxNumber were added to the above axioms
... no ordering < satisfying the mentioned restrictions exists for the extended axiom set." -/
def taxAxCyclic : List Axiom :=
  taxAx ++ [.DatatypeDefinition [] (a "SSN") (.DataUnionOf [.Datatype (a "TIN"), .Datatype (a "TaxNumber")])]

theorem tax_order_decide :
    datatypeOrderB taxAx 10 = some true ∧ datatypeOrderB taxAxCyclic 10 = some false := by decide

theorem tax_order : DatatypeOrderExists taxAx ∧ ¬ DatatypeOrderExists taxAxCyclic := by
  obtain ⟨h1, h2⟩ := tax_order_decide
  rw [datatypeOrderB_correct h1, datatypeOrderB_correct h2]
  decide

/-! ## §11.2 Restriction on the Property Hierarchy: the three examples -/

/-- The hasAuntInLaw ontology. -/
def auntAx : List Axiom :=
  [.SubObjectPropertyOf [] (.ObjectPropertyChain [op "hasFather", op "hasBrother"]) (op "hasUncle"),
   .SubObjectPropertyOf [] (.ObjectPropertyChain [op "hasUncle", op "hasWife"]) (op "hasAuntInLaw")]

/-- The order exactly as printed in the document: "a:hasFather < a:hasUncle, a:hasBrother <
a:hasUncle, a:hasUncle < a:hasAuntInLaw, a:hasWife < a:hasAuntInLaw". -/
def auntOrderPrinted : Edges ObjectPropertyExpression :=
  [(op "hasFather", op "hasUncle"), (op "hasBrother", op "hasUncle"),
   (op "hasUncle", op "hasAuntInLaw"), (op "hasWife", op "hasAuntInLaw")]

/-- The printed pairs closed under the first condition (`INV(OP1) < OP2`) and transitivity. -/
def auntOrder : Edges ObjectPropertyExpression :=
  closureN (auntOrderPrinted ++ auntOrderPrinted.map (fun p => (INV p.1, p.2))) 3

/-- The printed list itself is neither transitive nor closed under the first condition, so it
is not literally "the partial order < given below"; its closure is a valid certificate. -/
theorem aunt_hierarchy_decide :
    hierarchyCertificateB .literal auntAx auntOrderPrinted 10 = false ∧
    hierarchyCertificateB .literal auntAx auntOrder 10 = true := by decide

theorem aunt_hierarchy : PropertyHierarchyOK .literal auntAx :=
  hierarchyCertificate_sound aunt_hierarchy_decide.2

/-- The cyclic hasUncle / hasBrother ontology. -/
def cyclicAx : List Axiom :=
  [.SubObjectPropertyOf [] (.ObjectPropertyChain [op "hasFather", op "hasBrother"]) (op "hasUncle"),
   .SubObjectPropertyOf [] (.ObjectPropertyChain [op "hasChild", op "hasUncle"]) (op "hasBrother")]

/-- "we need a:hasBrother < a:hasUncle (due to the first axiom) and a:hasUncle < a:hasBrother (due
to the second axiom) ... this contradicts the requirement that < is irreflexive. Thus, an order <
satisfying all the required conditions does not exist." -/
theorem cyclic_hierarchy : ¬ PropertyHierarchyOK .literal cyclicAx := by
  rintro ⟨lt, -, hirr, htr, -, -, hch⟩
  have h1 := hch [] _ _ (by decide : Axiom.SubObjectPropertyOf []
    (.ObjectPropertyChain [op "hasFather", op "hasBrother"]) (op "hasUncle") ∈ cyclicAx) (by decide)
  have h2 := hch [] _ _ (by decide : Axiom.SubObjectPropertyOf []
    (.ObjectPropertyChain [op "hasChild", op "hasUncle"]) (op "hasBrother") ∈ cyclicAx) (by decide)
  have hBU : lt (op "hasBrother") (op "hasUncle") := by
    rcases h1 with h | h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h _ (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  have hUB : lt (op "hasUncle") (op "hasBrother") := by
    rcases h2 with h | h | h | h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h _ (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  exact hirr _ (htr _ _ _ hBU hUB)

/-- "SubObjectPropertyOf( ObjectPropertyChain( a:hasChild a:hasSibling ) a:hasChild ) ... axioms
of this form do not violate the restriction on the property hierarchy." -/
def siblingAx : List Axiom :=
  [.SubObjectPropertyOf [] (.ObjectPropertyChain [op "hasChild", op "hasSibling"]) (op "hasChild")]

theorem sibling_hierarchy : PropertyHierarchyOK .literal siblingAx :=
  hierarchyCertificate_sound (lt := [(op "hasSibling", op "hasChild"),
    (INV (op "hasSibling"), op "hasChild")]) (fuel := 5) (by decide)

/-! ## §11.2 Restrictions on the Usage of Anonymous Individuals -/

/-- The Francis example: "The connections ... can be understood as a tree that contains _:a1 as
its root." -/
def francisAx : List Axiom :=
  [.ObjectPropertyAssertion [] (op "hasChild") (ni "Francis") (an "a1"),
   .ObjectPropertyAssertion [] (op "hasChild") (an "a1") (ni "Meg"),
   .ObjectPropertyAssertion [] (op "hasChild") (an "a1") (ni "Chris"),
   .ObjectPropertyAssertion [] (op "hasChild") (an "a1") (ni "Stewie")]

/-- OWLSTRUCT-4 re-stated: under the literal third condition ("at most one assertion ... with a a
named individual") the document's own positive example is rejected; it passes only under the
per-named-individual reading. -/
theorem francis_readings :
    anonymousIndividualsOK .literal francisAx = false ∧
    anonymousIndividualsOK .perNamed francisAx = true := by decide

/-- The two negative examples ("the following ontology does not satisfy the restrictions"). -/
theorem anon_negative :
    anonymousIndividualsOK .perNamed
      [.ObjectPropertyAssertion [] (op "hasSibling") (an "b1") (an "b2"),
       .ObjectPropertyAssertion [] (op "hasSibling") (an "b2") (an "b3"),
       .ObjectPropertyAssertion [] (op "hasSibling") (an "b3") (an "b1")] = false ∧
    anonymousIndividualsOK .perNamed
      [.ObjectPropertyAssertion [] (op "hasChild") (an "b1") (an "b2"),
       .ObjectPropertyAssertion [] (op "hasDaughter") (an "b1") (an "b2")] = false := by decide

/-! ## OWLSTRUCT-1 re-stated: n-ary EquivalentObjectProperties -/

/-- The earlier audit's axiom set `[EquivalentObjectProperties(r s t), TransitiveObjectProperty(t),
FunctionalObjectProperty(r)]`. -/
def equivAx : List Axiom :=
  [.EquivalentObjectProperties [] [op "r", op "s", op "t"],
   .TransitiveObjectProperty [] (op "t"),
   .FunctionalObjectProperty [] (op "r")]

/-- Under the literal text (edges only for "EquivalentObjectProperties( OPE1 OPE2 )") the simple
role restriction is met; under the pairwise reading it is not. -/
theorem equiv_readings :
    simpleRolesB .literal .own equivAx 10 = some true ∧
    simpleRolesB .pairwise .own equivAx 10 = some false := by decide

/-- ... although `r` is semantically transitive in every model, so the functional property `r`
is, in substance, a transitive one. -/
theorem equiv_r_transitive :
    EntailsProse equivAx (.TransitiveObjectProperty [] (op "r")) := by
  intro Δ V I _ hAx x y z hxy hyz
  have he : Axiom.sat I (.EquivalentObjectProperties [] [op "r", op "s", op "t"]) :=
    hAx _ (by decide)
  have ht : Axiom.sat I (.TransitiveObjectProperty [] (op "t")) := hAx _ (by decide)
  have hrt : ∀ x y, I.ope (op "r") x y ↔ I.ope (op "t") x y :=
    he (op "r") (by decide) (op "t") (by decide)
  exact (hrt x z).mpr (ht x y z ((hrt x y).mp hxy) ((hrt y z).mp hyz))

/-! ## Scope of "contains only simple object properties" -/

/-- With the literal scope (every object property contained in the class expression) a
transitive property nested inside a cardinality filler is forbidden; with the scope of the
restriction's own property it is allowed. -/
def scopeAx : List Axiom :=
  [.TransitiveObjectProperty [] (op "t"),
   .SubClassOf [] (.Class (a "C"))
      (.ObjectMaxCardinality 1 (op "p") (some (.ObjectSomeValuesFrom (op "t") (.Class owlThing))))]

theorem scope_readings :
    simpleRolesB .literal .own scopeAx 10 = some true ∧
    simpleRolesB .literal .contained scopeAx 10 = some false := by decide

/-! ## owl:topObjectProperty and its inverse -/

/-- "OPE is composite ... if OPE is equal to owl:topObjectProperty": `ObjectInverseOf(
owl:topObjectProperty )` is not equal to it, so it is simple although owl:topObjectProperty is not
and both have the same extension. -/
theorem top_inverse_simple :
    simpleB .literal [] 3 topOPE = some false ∧
    simpleB .literal [] 3 (INV topOPE) = some true := by decide

/-! ## Erratum 6: set-valued arguments with duplicates -/

/-- `DisjointClasses( foo foo bar )` and `DisjointClasses( foo bar )` are structurally
equivalent (set reading of §2.1) ... -/
theorem erratum6_structEq :
    (Axiom.DisjointClasses [] [.Class (a "foo"), .Class (a "foo"), .Class (a "bar")]).structEq
      (.DisjointClasses [] [.Class (a "foo"), .Class (a "bar")]) = true := by decide

/-- ... but the §9.1.3 meaning sentence "CE[i] and CE[j] are disjoint for each 1 ≤ i, j ≤ n such
that i ≠ j", read by position, makes the first one force `foo` to be empty. -/
theorem erratum6_semantics :
    ∀ (Δ V : Type) (I : Interp Δ V),
      Axiom.sat I (.DisjointClasses [] [.Class (a "foo"), .Class (a "foo"), .Class (a "bar")]) →
      ∀ x, ¬ I.cls (a "foo") x := by
  intro Δ V I h x hx
  simp only [Axiom.sat, List.pairwise_cons] at h
  exact h.1 (.Class (a "foo")) (by simp) x ⟨hx, hx⟩

/-! ## Entailments stated in the prose -/

/-- §8.3.2: the a:Peter / a:Meg / a:Megan ontology "entails the following assertion:
SameIndividual( a:Meg a:Megan )". -/
theorem meg_megan :
    EntailsProse
      [.ObjectPropertyAssertion [] (op "hasDaughter") (ni "Peter") (ni "Meg"),
       .ObjectPropertyAssertion [] (op "hasDaughter") (ni "Peter") (ni "Megan"),
       .ClassAssertion [] (.ObjectMaxCardinality 1 (op "hasDaughter") none) (ni "Peter")]
      (.SameIndividual [] [ni "Meg", ni "Megan"]) := by
  intro Δ V I hb hAx
  have h1 := hAx _ (List.mem_cons_self ..)
  have h2 := hAx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hAx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Axiom.sat, ClassExpression.sem] at h1 h2 h3
  have hm := (atMost_one_iff _).mp h3
  have hsame : I.indiv (ni "Meg") = I.indiv (ni "Megan") :=
    hm _ _ ⟨h1, hb.thing _⟩ ⟨h2, hb.thing _⟩
  simp only [Axiom.sat, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl) y (rfl | rfl)
  all_goals first | rfl | exact hsame | exact hsame.symm

/-- §6.1.1 / §9.6.2: `ObjectPropertyAssertion( ObjectInverseOf( a:fatherOf ) a:Stewie a:Peter )`
"Peter is Stewie's father" states the same as `ObjectPropertyAssertion( a:fatherOf a:Peter
a:Stewie )`. -/
theorem inverse_assertion :
    EntailsProse
      [.ObjectPropertyAssertion [] (.ObjectInverseOf (a "fatherOf")) (ni "Stewie") (ni "Peter")]
      (.ObjectPropertyAssertion [] (op "fatherOf") (ni "Peter") (ni "Stewie")) := by
  intro Δ V I _ hAx
  have h := hAx (.ObjectPropertyAssertion [] (.ObjectInverseOf (a "fatherOf")) (ni "Stewie") (ni "Peter"))
    (List.mem_cons_self ..)
  exact h

end Owl2Verify.SemWeb.Full.OwlStructuralFull.Examples11
