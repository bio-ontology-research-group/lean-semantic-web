import Owl2Verify.SemWeb.Full.OwlXml.Document

/-!
# General facts about the mapping

Part 9 of `Owl2Verify.SemWeb.Full.OwlXml`: statements proved for ALL trees / parameters (the
other files check examples).

* `fromXml` accepts only trees that satisfy the schema and the prose constraints;
* an absolute IRI is not changed by resolution (Section 3.1 with RFC 3986 5.2.2);
* "one, and exactly one, of an IRI attribute or an abbreviatedIRI attribute";
* the structure-to-XML direction produces an `Ontology` element in the OWL namespace.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-- `fromXml` succeeds only on schema-valid trees that satisfy the prose constraints of
Section 3.1. -/
theorem fromXml_ok_valid {P : Params} {b : IRI} {root : XNode} {d : OntologyDocument}
    (h : fromXml P b root = .ok d) : SchemaValid P root ∧ ProseOk P root := by
  unfold fromXml at h
  cases hv : validateDoc P root ++ proseErrors P root with
  | nil =>
      have := List.append_eq_nil_iff.mp hv
      exact ⟨this.1, this.2⟩
  | cons e es => rw [hv] at h; simp at h

/-- Conversely, an invalid tree is reported with the first error. -/
theorem fromXml_error_of_invalid {P : Params} {b : IRI} {root : XNode} {e : Err} {es : List Err}
    (h : validateDoc P root ++ proseErrors P root = e :: es) : fromXml P b root = .error e := by
  unfold fromXml
  rw [h]

/-- An absolute `xsd:anyURI` value is not changed by resolution (up to whitespace collapse). -/
theorem anyURIValue_absolute (P : Params) (c : Ctx) (v : String)
    (hu : P.isAnyURI (collapse v) = true) (ha : P.isAbsolute (collapse v) = true) :
    anyURIValue P c v = .ok (collapse v) := by
  unfold anyURIValue
  simp [hu, P.resolve_absolute c.base _ ha, pure, Except.pure]

/-- Both `IRI` and `abbreviatedIRI` present: rejected. -/
theorem entityIRI_both (P : Params) (c : Ctx) (attrs : List (QName × String)) (w : String)
    (v a : String) (h1 : lookupAttr attrs (attrName "IRI") = some v)
    (h2 : lookupAttr attrs (attrName "abbreviatedIRI") = some a) :
    entityIRI P c attrs w = .error ⟨"iri-attribute-count", w⟩ := by
  unfold entityIRI
  rw [h1, h2]
  rfl

/-- Neither present: rejected. -/
theorem entityIRI_none (P : Params) (c : Ctx) (attrs : List (QName × String)) (w : String)
    (h1 : lookupAttr attrs (attrName "IRI") = none)
    (h2 : lookupAttr attrs (attrName "abbreviatedIRI") = none) :
    entityIRI P c attrs w = .error ⟨"iri-attribute-count", w⟩ := by
  unfold entityIRI
  rw [h1, h2]
  rfl

/-- Exactly the `IRI` attribute: the (resolved) value. -/
theorem entityIRI_iri (P : Params) (c : Ctx) (attrs : List (QName × String)) (w : String)
    (v : String) (h1 : lookupAttr attrs (attrName "IRI") = some v)
    (h2 : lookupAttr attrs (attrName "abbreviatedIRI") = none) :
    entityIRI P c attrs w = anyURIValue P c v := by
  unfold entityIRI
  rw [h1, h2]

/-- Exactly the `abbreviatedIRI` attribute: the expansion. -/
theorem entityIRI_abbrev (P : Params) (c : Ctx) (attrs : List (QName × String)) (w : String)
    (a : String) (h1 : lookupAttr attrs (attrName "IRI") = none)
    (h2 : lookupAttr attrs (attrName "abbreviatedIRI") = some a) :
    entityIRI P c attrs w = expandAbbrev c a := by
  unfold entityIRI
  rw [h1, h2]

/-- An undeclared prefix is an error. -/
theorem expandAbbrev_undeclared (c : Ctx) (s : String) (h : PrefixedName.test s = true)
    (hp : c.prefixes.find? (fun p => p.1 == prefixOf s) = none) :
    expandAbbrev c s = .error ⟨"undeclared-prefix", s⟩ := by
  unfold expandAbbrev
  simp [h, hp, fail]

/-- A declared prefix: the prefix IRI followed by the remainder. -/
theorem expandAbbrev_declared (c : Ctx) (s : String) (h : PrefixedName.test s = true)
    (p : String × IRI) (hp : c.prefixes.find? (fun q => q.1 == prefixOf s) = some p) :
    expandAbbrev c s = .ok (p.2 ++ String.ofList (s.toList.drop ((prefixOf s).toList.length + 1))) := by
  unfold expandAbbrev
  simp [h, hp, pure, Except.pure]

/-- The root of `toXml` is the `Ontology` element of the OWL namespace. -/
theorem toXml_root (d : OntologyDocument) : (toXml d).qname = owlName "Ontology" := by
  simp [toXml, oel, XNode.mk, XNode.qname]

/-- A literal element is a `Literal` element of the OWL namespace. -/
theorem litNode_name (l : Literal) : (litNode l).qname = owlName "Literal" := by
  cases l <;> simp [litNode, oel, XNode.mk, XNode.qname]

/-- Round trip of literals without `xml:base` interference: the mapping of the element written
for a literal gives the literal back, for plain and language-tagged literals with a non-empty
tag, and for typed literals whose datatype IRI is an unchanged absolute `anyURI`. -/
theorem parseLiteral_plain (P : Params) (c : Ctx) (l : String) :
    parseLiteral P c (litNode (.plain l)) = .ok (.plain l) := by
  simp [parseLiteral, litNode, oel, openElem, XNode.mk, XNodes.ofList, XNode.elemKids, XNode.children,
    XNodes.toList, XNode.textContent, Ctx.enter, lookupAttr, owlName, attrName, xmlAttr, bind, Except.bind,
    pure, Except.pure, XNode.textContent, String.join]

/-- An absolute `anyURI` without whitespace to collapse: resolution leaves it unchanged. -/
def AbsIRI (P : Params) (i : IRI) : Prop :=
  collapse i = i ∧ P.isAnyURI i = true ∧ P.isAbsolute i = true

theorem anyURIValue_absIRI (P : Params) (c : Ctx) (i : IRI) (h : AbsIRI P i) :
    anyURIValue P c i = .ok i := by
  obtain ⟨h1, h2, h3⟩ := h
  have := anyURIValue_absolute P c i (by rw [h1]; exact h2) (by rw [h1]; exact h3)
  rw [h1] at this
  exact this

/-- Language-tagged literals with a non-empty tag read back. -/
theorem parseLiteral_lang (P : Params) (c : Ctx) (l t : String) (ht : t ≠ "") :
    parseLiteral P c (litNode (.lang l t)) = .ok (.lang l t) := by
  simp [parseLiteral, litNode, oel, openElem, XNode.mk, XNodes.ofList, XNode.elemKids, XNode.children,
    XNodes.toList, XNode.textContent, Ctx.enter, lookupAttr, owlName, attrName, xmlAttr, bind, Except.bind,
    pure, Except.pure, String.join, ht]

/-- Typed literals with an absolute datatype IRI read back. -/
theorem parseLiteral_typed (P : Params) (c : Ctx) (l d : String) (h : AbsIRI P d) :
    parseLiteral P c (litNode (.typed l d)) = .ok (.typed l d) := by
  have := anyURIValue_absIRI P c d h
  simp [parseLiteral, litNode, oel, openElem, XNode.mk, XNodes.ofList, XNode.elemKids, XNode.children,
    XNodes.toList, XNode.textContent, Ctx.enter, lookupAttr, owlName, attrName, xmlAttr, bind, Except.bind,
    pure, Except.pure, String.join, this]

/-- Named individuals with an absolute IRI read back. -/
theorem parseInd_named (P : Params) (c : Ctx) (i : IRI) (h : AbsIRI P i) :
    parseInd P c (indNode (.named i)) = .ok (.named i) := by
  have := anyURIValue_absIRI P c i h
  simp [parseInd, indNode, entNode, iriAttr, oel, openElem, XNode.mk, XNodes.ofList, XNode.elemKids,
    XNode.children, XNodes.toList, Ctx.enter, lookupAttr, owlName, attrName, xmlAttr, bind, Except.bind,
    pure, Except.pure, entityIRI, this]

/-- Object property expressions with absolute IRIs read back. -/
theorem parseOPE_prop (P : Params) (c : Ctx) (i : IRI) (h : AbsIRI P i) :
    parseOPE P c (opeNode (.prop i)) = .ok (.prop i) := by
  have := anyURIValue_absIRI P c i h
  simp [parseOPE, opeNode, entNode, iriAttr, oel, openElem, XNode.mk, XNodes.ofList, XNode.elemKids,
    XNode.children, XNodes.toList, Ctx.enter, lookupAttr, owlName, attrName, xmlAttr, bind, Except.bind,
    pure, Except.pure, entityIRI, this]

end Owl2Verify.SemWeb.Full.OwlXml
