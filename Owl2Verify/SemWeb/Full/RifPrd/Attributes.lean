import Owl2Verify.SemWeb.Full.RifPrd.Schema

/-!
# RIF-PRD: namespaces and attributes of the XML syntax (Section 8, Appendix 13)

`XNode` (Part `Xml`) is an element tree without namespaces and attributes.  Here the same trees
carry them: `ANode` has the namespace and the attributes of each element, and `schemaValidA`
checks (i) the element tree, with the attributes and namespaces removed, against the content
models of `Schema.lean`, (ii) that every element is in the RIF namespace
(`elementFormDefault="qualified"`, `targetNamespace="http://www.w3.org/2007/rif#"`), and
(iii) the attribute declarations of Appendix 13: `ordered` (`fixed="yes"`, optional) on `args`,
`slot`, `items`, `actionVar`, `actions` and the `target` of `Retract`; `type` (required) and
`xml:lang` (optional) on `Const`; `type` (required, fixed to `rif:iri`) on the `Const` of `id`.
PARAMETERS: the lexical spaces of `xs:anyURI` and `xs:language` (`AttrParams`).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

/-- The RIF namespace, the `targetNamespace` of the schema. -/
def rifNs : String := "http://www.w3.org/2007/rif#"

/-- `rif:iri`, the fixed type of the `Const` of an `id`. -/
def rifIriType : String := "http://www.w3.org/2007/rif#iri"

/-- `rdf:PlainLiteral`: the only type with which `xml:lang` is allowed (§8.3.1.1). -/
def rdfPlainLiteralType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral"

/-- An element tree with namespaces and attributes (attribute names as written, e.g. `xml:lang`). -/
inductive ANode (A : Type) where
  | elem : String → Tag → List (String × String) → List (ANode A) → ANode A
  | leaf : A → ANode A

/-- PARAMETERS: the lexical spaces of the attribute types of the schema. -/
structure AttrParams where
  /-- `xs:anyURI` -/
  anyUri : String → Bool
  /-- `xs:language` (the type of `xml:lang`) -/
  language : String → Bool

/-- One `<xs:attribute>` declaration. -/
structure AttrDecl where
  name : String
  required : Bool
  fixed : Option String

/-- The attribute declarations of an element, given its parent (the schema declares the `target`
of `Retract` and the `Const` of `id` differently from their namesakes). -/
def attrDecls (parent : Option Tag) : Tag → List AttrDecl
  | .args | .slot | .items | .actionVar | .actions => [⟨"ordered", false, some "yes"⟩]
  | .target => if parent = some .Retract then [⟨"ordered", false, some "yes"⟩] else []
  | .Const => if parent = some .id then [⟨"type", true, some rifIriType⟩]
              else [⟨"type", true, none⟩, ⟨"xml:lang", false, none⟩]
  | _ => []

/-- The attributes of an element are declared (with the fixed value, if any, and a value of the
declared lexical space), none occurs twice, and every required one is present.  `xml:base` is
not declared anywhere in the schema (Observation O21); `allowXmlBase` admits it on every element,
as §8.2 uses it. -/
def attrsOk (P : AttrParams) (allowXmlBase : Bool) (ds : List AttrDecl) (attrs : List (String × String)) : Bool :=
  (attrs.map Prod.fst).Nodup &&
  attrs.all (fun a =>
    (allowXmlBase && a.1 == "xml:base" && P.anyUri a.2) ||
    ds.any (fun d => d.name == a.1 && (d.fixed.map (· == a.2)).getD true &&
      (if a.1 == "type" then P.anyUri a.2 else if a.1 == "xml:lang" then P.language a.2 else true))) &&
  ds.all (fun d => !d.required || attrs.any (fun a => a.1 == d.name))

/-- §8.3.1.1: "The xml:lang attribute ... is allowed only in association with constants of the
type rdf:plainLiteral." -/
def langOnlyPlainLiteral (attrs : List (String × String)) : Bool :=
  !(attrs.any (fun a => a.1 == "xml:lang")) ||
    attrs.any (fun a => a.1 == "type" && a.2 == rdfPlainLiteralType)

/-- §8.3.1.1: "A compliant implementation MUST ignore the xml:lang attribute if the type of the
Const is not rdf:plainLiteral": the language that applies to a `Const`. -/
def effectiveLang (attrs : List (String × String)) : Option String :=
  if attrs.any (fun a => a.1 == "type" && a.2 == rdfPlainLiteralType) then
    (attrs.find? (fun a => a.1 == "xml:lang")).map Prod.snd
  else none

section Validate
variable {A : Type}

/-- The tree without namespaces and attributes. -/
def ANode.erase : ANode A → XNode A
  | .leaf a => .leaf a
  | .elem _ t _ cs => .elem t (eraseL cs)
where
  /-- Erase a list of trees. -/
  eraseL : List (ANode A) → List (XNode A)
    | [] => []
    | n :: ns => n.erase :: eraseL ns

/-- Namespace and attribute check of a whole tree (`xml:lang` on a `Const` only with
rdf:plainLiteral is a separate condition, `ANode.langOk`). -/
def ANode.attrsValid (P : AttrParams) (allowXmlBase : Bool) (parent : Option Tag) : ANode A → Bool
  | .leaf _ => true
  | .elem ns t attrs cs =>
      ns == rifNs && attrsOk P allowXmlBase (attrDecls parent t) attrs && attrsValidL P allowXmlBase (some t) cs
where
  /-- Check a list of trees with the given parent. -/
  attrsValidL (P : AttrParams) (allowXmlBase : Bool) (parent : Option Tag) : List (ANode A) → Bool
    | [] => true
    | n :: ns => n.attrsValid P allowXmlBase parent && attrsValidL P allowXmlBase parent ns

/-- Every `Const` with an `xml:lang` has the type rdf:plainLiteral (§8.3.1.1). -/
def ANode.langOk : ANode A → Bool
  | .leaf _ => true
  | .elem _ t attrs cs => (t != .Const || langOnlyPlainLiteral attrs) && langOkL cs
where
  /-- Check a list of trees. -/
  langOkL : List (ANode A) → Bool
    | [] => true
    | n :: ns => n.langOk && langOkL ns

/-- Appendix 13 with namespaces and attributes: a `Document` root, valid content (as `schemaValid`),
every element in the RIF namespace with declared attributes. -/
def schemaValidA (P : AttrParams) (allowXmlBase : Bool) (x : ANode A) : Bool :=
  schemaValid x.erase && x.attrsValid P allowXmlBase none

/-- The attribute-aware validity implies the validity of the underlying element tree. -/
theorem schemaValidA_erase (P : AttrParams) (b : Bool) (x : ANode A)
    (h : schemaValidA P b x = true) : schemaValid x.erase = true := by
  unfold schemaValidA at h
  simp only [Bool.and_eq_true] at h
  exact h.1

end Validate

/-! ### Checks against the document's examples (§8.3.1.1 Const, Retract target of Example 8.9) -/

/-- A toy reading of the two simple types: non-empty strings. -/
def toyAttrParams : AttrParams := ⟨fun s => !s.isEmpty, fun s => !s.isEmpty⟩

private def rifE {A : Type} (t : Tag) (attrs : List (String × String)) (cs : List (ANode A)) : ANode A :=
  .elem rifNs t attrs cs

/-- The `Const` of §8.3.1.1: `type` is required, `xml:lang` is optional and only for
rdf:plainLiteral; the `Const` of an `id` has the fixed type `rif:iri`. -/
theorem const_attributes :
    -- type required
    attrsOk toyAttrParams false (attrDecls (some .formula) .Const) [] = false ∧
    attrsOk toyAttrParams false (attrDecls (some .formula) .Const) [("type", "http://example.org/t")] = true ∧
    -- undeclared attribute
    attrsOk toyAttrParams false (attrDecls (some .formula) .Const)
      [("type", "http://example.org/t"), ("foo", "x")] = false ∧
    -- xml:lang only with rdf:plainLiteral
    langOnlyPlainLiteral [("type", rdfPlainLiteralType), ("xml:lang", "en")] = true ∧
    langOnlyPlainLiteral [("type", "http://example.org/t"), ("xml:lang", "en")] = false ∧
    effectiveLang [("type", rdfPlainLiteralType), ("xml:lang", "en")] = some "en" ∧
    effectiveLang [("type", "http://example.org/t"), ("xml:lang", "en")] = none ∧
    -- the Const of id
    attrsOk toyAttrParams false (attrDecls (some .id) .Const) [("type", rifIriType)] = true ∧
    attrsOk toyAttrParams false (attrDecls (some .id) .Const) [("type", "http://example.org/t")] = false := by
  decide

/-- `ordered` has the fixed value "yes" and is optional; on `target` only below `Retract`. -/
theorem ordered_attribute :
    attrsOk toyAttrParams false (attrDecls (some .Retract) .target) [("ordered", "yes")] = true ∧
    attrsOk toyAttrParams false (attrDecls (some .Retract) .target) [("ordered", "no")] = false ∧
    attrsOk toyAttrParams false (attrDecls (some .Retract) .target) [] = true ∧
    attrsOk toyAttrParams false (attrDecls (some .Assert) .target) [("ordered", "yes")] = false ∧
    attrsOk toyAttrParams false (attrDecls (some .Atom) .args) [("ordered", "yes")] = true ∧
    attrsOk toyAttrParams false (attrDecls (some .Atom) .args) [("ordered", "yes"), ("ordered", "yes")] = false := by
  decide

/-- The RIF namespace is required on every element, and `xml:base` is admitted only when the
flag says so (Observation O21). -/
theorem namespace_and_base :
    (rifE (A := Nat) .Var [] []).attrsValid toyAttrParams false none = true ∧
    (ANode.elem (A := Nat) "http://example.org/" .Var [] []).attrsValid toyAttrParams false none = false ∧
    (rifE (A := Nat) .Var [("xml:base", "http://example.org/")] []).attrsValid toyAttrParams false none = false ∧
    (rifE (A := Nat) .Var [("xml:base", "http://example.org/")] []).attrsValid toyAttrParams true none = true := by
  decide

/-- A document with a `Retract` whose `target` has `ordered="yes"` (as the text of §8.5 shows it) and
a `Const` with its `type`: valid; with `ordered="no"` or without the `type`, not. -/
theorem document_with_attributes :
    let c (attrs : List (String × String)) : ANode Nat := rifE .Const attrs [.leaf 0]
    let doc (o : List (String × String)) (cattrs : List (String × String)) : ANode Nat :=
      rifE .Document [] [rifE .payload [] [rifE .Group [] [rifE .sentence [] [rifE .Do [] [
        rifE .actions [("ordered", "yes")] [rifE .Retract [] [rifE .target o [c cattrs]]]]]]]]
    schemaValidA toyAttrParams false (doc [("ordered", "yes")] [("type", "http://example.org/t")]) = true ∧
    schemaValidA toyAttrParams false (doc [] [("type", "http://example.org/t")]) = true ∧
    schemaValidA toyAttrParams false (doc [("ordered", "no")] [("type", "http://example.org/t")]) = false ∧
    schemaValidA toyAttrParams false (doc [] []) = false := by
  decide

end Owl2Verify.SemWeb.Full.RifPrd
