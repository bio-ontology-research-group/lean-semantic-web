import Owl2Verify.SemWeb.Full.N3.Abstract

/-!
# Notation3 Builtins report, 2.2.2 "Other kinds of datatype casting"

The report delegates casting to XPath: "it may be possible to cast the string to the domain
datatype, as defined in XPath. The resulting value representation must be a valid lexical form
for the domain datatype", "Casting to string ... as defined in XPath along with additional rules
defined for SPARQL 1.1", "Other datatypes: other types of datatype casting may take place as
defined in XPath".  The XPath casting function and the lexical spaces are the fields of
`CastParams`; what the report states about when they apply is translated.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-- What 2.2.2 delegates to XPath (and, for lexical forms, XML Schema). -/
structure CastParams where
  /-- XPath casting of a literal to a target datatype IRI; `none` = the cast is not possible. -/
  xpathCast : String → Literal → Option Literal
  /-- XPath/SPARQL "cast to string" of an IRI or a literal. -/
  xpathToString : Term → Option String
  /-- The lexical space of a datatype: is the string a valid lexical form? -/
  lexicalValid : String → String → Bool

/-- "A literal will be considered a "string" when it has an xs:string datatype, a rdf:langString
datatype due to the presence of a language tag, or when it lacks a datatype" (no datatype is
the empty datatype string). -/
def isStringLiteral (l : Literal) : Bool :=
  l.dt == xsdString || l.lang.isSome || l.dt == ""

/-- Casting of a value to a domain datatype (the value datatype does not match the domain):
a string is cast by XPath and the result must have the domain datatype and a valid lexical form;
a literal of another datatype is cast "as defined in XPath"; to the domain `xs:string` an IRI
or any literal is cast to a string; a matching literal is used as it is. -/
def castToDomain (C : CastParams) (dom : String) : Term → Option Literal
  | .lit l =>
    if l.dt == dom && l.lang.isNone then some l
    else if dom == xsdString then
      (C.xpathToString (.lit l)).map (fun s => ⟨s, xsdString, none⟩)
    else if isStringLiteral l then
      (C.xpathCast dom l).filter (fun r => r.dt == dom && C.lexicalValid dom r.lex)
    else C.xpathCast dom l
  | .iri i =>
    if dom == xsdString then (C.xpathToString (.iri i)).map (fun s => ⟨s, xsdString, none⟩)
    else none
  | _ => none

/-- Casting from a string: the result has the domain datatype and a valid lexical form. -/
theorem cast_from_string_valid (C : CastParams) (dom : String) (l : Literal) (r : Literal)
    (hs : isStringLiteral l = true) (hd : dom ≠ xsdString) (hne : (l.dt == dom && l.lang.isNone) = false)
    (h : castToDomain C dom (.lit l) = some r) :
    r.dt = dom ∧ C.lexicalValid dom r.lex = true := by
  have hd' : (dom == xsdString) = false := by simpa using hd
  simp only [castToDomain, hne, hd', hs, Bool.false_eq_true, ↓reduceIte] at h
  have := Option.mem_def.mpr h
  simp [Option.filter] at h
  split at h <;> simp_all

/-- Casting to string: an IRI, or any literal, cast to the domain `xs:string`, gives an
`xs:string` literal (when XPath can express the value as a string). -/
theorem cast_to_string (C : CastParams) (t : Term) (r : Literal) (ht : t matches .iri _ | .lit _)
    (h : castToDomain C xsdString t = some r) : r.dt = xsdString := by
  cases t with
  | iri i => simp [castToDomain] at h; obtain ⟨s, _, rfl⟩ := h; rfl
  | lit l =>
    simp only [castToDomain] at h
    split at h
    · simp at h; subst h; simp_all [beq_iff_eq]
    · simp at h; obtain ⟨s, _, rfl⟩ := h; rfl
  | var _ => simp at ht
  | list _ => simp at ht
  | graph _ _ _ => simp at ht

/-- A term that is not an IRI or a literal is not cast. -/
theorem cast_other_none (C : CastParams) (dom : String) (xs : List Term) :
    castToDomain C dom (.list xs) = none := rfl

end Owl2Verify.SemWeb.Full.N3
