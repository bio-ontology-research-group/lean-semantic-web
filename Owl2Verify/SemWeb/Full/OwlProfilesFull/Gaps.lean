import Owl2Verify.SemWeb.Full.OwlProfilesFull.Completion
/-!
  Owl2Verify.SemWeb.Full.OwlProfilesFull.Gaps

  Appendix 6 (complete grammars), lexical productions: the profile grammars reuse
  `quotedString`, `languageTag` and the IRI syntax of the Structural Specification (Section 13
  and 2.3), which are arguments here; the `Literal` productions are composed from them, and
  membership of an ontology document in a profile is the reader of the Structural
  Specification (an argument) followed by the profile predicate.
-/

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull

/-- The lexical classes of the functional-style syntax (Structural Specification 13 and 2.3),
each as a reader returning the value and the rest of the input. -/
structure FSLexical where
  /-- `quotedString` (Struct. Spec. 2.3): the string with escapes resolved -/
  quotedString : List Char → Option (String × List Char)
  /-- `languageTag` (Struct. Spec. 2.3, BCP 47), with its leading `@` -/
  languageTag : List Char → Option (String × List Char)
  /-- `IRI` (full IRI or abbreviated IRI, Struct. Spec. 2.3, with the prefix expansion) -/
  iri : List Char → Option (IRI × List Char)

/-- Appendix 6.1-6.3 `Literal := typedLiteral | stringLiteralNoLanguage |
    stringLiteralWithLanguage`, `typedLiteral := lexicalForm '^^' Datatype`,
    `lexicalForm := quotedString`, `stringLiteralNoLanguage := quotedString`,
    `stringLiteralWithLanguage := quotedString languageTag`, `Datatype := IRI`. -/
def FSLexical.literal (L : FSLexical) (cs : List Char) : Option (Literal × List Char) := do
  let (lex, rest) ← L.quotedString cs
  match rest with
  | '^' :: '^' :: r => do
    let (dt, r') ← L.iri r
    pure (Literal.typed lex dt, r')
  | _ =>
    match L.languageTag rest with
    | some (tag, r') => pure (Literal.withLang lex tag, r')
    | none => pure (Literal.plain lex, rest)

/-- Membership of an ontology document (functional-style syntax text) in a profile: the reader of
    the Structural Specification (argument `read`, Section 13) followed by the profile grammar of
    Appendix 6 (`inELA`, `inQLA`, `inRLA`, which take the annotation productions of 13.1
    unchanged). -/
def textInProfile (read : String → Option AnnotatedOntology)
    (inP : AnnotatedOntology → Bool) (s : String) : Bool :=
  match read s with
  | some O => inP O
  | none => false

/-- A test lexer (only for the examples below): `"..."` without escapes, `@` followed by letters
    and `-`, and prefixed names up to white space or `)`. -/
def demoLexical : FSLexical where
  quotedString := fun cs => match cs with
    | '"' :: r =>
      let (s, rest) := r.span (· != '"')
      match rest with
      | '"' :: r' => some (String.ofList s, r')
      | _ => none
    | _ => none
  languageTag := fun cs => match cs with
    | '@' :: r =>
      let (t, rest) := r.span (fun c => c.isAlpha || c == '-')
      if t.isEmpty then none else some (String.ofList t, rest)
    | _ => none
  iri := fun cs =>
    let (t, rest) := cs.span (fun c => !c.isWhitespace && c != ')')
    if t.isEmpty then none else some (String.ofList t, rest)

theorem literal_productions :
    (demoLexical.literal "\"1\"^^xsd:integer".toList).map (·.1) = some (Literal.typed "1" "xsd:integer") ∧
    (demoLexical.literal "\"abc\"@en".toList).map (·.1) = some (Literal.withLang "abc" "en") ∧
    (demoLexical.literal "\"abc\"".toList).map (·.1) = some (Literal.plain "abc") := by
  decide +kernel

/-- A document the reader rejects is in no profile. -/
theorem unreadable_in_no_profile (inP : AnnotatedOntology → Bool) (s : String) :
    textInProfile (fun _ => none) inP s = false := rfl

end Owl2Verify.SemWeb.Full.OwlProfilesFull
