import Owl2Verify.SemWeb.Full.OwlManchester.Completion
/-!
  Owl2Verify.SemWeb.Full.OwlManchester.Gaps

  * §2 "White space is required between two terminals or non-terminals if its removal could cause
    ambiguity": the condition itself, over all ways of reading the joined text as terminals of
    §2.1, as a predicate on documents written as terminal sequences.
  * §4.3 step 1 as written: "a trivial frame containing only an IRI for each named class,
    property, and individual in the ontology" (every one that occurs, declared or not), with the
    consequence that §4.2 then adds declarations the ontology did not have (Observation 23).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-! ## §2 white space -/

/-- A literal written as one terminal: `quotedString` followed by its suffix and nothing else. -/
def isLiteralText (P : LexParams) : Text → Bool
  | 34 :: rest =>
    match lexQuoted rest with
    | some (_, r) =>
      match lexSuffix P r with
      | some (_, []) => true
      | _ => false
    | none => false
  | _ => false

/-- A full IRI written as one terminal: `<`, an RFC 3987 IRI (the argument `P.isIRI`), `>`. -/
def isFullIRIText (P : LexParams) : Text → Bool
  | 60 :: rest =>
    match rest.reverse with
    | 62 :: body => P.isIRI body.reverse
    | _ => false
  | _ => false

/-- The terminals of the grammar (§2, §2.1): the quoted terminals, and the lexical non-terminals
`fullIRI`, `prefixName`, `abbreviatedIRI`, `simpleIRI`, `nodeID`, the literals,
`nonNegativeInteger` and `languageTag`. -/
def isTerminalText (P : LexParams) (t : Text) : Bool :=
  !t.isEmpty &&
  (keywords.elem t || isFullIRIText P t || isPrefixName t || (abbreviatedIRI t).isSome ||
   isSimpleIRI t || isNodeID t || isLiteralText P t || isIntegerLiteral t ||
   isDecimalLiteral t || isFloatLiteral t || isNonNegativeInteger t ||
   (match t with | 64 :: tag => P.isLangtag tag | _ => false))

/-- The number of ways (capped at 2) to read a text as a sequence of terminals. -/
def countReadings (P : LexParams) : Nat → Text → Nat
  | _, [] => 1
  | 0, _ => 0
  | f + 1, t =>
    (List.range t.length).foldl (fun acc k =>
      if acc ≥ 2 then acc else
      if isTerminalText P (t.take (k + 1)) then min 2 (acc + countReadings P f (t.drop (k + 1)))
      else acc) 0

/-- Removing the white space between the terminals `a` and `b` "could cause ambiguity": the
joined text can be read as terminals in more than the one way `a`, `b`. -/
def removalAmbiguous (P : LexParams) (a b : Text) : Bool :=
  countReadings P (a ++ b).length (a ++ b) ≥ 2

/-- §2 "White space is required between two terminals or non-terminals if its removal could cause
ambiguity": a document as its terminals, each with a flag telling whether white space follows;
wherever none follows, joining it with the next terminal must not be ambiguous. -/
def whiteSpaceOK (P : LexParams) : List (Text × Bool) → Bool
  | [] => true
  | [_] => true
  | (a, ws) :: (b, ws') :: rest =>
    (ws || !removalAmbiguous P a b) && whiteSpaceOK P ((b, ws') :: rest)

/-- `Class:Person` is ambiguous (also `Class` followed by the abbreviated IRI `:Person`), so white
space is required after `Class:`; `Person(` and `(A` are not, so none is needed before or after
the parenthesis (the Note: "except before and after punctuation"). -/
theorem whitespace_examples :
    removalAmbiguous defaultLex (omn! "Class:") (omn! "Person") = true ∧
    removalAmbiguous defaultLex (omn! "some") (omn! "B") = true ∧
    removalAmbiguous defaultLex (omn! "(") (omn! "A") = false ∧
    removalAmbiguous defaultLex (omn! "A") (omn! ",") = false := by
  decide +kernel

theorem whitespace_document :
    whiteSpaceOK defaultLex [(omn! "Class:", true), (omn! "A", false), (omn! ",", true)] = true ∧
    whiteSpaceOK defaultLex [(omn! "Class:", false), (omn! "A", true)] = false := by
  decide +kernel

/-! ## §4.3 step 1, as written -/

/-- The named classes, properties and individuals of an ontology (declared or used, by
`Axiom.ents` of §2.6 plus the declarations and the ontology annotations), without repetition;
datatypes are left out, as step 1 names classes, properties and individuals only. -/
def Ontology.namedEnts (O : Ontology) : List Entity :=
  let all := O.anns.flatMap Annotation.ents ++
    O.axioms.flatMap fun a =>
      (match a.body with | .declaration e => [e] | _ => []) ++ a.ents
  (all.filter fun e => e.kind != .datatype).foldl
    (fun acc e => if acc.contains e then acc else acc ++ [e]) []

def Entity.trivialFrame (e : Entity) : Frame :=
  match e.kind with
  | .class => .class (rIRI e.iri) []
  | .objectProperty => .objectProperty (rIRI e.iri) []
  | .dataProperty => .dataProperty (rIRI e.iri) []
  | .annotationProperty => .annotationProperty (rIRI e.iri) []
  | .namedIndividual => .individual (.iri (rIRI e.iri)) []
  | .datatype => .datatype (.iri (rIRI e.iri)) []

/-- §4.3 step 1 as written: "a trivial frame containing only an IRI for each named class,
property, and individual in the ontology". -/
def trivialFramesLiteral (O : Ontology) : List Frame := O.namedEnts.map Entity.trivialFrame

/-- §4.3 with step 1 as written (steps 2 and 3 as in `fssToManchester`). -/
def fssToManchesterLiteral (fr : FacetReading) (fresh : Nat → IRI) (doCollapse : Bool)
    (O : Ontology) : Option MDocument :=
  (revAxioms fr fresh 0 O.axioms).map fun fs =>
    let frames := trivialFramesLiteral O ++ fs
    ⟨O.prefixes,
     ⟨O.iri.map rIRI, O.version.map rIRI, O.imports.map rIRI,
      if O.anns.isEmpty then [] else [O.anns.map rAnnElem],
      if doCollapse then collapse frames else frames⟩⟩

/-- `ClassAssertion( :A :a )` without declarations. -/
def undeclaredOnt : Ontology :=
  ⟨[], none, none, [], [],
   [⟨[], .classAssertion (.cls (omn! "http://ex.org/A")) (.named (omn! "http://ex.org/a"))⟩]⟩

/-- Step 1 as written gives frames for `:A` and `:a`, which carry no axioms of the ontology; the
declaration-based `trivialFrames` gives none. -/
theorem trivialFrames_literal_vs_declared :
    (trivialFramesLiteral undeclaredOnt).length = 2 ∧ (trivialFrames undeclaredOnt.axioms).length = 0 := by
  decide +kernel

/-- §4.2 turns the trivial frame `Individual: :a` into `Declaration( NamedIndividual( :a ) )`,
an axiom `undeclaredOnt` does not contain (Observation 23). -/
theorem trivial_frame_adds_declaration :
    ((frameDecls litOpts [] (Entity.trivialFrame ⟨.namedIndividual, omn! "http://ex.org/a"⟩)).map
      fun l => l.map fun a => match a.body with
        | .declaration e => some e
        | _ => none) = some [some ⟨.namedIndividual, omn! "http://ex.org/a"⟩] ∧
    (undeclaredOnt.axioms.any fun a => match a.body with | .declaration _ => true | _ => false) = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlManchester
