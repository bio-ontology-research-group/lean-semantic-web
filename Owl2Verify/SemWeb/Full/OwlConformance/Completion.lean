/-
  OWL 2 Conformance: completion pass (December 2026).

  (1) Corrections from the review of the observations (audit/semweb/newdefects/owl-syntax.md,
      NOWLS-36 to NOWLS-51): the Direct branch of the RL checker clause (NOWLS-37), Error on invalid
      input (NOWLS-41), the inconsistent ontology of Section 4 against the functional-style document
      grammar (NOWLS-51).
  (2) Items that were simplified or omitted: "passing all the tests does not prove conformance"
      (Section 1), termination in finite time (2.2.1), the warning for possibly incomplete query
      answers (2.2.2), the two repositories (3.3), the changes from the WebOnt tests (3.5).
  (3) Items with no row before: direct consistency checking (3.1.2.3, 3.1.2.4), the offline import
      redirection (3.2.7), the shape of syntax translation tests (3.1.1.2), unique identifiers
      (3.2.9), the namespace and header of the test ontology (3.2, 3.2.14).
-/
import Owl2Verify.SemWeb.Full.OwlConformance.Sample
import Owl2Verify.SemWeb.Full.OwlConformance.Sample2

namespace Owl2Verify.SemWeb.Full.OwlConformance

/-! ## 1. Corrections from review -/

section Review
variable {W : World}

/-- Review NOWLS-37 (CONFIRMED-NARROW, the Direct branch only): read as written ("takes OWL 2 Full
ontology documents as input ... If applying the Direct Semantics, it SHOULD NOT return Unknown"), a
Direct-Semantics RL checker that meets its SHOULD condition never returns Unknown on valid DL inputs,
i.e. at SHOULD level it is a complete DL checker. -/
theorem literal_rl_direct_should_dl (ch : Checker W) (hc : Compat W) (hsem : ch.tool.sem = .direct)
    (hs : ch.ShouldConformant DocClass.checkerInput (.prof .RL)) :
    ch.ShouldNotUnknown (W.Conforms .dl) := by
  simp only [Checker.ShouldConformant, hsem, DocClass.checkerInput] at hs
  exact shouldNotUnknown_antitone ch (fun d hd => conforms_mono hc (c := .dl) (c' := .full) rfl hd) hs

/-- Section 2.2.1: "Error indicates that the checker encountered an error condition such as receiving
an invalid input".  Review NOWLS-41: a pair that is not valid for the checker's semantics (for the
Direct Semantics: a document whose parse does not satisfy the Section 3 restrictions) is invalid
input, and Error is the stated response.  "such as" is not a MUST, so this is not part of
`MustConformant`; it is the behaviour the text describes. -/
def Checker.ErrorOnInvalid (ch : Checker W) (D : W.Doc → Prop) : Prop :=
  ∀ d₁ d₂, D d₁ → D d₂ →
    (¬ W.validInput ch.tool.sem d₁ ∨ ¬ W.validInput ch.tool.sem d₂) → ch.run d₁ d₂ = .Error

open Classical in
/-- Any checker made to answer Error on invalid pairs (and unchanged on valid ones). -/
noncomputable def Checker.withInvalidError (ch : Checker W) : Checker W :=
  { ch with
    run := fun d₁ d₂ =>
      if W.validInput ch.tool.sem d₁ ∧ W.validInput ch.tool.sem d₂ then ch.run d₁ d₂ else .Error }

open Classical in
/-- The Error-on-invalid-input behaviour is compatible with the MUST conditions: it holds for
`withInvalidError`, which keeps `MustSound` (the MUST conditions speak of valid inputs only). -/
theorem withInvalidError_errorOnInvalid (ch : Checker W) (D : W.Doc → Prop) :
    ch.withInvalidError.ErrorOnInvalid D := by
  intro d₁ d₂ _ _ h
  show (if W.validInput ch.tool.sem d₁ ∧ W.validInput ch.tool.sem d₂ then ch.run d₁ d₂ else .Error) = _
  have hn : ¬ (W.validInput ch.tool.sem d₁ ∧ W.validInput ch.tool.sem d₂) := by
    intro hv
    rcases h with h | h
    · exact h hv.1
    · exact h hv.2
  simp [hn]

open Classical in
theorem withInvalidError_mustSound (ch : Checker W) {D : W.Doc → Prop} (hs : ch.MustSound D) :
    ch.withInvalidError.MustSound D := by
  intro d₁ d₂ hv
  have hv' : ch.ValidPair D d₁ d₂ := hv
  have e : ch.withInvalidError.run d₁ d₂ = ch.run d₁ d₂ := by
    show (if W.validInput ch.tool.sem d₁ ∧ W.validInput ch.tool.sem d₂ then ch.run d₁ d₂ else .Error) = _
    have hp : W.validInput ch.tool.sem d₁ ∧ W.validInput ch.tool.sem d₂ := ⟨hv.2.2.1, hv.2.2.2⟩
    simp [hp]
  rw [e]
  exact hs d₁ d₂ hv'

/-- An RDF/XML document that is a Full document but not a DL document is not a valid input under
the Direct Semantics (Sections 2.1.1 and 2.2.1). -/
theorem nonDL_rdf_not_validDirect {d : W.Doc} (hr : (W.ser d).isRdf = true) (hf : W.isRdfDoc d)
    (hn : ¬ W.Conforms .dl d) : ¬ W.validInput .direct d := by
  intro hv
  apply hn
  rw [conforms_rdf_iff hr]
  exact ⟨hf, hv⟩

theorem TestType.shouldBe_ne_error {t : TestType} {r : Result} (h : t.shouldBe = some r) :
    r ≠ .Error := by
  cases t <;> simp [TestType.shouldBe] at h <;> subst h <;> decide

/-- Observation 17: a checker that answers Error on invalid input cannot meet the SHOULD obligation
of a test that applies to its semantics if a run of the test has an invalid first document (for
the Direct Semantics: a non-DL premise, as in the 89 approved tests asserted not DL but applicable
under the Direct Semantics). -/
theorem errorOnInvalid_fails_should (ch : Checker W) {D : W.Doc → Prop} (he : ch.ErrorOnInvalid D)
    (tc : TestCase) (happ : tc.applies ch.tool.sem = true) {t : TestType} (ht : tc.hasType t = true)
    {r : Result} (hr : t.shouldBe = some r) {p : W.Doc × W.Doc} (hp : p ∈ tc.runs W t)
    (h₁ : D p.1) (h₂ : D p.2) (hinv : ¬ W.validInput ch.tool.sem p.1) : ¬ ch.ShouldPass tc := by
  intro hs
  have h := hs happ t ht r hr p hp
  rw [he p.1 p.2 h₁ h₂ (Or.inl hinv)] at h
  exact TestType.shouldBe_ne_error hr h.symm

end Review

/-! ### Review NOWLS-51: the inconsistent ontology against the functional-style document grammar

Syntax Section 2 (lexical rules: whitespace, comments, the delimiters `= ( ) < > @`) and Section 3.7:
`ontologyDocument := { prefixDeclaration } Ontology`,
`prefixDeclaration := 'Prefix' '(' prefixName '=' fullIRI ')'`, "An ontology document MUST contain
at most one such declaration per prefix name, and it MUST NOT declare a prefix name listed in
Table 2".  Only the document header (prefix declarations up to `Ontology (`) is recognised; the
`Ontology` body belongs to the Structural Specification.  Quoted strings are not lexed (none occur in
the headers checked), and `prefixName` is SPARQL `PNAME_NS` with `PN_PREFIX`, `PN_CHARS_BASE`, `PN_CHARS_U` and
`PN_CHARS` as printed in the SPARQL 1.1 grammar. -/

/-- Tokens of the functional-style syntax header. -/
inductive FTok | delim (c : Char) | fullIRI (s : String) | word (s : String)
  deriving DecidableEq, Repr

/-- Syntax Section 2: "The following characters are called delimiters: = ( ) < > @". -/
def isDelim (c : Char) : Bool := c == '=' || c == '(' || c == ')' || c == '<' || c == '>' || c == '@'

/-- Syntax Section 2: whitespace characters U+20, U+9, U+A, U+D. -/
def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The lexer (fuel `n`: each step consumes at least one character, so the length plus one is
enough).  A comment runs from `#` to the end of the line; `<...>` is a full IRI. -/
def lexF : Nat → List Char → Option (List FTok)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, c :: cs =>
    if isWs c then lexF n cs
    else if c == '#' then lexF n (cs.dropWhile fun x => x != '\n' && x != '\r')
    else if c == '<' then
      match cs.dropWhile (· != '>') with
      | [] => none
      | _ :: rest => (lexF n rest).map (FTok.fullIRI (String.ofList (cs.takeWhile (· != '>'))) :: ·)
    else if isDelim c then (lexF n cs).map (FTok.delim c :: ·)
    else
      (lexF n ((c :: cs).dropWhile fun x => !isWs x && !isDelim x)).map
        (FTok.word (String.ofList ((c :: cs).takeWhile fun x => !isWs x && !isDelim x)) :: ·)

def lexDoc (s : String) : Option (List FTok) := lexF (s.length + 1) s.toList

/-- SPARQL 1.1 production [164] `PN_CHARS_BASE`, the character ranges as printed. -/
def pnCharsBase (c : Char) : Bool :=
  let n := c.toNat
  (0x41 ≤ n && n ≤ 0x5A) || (0x61 ≤ n && n ≤ 0x7A) || (0xC0 ≤ n && n ≤ 0xD6) ||
  (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) || (0x370 ≤ n && n ≤ 0x37D) ||
  (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) || (0x2070 ≤ n && n ≤ 0x218F) ||
  (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) ||
  (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)

/-- [165] `PN_CHARS_U ::= PN_CHARS_BASE | '_'`. -/
def pnCharsU (c : Char) : Bool := pnCharsBase c || c == '_'

/-- [167] `PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040]`. -/
def pnChars (c : Char) : Bool :=
  pnCharsU c || c == '-' || ('0' ≤ c && c ≤ '9') || c.toNat == 0xB7 ||
  (0x300 ≤ c.toNat && c.toNat ≤ 0x36F) || (0x203F ≤ c.toNat && c.toNat ≤ 0x2040)

/-- `(PN_CHARS | '.')* PN_CHARS` on a non-empty list: every character is `PN_CHARS` or `.` and
the last one is `PN_CHARS`. -/
def pnTail (cs : List Char) : Bool :=
  cs.all (fun c => pnChars c || c == '.') && (cs.getLast?.map pnChars == some true)

/-- [168] `PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS|'.')* PN_CHARS)?`. -/
def pnPrefix : List Char → Bool
  | [] => false
  | c :: rest => pnCharsBase c && (rest.isEmpty || pnTail rest)

/-- [140] `PNAME_NS ::= PN_PREFIX? ':'`, which is the Syntax `prefixName`. -/
def prefixNameOk (s : String) : Bool :=
  match s.toList.reverse with
  | ':' :: rpre => let pre := rpre.reverse; pre.isEmpty || pnPrefix pre
  | _ => false

theorem prefixName_examples :
    prefixNameOk ":" = true ∧ prefixNameOk "owl:" = true ∧ prefixNameOk "a.b:" = true ∧
    prefixNameOk "a.:" = false ∧ prefixNameOk "1a:" = false ∧ prefixNameOk "a:b:" = false ∧
    prefixNameOk "é-1:" = true ∧ prefixNameOk "owl" = false := by decide +kernel

/-- `{ prefixDeclaration }`: the declarations and the remaining tokens. -/
def parsePrefixes : List FTok → Option (List (String × String) × List FTok)
  | .word "Prefix" :: .delim '(' :: .word pn :: .delim '=' :: .fullIRI i :: .delim ')' :: rest =>
    if prefixNameOk pn then (parsePrefixes rest).map fun r => ((pn, i) :: r.1, r.2) else none
  | toks => some ([], toks)

/-- The header of `ontologyDocument`: prefix declarations followed by `'Ontology' '('`. -/
def headerPrefixes (toks : List FTok) : Option (List (String × String)) :=
  match parsePrefixes toks with
  | some (ps, .word "Ontology" :: .delim '(' :: _) => some ps
  | _ => none

/-- Syntax Table 2: the standard prefix names. -/
def standardPrefixNames : List String := ["rdf:", "rdfs:", "xsd:", "owl:"]

def nodupB : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- Syntax 3.7: at most one declaration per prefix name, none for a name of Table 2. -/
def prefixRulesOk (ps : List (String × String)) : Bool :=
  ps.all (fun p => !standardPrefixNames.contains p.1) && nodupB (ps.map (·.1))

/-- The text matches `{ prefixDeclaration } 'Ontology' '(' ...`. -/
def fssHeaderOk (s : String) : Bool :=
  match lexDoc s with
  | some toks => (headerPrefixes toks).isSome
  | none => false

/-- The header matches and its prefix declarations obey the Syntax 3.7 rules. -/
def fssPrefixRulesOk (s : String) : Bool :=
  match lexDoc s with
  | some toks => match headerPrefixes toks with
    | some ps => prefixRulesOk ps
    | none => false
  | none => false

/-- Section 4, the document `d_in` exactly as printed. -/
def dinPrinted : String :=
  "Namespace( owl =  <http://www.w3.org/2002/07/owl#> )\nOntology(<http://example.com/inconsistentOntology>\n   SubClassOf( owl:Thing owl:Nothing )\n)"

/-- Section 4 without its first line (the repair the review gives: "Without the first line the
document is fine"). -/
def dinWithoutNamespace : String :=
  "Ontology(<http://example.com/inconsistentOntology>\n   SubClassOf( owl:Thing owl:Nothing )\n)"

/-- The same with the first line rewritten as a Recommendation prefix declaration. -/
def dinWithPrefixOwl : String :=
  "Prefix( owl: = <http://www.w3.org/2002/07/owl#> )\nOntology(<http://example.com/inconsistentOntology>\n   SubClassOf( owl:Thing owl:Nothing )\n)"

/-- Review NOWLS-51: `d_in` as printed is not a functional-style syntax document (the header
grammar fails at `Namespace`). -/
theorem din_printed_not_fss : fssHeaderOk dinPrinted = false := by decide +kernel

/-- Without its first line it is (as far as the header goes), and it obeys the prefix rules. -/
theorem din_without_namespace_fss :
    fssHeaderOk dinWithoutNamespace = true ∧ fssPrefixRulesOk dinWithoutNamespace = true := by decide +kernel

/-- Rewriting the line as `Prefix( owl: = ... )` gives a grammatical header that breaks the Syntax
3.7 rule against declaring a Table 2 prefix name. -/
theorem din_prefix_owl_breaks_table2 :
    fssHeaderOk dinWithPrefixOwl = true ∧ fssPrefixRulesOk dinWithPrefixOwl = false := by decide +kernel

/-- The relation between the printed data `inconsistentOntologyFS` and the printed text: the one
namespace entry is the `owl` line that the grammar rejects. -/
theorem din_namespaces_is_owl :
    inconsistentOntologyFS.namespaces.map (·.1) = ["owl"] := rfl

/-- A positive control from the test suite: the header of the functional-style premise of the
approved test `string-integer-clash` (two declarations, `:` and `xsd:`). -/
def stringIntegerClashHeader : String :=
  "Prefix(:=<http://example.org/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(\n  Declaration(NamedIndividual(:a))\n)"

/-- It is grammatical; it declares the Table 2 name `xsd:` (Observation 18: 35 of the 60 approved
tests with functional-style inputs do this). -/
theorem stringIntegerClash_header :
    fssHeaderOk stringIntegerClashHeader = true ∧ fssPrefixRulesOk stringIntegerClashHeader = false := by
  decide +kernel

/-- Lexer check on comments and delimiters (Syntax Section 2). -/
theorem lex_comment_example :
    lexDoc "Prefix(a:=<i>) # c\nOntology(" =
      some [.word "Prefix", .delim '(', .word "a:", .delim '=', .fullIRI "i", .delim ')',
            .word "Ontology", .delim '('] := by decide +kernel

/-! ## 2. Gaps closed -/

/-! ### Section 1: "passing all the tests does not prove that a given system conforms" -/

/-- A checker on the toy instance that agrees with `toyRun` except on the pair (`other`, `Oin`),
where it wrongly claims an entailment. -/
def toyBadRun : ToyDoc → ToyDoc → Result
  | .other, .oin => .True
  | d₁, d₂ => toyRun d₁ d₂

def toyBadChecker : Checker toyWorld := { toyChecker with run := toyBadRun }

theorem toy_runs_pos :
    t_bnode2somevaluesfrom.runs toyWorld .positiveEntailment =
      [((ToyDoc.top : toyWorld.Doc), (ToyDoc.top : toyWorld.Doc))] := rfl

theorem toy_runs_cons :
    t_bnode2somevaluesfrom.runs toyWorld .consistency =
      [((ToyDoc.top : toyWorld.Doc), (ToyDoc.oin : toyWorld.Doc))] := rfl

/-- The bad checker passes the MUST obligations of the sampled test `bnode2somevaluesfrom` ... -/
theorem toyBad_mustPass : toyBadChecker.MustPass t_bnode2somevaluesfrom := by
  intro _ t ht r hr p hp
  cases t with
  | positiveEntailment =>
    cases hr
    rw [toy_runs_pos] at hp
    cases hp with
    | head => ?_
    | tail _ h => cases h
    show toyBadRun .top .top ≠ .False
    decide
  | consistency =>
    cases hr
    rw [toy_runs_cons] at hp
    cases hp with
    | head => ?_
    | tail _ h => cases h
    show toyBadRun .top .oin ≠ .True
    decide
  | negativeEntailment => exact absurd ht (by decide)
  | inconsistency => exact absurd ht (by decide)
  | profileIdentification => cases hr
  | syntaxTranslation => cases hr

/-- ... and its SHOULD obligations ... -/
theorem toyBad_shouldPass : toyBadChecker.ShouldPass t_bnode2somevaluesfrom := by
  intro _ t ht r hr p hp
  cases t with
  | positiveEntailment =>
    cases hr
    rw [toy_runs_pos] at hp
    cases hp with
    | head => ?_
    | tail _ h => cases h
    rfl
  | consistency =>
    cases hr
    rw [toy_runs_cons] at hp
    cases hp with
    | head => ?_
    | tail _ h => cases h
    rfl
  | negativeEntailment => exact absurd ht (by decide)
  | inconsistency => exact absurd ht (by decide)
  | profileIdentification => cases hr
  | syntaxTranslation => cases hr

/-- ... but violates "MUST return True only when Ont(d1) entails Ont(d2)" on DL documents: Section 1,
"passing all the tests does not prove that a given system conforms to the OWL 2 specification". -/
theorem toyBad_not_mustSound : ¬ toyBadChecker.MustSound (toyWorld.Conforms .dl) := by
  intro h
  have hv : toyBadChecker.ValidPair (toyWorld.Conforms .dl) ToyDoc.other ToyDoc.oin :=
    ⟨⟨fun _ => rfl, true, rfl, trivial⟩, toy_hyp.oin_conforms .dl, ⟨true, rfl, trivial⟩,
      toy_hyp.oin_valid .direct⟩
  obtain ⟨o₁, o₂, h₁, h₂, he⟩ := (h ToyDoc.other ToyDoc.oin hv).1 rfl
  have e₁ : o₁ = true := (Option.some.inj h₁).symm
  have e₂ : o₂ = false := (Option.some.inj h₂).symm
  subst e₁; subst e₂
  have := he () rfl
  cases this

/-- Section 1 together: passing a test does not imply conformance. -/
theorem passing_does_not_prove_conformance :
    toyBadChecker.MustPass t_bnode2somevaluesfrom ∧ toyBadChecker.ShouldPass t_bnode2somevaluesfrom ∧
      ¬ toyBadChecker.MustSound (toyWorld.Conforms .dl) :=
  ⟨toyBad_mustPass, toyBad_shouldPass, toyBad_not_mustSound⟩

/-! ### Section 2.2.1: termination "in a finite amount of time (i.e., CPU cycles)" -/

/-- A checker observed over time: `answerAt d₁ d₂ n` is the answer if the checker has returned
within `n` CPU cycles (`none`: still running).  Once given, an answer stays, and it is `run`. -/
structure TimedChecker (W : World) extends Checker W where
  answerAt : W.Doc → W.Doc → Nat → Option Result
  stable : ∀ d₁ d₂ n r, answerAt d₁ d₂ n = some r → answerAt d₁ d₂ (n + 1) = some r
  agrees : ∀ d₁ d₂ n r, answerAt d₁ d₂ n = some r → toChecker.run d₁ d₂ = r

namespace TimedChecker
variable {W : World} (ch : TimedChecker W)

/-- Section 2.2.1: "terminating if, given sufficient resources (memory, addressing space, etc.), it
will always return True, False, or Unknown in a finite amount of time (i.e., CPU cycles) on
syntactically-valid inputs". -/
def TerminatingTimed (D : W.Doc → Prop) : Prop :=
  ∀ d₁ d₂, ch.toChecker.ValidPair D d₁ d₂ → ch.sufficientResources d₁ d₂ →
    ∃ n r, ch.answerAt d₁ d₂ n = some r ∧ (r = .True ∨ r = .False ∨ r = .Unknown)

/-- Section 2.2.1: "complete if, given sufficient resources, it will always return True or False on
syntactically-valid inputs" (in finite time). -/
def CompleteTimed (D : W.Doc → Prop) : Prop :=
  ∀ d₁ d₂, ch.toChecker.ValidPair D d₁ d₂ → ch.sufficientResources d₁ d₂ →
    ∃ n r, ch.answerAt d₁ d₂ n = some r ∧ r.desired

theorem answer_stable {d₁ d₂ : W.Doc} {n r} (h : ch.answerAt d₁ d₂ n = some r) :
    ∀ k, ch.answerAt d₁ d₂ (n + k) = some r
  | 0 => h
  | k + 1 => ch.stable _ _ _ _ (answer_stable h k)

theorem completeTimed_terminatingTimed {D : W.Doc → Prop} (h : ch.CompleteTimed D) :
    ch.TerminatingTimed D := by
  intro d₁ d₂ hv hs
  obtain ⟨n, r, hn, hr⟩ := h d₁ d₂ hv hs
  exact ⟨n, r, hn, by rcases hr with e | e <;> simp [e]⟩

/-- The timed notion refines the untimed one of `Conformance.lean`. -/
theorem terminatingTimed_terminating {D : W.Doc → Prop} (h : ch.TerminatingTimed D) :
    ch.toChecker.Terminating D := by
  intro d₁ d₂ hv hs
  obtain ⟨n, r, hn, hr⟩ := h d₁ d₂ hv hs
  rw [ch.agrees _ _ _ _ hn]
  rcases hr with e | e | e <;> subst e <;> decide

theorem completeTimed_complete {D : W.Doc → Prop} (h : ch.CompleteTimed D) :
    ch.toChecker.Complete D := by
  intro d₁ d₂ hv hs
  obtain ⟨n, r, hn, hr⟩ := h d₁ d₂ hv hs
  rw [ch.agrees _ _ _ _ hn]
  exact hr

end TimedChecker

/-- A timed checker that answers `toyRun` after one cycle: it is complete in finite time. -/
def toyTimed : TimedChecker toyWorld where
  toChecker := toyChecker
  answerAt := fun d₁ d₂ n => if n = 0 then none else some (toyRun d₁ d₂)
  stable := by
    intro d₁ d₂ n r h
    by_cases hn : n = 0
    · simp [hn] at h
    · simpa [hn] using h
  agrees := by
    intro d₁ d₂ n r h
    by_cases hn : n = 0
    · simp [hn] at h
    · simp [hn] at h
      exact h

theorem toyTimed_complete : toyTimed.CompleteTimed (toyWorld.Conforms .dl) := by
  intro d₁ d₂ _ _
  refine ⟨1, toyRun d₁ d₂, rfl, ?_⟩
  cases d₁ <;> cases d₂ <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Section 2.2.2: "implementations SHOULD issue a warning in this case" -/

section Warning
variable {W : World}

/-- "If any one of the entailment checks might return Unknown, then the answer to the query may be
incomplete": some check of the brute-force procedure returned Unknown. -/
def bruteForceMayBeIncomplete (ch : Checker W) (n : Nat) (dO dQ : W.Doc) : Bool :=
  (allTuples (W.docTerms dO) n).any fun t => decide (ch.run dO (W.substitute dQ t) = .Unknown)

/-- "implementations SHOULD issue a warning in this case": `warn n dO dQ` is the implementation's
warning for the query `dQ` (arity `n`) over `dO`. -/
def WarnsWhenIncomplete (ch : Checker W) (warn : Nat → W.Doc → W.Doc → Prop) : Prop :=
  ∀ n dO dQ, bruteForceMayBeIncomplete ch n dO dQ = true → warn n dO dQ

/-- When no warning is due (no check returned Unknown) and no check failed with Error, the brute
force answer contains every answer built from terms of O: the warning is exactly the signal of
possible incompleteness. -/
theorem bruteForce_complete_of_no_unknown (ch : Checker W) {D : W.Doc → Prop} (hs : ch.MustSound D)
    {n : Nat} {dO dQ : W.Doc} (hv : ∀ t, ch.ValidPair D dO (W.substitute dQ t))
    (hu : bruteForceMayBeIncomplete ch n dO dQ = false)
    (he : ∀ t, ch.run dO (W.substitute dQ t) ≠ .Error)
    {t : List W.Term} (hmem : t ∈ allTuples (W.docTerms dO) n) (ha : W.IsAnswer ch.tool.sem dO dQ t) :
    t ∈ bruteForceAnswers ch n dO dQ := by
  unfold bruteForceAnswers
  rw [List.mem_filter]
  refine ⟨hmem, ?_⟩
  apply decide_eq_true
  have hnu : ch.run dO (W.substitute dQ t) ≠ .Unknown := by
    intro h
    have : bruteForceMayBeIncomplete ch n dO dQ = true := by
      unfold bruteForceMayBeIncomplete
      rw [List.any_eq_true]
      exact ⟨t, hmem, decide_eq_true h⟩
    rw [hu] at this
    cases this
  cases hr : ch.run dO (W.substitute dQ t) with
  | True => rfl
  | False => exact absurd ((hs dO _ (hv t)).2 hr) (fun hn => entailsDocs_not_nonEntails ha hn)
  | Unknown => exact absurd hr hnu
  | Error => exact absurd hr (he t)

end Warning

/-- On the toy instance the brute-force procedure never sees Unknown, so no warning is due. -/
theorem toy_no_warning : bruteForceMayBeIncomplete toyChecker 2 ToyDoc.top ToyDoc.top = false := by
  decide

/-! ### Section 3.3: the two repositories -/

/-- Section 3.3 / References: "[OWL 2 Test Cases] OWL 2 Test Case Repository" (link target
http://www.w3.org/2009/owl-test-cases) and "[Contributed Test Cases] Public Test Case Repository"
(http://owl.semanticweb.org/page/OWL_2_Test_Cases). -/
inductive Repository | approved | contributed
  deriving DecidableEq, Repr

def Repository.url : Repository → String
  | .approved => "http://www.w3.org/2009/owl-test-cases"
  | .contributed => "http://owl.semanticweb.org/page/OWL_2_Test_Cases"

/-- What each repository holds, given every test collected: the approved repository "All approved
and only approved tests" (with EXTRACREDIT, 3.4); the contributed repository is "an open set of
user-contributed test cases" with no approval filter. -/
def Repository.contents (r : Repository) (all : List TestCase) : List TestCase :=
  match r with
  | .approved => approvedRepository all
  | .contributed => all

theorem approved_sub_contributed (all : List TestCase) :
    ∀ tc ∈ Repository.approved.contents all, tc ∈ Repository.contributed.contents all := by
  intro tc h
  exact (List.mem_filter.1 h).1

/-! ### Section 3.5: changes from the WebOnt tests -/

/-- The test types of the WebOnt suite that Section 3.5.2 names (removed ones) plus the four kept
types (named in 3.1 and implied kept by 3.5.2, which lists only the new and the removed types). -/
inductive WebOntTestType
  | positiveEntailment | negativeEntailment | consistency | inconsistency
  | incorrectUseOfOwlNamespace | trueTest | owlForOwl | importEntailment | importLevel
  deriving DecidableEq, Repr

/-- Section 3.5.2: "'Tests for Incorrect Use of OWL Namespace' has been removed as a type";
"'True Tests', 'OWL for OWL Tests', and 'Import Entailment Tests' have been removed as types ...
these tests are marked as positive entailment tests"; "'Import Level Tests' has been removed as a
type.  This type is now included in the 'Profile Identification Tests'". -/
def WebOntTestType.toOwl2 : WebOntTestType → Option TestType
  | .positiveEntailment => some .positiveEntailment
  | .negativeEntailment => some .negativeEntailment
  | .consistency => some .consistency
  | .inconsistency => some .inconsistency
  | .incorrectUseOfOwlNamespace => none
  | .trueTest | .owlForOwl | .importEntailment => some .positiveEntailment
  | .importLevel => some .profileIdentification

def allWebOntTestTypes : List WebOntTestType :=
  [.positiveEntailment, .negativeEntailment, .consistency, .inconsistency,
   .incorrectUseOfOwlNamespace, .trueTest, .owlForOwl, .importEntailment, .importLevel]

/-- Section 3.5.2: "'Syntax Translation Tests' did not exist in the WebOnt test suite" (no WebOnt
type maps to it); profile identification tests are new as a type but absorb Import Level tests. -/
theorem webont_type_changes :
    allWebOntTestTypes.all (fun w => w.toOwl2 != some .syntaxTranslation) = true ∧
    (allWebOntTestTypes.filter fun w => w.toOwl2 == some .positiveEntailment).length = 4 ∧
    (allWebOntTestTypes.filter fun w => w.toOwl2 == none).length = 1 := by decide

/-- Section 3.5.3: "Status of each test no longer includes 'OBSOLETED'": the names of the statuses
of Section 3.2.8. -/
def Status.name : Status → String
  | .Proposed => "PROPOSED" | .Approved => "APPROVED" | .Rejected => "REJECTED"
  | .Extracredit => "EXTRACREDIT"

theorem no_obsoleted_status :
    [Status.Proposed, .Approved, .Rejected, .Extracredit].all (fun s => s.name != "OBSOLETED") = true := by
  decide

/-! ## 3. Items that had no row -/

/-! ### Sections 3.1.2.3 and 3.1.2.4: checkers that directly support consistency checking -/

/-- "Entailment checkers that directly support consistency checking": a consistency operation of
a checker; `True` = "determine Ont(d) to be consistent", `False` = inconsistent. -/
structure ConsistencyOp (W : World) where
  sem : Semantics
  check : W.Doc → Result

namespace ConsistencyOp
variable {W : World} (c : ConsistencyOp W)

/-- The operation is consistent with the semantics (Section 2.2, "MUST be consistent with the
Direct Semantics and/or the RDF-Based Semantics"), on valid inputs of a document set `D`. -/
def MustSound (D : W.Doc → Prop) : Prop :=
  ∀ d, D d → W.validInput c.sem d →
    (c.check d = .True → W.consistentDoc c.sem d) ∧ (c.check d = .False → W.inconsistentDoc c.sem d)

/-- 3.1.2.3 "MUST NOT determine Ont(d) to be inconsistent"; 3.1.2.4 "MUST NOT determine Ont(d) to
be consistent" (for tests that apply to the semantics). -/
def MustPass (tc : TestCase) : Prop :=
  tc.applies c.sem = true →
    (tc.hasType .consistency = true → ∀ d ∈ tc.docs W .premise, c.check d ≠ .False) ∧
    (tc.hasType .inconsistency = true → ∀ d ∈ tc.docs W .premise, c.check d ≠ .True)

/-- 3.1.2.3 "SHOULD determine Ont(d) to be consistent"; 3.1.2.4 "SHOULD determine Ont(d) to be
inconsistent". -/
def ShouldPass (tc : TestCase) : Prop :=
  tc.applies c.sem = true →
    (tc.hasType .consistency = true → ∀ d ∈ tc.docs W .premise, c.check d = .True) ∧
    (tc.hasType .inconsistency = true → ∀ d ∈ tc.docs W .premise, c.check d = .False)

end ConsistencyOp

theorem TestCase.docs_sub_allDocs (W : World) (tc : TestCase) (u : Purpose) :
    ∀ d ∈ tc.docs W u, d ∈ tc.allDocs W := by
  intro d hd
  unfold TestCase.docs TestCase.normativeWith at hd
  unfold TestCase.allDocs TestCase.normativeInputs
  rw [List.mem_map] at hd ⊢
  obtain ⟨i, hi, rfl⟩ := hd
  refine ⟨i, ?_, rfl⟩
  rw [List.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  simpa [Bool.and_eq_true] using (by simpa [Bool.and_eq_true] using hi.2 : _ ∧ _).1

/-- A sound consistency operation passes the MUST obligations of every true test whose documents
are valid inputs. -/
theorem ConsistencyOp.mustSound_passes {W : World} (c : ConsistencyOp W) {D : W.Doc → Prop}
    (hs : c.MustSound D) (tc : TestCase) (ht : tc.Truth W)
    (hD : ∀ d ∈ tc.allDocs W, D d ∧ W.validInput c.sem d) : c.MustPass tc := by
  intro happ
  have hsem := ht.2.2 c.sem happ
  constructor
  · intro hty d hd heq
    have hdv := hD d (TestCase.docs_sub_allDocs W tc _ d hd)
    exact consistentDoc_not_inconsistentDoc (hsem.1 hty d hd) ((hs d hdv.1 hdv.2).2 heq)
  · intro hty d hd heq
    have hdv := hD d (TestCase.docs_sub_allDocs W tc _ d hd)
    exact consistentDoc_not_inconsistentDoc ((hs d hdv.1 hdv.2).1 heq) (hsem.2.1 hty d hd)

/-! ### Section 3.2.7: offline import resolution -/

/-- Section 3.2.7: "Tools that execute tests off-line can simulate imports by assuming that a
document containing any of the provided normative-syntax input ontologies is located at the given
IRI".  The normative inputs of an imported-ontology individual (same convention as
`TestCase.formOf` for a syntax-less input). -/
def ImportedOntology.formOf (m : ImportedOntology) (i : InputOntology) : Syntax :=
  i.prop.form.getD (m.normativeSyntax.headD .RDFXML)

def ImportedOntology.normativeInputs (m : ImportedOntology) : List (Syntax × String) :=
  (m.inputs.filter fun i => m.normativeSyntax.contains (m.formOf i)).map fun i => (m.formOf i, i.text)

/-- The location redirection: the normative texts a test supplies for an import IRI. -/
def TestCase.redirect (tc : TestCase) (iri : String) : List (Syntax × String) :=
  tc.imported.flatMap fun m => if m.importedOntologyIRI.contains iri then m.normativeInputs else []

/-- The documents an offline harness may use for the import IRI (Section 3.2.7 with `docOf`). -/
def TestCase.resolveImport (W : World) (tc : TestCase) (iri : String) : List W.Doc :=
  (tc.redirect iri).map fun p => W.docOf p.1 p.2

theorem imports011_redirect :
    (t_WebOnt_imports_011.redirect "http://www.w3.org/2002/03owlt/imports/support011-A").map (·.1) =
      [.RDFXML] ∧
    t_WebOnt_imports_011.redirect "http://www.w3.org/2002/03owlt/imports/support011-B" = [] := by
  decide

theorem imports013_redirect :
    (t_WebOnt_imports_013.redirect "http://www.w3.org/2002/03owlt/imports/imports013").length = 1 := by
  decide

/-! ### Section 3.1.1.2: shape of syntax translation tests -/

/-- Section 3.1.1.2: "Each test case of this type specifies input ontology documents in multiple
syntactic forms"; "Tests of this type specify multiple input ontology documents, and indicate which
of the provided syntactic forms are normative". -/
def TestCase.syntaxTranslationWfB (tc : TestCase) : Bool :=
  !tc.hasType .syntaxTranslation ||
    (decide (2 ≤ tc.inputs.length) && decide (2 ≤ (tc.inputs.map tc.formOf).eraseDups.length) &&
      decide (1 ≤ tc.normativeSyntax.length))

/-- The export has no syntax translation test; a test with two syntactic forms of one premise
would have the right shape, a single-input test would not. -/
theorem syntaxTranslation_shape :
    ({ t_FS2RDF_same_individual_2_ar with types := [.syntaxTranslation] } : TestCase).syntaxTranslationWfB
      = true ∧
    ({ t_WebOnt_Nothing_001 with types := [.syntaxTranslation] } : TestCase).syntaxTranslationWfB
      = false := by decide

/-! ### Section 3.2.9: unique identifiers -/

/-- Section 3.2.9: "The :identifier data property should be used to associate a unique identifier
with a test case" (one identifier per test, none shared within a repository). -/
def identifiersUniqueB (repo : List TestCase) : Bool :=
  repo.all (fun tc => tc.identifier.length == 1) && nodupB (repo.flatMap (·.identifier))

/-- Both samples together: 20 tests, unique identifiers (the export has no duplicate). -/
theorem samples_identifiers_unique :
    (sampleRepo ++ sampleRepo2).length = 20 ∧ identifiersUniqueB (sampleRepo ++ sampleRepo2) = true := by
  decide +kernel

/-! ### Review NOWLS-45 on both samples -/

/-- The approved tests of a repository whose alternative-semantics partner is not in its approved
part. -/
def danglingAlternatives (repo : List TestCase) : List String :=
  let appr := approvedRepository repo
  (appr.filter fun tc => tc.alternative.any fun a => !(appr.any fun t' => t'.iri == a)).flatMap (·.identifier)

/-- Review NOWLS-45 ("four approved tests have a Proposed partner"), reproduced on the two samples,
which contain all four and their partners. -/
theorem samples_dangling_alternatives :
    danglingAlternatives (sampleRepo ++ sampleRepo2) =
      ["WebOnt-Thing-004", "WebOnt-I4.6-005-Direct", "WebOnt-equivalentClass-008-Direct",
       "WebOnt-miscellaneous-302-Direct"] := by decide +kernel

/-! ### Sections 3.2 and 3.2.14: namespace and header of the test ontology -/

/-- Section 3.2: "dedicated IRIs (based on the namespace prefix
http://www.w3.org/2007/OWL/testOntology#) for all elements of the test case ontology". -/
def testOntologyNamespace : String := "http://www.w3.org/2007/OWL/testOntology#"

/-- Section 3.2.14: the ontology IRI, the three prefix declarations and the two ontology
annotations of the complete test ontology. -/
def testOntologyIRI : String := "http://www.w3.org/2007/OWL/testOntology"

def testOntologyPrefixes : List (String × String) :=
  [(":", testOntologyNamespace), ("xsd:", "http://www.w3.org/2001/XMLSchema#"),
   ("rdfs:", "http://www.w3.org/2000/01/rdf-schema#")]

def testOntologyAnnotations : List (String × String) :=
  [("rdfs:label", "The OWL 2 Test Ontology"), ("rdfs:isDefinedBy", "http://www.w3.org/TR/owl2-test/")]

/-- The header of the Section 3.2.14 document as printed (up to the ontology IRI). -/
def testOntologyHeaderText : String :=
  "Prefix( : = <http://www.w3.org/2007/OWL/testOntology#> )\nPrefix( xsd: = <http://www.w3.org/2001/XMLSchema#> )\nPrefix( rdfs: = <http://www.w3.org/2000/01/rdf-schema#> )\nOntology(<http://www.w3.org/2007/OWL/testOntology>\n)"

/-- Observation 18: the printed header is grammatical and yields the three declarations, but it
declares the Table 2 names `xsd:` and `rdfs:`, which Syntax 3.7 forbids ("MUST NOT declare a prefix
name listed in Table 2"). -/
theorem testOntology_header :
    (lexDoc testOntologyHeaderText).bind headerPrefixes =
      some [(":", testOntologyNamespace), ("xsd:", "http://www.w3.org/2001/XMLSchema#"),
            ("rdfs:", "http://www.w3.org/2000/01/rdf-schema#")] ∧
    prefixRulesOk testOntologyPrefixes = false := by decide +kernel

/-- Section 3.2: "the presented test case ontology and all test case documents using it conform to
the definition of OWL 2 DL ontology documents"; as data, every declared entity of the 3.2.14
ontology is a local name (no `:` in it), to be read in the dedicated namespace. -/
def Ax.declaredName : Ax → Option String
  | .declClass n | .declObjProp n | .declDataProp n => some n
  | _ => none

theorem testOntology_local_names :
    (testOntology.filterMap Ax.declaredName).all (fun n => !n.toList.contains ':') = true ∧
    (testOntology.filterMap Ax.declaredName).length = 37 := by decide

end Owl2Verify.SemWeb.Full.OwlConformance
