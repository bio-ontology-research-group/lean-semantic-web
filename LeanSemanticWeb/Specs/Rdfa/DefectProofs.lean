import LeanSemanticWeb.Specs.Rdfa.Examples

/-!
# RDFa Core 1.1: defect statements (batch d10)

NRDFA-3, NRDFA-8 and NRDFA-21 as pairs of readings of the Sequence of §7.5 that the text leaves
open; the module's `step14` and `step4` are one reading each, a second reading is defined here
(HELPER definitions) and both are run on a concrete document. NRDFA-20 and NRDFA-23 are recorded
as not formalisable in the output file.
-/

namespace LeanSemanticWeb.Specs.Rdfa.DefectProofs
open LeanSemanticWeb.Specs.Rdfa LeanSemanticWeb.Specs.Rdfa.Examples

/-- HELPER: initial evaluation context for the documents below. -/
def ctx0 : EvalContext := initialContext Hb (cs% "http://ex.org/doc")

/-- HELPER: step 14 with the subject ("current subject") and the test for "the equivalent list
does not exist in the evaluation context" as parameters. `step14With` instantiated with
`newElseParent` and identity (`fun m pl => m.contains pl`) is the module's `step14`. -/
def step14With (pick : EvalContext → Local → Resource)
    (inCtx : List (Resource × ListId) → Resource × ListId → Bool)
    (ctx : EvalContext) (l : Local) : M Unit := do
  let localMap ← getMap l.listMapping
  let ctxMap ← getMap ctx.listMapping
  let st ← get
  let subj := pick ctx l
  eachM localMap (fun pl =>
    if inCtx ctxMap pl then pure ()
    else genList subj pl.1 (st.lists.getD pl.2 []))

/-- HELPER: reading 1 of "current subject": new subject if non-null, else parent subject. -/
def newElseParent (ctx : EvalContext) (l : Local) : Resource := l.newSubject.getD ctx.parentSubject
/-- HELPER: reading 2 of "current subject": the parent subject. -/
def parentOnly (ctx : EvalContext) (_ : Local) : Resource := ctx.parentSubject

/-- HELPER: "equivalent list" read as the same list object for the same IRI. -/
def sameList (m : List (Resource × ListId)) (pl : Resource × ListId) : Bool := m.contains pl
/-- HELPER: "equivalent list" read as any list for the same IRI. -/
def sameIri (m : List (Resource × ListId)) (pl : Resource × ListId) : Bool := m.any (fun q => q.1 == pl.1)

/-- The module's `step14` is `step14With newElseParent sameList`. -/
theorem step14_is_reading (ctx : EvalContext) (l : Local) :
    step14 ctx l = step14With newElseParent sameList ctx l := rfl

/-- HELPER: steps 1 to 12 for one element, then the step 14 variant `s14` for it. -/
def drive1 (s14 : EvalContext → Local → M Unit) (as : Attrs) (cs : List Node) : M Unit := do
  let (l, _) ← stepsPre Hb {} [] (cs% "span") true ctx0 as cs
  s14 ctx0 l

/-- HELPER: a parent element with one child element, steps 1 to 12 and step 14 for each (the
child first, as in `processNode`). -/
def drive2 (s14 : EvalContext → Local → M Unit) (pas cas : Attrs) (ct : List Node) : M Unit := do
  let child : Node := .element (cs% "span") cas ct
  let (lp, cc) ← stepsPre Hb {} [] (cs% "div") true ctx0 pas [child]
  let (lc, _) ← stepsPre Hb {} [] (cs% "span") false cc cas ct
  s14 cc lc
  s14 ctx0 lp

/-- The element of NRDFA-3: a subject given by `@about`, an `@inlist` property. -/
def attrs3 : Attrs :=
  [((cs% "about"), (cs% "http://ex.org/s")), ((cs% "inlist"), (cs% "")), ((cs% "property"), (cs% "http://ex.org/p"))]

/-- Triples of a run. -/
def outs (m : M Unit) : List Triple := ((m.run initialState).2).output

/-- NRDFA-3, §7.5 step 14: the module's reading (the document element is its own
`processNode`) generates the list triple with the new subject `http://ex.org/s`. -/
theorem nrdfa_3_module_reading :
    outs (processNode Hb {} [] true ctx0 (.element (cs% "span") attrs3 [.text (cs% "x")])) =
      outs (drive1 step14 attrs3 [.text (cs% "x")]) ∧
    (⟨.iri (cs% "http://ex.org/s"), .iri (cs% "http://ex.org/p"), .res (.bnode (.gen 0))⟩ : Triple) ∈
      outs (drive1 step14 attrs3 [.text (cs% "x")]) := by
  decide +kernel

/-- NRDFA-3, §7.5 step 14 ("subject: current subject"; "current subject" is not a value of §7.2):
for `<span about="http://ex.org/s" inlist="" property="http://ex.org/p">x</span>` the reading
"new subject, else parent subject" gives the list triple on `http://ex.org/s`, the reading
"parent subject" gives it on the document IRI; the two outputs differ (the readings are my
HELPERS `newElseParent` and `parentOnly`; both fit the text, which does not define the term). -/
theorem nrdfa_3_current_subject :
    outs (drive1 (step14With newElseParent sameList) attrs3 [.text (cs% "x")]) ≠
      outs (drive1 (step14With parentOnly sameList) attrs3 [.text (cs% "x")]) ∧
    (⟨.iri (cs% "http://ex.org/doc"), .iri (cs% "http://ex.org/p"), .res (.bnode (.gen 0))⟩ : Triple) ∈
      outs (drive1 (step14With parentOnly sameList) attrs3 [.text (cs% "x")]) ∧
    (⟨.iri (cs% "http://ex.org/doc"), .iri (cs% "http://ex.org/p"), .res (.bnode (.gen 0))⟩ : Triple) ∉
      outs (drive1 (step14With newElseParent sameList) attrs3 [.text (cs% "x")]) := by
  decide +kernel

/-- The parent `<div about=A inlist property=p>` of NRDFA-8. -/
def pas8 : Attrs :=
  [((cs% "about"), (cs% "http://ex.org/a")), ((cs% "inlist"), (cs% "")), ((cs% "property"), (cs% "http://ex.org/p"))]
/-- The child `<span about=B inlist property=p>` of NRDFA-8, same predicate, own subject. -/
def cas8 : Attrs :=
  [((cs% "about"), (cs% "http://ex.org/b")), ((cs% "inlist"), (cs% "")), ((cs% "property"), (cs% "http://ex.org/p"))]

/-- NRDFA-8, §7.5 step 14 ("if the equivalent list does not exist in the evaluation context"):
a child with its own subject and an `@inlist` property `p` below an ancestor that has a list for
`p`. With "equivalent" read as the same list object (the module's reading) the child's list
gives triples on `http://ex.org/b`; read as "a list for the same IRI" the child's list is
suppressed and no triple has `http://ex.org/b` as subject. (HELPERS `sameList`, `sameIri`.) -/
theorem nrdfa_8_equivalent_list :
    (outs (drive2 (step14With newElseParent sameList) pas8 cas8 [.text (cs% "y")])).any
      (fun t => t.s == .iri (cs% "http://ex.org/b")) = true ∧
    (outs (drive2 (step14With newElseParent sameIri) pas8 cas8 [.text (cs% "y")])).any
      (fun t => t.s == .iri (cs% "http://ex.org/b")) = false ∧
    (outs (drive2 (step14With newElseParent sameList) pas8 cas8 [.text (cs% "y")])).length = 6 ∧
    (outs (drive2 (step14With newElseParent sameIri) pas8 cas8 [.text (cs% "y")])).length = 3 := by
  decide +kernel

/-- The module's processing of the same two-level document agrees with `drive2 step14`. -/
theorem nrdfa_8_module_reading :
    outs (processNode Hb {} [] true ctx0
      (.element (cs% "div") pas8 [.element (cs% "span") cas8 [.text (cs% "y")]])) =
    outs (drive2 step14 pas8 cas8 [.text (cs% "y")]) := by
  decide +kernel

/-- HELPER: reading A of step 4 on an ill-formed tag: the tag is ignored, the language is
inherited (the module's `step4`). -/
def readA (_ : Str) (l : Local) : Local := l
/-- HELPER: reading B: an ill-formed tag resets the language to null. -/
def readB (_ : Str) (l : Local) : Local := { l with language := none }
/-- HELPER: reading C: the tag is taken over as it is. -/
def readC (t : Str) (l : Local) : Local := { l with language := some t }

/-- HELPER: a host whose tag check rejects the string "x y". -/
def Hlang : Host := { Hb with validLang := fun t => t != (cs% "x y") }

/-- HELPER: the local values of an element below a parent with language `en`. -/
def lEn : Local := { step1 ctx0 with language := some (cs% "en") }

/-- NRDFA-21, §7.5 step 4: for the language value "x y", which is not a well-formed tag, the
module (reading A) keeps the inherited language `en`, reading B gives no language, reading C
gives the tag "x y"; the text ("if present, current language is set accordingly") does not choose.
The module's `step4` agrees with reading A on this input. -/
theorem nrdfa_21_ill_formed_language :
    (step4 Hlang [((cs% "xml:lang"), (cs% "x y"))] lEn).language = (readA (cs% "x y") lEn).language ∧
    (readA (cs% "x y") lEn).language = some (cs% "en") ∧
    (readB (cs% "x y") lEn).language = none ∧
    (readC (cs% "x y") lEn).language = some (cs% "x y") ∧
    (readA (cs% "x y") lEn).language ≠ (readB (cs% "x y") lEn).language ∧
    (readA (cs% "x y") lEn).language ≠ (readC (cs% "x y") lEn).language ∧
    (readB (cs% "x y") lEn).language ≠ (readC (cs% "x y") lEn).language := by
  decide +kernel

end LeanSemanticWeb.Specs.Rdfa.DefectProofs
