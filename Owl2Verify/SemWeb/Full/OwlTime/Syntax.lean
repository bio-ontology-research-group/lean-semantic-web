/-!
# Time Ontology in OWL (W3C CRD 15 Nov 2022): syntax of the small OWL ontology datatype,
# a regular-expression matcher for the XSD pattern facets, and the vocabulary as data

Part 1 of the full translation.  Sections referred to are those of
<https://www.w3.org/TR/owl-time/> (saved as `src/owl-time.html`), "ttl" is the ontology file
<https://www.w3.org/2006/time> (saved as `src/time.ttl`) and "greg" is the Gregorian-months
ontology <https://www.w3.org/ns/time/gregorian> (`src/gregorian.ttl`).

Modelling notes.
* Entities are named by strings (prefixed names such as `"time:Instant"`); the document uses CURIEs.
* The ontology datatype only has the axiom forms that occur in the document and in the two files.
* Annotation properties (labels, skos notes, language-tagged names) are not axioms and are not
  represented, except `owl:deprecated`.
-/
namespace Owl2Verify.SemWeb.Full.OwlTime

/-- Names of entities (prefixed names). -/
abbrev IRI := String

/-- A literal: lexical form and datatype IRI (Section 4.3, 5). -/
structure Lit where
  lex : String
  dt  : IRI
deriving DecidableEq, Repr

/-- Class expressions that occur in the document (Manchester syntax of Section 4.1) and in the
ontology file: named classes, `owl:Thing`, unions, `only` (allValuesFrom), `value` (hasValue),
`exactly`, `max`. -/
inductive ClassExpr where
  | named (c : IRI)
  | thing
  | unionOf (a b : ClassExpr)
  | objAllValuesFrom (p : IRI) (c : ClassExpr)
  | dataAllValuesFrom (p : IRI) (d : IRI)
  | objHasValue (p i : IRI)
  | dataHasValue (p : IRI) (v : Lit)
  | objExactly (n : Nat) (p : IRI)
  | objMax (n : Nat) (p : IRI)
  | dataExactly (n : Nat) (p : IRI)
  | dataMax (n : Nat) (p : IRI)
deriving DecidableEq, Repr

/-- The OWL axioms used by OWL-Time: declarations, class axioms, property axioms, assertions,
datatype definition, and the `owl:deprecated` annotation. -/
inductive Axiom where
  | declClass (c : IRI)
  | declObjProp (p : IRI)
  | declDataProp (p : IRI)
  | declDatatype (d : IRI)
  | declIndividual (i : IRI)
  | subClassOf (c d : ClassExpr)
  | equivalentClasses (c d : ClassExpr)
  | disjointClasses (c d : ClassExpr)
  | classAssertion (c : ClassExpr) (i : IRI)
  | objPropAssertion (p i j : IRI)
  | dataPropAssertion (p i : IRI) (v : Lit)
  | objPropDomain (p : IRI) (c : ClassExpr)
  | objPropRange (p : IRI) (c : ClassExpr)
  | dataPropDomain (p : IRI) (c : ClassExpr)
  | dataPropRange (p : IRI) (d : IRI)
  | subObjPropertyOf (p q : IRI)
  | subDataPropertyOf (p q : IRI)
  | inverseObjProps (p q : IRI)
  | transitiveObjProp (p : IRI)
  | functionalObjProp (p : IRI)
  | disjointObjProps (p q : IRI)
  | subPropertyChain (chain : List IRI) (p : IRI)
  /-- `objs o d ⊑ target`: a chain of object properties followed by a datatype property
  (Section 5.7 writes `owl:propertyChainAxiom (time:hasEnd time:inXSDDateTime)`). -/
  | dataPropertyChain (objs : List IRI) (d : IRI) (target : IRI)
  /-- `d` is `base` restricted by the facet `xsd:pattern pat` (Section 4.3). -/
  | datatypeDefinition (d base : IRI) (pat : String)
  /-- annotation `owl:deprecated true` (also `owl:DeprecatedClass/Property`). -/
  | deprecated (e : IRI)
deriving DecidableEq, Repr

/-- Where an axiom comes from.  `doc` = stated in the HTML document only; `ttl` = in the ontology
file only; `both`; `greg` = the separate Gregorian ontology (referred to by the document in 4.1.10
and 4.4); `ex` = from a worked example of Section 5 (non-normative). -/
inductive Source | doc | ttl | both | greg | ex
deriving DecidableEq, Repr

/-- One axiom with its section and provenance. -/
structure Entry where
  sec : String
  src : Source
  ax  : Axiom
deriving Repr

/-! ## A small regular-expression matcher (Brzozowski derivatives)

The three datatypes of Section 4.3 are `xsd:string` restricted by an `xsd:pattern`.  XSD patterns
are anchored at both ends.  A matcher for the fragment used by the three patterns is defined, so
that the datatypes can be tested.  The transcription of each pattern into `Re` is by hand
(`generalDayRe` etc.); the pattern strings themselves are kept as data in the ontology. -/

inductive Re where
  | empty
  | eps
  | rng (lo hi : Char)
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)

namespace Re

def chr (c : Char) : Re := rng c c
def opt (a : Re) : Re := alt eps a
def lit (s : String) : Re := s.toList.foldr (fun c r => seq (chr c) r) eps
def pow : Nat → Re → Re
  | 0, _ => eps
  | n+1, a => seq a (pow n a)
/-- `a{n,}` -/
def atLeast (n : Nat) (a : Re) : Re := seq (pow n a) (star a)

def nullable : Re → Bool
  | empty => false
  | eps => true
  | rng _ _ => false
  | seq a b => nullable a && nullable b
  | alt a b => nullable a || nullable b
  | star _ => true

def deriv (c : Char) : Re → Re
  | empty => empty
  | eps => empty
  | rng lo hi => if lo.val ≤ c.val ∧ c.val ≤ hi.val then eps else empty
  | seq a b => if nullable a then alt (seq (deriv c a) b) (deriv c b) else seq (deriv c a) b
  | alt a b => alt (deriv c a) (deriv c b)
  | star a => seq (deriv c a) (star a)

/-- Whole-string match. -/
def accepts (r : Re) (s : String) : Bool := (s.toList.foldl (fun r c => deriv c r) r).nullable

end Re

private def digit : Re := Re.rng '0' '9'

/-- `(Z|(\+|-)((0[0-9]|1[0-3]):[0-5][0-9]|14:00))?` -/
def tzRe : Re :=
  Re.opt (Re.alt (Re.chr 'Z')
    (Re.seq (Re.alt (Re.chr '+') (Re.chr '-'))
      (Re.alt
        (Re.seq (Re.alt (Re.seq (Re.chr '0') digit) (Re.seq (Re.chr '1') (Re.rng '0' '3')))
          (Re.seq (Re.chr ':') (Re.seq (Re.rng '0' '5') digit)))
        (Re.lit "14:00"))))

/-- Pattern of `time:generalDay`: `---(0[1-9]|[1-9][0-9])` + timezone. -/
def generalDayRe : Re :=
  Re.seq (Re.lit "---")
    (Re.seq (Re.alt (Re.seq (Re.chr '0') (Re.rng '1' '9')) (Re.seq (Re.rng '1' '9') digit)) tzRe)

/-- Pattern of `time:generalMonth`: `--(0[1-9]|1[0-9]|20)` + timezone. -/
def generalMonthRe : Re :=
  Re.seq (Re.lit "--")
    (Re.seq (Re.alt (Re.seq (Re.chr '0') (Re.rng '1' '9'))
      (Re.alt (Re.seq (Re.chr '1') digit) (Re.lit "20"))) tzRe)

/-- Pattern of `time:generalYear`: `-?([1-9][0-9]{3,}|0[0-9]{3})` + timezone. -/
def generalYearRe : Re :=
  Re.seq (Re.opt (Re.chr '-'))
    (Re.seq (Re.alt (Re.seq (Re.rng '1' '9') (Re.atLeast 3 digit))
      (Re.seq (Re.chr '0') (Re.pow 3 digit))) tzRe)

/-- The three pattern strings of Section 4.3, verbatim. -/
def generalDayPattern : String :=
  "---(0[1-9]|[1-9][0-9])(Z|(\\+|-)((0[0-9]|1[0-3]):[0-5][0-9]|14:00))?"
def generalMonthPattern : String :=
  "--(0[1-9]|1[0-9]|20)(Z|(\\+|-)((0[0-9]|1[0-3]):[0-5][0-9]|14:00))?"
def generalYearPattern : String :=
  "-?([1-9][0-9]{3,}|0[0-9]{3})(Z|(\\+|-)((0[0-9]|1[0-3]):[0-5][0-9]|14:00))?"

/-- The patterns this module can match (the rest is a parameter, see `Semantics`). -/
def reOfPattern (pat : String) : Option Re :=
  if pat = generalDayPattern then some generalDayRe
  else if pat = generalMonthPattern then some generalMonthRe
  else if pat = generalYearPattern then some generalYearRe
  else none

/-! Checks of the three datatypes of Section 4.3 (accepted and rejected lexical forms). -/
example : generalDayRe.accepts "---01" = true := by decide
example : generalDayRe.accepts "---99" = true := by decide
example : generalDayRe.accepts "---31Z" = true := by decide
example : generalDayRe.accepts "---12+14:00" = true := by decide
example : generalDayRe.accepts "---00" = false := by decide
example : generalDayRe.accepts "---1" = false := by decide
example : generalDayRe.accepts "---12+14:30" = false := by decide
example : generalMonthRe.accepts "--03" = true := by decide
example : generalMonthRe.accepts "--20" = true := by decide
example : generalMonthRe.accepts "--13-05:30" = true := by decide
example : generalMonthRe.accepts "--21" = false := by decide
example : generalMonthRe.accepts "--00" = false := by decide
example : generalYearRe.accepts "5761" = true := by decide
example : generalYearRe.accepts "-0001" = true := by decide
example : generalYearRe.accepts "123456" = true := by decide
example : generalYearRe.accepts "0000Z" = true := by decide
example : generalYearRe.accepts "123" = false := by decide
example : generalYearRe.accepts "01234" = false := by decide
/-- The literal `"--01"` of `time:January` (ttl) has the lexical form of the `generalMonth` pattern (and of
`xsd:gMonth`), but it is a plain literal, i.e. of datatype `xsd:string`. -/
example : generalMonthRe.accepts "--01" = true := by decide

end Owl2Verify.SemWeb.Full.OwlTime
