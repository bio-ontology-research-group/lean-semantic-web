import Owl2Verify.SemWeb.Full.ProvN.Abstract

/-!
  Owl2Verify.SemWeb.Full.ProvN.Examples1

  PROV-N Examples 1-28 (§2-§3.3), each checked against the grammar and, where the text says
  what an expression means, against the abstract PROV-DM statement.  Expected values come from
  the prose around each example.  All checks by `decide +kernel`.
-/

namespace Owl2Verify.SemWeb.Full.ProvN

/-- Unprefixed qualified name. -/
def nq (l : String) : QName := ⟨none, l⟩
/-- `ex:` qualified name. -/
def exq (l : String) : QName := ⟨some "ex", l⟩

/-- Example 1: `entity(e1)` "should be read as 'entity e1'". -/
theorem example1 : parseStmt "entity(e1)" = some (.entity (nq "e1") []) := by decide +kernel

/-- Example 2: "activity a2, which occurred between 2011-11-16T16:00:00 and
2011-11-16T16:00:01". -/
theorem example2 :
    parseStmts "entity(e1)\nactivity(a2, 2011-11-16T16:00:00, 2011-11-16T16:00:01)" =
      some [.entity (nq "e1") [],
            .activity (nq "a2") (some "2011-11-16T16:00:00") (some "2011-11-16T16:00:01") []] := by
  decide +kernel

/-- Example 3: "e2 was derived from e1. Here e2 is the subject, and e1 is the object." -/
theorem example3 :
    parseStmt "wasDerivedFrom(e2, e1)" =
      some (.derivation none (nq "e2") (nq "e1") none none none []) := by decide +kernel

/-- Example 4: "the optional activity a, the generation g2, and the usage u1". -/
theorem example4 :
    parseStmt "wasDerivedFrom(e2, e1, a, g2, u1)" =
      some (.derivation none (nq "e2") (nq "e1") (some (nq "a")) (some (nq "g2")) (some (nq "u1"))
        []) := by decide +kernel

/-- Example 5: "In a derivation expression, the activity, generation, and usage are optional
terms. They are specified in the first derivation, but not in the second." -/
theorem example5 :
    recogniseExpressions "wasDerivedFrom(e2, e1, a, g2, u1)\nwasDerivedFrom(e2, e1)" = true := by
  decide +kernel

/-- Example 6: "The start and end times for an activity are optional. They are specified in the
first expression, but not in the second." -/
theorem example6 :
    parseStmts "activity(a2, 2011-11-16T16:00:00, 2011-11-16T16:00:01)\nactivity(a1)" =
      some [.activity (nq "a2") (some "2011-11-16T16:00:00") (some "2011-11-16T16:00:01") [],
            .activity (nq "a1") none none []] := by decide +kernel

/-- Example 7: the marker `-` stands for a missing term. -/
theorem example7 :
    parseStmt "wasDerivedFrom(e2, e1, -, -, u1)" =
      some (.derivation none (nq "e2") (nq "e1") none none (some (nq "u1")) []) ∧
    parseStmt "wasDerivedFrom(e2, e1, a, -, -)" =
      some (.derivation none (nq "e2") (nq "e1") (some (nq "a")) none none []) := by
  decide +kernel

/-- Example 8: "the more succinct form is just shorthand for a complete expression with all
the markers specified": `activity(a1)` and `activity(a1, -, -)` denote the same statement. -/
theorem example8 : parseStmt "activity(a1)" = parseStmt "activity(a1, -, -)" ∧
    (parseStmt "activity(a1)").isSome = true := by decide +kernel

/-- Example 9: "one can optionally indicate the missing identifier using the - marker. This is
equivalent to the first expression." -/
theorem example9 :
    parseStmt "wasDerivedFrom(e2, e1)" = parseStmt "wasDerivedFrom(-; e2, e1)" ∧
    parseStmt "wasDerivedFrom(d; e2, e1)" =
      some (.derivation (some (nq "d")) (nq "e2") (nq "e1") none none none []) := by
  decide +kernel

/-- Example 10: "The first and second activity expressions do not specify any attributes, and
are equivalent. The third activity expression specifies two attributes." -/
theorem example10 :
    parseStmt "activity(ex:a1)" = parseStmt "activity(ex:a1, [])" ∧
    parseStmt "activity(ex:a1, [ex:param1=\"a\", ex:param2=\"b\"])" =
      some (.activity (exq "a1") none none
        [(exq "param1", ⟨"a", xsdQ "string", none⟩), (exq "param2", ⟨"b", xsdQ "string", none⟩)])
      := by decide +kernel

/-- Example 11: entity identifier `tr:WD-prov-dm-20111215` and attribute
`[ prov:type="document" ]`; then without attributes. -/
theorem example11 :
    parseStmt "entity(tr:WD-prov-dm-20111215, [ prov:type=\"document\" ])" =
      some (.entity ⟨some "tr", "WD-prov-dm-20111215"⟩
        [(provQ "type", ⟨"document", xsdQ "string", none⟩)]) ∧
    parseStmt "entity(tr:WD-prov-dm-20111215)" =
      some (.entity ⟨some "tr", "WD-prov-dm-20111215"⟩ []) := by decide +kernel

/-- Example 12: all eight activity expressions are valid; the first has identifier `ex:a10`,
start and end times and one attribute. -/
theorem example12 :
    recogniseExpressions "activity(ex:a10, 2011-11-16T16:00:00, 2011-11-16T16:00:01, [prov:type=\"createFile\"])
activity(ex:a10)
activity(ex:a10, -, -)
activity(ex:a10, -, -, [prov:type=\"edit\"])
activity(ex:a10, -, 2011-11-16T16:00:00)
activity(ex:a10, 2011-11-16T16:00:00, -)
activity(ex:a10, 2011-11-16T16:00:00, -, [prov:type=\"createFile\"])
activity(ex:a10, [prov:type=\"edit\"])" = true ∧
    parseStmt "activity(ex:a10, -, 2011-11-16T16:00:00)" =
      some (.activity (exq "a10") none (some "2011-11-16T16:00:00") []) := by decide +kernel

/-- Example 13, first expression: "ex:g1 is the optional generation identifier,
tr:WD-prov-dm-20111215 is the identifier of the entity being generated, ex:edit1 is the
optional identifier of the generating activity, 2011-11-16T16:00:00 is the optional generation
time, and [ex:fct="save"] is a list of optional attributes." -/
theorem example13_main :
    parseStmt "wasGeneratedBy(ex:g1; tr:WD-prov-dm-20111215, ex:edit1, 2011-11-16T16:00:00,  [ex:fct=\"save\"])" =
      some (.generation (some (exq "g1")) ⟨some "tr", "WD-prov-dm-20111215"⟩ (some (exq "edit1"))
        (some "2011-11-16T16:00:00") [(exq "fct", ⟨"save", xsdQ "string", none⟩)]) := by
  decide +kernel

/-- Example 13, the five remaining expressions that are generation expressions. -/
theorem example13_rest :
    recogniseExpressions "wasGeneratedBy(e2, a1, -)
wasGeneratedBy(e2, a1, 2011-11-16T16:00:00)
wasGeneratedBy(e2, a1, -, [ex:fct=\"save\"])
wasGeneratedBy(e2, [ex:fct=\"save\"])
wasGeneratedBy(ex:g1; e)" = true := by decide +kernel

/-- Example 13, last expression `wasGeneratedBy(ex:g1; e, a, tr:WD-prov-dm-20111215)`: the
fourth term is a qualified name where production [9] requires timeOrMarker, so it is not a
generationExpression.  It matches [49] extensibilityExpression only (with the unprefixed
predicate `wasGeneratedBy`), which §5 forbids ("the predicate MUST be a qualifiedName with a
non-empty prefix").  See Observations. -/
theorem example13_last_not_generation :
    (generationExpression 100 "wasGeneratedBy(ex:g1; e, a, tr:WD-prov-dm-20111215)".toList).isNone
      = true ∧
    (match parseExpression "wasGeneratedBy(ex:g1; e, a, tr:WD-prov-dm-20111215)" with
     | some (.extensibility x) => x.name == nq "wasGeneratedBy"
     | _ => false) = true ∧
    ((parseExpression "wasGeneratedBy(ex:g1; e, a, tr:WD-prov-dm-20111215)").map Expression.wf)
      = some false := by decide +kernel

/-- Example 14: "ex:u1 is the optional usage identifier, ex:act2 is the identifier of the using
activity, ar3:0111 is the identifier of the entity being used, 2011-11-16T16:00:00 is the
optional usage time, and [ex:fct="load"] is a list of optional attributes."  The remaining
four expressions are usage expressions too. -/
theorem example14 :
    parseStmt "used(ex:u1; ex:act2, ar3:0111, 2011-11-16T16:00:00, [ex:fct=\"load\"])" =
      some (.usage (some (exq "u1")) (exq "act2") (some ⟨some "ar3", "0111"⟩)
        (some "2011-11-16T16:00:00") [(exq "fct", ⟨"load", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "used(ex:act2)
used(ex:act2, ar3:0111, 2011-11-16T16:00:00)
used(a1,e1, -, [ex:fct=\"load\"])
used(ex:u1; ex:act2, ar3:0111, -)" = true := by decide +kernel

/-- Example 15: "ex:inf1 is the optional communication identifier, ex:a1 is the identifier of
the informed activity, ex:a2 is the identifier of the informant activity". -/
theorem example15 :
    parseStmt "wasInformedBy(ex:inf1; ex:a1, ex:a2, [ex:param1=\"a\", ex:param2=\"b\"])" =
      some (.communication (some (exq "inf1")) (exq "a1") (exq "a2")
        [(exq "param1", ⟨"a", xsdQ "string", none⟩), (exq "param2", ⟨"b", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "wasInformedBy(ex:a1, ex:a2)
wasInformedBy(ex:a1, ex:a2, [ex:param1=\"a\", ex:param2=\"b\"])
wasInformedBy(ex:i; ex:a1, ex:a2)
wasInformedBy(ex:i; ex:a1, ex:a2, [ex:param1=\"a\", ex:param2=\"b\"])" = true := by
  decide +kernel

/-- Example 16: start with trigger `ex:trigger` and starter `ex:act1`; the remaining five
expressions are start expressions. -/
theorem example16 :
    parseStmt "wasStartedBy(ex:start; ex:act2, ex:trigger, ex:act1, 2011-11-16T16:00:00, [ex:param=\"a\"])" =
      some (.start (some (exq "start")) (exq "act2") (some (exq "trigger")) (some (exq "act1"))
        (some "2011-11-16T16:00:00") [(exq "param", ⟨"a", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "wasStartedBy(ex:act2, -, ex:act1, -)
wasStartedBy(ex:act2, -, ex:act1, 2011-11-16T16:00:00)
wasStartedBy(ex:act2, -, -, 2011-11-16T16:00:00)
wasStartedBy(ex:act2, [ex:param=\"a\"])
wasStartedBy(ex:start; ex:act2, e, ex:act1, 2011-11-16T16:00:00)" = true := by decide +kernel

/-- Example 17: end with trigger `ex:trigger` and ender `ex:act3`; the remaining six
expressions are end expressions. -/
theorem example17 :
    parseStmt "wasEndedBy(ex:end; ex:act2, ex:trigger, ex:act3,  2011-11-16T16:00:00, [ex:param=\"a\"])" =
      some (.end (some (exq "end")) (exq "act2") (some (exq "trigger")) (some (exq "act3"))
        (some "2011-11-16T16:00:00") [(exq "param", ⟨"a", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "wasEndedBy(ex:act2, ex:trigger, -, -)
wasEndedBy(ex:act2, ex:trigger, -, 2011-11-16T16:00:00)
wasEndedBy(ex:act2, -, -, 2011-11-16T16:00:00)
wasEndedBy(ex:act2, -, -, 2011-11-16T16:00:00, [ex:param=\"a\"])
wasEndedBy(ex:end; ex:act2)
wasEndedBy(ex:end; ex:act2, ex:trigger, -, 2011-11-16T16:00:00)" = true := by decide +kernel

/-- Example 18: invalidation; the remaining six expressions are invalidation expressions. -/
theorem example18 :
    parseStmt "wasInvalidatedBy(ex:inv; tr:WD-prov-dm-20111215, ex:edit1, 2011-11-16T16:00:00,  [ex:fct=\"save\"])" =
      some (.invalidation (some (exq "inv")) ⟨some "tr", "WD-prov-dm-20111215"⟩ (some (exq "edit1"))
        (some "2011-11-16T16:00:00") [(exq "fct", ⟨"save", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "wasInvalidatedBy(tr:WD-prov-dm-20111215, ex:edit1, -)
wasInvalidatedBy(tr:WD-prov-dm-20111215, ex:edit1, 2011-11-16T16:00:00)
wasInvalidatedBy(e2, a1, -, [ex:fct=\"save\"])
wasInvalidatedBy(e2, -, -, [ex:fct=\"save\"])
wasInvalidatedBy(ex:inv; tr:WD-prov-dm-20111215, ex:edit1, -)
wasInvalidatedBy(tr:WD-prov-dm-20111215, ex:edit1, -)" = true := by decide +kernel

/-- Example 19: derivation with all optionals; the remaining nine expressions are derivation
expressions. -/
theorem example19 :
    parseStmt "wasDerivedFrom(ex:d; e2, e1, a, g2, u1, [ex:comment=\"a righteous derivation\"])" =
      some (.derivation (some (exq "d")) (nq "e2") (nq "e1") (some (nq "a")) (some (nq "g2"))
        (some (nq "u1")) [(exq "comment", ⟨"a righteous derivation", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "wasDerivedFrom(e2, e1)
wasDerivedFrom(e2, e1, a, g2, u1)
wasDerivedFrom(e2, e1, -, g2, u1)
wasDerivedFrom(e2, e1, a, -, u1)
wasDerivedFrom(e2, e1, a, g2, -)
wasDerivedFrom(e2, e1, a, -, -)
wasDerivedFrom(e2, e1, -, -, u1)
wasDerivedFrom(e2, e1, -, -, -)
wasDerivedFrom(ex:d; e2, e1, a, g2, u1)
wasDerivedFrom(-; e2, e1, a, g2, u1)" = true := by decide +kernel

/-- Example 20: a Revision is a derivation with prov:type='prov:Revision'. -/
theorem example20 :
    ((parseStmt "wasDerivedFrom(ex:d; e2, e1, a, g2, u1,
               [prov:type='prov:Revision',
                ex:comment=\"a righteous derivation\"])").map Stmt.isRevision) = some true := by
  decide +kernel

/-- Example 21: a Quotation. -/
theorem example21 :
    ((parseStmt "wasDerivedFrom(ex:quoteId1; ex:blockQuote,ex:blog, ex:act1, ex:g, ex:u,
               [ prov:type='prov:Quotation' ])").map Stmt.isQuotation) = some true := by
  decide +kernel

/-- Example 22 uses `prov:type='prov:PrimarySource'` (the spelling of §3.7.3.1), whereas the
MUST of §3.2.4 says `prov:type='prov:Primary-Source'`: the example is a primary source under
the first spelling and not under the second. -/
theorem example22 :
    ((parseStmt "wasDerivedFrom(ex:sourceId1;  ex:e1, ex:e2, ex:act, ex:g, ex:u,
               [ prov:type='prov:PrimarySource' ])").map
      (fun s => (s.isPrimarySource "PrimarySource", s.isPrimarySource "Primary-Source")))
      = some (true, false) := by decide +kernel

/-- Example 23: an agent of type prov:Person; then without attributes. -/
theorem example23 :
    ((parseStmt "agent(ex:ag4, [ prov:type='prov:Person', ex:name=\"David\" ])").map
      (Stmt.isAgentOfType "Person")) = some true ∧
    parseStmt "agent(ex:ag4)" = some (.agent (exq "ag4") []) := by decide +kernel

/-- Example 24: attribution with a QUALIFIED_NAME_LITERAL attribute value. -/
theorem example24 :
    parseStmt "wasAttributedTo(ex:attr; e, ag, [ex:license='cc:attributionURL' ])" =
      some (.attribution (some (exq "attr")) (nq "e") (nq "ag")
        [(exq "license", ⟨"cc:attributionURL", provQ "QUALIFIED_NAME", none⟩)]) ∧
    recogniseExpressions "wasAttributedTo(e, ag)
wasAttributedTo(e, ag, [ex:license='cc:attributionURL' ])" = true := by decide +kernel

/-- Example 25: the association expressions with both agent and plan positions written are
association expressions; `wasAssociatedWith(ex:a1, ex:ag1)` is not, because the group
`( "," agIdentifierOrMarker "," eIdentifierOrMarker )?` of [20] needs both terms.  It matches
only [49] with an unprefixed predicate and is rejected by §5.  See Observations. -/
theorem example25 :
    parseStmt "wasAssociatedWith(ex:assoc; ex:a1, ex:ag1, ex:e1, [ex:param1=\"a\", ex:param2=\"b\"])" =
      some (.association (some (exq "assoc")) (exq "a1") (some (exq "ag1")) (some (exq "e1"))
        [(exq "param1", ⟨"a", xsdQ "string", none⟩), (exq "param2", ⟨"b", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "wasAssociatedWith(ex:a1, -, ex:e1)
wasAssociatedWith(ex:a1, ex:ag1, ex:e1)
wasAssociatedWith(ex:a1, ex:ag1, ex:e1, [ex:param1=\"a\", ex:param2=\"b\"])
wasAssociatedWith(ex:assoc; ex:a1, -, ex:e1)" = true ∧
    (associationExpression 100 "wasAssociatedWith(ex:a1, ex:ag1)".toList).isNone = true ∧
    ((parseExpression "wasAssociatedWith(ex:a1, ex:ag1)").map Expression.wf) = some false := by
  decide +kernel

/-- Example 26: a plan. -/
theorem example26 :
    ((parseStmt "entity(ex:pl1,   [ prov:type='prov:Plan' ])").map (Stmt.isEntityOfType "Plan"))
      = some true := by decide +kernel

/-- Example 27: delegation; the remaining five expressions are delegation expressions. -/
theorem example27 :
    parseStmt "actedOnBehalfOf(ex:del1; ex:ag2, ex:ag1, ex:a, [prov:type=\"contract\"])" =
      some (.delegation (some (exq "del1")) (exq "ag2") (exq "ag1") (some (exq "a"))
        [(provQ "type", ⟨"contract", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "actedOnBehalfOf(ex:ag1, ex:ag2)
actedOnBehalfOf(ex:ag1, ex:ag2, ex:a)
actedOnBehalfOf(ex:ag1, ex:ag2, -, [prov:type=\"delegation\"])
actedOnBehalfOf(ex:ag2, ex:ag3, ex:a, [prov:type=\"contract\"])
actedOnBehalfOf(ex:del1; ex:ag2, ex:ag3, ex:a, [prov:type=\"contract\"])" = true := by
  decide +kernel

/-- Example 28: influence; the remaining three expressions are influence expressions. -/
theorem example28 :
    parseStmt "wasInfluencedBy(ex:infl1;e2,e1,[ex:param=\"a\"])" =
      some (.influence (some (exq "infl1")) (nq "e2") (nq "e1")
        [(exq "param", ⟨"a", xsdQ "string", none⟩)]) ∧
    recogniseExpressions "wasInfluencedBy(ex:e2,ex:e1)
wasInfluencedBy(ex:e2,ex:e1,[ex:param=\"a\"])
wasInfluencedBy(ex:infl1; ex:e2,ex:e1)" = true := by decide +kernel

end Owl2Verify.SemWeb.Full.ProvN
