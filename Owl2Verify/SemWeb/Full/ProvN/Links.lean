import Owl2Verify.SemWeb.Full.ProvN.Examples1

/-!
  Owl2Verify.SemWeb.Full.ProvN.Links

  Linking Across Provenance Bundles (PROV-LINKS), W3C Working Group Note 30 April 2013
  (https://www.w3.org/TR/2013/NOTE-prov-links-20130430/): §2 the Mention relation and its
  PROV-N production, §3 the two OWL properties (as data), §5 the two constraints, and Examples
  1 and 2.  §4 (XML schema) is not translated.
-/

namespace Owl2Verify.SemWeb.Full.ProvN.Links

open Owl2Verify.SemWeb.Full.ProvN

/-- §2 "A mention relation, written prov:mentionOf(infra, supra, b) in PROV-N, has:
specificEntity (infra); generalEntity (supra); bundle (b)."  "Like specialization, a mention is
not ... an influence, and therefore does not have an id and attributes." -/
structure Mention where
  specificEntity : QName
  generalEntity : QName
  bundle : QName
deriving DecidableEq, Repr

/-- §2 mentionExpression ::= "prov:mentionOf" "(" eIdentifier "," eIdentifier "," bIdentifier
")" ; bIdentifier ::= identifier -/
def mentionExpression : P Mention := do
  kw "prov:mentionOf"; tok "("
  let a ← qname; tok ","; let b ← qname; tok ","; let c ← qname
  tok ")"
  pure ⟨a, b, c⟩

/-- Statements of a PROV-LINKS instance. -/
inductive LStmt where
  | mention (m : Mention)
  | prov (s : Stmt)
deriving DecidableEq, Repr

/-- A mention or a PROV-N expression with a PROV-DM statement. -/
def lexpression (L : Nat) : P LStmt :=
  (LStmt.mention <$> mentionExpression)
  <|> (do let e ← expression L
          match e.toStmt with
          | some s => pure (.prov s)
          | none => failure)

/-- A bundle whose expressions may be mentions. -/
structure LBundle where
  id : QName
  stmts : List LStmt
deriving DecidableEq, Repr

/-- PROV-N [23] with mention expressions allowed among the expressions. -/
def lbundle (L : Nat) : P LBundle := do
  kw "bundle"
  let id ← qname
  let _ ← optional (namespaceDeclarations L)
  let es ← manyF (lexpression L) L
  kw "endBundle"
  pure ⟨id, es⟩

/-- Parse a sequence of bundles. -/
def parseBundles (s : String) : Option (List LBundle) :=
  (decodeUEscapes s.toList).bind (runAll (fun L => manyF (lbundle L) L))

/-- Parse a sequence of statements. -/
def parseL (s : String) : Option (List LStmt) :=
  (decodeUEscapes s.toList).bind (runAll (fun L => manyF (lexpression L) L))

/-- §2 "We note that the concept Mention is an extension of the PROV data model; therefore, its
textual notation has to be prefixed, prov:mentionOf, according the extensibility rules of the
provenance notation": every mention expression is a PROV-N extensibilityExpression (checked on
the examples below). -/
def mentionIsExtension (s : String) : Bool :=
  ((decodeUEscapes s.toList).bind (runAll extensibilityExpression)).isSome

/-! ## §3 Ontological definition (as data) -/

/-- An OWL object property declaration as given in §3. -/
structure PropertyDecl where
  iri : String
  superProperties : List String
  domain : String
  range : String
deriving DecidableEq, Repr

/-- §3 "Property: prov:mentionOf ... has super-properties prov:specializationOf, has domain
prov:Entity, has range prov:Entity"; "Property: prov:asInBundle ... has domain prov:Entity, has
range prov:Bundle". -/
def ontology : List PropertyDecl :=
  [⟨"http://www.w3.org/ns/prov#mentionOf", ["http://www.w3.org/ns/prov#specializationOf"],
     "http://www.w3.org/ns/prov#Entity", "http://www.w3.org/ns/prov#Entity"⟩,
   ⟨"http://www.w3.org/ns/prov#asInBundle", [],
     "http://www.w3.org/ns/prov#Entity", "http://www.w3.org/ns/prov#Bundle"⟩]

/-- §3 "When :x prov:mentionOf :y and :y is described in Bundle :b, the triple :x
prov:asInBundle :b is also asserted": the RDF encoding of a mention as two triples. -/
def Mention.toTriples (m : Mention) : List (QName × QName × QName) :=
  [(m.specificEntity, provQ "mentionOf", m.generalEntity),
   (m.specificEntity, provQ "asInBundle", m.bundle)]

/-! ## §5 Constraints -/

/-- §5 "IF mentionOf(e2,e1,b) THEN specializationOf(e2,e1)": the instance contains the
specialization for every mention. -/
def mentionSpecialization (I : List LStmt) : Bool :=
  I.all (fun s => match s with
    | .mention m => I.contains (.prov (.specialization m.specificEntity m.generalEntity))
    | _ => true)

/-- Apply the first constraint as an inference: add the specializations. -/
def addSpecializations (I : List LStmt) : List LStmt :=
  I ++ I.filterMap (fun s => match s with
    | .mention m => some (.prov (.specialization m.specificEntity m.generalEntity))
    | _ => none)

/-- §5 "An entity can be the subject of at most one mention relation. IF mentionOf(e, e1, b1)
and mentionOf(e, e2, b2), THEN e1=e2 and b1=b2." (Ground check: syntactic equality.) -/
def mentionUnique (I : List LStmt) : Bool :=
  let ms := I.filterMap (fun s => match s with | .mention m => some m | _ => none)
  ms.all (fun m => ms.all (fun m' =>
    m.specificEntity != m'.specificEntity ||
      (m.generalEntity == m'.generalEntity && m.bundle == m'.bundle)))

theorem addSpecializations_ok :
    mentionSpecialization (addSpecializations
      [.mention ⟨exq "x", exq "y", exq "b"⟩, .prov (.entity (exq "x") [])]) = true := by decide

/-! ## Examples -/

/-- Example 1, bundles ex:run1 and ex:run2 as published. -/
def ex1runs : String := "bundle ex:run1
    activity(ex:a1, 2011-11-16T16:00:00, 2011-11-16T17:00:00)  //duration: 1hour
    wasAssociatedWith(ex:a1, ex:Bob, [prov:role='ex:controller'])
endBundle

bundle ex:run2
    activity(ex:a2, 2011-11-17T10:00:00, 2011-11-17T17:00:00)  //duration: 7hours
    wasAssociatedWith(ex:a2, ex:Bob, [prov:role='ex:controller'])
endBundle"

/-- Example 1: `wasAssociatedWith(ex:a1, ex:Bob, [prov:role='ex:controller'])` gives the agent
but no plan position, which production [20] of PROV-N does not allow (the group needs
`"," agIdentifierOrMarker "," eIdentifierOrMarker`), so the bundles as published are not
PROV-N; with the marker for the plan (`ex:Bob, -, [...]`) they are. -/
theorem example1_runs :
    parseBundles ex1runs = none ∧
    (parseBundles "bundle ex:run1
    activity(ex:a1, 2011-11-16T16:00:00, 2011-11-16T17:00:00)
    wasAssociatedWith(ex:a1, ex:Bob, -, [prov:role='ex:controller'])
endBundle").isSome = true := by decide +kernel

/-- Example 1, bundle tool:analysis01: two agents, two mentions of ex:Bob in ex:run1 and
ex:run2; the uniqueness constraint holds. -/
theorem example1_analysis :
    ((parseBundles "bundle tool:analysis01
    agent(tool:Bob-2011-11-16, [perf:rating=\"good\"])
    prov:mentionOf(tool:Bob-2011-11-16, ex:Bob, ex:run1)

    agent(tool:Bob-2011-11-17, [perf:rating=\"bad\"])
    prov:mentionOf(tool:Bob-2011-11-17, ex:Bob, ex:run2)
endBundle").map (fun bs => bs.map (fun b =>
      (b.stmts.filterMap (fun s => match s with | .mention m => some m | _ => none),
       mentionUnique b.stmts, mentionSpecialization (addSpecializations b.stmts))))) =
      some [([⟨⟨some "tool", "Bob-2011-11-16"⟩, exq "Bob", exq "run1"⟩,
              ⟨⟨some "tool", "Bob-2011-11-17"⟩, exq "Bob", exq "run2"⟩], true, true)] := by
  decide +kernel

/-- Example 2, both bundles and the two statements about obs:bundle1. -/
theorem example2 :
    (parseBundles "bundle obs:bundle1
  entity(ex:report1, [ prov:type=\"report\", ex:version=1 ])
  wasGeneratedBy(ex:report1, -, 2012-05-24T10:00:01)
  entity(ex:report2, [ prov:type=\"report\", ex:version=2 ])
  wasGeneratedBy(ex:report2, -, 2012-05-25T11:00:01)
  wasDerivedFrom(ex:report2, ex:report1)
endBundle

bundle tool:bundle2
  entity(tool:bundle2, [ prov:type='viz:Configuration', prov:type='prov:Bundle' ])
  wasAttributedTo(tool:bundle2, viz:Visualizer)

  entity(tool:report1, [ viz:color=\"orange\" ])
  prov:mentionOf(tool:report1, ex:report1, obs:bundle1)

  entity(tool:report2, [ viz:color=\"blue\" ])
  prov:mentionOf(tool:report2, ex:report2, obs:bundle1)
endBundle").isSome = true ∧
    parseL "entity(obs:bundle1, [ prov:type='prov:Bundle' ])
wasAttributedTo(obs:bundle1, ex:observer01)" =
      some [.prov (.entity ⟨some "obs", "bundle1"⟩ [(provQ "type", ⟨"prov:Bundle", provQ "QUALIFIED_NAME", none⟩)]),
            .prov (.attribution none ⟨some "obs", "bundle1"⟩ (exq "observer01") [])] ∧
    mentionIsExtension "prov:mentionOf(tool:report1, ex:report1, obs:bundle1)" = true := by
  decide +kernel

/-- A violation of the uniqueness constraint is detected. -/
theorem mention_unique_detects :
    (parseL "prov:mentionOf(ex:x, ex:y, ex:b1)\nprov:mentionOf(ex:x, ex:y, ex:b2)").map mentionUnique
      = some false := by decide +kernel

end Owl2Verify.SemWeb.Full.ProvN.Links
