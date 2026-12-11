/-
OWL 2 Profiles (Second Edition) -- complete Lean translation, part 2: the three profiles
OWL 2 EL (Section 2, Appendix 6.1), OWL 2 QL (Section 3, Appendix 6.2) and OWL 2 RL (Section 4.2,
Appendix 6.3) as decidable (Bool-valued) membership predicates over the full abstract syntax of
`Syntax.lean`.

Each production of the profile grammar is one function (or one match arm). Where the profile
grammar says a production is "the same as in the structural specification", the arm accepts it
unchanged. The global restrictions of Section 11 of the Structural Specification, which every
profile requires, belong to another specification and are a parameter `S11 : Ontology → Bool`.
-/
import Owl2Verify.SemWeb.Full.OwlProfilesFull.Syntax

namespace Owl2Verify.SemWeb.Full.OwlProfilesFull

/-! ## Structural equality on class expressions (needed by the EL global restriction) -/

mutual
/-- Boolean structural equality of data ranges. -/
def DataRange.beq : DataRange → DataRange → Bool
  | .datatype a, .datatype b => a == b
  | .dataIntersectionOf as, .dataIntersectionOf bs => DataRange.beqs as bs
  | .dataUnionOf as, .dataUnionOf bs => DataRange.beqs as bs
  | .dataComplementOf a, .dataComplementOf b => DataRange.beq a b
  | .dataOneOf as, .dataOneOf bs => as == bs
  | .datatypeRestriction a fa, .datatypeRestriction b fb => a == b && fa == fb
  | _, _ => false
/-- Boolean structural equality of lists of data ranges. -/
def DataRange.beqs : List DataRange → List DataRange → Bool
  | [], [] => true
  | a :: as, b :: bs => DataRange.beq a b && DataRange.beqs as bs
  | _, _ => false
end

/-- Boolean equality of optional data ranges. -/
def DataRange.beqo : Option DataRange → Option DataRange → Bool
  | none, none => true
  | some a, some b => DataRange.beq a b
  | _, _ => false

mutual
/-- Boolean structural equality of class expressions. -/
def ClassExpression.beq : ClassExpression → ClassExpression → Bool
  | .class a, .class b => a == b
  | .objectIntersectionOf as, .objectIntersectionOf bs => ClassExpression.beqs as bs
  | .objectUnionOf as, .objectUnionOf bs => ClassExpression.beqs as bs
  | .objectComplementOf a, .objectComplementOf b => ClassExpression.beq a b
  | .objectOneOf as, .objectOneOf bs => as == bs
  | .objectSomeValuesFrom p a, .objectSomeValuesFrom q b => p == q && ClassExpression.beq a b
  | .objectAllValuesFrom p a, .objectAllValuesFrom q b => p == q && ClassExpression.beq a b
  | .objectHasValue p i, .objectHasValue q j => p == q && i == j
  | .objectHasSelf p, .objectHasSelf q => p == q
  | .objectMinCardinality n p a, .objectMinCardinality m q b =>
      n == m && p == q && ClassExpression.beqo a b
  | .objectMaxCardinality n p a, .objectMaxCardinality m q b =>
      n == m && p == q && ClassExpression.beqo a b
  | .objectExactCardinality n p a, .objectExactCardinality m q b =>
      n == m && p == q && ClassExpression.beqo a b
  | .dataSomeValuesFrom ps r, .dataSomeValuesFrom qs s => ps == qs && DataRange.beq r s
  | .dataAllValuesFrom ps r, .dataAllValuesFrom qs s => ps == qs && DataRange.beq r s
  | .dataHasValue p l, .dataHasValue q k => p == q && l == k
  | .dataMinCardinality n p r, .dataMinCardinality m q s =>
      n == m && p == q && DataRange.beqo r s
  | .dataMaxCardinality n p r, .dataMaxCardinality m q s =>
      n == m && p == q && DataRange.beqo r s
  | .dataExactCardinality n p r, .dataExactCardinality m q s =>
      n == m && p == q && DataRange.beqo r s
  | _, _ => false
/-- Boolean structural equality of lists of class expressions. -/
def ClassExpression.beqs : List ClassExpression → List ClassExpression → Bool
  | [], [] => true
  | a :: as, b :: bs => ClassExpression.beq a b && ClassExpression.beqs as bs
  | _, _ => false
/-- Boolean equality of optional class expressions. -/
def ClassExpression.beqo : Option ClassExpression → Option ClassExpression → Bool
  | none, none => true
  | some a, some b => ClassExpression.beq a b
  | _, _ => false
end

/-! ## Common checks -/

/-- Is the class expression the class `owl:Thing`? -/
def isThing : ClassExpression → Bool
  | .class c => c == "owl:Thing"
  | _ => false

/-- A named individual (`Individual := NamedIndividual`, Profiles 2.2.1 and 3.2.1). -/
def isNamed : Individual → Bool
  | .named _ => true
  | .anon _ => false

/-! ## OWL 2 EL (Section 2.2 and Appendix 6.1) -/

/-- 2.2.1: a datatype IRI admissible in OWL 2 EL: not one of those that "MUST NOT be used in
OWL 2 EL". (IRIs outside the OWL 2 datatype map, i.e. datatypes introduced by a
DatatypeDefinition, are left to the Section 11 parameter.) -/
def elDatatype (d : IRI) : Bool := !elForbiddenDatatypes.contains d

/-- 2.2.1 applied to literals: the datatype of a typed literal must not be a forbidden one
(see Observation O3: the grammar `Datatype := IRI` does not itself encode the list). -/
def elLiteral (l : Literal) : Bool := elDatatype l.dt

/-- 2.2.2: `ObjectPropertyExpression := ObjectProperty` ("Inverse properties are not supported
in OWL 2 EL"). -/
def elOPE : ObjectPropertyExpression → Bool
  | .prop _ => true
  | .inverseOf _ => false

mutual
/-- 2.2.4 / 6.1: `DataRange := Datatype | DataIntersectionOf | DataOneOf`,
`DataIntersectionOf := 'DataIntersectionOf' '(' DataRange DataRange { DataRange } ')'`,
`DataOneOf := 'DataOneOf' '(' Literal ')'`. -/
def elDataRange : DataRange → Bool
  | .datatype d => elDatatype d
  | .dataIntersectionOf rs => 2 ≤ rs.length && elDataRanges rs
  | .dataOneOf ls => ls.length == 1 && ls.all elLiteral
  | _ => false
/-- List version of `elDataRange`. -/
def elDataRanges : List DataRange → Bool
  | [] => true
  | r :: rs => elDataRange r && elDataRanges rs
end

mutual
/-- 2.2.3 / 6.1: `ClassExpression := Class | ObjectIntersectionOf | ObjectOneOf |
ObjectSomeValuesFrom | ObjectHasValue | ObjectHasSelf | DataSomeValuesFrom | DataHasValue`,
with `ObjectOneOf := 'ObjectOneOf' '(' Individual ')'` and
`DataSomeValuesFrom := 'DataSomeValuesFrom' '(' DataPropertyExpression
{ DataPropertyExpression } DataRange ')'`. -/
def elCE : ClassExpression → Bool
  | .class _ => true
  | .objectIntersectionOf cs => 2 ≤ cs.length && elCEs cs
  | .objectOneOf is => is.length == 1 && is.all isNamed
  | .objectSomeValuesFrom p c => elOPE p && elCE c
  | .objectHasValue p i => elOPE p && isNamed i
  | .objectHasSelf p => elOPE p
  | .dataSomeValuesFrom ps r => 1 ≤ ps.length && elDataRange r
  | .dataHasValue _ l => elLiteral l
  | _ => false
/-- List version of `elCE`. -/
def elCEs : List ClassExpression → Bool
  | [] => true
  | c :: cs => elCE c && elCEs cs
end

/-- 5.8 declarations under 2.2.1: datatypes declared must be admissible. -/
def elEntity : Entity → Bool
  | .datatype d => elDatatype d
  | _ => true

/-- 2.2.5 / 6.1: `Axiom := Declaration | ClassAxiom | ObjectPropertyAxiom | DataPropertyAxiom |
DatatypeDefinition | HasKey | Assertion | AnnotationAxiom`, with
`ClassAxiom := SubClassOf | EquivalentClasses | DisjointClasses`,
`ObjectPropertyAxiom := EquivalentObjectProperties | SubObjectPropertyOf | ObjectPropertyDomain |
ObjectPropertyRange | ReflexiveObjectProperty | TransitiveObjectProperty`,
`DataPropertyAxiom := SubDataPropertyOf | EquivalentDataProperties | DataPropertyDomain |
DataPropertyRange | FunctionalDataProperty`, and all assertions with `Individual :=
NamedIndividual`. -/
def elAxiom : Axiom → Bool
  | .declaration e => elEntity e
  | .subClassOf a b => elCE a && elCE b
  | .equivalentClasses cs => 2 ≤ cs.length && elCEs cs
  | .disjointClasses cs => 2 ≤ cs.length && elCEs cs
  | .subObjectPropertyOf (.ope p) q => elOPE p && elOPE q
  | .subObjectPropertyOf (.chain ps) q => 2 ≤ ps.length && ps.all elOPE && elOPE q
  | .equivalentObjectProperties ps => 2 ≤ ps.length && ps.all elOPE
  | .objectPropertyDomain p c => elOPE p && elCE c
  | .objectPropertyRange p c => elOPE p && elCE c
  | .reflexiveObjectProperty p => elOPE p
  | .transitiveObjectProperty p => elOPE p
  | .subDataPropertyOf _ _ => true
  | .equivalentDataProperties ps => 2 ≤ ps.length
  | .dataPropertyDomain _ c => elCE c
  | .dataPropertyRange _ r => elDataRange r
  | .functionalDataProperty _ => true
  | .datatypeDefinition d r => elDatatype d && elDataRange r
  | .hasKey c ops _ => elCE c && ops.all elOPE
  | .sameIndividual is => 2 ≤ is.length && is.all isNamed
  | .differentIndividuals is => 2 ≤ is.length && is.all isNamed
  | .classAssertion c i => elCE c && isNamed i
  | .objectPropertyAssertion p s t => elOPE p && isNamed s && isNamed t
  | .negativeObjectPropertyAssertion p s t => elOPE p && isNamed s && isNamed t
  | .dataPropertyAssertion _ s v => isNamed s && elLiteral v
  | .negativeDataPropertyAssertion _ s v => isNamed s && elLiteral v
  | .annotationAssertion _ _ _ => true
  | .subAnnotationPropertyOf _ _ => true
  | .annotationPropertyDomain _ _ => true
  | .annotationPropertyRange _ _ => true
  | _ => false

/-! ### 2.2.6 Global restrictions of OWL 2 EL -/

/-- 2.2.6: "The set of axioms Ax imposes a range restriction to a class expression CE on an
object property OP1 if Ax contains the following axioms, where k ≥ 1 is an integer and OPi are
object properties: SubObjectPropertyOf( OP1 OP2) ... SubObjectPropertyOf( OPk-1 OPk )
ObjectPropertyRange( OPk CE )". (Literal reading: only SubObjectPropertyOf axioms between
named object properties count as steps; see Observation O8.) -/
inductive ImposesRange (Ax : List Axiom) : IRI → ClassExpression → Prop where
  | range {op : IRI} {ce : ClassExpression} :
      Axiom.objectPropertyRange (.prop op) ce ∈ Ax → ImposesRange Ax op ce
  | step {op1 op2 : IRI} {ce : ClassExpression} :
      Axiom.subObjectPropertyOf (.ope (.prop op1)) (.prop op2) ∈ Ax →
      ImposesRange Ax op2 ce → ImposesRange Ax op1 ce

/-- 2.2.6: "if Ax contains SubObjectPropertyOf( ObjectPropertyChain( OP1 ... OPn ) OP ) and Ax
imposes a range restriction to some class expression CE on OP then Ax MUST impose a range
restriction to CE on OPn." -/
def ELRangeRestriction (Ax : List Axiom) : Prop :=
  ∀ (ops : List IRI) (op : IRI) (ce : ClassExpression),
    Axiom.subObjectPropertyOf (.chain (ops.map .prop)) (.prop op) ∈ Ax →
    ops ≠ [] → ImposesRange Ax op ce → ImposesRange Ax (ops.getLast?.getD "") ce

/-- A SubObjectPropertyOf step `OPi → OPi+1` between named properties. -/
def edgeOf : Axiom → Option (IRI × IRI)
  | .subObjectPropertyOf (.ope (.prop a)) (.prop b) => some (a, b)
  | _ => none

/-- The SubObjectPropertyOf steps of Ax. -/
def subPropEdges (Ax : List Axiom) : List (IRI × IRI) := Ax.filterMap edgeOf

/-- An `ObjectPropertyRange( OPk CE )` axiom on a named property. -/
def rangeOf : Axiom → Option (IRI × ClassExpression)
  | .objectPropertyRange (.prop a) c => some (a, c)
  | _ => none

/-- The range axioms of Ax. -/
def rangeAxioms (Ax : List Axiom) : List (IRI × ClassExpression) := Ax.filterMap rangeOf

/-- The names of a list of object property expressions, if all are named properties. -/
def namedProps : List ObjectPropertyExpression → Option (List IRI)
  | [] => some []
  | .prop p :: ps => (namedProps ps).map (p :: ·)
  | .inverseOf _ :: _ => none

/-- A chain axiom `SubObjectPropertyOf( ObjectPropertyChain( OP1 ... OPn ) OP )` with named
properties, as the pair (OPn, OP). Chains with an inverse are skipped: 2.2.6 speaks of object
properties, and EL admits no inverses anyway. -/
def chainOf : Axiom → Option (IRI × IRI)
  | .subObjectPropertyOf (.chain ps) (.prop b) =>
      (namedProps ps).bind fun ops => if ops = [] then none else some (ops.getLast?.getD "", b)
  | _ => none

/-- The chain axioms of Ax. -/
def chainAxioms (Ax : List Axiom) : List (IRI × IRI) := Ax.filterMap chainOf

/-- Bounded reachability along SubObjectPropertyOf steps: properties reachable from `x` in at
most `n` steps (modelling note: fuel). -/
def reachWithin (E : List (IRI × IRI)) : Nat → IRI → List IRI
  | 0, x => [x]
  | n + 1, x => x :: (E.filter (fun e => e.1 == x)).flatMap (fun e => reachWithin E n e.2)

/-- Does Ax impose (within `n` SubObjectPropertyOf steps) a range restriction to `ce` on `op`? -/
def imposesRangeB (Ax : List Axiom) (n : Nat) (op : IRI) (ce : ClassExpression) : Bool :=
  (reachWithin (subPropEdges Ax) n op).any fun q =>
    (rangeAxioms Ax).any fun rc => rc.1 == q && ClassExpression.beq rc.2 ce

/-- Executable 2.2.6 check. Fuel: `|subPropEdges Ax|` steps, which suffices because a shortest
SubObjectPropertyOf path never visits a property twice (proved in `ELGlobal.lean`:
`imposesRange_iff_bounded`, `elRangeRestrictionB_correct`). -/
def elRangeRestrictionB (Ax : List Axiom) : Bool :=
  let n := (subPropEdges Ax).length
  (chainAxioms Ax).all fun (last, op) =>
    (reachWithin (subPropEdges Ax) n op).all fun q =>
      (rangeAxioms Ax).all fun rc => rc.1 != q || imposesRangeB Ax n last rc.2

/-- OWL 2 EL membership: grammar of 6.1 on every axiom, the Section 11 restrictions (parameter),
and the 2.2.6 range/chain restriction. -/
def inEL (S11 : Ontology → Bool) (O : Ontology) : Bool :=
  S11 O && O.axioms.all elAxiom && elRangeRestrictionB O.axioms

/-! ## OWL 2 QL (Section 3.2 and Appendix 6.2) -/

/-- 3.2.1: admissible datatype in OWL 2 QL. -/
def qlDatatype (d : IRI) : Bool := !qlForbiddenDatatypes.contains d

/-- 3.2.1 applied to literals. -/
def qlLiteral (l : Literal) : Bool := qlDatatype l.dt

mutual
/-- 3.2.4 / 6.2: `DataRange := Datatype | DataIntersectionOf`. -/
def qlDataRange : DataRange → Bool
  | .datatype d => qlDatatype d
  | .dataIntersectionOf rs => 2 ≤ rs.length && qlDataRanges rs
  | _ => false
/-- List version of `qlDataRange`. -/
def qlDataRanges : List DataRange → Bool
  | [] => true
  | r :: rs => qlDataRange r && qlDataRanges rs
end

/-- 6.2: `DataSomeValuesFrom := 'DataSomeValuesFrom' '(' DataPropertyExpression DataRange ')'`
(one data property only, Observation O5). -/
def qlDataSomeValuesFrom : ClassExpression → Bool
  | .dataSomeValuesFrom ps r => ps.length == 1 && qlDataRange r
  | _ => false

/-- 3.2.3 / 6.2: `subClassExpression := Class | subObjectSomeValuesFrom | DataSomeValuesFrom`,
`subObjectSomeValuesFrom := 'ObjectSomeValuesFrom' '(' ObjectPropertyExpression owl:Thing ')'`.
(3.2.2: QL property expressions are unrestricted.) -/
def qlSub : ClassExpression → Bool
  | .class _ => true
  | .objectSomeValuesFrom _ c => isThing c
  | c@(.dataSomeValuesFrom _ _) => qlDataSomeValuesFrom c
  | _ => false

mutual
/-- 3.2.3 / 6.2: `superClassExpression := Class | superObjectIntersectionOf |
superObjectComplementOf | superObjectSomeValuesFrom | DataSomeValuesFrom`, with
`superObjectIntersectionOf := 'ObjectIntersectionOf' '(' superClassExpression
superClassExpression { superClassExpression } ')'`,
`superObjectComplementOf := 'ObjectComplementOf' '(' subClassExpression ')'`,
`superObjectSomeValuesFrom := 'ObjectSomeValuesFrom' '(' ObjectPropertyExpression Class ')'`. -/
def qlSuper : ClassExpression → Bool
  | .class _ => true
  | .objectIntersectionOf cs => 2 ≤ cs.length && qlSupers cs
  | .objectComplementOf c => qlSub c
  | .objectSomeValuesFrom _ (.class _) => true
  | .dataSomeValuesFrom ps r => ps.length == 1 && qlDataRange r
  | _ => false
/-- List version of `qlSuper`. -/
def qlSupers : List ClassExpression → Bool
  | [] => true
  | c :: cs => qlSuper c && qlSupers cs
end

/-- 5.8 declarations under 3.2.1. -/
def qlEntity : Entity → Bool
  | .datatype d => qlDatatype d
  | _ => true

/-- 3.2.5 / 6.2 axioms. `Axiom := Declaration | ClassAxiom | ObjectPropertyAxiom |
DataPropertyAxiom | DatatypeDefinition | Assertion | AnnotationAxiom` (no HasKey);
`ObjectPropertyAxiom := SubObjectPropertyOf | EquivalentObjectProperties |
DisjointObjectProperties | InverseObjectProperties | ObjectPropertyDomain | ObjectPropertyRange |
ReflexiveObjectProperty | SymmetricObjectProperty | AsymmetricObjectProperty`;
`DataPropertyAxiom := SubDataPropertyOf | EquivalentDataProperties | DisjointDataProperties |
DataPropertyDomain | DataPropertyRange`; `Assertion := DifferentIndividuals | ClassAssertion |
ObjectPropertyAssertion | DataPropertyAssertion` with `ClassAssertion := 'ClassAssertion' '('
axiomAnnotations Class Individual ')'`.
The flag `irreflexive` selects the reading of Observation O4: `false` (the default, `qlAxiom`)
is the grammar as written, which omits IrreflexiveObjectProperty although Section 3.1 lists it. -/
def qlAxiomG (irreflexive : Bool) : Axiom → Bool
  | .declaration e => qlEntity e
  | .subClassOf a b => qlSub a && qlSuper b
  | .equivalentClasses cs => 2 ≤ cs.length && cs.all qlSub
  | .disjointClasses cs => 2 ≤ cs.length && cs.all qlSub
  | .subObjectPropertyOf (.ope _) _ => true
  | .equivalentObjectProperties ps => 2 ≤ ps.length
  | .disjointObjectProperties ps => 2 ≤ ps.length
  | .inverseObjectProperties _ _ => true
  | .objectPropertyDomain _ c => qlSuper c
  | .objectPropertyRange _ c => qlSuper c
  | .reflexiveObjectProperty _ => true
  | .irreflexiveObjectProperty _ => irreflexive
  | .symmetricObjectProperty _ => true
  | .asymmetricObjectProperty _ => true
  | .subDataPropertyOf _ _ => true
  | .equivalentDataProperties ps => 2 ≤ ps.length
  | .disjointDataProperties ps => 2 ≤ ps.length
  | .dataPropertyDomain _ c => qlSuper c
  | .dataPropertyRange _ r => qlDataRange r
  | .datatypeDefinition d r => qlDatatype d && qlDataRange r
  | .differentIndividuals is => 2 ≤ is.length && is.all isNamed
  | .classAssertion (.class _) i => isNamed i
  | .objectPropertyAssertion _ s t => isNamed s && isNamed t
  | .dataPropertyAssertion _ s v => isNamed s && qlLiteral v
  | .annotationAssertion _ _ _ => true
  | .subAnnotationPropertyOf _ _ => true
  | .annotationPropertyDomain _ _ => true
  | .annotationPropertyRange _ _ => true
  | _ => false

/-- The QL axiom grammar as written in 3.2.5 and 6.2. -/
def qlAxiom : Axiom → Bool := qlAxiomG false

/-- OWL 2 QL membership (3.2: "each OWL 2 QL ontology must satisfy the global restrictions on
axioms defined in Section 11 of the structural specification"). -/
def inQL (S11 : Ontology → Bool) (O : Ontology) : Bool :=
  S11 O && O.axioms.all qlAxiom

/-! ## OWL 2 RL (Section 4.2 and Appendix 6.3) -/

/-- 4.2.1: admissible datatype in OWL 2 RL ("owl:real and owl:rational MUST NOT be used"). -/
def rlDatatype (d : IRI) : Bool := !rlForbiddenDatatypes.contains d

/-- 4.2.1 applied to literals. -/
def rlLiteral (l : Literal) : Bool := rlDatatype l.dt

/-- 4.2.1/4.2.2: object property expressions are as in the structural specification, except that
the predefined owl:topObjectProperty and owl:bottomObjectProperty are not supported. -/
def rlOPE : ObjectPropertyExpression → Bool
  | .prop p => !rlForbiddenProperties.contains p
  | .inverseOf p => !rlForbiddenProperties.contains p

/-- 4.2.1: data properties other than owl:topDataProperty and owl:bottomDataProperty. -/
def rlDPE (p : DataPropertyExpression) : Bool := !rlForbiddenProperties.contains p

mutual
/-- 4.2.4 / 6.3: `DataRange := Datatype | DataIntersectionOf`. -/
def rlDataRange : DataRange → Bool
  | .datatype d => rlDatatype d
  | .dataIntersectionOf rs => 2 ≤ rs.length && rlDataRanges rs
  | _ => false
/-- List version of `rlDataRange`. -/
def rlDataRanges : List DataRange → Bool
  | [] => true
  | r :: rs => rlDataRange r && rlDataRanges rs
end

/-- Optional data range (`[ DataRange ]`). -/
def rlDataRangeO : Option DataRange → Bool
  | none => true
  | some r => rlDataRange r

mutual
/-- 4.2.3 / 6.3: `subClassExpression := Class other than owl:Thing | subObjectIntersectionOf |
subObjectUnionOf | ObjectOneOf | subObjectSomeValuesFrom | ObjectHasValue | DataSomeValuesFrom |
DataHasValue`; `subObjectIntersectionOf`, `subObjectUnionOf` have at least two
subClassExpressions; `subObjectSomeValuesFrom := 'ObjectSomeValuesFrom' '('
ObjectPropertyExpression subClassExpression ')' | 'ObjectSomeValuesFrom' '('
ObjectPropertyExpression owl:Thing ')'`; `ObjectOneOf := 'ObjectOneOf' '(' Individual
{ Individual }')'`; `DataSomeValuesFrom := 'DataSomeValuesFrom' '(' DataPropertyExpression
{ DataPropertyExpression } DataRange ')'`. -/
def rlSub : ClassExpression → Bool
  | .class c => c != "owl:Thing"
  | .objectIntersectionOf cs => 2 ≤ cs.length && rlSubs cs
  | .objectUnionOf cs => 2 ≤ cs.length && rlSubs cs
  | .objectOneOf is => 1 ≤ is.length
  | .objectSomeValuesFrom p c => rlOPE p && (isThing c || rlSub c)
  | .objectHasValue p _ => rlOPE p
  | .dataSomeValuesFrom ps r => 1 ≤ ps.length && ps.all rlDPE && rlDataRange r
  | .dataHasValue p l => rlDPE p && rlLiteral l
  | _ => false
/-- List version of `rlSub`. -/
def rlSubs : List ClassExpression → Bool
  | [] => true
  | c :: cs => rlSub c && rlSubs cs
end

/-- `[ subClassExpression ]` or `owl:Thing` filler of `superObjectMaxCardinality`. -/
def rlMaxFiller : Option ClassExpression → Bool
  | none => true
  | some c => isThing c || rlSub c

mutual
/-- 4.2.3 / 6.3: `superClassExpression := Class other than owl:Thing |
superObjectIntersectionOf | superObjectComplementOf | superObjectAllValuesFrom | ObjectHasValue |
superObjectMaxCardinality | DataAllValuesFrom | DataHasValue | superDataMaxCardinality`, with
`superObjectComplementOf := 'ObjectComplementOf' '(' subClassExpression ')'`,
`superObjectAllValuesFrom := 'ObjectAllValuesFrom' '(' ObjectPropertyExpression
superClassExpression ')'`, `superObjectMaxCardinality := 'ObjectMaxCardinality' '(' zeroOrOne
ObjectPropertyExpression [ subClassExpression ] ')' | 'ObjectMaxCardinality' '(' zeroOrOne
ObjectPropertyExpression owl:Thing ')'`, `superDataMaxCardinality := 'DataMaxCardinality' '('
zeroOrOne DataPropertyExpression [ DataRange ] ')'`, `zeroOrOne := '0' | '1'`. -/
def rlSuper : ClassExpression → Bool
  | .class c => c != "owl:Thing"
  | .objectIntersectionOf cs => 2 ≤ cs.length && rlSupers cs
  | .objectComplementOf c => rlSub c
  | .objectAllValuesFrom p c => rlOPE p && rlSuper c
  | .objectHasValue p _ => rlOPE p
  | .objectMaxCardinality n p c => n ≤ 1 && rlOPE p && rlMaxFiller c
  | .dataAllValuesFrom ps r => 1 ≤ ps.length && ps.all rlDPE && rlDataRange r
  | .dataHasValue p l => rlDPE p && rlLiteral l
  | .dataMaxCardinality n p r => n ≤ 1 && rlDPE p && rlDataRangeO r
  | _ => false
/-- List version of `rlSuper`. -/
def rlSupers : List ClassExpression → Bool
  | [] => true
  | c :: cs => rlSuper c && rlSupers cs
end

mutual
/-- 4.2.3 / 6.3: `equivClassExpression := Class other than owl:Thing |
equivObjectIntersectionOf | ObjectHasValue | DataHasValue`, `equivObjectIntersectionOf :=
'ObjectIntersectionOf' '(' equivClassExpression equivClassExpression { equivClassExpression }
')'`. -/
def rlEquiv : ClassExpression → Bool
  | .class c => c != "owl:Thing"
  | .objectIntersectionOf cs => 2 ≤ cs.length && rlEquivs cs
  | .objectHasValue p _ => rlOPE p
  | .dataHasValue p l => rlDPE p && rlLiteral l
  | _ => false
/-- List version of `rlEquiv`. -/
def rlEquivs : List ClassExpression → Bool
  | [] => true
  | c :: cs => rlEquiv c && rlEquivs cs
end

/-- 5.8 declarations under 4.2.1. -/
def rlEntity : Entity → Bool
  | .datatype d => rlDatatype d
  | _ => true

/-- 4.2.5 / 6.3 axioms: `Axiom := Declaration | ClassAxiom | ObjectPropertyAxiom |
DataPropertyAxiom | DatatypeDefinition | HasKey | Assertion | AnnotationAxiom`;
`SubClassOf := ... subClassExpression superClassExpression`, `EquivalentClasses := ...
equivClassExpression equivClassExpression { equivClassExpression }`, `DisjointClasses := ...
subClassExpression subClassExpression { subClassExpression }`; all object property axioms except
ReflexiveObjectProperty, with domain and range restricted to superClassExpression;
`DataPropertyDomain := ... DataPropertyExpression superClassExpression`;
`HasKey := 'HasKey' '(' axiomAnnotations subClassExpression '(' { ObjectPropertyExpression } ')'
'(' { DataPropertyExpression } ')' ')'`; `ClassAssertion := 'ClassAssertion' '('
axiomAnnotations superClassExpression Individual ')'`; other assertions unchanged
(`Individual := NamedIndividual | AnonymousIndividual`). -/
def rlAxiom : Axiom → Bool
  | .declaration e => rlEntity e
  | .subClassOf a b => rlSub a && rlSuper b
  | .equivalentClasses cs => 2 ≤ cs.length && rlEquivs cs
  | .disjointClasses cs => 2 ≤ cs.length && rlSubs cs
  | .subObjectPropertyOf (.ope p) q => rlOPE p && rlOPE q
  | .subObjectPropertyOf (.chain ps) q => 2 ≤ ps.length && ps.all rlOPE && rlOPE q
  | .equivalentObjectProperties ps => 2 ≤ ps.length && ps.all rlOPE
  | .disjointObjectProperties ps => 2 ≤ ps.length && ps.all rlOPE
  | .inverseObjectProperties p q => rlOPE p && rlOPE q
  | .objectPropertyDomain p c => rlOPE p && rlSuper c
  | .objectPropertyRange p c => rlOPE p && rlSuper c
  | .functionalObjectProperty p => rlOPE p
  | .inverseFunctionalObjectProperty p => rlOPE p
  | .irreflexiveObjectProperty p => rlOPE p
  | .symmetricObjectProperty p => rlOPE p
  | .asymmetricObjectProperty p => rlOPE p
  | .transitiveObjectProperty p => rlOPE p
  | .subDataPropertyOf p q => rlDPE p && rlDPE q
  | .equivalentDataProperties ps => 2 ≤ ps.length && ps.all rlDPE
  | .disjointDataProperties ps => 2 ≤ ps.length && ps.all rlDPE
  | .dataPropertyDomain p c => rlDPE p && rlSuper c
  | .dataPropertyRange p r => rlDPE p && rlDataRange r
  | .functionalDataProperty p => rlDPE p
  | .datatypeDefinition d r => rlDatatype d && rlDataRange r
  | .hasKey c ops dps => rlSub c && ops.all rlOPE && dps.all rlDPE
  | .sameIndividual is => 2 ≤ is.length
  | .differentIndividuals is => 2 ≤ is.length
  | .classAssertion c _ => rlSuper c
  | .objectPropertyAssertion p _ _ => rlOPE p
  | .negativeObjectPropertyAssertion p _ _ => rlOPE p
  | .dataPropertyAssertion p _ v => rlDPE p && rlLiteral v
  | .negativeDataPropertyAssertion p _ v => rlDPE p && rlLiteral v
  | .annotationAssertion _ _ _ => true
  | .subAnnotationPropertyOf _ _ => true
  | .annotationPropertyDomain _ _ => true
  | .annotationPropertyRange _ _ => true
  | _ => false

/-- OWL 2 RL membership (4.2: "each OWL 2 RL ontology must satisfy the global restrictions on
axioms defined in Section 11 of the structural specification"). -/
def inRL (S11 : Ontology → Bool) (O : Ontology) : Bool :=
  S11 O && O.axioms.all rlAxiom

end Owl2Verify.SemWeb.Full.OwlProfilesFull
