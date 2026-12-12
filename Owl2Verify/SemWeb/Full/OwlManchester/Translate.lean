import Owl2Verify.SemWeb.Full.OwlManchester.Parser

/-!
# OWL 2 Manchester Syntax §4.1-§4.2: translation to OWL 2 functional-style syntax

§4.2 in three steps, each a Lean function:

1. "for each frame in the ontology, produce the appropriate declaration" (`frameDecls`);
2. "split up frames into single axioms in three stages" (`stage1`, `stage2`, `stage3`);
3. "perform the actual syntax transformation" (the transformation `T`, one function per
   nonterminal row of the table: `tIRI`, `tDatatype`, `tLiteral`, `tFacet`, `tDataRange`,
   `tDescription`, `tAnnotation`, `tFrame1`, `tMisc`, `translateDocument`), and
4. "Finally, put the declarations produced in the first step into the ontology."

Options (`TOpts`) select between the table as printed and the repairs discussed in the
Observations of the coverage file:
* `reading = .literal`: the rows exactly as printed: no declaration for `Datatype:` frames (the
  declaration table has no such row), `SubPropertyChain:` annotations are dropped (the row has
  no `T(annotations)`), and a `not` applied to a restriction has no row (so it fails);
* `reading = .intended`: a datatype frame gives `Declaration( Datatype( ... ) )`, chain
  annotations are kept, and `not restriction` becomes `ObjectComplementOf`;
* `facets = .table`: `<=, <, >=, >` map to `xsd:minInclusive, xsd:minExclusive,
  xsd:maxInclusive, xsd:maxExclusive` as the table prints; `facets = .comparison`: the reading
  in which `< v` means "less than v" (`xsd:maxExclusive`), as in Manchester-syntax tools.

The translation produces full IRIs (abbreviated IRIs are expanded with the prefix
declarations), i.e. it targets the structural objects of `Structural.lean`.
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-- How to map the comparison facets. -/
inductive FacetReading where
  | table | comparison
  deriving DecidableEq, Repr

/-- Translation options (see the module comment). -/
structure TOpts where
  reading : Reading
  facets : FacetReading
  deriving DecidableEq, Repr

/-- The table as printed. -/
def litOpts : TOpts := ⟨.literal, .table⟩
/-- The repaired reading. -/
def intOpts : TOpts := ⟨.intended, .comparison⟩

section T

variable (o : TOpts) (ps : List (Text × Text))

/-- §2.2 "The 'rdf:', 'rdfs:', 'owl:', and 'xsd:' prefixes are pre-defined ... Each other
prefix used in an ontology document must have exactly one prefix declaration in the ontology
document": may a prefix name (with its colon) be used?  Either it is one of the four fixed
prefixes, or it is declared exactly once. -/
def prefixUsable (p : Text) : Bool :=
  (lookupPrefix fixedPrefixes p).isSome || (ps.filter (·.1 == p)).length == 1

/-- Row `simpleIRI localPart ↦ :localPart` and "IRIs and their parts are the same": expansion
to a full IRI.  Fails when the prefix used is not usable (`prefixUsable`: undeclared, or —
completion pass — declared more than once), so the translation checks the §2.2 condition on
exactly the prefixes that are used. -/
def tIRI (i : MIRI) : Option IRI :=
  match i with
  | .full _ => i.expand ps
  | .abbr p _ => if prefixUsable ps (p ++ [58]) then i.expand ps else none
  | .simple _ => if prefixUsable ps [58] then i.expand ps else none

/-- Rows `Datatype integer ↦ xsd:integer`, `decimal ↦ xsd:decimal`, `float ↦ xsd:float`,
`string ↦ xsd:string`. -/
def tDatatype : MDatatype → Option IRI
  | .iri i => tIRI ps i
  | .integer => some (xsd (omn! "integer"))
  | .decimal => some (xsd (omn! "decimal"))
  | .float => some (xsd (omn! "float"))
  | .string => some (xsd (omn! "string"))

/-- Rows `integerLiteral integer ↦ "integer"^^xsd:integer`, `decimalLiteral decimal ↦
"decimal"^^xsd:decimal`, `floatingPointLiteral float ↦ "float"^^xsd:float`,
`stringLiteralNoLanguage string ↦ string`, `stringLiteralWithLanguage string@tag ↦ string@tag`;
typed literals are copied with their datatype translated. -/
def tLiteral : MLiteral → Option Literal
  | .typed l d => (tDatatype ps d).map (Literal.typed l ·)
  | .noLang l => some (.noLang l)
  | .lang l t => some (.lang l t)
  | .integer t => some (.typed t (xsd (omn! "integer")))
  | .decimal t => some (.typed t (xsd (omn! "decimal")))
  | .float t => some (.typed t (xsd (omn! "float")))

/-- Rows `facet length ↦ xsd:length`, ..., `langRange ↦ rdf:langRange`, and the four
comparison facets (as printed: `<= ↦ xsd:minInclusive`, `< ↦ xsd:minExclusive`,
`>= ↦ xsd:maxInclusive`, `> ↦ xsd:maxExclusive`). -/
def tFacet : Facet → IRI
  | .length => xsd (omn! "length")
  | .minLength => xsd (omn! "minLength")
  | .maxLength => xsd (omn! "maxLength")
  | .pattern => xsd (omn! "pattern")
  | .langRange => rdf (omn! "langRange")
  | .le => if o.facets == .table then xsd (omn! "minInclusive") else xsd (omn! "maxInclusive")
  | .lt => if o.facets == .table then xsd (omn! "minExclusive") else xsd (omn! "maxExclusive")
  | .ge => if o.facets == .table then xsd (omn! "maxInclusive") else xsd (omn! "minInclusive")
  | .gt => if o.facets == .table then xsd (omn! "maxExclusive") else xsd (omn! "minExclusive")

/-- `mapM` for `Option`, by structural recursion (reduces in the kernel). -/
def optMap {α β} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a, optMap f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- `T` of a list: one element is translated alone, several are wrapped by `wrap`. -/
def oneOrMany {α} (wrap : List α → α) : List α → α
  | [x] => x
  | xs => wrap xs

mutual
/-- The elements of a `dataRange` (its `dataConjunction`s), translated. -/
def tDataConjs : List (List (Bool × DataAtomic)) → Option (List DataRange)
  | [] => some []
  | c :: cs => match (tDataPrimaries c).map (oneOrMany DataRange.intersectionOf), tDataConjs cs with
    | some x, some xs => some (x :: xs)
    | _, _ => none
  termination_by structural l => l
/-- The elements of a `dataConjunction` (its `dataPrimary`s), translated: rows
`dataPrimary dataAtomic ↦ T(dataAtomic)` and `dataPrimary not dataAtomic ↦
DataComplementOf(T(dataAtomic))`. -/
def tDataPrimaries : List (Bool × DataAtomic) → Option (List DataRange)
  | [] => some []
  | (neg, a) :: ps =>
    match (tDataAtomic a).map (fun r => if neg then DataRange.complementOf r else r), tDataPrimaries ps with
    | some x, some xs => some (x :: xs)
    | _, _ => none
  termination_by structural l => l
/-- Rows `dataAtomic { literal list } ↦ DataOneOf(T(literal list))`, `dataAtomic (dataRange) ↦
T(dataRange)`, `datatypeRestriction Datatype[facet-value list] ↦ DatatypeRestriction(T(datatype)
T(facet-value list))`; a bare `Datatype` is translated by `tDatatype`. -/
def tDataAtomic : DataAtomic → Option DataRange
  | .datatype d => (tDatatype ps d).map .datatype
  | .oneOf ls => (optMap (tLiteral ps) ls).map .oneOf
  | .restriction d fs =>
    match tDatatype ps d, optMap (fun (fv : Facet × MLiteral) => (tLiteral ps fv.2).map (tFacet o fv.1, ·)) fs with
    | some dt, some fvs => some (.restriction dt fvs)
    | _, _ => none
  | .paren r => (tDataConjs r).map (oneOrMany DataRange.unionOf)
  termination_by structural a => a
end

/-- Rows `dataRange dataConjunction or ... ↦ DataUnionOf(T(dataConjunction) ...)` and
`dataRange dataConjunction ↦ T(dataConjunction)`. -/
def tDataRange (r : MDataRange) : Option DataRange :=
  (tDataConjs o ps r).map (oneOrMany DataRange.unionOf)

/-- Rows `dataConjunction dataPrimary and ... ↦ DataIntersectionOf(T(dataPrimary) ...)` and
`dataConjunction dataPrimary ↦ T(dataPrimary)`. -/
def tDataConj (c : DataConjunction) : Option DataRange :=
  (tDataPrimaries o ps c).map (oneOrMany DataRange.intersectionOf)

/-- Rows `dataPrimary dataAtomic ↦ T(dataAtomic)` and `dataPrimary not dataAtomic ↦
DataComplementOf(T(dataAtomic))`. -/
def tDataPrimary : DataPrimary → Option DataRange
  | (neg, a) => (tDataAtomic o ps a).map fun r => if neg then .complementOf r else r

/-- Row `inverseObjectProperty inverse objectPropertyExpression ↦
InverseObjectProperty(T(objectPropertyExpression))` (functional-style name: `ObjectInverseOf`). -/
def tOPE : MOPE → Option OPE
  | .iri p => (tIRI ps p).map .obj
  | .inv p => (tIRI ps p).map .inv

/-- `individual`: IRIs are expanded, node IDs copied. -/
def tIndividual : MIndividual → Option Individual
  | .iri i => (tIRI ps i).map .named
  | .node n => some (.anon n)

/-- Optional filler. -/
def tOptData : Option (Bool × DataAtomic) → Option (Option DataRange)
  | none => some none
  | some p => (tDataPrimary o ps p).map some

mutual
/-- Rows `primary atomic ↦ T(atomic)`, `primary not atomic ↦ ObjectComplementOf(T(atomic))`;
a restriction is translated by its own rows; `not restriction` has no row (literal reading:
failure; intended: `ObjectComplementOf`). -/
def tPrimary : Primary → Option ClassExpr
  | .restr neg r =>
    if neg then (if o.reading == .literal then none else (tRestriction r).map .complementOf)
    else tRestriction r
  | .atom neg a => (tAtomic a).map fun c => if neg then .complementOf c else c
  termination_by structural x => x
/-- The thirteen `restriction` rows. -/
def tRestriction : Restriction → Option ClassExpr
  | .objSome p f => match tOPE ps p, tPrimary f with
    | some p', some c => some (.objSome p' c) | _, _ => none
  | .objOnly p f => match tOPE ps p, tPrimary f with
    | some p', some c => some (.objAll p' c) | _, _ => none
  | .objValue p i => match tOPE ps p, tIndividual ps i with
    | some p', some i' => some (.objHasValue p' i') | _, _ => none
  | .objSelf p => (tOPE ps p).map .objHasSelf
  | .objMin p n f => match tOPE ps p, tOptPrimary f with
    | some p', some c => some (.objMin n p' c) | _, _ => none
  | .objMax p n f => match tOPE ps p, tOptPrimary f with
    | some p', some c => some (.objMax n p' c) | _, _ => none
  | .objExactly p n f => match tOPE ps p, tOptPrimary f with
    | some p', some c => some (.objExact n p' c) | _, _ => none
  | .dataSome p f => match tIRI ps p, tDataPrimary o ps f with
    | some p', some r => some (.dataSome [p'] r) | _, _ => none
  | .dataOnly p f => match tIRI ps p, tDataPrimary o ps f with
    | some p', some r => some (.dataAll [p'] r) | _, _ => none
  | .dataValue p l => match tIRI ps p, tLiteral ps l with
    | some p', some l' => some (.dataHasValue p' l') | _, _ => none
  | .dataMin p n f => match tIRI ps p, tOptData o ps f with
    | some p', some r => some (.dataMin n p' r) | _, _ => none
  | .dataMax p n f => match tIRI ps p, tOptData o ps f with
    | some p', some r => some (.dataMax n p' r) | _, _ => none
  | .dataExactly p n f => match tIRI ps p, tOptData o ps f with
    | some p', some r => some (.dataExact n p' r) | _, _ => none
  termination_by structural x => x
def tOptPrimary : Option Primary → Option (Option ClassExpr)
  | none => some none
  | some p => (tPrimary p).map some
  termination_by structural x => x
/-- Rows `atomic {individual list} ↦ ObjectOneOf(T(individual list))`, `atomic (description) ↦
T(description)`; a class IRI is copied (expanded). -/
def tAtomic : Atomic → Option ClassExpr
  | .cls c => (tIRI ps c).map .cls
  | .oneOf is => (optMap (tIndividual ps) is).map .oneOf
  | .paren d => (tConjunctions d).map (oneOrMany ClassExpr.unionOf)
  termination_by structural x => x
/-- Rows `conjunction classIRI that primary ... ↦ ObjectIntersectionOf(classIRI T(primary) ...)`,
`conjunction primary and ... ↦ ObjectIntersectionOf(T(primary) ...)`, `conjunction primary ↦
T(primary)`. -/
def tConjunction : Conjunction → Option ClassExpr
  | .that c rs => match tIRI ps c, tNegRestrictions rs with
    | some c', some xs => some (.intersectionOf (.cls c' :: xs))
    | _, _ => none
  | .and ps' => (tPrimaries ps').map (oneOrMany ClassExpr.intersectionOf)
  termination_by structural x => x
/-- `[ 'not' ] restriction` items of the `that` form (a negated one is treated like the
primary `not restriction`). -/
def tNegRestrictions : List (Bool × Restriction) → Option (List ClassExpr)
  | [] => some []
  | (neg, r) :: rs =>
    let x : Option ClassExpr :=
      if neg then (if o.reading == .literal then none else (tRestriction r).map .complementOf)
      else tRestriction r
    match x, tNegRestrictions rs with
    | some x, some xs => some (x :: xs)
    | _, _ => none
  termination_by structural x => x
def tPrimaries : List Primary → Option (List ClassExpr)
  | [] => some []
  | p :: ps' => match tPrimary p, tPrimaries ps' with
    | some x, some xs => some (x :: xs)
    | _, _ => none
  termination_by structural x => x
def tConjunctions : List Conjunction → Option (List ClassExpr)
  | [] => some []
  | c :: cs => match tConjunction c, tConjunctions cs with
    | some x, some xs => some (x :: xs)
    | _, _ => none
  termination_by structural x => x
end

/-- Rows `description conjunction or ... ↦ ObjectUnionOf(T(conjunction) ...)` and
`description conjunction ↦ T(conjunction)`. -/
def tDescription (d : Description) : Option ClassExpr :=
  (tConjunctions o ps d).map (oneOrMany ClassExpr.unionOf)

/-- `annotationTarget`: node IDs and IRIs copied, literals translated. -/
def tTarget : MAnnTarget → Option AnnValue
  | .node n => some (.anon n)
  | .iri i => (tIRI ps i).map .iri
  | .lit l => (tLiteral ps l).map .lit

mutual
/-- Row `annotation annotations annotationPropertyIRI target ↦ Annotation(T(annotations)
annotationPropertyIRI T(target))`. -/
def tAnnotation : MAnnotation → Option Annotation
  | .mk anns p t => match tAnnotations anns, tIRI ps p, tTarget ps t with
    | some as, some p', some t' => some (.mk as p' t')
    | _, _, _ => none
/-- Row `annotations Annotations: annotation ... ↦ Annotation(T(annotation) ...` (printed with an
unbalanced parenthesis): the list of translated annotations; the empty row gives nothing. -/
def tAnnotations : List MAnnotation → Option (List Annotation)
  | [] => some []
  | a :: as => match tAnnotation a, tAnnotations as with
    | some x, some xs => some (x :: xs)
    | _, _ => none
end

end T

/-! ## §4.2 first step: declarations -/

/-- The declaration table of §4.2: `Class: IRI ... ↦ Declaration( Class(IRI) )`, likewise for
`ObjectProperty:`, `DataProperty:`, `AnnotationProperty:`, `Individual: IRI ... ↦
Declaration( NamedIndividual(IRI) )`, and nothing for `Individual: nodeID ...`.  The table has
no row for `Datatype:` frames; the intended reading adds `Declaration( Datatype(...) )`. -/
def frameDecls (o : TOpts) (ps : List (Text × Text)) : Frame → Option (List Axiom)
  | .class c _ => (tIRI ps c).map fun i => [⟨[], .declaration ⟨.class, i⟩⟩]
  | .objectProperty p _ => (tIRI ps p).map fun i => [⟨[], .declaration ⟨.objectProperty, i⟩⟩]
  | .dataProperty p _ => (tIRI ps p).map fun i => [⟨[], .declaration ⟨.dataProperty, i⟩⟩]
  | .annotationProperty p _ =>
    (tIRI ps p).map fun i => [⟨[], .declaration ⟨.annotationProperty, i⟩⟩]
  | .individual (.iri i) _ =>
    (tIRI ps i).map fun i => [⟨[], .declaration ⟨.namedIndividual, i⟩⟩]
  | .individual (.node _) _ => some []
  | .datatype d _ =>
    if o.reading == .intended then
      (tDatatype ps d).map fun i => [⟨[], .declaration ⟨.datatype, i⟩⟩]
    else some []
  | _ => some []

/-! ## §4.2 second step: splitting frames in three stages -/

/-- Stage 1: "transforming `F: IRI p1 p2 ...` into `F: IRI p1 F: IRI p2 ...`". -/
def stage1 (f : Frame) : List Frame :=
  match f with
  | .datatype _ [] | .datatype _ [_] | .class _ [] | .class _ [_] | .objectProperty _ []
  | .objectProperty _ [_] | .dataProperty _ [] | .dataProperty _ [_] | .annotationProperty _ []
  | .annotationProperty _ [_] | .individual _ [] | .individual _ [_] => [f]
  | .datatype d ss => ss.map fun s => .datatype d [s]
  | .class c ss => ss.map fun s => .class c [s]
  | .objectProperty p ss => ss.map fun s => .objectProperty p [s]
  | .dataProperty p ss => ss.map fun s => .dataProperty p [s]
  | .annotationProperty p ss => ss.map fun s => .annotationProperty p [s]
  | .individual i ss => ss.map fun s => .individual i [s]
  | _ => [f]

/-- Split an annotated list into one-element lists. -/
def splitAL {α} (l : AnnList α) : List (AnnList α) := l.map fun e => [e]

def DatatypeSection.split : DatatypeSection → List DatatypeSection
  | .annotations l => (splitAL l).map .annotations
  | s => [s]
def ClassSection.split : ClassSection → List ClassSection
  | .annotations l => (splitAL l).map .annotations
  | .subClassOf l => (splitAL l).map .subClassOf
  | .equivalentTo l => (splitAL l).map .equivalentTo
  | .disjointWith l => (splitAL l).map .disjointWith
  | s => [s]
def ObjectPropertySection.split : ObjectPropertySection → List ObjectPropertySection
  | .annotations l => (splitAL l).map .annotations
  | .domain l => (splitAL l).map .domain
  | .range l => (splitAL l).map .range
  | .characteristics l => (splitAL l).map .characteristics
  | .subPropertyOf l => (splitAL l).map .subPropertyOf
  | .equivalentTo l => (splitAL l).map .equivalentTo
  | .disjointWith l => (splitAL l).map .disjointWith
  | .inverseOf l => (splitAL l).map .inverseOf
  | s => [s]
def DataPropertySection.split : DataPropertySection → List DataPropertySection
  | .annotations l => (splitAL l).map .annotations
  | .domain l => (splitAL l).map .domain
  | .range l => (splitAL l).map .range
  | .subPropertyOf l => (splitAL l).map .subPropertyOf
  | .equivalentTo l => (splitAL l).map .equivalentTo
  | .disjointWith l => (splitAL l).map .disjointWith
  | s => [s]
def AnnotationPropertySection.split : AnnotationPropertySection → List AnnotationPropertySection
  | .annotations l => (splitAL l).map .annotations
  | .domain l => (splitAL l).map .domain
  | .range l => (splitAL l).map .range
  | .subPropertyOf l => (splitAL l).map .subPropertyOf
def IndividualSection.split : IndividualSection → List IndividualSection
  | .annotations l => (splitAL l).map .annotations
  | .types l => (splitAL l).map .types
  | .facts l => (splitAL l).map .facts
  | .sameAs l => (splitAL l).map .sameAs
  | .differentFrom l => (splitAL l).map .differentFrom

/-- Stage 2: "transforming `F: IRI P: s1 s2 ...` into `F: IRI P: s1 F: IRI P: s2 ...`" (only
the annotated lists have pieces; `DisjointUnionOf:`, `HasKey:`, `SubPropertyChain:` and data
`Characteristics:` are single pieces). -/
def stage2 (f : Frame) : List Frame :=
  match f with
  | .datatype _ [] | .class _ [] | .objectProperty _ [] | .dataProperty _ []
  | .annotationProperty _ [] | .individual _ [] => [f]
  | .datatype d ss => (ss.flatMap DatatypeSection.split).map fun s => .datatype d [s]
  | .class c ss => (ss.flatMap ClassSection.split).map fun s => .class c [s]
  | .objectProperty p ss => (ss.flatMap ObjectPropertySection.split).map fun s => .objectProperty p [s]
  | .dataProperty p ss => (ss.flatMap DataPropertySection.split).map fun s => .dataProperty p [s]
  | .annotationProperty p ss =>
    (ss.flatMap AnnotationPropertySection.split).map fun s => .annotationProperty p [s]
  | .individual i ss => (ss.flatMap IndividualSection.split).map fun s => .individual i [s]
  | _ => [f]

/-- Has the frame no pieces (a frame "containing only an IRI")? -/
def Frame.onlyIRI : Frame → Bool
  | .datatype _ [] | .class _ [] | .objectProperty _ [] | .dataProperty _ []
  | .annotationProperty _ [] | .individual _ [] => true
  | _ => false

/-- Stage 3: "just removes any frame containing only an IRI". -/
def stage3 (fs : List Frame) : List Frame := fs.filter fun f => !f.onlyIRI

/-- The three stages. -/
def splitFrames (fs : List Frame) : List Frame :=
  stage3 ((fs.flatMap stage1).flatMap stage2)

/-! ## §4.2 third step: the frame rows of the table -/

section FrameRows

variable (o : TOpts) (ps : List (Text × Text))

/-- `AnnotationAssertion(T(annotations) annotationPropertyIRI subject T(target))` for an element
of an `Annotations:` piece. -/
def tAnnAssertion (s : AnnSubject) : MAnnotations × MAnnotation → Option Axiom
  | (anns, .mk _ p t) => match tAnnotations ps anns, tIRI ps p, tTarget ps t with
    | some as, some p', some t' => some ⟨as, .annotationAssertion p' s t'⟩
    | _, _, _ => none

/-- Annotations and a value, combined into an axiom. -/
def withAnns {α} (anns : MAnnotations) (x : Option α) (mk : α → AxiomBody) : Option Axiom :=
  match tAnnotations ps anns, x with
  | some as, some a => some ⟨as, mk a⟩
  | _, _ => none

/-- The frame rows of the table, for a frame that has been split (one piece with one element).
Other frames give `none`. -/
def tFrame1 : Frame → Option Axiom
  | .datatype d [.annotations [e]] =>
    (tDatatype ps d).bind fun d' => tAnnAssertion ps (.iri d') e
  | .datatype d [.equivalentTo anns r] =>
    (tDatatype ps d).bind fun d' => withAnns ps anns (tDataRange o ps r) (.datatypeDefinition d')
  | .class c [s] =>
    (tIRI ps c).bind fun c' =>
    match s with
    | .annotations [e] => tAnnAssertion ps (.iri c') e
    | .subClassOf [(anns, d)] => withAnns ps anns (tDescription o ps d) (.subClassOf (.cls c'))
    | .equivalentTo [(anns, d)] =>
      withAnns ps anns (tDescription o ps d) fun x => .equivalentClasses [.cls c', x]
    | .disjointWith [(anns, d)] =>
      withAnns ps anns (tDescription o ps d) fun x => .disjointClasses [.cls c', x]
    | .disjointUnionOf anns ds =>
      withAnns ps anns (optMap (tDescription o ps) ds) (.disjointUnion c')
    | .hasKey anns kps =>
      -- "Sort the properties into object and data properties."
      let ops := kps.filterMap fun k => match k with | .obj p => some p | .data _ => none
      let dps := kps.filterMap fun k => match k with | .data p => some p | .obj _ => none
      match optMap (tOPE ps) ops, optMap (tIRI ps) dps with
      | some ops', some dps' => withAnns ps anns (some ()) fun _ => .hasKey (.cls c') ops' dps'
      | _, _ => none
    | _ => none
  | .objectProperty p [s] =>
    (tIRI ps p).bind fun p' =>
    let P := OPE.obj p'
    match s with
    | .annotations [e] => tAnnAssertion ps (.iri p') e
    | .domain [(anns, d)] => withAnns ps anns (tDescription o ps d) (.objectPropertyDomain P)
    | .range [(anns, d)] => withAnns ps anns (tDescription o ps d) (.objectPropertyRange P)
    | .characteristics [(anns, ch)] => withAnns ps anns (some ()) fun _ =>
      match ch with
      | .functional => .functionalObjectProperty P
      | .inverseFunctional => .inverseFunctionalObjectProperty P
      | .reflexive => .reflexiveObjectProperty P
      | .irreflexive => .irreflexiveObjectProperty P
      | .symmetric => .symmetricObjectProperty P
      | .asymmetric => .asymmetricObjectProperty P
      | .transitive => .transitiveObjectProperty P
    | .subPropertyOf [(anns, q)] => withAnns ps anns (tOPE ps q) fun q' => .subObjectPropertyOf (.ope P) q'
    | .equivalentTo [(anns, q)] => withAnns ps anns (tOPE ps q) fun q' => .equivalentObjectProperties [P, q']
    | .disjointWith [(anns, q)] => withAnns ps anns (tOPE ps q) fun q' => .disjointObjectProperties [P, q']
    | .inverseOf [(anns, q)] => withAnns ps anns (tOPE ps q) fun q' => .inverseObjectProperties P q'
    | .subPropertyChain anns qs =>
      -- the row prints no `T(annotations)`: dropped in the literal reading
      let anns' := if o.reading == .literal then [] else anns
      withAnns ps anns' (optMap (tOPE ps) qs) fun qs' => .subObjectPropertyOf (.chain qs') P
    | _ => none
  | .dataProperty p [s] =>
    (tIRI ps p).bind fun p' =>
    match s with
    | .annotations [e] => tAnnAssertion ps (.iri p') e
    | .domain [(anns, d)] => withAnns ps anns (tDescription o ps d) (.dataPropertyDomain p')
    | .range [(anns, r)] => withAnns ps anns (tDataRange o ps r) (.dataPropertyRange p')
    | .characteristics anns => withAnns ps anns (some ()) fun _ => .functionalDataProperty p'
    | .subPropertyOf [(anns, q)] => withAnns ps anns (tIRI ps q) (.subDataPropertyOf p')
    | .equivalentTo [(anns, q)] => withAnns ps anns (tIRI ps q) fun q' => .equivalentDataProperties [p', q']
    | .disjointWith [(anns, q)] => withAnns ps anns (tIRI ps q) fun q' => .disjointDataProperties [p', q']
    | _ => none
  | .annotationProperty p [s] =>
    (tIRI ps p).bind fun p' =>
    match s with
    | .annotations [e] => tAnnAssertion ps (.iri p') e
    | .domain [(anns, d)] => withAnns ps anns (tIRI ps d) (.annotationPropertyDomain p')
    | .range [(anns, d)] => withAnns ps anns (tIRI ps d) (.annotationPropertyRange p')
    | .subPropertyOf [(anns, q)] => withAnns ps anns (tIRI ps q) (.subAnnotationPropertyOf p')
    | _ => none
  | .individual i [s] =>
    (tIndividual ps i).bind fun i' =>
    let subj : AnnSubject := match i' with
      | .named n => .iri n
      | .anon n => .anon n
    match s with
    | .annotations [e] => tAnnAssertion ps subj e
    | .types [(anns, d)] => withAnns ps anns (tDescription o ps d) fun c => .classAssertion c i'
    | .facts [(anns, .obj neg q j)] =>
      withAnns ps anns (match tIRI ps q, tIndividual ps j with
        | some q', some j' => some (q', j') | _, _ => none) fun (q', j') =>
        if neg then .negativeObjectPropertyAssertion (.obj q') i' j'
        else .objectPropertyAssertion (.obj q') i' j'
    | .facts [(anns, .data neg q l)] =>
      withAnns ps anns (match tIRI ps q, tLiteral ps l with
        | some q', some l' => some (q', l') | _, _ => none) fun (q', l') =>
        if neg then .negativeDataPropertyAssertion q' i' l'
        else .dataPropertyAssertion q' i' l'
    | .sameAs [(anns, j)] => withAnns ps anns (tIndividual ps j) fun j' => .sameIndividual [i', j']
    | .differentFrom [(anns, j)] =>
      withAnns ps anns (tIndividual ps j) fun j' => .differentIndividuals [i', j']
    | _ => none
  | .misc m =>
    match m with
    | .equivalentClasses anns ds => withAnns ps anns (optMap (tDescription o ps) ds) .equivalentClasses
    | .disjointClasses anns ds => withAnns ps anns (optMap (tDescription o ps) ds) .disjointClasses
    | .equivalentObjectProperties anns qs =>
      withAnns ps anns (optMap (tOPE ps) qs) .equivalentObjectProperties
    | .disjointObjectProperties anns qs =>
      withAnns ps anns (optMap (tOPE ps) qs) .disjointObjectProperties
    | .equivalentDataProperties anns qs =>
      withAnns ps anns (optMap (tIRI ps) qs) .equivalentDataProperties
    | .disjointDataProperties anns qs => withAnns ps anns (optMap (tIRI ps) qs) .disjointDataProperties
    | .sameIndividual anns is => withAnns ps anns (optMap (tIndividual ps) is) .sameIndividual
    | .differentIndividuals anns is =>
      withAnns ps anns (optMap (tIndividual ps) is) .differentIndividuals
  | _ => none

end FrameRows

/-! ## The whole document -/

/-- Ontology annotations: each `Annotations:` block is an annotated list of annotations. -/
def tOntologyAnns (ps : List (Text × Text)) (blocks : List (AnnList MAnnotation)) :
    Option (List Annotation) :=
  optMap (fun (e : MAnnotations × MAnnotation) => match e with
    | (anns, .mk _ p t) => tAnnotation ps (.mk anns p t)) (blocks.flatMap id)

/-- Rows `ontology Ontology: IRI IRI imports annotations frames ↦ Ontology(IRI IRI T(imports)
T(annotations) T(frames))` (and the two shorter forms), `import Import: IRI ↦ Import(IRI)`,
`prefixDeclaration Prefix: prefix fullIRI ↦ Prefix(prefix = fullIRI)`, `ontologyDocument
prefixDeclarations ontology ↦ T(prefixDeclarations) T(ontology)`; then "put the declarations
produced in the first step into the ontology". -/
def translateDocument (o : TOpts) (d : MDocument) : Option Ontology :=
  let ps := d.prefixes
  let on := d.ontology
  let decls := optMap (frameDecls o ps) on.frames
  let optIRI (x : Option MIRI) : Option (Option IRI) := match x with
    | none => some none
    | some i => (tIRI ps i).map some
  match decls, optIRI on.iri, optIRI on.version, optMap (tIRI ps) on.imports,
        tOntologyAnns ps on.annotations, optMap (tFrame1 o ps) (splitFrames on.frames) with
  | some ds, some oi, some vi, some imps, some anns, some axs =>
    some ⟨ps, oi, vi, imps, anns, ds.flatten ++ axs⟩
  | _, _, _, _, _, _ => none

/-- Parse and translate a Manchester document (parser reading taken from the options). -/
def manchesterToFSS (o : TOpts) (P : LexParams) (imports : Sig) (t : Text) : Option Ontology :=
  (parseDocument o.reading P imports t).bind (translateDocument o)

/-! ## §2.2 prefix conditions and §2.6 global concerns -/

/-- No duplicates (by `==`). -/
def nodupB : List Text → Bool
  | [] => true
  | x :: xs => !xs.elem x && nodupB xs

/-- §2.2 "The 'rdf:', 'rdfs:', 'owl:', and 'xsd:' prefixes are pre-defined ... and cannot be
changed.  Each other prefix used in an ontology document must have exactly one prefix
declaration in the ontology document."  Checked here: no prefix is declared twice, and a
declaration of a fixed prefix gives it its fixed IRI.  (That every *used* prefix is declared is
checked by the translation, which fails on an undeclared prefix.) -/
def prefixDeclsOK (pre : List (Text × Text)) : Bool :=
  nodupB (pre.map (·.1)) &&
  pre.all fun (p, i) => match lookupPrefix fixedPrefixes p with
    | some j => i == j
    | none => true

/-- §2.2 "... are pre-defined as follows and cannot be changed": a declaration of a fixed
prefix gives it its fixed IRI (review NOWLS-20: re-declaring it with the same IRI does not
change it).  Completion pass: this, together with `prefixUsable` inside the translation, is the
exact condition of §2.2; `prefixDeclsOK` is stricter (it also rejects an unused prefix declared
twice, which the text does not forbid). -/
def fixedPrefixesKept (pre : List (Text × Text)) : Bool :=
  pre.all fun (p, i) => match lookupPrefix fixedPrefixes p with
    | some j => i == j
    | none => true

section Typing

/-- Entities used in a data range: datatypes. -/
def DataRange.ents : DataRange → List Entity
  | .datatype d => [⟨.datatype, d⟩]
  | .intersectionOf rs | .unionOf rs => entsDRs rs
  | .complementOf r => r.ents
  | .oneOf _ => []
  | .restriction d _ => [⟨.datatype, d⟩]
where entsDRs : List DataRange → List Entity
  | [] => []
  | r :: rs => r.ents ++ entsDRs rs

/-- Entities of an object property expression. -/
def OPE.ents : OPE → List Entity
  | .obj p | .inv p => [⟨.objectProperty, p⟩]

/-- Entities of an individual (named individuals only). -/
def Individual.ents : Individual → List Entity
  | .named i => [⟨.namedIndividual, i⟩]
  | .anon _ => []

/-- Optional data range entities. -/
def optDREnts : Option DataRange → List Entity
  | none => []
  | some r => r.ents

/-- Entities used in a class expression. -/
def ClassExpr.ents : ClassExpr → List Entity
  | .cls c => [⟨.class, c⟩]
  | .intersectionOf cs | .unionOf cs => entsCEs cs
  | .complementOf c => c.ents
  | .oneOf is => is.flatMap Individual.ents
  | .objSome p c | .objAll p c => p.ents ++ c.ents
  | .objHasValue p i => p.ents ++ i.ents
  | .objHasSelf p => p.ents
  | .objMin _ p c | .objMax _ p c | .objExact _ p c => p.ents ++ (match c with
    | none => [] | some c => c.ents)
  | .dataSome qs r | .dataAll qs r => qs.map (⟨.dataProperty, ·⟩) ++ r.ents
  | .dataHasValue q _ => [⟨.dataProperty, q⟩]
  | .dataMin _ q r | .dataMax _ q r | .dataExact _ q r => ⟨.dataProperty, q⟩ :: optDREnts r
where entsCEs : List ClassExpr → List Entity
  | [] => []
  | c :: cs => c.ents ++ entsCEs cs

/-- Annotation properties used in annotations. -/
def Annotation.ents : Annotation → List Entity
  | .mk anns p _ => ⟨.annotationProperty, p⟩ :: entsAs anns
where entsAs : List Annotation → List Entity
  | [] => []
  | a :: as => a.ents ++ entsAs as

/-- Entities used by an axiom (excluding what a declaration declares). -/
def Axiom.ents (a : Axiom) : List Entity :=
  Annotation.ents.entsAs a.anns ++
  match a.body with
  | .declaration _ => []
  | .subClassOf x y => x.ents ++ y.ents
  | .equivalentClasses cs | .disjointClasses cs => cs.flatMap ClassExpr.ents
  | .disjointUnion c cs => ⟨.class, c⟩ :: cs.flatMap ClassExpr.ents
  | .subObjectPropertyOf (.ope e) p => e.ents ++ p.ents
  | .subObjectPropertyOf (.chain es) p => es.flatMap OPE.ents ++ p.ents
  | .equivalentObjectProperties qs | .disjointObjectProperties qs => qs.flatMap OPE.ents
  | .inverseObjectProperties p q => p.ents ++ q.ents
  | .objectPropertyDomain p c | .objectPropertyRange p c => p.ents ++ c.ents
  | .functionalObjectProperty p | .inverseFunctionalObjectProperty p | .reflexiveObjectProperty p
  | .irreflexiveObjectProperty p | .symmetricObjectProperty p | .asymmetricObjectProperty p
  | .transitiveObjectProperty p => p.ents
  | .subDataPropertyOf p q => [⟨.dataProperty, p⟩, ⟨.dataProperty, q⟩]
  | .equivalentDataProperties qs | .disjointDataProperties qs => qs.map (⟨.dataProperty, ·⟩)
  | .dataPropertyDomain p c => ⟨.dataProperty, p⟩ :: c.ents
  | .dataPropertyRange p r => ⟨.dataProperty, p⟩ :: r.ents
  | .functionalDataProperty p => [⟨.dataProperty, p⟩]
  | .datatypeDefinition d r => ⟨.datatype, d⟩ :: r.ents
  | .hasKey c ops dps => c.ents ++ ops.flatMap OPE.ents ++ dps.map (⟨.dataProperty, ·⟩)
  | .sameIndividual is | .differentIndividuals is => is.flatMap Individual.ents
  | .classAssertion c i => c.ents ++ i.ents
  | .objectPropertyAssertion p x y | .negativeObjectPropertyAssertion p x y =>
    p.ents ++ x.ents ++ y.ents
  | .dataPropertyAssertion p x _ | .negativeDataPropertyAssertion p x _ =>
    ⟨.dataProperty, p⟩ :: x.ents
  | .annotationAssertion p _ _ => [⟨.annotationProperty, p⟩]
  | .subAnnotationPropertyOf p q => [⟨.annotationProperty, p⟩, ⟨.annotationProperty, q⟩]
  | .annotationPropertyDomain p _ | .annotationPropertyRange p _ => [⟨.annotationProperty, p⟩]

/-- The declarations of a signature (built-in or imported), as entities. -/
def Sig.entities (s : Sig) : List Entity :=
  s.classes.map (⟨.class, ·⟩) ++ s.datatypes.map (⟨.datatype, ·⟩) ++
  s.objProps.map (⟨.objectProperty, ·⟩) ++ s.dataProps.map (⟨.dataProperty, ·⟩) ++
  s.annProps.map (⟨.annotationProperty, ·⟩) ++ s.individuals.map (⟨.namedIndividual, ·⟩)

/-- Declared entities of an axiom list plus built-in and imported ones (Structural
Specification §5.8.1: "declared ... in Ax or in the set of built-in declarations listed in
Table 5"). -/
def declared (imports : Sig) (axs : List Axiom) : List Entity :=
  axs.filterMap (fun a => match a.body with | .declaration e => some e | _ => none) ++
  (builtinSig.union imports).entities

/-- §2.6 "the typing constraints for OWL 2 DL ontologies ... using the appropriate frame instead
of declarations", i.e. Structural Specification §5.8.1 applied to the translated axioms (whose
declarations come from the frames): every object, data and annotation property, class and
datatype used is declared with that type, no IRI is declared as two kinds of property, and no
IRI is declared both a class and a datatype.  (Individuals need no declaration.) -/
def typingOK (imports : Sig) (axs : List Axiom) : Bool :=
  let dec := declared imports axs
  let has (k : EntityKind) (i : IRI) := dec.elem ⟨k, i⟩
  (axs.flatMap Axiom.ents).all (fun e => e.kind == .namedIndividual || dec.elem e) &&
  dec.all fun e =>
    match e.kind with
    | .objectProperty => !has .dataProperty e.iri && !has .annotationProperty e.iri
    | .dataProperty => !has .annotationProperty e.iri
    | .class => !has .datatype e.iri
    | _ => true

end Typing

/-- The remaining global restrictions of OWL 2 DL (Structural Specification §11: simple roles,
property hierarchy, datatypes, anonymous individuals) are delegated by §2.6 to the Structural
Specification; they are a parameter here. -/
structure GlobalConditions where
  /-- The §11 restrictions on an axiom closure. -/
  restrictions : List Axiom → Prop

/-- §2.6, combined: prefix conditions, typing constraints (from frames) and the delegated
global restrictions, for the translated document. -/
def globalOK (G : GlobalConditions) (imports : Sig) (d : MDocument) (O : Ontology) : Prop :=
  fixedPrefixesKept d.prefixes = true ∧ typingOK imports O.axioms = true ∧ G.restrictions O.axioms

/-! ## The comparison facets on integers (for Observation 4)

XML Schema's meaning of the four bound facets, on integer values: a value `v` satisfies
`xsd:minInclusive b` iff `b ≤ v`, `xsd:minExclusive b` iff `b < v`, `xsd:maxInclusive b` iff
`v ≤ b`, `xsd:maxExclusive b` iff `v < b`.  Used only to show what the printed facet table
means for `integer[< 0]`. -/
def boundFacetHolds (f : IRI) (b v : Int) : Bool :=
  if f == xsd (omn! "minInclusive") then decide (b ≤ v)
  else if f == xsd (omn! "minExclusive") then decide (b < v)
  else if f == xsd (omn! "maxInclusive") then decide (v ≤ b)
  else if f == xsd (omn! "maxExclusive") then decide (v < b)
  else false

end Owl2Verify.SemWeb.Full.OwlManchester
