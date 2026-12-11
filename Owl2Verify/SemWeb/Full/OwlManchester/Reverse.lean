import Owl2Verify.SemWeb.Full.OwlManchester.Translate

/-!
# OWL 2 Manchester Syntax §4.3: mapping from OWL 2 functional-style syntax, and a printer

§4.3 "The mapping from the Functional-Style Syntax back to the Manchester Syntax essentially
just runs the above translation in reverse":

* fresh names for axioms whose frame subject is not a name ("take a fresh name and turn the
  axiom into two axioms, one that makes the new name equivalent to the first piece of the axiom
  and the other the axiom with the sub-construct replaced by the new name");
* step 1: "creates a trivial frame containing only an IRI for each named class, property, and
  individual" (`trivialFrames`, from the declarations);
* step 2: the table of §4.2 read right to left (`revAxiom`), with "entity annotations ...
  uniformly [made] annotations in individual frames";
* step 3: "collapse frames for the same entity into one frame" (`collapse`, optional).

The fresh names are a parameter (`fresh : Nat → IRI`), with the assumption, not checked here,
that they do not occur in the ontology.  IRIs are written as full IRIs.

Axioms the reverse mapping has no row for (it returns `none`) are the structural axioms that
cannot be written in the Manchester syntax (see `inexpressible` below and the coverage file).

The printer `MDocument.print` writes Manchester text, so that round trips can go through the
concrete syntax (text → tokens → abstract syntax → structural axioms).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

section Reverse

variable (fr : FacetReading)

/-- Full IRI as a Manchester IRI. -/
def rIRI (i : IRI) : MIRI := .full i

/-- Literals: `"lex"^^DT` stays a typed literal (with the datatype written as a full IRI). -/
def rLiteral : Literal → MLiteral
  | .typed l d => .typed l (.iri (rIRI d))
  | .noLang l => .noLang l
  | .lang l t => .lang l t

def rIndividual : Individual → MIndividual
  | .named i => .iri (rIRI i)
  | .anon n => .node n

def rOPE : OPE → MOPE
  | .obj p => .iri (rIRI p)
  | .inv p => .inv (rIRI p)

/-- The facet table read right to left (fails on a facet IRI the Manchester syntax has no
keyword for). -/
def rFacet (f : IRI) : Option Facet :=
  let cands : List Facet := [.length, .minLength, .maxLength, .pattern, .langRange, .le, .lt, .ge, .gt]
  cands.find? fun c => tFacet ⟨.intended, fr⟩ c == f

mutual
/-- A data range as a `dataAtomic` (compound ranges in parentheses). -/
def rDAtom : DataRange → Option DataAtomic
  | .datatype d => some (.datatype (.iri (rIRI d)))
  | .oneOf ls => some (.oneOf (ls.map rLiteral))
  | .restriction d fs =>
    (optMap (fun (fv : IRI × Literal) => (rFacet fr fv.1).map (·, rLiteral fv.2)) fs).map
      (.restriction (.iri (rIRI d)))
  | .unionOf rs => (rDConjs rs).map .paren
  | .intersectionOf rs => (rDPrims rs).map fun ps => .paren [ps]
  | .complementOf r => (rDAtom r).map fun a => .paren [[(true, a)]]
/-- Elements of a union, as data conjunctions (a parenthesised conjunction is unwrapped). -/
def rDConjs : List DataRange → Option (List DataConjunction)
  | [] => some []
  | r :: rs =>
    match rDAtom r, rDConjs rs with
    | some (.paren [c]), some xs => some (c :: xs)
    | some a, some xs => some ([(false, a)] :: xs)
    | _, _ => none
/-- Elements of an intersection, as data primaries (a parenthesised complement is unwrapped). -/
def rDPrims : List DataRange → Option (List DataPrimary)
  | [] => some []
  | r :: rs =>
    match rDAtom r, rDPrims rs with
    | some (.paren [[(true, a)]]), some xs => some ((true, a) :: xs)
    | some a, some xs => some ((false, a) :: xs)
    | _, _ => none
end

/-- A data range as a `dataPrimary`. -/
def rDPrimary (r : DataRange) : Option DataPrimary :=
  match r with
  | .complementOf q => (rDAtom fr q).map (true, ·)
  | _ => (rDAtom fr r).map (false, ·)

/-- A data range as a `dataRange`. -/
def rDataRange (r : DataRange) : Option MDataRange :=
  match r with
  | .unionOf rs => rDConjs fr rs
  | .intersectionOf rs => (rDPrims fr rs).map fun ps => [ps]
  | _ => (rDPrimary fr r).map fun p => [[p]]

/-- Optional data filler. -/
def rOptDP : Option DataRange → Option (Option DataPrimary)
  | none => some none
  | some r => (rDPrimary fr r).map some

mutual
/-- A class expression as a `primary` (rows of §4.2 for `restriction`, `atomic`, `primary` read
right to left; compound expressions in parentheses).  Data restrictions on more than one data
property have no Manchester form. -/
def rPrim : ClassExpr → Option Primary
  | .cls c => some (.atom false (.cls (rIRI c)))
  | .oneOf is => some (.atom false (.oneOf (is.map rIndividual)))
  | .unionOf cs => (rConjs cs).map fun d => .atom false (.paren d)
  | .intersectionOf cs => (rPrims cs).map fun ps => .atom false (.paren [.and ps])
  | .complementOf c => (rPrim c).map fun p => match p with
    | .restr false r => .restr true r
    | .atom false a => .atom true a
    | q => .atom true (.paren [.and [q]])
  | .objSome p c => (rPrim c).map fun f => .restr false (.objSome (rOPE p) f)
  | .objAll p c => (rPrim c).map fun f => .restr false (.objOnly (rOPE p) f)
  | .objHasValue p i => some (.restr false (.objValue (rOPE p) (rIndividual i)))
  | .objHasSelf p => some (.restr false (.objSelf (rOPE p)))
  | .objMin n p none => some (.restr false (.objMin (rOPE p) n none))
  | .objMin n p (some c) => (rPrim c).map fun f => .restr false (.objMin (rOPE p) n (some f))
  | .objMax n p none => some (.restr false (.objMax (rOPE p) n none))
  | .objMax n p (some c) => (rPrim c).map fun f => .restr false (.objMax (rOPE p) n (some f))
  | .objExact n p none => some (.restr false (.objExactly (rOPE p) n none))
  | .objExact n p (some c) => (rPrim c).map fun f => .restr false (.objExactly (rOPE p) n (some f))
  | .dataSome [q] r => (rDPrimary fr r).map fun f => .restr false (.dataSome (rIRI q) f)
  | .dataAll [q] r => (rDPrimary fr r).map fun f => .restr false (.dataOnly (rIRI q) f)
  | .dataSome _ _ | .dataAll _ _ => none
  | .dataHasValue q l => some (.restr false (.dataValue (rIRI q) (rLiteral l)))
  | .dataMin n q r => (rOptDP fr r).map fun f => .restr false (.dataMin (rIRI q) n f)
  | .dataMax n q r => (rOptDP fr r).map fun f => .restr false (.dataMax (rIRI q) n f)
  | .dataExact n q r => (rOptDP fr r).map fun f => .restr false (.dataExactly (rIRI q) n f)
/-- Elements of a union, as conjunctions (a parenthesised conjunction is unwrapped). -/
def rConjs : List ClassExpr → Option (List Conjunction)
  | [] => some []
  | c :: cs =>
    match rPrim c, rConjs cs with
    | some (.atom false (.paren [x])), some ys => some (x :: ys)
    | some p, some ys => some (.and [p] :: ys)
    | _, _ => none
/-- Elements of an intersection, as primaries. -/
def rPrims : List ClassExpr → Option (List Primary)
  | [] => some []
  | c :: cs =>
    match rPrim c, rPrims cs with
    | some y, some ys => some (y :: ys)
    | _, _ => none
end

/-- A class expression as a `description`. -/
def rDesc (c : ClassExpr) : Option Description :=
  match c with
  | .unionOf cs => rConjs fr cs
  | .intersectionOf cs => (rPrims fr cs).map fun ps => [.and ps]
  | _ => (rPrim fr c).map fun p => [.and [p]]

mutual
def rAnn : Annotation → MAnnotation
  | .mk anns p v => .mk (rAnns anns) (rIRI p) (match v with
    | .anon n => .node n
    | .iri i => .iri (rIRI i)
    | .lit l => .lit (rLiteral l))
def rAnns : List Annotation → List MAnnotation
  | [] => []
  | a :: as => rAnn a :: rAnns as
end

/-- An `annotationAnnotatedList` element from an annotation. -/
def rAnnElem (a : Annotation) : MAnnotations × MAnnotation :=
  match rAnn a with
  | .mk anns p t => (anns, .mk [] p t)

/-- Is a class expression a class name? -/
def ClassExpr.name? : ClassExpr → Option IRI
  | .cls c => some c
  | _ => none

/-- Step 2 for one axiom: the frames (one piece each) it becomes, using fresh names
`fresh n, fresh (n+1), ...` where the subject is not a name.  Returns the frames and the next
unused fresh index; `none` if the axiom has no Manchester form. -/
def revAxiom (fresh : Nat → IRI) (n : Nat) (a : Axiom) : Option (List Frame × Nat) :=
  let A := rAnns a.anns
  -- an object property expression as a frame subject: named, or a fresh name equal to it
  let opSubj (p : OPE) (k : Nat) (mk : MIRI → List Frame) : List Frame × Nat :=
    match p with
    | .obj q => (mk (rIRI q), k)
    | .inv q =>
      let r := rIRI (fresh k)
      (.objectProperty r [.equivalentTo [([], .inv (rIRI q))]] :: mk r, k + 1)
  -- a class expression as a frame subject
  let clsSubj (c : ClassExpr) (k : Nat) (mk : MIRI → List Frame) : Option (List Frame × Nat) :=
    match c with
    | .cls q => some (mk (rIRI q), k)
    | _ => (rDesc fr c).map fun d =>
      let x := rIRI (fresh k)
      (.class x [.equivalentTo [([], d)]] :: mk x, k + 1)
  match a.body with
  | .declaration _ => if a.anns.isEmpty then some ([], n) else none
  | .subClassOf c d =>
    (rDesc fr d).bind fun d' => clsSubj c n fun x => [.class x [.subClassOf [(A, d')]]]
  | .equivalentClasses [.cls c, d] =>
    (rDesc fr d).map fun d' => ([.class (rIRI c) [.equivalentTo [(A, d')]]], n)
  | .equivalentClasses cs =>
    (optMap (rDesc fr) cs).map fun ds => ([.misc (.equivalentClasses A ds)], n)
  | .disjointClasses [.cls c, d] =>
    (rDesc fr d).map fun d' => ([.class (rIRI c) [.disjointWith [(A, d')]]], n)
  | .disjointClasses cs =>
    (optMap (rDesc fr) cs).map fun ds => ([.misc (.disjointClasses A ds)], n)
  | .disjointUnion c cs =>
    (optMap (rDesc fr) cs).map fun ds => ([.class (rIRI c) [.disjointUnionOf A ds]], n)
  | .subObjectPropertyOf (.ope p) q =>
    some (opSubj p n fun x => [.objectProperty x [.subPropertyOf [(A, rOPE q)]]])
  | .subObjectPropertyOf (.chain es) q =>
    some (opSubj q n fun x => [.objectProperty x [.subPropertyChain A (es.map rOPE)]])
  | .equivalentObjectProperties [.obj p, q] =>
    some ([.objectProperty (rIRI p) [.equivalentTo [(A, rOPE q)]]], n)
  | .equivalentObjectProperties qs => some ([.misc (.equivalentObjectProperties A (qs.map rOPE))], n)
  | .disjointObjectProperties [.obj p, q] =>
    some ([.objectProperty (rIRI p) [.disjointWith [(A, rOPE q)]]], n)
  | .disjointObjectProperties qs => some ([.misc (.disjointObjectProperties A (qs.map rOPE))], n)
  | .inverseObjectProperties p q =>
    some (opSubj p n fun x => [.objectProperty x [.inverseOf [(A, rOPE q)]]])
  | .objectPropertyDomain p c =>
    (rDesc fr c).map fun d => opSubj p n fun x => [.objectProperty x [.domain [(A, d)]]]
  | .objectPropertyRange p c =>
    (rDesc fr c).map fun d => opSubj p n fun x => [.objectProperty x [.range [(A, d)]]]
  | .functionalObjectProperty p =>
    some (opSubj p n fun x => [.objectProperty x [.characteristics [(A, .functional)]]])
  | .inverseFunctionalObjectProperty p =>
    some (opSubj p n fun x => [.objectProperty x [.characteristics [(A, .inverseFunctional)]]])
  | .reflexiveObjectProperty p =>
    some (opSubj p n fun x => [.objectProperty x [.characteristics [(A, .reflexive)]]])
  | .irreflexiveObjectProperty p =>
    some (opSubj p n fun x => [.objectProperty x [.characteristics [(A, .irreflexive)]]])
  | .symmetricObjectProperty p =>
    some (opSubj p n fun x => [.objectProperty x [.characteristics [(A, .symmetric)]]])
  | .asymmetricObjectProperty p =>
    some (opSubj p n fun x => [.objectProperty x [.characteristics [(A, .asymmetric)]]])
  | .transitiveObjectProperty p =>
    some (opSubj p n fun x => [.objectProperty x [.characteristics [(A, .transitive)]]])
  | .subDataPropertyOf p q => some ([.dataProperty (rIRI p) [.subPropertyOf [(A, rIRI q)]]], n)
  | .equivalentDataProperties [p, q] =>
    some ([.dataProperty (rIRI p) [.equivalentTo [(A, rIRI q)]]], n)
  | .equivalentDataProperties qs => some ([.misc (.equivalentDataProperties A (qs.map rIRI))], n)
  | .disjointDataProperties [p, q] =>
    some ([.dataProperty (rIRI p) [.disjointWith [(A, rIRI q)]]], n)
  | .disjointDataProperties qs => some ([.misc (.disjointDataProperties A (qs.map rIRI))], n)
  | .dataPropertyDomain p c => (rDesc fr c).map fun d => ([.dataProperty (rIRI p) [.domain [(A, d)]]], n)
  | .dataPropertyRange p r =>
    (rDataRange fr r).map fun r' => ([.dataProperty (rIRI p) [.range [(A, r')]]], n)
  | .functionalDataProperty p => some ([.dataProperty (rIRI p) [.characteristics A]], n)
  | .datatypeDefinition d r =>
    (rDataRange fr r).map fun r' => ([.datatype (.iri (rIRI d)) [.equivalentTo A r']], n)
  | .hasKey c ops dps =>
    clsSubj c n fun x => [.class x [.hasKey A (ops.map (KeyProp.obj ∘ rOPE) ++ dps.map (KeyProp.data ∘ rIRI))]]
  | .sameIndividual [i, j] => some ([.individual (rIndividual i) [.sameAs [(A, rIndividual j)]]], n)
  | .sameIndividual is => some ([.misc (.sameIndividual A (is.map rIndividual))], n)
  | .differentIndividuals [i, j] =>
    some ([.individual (rIndividual i) [.differentFrom [(A, rIndividual j)]]], n)
  | .differentIndividuals is => some ([.misc (.differentIndividuals A (is.map rIndividual))], n)
  | .classAssertion c i => (rDesc fr c).map fun d => ([.individual (rIndividual i) [.types [(A, d)]]], n)
  | .objectPropertyAssertion p i j =>
    some (opSubj p n fun x => [.individual (rIndividual i) [.facts [(A, .obj false x (rIndividual j))]]])
  | .negativeObjectPropertyAssertion p i j =>
    some (opSubj p n fun x => [.individual (rIndividual i) [.facts [(A, .obj true x (rIndividual j))]]])
  | .dataPropertyAssertion p i l =>
    some ([.individual (rIndividual i) [.facts [(A, .data false (rIRI p) (rLiteral l))]]], n)
  | .negativeDataPropertyAssertion p i l =>
    some ([.individual (rIndividual i) [.facts [(A, .data true (rIRI p) (rLiteral l))]]], n)
  | .annotationAssertion p s v =>
    -- "uniformly making them annotations in individual frames"
    let subj : MIndividual := match s with
      | .iri i => .iri (rIRI i)
      | .anon m => .node m
    some ([.individual subj [.annotations [(A, (rAnnElem (.mk [] p v)).2)]]], n)
  | .subAnnotationPropertyOf p q =>
    some ([.annotationProperty (rIRI p) [.subPropertyOf [(A, rIRI q)]]], n)
  | .annotationPropertyDomain p d =>
    some ([.annotationProperty (rIRI p) [.domain [(A, rIRI d)]]], n)
  | .annotationPropertyRange p d =>
    some ([.annotationProperty (rIRI p) [.range [(A, rIRI d)]]], n)

/-- Step 2 over a list of axioms. -/
def revAxioms (fresh : Nat → IRI) : Nat → List Axiom → Option (List Frame)
  | _, [] => some []
  | n, a :: as =>
    match revAxiom fr fresh n a with
    | some (fs, n') => (revAxioms fresh n' as).map (fs ++ ·)
    | none => none

/-- Step 1: "a trivial frame containing only an IRI for each named class, property, and
individual in the ontology" (taken from the declarations; datatype declarations give a
`Datatype:` frame, which the text does not mention). -/
def trivialFrames (axs : List Axiom) : List Frame :=
  axs.filterMap fun a => match a.body with
    | .declaration ⟨.class, i⟩ => some (.class (rIRI i) [])
    | .declaration ⟨.objectProperty, i⟩ => some (.objectProperty (rIRI i) [])
    | .declaration ⟨.dataProperty, i⟩ => some (.dataProperty (rIRI i) [])
    | .declaration ⟨.annotationProperty, i⟩ => some (.annotationProperty (rIRI i) [])
    | .declaration ⟨.namedIndividual, i⟩ => some (.individual (.iri (rIRI i)) [])
    | .declaration ⟨.datatype, i⟩ => some (.datatype (.iri (rIRI i)) [])
    | _ => none

/-- The subject of a frame, as a key for collapsing (misc frames have none). -/
def Frame.key : Frame → Option (Nat × Text)
  | .datatype (.iri (.full i)) _ => some (0, i)
  | .class (.full i) _ => some (1, i)
  | .objectProperty (.full i) _ => some (2, i)
  | .dataProperty (.full i) _ => some (3, i)
  | .annotationProperty (.full i) _ => some (4, i)
  | .individual (.iri (.full i)) _ => some (5, i)
  | .individual (.node m) _ => some (6, m)
  | _ => none

/-- Append the pieces of the second frame to the first (same kind assumed). -/
def Frame.merge : Frame → Frame → Frame
  | .datatype d s, .datatype _ t => .datatype d (s ++ t)
  | .class c s, .class _ t => .class c (s ++ t)
  | .objectProperty p s, .objectProperty _ t => .objectProperty p (s ++ t)
  | .dataProperty p s, .dataProperty _ t => .dataProperty p (s ++ t)
  | .annotationProperty p s, .annotationProperty _ t => .annotationProperty p (s ++ t)
  | .individual i s, .individual _ t => .individual i (s ++ t)
  | f, _ => f

/-- Insert a frame, merging it into an earlier frame with the same subject. -/
def insertFrame (f : Frame) : List Frame → List Frame
  | [] => [f]
  | g :: gs =>
    match g.key, f.key with
    | some k, some k' => if k == k' then g.merge f :: gs else g :: insertFrame f gs
    | _, _ => g :: insertFrame f gs

/-- Step 3: "collapse frames for the same entity into one frame". -/
def collapse (fs : List Frame) : List Frame := fs.foldl (fun acc f => insertFrame f acc) []

/-- §4.3 as a whole: an ontology to a Manchester document (steps 1, 2 and, if `doCollapse`,
3).  Fails on an axiom without a Manchester form. -/
def fssToManchester (fresh : Nat → IRI) (doCollapse : Bool) (O : Ontology) : Option MDocument :=
  (revAxioms fr fresh 0 O.axioms).map fun fs =>
    let frames := trivialFrames O.axioms ++ fs
    ⟨O.prefixes,
     ⟨O.iri.map rIRI, O.version.map rIRI, O.imports.map rIRI,
      if O.anns.isEmpty then [] else [O.anns.map rAnnElem],
      if doCollapse then collapse frames else frames⟩⟩

end Reverse

/-! ## Printer: abstract syntax to Manchester text -/

section Print

/-- `a, b, c`. -/
def commaSep (ts : List Text) : Text := Text.join (omn! ", ") ts

def MIRI.print : MIRI → Text
  | .full i => [60] ++ i ++ [62]
  | .abbr p l => p ++ [58] ++ l
  | .simple l => l

def MDatatype.print : MDatatype → Text
  | .iri i => i.print
  | .integer => omn! "integer"
  | .decimal => omn! "decimal"
  | .float => omn! "float"
  | .string => omn! "string"

def MLiteral.print : MLiteral → Text
  | .typed l d => [34] ++ escapeLex l ++ [34, 94, 94] ++ d.print
  | .noLang l => [34] ++ escapeLex l ++ [34]
  | .lang l t => [34] ++ escapeLex l ++ [34, 64] ++ t
  | .integer t | .decimal t | .float t => t

def MIndividual.print : MIndividual → Text
  | .iri i => i.print
  | .node n => n

def MOPE.print : MOPE → Text
  | .iri p => p.print
  | .inv p => omn! "inverse " ++ p.print

def Facet.print : Facet → Text
  | .length => omn! "length" | .minLength => omn! "minLength" | .maxLength => omn! "maxLength"
  | .pattern => omn! "pattern" | .langRange => omn! "langRange" | .le => omn! "<="
  | .lt => omn! "<" | .ge => omn! ">=" | .gt => omn! ">"

/-- `not ` if negated. -/
def notP (b : Bool) : Text := if b then omn! "not " else []

mutual
def DataAtomic.print : DataAtomic → Text
  | .datatype d => d.print
  | .oneOf ls => omn! "{" ++ commaSep (ls.map MLiteral.print) ++ omn! "}"
  | .restriction d fs => d.print ++ omn! "[" ++
      commaSep (fs.map fun fv => fv.1.print ++ omn! " " ++ fv.2.print) ++ omn! "]"
  | .paren r => omn! "(" ++ printDR r ++ omn! ")"
def printDR : List (List (Bool × DataAtomic)) → Text
  | [] => []
  | [c] => printDC c
  | c :: cs => printDC c ++ omn! " or " ++ printDR cs
def printDC : List (Bool × DataAtomic) → Text
  | [] => []
  | [(b, a)] => notP b ++ a.print
  | (b, a) :: ps => notP b ++ a.print ++ omn! " and " ++ printDC ps
end

/-- Optional data filler. -/
def printOptDP : Option DataPrimary → Text
  | none => []
  | some (b, a) => omn! " " ++ notP b ++ a.print

mutual
def Primary.print : Primary → Text
  | .restr b r => notP b ++ r.print
  | .atom b a => notP b ++ a.print
def Restriction.print : Restriction → Text
  | .objSome p f => p.print ++ omn! " some " ++ f.print
  | .objOnly p f => p.print ++ omn! " only " ++ f.print
  | .objValue p i => p.print ++ omn! " value " ++ i.print
  | .objSelf p => p.print ++ omn! " Self"
  | .objMin p n f => p.print ++ omn! " min " ++ natText n ++ printOptP f
  | .objMax p n f => p.print ++ omn! " max " ++ natText n ++ printOptP f
  | .objExactly p n f => p.print ++ omn! " exactly " ++ natText n ++ printOptP f
  | .dataSome p (b, a) => p.print ++ omn! " some " ++ notP b ++ a.print
  | .dataOnly p (b, a) => p.print ++ omn! " only " ++ notP b ++ a.print
  | .dataValue p l => p.print ++ omn! " value " ++ l.print
  | .dataMin p n f => p.print ++ omn! " min " ++ natText n ++ printOptDP f
  | .dataMax p n f => p.print ++ omn! " max " ++ natText n ++ printOptDP f
  | .dataExactly p n f => p.print ++ omn! " exactly " ++ natText n ++ printOptDP f
def printOptP : Option Primary → Text
  | none => []
  | some p => omn! " " ++ p.print
def Atomic.print : Atomic → Text
  | .cls c => c.print
  | .oneOf is => omn! "{" ++ commaSep (is.map MIndividual.print) ++ omn! "}"
  | .paren d => omn! "(" ++ printDesc d ++ omn! ")"
def Conjunction.print : Conjunction → Text
  | .that c rs => c.print ++ omn! " that " ++ printNegRs rs
  | .and ps => printPrims ps
def printNegRs : List (Bool × Restriction) → Text
  | [] => []
  | [(b, r)] => notP b ++ r.print
  | (b, r) :: rs => notP b ++ r.print ++ omn! " and " ++ printNegRs rs
def printPrims : List Primary → Text
  | [] => []
  | [p] => p.print
  | p :: ps => p.print ++ omn! " and " ++ printPrims ps
def printDesc : List Conjunction → Text
  | [] => []
  | [c] => c.print
  | c :: cs => c.print ++ omn! " or " ++ printDesc cs
end

def MAnnTarget.print : MAnnTarget → Text
  | .node n => n
  | .iri i => i.print
  | .lit l => l.print

mutual
/-- An annotation with its own annotations: `[Annotations: ...] p target`. -/
def MAnnotation.print : MAnnotation → Text
  | .mk anns p t =>
    (match anns with
     | [] => []
     | _ => omn! "Annotations: " ++ printAnnList anns ++ omn! " ") ++ p.print ++ omn! " " ++ t.print
  termination_by structural x => x
/-- `a1, a2, ...`. -/
def printAnnList : List MAnnotation → Text
  | [] => []
  | [a] => a.print
  | a :: as => a.print ++ omn! ", " ++ printAnnList as
  termination_by structural x => x
end

/-- `Annotations: a1, a2 ` (empty if there are none). -/
def printAnnsOpt : List MAnnotation → Text
  | [] => []
  | as => omn! "Annotations: " ++ printAnnList as ++ omn! " "

/-- An annotated list. -/
def printAL {α} (f : α → Text) (l : AnnList α) : Text :=
  commaSep (l.map fun (anns, x) => printAnnsOpt anns ++ f x)

/-- An `annotationAnnotatedList`. -/
def printAAL (l : AnnList MAnnotation) : Text := printAL MAnnotation.print l

def Characteristic.print : Characteristic → Text
  | .functional => omn! "Functional" | .inverseFunctional => omn! "InverseFunctional"
  | .reflexive => omn! "Reflexive" | .irreflexive => omn! "Irreflexive"
  | .symmetric => omn! "Symmetric" | .asymmetric => omn! "Asymmetric"
  | .transitive => omn! "Transitive"

def KeyProp.print : KeyProp → Text
  | .obj p => p.print
  | .data p => p.print

def Fact.print : Fact → Text
  | .obj b p i => notP b ++ p.print ++ omn! " " ++ i.print
  | .data b p l => notP b ++ p.print ++ omn! " " ++ l.print

/-- `\n    Key: body`. -/
def sec (k body : Text) : Text := omn! "\n    " ++ k ++ omn! " " ++ body

def DatatypeSection.print : DatatypeSection → Text
  | .annotations l => sec (omn! "Annotations:") (printAAL l)
  | .equivalentTo a r => sec (omn! "EquivalentTo:") (printAnnsOpt a ++ printDR r)

def ClassSection.print : ClassSection → Text
  | .annotations l => sec (omn! "Annotations:") (printAAL l)
  | .subClassOf l => sec (omn! "SubClassOf:") (printAL printDesc l)
  | .equivalentTo l => sec (omn! "EquivalentTo:") (printAL printDesc l)
  | .disjointWith l => sec (omn! "DisjointWith:") (printAL printDesc l)
  | .disjointUnionOf a ds => sec (omn! "DisjointUnionOf:") (printAnnsOpt a ++ commaSep (ds.map printDesc))
  | .hasKey a ps => sec (omn! "HasKey:") (printAnnsOpt a ++ Text.join [32] (ps.map KeyProp.print))

def ObjectPropertySection.print : ObjectPropertySection → Text
  | .annotations l => sec (omn! "Annotations:") (printAAL l)
  | .domain l => sec (omn! "Domain:") (printAL printDesc l)
  | .range l => sec (omn! "Range:") (printAL printDesc l)
  | .characteristics l => sec (omn! "Characteristics:") (printAL Characteristic.print l)
  | .subPropertyOf l => sec (omn! "SubPropertyOf:") (printAL MOPE.print l)
  | .equivalentTo l => sec (omn! "EquivalentTo:") (printAL MOPE.print l)
  | .disjointWith l => sec (omn! "DisjointWith:") (printAL MOPE.print l)
  | .inverseOf l => sec (omn! "InverseOf:") (printAL MOPE.print l)
  | .subPropertyChain a ps => sec (omn! "SubPropertyChain:") (printAnnsOpt a ++ Text.join (omn! " o ") (ps.map MOPE.print))

def DataPropertySection.print : DataPropertySection → Text
  | .annotations l => sec (omn! "Annotations:") (printAAL l)
  | .domain l => sec (omn! "Domain:") (printAL printDesc l)
  | .range l => sec (omn! "Range:") (printAL printDR l)
  | .characteristics a => sec (omn! "Characteristics:") (printAnnsOpt a ++ omn! "Functional")
  | .subPropertyOf l => sec (omn! "SubPropertyOf:") (printAL MIRI.print l)
  | .equivalentTo l => sec (omn! "EquivalentTo:") (printAL MIRI.print l)
  | .disjointWith l => sec (omn! "DisjointWith:") (printAL MIRI.print l)

def AnnotationPropertySection.print : AnnotationPropertySection → Text
  | .annotations l => sec (omn! "Annotations:") (printAAL l)
  | .domain l => sec (omn! "Domain:") (printAL MIRI.print l)
  | .range l => sec (omn! "Range:") (printAL MIRI.print l)
  | .subPropertyOf l => sec (omn! "SubPropertyOf:") (printAL MIRI.print l)

def IndividualSection.print : IndividualSection → Text
  | .annotations l => sec (omn! "Annotations:") (printAAL l)
  | .types l => sec (omn! "Types:") (printAL printDesc l)
  | .facts l => sec (omn! "Facts:") (printAL Fact.print l)
  | .sameAs l => sec (omn! "SameAs:") (printAL MIndividual.print l)
  | .differentFrom l => sec (omn! "DifferentFrom:") (printAL MIndividual.print l)

def Misc.print : Misc → Text
  | .equivalentClasses a ds => omn! "EquivalentClasses: " ++ printAnnsOpt a ++ commaSep (ds.map printDesc)
  | .disjointClasses a ds => omn! "DisjointClasses: " ++ printAnnsOpt a ++ commaSep (ds.map printDesc)
  | .equivalentObjectProperties a ps => omn! "EquivalentProperties: " ++ printAnnsOpt a ++ commaSep (ps.map MOPE.print)
  | .disjointObjectProperties a ps => omn! "DisjointProperties: " ++ printAnnsOpt a ++ commaSep (ps.map MOPE.print)
  | .equivalentDataProperties a ps => omn! "EquivalentProperties: " ++ printAnnsOpt a ++ commaSep (ps.map MIRI.print)
  | .disjointDataProperties a ps => omn! "DisjointProperties: " ++ printAnnsOpt a ++ commaSep (ps.map MIRI.print)
  | .sameIndividual a is => omn! "SameIndividual: " ++ printAnnsOpt a ++ commaSep (is.map MIndividual.print)
  | .differentIndividuals a is => omn! "DifferentIndividuals: " ++ printAnnsOpt a ++ commaSep (is.map MIndividual.print)

def Frame.print : Frame → Text
  | .datatype d ss => omn! "Datatype: " ++ d.print ++ (ss.map DatatypeSection.print).flatten
  | .class c ss => omn! "Class: " ++ c.print ++ (ss.map ClassSection.print).flatten
  | .objectProperty p ss => omn! "ObjectProperty: " ++ p.print ++ (ss.map ObjectPropertySection.print).flatten
  | .dataProperty p ss => omn! "DataProperty: " ++ p.print ++ (ss.map DataPropertySection.print).flatten
  | .annotationProperty p ss =>
    omn! "AnnotationProperty: " ++ p.print ++ (ss.map AnnotationPropertySection.print).flatten
  | .individual i ss => omn! "Individual: " ++ i.print ++ (ss.map IndividualSection.print).flatten
  | .misc m => m.print
  | .headlessHasKey a ps => omn! "HasKey: " ++ printAnnsOpt a ++ Text.join [32] (ps.map KeyProp.print)
  | .headlessAnnProp s => s.print

/-- Manchester text of a document. -/
def MDocument.print (d : MDocument) : Text :=
  (d.prefixes.map fun (p, i) => omn! "Prefix: " ++ p ++ omn! " <" ++ i ++ omn! ">\n").flatten ++
  omn! "Ontology:" ++
  (match d.ontology.iri with | some i => omn! " " ++ i.print | none => []) ++
  (match d.ontology.version with | some i => omn! " " ++ i.print | none => []) ++
  (d.ontology.imports.map fun i => omn! "\n  Import: " ++ i.print).flatten ++
  (d.ontology.annotations.map fun l => omn! "\n  Annotations: " ++ printAAL l).flatten ++
  (d.ontology.frames.map fun f => omn! "\n  " ++ f.print).flatten ++ [10]

end Print

/-! ## Round trips through the concrete syntax -/

/-- Structural ontology → Manchester text (§4.3, then the printer). -/
def fssToText (fr : FacetReading) (fresh : Nat → IRI) (O : Ontology) : Option Text :=
  (fssToManchester fr fresh true O).map MDocument.print

/-- The round trip structural → Manchester text → structural (with the given options for both
directions). -/
def roundTrip (o : TOpts) (P : LexParams) (imports : Sig) (fresh : Nat → IRI) (O : Ontology) :
    Option Ontology :=
  (fssToText o.facets fresh O).bind (manchesterToFSS o P imports)

/-- The structural axioms §4.3 has no Manchester form for (it returns `none` on them). -/
def inexpressible (fr : FacetReading) (a : Axiom) : Bool := (revAxiom fr (fun _ => []) 0 a).isNone

end Owl2Verify.SemWeb.Full.OwlManchester
