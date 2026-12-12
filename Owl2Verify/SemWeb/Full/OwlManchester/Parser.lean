import Owl2Verify.SemWeb.Full.OwlManchester.Syntax

/-!
# OWL 2 Manchester Syntax §2: the parser

A total recursive-descent parser from token lists (`Lexical.lean`) to the abstract syntax
(`Syntax.lean`), one function per nonterminal.

Modelling notes:
* **Fuel.**  Every recursive nonterminal takes a fuel argument and is defined by structural
  recursion on it, so everything reduces in the kernel.  `parseDocument` supplies
  `5 * (number of tokens + 1)`: each nesting level of the grammar (description, data range,
  nested annotations) consumes at least one token and at most five fuel units.  This bound is
  argued, not proved; running out of fuel makes the parse fail (`none`), never succeed wrongly.
* **Choice.**  Alternatives are tried in order with backtracking and repetitions are greedy
  (`{ X }` stops before the first `X` that does not parse).  Where the grammar is ambiguous the
  choice is recorded in the Observations of the coverage file: annotation targets try `nodeID`,
  then `literal`, then `IRI` (so `2008` is a literal).  An `Annotations:` list inside an
  annotated list takes as many annotations as it can; this is not a choice between parses
  (review NOWLS-19): the annotations of an element are followed by the element without a comma,
  so a comma after an annotation always continues the annotation list, and the greedy parser
  finds the only parse (`nested_annotations_unique` in `Completion.lean`).
* **Typing.**  The grammar has the same words for object and data properties; the choice
  between the object and data alternatives of `restriction`, `fact`, `HasKey:` and the misc
  property axioms needs the type of the property.  §2.6 says the typing constraints of OWL 2 DL
  apply "using the appropriate frame instead of declarations", and §4.2 says "The
  transformation needs access to the imported ontologies".  So the parser takes a signature:
  the frames of the document itself (collected in a first pass over the tokens), the built-in
  entities, and a caller-supplied signature standing for the imported ontologies.  A property
  is read as a data property exactly when the signature says so; otherwise as an object
  property.
* **Two readings.**  `Reading.literal` follows the grammar exactly as printed; `Reading.intended`
  repairs the places where the printed grammar contradicts the Quick Reference, the
  translation tables or every other list of the grammar (Observations 1-3, 9): the
  `annotations` before `EquivalentTo:` (datatype), `DisjointUnionOf:`, `HasKey:`,
  `SubPropertyChain:`, data `Characteristics:` and all `misc` axioms is optional rather than
  required, `HasKey:` and the annotation-property `Domain:`/`Range:`/`SubPropertyOf:` are pieces
  inside their frames rather than subject-less frames, and (completion pass, review NOWLS-9)
  the `HasKey:` properties are a comma-separated list like every other list of the grammar
  (and as the OWL API, written by the Note's editor, reads and writes them).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-- How to read the grammar of §2.5 (see the module comment). -/
inductive Reading where
  | literal | intended
  deriving DecidableEq, Repr

/-- A signature: the IRIs known to be of each entity type. -/
structure Sig where
  classes : List IRI := []
  datatypes : List IRI := []
  objProps : List IRI := []
  dataProps : List IRI := []
  annProps : List IRI := []
  individuals : List IRI := []
  deriving Repr

/-- Union of two signatures. -/
def Sig.union (a b : Sig) : Sig :=
  ⟨a.classes ++ b.classes, a.datatypes ++ b.datatypes, a.objProps ++ b.objProps,
   a.dataProps ++ b.dataProps, a.annProps ++ b.annProps, a.individuals ++ b.individuals⟩

/-- §2.2 "The 'rdf:', 'rdfs:', 'owl:', and 'xsd:' prefixes are pre-defined as follows and cannot
be changed." -/
def fixedPrefixes : List (Text × Text) :=
  [(omn! "rdf:", rdfNS), (omn! "rdfs:", rdfsNS), (omn! "xsd:", xsdNS), (omn! "owl:", owlNS)]

/-- Look up a prefix name (with its colon). -/
def lookupPrefix : List (Text × Text) → Text → Option Text
  | [], _ => none
  | (p, i) :: ps, q => if p == q then some i else lookupPrefix ps q

/-- Expansion of an IRI: full IRIs stay, `p:l` becomes the IRI of `p:` followed by `l`, and a
simple IRI is "expanded as if [it] had an initial colon" (§2.1; table of §4.2:
`simpleIRI localPart ↦ :localPart`).  The fixed prefixes come first, so they cannot be changed. -/
def MIRI.expand (ps : List (Text × Text)) : MIRI → Option IRI
  | .full i => some i
  | .abbr p l => (lookupPrefix (fixedPrefixes ++ ps) (p ++ [58])).map (· ++ l)
  | .simple l => (lookupPrefix (fixedPrefixes ++ ps) [58]).map (· ++ l)

/-- Parser context: reading, prefix declarations of the document, signature. -/
structure Ctx where
  reading : Reading
  prefixes : List (Text × Text)
  sig : Sig

/-- Is the IRI a data property according to the signature? -/
def Ctx.isDataProp (c : Ctx) (i : MIRI) : Bool :=
  match i.expand c.prefixes with
  | some e => c.sig.dataProps.elem e
  | none => false

/-- Parse results: the value and the remaining tokens. -/
abbrev PR (α : Type) := Option (α × List Tok)

/-! ## Token-level helpers -/

/-- Expect a given token. -/
def tok (t : Tok) : List Tok → Option (List Tok)
  | t' :: r => if t' == t then some r else none
  | [] => none

/-- Expect a keyword (a word token with exactly that text). -/
def kw (k : Text) : List Tok → Option (List Tok)
  | .word w :: r => if w == k then some r else none
  | _ => none

/-- `{ X }`: greedy repetition (each `X` consumes at least one token; fuel = token count). -/
def manyP {α} (p : List Tok → PR α) : Nat → List Tok → List α → List α × List Tok
  | 0, ts, acc => (acc.reverse, ts)
  | f + 1, ts, acc =>
    match p ts with
    | some (a, ts') => manyP p f ts' (a :: acc)
    | none => (acc.reverse, ts)

/-- `{ X }` with fuel taken from the input. -/
def many {α} (p : List Tok → PR α) (ts : List Tok) : List α × List Tok := manyP p ts.length ts []

/-- `{ sep X }` after a first element. -/
def sepRest {α} (sep : List Tok → Option (List Tok)) (p : List Tok → PR α) :
    Nat → List Tok → List α → List α × List Tok
  | 0, ts, acc => (acc.reverse, ts)
  | f + 1, ts, acc =>
    match sep ts with
    | some ts1 =>
      match p ts1 with
      | some (a, ts2) => sepRest sep p f ts2 (a :: acc)
      | none => (acc.reverse, ts)
    | none => (acc.reverse, ts)

/-- `X { sep X }`. -/
def sepBy1 {α} (sep : List Tok → Option (List Tok)) (p : List Tok → PR α) (ts : List Tok) :
    PR (List α) :=
  match p ts with
  | some (a, ts1) => some (sepRest sep p ts1.length ts1 [a])
  | none => none

/-- `<NT>List ::= <NT> { ',' <NT> }`. -/
def listP {α} (p : List Tok → PR α) : List Tok → PR (List α) := sepBy1 (tok .comma) p

/-- `<NT>2List ::= <NT> ',' <NT>List`. -/
def list2P {α} (p : List Tok → PR α) (ts : List Tok) : PR (List α) :=
  match listP p ts with
  | some (l, r) => if 2 ≤ l.length then some (l, r) else none
  | none => none

/-- Optional: `[ X ]`. -/
def optP {α} (p : List Tok → PR α) (ts : List Tok) : Option α × List Tok :=
  match p ts with
  | some (a, r) => (some a, r)
  | none => (none, ts)

/-! ## §2.1 IRIs, literals, entities -/

/-- §2.1 `IRI := fullIRI | abbreviatedIRI | simpleIRI`. -/
def pIRI : List Tok → PR MIRI
  | .fullIRI i :: r => some (.full i, r)
  | .word w :: r =>
    match abbreviatedIRI w with
    | some (p, l) => some (.abbr p l, r)
    | none => if isSimpleIRI w then some (.simple w, r) else none
  | _ => none

/-- Classify a word as a `Datatype`. -/
def wordDatatype (w : Text) : Option MDatatype :=
  if w == omn! "integer" then some .integer
  else if w == omn! "decimal" then some .decimal
  else if w == omn! "float" then some .float
  else if w == omn! "string" then some .string
  else match pIRI [.word w] with
    | some (i, _) => some (.iri i)
    | none => none

/-- §2.1 `Datatype ::= datatypeIRI | 'integer' | 'decimal' | 'float' | 'string'`. -/
def pDatatype : List Tok → PR MDatatype
  | .fullIRI i :: r => some (.iri (.full i), r)
  | .word w :: r => (wordDatatype w).map (·, r)
  | _ => none

/-- §2.1 `individual ::= individualIRI | nodeID`. -/
def pIndividual : List Tok → PR MIndividual
  | .word w :: r => if isNodeID w then some (.node w, r) else (pIRI (.word w :: r)).map fun (i, r') => (.iri i, r')
  | ts => (pIRI ts).map fun (i, r) => (.iri i, r)

/-- §2.1 `literal`. -/
def pLiteral : List Tok → PR MLiteral
  | .str lex suf :: r =>
    match suf with
    | .none => some (.noLang lex, r)
    | .lang t => some (.lang lex t, r)
    | .typedFull i => some (.typed lex (.iri (.full i)), r)
    | .typedWord w => (wordDatatype w).map fun d => (.typed lex d, r)
  | .word w :: r =>
    if isIntegerLiteral w then some (.integer w, r)
    else if isDecimalLiteral w then some (.decimal w, r)
    else if isFloatLiteral w then some (.float w, r)
    else none
  | _ => none

/-- §2.1 `nonNegativeInteger`. -/
def pNNI : List Tok → PR Nat
  | .word w :: r => if isNonNegativeInteger w then some (digitsValue w, r) else none
  | _ => none

/-- §2.1 `entity ::= 'Datatype' '(' Datatype ')' | 'Class' '(' classIRI ')' | ...`. -/
def pEntity (ts : List Tok) : PR MEntity :=
  let inParens {β} (p : List Tok → PR β) (r : List Tok) : PR β :=
    match tok .lparen r with
    | some r1 => match p r1 with
      | some (x, r2) => (tok .rparen r2).map (x, ·)
      | none => none
    | none => none
  match ts with
  | .word k :: r =>
    if k == omn! "Datatype" then (inParens pDatatype r).map fun (d, r') => (.datatype d, r')
    else if k == omn! "Class" then (inParens pIRI r).map fun (d, r') => (.class d, r')
    else if k == omn! "ObjectProperty" then (inParens pIRI r).map fun (d, r') => (.objectProperty d, r')
    else if k == omn! "DataProperty" then (inParens pIRI r).map fun (d, r') => (.dataProperty d, r')
    else if k == omn! "AnnotationProperty" then
      (inParens pIRI r).map fun (d, r') => (.annotationProperty d, r')
    else if k == omn! "NamedIndividual" then
      (inParens pIRI r).map fun (d, r') => (.namedIndividual d, r')
    else none
  | _ => none

/-! ## §2.2 Annotations -/

/-- §2.2 `annotationTarget ::= nodeID | IRI | literal`, tried as nodeID, literal, IRI. -/
def pAnnTarget : List Tok → PR MAnnTarget
  | .word w :: r =>
    if isNodeID w then some (.node w, r) else
    match pLiteral (.word w :: r) with
    | some (l, r') => some (.lit l, r')
    | none => (pIRI (.word w :: r)).map fun (i, r') => (.iri i, r')
  | ts =>
    match pLiteral ts with
    | some (l, r') => some (.lit l, r')
    | none => (pIRI ts).map fun (i, r') => (.iri i, r')

/-- `[annotations] X`: optional annotations (given as a parser), then `X`. -/
def annElem {α} (pAnns : List Tok → PR MAnnotations) (p : List Tok → PR α) (ts : List Tok) :
    PR (MAnnotations × α) :=
  let (a, r) := optP pAnns ts
  (p r).map fun (x, r') => ((a.getD [], x), r')

/-- `<NT>AnnotatedList ::= [annotations] <NT> { ',' [annotations] <NT> }`. -/
def annListP {α} (pAnns : List Tok → PR MAnnotations) (p : List Tok → PR α) :
    List Tok → PR (AnnList α) :=
  listP (annElem pAnns p)

/-- §2.2 `annotations ::= 'Annotations:' annotationAnnotatedList`, with
`annotation ::= annotationPropertyIRI annotationTarget` (nested annotations by recursion on
fuel). -/
def pAnnotations : Nat → List Tok → PR MAnnotations
  | 0, _ => none
  | f + 1, ts =>
    match kw (omn! "Annotations:") ts with
    | some r =>
      (annListP (pAnnotations f)
        (fun r0 => match pIRI r0 with
          | some (p, r1) => (pAnnTarget r1).map fun (t, r2) => ((p, t), r2)
          | none => none) r).map
        fun (l, r') => (l.map fun (anns, (p, t)) => MAnnotation.mk anns p t, r')
    | none => none

/-! ## §2.3 Property expressions and data ranges -/

/-- §2.3 `objectPropertyExpression ::= objectPropertyIRI | inverseObjectProperty`. -/
def pOPE : List Tok → PR MOPE
  | .word w :: r =>
    if w == omn! "inverse" then (pIRI r).map fun (i, r') => (.inv i, r')
    else (pIRI (.word w :: r)).map fun (i, r') => (.iri i, r')
  | ts => (pIRI ts).map fun (i, r') => (.iri i, r')

/-- §2.3 `facet`. -/
def pFacet : List Tok → PR Facet
  | .le :: r => some (.le, r)
  | .lt :: r => some (.lt, r)
  | .ge :: r => some (.ge, r)
  | .gt :: r => some (.gt, r)
  | .word w :: r =>
    if w == omn! "length" then some (.length, r)
    else if w == omn! "minLength" then some (.minLength, r)
    else if w == omn! "maxLength" then some (.maxLength, r)
    else if w == omn! "pattern" then some (.pattern, r)
    else if w == omn! "langRange" then some (.langRange, r)
    else none
  | _ => none

/-- `facet restrictionValue`, `restrictionValue ::= literal`. -/
def pFacetValue (ts : List Tok) : PR (Facet × MLiteral) :=
  match pFacet ts with
  | some (f, r) => (pLiteral r).map fun (l, r') => ((f, l), r')
  | none => none

mutual
/-- §2.3 `dataRange ::= dataConjunction { 'or' dataConjunction }`. -/
def pDataRange : Nat → List Tok → PR MDataRange
  | 0, _ => none
  | f + 1, ts => sepBy1 (kw (omn! "or")) (pDataConj f) ts
/-- §2.3 `dataConjunction ::= dataPrimary { 'and' dataPrimary }`. -/
def pDataConj : Nat → List Tok → PR DataConjunction
  | 0, _ => none
  | f + 1, ts => sepBy1 (kw (omn! "and")) (pDataPrimary f) ts
/-- §2.3 `dataPrimary ::= [ 'not' ] dataAtomic`. -/
def pDataPrimary : Nat → List Tok → PR DataPrimary
  | 0, _ => none
  | f + 1, ts =>
    match kw (omn! "not") ts with
    | some r => (pDataAtomic f r).map fun (a, r') => ((true, a), r')
    | none => (pDataAtomic f ts).map fun (a, r') => ((false, a), r')
/-- §2.3 `dataAtomic ::= Datatype | '{' literalList '}' | datatypeRestriction |
'(' dataRange ')'`. -/
def pDataAtomic : Nat → List Tok → PR DataAtomic
  | 0, _ => none
  | f + 1, ts =>
    match ts with
    | .lbrace :: r =>
      match listP pLiteral r with
      | some (ls, r1) => (tok .rbrace r1).map (.oneOf ls, ·)
      | none => none
    | .lparen :: r =>
      match pDataRange f r with
      | some (d, r1) => (tok .rparen r1).map (.paren d, ·)
      | none => none
    | _ =>
      match pDatatype ts with
      | some (dt, .lbrack :: r2) =>
        match listP pFacetValue r2 with
        | some (fs, r3) => (tok .rbrack r3).map (.restriction dt fs, ·)
        | none => none
      | some (dt, r1) => some (.datatype dt, r1)
      | none => none
end

/-! ## §2.4 Descriptions -/

/-- The restriction keyword that follows a property expression. -/
inductive RKind where
  | some | only | value | self | min | max | exactly

/-- Read a restriction keyword. -/
def rkind : List Tok → Option (RKind × List Tok)
  | .word w :: r =>
    if w == omn! "some" then some (.some, r)
    else if w == omn! "only" then some (.only, r)
    else if w == omn! "value" then some (.value, r)
    else if w == omn! "Self" then some (.self, r)
    else if w == omn! "min" then some (.min, r)
    else if w == omn! "max" then some (.max, r)
    else if w == omn! "exactly" then some (.exactly, r)
    else none
  | _ => none

mutual
/-- §2.4 `description ::= conjunction { 'or' conjunction }`. -/
def pDescription (c : Ctx) : Nat → List Tok → PR Description
  | 0, _ => none
  | f + 1, ts => sepBy1 (kw (omn! "or")) (pConjunction c f) ts
/-- §2.4 `conjunction ::= classIRI 'that' [ 'not' ] restriction { 'and' [ 'not' ] restriction }
| primary 'and' primary { 'and' primary } | primary`. -/
def pConjunction (c : Ctx) : Nat → List Tok → PR Conjunction
  | 0, _ => none
  | f + 1, ts =>
    let thatForm : PR Conjunction :=
      match pIRI ts with
      | some (ci, r1) =>
        match kw (omn! "that") r1 with
        | some r2 => (sepBy1 (kw (omn! "and")) (pNegRestriction c f) r2).map
            fun (rs, r3) => (.that ci rs, r3)
        | none => none
      | none => none
    match thatForm with
    | some x => some x
    | none => (sepBy1 (kw (omn! "and")) (pPrimary c f) ts).map fun (ps, r) => (.and ps, r)
/-- `[ 'not' ] restriction` (inside the `that` form). -/
def pNegRestriction (c : Ctx) : Nat → List Tok → PR (Bool × Restriction)
  | 0, _ => none
  | f + 1, ts =>
    match kw (omn! "not") ts with
    | some r => (pRestriction c f r).map fun (x, r') => ((true, x), r')
    | none => (pRestriction c f ts).map fun (x, r') => ((false, x), r')
/-- §2.4 `primary ::= [ 'not' ] ( restriction | atomic )`. -/
def pPrimary (c : Ctx) : Nat → List Tok → PR Primary
  | 0, _ => none
  | f + 1, ts =>
    let (neg, r) := match kw (omn! "not") ts with
      | some r => (true, r)
      | none => (false, ts)
    match pRestriction c f r with
    | some (x, r') => some (.restr neg x, r')
    | none => (pAtomic c f r).map fun (a, r') => (.atom neg a, r')
/-- §2.4 `restriction`: the property decides between the object and the data alternatives
(`Ctx.isDataProp`; an inverse is always an object property expression). -/
def pRestriction (c : Ctx) : Nat → List Tok → PR Restriction
  | 0, _ => none
  | f + 1, ts =>
    match pOPE ts with
    | none => none
    | some (p, r1) =>
      match rkind r1 with
      | none => none
      | some (k, r2) =>
        let dataProp : Option MIRI := match p with
          | .iri i => if c.isDataProp i then some i else none
          | .inv _ => none
        match dataProp with
        | some dp =>
          match k with
          | .some => (pDataPrimary f r2).map fun (x, r) => (.dataSome dp x, r)
          | .only => (pDataPrimary f r2).map fun (x, r) => (.dataOnly dp x, r)
          | .value => (pLiteral r2).map fun (x, r) => (.dataValue dp x, r)
          | .self => none
          | .min => (pNNI r2).map fun (n, r) =>
              let (x, r') := optP (pDataPrimary f) r; (.dataMin dp n x, r')
          | .max => (pNNI r2).map fun (n, r) =>
              let (x, r') := optP (pDataPrimary f) r; (.dataMax dp n x, r')
          | .exactly => (pNNI r2).map fun (n, r) =>
              let (x, r') := optP (pDataPrimary f) r; (.dataExactly dp n x, r')
        | none =>
          match k with
          | .some => (pPrimary c f r2).map fun (x, r) => (.objSome p x, r)
          | .only => (pPrimary c f r2).map fun (x, r) => (.objOnly p x, r)
          | .value => (pIndividual r2).map fun (x, r) => (.objValue p x, r)
          | .self => some (.objSelf p, r2)
          | .min => (pNNI r2).map fun (n, r) =>
              let (x, r') := optP (pPrimary c f) r; (.objMin p n x, r')
          | .max => (pNNI r2).map fun (n, r) =>
              let (x, r') := optP (pPrimary c f) r; (.objMax p n x, r')
          | .exactly => (pNNI r2).map fun (n, r) =>
              let (x, r') := optP (pPrimary c f) r; (.objExactly p n x, r')
/-- §2.4 `atomic ::= classIRI | '{' individualList '}' | '(' description ')'`. -/
def pAtomic (c : Ctx) : Nat → List Tok → PR Atomic
  | 0, _ => none
  | f + 1, ts =>
    match ts with
    | .lbrace :: r =>
      match listP pIndividual r with
      | some (is, r1) => (tok .rbrace r1).map (.oneOf is, ·)
      | none => none
    | .lparen :: r =>
      match pDescription c f r with
      | some (d, r1) => (tok .rparen r1).map (.paren d, ·)
      | none => none
    | _ => (pIRI ts).map fun (i, r) => (.cls i, r)
end

/-! ## §2.5 Frames and miscellaneous -/

section Frames

variable (c : Ctx) (F : Nat)

/-- The `annotations` written before a non-list piece (`EquivalentTo:` of a datatype,
`DisjointUnionOf:`, `HasKey:`, `SubPropertyChain:`, data `Characteristics:`, misc axioms):
required in the literal reading, optional in the intended one. -/
def pAnnsFor (ts : List Tok) : Option (MAnnotations × List Tok) :=
  match c.reading with
  | .literal => pAnnotations F ts
  | .intended =>
    match pAnnotations F ts with
    | some x => some x
    | none => some ([], ts)

/-- `annotationAnnotatedList`. -/
def pAnnAnnList : List Tok → PR (AnnList MAnnotation) :=
  annListP (pAnnotations F) (fun r0 =>
    match pIRI r0 with
    | some (p, r1) => (pAnnTarget r1).map fun (t, r2) => (MAnnotation.mk [] p t, r2)
    | none => none)

/-- `<NT>AnnotatedList` with the annotations parser at fuel `F`. -/
def pAL {α} (p : List Tok → PR α) : List Tok → PR (AnnList α) := annListP (pAnnotations F) p

/-- §2.5 `datatypeFrame ::= 'Datatype:' Datatype { 'Annotations:' annotationAnnotatedList }
[ 'EquivalentTo:' annotations dataRange ] { 'Annotations:' annotationAnnotatedList }`. -/
def pDatatypeFrame (ts : List Tok) : PR Frame :=
  let annSec (r : List Tok) : PR DatatypeSection :=
    match kw (omn! "Annotations:") r with
    | some r1 => (pAnnAnnList F r1).map fun (l, r2) => (.annotations l, r2)
    | none => none
  match kw (omn! "Datatype:") ts with
  | none => none
  | some r =>
    match pDatatype r with
    | none => none
    | some (d, r1) =>
      let (s1, r2) := many annSec r1
      let (eq, r3) := optP (fun r0 =>
        match kw (omn! "EquivalentTo:") r0 with
        | some q => match pAnnsFor c F q with
          | some (anns, q1) => (pDataRange F q1).map fun (dr, q2) => (DatatypeSection.equivalentTo anns dr, q2)
          | none => none
        | none => none) r2
      let (s2, r4) := many annSec r3
      some (.datatype d (s1 ++ eq.toList ++ s2), r4)

/-- `HasKey:` properties, sorted by typing.  Literal reading: as printed,
`( objectPropertyExpression | dataPropertyExpression ) { objectPropertyExpression |
dataPropertyExpression }` (juxtaposed, no commas).  Intended reading (completion pass, review
NOWLS-9): a comma-separated list, `( objectPropertyExpression | dataPropertyExpression )List`. -/
def pKeyProps (ts : List Tok) : PR (List KeyProp) :=
  let one (r : List Tok) : PR KeyProp :=
    (pOPE r).map fun (p, r') => match p with
      | .iri i => (if c.isDataProp i then KeyProp.data i else KeyProp.obj p, r')
      | .inv _ => (KeyProp.obj p, r')
  match c.reading with
  | .intended => listP one ts
  | .literal =>
    match one ts with
    | some (k, r) => let (ks, r') := many one r; some (k :: ks, r')
    | none => none

/-- One piece of a `classFrame`. -/
def pClassSection : List Tok → PR ClassSection
  | .word k :: r =>
    if k == omn! "Annotations:" then (pAnnAnnList F r).map fun (l, r') => (.annotations l, r')
    else if k == omn! "SubClassOf:" then (pAL F (pDescription c F) r).map fun (l, r') => (.subClassOf l, r')
    else if k == omn! "EquivalentTo:" then (pAL F (pDescription c F) r).map fun (l, r') => (.equivalentTo l, r')
    else if k == omn! "DisjointWith:" then (pAL F (pDescription c F) r).map fun (l, r') => (.disjointWith l, r')
    else if k == omn! "DisjointUnionOf:" then
      match pAnnsFor c F r with
      | some (anns, r1) => (list2P (pDescription c F) r1).map fun (ds, r') => (.disjointUnionOf anns ds, r')
      | none => none
    else if k == omn! "HasKey:" && c.reading == .intended then
      match pAnnsFor c F r with
      | some (anns, r1) => (pKeyProps c r1).map fun (ps, r') => (.hasKey anns ps, r')
      | none => none
    else none
  | _ => none

/-- §2.5 `classFrame ::= 'Class:' classIRI { ... }`. -/
def pClassFrame (ts : List Tok) : PR Frame :=
  match kw (omn! "Class:") ts with
  | some r => match pIRI r with
    | some (ci, r1) => let (ss, r2) := many (pClassSection c F) r1; some (.class ci ss, r2)
    | none => none
  | none => none

/-- §2.5 `objectPropertyCharacteristic`. -/
def pCharacteristic : List Tok → PR Characteristic
  | .word w :: r =>
    if w == omn! "Functional" then some (.functional, r)
    else if w == omn! "InverseFunctional" then some (.inverseFunctional, r)
    else if w == omn! "Reflexive" then some (.reflexive, r)
    else if w == omn! "Irreflexive" then some (.irreflexive, r)
    else if w == omn! "Symmetric" then some (.symmetric, r)
    else if w == omn! "Asymmetric" then some (.asymmetric, r)
    else if w == omn! "Transitive" then some (.transitive, r)
    else none
  | _ => none

/-- One piece of an `objectPropertyFrame`. -/
def pObjectPropertySection : List Tok → PR ObjectPropertySection
  | .word k :: r =>
    if k == omn! "Annotations:" then (pAnnAnnList F r).map fun (l, r') => (.annotations l, r')
    else if k == omn! "Domain:" then (pAL F (pDescription c F) r).map fun (l, r') => (.domain l, r')
    else if k == omn! "Range:" then (pAL F (pDescription c F) r).map fun (l, r') => (.range l, r')
    else if k == omn! "Characteristics:" then (pAL F pCharacteristic r).map fun (l, r') => (.characteristics l, r')
    else if k == omn! "SubPropertyOf:" then (pAL F pOPE r).map fun (l, r') => (.subPropertyOf l, r')
    else if k == omn! "EquivalentTo:" then (pAL F pOPE r).map fun (l, r') => (.equivalentTo l, r')
    else if k == omn! "DisjointWith:" then (pAL F pOPE r).map fun (l, r') => (.disjointWith l, r')
    else if k == omn! "InverseOf:" then (pAL F pOPE r).map fun (l, r') => (.inverseOf l, r')
    else if k == omn! "SubPropertyChain:" then
      match pAnnsFor c F r with
      | some (anns, r1) =>
        match sepBy1 (kw (omn! "o")) pOPE r1 with
        | some (ps, r2) => if 2 ≤ ps.length then some (.subPropertyChain anns ps, r2) else none
        | none => none
      | none => none
    else none
  | _ => none

/-- §2.5 `objectPropertyFrame`. -/
def pObjectPropertyFrame (ts : List Tok) : PR Frame :=
  match kw (omn! "ObjectProperty:") ts with
  | some r => match pIRI r with
    | some (p, r1) => let (ss, r2) := many (pObjectPropertySection c F) r1; some (.objectProperty p ss, r2)
    | none => none
  | none => none

/-- One piece of a `dataPropertyFrame`. -/
def pDataPropertySection : List Tok → PR DataPropertySection
  | .word k :: r =>
    if k == omn! "Annotations:" then (pAnnAnnList F r).map fun (l, r') => (.annotations l, r')
    else if k == omn! "Domain:" then (pAL F (pDescription c F) r).map fun (l, r') => (.domain l, r')
    else if k == omn! "Range:" then (pAL F (pDataRange F) r).map fun (l, r') => (.range l, r')
    else if k == omn! "Characteristics:" then
      match pAnnsFor c F r with
      | some (anns, r1) => (kw (omn! "Functional") r1).map (.characteristics anns, ·)
      | none => none
    else if k == omn! "SubPropertyOf:" then (pAL F pIRI r).map fun (l, r') => (.subPropertyOf l, r')
    else if k == omn! "EquivalentTo:" then (pAL F pIRI r).map fun (l, r') => (.equivalentTo l, r')
    else if k == omn! "DisjointWith:" then (pAL F pIRI r).map fun (l, r') => (.disjointWith l, r')
    else none
  | _ => none

/-- §2.5 `dataPropertyFrame`. -/
def pDataPropertyFrame (ts : List Tok) : PR Frame :=
  match kw (omn! "DataProperty:") ts with
  | some r => match pIRI r with
    | some (p, r1) => let (ss, r2) := many (pDataPropertySection c F) r1; some (.dataProperty p ss, r2)
    | none => none
  | none => none

/-- The `Domain:`, `Range:`, `SubPropertyOf:` pieces of an annotation property. -/
def pAnnPropNonAnn : List Tok → PR AnnotationPropertySection
  | .word k :: r =>
    if k == omn! "Domain:" then (pAL F pIRI r).map fun (l, r') => (.domain l, r')
    else if k == omn! "Range:" then (pAL F pIRI r).map fun (l, r') => (.range l, r')
    else if k == omn! "SubPropertyOf:" then (pAL F pIRI r).map fun (l, r') => (.subPropertyOf l, r')
    else none
  | _ => none

/-- One piece of an `annotationPropertyFrame` (in the literal reading only `Annotations:`). -/
def pAnnotationPropertySection (ts : List Tok) : PR AnnotationPropertySection :=
  match kw (omn! "Annotations:") ts with
  | some r => (pAnnAnnList F r).map fun (l, r') => (.annotations l, r')
  | none => if c.reading == .intended then pAnnPropNonAnn F ts else none

/-- §2.5 `annotationPropertyFrame`. -/
def pAnnotationPropertyFrame (ts : List Tok) : PR Frame :=
  match kw (omn! "AnnotationProperty:") ts with
  | some r => match pIRI r with
    | some (p, r1) => let (ss, r2) := many (pAnnotationPropertySection c F) r1
                      some (.annotationProperty p ss, r2)
    | none => none
  | none => none

/-- §2.5 `fact ::= [ 'not' ] (objectPropertyFact | dataPropertyFact)`. -/
def pFact (ts : List Tok) : PR Fact :=
  let (neg, r) := match kw (omn! "not") ts with
    | some r => (true, r)
    | none => (false, ts)
  match pIRI r with
  | some (p, r1) =>
    if c.isDataProp p then (pLiteral r1).map fun (l, r2) => (.data neg p l, r2)
    else (pIndividual r1).map fun (i, r2) => (.obj neg p i, r2)
  | none => none

/-- One piece of an `individualFrame`. -/
def pIndividualSection : List Tok → PR IndividualSection
  | .word k :: r =>
    if k == omn! "Annotations:" then (pAnnAnnList F r).map fun (l, r') => (.annotations l, r')
    else if k == omn! "Types:" then (pAL F (pDescription c F) r).map fun (l, r') => (.types l, r')
    else if k == omn! "Facts:" then (pAL F (pFact c) r).map fun (l, r') => (.facts l, r')
    else if k == omn! "SameAs:" then (pAL F pIndividual r).map fun (l, r') => (.sameAs l, r')
    else if k == omn! "DifferentFrom:" then (pAL F pIndividual r).map fun (l, r') => (.differentFrom l, r')
    else none
  | _ => none

/-- §2.5 `individualFrame`. -/
def pIndividualFrame (ts : List Tok) : PR Frame :=
  match kw (omn! "Individual:") ts with
  | some r => match pIndividual r with
    | some (i, r1) => let (ss, r2) := many (pIndividualSection c F) r1; some (.individual i ss, r2)
    | none => none
  | none => none

/-- §2.5 `misc`.  For `EquivalentProperties:` and `DisjointProperties:` the first property
decides between `objectProperty2List` and `dataProperty2List`. -/
def pMisc : List Tok → PR Misc
  | .word k :: r =>
    match pAnnsFor c F r with
    | none => none
    | some (anns, r1) =>
      let firstIsData : Bool := match pIRI r1 with
        | some (i, _) => c.isDataProp i
        | none => false
      if k == omn! "EquivalentClasses:" then
        (list2P (pDescription c F) r1).map fun (ds, r2) => (.equivalentClasses anns ds, r2)
      else if k == omn! "DisjointClasses:" then
        (list2P (pDescription c F) r1).map fun (ds, r2) => (.disjointClasses anns ds, r2)
      else if k == omn! "EquivalentProperties:" then
        if firstIsData then (list2P pIRI r1).map fun (ps, r2) => (.equivalentDataProperties anns ps, r2)
        else (list2P pOPE r1).map fun (ps, r2) => (.equivalentObjectProperties anns ps, r2)
      else if k == omn! "DisjointProperties:" then
        if firstIsData then (list2P pIRI r1).map fun (ps, r2) => (.disjointDataProperties anns ps, r2)
        else (list2P pOPE r1).map fun (ps, r2) => (.disjointObjectProperties anns ps, r2)
      else if k == omn! "SameIndividual:" then
        (list2P pIndividual r1).map fun (is, r2) => (.sameIndividual anns is, r2)
      else if k == omn! "DifferentIndividuals:" then
        (list2P pIndividual r1).map fun (is, r2) => (.differentIndividuals anns is, r2)
      else none
  | _ => none

/-- §2.2 `frame`, plus (literal reading only) the subject-less frames. -/
def pFrame (ts : List Tok) : PR Frame :=
  match ts with
  | .word k :: r =>
    if k == omn! "Datatype:" then pDatatypeFrame c F ts
    else if k == omn! "Class:" then pClassFrame c F ts
    else if k == omn! "ObjectProperty:" then pObjectPropertyFrame c F ts
    else if k == omn! "DataProperty:" then pDataPropertyFrame c F ts
    else if k == omn! "AnnotationProperty:" then pAnnotationPropertyFrame c F ts
    else if k == omn! "Individual:" then pIndividualFrame c F ts
    else if c.reading == .literal && k == omn! "HasKey:" then
      match pAnnotations F r with
      | some (anns, r1) => (pKeyProps c r1).map fun (ps, r2) => (.headlessHasKey anns ps, r2)
      | none => none
    else if c.reading == .literal &&
        (k == omn! "Domain:" || k == omn! "Range:" || k == omn! "SubPropertyOf:") then
      (pAnnPropNonAnn F ts).map fun (s, r2) => (.headlessAnnProp s, r2)
    else (pMisc c F ts).map fun (m, r2) => (.misc m, r2)
  | _ => none

/-- §2.2 `ontology ::= 'Ontology:' [ ontologyIRI [ versionIRI ] ] { import } { annotations }
{ frame }`; all tokens must be consumed. -/
def pOntology (ts : List Tok) : Option MOntology :=
  match kw (omn! "Ontology:") ts with
  | none => none
  | some r =>
    let (oi, r1) := optP pIRI r
    let (vi, r2) := match oi with
      | some _ => optP pIRI r1
      | none => (none, r1)
    let (imps, r3) := many (fun q => match kw (omn! "Import:") q with
      | some q1 => pIRI q1
      | none => none) r2
    let (annss, r4) := many (fun q => match kw (omn! "Annotations:") q with
      | some q1 => pAnnAnnList F q1
      | none => none) r3
    let (frames, r5) := many (pFrame c F) r4
    if r5.isEmpty then some ⟨oi, vi, imps, annss, frames⟩ else none

end Frames

/-! ## Documents: prefixes, the first pass (signature from frames), the parse -/

/-- §2.2 `prefixDeclaration ::= 'Prefix:' prefixName fullIRI`. -/
def pPrefixDecl : List Tok → PR (Text × Text)
  | .word k :: .word p :: .fullIRI i :: r =>
    if k == omn! "Prefix:" && isPrefixName p then some ((p, i), r) else none
  | _ => none

/-- Built-in entities (Structural Specification Table 5): `owl:Thing`, `owl:Nothing`, the
top and bottom properties, `rdfs:Literal`, the datatypes of the OWL 2 datatype map and the
built-in annotation properties of §5.5. -/
def builtinSig : Sig where
  classes := [owl (omn! "Thing"), owl (omn! "Nothing")]
  objProps := [owl (omn! "topObjectProperty"), owl (omn! "bottomObjectProperty")]
  dataProps := [owl (omn! "topDataProperty"), owl (omn! "bottomDataProperty")]
  datatypes := [rdfs (omn! "Literal"), rdf (omn! "PlainLiteral"), rdf (omn! "XMLLiteral"),
    owl (omn! "real"), owl (omn! "rational")] ++
    [omn! "decimal", omn! "integer", omn! "nonNegativeInteger", omn! "nonPositiveInteger",
     omn! "positiveInteger", omn! "negativeInteger", omn! "long", omn! "int", omn! "short",
     omn! "byte", omn! "unsignedLong", omn! "unsignedInt", omn! "unsignedShort",
     omn! "unsignedByte", omn! "double", omn! "float", omn! "string", omn! "normalizedString",
     omn! "token", omn! "language", omn! "Name", omn! "NCName", omn! "NMTOKEN", omn! "boolean",
     omn! "hexBinary", omn! "base64Binary", omn! "anyURI", omn! "dateTime",
     omn! "dateTimeStamp"].map xsd
  annProps := [rdfs (omn! "label"), rdfs (omn! "comment"), rdfs (omn! "seeAlso"),
    rdfs (omn! "isDefinedBy"), owl (omn! "deprecated"), owl (omn! "versionInfo"),
    owl (omn! "priorVersion"), owl (omn! "backwardCompatibleWith"),
    owl (omn! "incompatibleWith")]
  individuals := []

/-- First pass: the signature declared by the frames of the document ("using the appropriate
frame instead of declarations", §2.6): every `Class:`, `Datatype:`, `ObjectProperty:`,
`DataProperty:`, `AnnotationProperty:` and `Individual:` keyword followed by an IRI. -/
def frameSig (ps : List (Text × Text)) : List Tok → Sig
  | [] => {}
  | .word k :: rest =>
    let s := frameSig ps rest
    let iri : Option IRI := match pIRI rest with
      | some (i, _) => i.expand ps
      | none => none
    match iri with
    | none => s
    | some i =>
      if k == omn! "Class:" then { s with classes := i :: s.classes }
      else if k == omn! "Datatype:" then { s with datatypes := i :: s.datatypes }
      else if k == omn! "ObjectProperty:" then { s with objProps := i :: s.objProps }
      else if k == omn! "DataProperty:" then { s with dataProps := i :: s.dataProps }
      else if k == omn! "AnnotationProperty:" then { s with annProps := i :: s.annProps }
      else if k == omn! "Individual:" then { s with individuals := i :: s.individuals }
      else s
  | _ :: rest => frameSig ps rest

/-- Parse a token list as an `ontologyDocument`.  `imports` is the signature of the imported
ontologies (a parameter, §4.2 "The transformation needs access to the imported ontologies"). -/
def parseTokens (rd : Reading) (imports : Sig) (ts : List Tok) : Option MDocument :=
  let (pre, r) := many pPrefixDecl ts
  let sig := (frameSig pre r).union (builtinSig.union imports)
  let ctx : Ctx := ⟨rd, pre, sig⟩
  (pOntology ctx (5 * (ts.length + 1)) r).map (⟨pre, ·⟩)

/-- Parse a document text. -/
def parseDocument (rd : Reading) (P : LexParams) (imports : Sig) (t : Text) : Option MDocument :=
  match tokenize P t with
  | some ts => parseTokens rd imports ts
  | none => none

/-- Parse a description on its own (for the examples of §2.4), with a context. -/
def parseDescription (c : Ctx) (P : LexParams) (t : Text) : Option Description :=
  match tokenize P t with
  | some ts =>
    match pDescription c (5 * (ts.length + 1)) ts with
    | some (d, []) => some d
    | _ => none
  | none => none

end Owl2Verify.SemWeb.Full.OwlManchester
