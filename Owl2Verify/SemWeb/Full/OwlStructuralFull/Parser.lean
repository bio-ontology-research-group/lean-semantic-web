import Owl2Verify.SemWeb.Full.OwlStructuralFull.Restrictions
import Owl2Verify.SemWeb.Full.OwlStructuralFull.Lexical

/-!
# OWL 2 Functional-Style Syntax: tokenisation (§2.2, §2.3) and the grammar (§3.7, Appendix 13)

Part 5 of `Owl2Verify.SemWeb.Full.OwlStructuralFull`: an executable tokeniser following the
seven-step procedure of §2.2 and a recursive-descent parser for every production of the
Appendix 13 grammar, producing the abstract syntax of `Syntax.lean` with abbreviated IRIs and
literal abbreviations expanded (§2.4, §3.7, §5.7).

Two tokenisers are provided. `tokenize` (first version) approximates the regular expressions of
the terminals that the document delegates to other specifications by character classes and
leaves the precise checks to the `LexicalParams` parameters. `tokenizeStd` (completion pass)
implements step 3 exactly: every terminal's regular expression is the transcribed production of
`Lexical.lean` (RFC 3987 `IRI`, SPARQL 2008 `PNAME_NS`, `PNAME_LN`, `BLANK_NODE_LABEL`, RFC 4646
`langtag`), and the longest match over all of them wins. `parseOntologyDocumentStd` combines
`tokenizeStd`, `stdLexicalParams` and the parser. The parser enforces the minimum argument
counts of the grammar (`X X { X }`, `X { X }`) itself (completion pass).
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull

/-! ## Tokens and the tokeniser (§2.2) -/

/-- Regular terminal symbols. Whitespace and comments are "special" terminals that are never
emitted (§2.2 step 4). -/
inductive Token where
  | lparen | rparen | eq | caret2
  /-- `fullIRI` (without the enclosing `<` `>`) -/
  | fullIRI (s : String)
  /-- `prefixName` (ends with `:`) or `abbreviatedIRI` -/
  | pname (s : String)
  /-- `nodeID` (with the leading `_:`) -/
  | nodeID (s : String)
  /-- `quotedString` (unescaped content) -/
  | quoted (s : String)
  /-- `languageTag` (without the leading `@`) -/
  | langTag (s : String)
  /-- `nonNegativeInteger` -/
  | nat (n : Nat)
  /-- a quoted terminal of the grammar such as `'SubClassOf'` -/
  | kw (s : String)
  deriving DecidableEq, Repr

/-- §2.2 "The following characters are called delimiters: = ( ) < > @ ^". -/
def isDelimiter (c : Char) : Bool :=
  c == '=' || c == '(' || c == ')' || c == '<' || c == '>' || c == '@' || c == '^'

/-- §2.2 "whitespace is a nonempty sequence of space (U+20), horizontal tab (U+9), line feed
(U+A), or carriage return (U+D) characters". -/
def isWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Characters of keywords, prefixed names, node IDs and integers (simplified SPARQL
`PN_CHARS` plus `:`). -/
def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.' || c == ':' || 128 ≤ c.toNat

/-- Characters of a language tag (simplified BCP 47). -/
def isLangChar (c : Char) : Bool := c.isAlphanum || c == '-'

/-- The quoted terminal symbols of the grammar (Appendix 13). -/
def keywords : List String :=
  ["Prefix", "Ontology", "Import", "Annotation", "Declaration", "Class", "Datatype",
   "ObjectProperty", "DataProperty", "AnnotationProperty", "NamedIndividual", "ObjectInverseOf",
   "DataIntersectionOf", "DataUnionOf", "DataComplementOf", "DataOneOf", "DatatypeRestriction",
   "ObjectIntersectionOf", "ObjectUnionOf", "ObjectComplementOf", "ObjectOneOf",
   "ObjectSomeValuesFrom", "ObjectAllValuesFrom", "ObjectHasValue", "ObjectHasSelf",
   "ObjectMinCardinality", "ObjectMaxCardinality", "ObjectExactCardinality",
   "DataSomeValuesFrom", "DataAllValuesFrom", "DataHasValue", "DataMinCardinality",
   "DataMaxCardinality", "DataExactCardinality", "SubClassOf", "EquivalentClasses",
   "DisjointClasses", "DisjointUnion", "SubObjectPropertyOf", "ObjectPropertyChain",
   "EquivalentObjectProperties", "DisjointObjectProperties", "ObjectPropertyDomain",
   "ObjectPropertyRange", "InverseObjectProperties", "FunctionalObjectProperty",
   "InverseFunctionalObjectProperty", "ReflexiveObjectProperty", "IrreflexiveObjectProperty",
   "SymmetricObjectProperty", "AsymmetricObjectProperty", "TransitiveObjectProperty",
   "SubDataPropertyOf", "EquivalentDataProperties", "DisjointDataProperties",
   "DataPropertyDomain", "DataPropertyRange", "FunctionalDataProperty", "DatatypeDefinition",
   "HasKey", "SameIndividual", "DifferentIndividuals", "ClassAssertion",
   "ObjectPropertyAssertion", "NegativeObjectPropertyAssertion", "DataPropertyAssertion",
   "NegativeDataPropertyAssertion", "AnnotationAssertion", "SubAnnotationPropertyOf",
   "AnnotationPropertyDomain", "AnnotationPropertyRange"]

/-- Longest prefix whose characters satisfy `p`. -/
def spanChars (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then let r := spanChars p cs; (c :: r.1, r.2) else ([], c :: cs)

/-- Skip one whitespace-or-comment match. §2.2: "a comment is a sequence of characters that
starts with the # (U+23) character and does not contain the line feed (U+A) or carriage return
(U+D) characters." Returns `none` if neither matches. -/
def skipWsComment : List Char → Option (List Char)
  | c :: cs =>
    if isWhitespace c then some (spanChars isWhitespace cs).2
    else if c == '#' then some (spanChars (fun d => d != '\n' && d != '\r') cs).2
    else none
  | [] => none

/-- `quotedString` body: "a finite sequence of characters in which " (U+22) and \ (U+5C) occur
only in pairs of the form \" and \\, enclosed in a pair of " characters" (§2.3). Input starts
after the opening quote; returns the unescaped content and the rest after the closing quote. -/
def lexQuoted : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: '"' :: rest => (lexQuoted rest).map (fun p => ('"' :: p.1, p.2))
  | '\\' :: '\\' :: rest => (lexQuoted rest).map (fun p => ('\\' :: p.1, p.2))
  | '\\' :: _ => none
  | c :: rest => (lexQuoted rest).map (fun p => (c :: p.1, p.2))

/-- Digits to a natural number. -/
def digitsToNat (cs : List Char) : Nat :=
  cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- Classify a maximal run of name characters (§2.2 step 3, longest match): node IDs start with
`_:`, nonnegative integers are all digits, prefixed names contain `:`, everything else must be a
keyword. -/
def classifyName (s : List Char) : Option Token :=
  match s with
  | '_' :: ':' :: _ => some (.nodeID (String.ofList s))
  | _ =>
    if s ≠ [] && s.all Char.isDigit then some (.nat (digitsToNat s))
    else if s.contains ':' then some (.pname (String.ofList s))
    else if keywords.contains (String.ofList s) then some (.kw (String.ofList s))
    else none

/-- One regular token (§2.2 step 3) and whether it ends with a delimiter character. -/
def lexOne : List Char → Option (Token × Bool × List Char)
  | '(' :: r => some (.lparen, true, r)
  | ')' :: r => some (.rparen, true, r)
  | '=' :: r => some (.eq, true, r)
  | '^' :: '^' :: r => some (.caret2, true, r)
  | '<' :: r =>
    let (iri, rest) := spanChars (fun c => c != '>' && c != '<' && !isWhitespace c) r
    match rest with
    | '>' :: r' => some (.fullIRI (String.ofList iri), true, r')
    | _ => none
  | '"' :: r => (lexQuoted r).map (fun p => (.quoted (String.ofList p.1), false, p.2))
  | '@' :: r =>
    let (tag, rest) := spanChars isLangChar r
    if tag.isEmpty then none else some (.langTag (String.ofList tag), false, rest)
  | cs =>
    let (name, rest) := spanChars isNameChar cs
    if name.isEmpty then none else (classifyName name).map (fun t => (t, false, rest))

/-- The tokenisation procedure of §2.2 (steps 2–7). Fuel = input length + 1 (every step consumes
at least one character). `none` = "the input SHOULD be rejected". -/
def tokenizeChars : Nat → List Char → Option (List Token)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, cs =>
    match skipWsComment cs with
    | some rest => tokenizeChars n rest
    | none =>
      match lexOne cs with
      | none => none
      | some (t, endsDelim, rest) =>
        -- step 6: a token not ending with a delimiter must be followed by a delimiter,
        -- whitespace or a comment
        match rest with
        | c :: _ =>
          if !endsDelim && !isDelimiter c && (skipWsComment rest).isNone then none
          else (tokenizeChars n rest).map (t :: ·)
        | [] => some [t]

/-- Tokenise a string (§2.2). First version: the terminals are approximated by character classes
(`isNameChar`, `isLangChar`, anything up to `>` for a full IRI). The exact tokenizer, with the
terminals of SPARQL, BCP 47 and RFC 3987, is `tokenizeStd` below. -/
def tokenize (s : String) : Option (List Token) := tokenizeChars (s.length + 1) s.toList

/-! ## Parser (Appendix 13) -/

/-- Parsing context: the delegated lexical checks and the prefix declarations of the document. -/
structure Ctx where
  lp : LexicalParams
  prefixes : List PrefixDeclaration


/-- Consume one token. -/
def expect (t : Token) : List Token → Option (List Token)
  | t' :: r => if t = t' then some r else none
  | [] => none

/-- Consume `kw '('`. -/
def expectOpen (k : String) (ts : List Token) : Option (List Token) :=
  expect (.kw k) ts >>= expect .lparen

/-- `IRI := fullIRI | abbreviatedIRI` (§2.4), with expansion (§3.7). -/
def pIRI (cx : Ctx) : List Token → Option (IRI × List Token)
  | .fullIRI s :: r => if cx.lp.isAbsoluteIRI s then some (⟨s⟩, r) else none
  | .pname s :: r =>
    if s.toList.getLast? == some ':' then none
    else (expandAbbreviatedIRI cx.lp cx.prefixes s).map (·, r)
  | _ => none

/-- `AnonymousIndividual := nodeID`. -/
def pNodeID (cx : Ctx) : List Token → Option (String × List Token)
  | .nodeID s :: r => if cx.lp.isBlankNodeLabel s then some (s, r) else none
  | _ => none

/-- `Individual := NamedIndividual | AnonymousIndividual`. -/
def pIndividual (cx : Ctx) (ts : List Token) : Option (Individual × List Token) :=
  match pNodeID cx ts with
  | some (n, r) => some (.AnonymousIndividual n, r)
  | none => (pIRI cx ts).map (fun (i, r) => (.NamedIndividual i, r))

/-- `ObjectPropertyExpression := ObjectProperty | InverseObjectProperty`. -/
def pOPE (cx : Ctx) (ts : List Token) : Option (ObjectPropertyExpression × List Token) :=
  match ts with
  | .kw "ObjectInverseOf" :: _ => do
    let r ← expectOpen "ObjectInverseOf" ts
    let (p, r) ← pIRI cx r
    let r ← expect .rparen r
    pure (.ObjectInverseOf p, r)
  | _ => (pIRI cx ts).map (fun (i, r) => (.ObjectProperty i, r))

/-- `Literal := typedLiteral | stringLiteralNoLanguage | stringLiteralWithLanguage` (§5.7),
abbreviations expanded. -/
def pLiteral (cx : Ctx) : List Token → Option (Literal × List Token)
  | .quoted s :: .caret2 :: r => (pIRI cx r).map (fun (dt, r) => (⟨s, dt⟩, r))
  | .quoted s :: .langTag t :: r =>
    if cx.lp.isLangTag t then some ((LiteralSyntax.stringLiteralWithLanguage s t).toLiteral, r)
    else none
  | .quoted s :: r => some ((LiteralSyntax.stringLiteralNoLanguage s).toLiteral, r)
  | _ => none

/-- `nonNegativeInteger`. -/
def pNat : List Token → Option (Nat × List Token)
  | .nat n :: r => some (n, r)
  | _ => none

/-- `{ X }`: zero or more items (fuel = number of tokens). -/
def pMany {α : Type} (p : List Token → Option (α × List Token)) : Nat → List Token → List α × List Token
  | 0, ts => ([], ts)
  | n + 1, ts =>
    match p ts with
    | some (a, r) => let (as, r') := pMany p n r; (a :: as, r')
    | none => ([], ts)

/-- `AnnotationValue := AnonymousIndividual | IRI | Literal`. -/
def pAnnotationValue (cx : Ctx) (ts : List Token) : Option (AnnotationValue × List Token) :=
  match pNodeID cx ts with
  | some (n, r) => some (.anonymous n, r)
  | none => match pLiteral cx ts with
    | some (l, r) => some (.literal l, r)
    | none => (pIRI cx ts).map (fun (i, r) => (.iri i, r))

/-- `AnnotationSubject := IRI | AnonymousIndividual`. -/
def pAnnotationSubject (cx : Ctx) (ts : List Token) : Option (AnnotationSubject × List Token) :=
  match pNodeID cx ts with
  | some (n, r) => some (.anonymous n, r)
  | none => (pIRI cx ts).map (fun (i, r) => (.iri i, r))

mutual
/-- `Annotation := 'Annotation' '(' annotationAnnotations AnnotationProperty AnnotationValue
')'`. -/
def pAnnotation (cx : Ctx) : Nat → List Token → Option (Annotation × List Token)
  | 0, _ => none
  | n + 1, ts => do
    let r ← expectOpen "Annotation" ts
    let (anns, r) := pAnnotations cx n r
    let (p, r) ← pIRI cx r
    let (v, r) ← pAnnotationValue cx r
    let r ← expect .rparen r
    pure (.mk anns p v, r)
termination_by structural x => x
/-- `annotationAnnotations := { Annotation }` / `axiomAnnotations := { Annotation }`. -/
def pAnnotations (cx : Ctx) : Nat → List Token → List Annotation × List Token
  | 0, ts => ([], ts)
  | n + 1, ts =>
    match ts with
    | .kw "Annotation" :: _ =>
      match pAnnotation cx n ts with
      | some (a, r) => let (as, r') := pAnnotations cx n r; (a :: as, r')
      | none => ([], ts)
    | _ => ([], ts)
termination_by structural x => x
end

mutual
/-- `DataRange := Datatype | DataIntersectionOf | DataUnionOf | DataComplementOf | DataOneOf |
DatatypeRestriction` (§7). -/
def pDataRange (cx : Ctx) : Nat → List Token → Option (DataRange × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .kw "DataIntersectionOf" :: .lparen :: r => do
      let (l, r) ← pDataRanges cx n r
      if atLeast2 l then pure (.DataIntersectionOf l, r) else none
    | .kw "DataUnionOf" :: .lparen :: r => do
      let (l, r) ← pDataRanges cx n r
      if atLeast2 l then pure (.DataUnionOf l, r) else none
    | .kw "DataComplementOf" :: .lparen :: r => do
      let (d, r) ← pDataRange cx n r
      let r ← expect .rparen r
      pure (.DataComplementOf d, r)
    | .kw "DataOneOf" :: .lparen :: r => do
      let (l, r) := pMany (pLiteral cx) r.length r
      let r ← expect .rparen r
      if atLeast1 l then pure (.DataOneOf l, r) else none
    | .kw "DatatypeRestriction" :: .lparen :: r => do
      let (dt, r) ← pIRI cx r
      let pair : List Token → Option ((IRI × Literal) × List Token) := fun ts => do
        let (f, r) ← pIRI cx ts
        let (v, r) ← pLiteral cx r
        pure ((f, v), r)
      let (l, r) := pMany pair r.length r
      let r ← expect .rparen r
      if atLeast1 l then pure (.DatatypeRestriction dt l, r) else none
    | _ => (pIRI cx ts).map (fun (i, r) => (.Datatype i, r))
termination_by structural x => x
/-- Data ranges up to and including the closing parenthesis. -/
def pDataRanges (cx : Ctx) : Nat → List Token → Option ((List DataRange) × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .rparen :: r => some ([], r)
    | _ => do
      let (d, r) ← pDataRange cx n ts
      let (l, r) ← pDataRanges cx n r
      pure (d :: l, r)
termination_by structural x => x
end

/-- Items that are either a single IRI or a complex data range, up to the closing parenthesis:
`DataPropertyExpression { DataPropertyExpression } DataRange` is parsed as a list whose last
element is the data range. -/
def pDPEsThenRange (cx : Ctx) (fuel : Nat) (ts : List Token) : Option ((List IRI × DataRange) × List Token) := do
  let (l, r) ← pDataRanges cx fuel ts
  match l.reverse with
  | [] => none
  | d :: ps =>
    let iris := ps.reverse.filterMap (fun | .Datatype i => some i | _ => none)
    if iris.length = ps.length && atLeast1 iris then pure ((iris, d), r) else none

mutual
/-- `ClassExpression` (§8): one alternative per production. -/
def pClassExpression (cx : Ctx) : Nat → List Token → Option (ClassExpression × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .kw "ObjectIntersectionOf" :: .lparen :: r => do
      let (l, r) ← pClassExpressions cx n r
      if atLeast2 l then pure (.ObjectIntersectionOf l, r) else none
    | .kw "ObjectUnionOf" :: .lparen :: r => do
      let (l, r) ← pClassExpressions cx n r
      if atLeast2 l then pure (.ObjectUnionOf l, r) else none
    | .kw "ObjectComplementOf" :: .lparen :: r => do
      let (c, r) ← pClassExpression cx n r
      let r ← expect .rparen r
      pure (.ObjectComplementOf c, r)
    | .kw "ObjectOneOf" :: .lparen :: r => do
      let (l, r) := pMany (pIndividual cx) r.length r
      let r ← expect .rparen r
      if atLeast1 l then pure (.ObjectOneOf l, r) else none
    | .kw "ObjectSomeValuesFrom" :: .lparen :: r => do
      let (p, r) ← pOPE cx r
      let (c, r) ← pClassExpression cx n r
      let r ← expect .rparen r
      pure (.ObjectSomeValuesFrom p c, r)
    | .kw "ObjectAllValuesFrom" :: .lparen :: r => do
      let (p, r) ← pOPE cx r
      let (c, r) ← pClassExpression cx n r
      let r ← expect .rparen r
      pure (.ObjectAllValuesFrom p c, r)
    | .kw "ObjectHasValue" :: .lparen :: r => do
      let (p, r) ← pOPE cx r
      let (a, r) ← pIndividual cx r
      let r ← expect .rparen r
      pure (.ObjectHasValue p a, r)
    | .kw "ObjectHasSelf" :: .lparen :: r => do
      let (p, r) ← pOPE cx r
      let r ← expect .rparen r
      pure (.ObjectHasSelf p, r)
    | .kw "ObjectMinCardinality" :: .lparen :: r => do
      let (k, r) ← pNat r
      let (p, r) ← pOPE cx r
      let (c, r) ← pOptCE cx n r
      pure (.ObjectMinCardinality k p c, r)
    | .kw "ObjectMaxCardinality" :: .lparen :: r => do
      let (k, r) ← pNat r
      let (p, r) ← pOPE cx r
      let (c, r) ← pOptCE cx n r
      pure (.ObjectMaxCardinality k p c, r)
    | .kw "ObjectExactCardinality" :: .lparen :: r => do
      let (k, r) ← pNat r
      let (p, r) ← pOPE cx r
      let (c, r) ← pOptCE cx n r
      pure (.ObjectExactCardinality k p c, r)
    | .kw "DataSomeValuesFrom" :: .lparen :: r => do
      let ((ps, d), r) ← pDPEsThenRange cx n r
      pure (.DataSomeValuesFrom ps d, r)
    | .kw "DataAllValuesFrom" :: .lparen :: r => do
      let ((ps, d), r) ← pDPEsThenRange cx n r
      pure (.DataAllValuesFrom ps d, r)
    | .kw "DataHasValue" :: .lparen :: r => do
      let (p, r) ← pIRI cx r
      let (v, r) ← pLiteral cx r
      let r ← expect .rparen r
      pure (.DataHasValue p v, r)
    | .kw "DataMinCardinality" :: .lparen :: r => do
      let (k, r) ← pNat r
      let (p, r) ← pIRI cx r
      let (d, r) ← pOptDR cx n r
      pure (.DataMinCardinality k p d, r)
    | .kw "DataMaxCardinality" :: .lparen :: r => do
      let (k, r) ← pNat r
      let (p, r) ← pIRI cx r
      let (d, r) ← pOptDR cx n r
      pure (.DataMaxCardinality k p d, r)
    | .kw "DataExactCardinality" :: .lparen :: r => do
      let (k, r) ← pNat r
      let (p, r) ← pIRI cx r
      let (d, r) ← pOptDR cx n r
      pure (.DataExactCardinality k p d, r)
    | _ => (pIRI cx ts).map (fun (i, r) => (.Class i, r))
termination_by structural x => x
/-- Class expressions up to and including the closing parenthesis. -/
def pClassExpressions (cx : Ctx) : Nat → List Token → Option ((List ClassExpression) × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .rparen :: r => some ([], r)
    | _ => do
      let (c, r) ← pClassExpression cx n ts
      let (l, r) ← pClassExpressions cx n r
      pure (c :: l, r)
termination_by structural x => x
/-- `[ ClassExpression ] ')'`. -/
def pOptCE (cx : Ctx) : Nat → List Token → Option ((Option ClassExpression) × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .rparen :: r => some (none, r)
    | _ => do
      let (c, r) ← pClassExpression cx n ts
      let r ← expect .rparen r
      pure (some c, r)
termination_by structural x => x
/-- `[ DataRange ] ')'`. -/
def pOptDR (cx : Ctx) : Nat → List Token → Option ((Option DataRange) × List Token)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .rparen :: r => some (none, r)
    | _ => do
      let (d, r) ← pDataRange cx n ts
      let r ← expect .rparen r
      pure (some d, r)
end

/-- `Entity := 'Class' '(' Class ')' | 'Datatype' '(' Datatype ')' | ...` (§5.8). -/
def pEntity (cx : Ctx) : List Token → Option (Entity × List Token)
  | .kw k :: .lparen :: r =>
    let ty : Option EntityType := match k with
      | "Class" => some .Class | "Datatype" => some .Datatype
      | "ObjectProperty" => some .ObjectProperty | "DataProperty" => some .DataProperty
      | "AnnotationProperty" => some .AnnotationProperty
      | "NamedIndividual" => some .NamedIndividual | _ => none
    do
      let t ← ty
      let (i, r) ← pIRI cx r
      let r ← expect .rparen r
      pure (⟨t, i⟩, r)
  | _ => none

/-- `Axiom` (§9, §10.2, §5.8): one alternative per production of Appendix 13.2. -/
def pAxiom (cx : Ctx) (fuel : Nat) : List Token → Option (Axiom × List Token)
  | .kw k :: .lparen :: r0 => do
    let (a, r) := pAnnotations cx fuel r0
    let ce := pClassExpression cx fuel
    let ces := pClassExpressions cx fuel
    let close := expect .rparen
    match k with
    | "Declaration" => do let (e, r) ← pEntity cx r; let r ← close r; pure (.Declaration a e, r)
    | "SubClassOf" => do
      let (x, r) ← ce r; let (y, r) ← ce r; let r ← close r; pure (.SubClassOf a x y, r)
    | "EquivalentClasses" => do
      let (l, r) ← ces r; if atLeast2 l then pure (.EquivalentClasses a l, r) else none
    | "DisjointClasses" => do
      let (l, r) ← ces r; if atLeast2 l then pure (.DisjointClasses a l, r) else none
    | "DisjointUnion" => do
      let (c, r) ← pIRI cx r; let (l, r) ← ces r
      if atLeast2 l then pure (.DisjointUnion a c l, r) else none
    | "SubObjectPropertyOf" => do
      let (s, r) ← (match r with
        | .kw "ObjectPropertyChain" :: .lparen :: r' => do
          let (l, r') := pMany (pOPE cx) r'.length r'
          let r' ← close r'
          if atLeast2 l then pure (SubObjectPropertyExpression.ObjectPropertyChain l, r')
          else none
        | _ => (pOPE cx r).map (fun (e, r) => (SubObjectPropertyExpression.ope e, r)))
      let (o, r) ← pOPE cx r; let r ← close r; pure (.SubObjectPropertyOf a s o, r)
    | "EquivalentObjectProperties" => do
      let (l, r) := pMany (pOPE cx) r.length r; let r ← close r
      if atLeast2 l then pure (.EquivalentObjectProperties a l, r) else none
    | "DisjointObjectProperties" => do
      let (l, r) := pMany (pOPE cx) r.length r; let r ← close r
      if atLeast2 l then pure (.DisjointObjectProperties a l, r) else none
    | "InverseObjectProperties" => do
      let (x, r) ← pOPE cx r; let (y, r) ← pOPE cx r; let r ← close r
      pure (.InverseObjectProperties a x y, r)
    | "ObjectPropertyDomain" => do
      let (p, r) ← pOPE cx r; let (c, r) ← ce r; let r ← close r
      pure (.ObjectPropertyDomain a p c, r)
    | "ObjectPropertyRange" => do
      let (p, r) ← pOPE cx r; let (c, r) ← ce r; let r ← close r
      pure (.ObjectPropertyRange a p c, r)
    | "FunctionalObjectProperty" => do
      let (p, r) ← pOPE cx r; let r ← close r; pure (.FunctionalObjectProperty a p, r)
    | "InverseFunctionalObjectProperty" => do
      let (p, r) ← pOPE cx r; let r ← close r; pure (.InverseFunctionalObjectProperty a p, r)
    | "ReflexiveObjectProperty" => do
      let (p, r) ← pOPE cx r; let r ← close r; pure (.ReflexiveObjectProperty a p, r)
    | "IrreflexiveObjectProperty" => do
      let (p, r) ← pOPE cx r; let r ← close r; pure (.IrreflexiveObjectProperty a p, r)
    | "SymmetricObjectProperty" => do
      let (p, r) ← pOPE cx r; let r ← close r; pure (.SymmetricObjectProperty a p, r)
    | "AsymmetricObjectProperty" => do
      let (p, r) ← pOPE cx r; let r ← close r; pure (.AsymmetricObjectProperty a p, r)
    | "TransitiveObjectProperty" => do
      let (p, r) ← pOPE cx r; let r ← close r; pure (.TransitiveObjectProperty a p, r)
    | "SubDataPropertyOf" => do
      let (x, r) ← pIRI cx r; let (y, r) ← pIRI cx r; let r ← close r
      pure (.SubDataPropertyOf a x y, r)
    | "EquivalentDataProperties" => do
      let (l, r) := pMany (pIRI cx) r.length r; let r ← close r
      if atLeast2 l then pure (.EquivalentDataProperties a l, r) else none
    | "DisjointDataProperties" => do
      let (l, r) := pMany (pIRI cx) r.length r; let r ← close r
      if atLeast2 l then pure (.DisjointDataProperties a l, r) else none
    | "DataPropertyDomain" => do
      let (p, r) ← pIRI cx r; let (c, r) ← ce r; let r ← close r
      pure (.DataPropertyDomain a p c, r)
    | "DataPropertyRange" => do
      let (p, r) ← pIRI cx r; let (d, r) ← pDataRange cx fuel r; let r ← close r
      pure (.DataPropertyRange a p d, r)
    | "FunctionalDataProperty" => do
      let (p, r) ← pIRI cx r; let r ← close r; pure (.FunctionalDataProperty a p, r)
    | "DatatypeDefinition" => do
      let (dt, r) ← pIRI cx r; let (d, r) ← pDataRange cx fuel r; let r ← close r
      pure (.DatatypeDefinition a dt d, r)
    | "HasKey" => do
      let (c, r) ← ce r
      let r ← expect .lparen r
      let (os, r) := pMany (pOPE cx) r.length r
      let r ← close r
      let r ← expect .lparen r
      let (ds, r) := pMany (pIRI cx) r.length r
      let r ← close r
      let r ← close r
      pure (.HasKey a c os ds, r)
    | "SameIndividual" => do
      let (l, r) := pMany (pIndividual cx) r.length r; let r ← close r
      if atLeast2 l then pure (.SameIndividual a l, r) else none
    | "DifferentIndividuals" => do
      let (l, r) := pMany (pIndividual cx) r.length r; let r ← close r
      if atLeast2 l then pure (.DifferentIndividuals a l, r) else none
    | "ClassAssertion" => do
      let (c, r) ← ce r; let (x, r) ← pIndividual cx r; let r ← close r
      pure (.ClassAssertion a c x, r)
    | "ObjectPropertyAssertion" => do
      let (p, r) ← pOPE cx r; let (x, r) ← pIndividual cx r; let (y, r) ← pIndividual cx r
      let r ← close r; pure (.ObjectPropertyAssertion a p x y, r)
    | "NegativeObjectPropertyAssertion" => do
      let (p, r) ← pOPE cx r; let (x, r) ← pIndividual cx r; let (y, r) ← pIndividual cx r
      let r ← close r; pure (.NegativeObjectPropertyAssertion a p x y, r)
    | "DataPropertyAssertion" => do
      let (p, r) ← pIRI cx r; let (x, r) ← pIndividual cx r; let (v, r) ← pLiteral cx r
      let r ← close r; pure (.DataPropertyAssertion a p x v, r)
    | "NegativeDataPropertyAssertion" => do
      let (p, r) ← pIRI cx r; let (x, r) ← pIndividual cx r; let (v, r) ← pLiteral cx r
      let r ← close r; pure (.NegativeDataPropertyAssertion a p x v, r)
    | "AnnotationAssertion" => do
      let (p, r) ← pIRI cx r; let (s, r) ← pAnnotationSubject cx r
      let (v, r) ← pAnnotationValue cx r; let r ← close r
      pure (.AnnotationAssertion a p s v, r)
    | "SubAnnotationPropertyOf" => do
      let (x, r) ← pIRI cx r; let (y, r) ← pIRI cx r; let r ← close r
      pure (.SubAnnotationPropertyOf a x y, r)
    | "AnnotationPropertyDomain" => do
      let (p, r) ← pIRI cx r; let (u, r) ← pIRI cx r; let r ← close r
      pure (.AnnotationPropertyDomain a p u, r)
    | "AnnotationPropertyRange" => do
      let (p, r) ← pIRI cx r; let (u, r) ← pIRI cx r; let r ← close r
      pure (.AnnotationPropertyRange a p u, r)
    | _ => none
  | _ => none

/-- `prefixDeclaration := 'Prefix' '(' prefixName '=' fullIRI ')'`. -/
def pPrefixDeclaration : List Token → Option (PrefixDeclaration × List Token)
  | .kw "Prefix" :: .lparen :: .pname pn :: .eq :: .fullIRI i :: .rparen :: r =>
    if pn.toList.getLast? == some ':' then some (⟨pn, ⟨i⟩⟩, r) else none
  | _ => none

/-- `Ontology := 'Ontology' '(' [ ontologyIRI [ versionIRI ] ] directlyImportsDocuments
ontologyAnnotations axioms ')'`. -/
def pOntology (cx : Ctx) (ts : List Token) : Option (Ontology × List Token) := do
  let r ← expectOpen "Ontology" ts
  let (oi, r) := match pIRI cx r with | some (i, r) => (some i, r) | none => (none, r)
  let (vi, r) := match oi with
    | some _ => (match pIRI cx r with | some (i, r) => (some i, r) | none => (none, r))
    | none => (none, r)
  let imp : List Token → Option (IRI × List Token) := fun ts => do
    let r ← expectOpen "Import" ts
    let (i, r) ← pIRI cx r
    let r ← expect .rparen r
    pure (i, r)
  let (imps, r) := pMany imp r.length r
  let (anns, r) := pAnnotations cx r.length r
  let (axs, r) := pMany (pAxiom cx r.length) r.length r
  let r ← expect .rparen r
  pure (⟨oi, vi, imps, anns, axs⟩, r)

/-- `ontologyDocument := { prefixDeclaration } Ontology` (§3.7). Rejects documents whose prefix
declarations violate §3.7, and trailing input. First version, on the approximate tokenizer;
`parseOntologyDocumentStd` below uses the exact one. -/
def parseOntologyDocument (lp : LexicalParams) (s : String) : Option OntologyDocument := do
  let ts ← tokenize s
  let (ps, r) := pMany pPrefixDeclaration ts.length ts
  if !prefixDeclarationsOK ps then none else
  let (o, r) ← pOntology ⟨lp, ps⟩ r
  if r.isEmpty then pure ⟨ps, o⟩ else none

/-! ## The exact tokeniser (completion pass)

§2.2 step 1: "For each terminal symbol (including whitespace and comment) mentioned in this
document, a regular expression is created that can recognize the symbol's characters." Step 3:
"All regular expressions are matched to the characters in the input starting from p. Matches are
greedy — that is, if several regular expressions match a portion of the input, a regular
expression with the longest match wins."

`lexCandidates` lists, for every regular terminal, the longest match at the current position
(at most one per terminal; for each quoted terminal of the grammar the match is the terminal
itself). The regular expressions of the borrowed terminals are the transcribed productions of
`Lexical.lean`. Whitespace and comments cannot start with a character that starts another
terminal, so they are tried first (`skipWsComment`). -/

/-- Longest nonempty prefix of `run` that satisfies `p` (0 if none). -/
def longestPrefix (p : List Char → Bool) (run : List Char) : Nat :=
  ((List.range (run.length + 1)).reverse.find? (fun k => decide (0 < k) && p (run.take k))).getD 0

/-- The longest match of each regular terminal at the start of `cs`: (length, token, whether the
match ends with a delimiter character). -/
def lexCandidates (cs : List Char) : List (Nat × Token × Bool) :=
  -- the quoted terminals '(' ')' '=' '^^'
  let punct : List (Nat × Token × Bool) := match cs with
    | '(' :: _ => [(1, .lparen, true)]
    | ')' :: _ => [(1, .rparen, true)]
    | '=' :: _ => [(1, .eq, true)]
    | '^' :: '^' :: _ => [(2, .caret2, true)]
    | _ => []
  -- the quoted keyword terminals ('Ontology', 'SubClassOf', ...): they consist of ASCII letters,
  -- so the longest keyword match is the longest prefix of the letter run that is a keyword
  let letters := (spanChars isALPHA cs).1
  let kws :=
    let k := longestPrefix (fun w => keywords.contains (String.ofList w)) letters
    if k = 0 then [] else [(k, Token.kw (String.ofList (letters.take k)), false)]
  -- nonNegativeInteger := a nonempty finite sequence of digits between 0 and 9
  let digits := (spanChars isDIGIT cs).1
  let nat := if digits.isEmpty then [] else [(digits.length, Token.nat (digitsToNat digits), false)]
  -- quotedString (the first unescaped quote closes it, so the match is unique)
  let quoted := match cs with
    | '"' :: r => match lexQuoted r with
      | some (body, rest) => [(cs.length - rest.length, Token.quoted (String.ofList body), false)]
      | none => []
    | _ => []
  -- languageTag := @ followed by a langtag (langtag characters are letters, digits and '-')
  let lang := match cs with
    | '@' :: r =>
      let k := longestPrefix matchLangtag (spanChars (fun c => isAlphanum c || c == '-') r).1
      if k = 0 then [] else [(k + 1, Token.langTag (String.ofList (r.take k)), false)]
    | _ => []
  -- nodeID, prefixName, abbreviatedIRI: their characters are PN_CHARS, '.' and ':'
  let nameRun := (spanChars (fun c => isPN_CHARS c || c == '.' || c == ':') cs).1
  let node :=
    let k := longestPrefix matchBLANK_NODE_LABEL nameRun
    if k = 0 then [] else [(k, Token.nodeID (String.ofList (nameRun.take k)), false)]
  let pname :=
    let k := longestPrefix (fun s => matchPNAME_NS s || matchPNAME_LN s) nameRun
    if k = 0 then [] else [(k, Token.pname (String.ofList (nameRun.take k)), false)]
  -- fullIRI: '<' IRI '>'; '>' cannot occur in an RFC 3987 IRI, so the first '>' closes it
  let iri := match cs with
    | '<' :: r => match splitAtFirst '>' r with
      | some (body, _) =>
        if matchIRI body then [(body.length + 2, Token.fullIRI (String.ofList body), true)] else []
      | none => []
    | _ => []
  punct ++ kws ++ nat ++ quoted ++ lang ++ node ++ pname ++ iri

/-- §2.2 step 3 – 5: the longest match wins (the document states that ties cannot occur). -/
def lexOneStd (cs : List Char) : Option (Token × Bool × List Char) :=
  match (lexCandidates cs).foldl (fun best c => match best with
      | none => some c
      | some b => if b.1 < c.1 then some c else some b) none with
  | none => none
  | some (k, t, d) => some (t, d, cs.drop k)

/-- The tokenisation procedure of §2.2 with the exact regular expressions (steps 2 – 7). Fuel =
input length + 1. `none` = "the input SHOULD be rejected". -/
def tokenizeCharsStd : Nat → List Char → Option (List Token)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, cs =>
    match skipWsComment cs with
    | some rest => tokenizeCharsStd n rest
    | none =>
      match lexOneStd cs with
      | none => none
      | some (t, endsDelim, rest) =>
        match rest with
        | c :: _ =>
          if !endsDelim && !isDelimiter c && (skipWsComment rest).isNone then none
          else (tokenizeCharsStd n rest).map (t :: ·)
        | [] => some [t]

/-- Tokenise a string with the exact regular expressions (§2.2). -/
def tokenizeStd (s : String) : Option (List Token) := tokenizeCharsStd (s.length + 1) s.toList

/-- `ontologyDocument := { prefixDeclaration } Ontology` with the exact tokeniser and the
transcribed lexical productions (`stdLexicalParams`). -/
def parseOntologyDocumentStd (s : String) : Option OntologyDocument := do
  let ts ← tokenizeStd s
  let (ps, r) := pMany pPrefixDeclaration ts.length ts
  if !prefixDeclarationsOK ps then none else
  let (o, r) ← pOntology ⟨stdLexicalParams, ps⟩ r
  if r.isEmpty then pure ⟨ps, o⟩ else none

end Owl2Verify.SemWeb.Full.OwlStructuralFull
