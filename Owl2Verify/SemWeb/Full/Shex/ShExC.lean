import Owl2Verify.SemWeb.Full.Shex.ShExCLex

/-!
  Owl2Verify.SemWeb.Full.Shex.ShExC

  Shape Expressions Language 2.1, Sec. 6: the ShEx Compact syntax (ShExC) as a parser from
  text to the ShExJ abstract syntax of `Syntax.lean`, with the mapping rules that follow
  each production in the document.

  Production numbers `[n]` are those of Sec. 6.  Every production of the section has a
  definition here: the non-terminals in this file, the terminals in `ShExCLex.lean`.

  Modelling notes
  * `P` is a state-and-failure monad over the token list.  Alternatives are tried in the
    order written, except where two alternatives share a prefix and the longer one has to
    come first ([37] and [40]: the multi-element form is tried before the single-element
    one); `<|>` restores the state, so a failed alternative consumes nothing.  Repetitions
    `( ... )*` are greedy.  This is PEG-style recognition of the context-free grammar; the
    grammar's own choice points are all decided by the next token, so the language
    accepted is the language of the grammar (checked on the document's examples).
  * Every recursion through the non-terminals of the nested productions is a structural
    recursion on a fuel argument.  `parseShExC` supplies the fuel `16 * (n + 1)` for n tokens;
    each nesting of a production inside itself consumes a token (a bracket, `NOT`, `OR`,
    ...), and a chain of productions that consume nothing has length below 16.
  * The mapping rules of the document are partial: `shapeExprDecl` of a bare shape reference
    has no place for the label in ShExJ (Observation 36), `[24]` and `[25]` leave the order
    of `nc` and `shapeOrRef` open (Observation 37) and `[44]` has no stated mapping
    (Observation 38).  Each is resolved as stated at its definition and recorded as an
    observation.  A parse that falls into an undefined case fails (`none`).
-/

namespace Owl2Verify.SemWeb.Full.Shex

namespace ShExC

open Terminal

/-! ## The parser monad -/

/-- Parser state: the remaining tokens, the current BASE and the prefix map (the two
    directives change as the document is read).  `printed` selects the reading of
    [49]-[51] exactly as printed (Observation 39) instead of the reading the examples and
    the prose need. -/
structure PState where
  toks : List Tok
  base : Option String := none
  prefixes : List (String × String) := []
  printed : Bool := false

abbrev P := StateT PState Option

def tokNext : P Tok := do
  let s ← get
  match s.toks with
  | [] => failure
  | t :: r =>
    set { s with toks := r }
    pure t

def punct (p : String) : P Unit := do
  let t ← tokNext
  if t == Tok.punct p then pure () else failure

def kw (k : String) : P Unit := do
  let t ← tokNext
  if t == Tok.kw k then pure () else failure

def optP {α : Type} (p : P α) : P (Option α) := (some <$> p) <|> pure none

def manyAux {α : Type} : Nat → P α → P (List α)
  | 0, _ => pure []
  | f + 1, p => (do
      let a ← p
      let r ← manyAux f p
      pure (a :: r)) <|> pure []

/-- `( p )*`, greedy. -/
def manyP {α : Type} (p : P α) : P (List α) := do
  let n := (← get).toks.length + 1
  manyAux n p

/-- `( p )+`. -/
def many1P {α : Type} (p : P α) : P (List α) := do
  let a ← p
  let r ← manyP p
  pure (a :: r)

def eof : P Unit := do
  let s ← get
  if s.toks.isEmpty then pure () else failure

/-! ## Numbers -/

def natOfDigits (cs : Cs) : Nat := cs.foldl (fun a d => a * 10 + (d.toNat - 48)) 0

/-- The value of an INTEGER lexical form `[+-]? [0-9]+`. -/
def intOfLex (s : String) : Int :=
  match s.toList with
  | '-' :: r => -(natOfDigits r : Int)
  | '+' :: r => (natOfDigits r : Int)
  | r => (natOfDigits r : Int)

/-! ## IRIs, labels, literals: [13t], [61]-[65], [16t], [65], [134s]-[138s] -/

/-- A prefix lookup (the prefixes map MUST have a corresponding namespace). -/
def lookupPrefix (p : String) : P String := do
  match (← get).prefixes.lookup p with
  | some ns => pure ns
  | none => failure

/-- Relative IRI resolution against the current BASE (Turtle Sec. 6.3 = RFC 3986 Sec. 5.2). -/
def resolveRef (r : String) : P String := do
  match (← get).base with
  | none => pure r
  | some b => pure (resolveIRI b r)

/-- [137s] prefixedName ::= PNAME_LN | PNAME_NS. -/
def prefixedName : P IRI := do
  match ← tokNext with
  | .pnameLn p l => do
    let ns ← lookupPrefix p
    pure (ns ++ l)
  | .pnameNs p => lookupPrefix p
  | _ => failure

/-- [136s] iri ::= IRIREF | prefixedName. -/
def iri : P IRI :=
  (do
    match ← tokNext with
    | .iriref s => resolveRef s
    | _ => failure) <|> prefixedName

/-- [69] RDF_TYPE and [61] predicate ::= iri | RDF_TYPE.  [69] says "The iri
    http://www.w3.org/1999/02/22-rdf-syntax-ns# is returned", the namespace without `type`;
    `a` is read as rdf:type, as the document's examples need (Observation 52). -/
def predicate : P IRI :=
  iri <|> (do
    match ← tokNext with
    | .rdfType => pure rdf_type
    | _ => failure)

/-- [62] datatype ::= iri. -/
def datatype : P IRI := iri

/-- [138s] blankNode ::= BLANK_NODE_LABEL. -/
def blankNode : P Label := do
  match ← tokNext with
  | .blank s => pure (Label.bnode s)
  | _ => failure

/-- [63] shapeExprLabel ::= iri | blankNode. -/
def shapeExprLabel : P Label := (Label.iri <$> iri) <|> blankNode

/-- [64] tripleExprLabel ::= iri | blankNode. -/
def tripleExprLabel : P Label := (Label.iri <$> iri) <|> blankNode

/-- [16t] numericLiteral ::= INTEGER | DECIMAL | DOUBLE. -/
def numericLiteral : P NumericLiteral := do
  match ← tokNext with
  | .integer s => pure (.integer (intOfLex s))
  | .decimal s => pure (.decimal s)
  | .double s => pure (.double s)
  | _ => failure

/-- A plain string literal `{ value }` (`rdfLiteral` without language and datatype). -/
def plain (s : String) : ObjectLiteral := { value := s }

/-- [135s] string ::= STRING_LITERAL1 | STRING_LITERAL_LONG1 | STRING_LITERAL2 |
    STRING_LITERAL_LONG2 (the lexer yields the unescaped lexical form). -/
def string : P String := do
  match ← tokNext with
  | .str s => pure s
  | _ => failure

/-- [66] langString ::= LANG_STRING_LITERAL1 | ... : lexical form and language tag. -/
def langString : P (String × String) := do
  match ← tokNext with
  | .langStr s t => pure (s, t)
  | _ => failure

/-- [65] rdfLiteral ::= langString | string ("^^" datatype)?.  With a datatype the literal
    carries it; with a language tag it is rdf:langString (ShExJ: `language`); otherwise
    xsd:string (ShExJ: neither member). -/
def rdfLiteral : P ObjectLiteral :=
  (do
    let (s, t) ← langString
    pure { value := s, language := some t }) <|>
  (do
    let s ← string
    let dt ← optP (do punct "^^"; datatype)
    pure { value := s, type := dt })

/-- [134s] booleanLiteral ::= "true" | "false": datatype xsd:boolean. -/
def booleanLiteral : P ObjectLiteral := do
  match ← tokNext with
  | .boolean b => pure { value := if b then "true" else "false", type := some (xsdNs ++ "boolean") }
  | _ => failure

/-- The ShExJ object of a numeric literal: its lexical form and datatype (xsd:integer,
    xsd:decimal, xsd:double; Observation 40 on [20t]). -/
def numericObject : NumericLiteral → ObjectLiteral
  | .integer i => { value := toString i, type := some xsd_integer }
  | .decimal s => { value := s, type := some xsd_decimal }
  | .double s => { value := s, type := some (xsdNs ++ "double") }

/-- [13t] literal ::= rdfLiteral | numericLiteral | booleanLiteral. -/
def literal : P ObjectLiteral :=
  rdfLiteral <|> (do
    match ← tokNext with
    | .integer s => pure { value := s, type := some xsd_integer }
    | .decimal s => pure { value := s, type := some xsd_decimal }
    | .double s => pure { value := s, type := some (xsdNs ++ "double") }
    | _ => failure) <|> booleanLiteral

/-! ## Cardinality, sense flags, semantic actions, annotations: [46], [47], [58]-[60] -/

/-- The `min`/`max` members produced by a cardinality (Observation 41 on the table). -/
abbrev Card := Option Int × Option Int

/-- [46] cardinality ::= '*' | '+' | '?' | REPEAT_RANGE.  `*` is (0, -1), `+` is (1, -1),
    `?` is (0, absent), `{m}` is (m, m), `{m,}` and `{m,*}` are (m, -1), `{m,n}` is (m, n). -/
def cardinality : P Card := do
  match ← tokNext with
  | .punct "*" => pure (some 0, some (-1))
  | .punct "+" => pure (some 1, some (-1))
  | .punct "?" => pure (some 0, none)
  | .repeatRange lo .same => pure (some (lo : Int), some (lo : Int))
  | .repeatRange lo .unbounded => pure (some (lo : Int), some (-1))
  | .repeatRange lo (.upto hi) => pure (some (lo : Int), some (hi : Int))
  | _ => failure

/-- [47] senseFlags ::= '^'. -/
def senseFlags : P Unit := punct "^"

/-- [60] codeDecl ::= '%' iri (CODE | '%') → SemAct { name code? }. -/
def codeDecl : P SemAct := do
  punct "%"
  let name ← iri
  (do
    match ← tokNext with
    | .code s => pure { name := name, code := some s }
    | .punct "%" => pure { name := name, code := none }
    | _ => failure)

/-- [59] semanticActions ::= codeDecl*. -/
def semanticActions : P (List SemAct) := manyP codeDecl

/-- [7] startActions ::= codeDecl+. -/
def startActions : P (List SemAct) := many1P codeDecl

/-- [58] annotation ::= "//" predicate (iri | literal) → Annotation { predicate object }. -/
def annotation : P Annotation := do
  punct "//"
  let p ← predicate
  let o ← (ObjectValue.iri <$> iri) <|> (ObjectValue.literal <$> literal)
  pure { predicate := p, object := o }

/-- [57] include ::= '&' tripleExprLabel → a tripleExprRef. -/
def includeP : P TripleExpr := do
  punct "&"
  let l ← tripleExprLabel
  pure (.ref l)

/-- [23] shapeRef ::= ATPNAME_LN | ATPNAME_NS | '@' shapeExprLabel → a shapeExprRef. -/
def shapeRef : P ShapeExpr :=
  (do
    match ← tokNext with
    | .atPnameLn p l => do
      let ns ← lookupPrefix p
      pure (.ref (Label.iri (ns ++ l)))
    | .atPnameNs p => do
      let ns ← lookupPrefix p
      pure (.ref (Label.iri ns))
    | _ => failure) <|>
  (do
    punct "@"
    let l ← shapeExprLabel
    pure (.ref l))

/-! ## Value sets: [48]-[56] -/

/-- What an exclusion excludes: an IRI, a literal's lexical form, or a language tag. -/
inductive ExclKind where
  | iri | lit | lang
  deriving DecidableEq, Repr

/-- The result of an exclusion production: kind, value, and whether it carried `~`. -/
structure ExclItem where
  kind : ExclKind
  val : String
  stem : Bool

def ExclItem.toExclusion (e : ExclItem) : Exclusion :=
  if e.stem then .stem e.val else .value e.val

/-- `'~'?`. -/
def tildeOpt : P Bool := (do punct "~"; pure true) <|> pure false

/-- LANGTAG as a token: the tag without `@`. -/
def langtagTok : P String := do
  match ← tokNext with
  | .langtag s => pure s
  | _ => failure

/-- A literal that is a plain string (the only literals ShExJ's `STRING` stems and
    exclusions can hold, Observation 42). -/
def plainString (l : ObjectLiteral) : P String :=
  if l.language.isNone && l.type.isNone then pure l.value else failure

/-- The target of an exclusion: `(iri | literal | LANGTAG)`. -/
def exclTarget : P (ExclKind × String) :=
  (do let i ← iri; pure (ExclKind.iri, i)) <|>
  (do let l ← literal; let s ← plainString l; pure (ExclKind.lit, s)) <|>
  (do let t ← langtagTok; pure (ExclKind.lang, t))

/-- [52] iriExclusion ::= '-' iri '~'?. -/
def iriExclusion : P ExclItem := do
  punct "-"
  let i ← iri
  let st ← tildeOpt
  pure ⟨.iri, i, st⟩

/-- [54] literalExclusion ::= '-' literal '~'?. -/
def literalExclusion : P ExclItem := do
  punct "-"
  let l ← literal
  let s ← plainString l
  let st ← tildeOpt
  pure ⟨.lit, s, st⟩

/-- [56] languageExclusion ::= '-' LANGTAG '~'?. -/
def languageExclusion : P ExclItem := do
  punct "-"
  let t ← langtagTok
  let st ← tildeOpt
  pure ⟨.lang, t, st⟩

/-- [50] exclusion ::= '-' (iri | literal | LANGTAG) '~'?, preceded by `'.'` when the
    grammar is read exactly as printed (Observation 39). -/
def exclusion : P ExclItem := do
  if (← get).printed then punct "."
  punct "-"
  let (k, v) ← exclTarget
  let st ← tildeOpt
  pure ⟨k, v, st⟩

/-- The exclusions of an iriRange: [52] iriExclusion*, or as printed [50] exclusion*
    (which must all be IRIs). -/
def iriExclusions : P (List ExclItem) := do
  if (← get).printed then
    let es ← manyP exclusion
    if es.all (fun e => e.kind == .iri) then pure es else failure
  else manyP iriExclusion

/-- [51] iriRange ::= iri ('~' exclusion*)? → the iri, an IriStem, or an IriStemRange. -/
def iriRange : P ValueSetValue := do
  let i ← iri
  match ← optP (punct "~") with
  | none => pure (.objectValue (.iri i))
  | some _ =>
    let es ← iriExclusions
    if es.isEmpty then pure (.iriStem i)
    else pure (.iriStemRange (.stem i) (es.map ExclItem.toExclusion))

/-- [53] literalRange ::= literal ('~' literalExclusion*)? → the literal, a LiteralStem or a
    LiteralStemRange. -/
def literalRange : P ValueSetValue := do
  let l ← literal
  match ← optP (punct "~") with
  | none => pure (.objectValue (.literal l))
  | some _ =>
    let s ← plainString l
    let es ← manyP literalExclusion
    if es.isEmpty then pure (.literalStem s)
    else pure (.literalStemRange (.stem s) (es.map ExclItem.toExclusion))

/-- [55] languageRange ::= LANGTAG ('~' languageExclusion*)? | '@' '~' languageExclusion*
    → Language, LanguageStem, LanguageStemRange; `'@' '~'` gives a LanguageStemRange with
    the empty stem (Observation 43). -/
def languageRange : P ValueSetValue :=
  (do
    let t ← langtagTok
    match ← optP (punct "~") with
    | none => pure (.language t)
    | some _ =>
      let es ← manyP languageExclusion
      if es.isEmpty then pure (.languageStem t)
      else pure (.languageStemRange (.stem t) (es.map ExclItem.toExclusion))) <|>
  (do
    punct "@"
    punct "~"
    let es ← manyP languageExclusion
    pure (.languageStemRange (.stem "") (es.map ExclItem.toExclusion)))

/-- The wildcard range `'.' exclusion+` of [49]: all exclusions must be of one kind; the
    result is an IriStemRange, LiteralStemRange or LanguageStemRange with a Wildcard stem. -/
def wildcardRange : P ValueSetValue := do
  if !(← get).printed then punct "."
  let es ← many1P exclusion
  let k := (es.head?.map (·.kind))
  if !es.all (fun e => some e.kind == k) then failure
  let xs := es.map ExclItem.toExclusion
  match k with
  | some .iri => pure (.iriStemRange .wildcard xs)
  | some .lit => pure (.literalStemRange .wildcard xs)
  | some .lang => pure (.languageStemRange .wildcard xs)
  | none => failure

/-- [49] valueSetValue ::= iriRange | literalRange | languageRange | '.' exclusion+. -/
def valueSetValue : P ValueSetValue :=
  iriRange <|> literalRange <|> languageRange <|> wildcardRange

/-- [48] valueSet ::= '[' valueSetValue* ']'. -/
def valueSet : P (List ValueSetValue) := do
  punct "["
  let vs ← manyP valueSetValue
  punct "]"
  pure vs

/-! ## Node constraints: [24]-[32] -/

/-- [26] nonLiteralKind ::= "IRI" | "BNODE" | "NONLITERAL". -/
def nonLiteralKind : P NodeKind := do
  match ← tokNext with
  | .kw "IRI" => pure .iri
  | .kw "BNODE" => pure .bnode
  | .kw "NONLITERAL" => pure .nonliteral
  | _ => failure

/-- [29] stringLength ::= "LENGTH" | "MINLENGTH" | "MAXLENGTH". -/
def stringLength : P (Int → XsFacet) := do
  match ← tokNext with
  | .kw "LENGTH" => pure .length
  | .kw "MINLENGTH" => pure .minlength
  | .kw "MAXLENGTH" => pure .maxlength
  | _ => failure

/-- INTEGER as a token. -/
def integerTok : P Int := do
  match ← tokNext with
  | .integer s => pure (intOfLex s)
  | _ => failure

/-- [28] stringFacet ::= stringLength INTEGER | REGEXP. -/
def stringFacet : P XsFacet :=
  (do
    let f ← stringLength
    let v ← integerTok
    pure (f v)) <|>
  (do
    match ← tokNext with
    | .regexp p fl => pure (.pattern p (if fl.isEmpty then none else some fl))
    | _ => failure)

/-- [31] numericRange ::= "MININCLUSIVE" | "MINEXCLUSIVE" | "MAXINCLUSIVE" | "MAXEXCLUSIVE". -/
def numericRange : P (NumericLiteral → XsFacet) := do
  match ← tokNext with
  | .kw "MININCLUSIVE" => pure .mininclusive
  | .kw "MINEXCLUSIVE" => pure .minexclusive
  | .kw "MAXINCLUSIVE" => pure .maxinclusive
  | .kw "MAXEXCLUSIVE" => pure .maxexclusive
  | _ => failure

/-- [32] numericLength ::= "TOTALDIGITS" | "FRACTIONDIGITS". -/
def numericLength : P (Int → XsFacet) := do
  match ← tokNext with
  | .kw "TOTALDIGITS" => pure .totaldigits
  | .kw "FRACTIONDIGITS" => pure .fractiondigits
  | _ => failure

/-- [30] numericFacet ::= numericRange numericLiteral | numericLength INTEGER. -/
def numericFacet : P XsFacet :=
  (do
    let f ← numericRange
    let v ← numericLiteral
    pure (f v)) <|>
  (do
    let f ← numericLength
    let v ← integerTok
    pure (f v))

/-- [27] xsFacet ::= stringFacet | numericFacet. -/
def xsFacet : P XsFacet := stringFacet <|> numericFacet

/-- [25] nonLitNodeConstraint ::= nonLiteralKind stringFacet* | stringFacet+. -/
def nonLitNodeConstraint : P NodeConstraint :=
  (do
    let k ← nonLiteralKind
    let fs ← manyP stringFacet
    pure { nodeKind := some k, xsFacets := fs }) <|>
  (do
    let fs ← many1P stringFacet
    pure { xsFacets := fs })

/-- [24] litNodeConstraint ::= "LITERAL" xsFacet* | datatype xsFacet* | valueSet xsFacet* |
    numericFacet+. -/
def litNodeConstraint : P NodeConstraint :=
  (do
    kw "LITERAL"
    let fs ← manyP xsFacet
    pure { nodeKind := some .literal, xsFacets := fs }) <|>
  (do
    let dt ← datatype
    let fs ← manyP xsFacet
    pure { datatype := some dt, xsFacets := fs }) <|>
  (do
    let vs ← valueSet
    let fs ← manyP xsFacet
    pure { values := some vs, xsFacets := fs }) <|>
  (do
    let fs ← many1P numericFacet
    pure { xsFacets := fs })

/-! ## Shapes: the mapping helpers for [12]-[22], [33]-[45] -/

/-- "If the '.' production matches, the result is an empty shape: {"type": "Shape"}." -/
def emptyShape : ShapeExpr := .shape (.mk none none [] none [] [])

/-- Is this the empty shape `{"type": "Shape"}` (used for `valueExpr` of [45])? -/
def isEmptyShape : ShapeExpr → Bool
  | .shape (.mk none none [] none [] []) => true
  | _ => false

/-- [12]/[13]: "If the right shapeAnd matches one or more times, the result is a ShapeOr
    object ...; otherwise the result is the left shapeAnd." -/
def mkOr (a : ShapeExpr) (r : List ShapeExpr) : ShapeExpr :=
  if r.isEmpty then a else .shapeOr none (a :: r)

/-- [14]/[15]: likewise for ShapeAnd. -/
def mkAnd (a : ShapeExpr) (r : List ShapeExpr) : ShapeExpr :=
  if r.isEmpty then a else .shapeAnd none (a :: r)

/-- [18]-[20]: "If the matching production includes both a node constraint nc and a
    shapeOrRef, the result is a ShapeAnd object with shapeExprs containing the list of nc
    and a shapeOrRef" (nc first, Observation 37). -/
def andNC (nc : NodeConstraint) : Option ShapeExpr → ShapeExpr
  | none => .nodeConstraint nc
  | some s => .shapeAnd none [.nodeConstraint nc, s]

/-- [38]: "the result is a OneOf object with expressions containing the first
    groupTripleExpr followed by the ordered list from the second". -/
def mkOneOf (a : TripleExpr) (r : List TripleExpr) : TripleExpr :=
  .oneOf none (a :: r) none none [] []

/-- [42]: likewise EachOf. -/
def mkEachOf (a : TripleExpr) (r : List TripleExpr) : TripleExpr :=
  .eachOf none (a :: r) none none [] []

/-- Assign the id of a labelled declaration or a `$label` to a shape expression.  A bare
    shapeExprRef has no `id` member (Observation 36), so that case is undefined. -/
def ShapeExpr.setId (l : Label) : ShapeExpr → Option ShapeExpr
  | .shapeOr none xs => some (.shapeOr (some l) xs)
  | .shapeAnd none xs => some (.shapeAnd (some l) xs)
  | .shapeNot none x => some (.shapeNot (some l) x)
  | .nodeConstraint nc => if nc.id.isNone then some (.nodeConstraint { nc with id := some l }) else none
  | .shape (.mk none c e x s a) => some (.shape (.mk (some l) c e x s a))
  | _ => none

/-- Assign the id of `$label` to a triple expression (no id yet, not a reference). -/
def TripleExpr.setId (l : Label) : TripleExpr → Option TripleExpr
  | .eachOf none xs mi ma s a => some (.eachOf (some l) xs mi ma s a)
  | .oneOf none xs mi ma s a => some (.oneOf (some l) xs mi ma s a)
  | .tripleConstraint none inv p v mi ma s a => some (.tripleConstraint (some l) inv p v mi ma s a)
  | _ => none

/-- [44] has no stated mapping (Observation 38).  The postfix (cardinality, annotations,
    semantic actions) is merged into an EachOf / OneOf / TripleConstraint that does not
    carry them yet, and otherwise the expression is wrapped in a one-element EachOf. -/
def applyPostfix (e : TripleExpr) (card : Option Card) (anns : List Annotation)
    (acts : List SemAct) : TripleExpr :=
  if card.isNone && anns.isEmpty && acts.isEmpty then e
  else
    let mn := (card.getD (none, none)).1
    let mx := (card.getD (none, none)).2
    match e with
    | .eachOf i xs none none [] [] => .eachOf i xs mn mx acts anns
    | .oneOf i xs none none [] [] => .oneOf i xs mn mx acts anns
    | .tripleConstraint i inv p v none none [] [] => .tripleConstraint i inv p v mn mx acts anns
    | _ => .eachOf none [e] mn mx acts anns

/-- Remove repeated IRIs, keeping the first occurrence of each. -/
def dedupFirst (xs : List IRI) : List IRI :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- [33]: build the Shape from the `(extraPropertySet | "CLOSED")*` items.  `closed` is true
    if CLOSED matched one or more times (else absent); `extra` is the set of IRIs of the
    extraPropertySets, in order of first occurrence. -/
def mkShape (items : List (Option (List IRI))) (te : Option TripleExpr) (acts : List SemAct)
    (anns : List Annotation) : ShapeExpr :=
  let closed := if items.any (fun i => i.isNone) then some true else none
  let extra := dedupFirst (items.filterMap id).flatten
  .shape (.mk none closed extra te acts anns)

/-- [35] extraPropertySet ::= "EXTRA" predicate+. -/
def extraPropertySet : P (List IRI) := do
  kw "EXTRA"
  many1P predicate

/-- One item of `(extraPropertySet | "CLOSED")*`: `some ps` for EXTRA, `none` for CLOSED. -/
def extraOrClosed : P (Option (List IRI)) :=
  (do let ps ← extraPropertySet; pure (some ps)) <|> (do kw "CLOSED"; pure none)

/-! ## The nested productions (mutual, with fuel) -/

mutual
/-- [10] shapeExpression ::= shapeOr. -/
def shapeExpression : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => shapeOr n

/-- [11] inlineShapeExpression ::= inlineShapeOr. -/
def inlineShapeExpression : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => inlineShapeOr n

/-- [12] shapeOr ::= shapeAnd ("OR" shapeAnd)*. -/
def shapeOr : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => do
    let a ← shapeAnd n
    let r ← manyP (do kw "OR"; shapeAnd n)
    pure (mkOr a r)

/-- [13] inlineShapeOr ::= inlineShapeAnd ("OR" inlineShapeAnd)*. -/
def inlineShapeOr : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => do
    let a ← inlineShapeAnd n
    let r ← manyP (do kw "OR"; inlineShapeAnd n)
    pure (mkOr a r)

/-- [14] shapeAnd ::= shapeNot ("AND" shapeNot)*. -/
def shapeAnd : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => do
    let a ← shapeNot n
    let r ← manyP (do kw "AND"; shapeNot n)
    pure (mkAnd a r)

/-- [15] inlineShapeAnd ::= inlineShapeNot ("AND" inlineShapeNot)*. -/
def inlineShapeAnd : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => do
    let a ← inlineShapeNot n
    let r ← manyP (do kw "AND"; inlineShapeNot n)
    pure (mkAnd a r)

/-- [16] shapeNot ::= "NOT"? shapeAtom: "If the left "NOT" matches, the result is a
    ShapeNot object with shapeExpr containing the shapeAtom". -/
def shapeNot : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => do
    let neg ← optP (kw "NOT")
    let a ← shapeAtom n
    pure (if neg.isSome then .shapeNot none a else a)

/-- [17] inlineShapeNot ::= "NOT"? inlineShapeAtom. -/
def inlineShapeNot : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => do
    let neg ← optP (kw "NOT")
    let a ← inlineShapeAtom n
    pure (if neg.isSome then .shapeNot none a else a)

/-- [18] shapeAtom ::= nonLitNodeConstraint shapeOrRef? | litNodeConstraint |
    shapeOrRef nonLitNodeConstraint? | '(' shapeExpression ')' | '.'. -/
def shapeAtom : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 =>
    (do
      let nc ← nonLitNodeConstraint
      let sr ← optP (shapeOrRef n)
      pure (andNC nc sr)) <|>
    (do
      let nc ← litNodeConstraint
      pure (.nodeConstraint nc)) <|>
    (do
      let sr ← shapeOrRef n
      let nc ← optP nonLitNodeConstraint
      pure (match nc with | none => sr | some c => andNC c (some sr))) <|>
    (do
      punct "("
      let e ← shapeExpression n
      punct ")"
      pure e) <|>
    (do
      punct "."
      pure emptyShape)

/-- [19] shapeAtomNoRef ::= nonLitNodeConstraint shapeOrRef? | litNodeConstraint |
    shapeDefinition nonLitNodeConstraint? | '(' shapeExpression ')' | '.'.
    (No production refers to it, Observation 44.) -/
def shapeAtomNoRef : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 =>
    (do
      let nc ← nonLitNodeConstraint
      let sr ← optP (shapeOrRef n)
      pure (andNC nc sr)) <|>
    (do
      let nc ← litNodeConstraint
      pure (.nodeConstraint nc)) <|>
    (do
      let sd ← shapeDefinition n
      let nc ← optP nonLitNodeConstraint
      pure (match nc with | none => sd | some c => andNC c (some sd))) <|>
    (do
      punct "("
      let e ← shapeExpression n
      punct ")"
      pure e) <|>
    (do
      punct "."
      pure emptyShape)

/-- [20] inlineShapeAtom ::= nonLitNodeConstraint inlineShapeOrRef? | litNodeConstraint |
    inlineShapeOrRef nonLitNodeConstraint? | '(' shapeExpression ')' | '.'. -/
def inlineShapeAtom : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 =>
    (do
      let nc ← nonLitNodeConstraint
      let sr ← optP (inlineShapeOrRef n)
      pure (andNC nc sr)) <|>
    (do
      let nc ← litNodeConstraint
      pure (.nodeConstraint nc)) <|>
    (do
      let sr ← inlineShapeOrRef n
      let nc ← optP nonLitNodeConstraint
      pure (match nc with | none => sr | some c => andNC c (some sr))) <|>
    (do
      punct "("
      let e ← shapeExpression n
      punct ")"
      pure e) <|>
    (do
      punct "."
      pure emptyShape)

/-- [21] shapeOrRef ::= shapeDefinition | shapeRef. -/
def shapeOrRef : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => shapeDefinition n <|> shapeRef

/-- [22] inlineShapeOrRef ::= inlineShapeDefinition | shapeRef. -/
def inlineShapeOrRef : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => inlineShapeDefinition n <|> shapeRef

/-- [33] shapeDefinition ::= (extraPropertySet | "CLOSED")* '{' tripleExpression? '}'
    annotation* semanticActions. -/
def shapeDefinition : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => do
    let items ← manyP extraOrClosed
    punct "{"
    let te ← optP (tripleExpression n)
    punct "}"
    let anns ← manyP annotation
    let acts ← semanticActions
    pure (mkShape items te acts anns)

/-- [34] inlineShapeDefinition ::= (extraPropertySet | "CLOSED")* '{' tripleExpression? '}'. -/
def inlineShapeDefinition : Nat → P ShapeExpr
  | 0 => failure
  | n + 1 => do
    let items ← manyP extraOrClosed
    punct "{"
    let te ← optP (tripleExpression n)
    punct "}"
    pure (mkShape items te [] [])

/-- [36] tripleExpression ::= oneOfTripleExpr. -/
def tripleExpression : Nat → P TripleExpr
  | 0 => failure
  | n + 1 => oneOfTripleExpr n

/-- [37] oneOfTripleExpr ::= groupTripleExpr | multiElementOneOf (the longer alternative
    first). -/
def oneOfTripleExpr : Nat → P TripleExpr
  | 0 => failure
  | n + 1 => multiElementOneOf n <|> groupTripleExpr n

/-- [38] multiElementOneOf ::= groupTripleExpr ('|' groupTripleExpr)+. -/
def multiElementOneOf : Nat → P TripleExpr
  | 0 => failure
  | n + 1 => do
    let a ← groupTripleExpr n
    let r ← many1P (do punct "|"; groupTripleExpr n)
    pure (mkOneOf a r)

/-- [40] groupTripleExpr ::= singleElementGroup | multiElementGroup (the longer alternative
    first). -/
def groupTripleExpr : Nat → P TripleExpr
  | 0 => failure
  | n + 1 => multiElementGroup n <|> singleElementGroup n

/-- [41] singleElementGroup ::= unaryTripleExpr ';'?. -/
def singleElementGroup : Nat → P TripleExpr
  | 0 => failure
  | n + 1 => do
    let a ← unaryTripleExpr n
    let _ ← optP (punct ";")
    pure a

/-- [42] multiElementGroup ::= unaryTripleExpr (';' unaryTripleExpr)+ ';'?. -/
def multiElementGroup : Nat → P TripleExpr
  | 0 => failure
  | n + 1 => do
    let a ← unaryTripleExpr n
    let r ← many1P (do punct ";"; unaryTripleExpr n)
    let _ ← optP (punct ";")
    pure (mkEachOf a r)

/-- [43] unaryTripleExpr ::= ('$' tripleExprLabel)? (tripleConstraint | bracketedTripleExpr)
    | include. -/
def unaryTripleExpr : Nat → P TripleExpr
  | 0 => failure
  | n + 1 =>
    (do
      let lbl ← optP (do punct "$"; tripleExprLabel)
      let e ← tripleConstraint n <|> bracketedTripleExpr n
      match lbl with
      | none => pure e
      | some l =>
        match TripleExpr.setId l e with
        | some e' => pure e'
        | none => failure) <|>
    includeP

/-- [44] bracketedTripleExpr ::= '(' tripleExpression ')' cardinality? annotation*
    semanticActions. -/
def bracketedTripleExpr : Nat → P TripleExpr
  | 0 => failure
  | n + 1 => do
    punct "("
    let e ← tripleExpression n
    punct ")"
    let card ← optP cardinality
    let anns ← manyP annotation
    let acts ← semanticActions
    pure (applyPostfix e card anns acts)

/-- [45] tripleConstraint ::= senseFlags? predicate inlineShapeExpression cardinality?
    annotation* semanticActions.  "inverse is true if the senseFlags matched "^"";
    "valueExpr comes from the inlineShapeExpression production. If it is an empty shape
    {"type": "Shape"}, valueExpr is not assigned." -/
def tripleConstraint : Nat → P TripleExpr
  | 0 => failure
  | n + 1 => do
    let inv ← optP senseFlags
    let p ← predicate
    let ve ← inlineShapeExpression n
    let card ← optP cardinality
    let anns ← manyP annotation
    let acts ← semanticActions
    let c := card.getD (none, none)
    pure (.tripleConstraint none (inv.map (fun _ => true)) p
      (if isEmptyShape ve then none else some ve) c.1 c.2 acts anns)
end

/-! ## The document: [1]-[9] -/

/-- [3] baseDecl ::= "BASE" IRIREF: the new base (resolved against the old one). -/
def baseDecl : P Unit := do
  kw "BASE"
  match ← tokNext with
  | .iriref s =>
    let b ← resolveRef s
    modify (fun st => { st with base := some b })
  | _ => failure

/-- [4] prefixDecl ::= "PREFIX" PNAME_NS IRIREF. -/
def prefixDecl : P Unit := do
  kw "PREFIX"
  match ← tokNext with
  | .pnameNs p =>
    match ← tokNext with
    | .iriref s =>
      let ns ← resolveRef s
      modify (fun st => { st with prefixes := (p, ns) :: st.prefixes })
    | _ => failure
  | _ => failure

/-- [4½] importDecl ::= "IMPORT" IRIREF: the imported IRI. -/
def importDecl : P IRI := do
  kw "IMPORT"
  match ← tokNext with
  | .iriref s => resolveRef s
  | _ => failure

/-- A statement of the document, before it is folded into the Schema. -/
inductive Stmt where
  | imp (i : IRI)
  | dir
  | start (se : ShapeExpr)
  | decl (se : ShapeExpr)

/-- [2] directive ::= baseDecl | prefixDecl | importDecl. -/
def directive : P Stmt :=
  (do baseDecl; pure .dir) <|> (do prefixDecl; pure .dir) <|> (Stmt.imp <$> importDecl)

/-- [6] start ::= "start" '=' inlineShapeExpression. -/
def startP (n : Nat) : P Stmt := do
  kw "START"
  punct "="
  let se ← inlineShapeExpression n
  pure (.start se)

/-- [9] shapeExprDecl ::= shapeExprLabel (shapeExpression | "EXTERNAL"): "If the "EXTERNAL"
    keyword is present, shapeExprDecl returns a ShapeExternal object ...; otherwise
    shapeExprDecl returns shapeExpression" (with the label as its `id`). -/
def shapeExprDecl (n : Nat) : P ShapeExpr := do
  let l ← shapeExprLabel
  (do kw "EXTERNAL"; pure (.shapeExternal (some l))) <|>
  (do
    let se ← shapeExpression n
    match ShapeExpr.setId l se with
    | some se' => pure se'
    | none => failure)

/-- [5] notStartAction ::= start | shapeExprDecl. -/
def notStartAction (n : Nat) : P Stmt :=
  startP n <|> (Stmt.decl <$> shapeExprDecl n)

/-- [8] statement ::= directive | notStartAction. -/
def statement (n : Nat) : P Stmt := directive <|> notStartAction n

/-- Fold the statements of a document into the Schema of [1]: "startActs comes from
    startActions; start comes from the start production; shapes come from the
    shapeExprDecl production" (imports from the importDecls).  Two `start` declarations
    have no ShExJ counterpart and are rejected. -/
def buildSchema (acts : List SemAct) (ss : List Stmt) : Option Schema :=
  let starts := ss.filterMap (fun s => match s with | .start e => some e | _ => none)
  if starts.length > 1 then none
  else
    some { startActs := acts
           start := starts.head?
           imports := ss.filterMap (fun s => match s with | .imp i => some i | _ => none)
           shapes := ss.filterMap (fun s => match s with | .decl e => some e | _ => none) }

/-- [1] shexDoc ::= directive* ((notStartAction | startActions) statement*)?. -/
def shexDoc (n : Nat) : P Schema := do
  let d1 ← manyP directive
  let first ← optP ((do let a ← startActions; pure (a, ([] : List Stmt))) <|>
                    (do let s ← notStartAction n; pure (([] : List SemAct), [s])))
  let rest ← manyP (statement n)
  eof
  let (acts, firstStmts) := first.getD ([], [])
  match buildSchema acts (d1 ++ firstStmts ++ rest) with
  | some s => pure s
  | none => failure

/-- Fuel for the nested productions: sixteen levels per token. -/
def fuelFor (toks : List Tok) : Nat := 16 * (toks.length + 1)

/-- Sec. 6: parse a token list with the given initial base, prefixes and grammar reading. -/
def parseTokens (st : PState) : Option Schema :=
  match (shexDoc (fuelFor st.toks)).run st with
  | some (s, _) => some s
  | none => none

/-- Sec. 6: parse a ShExC document into a ShExJ schema (`none` if it is not a ShExC
    document, or falls in a case where the mapping is undefined). -/
def parseShExC (src : String) : Option Schema :=
  match lex src with
  | none => none
  | some toks => parseTokens { toks := toks }

/-- The same with the productions [49]-[51] read exactly as printed (Observation 39). -/
def parseShExCPrinted (src : String) : Option Schema :=
  match lex src with
  | none => none
  | some toks => parseTokens { toks := toks, printed := true }

/-- The same with an initial BASE and prefix map (used for the document's examples, which
    use `ex:` etc. without declaring them). -/
def parseShExCWith (base : Option String) (prefixes : List (String × String)) (src : String) :
    Option Schema :=
  match lex src with
  | none => none
  | some toks => parseTokens { toks := toks, base := base, prefixes := prefixes }

/-! ## Equality of schemas -/

/-- Structural equality of schemas (the abstract syntax has no `DecidableEq`). -/
def Schema.beq (a b : Schema) : Bool :=
  a.startActs == b.startActs && ShapeExpr.beqO a.start b.start && a.imports == b.imports &&
  ShapeExpr.beqL a.shapes b.shapes

end ShExC

end Owl2Verify.SemWeb.Full.Shex
