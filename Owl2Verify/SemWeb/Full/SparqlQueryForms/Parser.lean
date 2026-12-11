import Owl2Verify.SemWeb.Full.SparqlQueryForms.Syntax

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Parser

  A recursive-descent parser for the query part of the SPARQL 1.1 grammar (19.8, rules
  [1], [2], [4]-[28], [53]-[138]; the update rules [3], [29]-[52] belong to SPARQL 1.1
  Update and are not parsed). Each grammar rule is one function, named after the rule.
  The section 4 abbreviations are expanded while parsing (with `expandTSS`), so the result
  is the abstract syntax of `Syntax.lean` with full IRIs, typed literals and triple
  patterns.

  * 19.8 note 4 says the grammar is LL(1) with the upper-case rules as terminals: every
    choice below looks at the next token only, except `GroupCondition`/`OrderCondition`
    loops, which look at one token to decide whether another condition follows.
  * Recursion is bounded by a fuel argument (the nesting depth plus the number of list
    items in one rule application); `parseQuery` starts with 2000.
  * The well-formedness conditions stated in prose (19.5, 19.8 notes 11-15, 5.1.1, 10.1,
    11, 11.4) are not enforced here; they are predicates in `Rules.lean`.

  The module also contains a reader for the RDF data of the examples ("This document uses
  the Turtle data format", 1.2.2): `@prefix` directives and triple statements, reusing the
  tokenizer and the TriplesSameSubject rule with blank nodes read as constants. This is a
  test harness, not a translation of Turtle.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-- Parser state: remaining tokens, prologue in effect, next fresh blank node number, and
how blank nodes are read. -/
structure PState where
  toks : List Token
  pr : Prologue
  bn : Nat
  bm : BNodeMode

/-- The parser monad. -/
abbrev PM := StateT PState (Except Str)

/-- The next token. -/
def peekTok : PM (Option Token) := do return (← get).toks.head?

/-- The token after the next one. -/
def peekTok2 : PM (Option Token) := do return ((← get).toks.drop 1).head?

/-- Consume the next token. -/
def nextTok : PM Token := do
  let s ← get
  match s.toks with
  | t :: r => set { s with toks := r }; return t
  | [] => throw k!"unexpected end of input"

/-- Is the next token the keyword `k`? -/
def atKw (k : Str) : PM Bool := do
  return match (← peekTok) with
    | some t => t.kind == .kw k
    | none => false

/-- Is the next token the punctuation `p`? -/
def atP (p : Str) : PM Bool := do
  return match (← peekTok) with
    | some t => t.kind == .punct p
    | none => false

/-- Is the next token of kind `k`? -/
def atKind (k : TokKind) : PM Bool := do
  return match (← peekTok) with
    | some t => t.kind == k
    | none => false

/-- Consume keyword `k` or fail. -/
def expectKw (k : Str) : PM Unit := do
  let t ← nextTok
  if t.kind == .kw k then pure () else throw (k!"expected " ++ k ++ k!" at " ++ t.text)

/-- Consume punctuation `p` or fail. -/
def expectP (p : Str) : PM Unit := do
  let t ← nextTok
  if t.kind == .punct p then pure () else throw (k!"expected " ++ p ++ k!" at " ++ t.text)

/-- Consume keyword `k` if present. -/
def optKw (k : Str) : PM Bool := do
  if ← atKw k then let _ ← nextTok; return true else return false

/-- Consume punctuation `p` if present. -/
def optP (p : Str) : PM Bool := do
  if ← atP p then let _ ← nextTok; return true else return false

/-- [108] Var ::= VAR1 | VAR2. 4.1.3 "the "?" or "$" is not part of the variable name". -/
def isVarTok (t : Token) : Bool := t.kind == .VAR1 || t.kind == .VAR2

def pVar : PM Var := do
  let t ← nextTok
  if isVarTok t then return t.text.drop 1 else throw (k!"expected variable at " ++ t.text)

/-- [136] iri ::= IRIREF | PrefixedName; [137] PrefixedName ::= PNAME_LN | PNAME_NS. -/
def isIriTok (t : Token) : Bool :=
  t.kind == .IRIREF || t.kind == .PNAME_LN || t.kind == .PNAME_NS

/-- The surface form of an iri token. -/
def iriSOf (t : Token) : IriS :=
  if t.kind == .IRIREF then .ref (iriRefValue t.text)
  else let (p, l) := pnameParts t.text; .pname p l

/-- Run an `Except` computation inside the parser. -/
def liftE {α} (e : Except Str α) : PM α := match e with
  | .ok a => pure a
  | .error m => throw m

/-- [136] iri, expanded with the prologue in effect. -/
def pIri : PM IRI := do
  let t ← nextTok
  if isIriTok t then liftE ((← get).pr.expandIri (iriSOf t))
  else throw (k!"expected iri at " ++ t.text)

/-- Is the token a [135] String? -/
def isStringTok (t : Token) : Bool :=
  t.kind == .STRING_LITERAL1 || t.kind == .STRING_LITERAL2 ||
  t.kind == .STRING_LITERAL_LONG1 || t.kind == .STRING_LITERAL_LONG2

/-- [130] NumericLiteral tokens and their kind. -/
def numKindOf : TokKind → Option NumKind
  | .INTEGER | .INTEGER_POSITIVE | .INTEGER_NEGATIVE => some .integer
  | .DECIMAL | .DECIMAL_POSITIVE | .DECIMAL_NEGATIVE => some .decimal
  | .DOUBLE | .DOUBLE_POSITIVE | .DOUBLE_NEGATIVE => some .double
  | _ => none

/-- Signed numeric literal tokens ([132], [133]). -/
def isSignedNum : TokKind → Bool
  | .INTEGER_POSITIVE | .INTEGER_NEGATIVE | .DECIMAL_POSITIVE | .DECIMAL_NEGATIVE
  | .DOUBLE_POSITIVE | .DOUBLE_NEGATIVE => true
  | _ => false

/-- [129] RDFLiteral ::= String ( LANGTAG | ( '^^' iri ) )? (after the String token). -/
def pRDFLiteralRest (t : Token) : PM TermS := do
  let lex ← match stringValue t.kind t.text with
    | some v => pure v
    | none => throw k!"bad string escape"
  match (← peekTok) with
  | some l =>
    if l.kind == .LANGTAG then let _ ← nextTok; return .lit lex (some (l.text.drop 1)) none
    else if l.kind == .punct k!"^^" then
      let _ ← nextTok
      let d ← nextTok
      if isIriTok d then return .lit lex none (some (iriSOf d))
      else throw k!"expected datatype iri"
    else return .lit lex none none
  | none => return .lit lex none none

/-- [106] VarOrTerm ::= Var | GraphTerm, [109] GraphTerm ::= iri | RDFLiteral |
NumericLiteral | BooleanLiteral | BlankNode | NIL. `none` if the next token cannot start
a VarOrTerm (nothing consumed). -/
def pVarOrTermS? : PM (Option TermS) := do
  match (← peekTok) with
  | none => return none
  | some t =>
    if isVarTok t then let _ ← nextTok; return some (.var (t.text.drop 1))
    else if isIriTok t then let _ ← nextTok; return some (.iri (iriSOf t))
    else if isStringTok t then let _ ← nextTok; return some (← pRDFLiteralRest t)
    else match numKindOf t.kind with
      | some k => let _ ← nextTok; return some (.num k t.text)
      | none =>
        if t.kind == .kw k!"true" || t.kind == .kw k!"false" then
          let _ ← nextTok; return some (.bool t.text)
        else if t.kind == .BLANK_NODE_LABEL then
          let _ ← nextTok; return some (.bnode (t.text.drop 2))
        else if t.kind == .ANON then let _ ← nextTok; return some .anon
        else if t.kind == .NIL then let _ ← nextTok; return some .nil
        else return none

/-- Expand a surface term with the parser state (allocating a blank node for ANON). -/
def expandTermS (t : TermS) : PM TV := do
  let s ← get
  let (tv, n) ← liftE (t.expand s.pr s.bm s.bn)
  set { s with bn := n }
  return tv

/-- Expand a TriplesSameSubject with the parser state (section 4). -/
def expandTriples (t : TriplesSS) : PM (List PTriple) := do
  let s ← get
  let (ts, n) ← liftE (expandTSS ⟨s.pr, s.bm⟩ t s.bn)
  set { s with bn := n }
  return ts

/-- [96] PathOneInPropertySet ::= iri | 'a' | '^' ( iri | 'a' ) -/
def pPathOne : PM (Bool × Option IriS) := do
  let inv ← optP k!"^"
  let t ← nextTok
  if t.kind == .kw k!"a" then return (inv, none)
  else if isIriTok t then return (inv, some (iriSOf t))
  else throw k!"expected iri in negated property set"

/-- Does a token start a [88] Path? (iri, 'a', '!', '(', '^') -/
def startsPath (t : Token) : Bool :=
  isIriTok t || t.kind == .kw k!"a" || t.kind == .punct k!"!" || t.kind == .punct k!"(" ||
  t.kind == .punct k!"^"

/-- Does a token start a GraphPatternNotTriples ([56]) or a group? -/
def startsGPNT (t : Token) : Bool :=
  t.kind == .punct k!"{" || t.kind == .kw k!"OPTIONAL" || t.kind == .kw k!"MINUS" ||
  t.kind == .kw k!"GRAPH" || t.kind == .kw k!"SERVICE" || t.kind == .kw k!"FILTER" ||
  t.kind == .kw k!"BIND" || t.kind == .kw k!"VALUES"

/-- Built-in calls with a fixed argument list '(' Expression (',' Expression)* ')': name
and (minimum, maximum) number of arguments ([121]-[124]). -/
def builtinArity (k : Str) : Option (Nat × Nat) :=
  if [k!"STR", k!"LANG", k!"DATATYPE", k!"IRI", k!"URI", k!"ABS", k!"CEIL", k!"FLOOR",
      k!"ROUND", k!"STRLEN", k!"UCASE", k!"LCASE", k!"ENCODE_FOR_URI", k!"YEAR", k!"MONTH",
      k!"DAY", k!"HOURS", k!"MINUTES", k!"SECONDS", k!"TIMEZONE", k!"TZ", k!"MD5", k!"SHA1",
      k!"SHA256", k!"SHA384", k!"SHA512", k!"isIRI", k!"isURI", k!"isBLANK", k!"isLITERAL",
      k!"isNUMERIC"].contains k then some (1, 1)
  else if [k!"LANGMATCHES", k!"CONTAINS", k!"STRSTARTS", k!"STRENDS", k!"STRBEFORE",
      k!"STRAFTER", k!"STRLANG", k!"STRDT", k!"sameTerm"].contains k then some (2, 2)
  else if k == k!"IF" then some (3, 3)
  else if k == k!"REGEX" || k == k!"SUBSTR" then some (2, 3)
  else if k == k!"REPLACE" then some (3, 4)
  else none

/-- Keywords of [121] that take NIL: 'RAND' NIL | 'NOW' NIL | 'UUID' NIL | 'STRUUID' NIL. -/
def nilBuiltins : List Str := [k!"RAND", k!"NOW", k!"UUID", k!"STRUUID"]

/-- [127] aggregate keywords. -/
def aggKeywords : List Str := [k!"COUNT", k!"SUM", k!"MIN", k!"MAX", k!"AVG", k!"SAMPLE",
  k!"GROUP_CONCAT"]

/-- Does a token start a [121] BuiltInCall? -/
def startsBuiltin (t : Token) : Bool :=
  match t.kind with
  | .kw k => (builtinArity k).isSome || nilBuiltins.contains k || aggKeywords.contains k ||
      [k!"BOUND", k!"BNODE", k!"CONCAT", k!"COALESCE", k!"EXISTS", k!"NOT"].contains k
  | _ => false

/-- [107] VarOrIri ::= Var | iri -/
def pVarOrIri : PM TV := do
  match (← peekTok) with
  | some t =>
    if isVarTok t then return .var (← pVar) else return .term (.iri (← pIri))
  | none => throw k!"expected VarOrIri"

/-- [25] LimitOffsetClauses ::= LimitClause OffsetClause? | OffsetClause LimitClause?
[26] LimitClause ::= 'LIMIT' INTEGER; [27] OffsetClause ::= 'OFFSET' INTEGER -/
def pLimitOffset : PM (Option Nat × Option Nat) := do
  let num : PM Nat := do
    let t ← nextTok
    if t.kind == .INTEGER then
      match digitsVal t.text with
      | some v => pure v
      | none => throw k!"bad integer"
    else throw k!"expected INTEGER"
  if ← optKw k!"LIMIT" then
    let l ← num
    let o ← if ← optKw k!"OFFSET" then some <$> num else pure none
    return (some l, o)
  else if ← optKw k!"OFFSET" then
    let o ← num
    let l ← if ← optKw k!"LIMIT" then some <$> num else pure none
    return (l, some o)
  else return (none, none)

mutual


/-- [53] GroupGraphPattern ::= '{' ( SubSelect | GroupGraphPatternSub ) '}' -/
def pGroupGraphPattern : Nat → PM GGP
  | 0 => throw k!"fuel"
  | n + 1 => do
    expectP k!"{"
    if ← atKw k!"SELECT" then
      let q ← pSubSelect n
      expectP k!"}"
      return .sub q
    else
      let els ← pGGPSub n
      expectP k!"}"
      return .group els

/-- [54] GroupGraphPatternSub ::= TriplesBlock? ( GraphPatternNotTriples '.'? TriplesBlock? )*
The elements in lexical order; each TriplesBlock becomes one `Elem.triples`. -/
def pGGPSub : Nat → PM (List Elem)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | none => throw k!"unterminated group"
    | some t =>
      if t.kind == .punct k!"}" then return []
      else if startsGPNT t then
        let e ← pGraphPatternNotTriples n
        let _ ← optP k!"."
        return e :: (← pGGPSub n)
      else
        let ts ← pTriplesBlock n
        return .triples ts :: (← pGGPSub n)

/-- [55] TriplesBlock ::= TriplesSameSubjectPath ( '.' TriplesBlock? )? -/
def pTriplesBlock : Nat → PM (List PTriple)
  | 0 => throw k!"fuel"
  | n + 1 => do
    let ts ← pTriplesSameSubject true n
    if ← optP k!"." then
      match (← peekTok) with
      | some t =>
        if t.kind == .punct k!"}" || startsGPNT t then return ts
        else return ts ++ (← pTriplesBlock n)
      | none => return ts
    else return ts

/-- [56] GraphPatternNotTriples ::= GroupOrUnionGraphPattern | OptionalGraphPattern |
MinusGraphPattern | GraphGraphPattern | ServiceGraphPattern | Filter | Bind | InlineData -/
def pGraphPatternNotTriples : Nat → PM Elem
  | 0 => throw k!"fuel"
  | n + 1 => do
    let t ← nextTok
    if t.kind == .punct k!"{" then
      -- [67] GroupOrUnionGraphPattern ::= GroupGraphPattern ( 'UNION' GroupGraphPattern )*
      modify fun s => { s with toks := t :: s.toks }
      let g ← pGroupGraphPattern n
      let rest ← pUnionRest n
      return .union (g :: rest)
    else if t.kind == .kw k!"OPTIONAL" then return .optional (← pGroupGraphPattern n)
    else if t.kind == .kw k!"MINUS" then return .minus (← pGroupGraphPattern n)
    else if t.kind == .kw k!"GRAPH" then
      let g ← pVarOrIri
      return .graph g (← pGroupGraphPattern n)
    else if t.kind == .kw k!"SERVICE" then
      let silent ← optKw k!"SILENT"
      let g ← pVarOrIri
      return .service silent g (← pGroupGraphPattern n)
    else if t.kind == .kw k!"FILTER" then return .filter (← pConstraint n)
    else if t.kind == .kw k!"BIND" then
      -- [60] Bind ::= 'BIND' '(' Expression 'AS' Var ')'
      expectP k!"("
      let e ← pExpression n
      expectKw k!"AS"
      let v ← pVar
      expectP k!")"
      return .bind e v
    else if t.kind == .kw k!"VALUES" then
      let (vs, rows) ← pDataBlock n
      return .values vs rows
    else throw (k!"unexpected " ++ t.text)

/-- The ( 'UNION' GroupGraphPattern )* tail of [67]. -/
def pUnionRest : Nat → PM (List GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optKw k!"UNION" then
      let g ← pGroupGraphPattern n
      return g :: (← pUnionRest n)
    else return []

/-- [62] DataBlock ::= InlineDataOneVar | InlineDataFull
[63] InlineDataOneVar ::= Var '{' DataBlockValue* '}'
[64] InlineDataFull ::= ( NIL | '(' Var* ')' ) '{' ( '(' DataBlockValue* ')' | NIL )* '}' -/
def pDataBlock : Nat → PM (List Var × List (List (Option Term)))
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if isVarTok t then
        let v ← pVar
        expectP k!"{"
        let vals ← pDataBlockValues n
        expectP k!"}"
        return ([v], vals.map fun x => [x])
      else if t.kind == .NIL then
        let _ ← nextTok
        expectP k!"{"
        let rows ← pDataRows n
        expectP k!"}"
        return ([], rows)
      else
        expectP k!"("
        let vs ← pVarList n
        expectP k!"{"
        let rows ← pDataRows n
        expectP k!"}"
        return (vs, rows)
    | none => throw k!"expected DataBlock"

/-- Var* up to ')'. -/
def pVarList : Nat → PM (List Var)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!")" then return []
    else let v ← pVar; return v :: (← pVarList n)

/-- ( '(' DataBlockValue* ')' | NIL )* up to '}'. -/
def pDataRows : Nat → PM (List (List (Option Term)))
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← atP k!"}" then return []
    else if ← atKind .NIL then let _ ← nextTok; return [] :: (← pDataRows n)
    else
      expectP k!"("
      let vals ← pDataBlockValues n
      expectP k!")"
      return vals :: (← pDataRows n)

/-- DataBlockValue* up to ')' or '}'. [65] DataBlockValue ::= iri | RDFLiteral |
NumericLiteral | BooleanLiteral | 'UNDEF' (UNDEF is `none`). -/
def pDataBlockValues : Nat → PM (List (Option Term))
  | 0 => throw k!"fuel"
  | n + 1 => do
    if (← atP k!")") || (← atP k!"}") then return []
    else if ← optKw k!"UNDEF" then return none :: (← pDataBlockValues n)
    else
      match ← pVarOrTermS? with
      | some ts =>
        match ts with
        | .var _ | .bnode _ | .anon | .nil => throw k!"not a DataBlockValue"
        | _ =>
          match ← expandTermS ts with
          | .term tm => return some tm :: (← pDataBlockValues n)
          | .var _ => throw k!"not a DataBlockValue"
      | none => throw k!"expected DataBlockValue"

/-- [75] TriplesSameSubject ::= VarOrTerm PropertyListNotEmpty | TriplesNode PropertyList
and [81] TriplesSameSubjectPath (when `path` is true), expanded by section 4. -/
def pTriplesSameSubject (path : Bool) : Nat → PM (List PTriple)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | none => throw k!"expected triples"
    | some t =>
      if t.kind == .punct k!"(" || t.kind == .punct k!"[" then
        let subj ← pTriplesNode path n
        let pl ← if (← atP k!".") || (← atP k!"}") || (← atP k!"]") then pure []
                 else pPropertyListNotEmpty path n
        expandTriples ⟨subj, pl⟩
      else
        match ← pVarOrTermS? with
        | some ts =>
          let pl ← pPropertyListNotEmpty path n
          expandTriples ⟨.term ts, pl⟩
        | none => throw (k!"unexpected " ++ t.text)

/-- [98] TriplesNode ::= Collection | BlankNodePropertyList,
[102] Collection ::= '(' GraphNode+ ')', [99] BlankNodePropertyList ::= '['
PropertyListNotEmpty ']' (and the Path variants [100], [101], [103]). -/
def pTriplesNode (path : Bool) : Nat → PM NodeS
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!"(" then
      let items ← pGraphNodes path n
      expectP k!")"
      if items.isEmpty then throw k!"empty collection" else return .coll items
    else
      expectP k!"["
      let pl ← pPropertyListNotEmpty path n
      expectP k!"]"
      return .bprops pl

/-- GraphNode+ up to ')'. -/
def pGraphNodes (path : Bool) : Nat → PM (List NodeS)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← atP k!")" then return []
    else let g ← pGraphNode path n; return g :: (← pGraphNodes path n)

/-- [104] GraphNode ::= VarOrTerm | TriplesNode (and [105] GraphNodePath). -/
def pGraphNode (path : Bool) : Nat → PM NodeS
  | 0 => throw k!"fuel"
  | n + 1 => do
    if (← atP k!"(") || (← atP k!"[") then pTriplesNode path n
    else match ← pVarOrTermS? with
      | some ts => return .term ts
      | none => throw k!"expected graph node"

/-- [77] PropertyListNotEmpty ::= Verb ObjectList ( ';' ( Verb ObjectList )? )*
and [83] PropertyListPathNotEmpty ::= ( VerbPath | VerbSimple ) ObjectListPath
( ';' ( ( VerbPath | VerbSimple ) ObjectListPath )? )*  (rule [83] as corrected by
errata-query-3: both object lists are ObjectListPath). -/
def pPropertyListNotEmpty (path : Bool) : Nat → PM (List (VerbS × List NodeS))
  | 0 => throw k!"fuel"
  | n + 1 => do
    let v ← pVerb path n
    let objs ← pObjectList path n
    let rest ← pPropertyListTail path n
    return (v, objs) :: rest

/-- The ( ';' ( Verb ObjectList )? )* tail. -/
def pPropertyListTail (path : Bool) : Nat → PM (List (VerbS × List NodeS))
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!";" then
      match (← peekTok) with
      | some t =>
        if isVarTok t || (if path then startsPath t else isIriTok t || t.kind == .kw k!"a") then
          let v ← pVerb path n
          let objs ← pObjectList path n
          return (v, objs) :: (← pPropertyListTail path n)
        else pPropertyListTail path n
      | none => return []
    else return []

/-- [78] Verb ::= VarOrIri | 'a'; [84] VerbPath ::= Path; [85] VerbSimple ::= Var. -/
def pVerb (path : Bool) : Nat → PM VerbS
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if isVarTok t then return .var (← pVar)
      else if path then return .path (← pPath n)
      else if t.kind == .kw k!"a" then let _ ← nextTok; return .path .a
      else if isIriTok t then let _ ← nextTok; return .path (.iri (iriSOf t))
      else throw (k!"expected verb at " ++ t.text)
    | none => throw k!"expected verb"

/-- [79] ObjectList ::= Object ( ',' Object )*; [86] ObjectListPath. -/
def pObjectList (path : Bool) : Nat → PM (List NodeS)
  | 0 => throw k!"fuel"
  | n + 1 => do
    let o ← pGraphNode path n
    if ← optP k!"," then return o :: (← pObjectList path n) else return [o]

/-- [88] Path ::= PathAlternative; [89] PathAlternative ::= PathSequence ( '|' PathSequence )*
(left-associative: "Precedence is left-to-right within groups"). -/
def pPath : Nat → PM PathS
  | 0 => throw k!"fuel"
  | n + 1 => do
    let p ← pPathSequence n
    pPathAltTail p n

def pPathAltTail (acc : PathS) : Nat → PM PathS
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!"|" then
      let q ← pPathSequence n
      pPathAltTail (.alt acc q) n
    else return acc

/-- [90] PathSequence ::= PathEltOrInverse ( '/' PathEltOrInverse )* -/
def pPathSequence : Nat → PM PathS
  | 0 => throw k!"fuel"
  | n + 1 => do
    let p ← pPathEltOrInverse n
    pPathSeqTail p n

def pPathSeqTail (acc : PathS) : Nat → PM PathS
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!"/" then
      let q ← pPathEltOrInverse n
      pPathSeqTail (.seq acc q) n
    else return acc

/-- [92] PathEltOrInverse ::= PathElt | '^' PathElt;
[91] PathElt ::= PathPrimary PathMod?; [93] PathMod ::= '?' | '*' | '+' -/
def pPathEltOrInverse : Nat → PM PathS
  | 0 => throw k!"fuel"
  | n + 1 => do
    let inv ← optP k!"^"
    let prim ← pPathPrimary n
    let elt ←
      if ← optP k!"*" then pure (PathS.zeroOrMore prim)
      else if ← optP k!"+" then pure (PathS.oneOrMore prim)
      else if ← optP k!"?" then pure (PathS.zeroOrOne prim)
      else pure prim
    return if inv then .inv elt else elt

/-- [94] PathPrimary ::= iri | 'a' | '!' PathNegatedPropertySet | '(' Path ')'
[95] PathNegatedPropertySet ::= PathOneInPropertySet |
'(' ( PathOneInPropertySet ( '|' PathOneInPropertySet )* )? ')' -/
def pPathPrimary : Nat → PM PathS
  | 0 => throw k!"fuel"
  | n + 1 => do
    let t ← nextTok
    if t.kind == .kw k!"a" then return .a
    else if isIriTok t then return .iri (iriSOf t)
    else if t.kind == .punct k!"(" then
      let p ← pPath n
      expectP k!")"
      return p
    else if t.kind == .punct k!"!" then
      if ← atKind .NIL then let _ ← nextTok; return .nps []
      else if ← optP k!"(" then
        let items ← pNPSItems n
        expectP k!")"
        return .nps items
      else return .nps [← pPathOne]
    else throw (k!"expected path at " ++ t.text)

def pNPSItems : Nat → PM (List (Bool × Option IriS))
  | 0 => throw k!"fuel"
  | n + 1 => do
    let i ← pPathOne
    if ← optP k!"|" then return i :: (← pNPSItems n) else return [i]

/-- [69] Constraint ::= BrackettedExpression | BuiltInCall | FunctionCall -/
def pConstraint : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if t.kind == .punct k!"(" then pBrackettedExpression n
      else if startsBuiltin t then pBuiltInCall n
      else if isIriTok t then
        let f ← pIri
        let (d, args) ← pArgList n
        return .func f d args
      else throw (k!"expected constraint at " ++ t.text)
    | none => throw k!"expected constraint"

/-- [120] BrackettedExpression ::= '(' Expression ')' -/
def pBrackettedExpression : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    expectP k!"("
    let e ← pExpression n
    expectP k!")"
    return e

/-- [110] Expression ::= ConditionalOrExpression;
[111] ConditionalOrExpression ::= ConditionalAndExpression ( '||' ConditionalAndExpression )* -/
def pExpression : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    let a ← pAnd n
    pOrTail a n

def pOrTail (acc : Expr GGP) : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!"||" then let b ← pAnd n; pOrTail (.bin k!"||" acc b) n else return acc

/-- [112] ConditionalAndExpression ::= ValueLogical ( '&&' ValueLogical )*;
[113] ValueLogical ::= RelationalExpression -/
def pAnd : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    let a ← pRelational n
    pAndTail a n

def pAndTail (acc : Expr GGP) : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!"&&" then let b ← pRelational n; pAndTail (.bin k!"&&" acc b) n
    else return acc

/-- [114] RelationalExpression ::= NumericExpression ( '=' NumericExpression | '!='
NumericExpression | '<' ... | '>' ... | '<=' ... | '>=' ... | 'IN' ExpressionList | 'NOT' 'IN'
ExpressionList )?  [115] NumericExpression ::= AdditiveExpression -/
def pRelational : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    let a ← pAdditive n
    match (← peekTok) with
    | some t =>
      match t.kind with
      | .punct p =>
        if [k!"=", k!"!=", k!"<", k!">", k!"<=", k!">="].contains p then
          let _ ← nextTok
          let b ← pAdditive n
          return .bin p a b
        else return a
      | .kw k =>
        if k == k!"IN" then
          let _ ← nextTok
          return .inE false a (← pExpressionList n)
        else if k == k!"NOT" then
          let _ ← nextTok
          expectKw k!"IN"
          return .inE true a (← pExpressionList n)
        else return a
      | _ => return a
    | none => return a

/-- [116] AdditiveExpression ::= MultiplicativeExpression ( '+' MultiplicativeExpression |
'-' MultiplicativeExpression | ( NumericLiteralPositive | NumericLiteralNegative )
( ( '*' UnaryExpression ) | ( '/' UnaryExpression ) )* )*
19.8 note 6: "In signed numbers, no white space is allowed between the sign and the
number. The AdditiveExpression grammar rule allows for this by covering the two cases of an
expression followed by a signed number. These produce an addition or subtraction of the
unsigned number as appropriate." -/
def pAdditive : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    let a ← pMultiplicative n
    pAddTail a n

def pAddTail (acc : Expr GGP) : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if t.kind == .punct k!"+" || t.kind == .punct k!"-" then
        let _ ← nextTok
        let b ← pMultiplicative n
        pAddTail (.bin t.text acc b) n
      else if isSignedNum t.kind then
        let _ ← nextTok
        let sign : Str := t.text.take 1
        let unsigned : TermS := .num ((numKindOf t.kind).getD .integer) (t.text.drop 1)
        let u ← expandTermS unsigned
        let uE : Expr GGP := match u with | .term tm => .const tm | .var v => .var v
        let m ← pMultTail uE n
        pAddTail (.bin sign acc m) n
      else return acc
    | none => return acc

/-- [117] MultiplicativeExpression ::= UnaryExpression ( '*' UnaryExpression | '/'
UnaryExpression )* -/
def pMultiplicative : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    let a ← pUnary n
    pMultTail a n

def pMultTail (acc : Expr GGP) : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!"*" then let b ← pUnary n; pMultTail (.bin k!"*" acc b) n
    else if ← optP k!"/" then let b ← pUnary n; pMultTail (.bin k!"/" acc b) n
    else return acc

/-- [118] UnaryExpression ::= '!' PrimaryExpression | '+' PrimaryExpression |
'-' PrimaryExpression | PrimaryExpression -/
def pUnary : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optP k!"!" then return .un k!"!" (← pPrimary n)
    else if ← optP k!"+" then return .un k!"+" (← pPrimary n)
    else if ← optP k!"-" then return .un k!"-" (← pPrimary n)
    else pPrimary n

/-- [119] PrimaryExpression ::= BrackettedExpression | BuiltInCall | iriOrFunction |
RDFLiteral | NumericLiteral | BooleanLiteral | Var
[128] iriOrFunction ::= iri ArgList? -/
def pPrimary : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if t.kind == .punct k!"(" then pBrackettedExpression n
      else if startsBuiltin t then pBuiltInCall n
      else if isIriTok t then
        let f ← pIri
        if (← atP k!"(") || (← atKind .NIL) then
          let (d, args) ← pArgList n
          return .func f d args
        else return .const (.iri f)
      else
        match ← pVarOrTermS? with
        | some (.var v) => return .var v
        | some ts =>
          match ts with
          | .bnode _ | .anon | .nil => throw k!"blank node or NIL in expression"
          | _ =>
            match ← expandTermS ts with
            | .term tm => return .const tm
            | .var v => return .var v
        | none => throw (k!"unexpected " ++ t.text ++ k!" in expression")
    | none => throw k!"expected expression"

/-- [71] ArgList ::= NIL | '(' 'DISTINCT'? Expression ( ',' Expression )* ')' -/
def pArgList : Nat → PM (Bool × List (Expr GGP))
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← atKind .NIL then let _ ← nextTok; return (false, [])
    expectP k!"("
    let d ← optKw k!"DISTINCT"
    let args ← pExprsComma n
    expectP k!")"
    return (d, args)

/-- [72] ExpressionList ::= NIL | '(' Expression ( ',' Expression )* ')' -/
def pExpressionList : Nat → PM (List (Expr GGP))
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← atKind .NIL then let _ ← nextTok; return []
    expectP k!"("
    let args ← pExprsComma n
    expectP k!")"
    return args

/-- Expression ( ',' Expression )* -/
def pExprsComma : Nat → PM (List (Expr GGP))
  | 0 => throw k!"fuel"
  | n + 1 => do
    let e ← pExpression n
    if ← optP k!"," then return e :: (← pExprsComma n) else return [e]

/-- [121] BuiltInCall (all alternatives), [122] RegexExpression, [123]
SubstringExpression, [124] StrReplaceExpression, [125] ExistsFunc, [126] NotExistsFunc,
[127] Aggregate. -/
def pBuiltInCall : Nat → PM (Expr GGP)
  | 0 => throw k!"fuel"
  | n + 1 => do
    let t ← nextTok
    match t.kind with
    | .kw k =>
      if aggKeywords.contains k then
        expectP k!"("
        let d ← optKw k!"DISTINCT"
        if k == k!"COUNT" && (← optP k!"*") then
          expectP k!")"
          return .agg k d none none
        let e ← pExpression n
        let sep ←
          if k == k!"GROUP_CONCAT" && (← optP k!";") then do
            expectKw k!"SEPARATOR"
            expectP k!"="
            let st ← nextTok
            if isStringTok st then
              match stringValue st.kind st.text with
              | some v => pure (some v)
              | none => throw k!"bad separator string"
            else throw k!"expected separator string"
          else pure none
        expectP k!")"
        return .agg k d (some e) sep
      else if k == k!"BOUND" then
        expectP k!"("
        let v ← pVar
        expectP k!")"
        return .call k [.var v]
      else if k == k!"BNODE" then
        if ← atKind .NIL then let _ ← nextTok; return .call k []
        expectP k!"("
        let e ← pExpression n
        expectP k!")"
        return .call k [e]
      else if nilBuiltins.contains k then
        let nt ← nextTok
        if nt.kind == .NIL then return .call k [] else throw k!"expected NIL"
      else if k == k!"CONCAT" || k == k!"COALESCE" then
        return .call k (← pExpressionList n)
      else if k == k!"EXISTS" then return .exists false (← pGroupGraphPattern n)
      else if k == k!"NOT" then
        expectKw k!"EXISTS"
        return .exists true (← pGroupGraphPattern n)
      else
        match builtinArity k with
        | some (lo, hi) =>
          expectP k!"("
          let args ← pExprsComma n
          expectP k!")"
          if lo ≤ args.length && args.length ≤ hi then return .call k args
          else throw (k!"wrong number of arguments for " ++ k)
        | none => throw (k!"not a built-in call: " ++ t.text)
    | _ => throw (k!"not a built-in call: " ++ t.text)

/-- [9] SelectClause ::= 'SELECT' ( 'DISTINCT' | 'REDUCED' )? ( ( Var | ( '(' Expression
'AS' Var ')' ) )+ | '*' ); returns modifier, star, items. -/
def pSelectClause : Nat → PM (SelMod × Bool × List SelItem)
  | 0 => throw k!"fuel"
  | n + 1 => do
    expectKw k!"SELECT"
    let m ← if ← optKw k!"DISTINCT" then pure SelMod.distinct
            else if ← optKw k!"REDUCED" then pure SelMod.reduced else pure SelMod.none
    if ← optP k!"*" then return (m, true, [])
    let items ← pSelectItems n
    if items.isEmpty then throw k!"empty SELECT clause"
    return (m, false, items)

def pSelectItems : Nat → PM (List SelItem)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if isVarTok t then let v ← pVar; return .var v :: (← pSelectItems n)
      else if t.kind == .punct k!"(" then
        let _ ← nextTok
        let e ← pExpression n
        expectKw k!"AS"
        let v ← pVar
        expectP k!")"
        return .as e v :: (← pSelectItems n)
      else return []
    | none => return []

/-- [8] SubSelect ::= SelectClause WhereClause SolutionModifier ValuesClause -/
def pSubSelect : Nat → PM Sel
  | 0 => throw k!"fuel"
  | n + 1 => do
    let (m, star, items) ← pSelectClause n
    let _ ← optKw k!"WHERE"
    let w ← pGroupGraphPattern n
    pSolutionModifier m star items w n

/-- [18] SolutionModifier ::= GroupClause? HavingClause? OrderClause? LimitOffsetClauses?
followed by [28] ValuesClause ::= ( 'VALUES' DataBlock )? -/
def pSolutionModifier (m : SelMod) (star : Bool) (items : List SelItem) (w : GGP) :
    Nat → PM Sel
  | 0 => throw k!"fuel"
  | n + 1 => do
    let gb ← if ← optKw k!"GROUP" then do expectKw k!"BY"; pGroupConditions n else pure []
    let hv ← if ← optKw k!"HAVING" then pHavingConditions n else pure []
    let ob ← if ← optKw k!"ORDER" then do expectKw k!"BY"; pOrderConditions n else pure []
    let (lim, off) ← pLimitOffset
    let vals ← if ← optKw k!"VALUES" then some <$> pDataBlock n else pure none
    return .mk m star items w gb hv ob lim off vals

/-- [19] GroupClause ::= 'GROUP' 'BY' GroupCondition+
[20] GroupCondition ::= BuiltInCall | FunctionCall | '(' Expression ( 'AS' Var )? ')' | Var -/
def pGroupConditions : Nat → PM (List GroupCond)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if isVarTok t then let v ← pVar; return .expr (.var v) :: (← pGroupConditions n)
      else if t.kind == .punct k!"(" then
        let _ ← nextTok
        let e ← pExpression n
        let c ← if ← optKw k!"AS" then do let v ← pVar; pure (GroupCond.as e v)
                else pure (GroupCond.expr e)
        expectP k!")"
        return c :: (← pGroupConditions n)
      else if startsBuiltin t then
        let e ← pBuiltInCall n
        return .expr e :: (← pGroupConditions n)
      else if isIriTok t then
        let f ← pIri
        let (d, args) ← pArgList n
        return .expr (.func f d args) :: (← pGroupConditions n)
      else return []
    | none => return []

/-- [21] HavingClause ::= 'HAVING' HavingCondition+; [22] HavingCondition ::= Constraint -/
def pHavingConditions : Nat → PM (List (Expr GGP))
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if t.kind == .punct k!"(" || startsBuiltin t || isIriTok t then
        let c ← pConstraint n
        return c :: (← pHavingConditions n)
      else return []
    | none => return []

/-- [23] OrderClause ::= 'ORDER' 'BY' OrderCondition+
[24] OrderCondition ::= ( ( 'ASC' | 'DESC' ) BrackettedExpression ) | ( Constraint | Var ) -/
def pOrderConditions : Nat → PM (List OrderCond)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | some t =>
      if t.kind == .kw k!"ASC" || t.kind == .kw k!"DESC" then
        let _ ← nextTok
        let e ← pBrackettedExpression n
        return .mk (t.kind == .kw k!"ASC") e :: (← pOrderConditions n)
      else if isVarTok t then
        let v ← pVar
        return .mk true (.var v) :: (← pOrderConditions n)
      else if t.kind == .punct k!"(" || startsBuiltin t || isIriTok t then
        let c ← pConstraint n
        return .mk true c :: (← pOrderConditions n)
      else return []
    | none => return []

/-- ConstructTriples up to '}' ([73] ConstructTemplate ::= '{' ConstructTriples? '}',
[74] ConstructTriples ::= TriplesSameSubject ( '.' ConstructTriples? )?, and the
TriplesTemplate of [10] / [52]). -/
def pConstructTriples : Nat → PM (List PTriple)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← atP k!"}" then return []
    let ts ← pTriplesSameSubject false n
    if ← optP k!"." then return ts ++ (← pConstructTriples n) else return ts

end

/-! ## Query and prologue -/

/-- [4] Prologue ::= ( BaseDecl | PrefixDecl )*; [5] BaseDecl ::= 'BASE' IRIREF;
[6] PrefixDecl ::= 'PREFIX' PNAME_NS IRIREF -/
def pPrologue : Nat → PM Unit
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optKw k!"BASE" then
      let t ← nextTok
      if t.kind != .IRIREF then throw k!"expected IRIREF after BASE"
      modify fun s => { s with pr := s.pr.addBase (iriRefValue t.text) }
      pPrologue n
    else if ← optKw k!"PREFIX" then
      let p ← nextTok
      if p.kind != .PNAME_NS then throw k!"expected PNAME_NS after PREFIX"
      let i ← nextTok
      if i.kind != .IRIREF then throw k!"expected IRIREF after PREFIX"
      let pr' ← liftE ((← get).pr.addPrefix (p.text.dropLast) (iriRefValue i.text))
      modify fun s => { s with pr := pr' }
      pPrologue n
    else return ()

/-- [13] DatasetClause ::= 'FROM' ( DefaultGraphClause | NamedGraphClause );
[14] DefaultGraphClause ::= SourceSelector; [15] NamedGraphClause ::= 'NAMED'
SourceSelector; [16] SourceSelector ::= iri. Returns (FROM iris, FROM NAMED iris). -/
def pDatasetClauses : Nat → PM (List IRI × List IRI)
  | 0 => throw k!"fuel"
  | n + 1 => do
    if ← optKw k!"FROM" then
      let named ← optKw k!"NAMED"
      let i ← pIri
      let (fs, ns) ← pDatasetClauses n
      return if named then (fs, i :: ns) else (i :: fs, ns)
    else return ([], [])

/-- [2] Query ::= Prologue ( SelectQuery | ConstructQuery | DescribeQuery | AskQuery )
ValuesClause, with [7], [10], [11], [12]. The trailing ValuesClause is attached to the top
query level. -/
def pQuery (fuel : Nat) : PM Query := do
  pPrologue fuel
  let t ← match (← peekTok) with
    | some t => pure t
    | none => throw k!"expected query form"
  let res ← (do
    if t.kind == .kw k!"SELECT" then
      -- [7] SelectQuery ::= SelectClause DatasetClause* WhereClause SolutionModifier
      let (m, star, items) ← pSelectClause fuel
      let (fs, ns) ← pDatasetClauses fuel
      let _ ← optKw k!"WHERE"
      let w ← pGroupGraphPattern fuel
      let lvl ← pSolutionModifier m star items w fuel
      pure (QueryForm.select, fs, ns, lvl)
    else if t.kind == .kw k!"CONSTRUCT" then
      let _ ← nextTok
      if ← atP k!"{" then
        -- ConstructTemplate DatasetClause* WhereClause SolutionModifier
        let _ ← nextTok
        let tmpl ← pConstructTriples fuel
        expectP k!"}"
        let (fs, ns) ← pDatasetClauses fuel
        let _ ← optKw k!"WHERE"
        let w ← pGroupGraphPattern fuel
        let lvl ← pSolutionModifier .none true [] w fuel
        pure (QueryForm.construct tmpl, fs, ns, lvl)
      else
        -- DatasetClause* 'WHERE' '{' TriplesTemplate? '}' SolutionModifier
        let (fs, ns) ← pDatasetClauses fuel
        expectKw k!"WHERE"
        expectP k!"{"
        let tmpl ← pConstructTriples fuel
        expectP k!"}"
        let lvl ← pSolutionModifier .none true [] (.group [.triples tmpl]) fuel
        pure (QueryForm.construct tmpl, fs, ns, lvl)
    else if t.kind == .kw k!"DESCRIBE" then
      -- [11] DescribeQuery ::= 'DESCRIBE' ( VarOrIri+ | '*' ) DatasetClause* WhereClause?
      -- SolutionModifier
      let _ ← nextTok
      let (targets, star) ← if ← optP k!"*" then pure ([], true) else do
        let rec targetsLoop : Nat → PM (List TV)
          | 0 => pure []
          | k + 1 => do
            match (← peekTok) with
            | some u => if isVarTok u || isIriTok u then
                          let x ← pVarOrIri; return x :: (← targetsLoop k)
                        else return []
            | none => return []
        pure (← targetsLoop fuel, false)
      let (fs, ns) ← pDatasetClauses fuel
      let hasWhere ← (do
        if ← optKw k!"WHERE" then pure true else atP k!"{")
      let w ← if hasWhere then pGroupGraphPattern fuel else pure (GGP.group [])
      let lvl ← pSolutionModifier .none true [] w fuel
      pure (QueryForm.describe targets star, fs, ns, lvl)
    else if t.kind == .kw k!"ASK" then
      -- [12] AskQuery ::= 'ASK' DatasetClause* WhereClause SolutionModifier
      let _ ← nextTok
      let (fs, ns) ← pDatasetClauses fuel
      let _ ← optKw k!"WHERE"
      let w ← pGroupGraphPattern fuel
      let lvl ← pSolutionModifier .none true [] w fuel
      pure (QueryForm.ask, fs, ns, lvl)
    else throw (k!"expected query form at " ++ t.text))
  let (form, fs, ns, lvl) := res
  -- [2] the outer ValuesClause (SolutionModifier already consumed a VALUES block, if any)
  if !(← get).toks.isEmpty then
    throw (k!"unexpected trailing input at " ++ ((← get).toks.head?.map Token.text).getD [])
  return { prologue := (← get).pr, form := form, fromIris := fs, fromNamed := ns, level := lvl }

/-- [1] QueryUnit ::= Query. 19.1 "A SPARQL Query String start at the QueryUnit production."
Request string → tokens (19.2-19.4) → parse with blank nodes as pattern blank nodes, an
optional externally supplied base IRI (4.1.1.2: encapsulating entity, retrieval URI or
default base). -/
def parseQueryWith (base : Option IRI) (s : Str) : Except Str Query := do
  let toks ← tokenize s
  let st : PState := ⟨toks, { base := base }, 0, queryBNodes⟩
  let (q, _) ← (pQuery 2000).run st
  return q

/-- Parse a query string with no external base IRI. -/
def parseQuery (s : Str) : Except Str Query := parseQueryWith none s

/-! ## Data reader for the examples (harness) -/

/-- Blank nodes in data are constants: labels as written, allocated ones ".d<n>". -/
def dataBNodes : BNodeMode :=
  ⟨fun l => .bnode l, fun n => .bnode (k!".d" ++ natChars n)⟩

/-- A ground triple from an expanded triple pattern. -/
def groundTriple : PTriple → Except Str Triple
  | (.term s, .path (.iri p), .term o) => .ok (s, .iri p, o)
  | _ => .error k!"not a ground triple"

/-- Statements: '@prefix' PNAME_NS IRIREF '.' and TriplesSameSubject '.'. -/
def pDataStatements : Nat → PM (List PTriple)
  | 0 => throw k!"fuel"
  | n + 1 => do
    match (← peekTok) with
    | none => return []
    | some t =>
      if t.kind == .LANGTAG && t.text == k!"@prefix" then
        let _ ← nextTok
        let p ← nextTok
        let i ← nextTok
        expectP k!"."
        let pr' ← liftE ((← get).pr.addPrefix (p.text.dropLast) (iriRefValue i.text))
        modify fun s => { s with pr := pr' }
        pDataStatements n
      else
        let ts ← pTriplesSameSubject false 200
        expectP k!"."
        return ts ++ (← pDataStatements n)

/-- Read the Turtle-like data of an example into a graph. -/
def readData (s : Str) : Except Str Graph := do
  let toks ← tokenize s
  let st : PState := ⟨toks, {}, 0, dataBNodes⟩
  let (ts, _) ← (pDataStatements 2000).run st
  ts.mapM groundTriple

end Owl2Verify.SemWeb.Full.SparqlQueryForms
