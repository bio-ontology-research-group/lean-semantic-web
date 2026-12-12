import Owl2Verify.SemWeb.Full.ProvN.Syntax

/-!
  Owl2Verify.SemWeb.Full.ProvN.Parser

  A total recursive-descent parser for the PROV-N grammar (W3C Recommendation 30 April 2013),
  one function per production, producing the concrete syntax trees of `ProvN/Syntax.lean`.

  Modelling notes (see the coverage file):
  * Parsers are functions `List Char → Option (α × List Char)` (`StateT (List Char) Option`).
    Alternatives `<|>` backtrack.  For this grammar ordered choice gives the same language as
    the EBNF: after a common prefix the alternatives of every optional group start with
    different tokens (`","` + identifier/marker/time versus `","` + `"["`, identifier + `";"`
    versus identifier + `","`), except in [50] extensibilityArgument, which is ambiguous
    (`1234` is both an INT_LITERAL and a QUALIFIED_NAME); there the document's own preference
    ("a tokenizer should give preference to the production INT_LITERAL") is followed.
  * Terminals are read on demand, in the context of the production that needs them, with
    maximal munch: a QUALIFIED_NAME is the longest prefix of the name-character run that
    matches [52]; this realises both notes on conflicting terminals of §3.7.1 and §3.7.3.
  * White space (SPARQL [93] WS) and comments (§2.6) may occur between any two terminals; the
    document does not say so explicitly (see Observations).
  * Loops (`*`, `+`) and nesting of extensibility expressions use fuel.  The entry points use
    the input length plus one as fuel for both; every loop iteration and every nesting level
    consumes at least one character, so the fuel is never the reason for a rejection.  This
    adequacy argument is stated, not proved.
-/

namespace Owl2Verify.SemWeb.Full.ProvN

/-- Parsers over the remaining input. -/
abbrev P := StateT (List Char) Option

/-! ## Token-level parsers -/

/-- Skip white space and comments. -/
def ws : P Unit := fun s => (skipWS s).map ((), ·)

/-- Consume an exact character sequence. -/
def exactChars : List Char → List Char → Option (List Char)
  | [], s => some s
  | c :: cs, d :: s => if c == d then exactChars cs s else none
  | _ :: _, [] => none

/-- A character that can occur in the run scanned for a QUALIFIED_NAME. -/
def nameChar (c : Char) : Bool :=
  pnChars c || c == '.' || c == ':' || othersChars.contains c || c == '%' || c == '\\'

/-- The run of characters that may belong to a QUALIFIED_NAME, stopping before a comment
opener (§2.6: `//` and `/*` outside IRI_REF and STRING_LITERAL start comments). -/
def nameSpan : List Char → List Char × List Char
  | '/' :: '/' :: r => ([], '/' :: '/' :: r)
  | '/' :: '*' :: r => ([], '/' :: '*' :: r)
  | '\\' :: c :: r =>
      if escChars.contains c then let (a, b) := nameSpan r; ('\\' :: c :: a, b)
      else ([], '\\' :: c :: r)
  | c :: r => if nameChar c && c != '\\' then let (a, b) := nameSpan r; (c :: a, b) else ([], c :: r)
  | [] => ([], [])

/-- At a token boundary for names: no name character follows (a comment may). -/
def boundary : List Char → Bool
  | '/' :: '/' :: _ => true
  | '/' :: '*' :: _ => true
  | c :: _ => !nameChar c
  | [] => true

/-- A delimiter token such as `(`, `,`, `;`, `%%`. -/
def tok (t : String) : P Unit := fun s => do
  let s ← skipWS s
  let r ← exactChars t.toList s
  pure ((), r)

/-- A keyword (`"entity"`, `"document"`, ...): the string, not followed by a name character. -/
def kw (t : String) : P Unit := fun s => do
  let s ← skipWS s
  let r ← exactChars t.toList s
  if boundary r then pure ((), r) else none

/-- The longest prefix of length at most `k` of `span` matching [52] QUALIFIED_NAME. -/
def longestQName (span : List Char) : Nat → Option (QName × Nat)
  | 0 => none
  | k + 1 =>
      match readQName (span.take (k + 1)) with
      | some q => some (q, k + 1)
      | none => longestQName span k

/-- Terminal [52] QUALIFIED_NAME (maximal munch). -/
def qname : P QName := fun s => do
  let s ← skipWS s
  let (span, rest) := nameSpan s
  let (q, n) ← longestQName span span.length
  pure (q, span.drop n ++ rest)

/-- Length of the longest QUALIFIED_NAME at the start of `s` (0 if none). -/
def qnameLength (s : List Char) : Nat :=
  let span := (nameSpan s).1
  match longestQName span span.length with
  | some (_, n) => n
  | none => 0

/-- The longest prefix of length at most `k` of `span` matching SPARQL [99] PN_PREFIX. -/
def longestPrefix (span : List Char) : Nat → Option Nat
  | 0 => none
  | k + 1 => if isPNPrefix (span.take (k + 1)) then some (k + 1) else longestPrefix span k

/-- Terminal PN_PREFIX (SPARQL [99]), as used by [46]; §3.7.1 "In the context of a
namespaceDeclaration, a tokenizer should give preference to the production PN_PREFIX". -/
def pnPrefix : P String := fun s => do
  let s ← skipWS s
  let (span, rest) := s.span (fun c => pnChars c || c == '.')
  let n ← longestPrefix span span.length
  pure (String.ofList (span.take n), span.drop n ++ rest)

/-- Body of SPARQL [70] IRI_REF up to the closing `>`. -/
def scanIri : List Char → Option (List Char × List Char)
  | '>' :: r => some ([], r)
  | c :: r => if iriRefChar c then (scanIri r).map (fun (a, b) => (c :: a, b)) else none
  | [] => none

/-- Terminal IRI_REF (SPARQL [70]); the IRI without the angle brackets. -/
def iriRef : P String := fun s => do
  let s ← skipWS s
  match s with
  | '<' :: r => let (i, r) ← scanIri r; pure (String.ofList i, r)
  | _ => none

/-- Terminal [58] STRING_LITERAL ::= STRING_LITERAL2 | STRING_LITERAL_LONG2 (value with escapes
decoded). -/
def stringLiteral : P String := fun s => do
  let s ← skipWS s
  match s with
  | '"' :: '"' :: '"' :: r => (scanStringLong2 r).map (fun (v, r) => (String.ofList v, r))
  | '"' :: r => (scanString2 r).map (fun (v, r) => (String.ofList v, r))
  | _ => none

/-- Terminal LANGTAG (SPARQL [76]); the tag without `@`. -/
def langTag : P String := fun s => do
  let s ← skipWS s
  match s with
  | '@' :: r =>
      let (body, rest) := r.span langTagChar
      if isLangTagBody body then some (String.ofList body, rest) else none
  | _ => none

/-- Terminal [60] INT_LITERAL, rejected when a longer QUALIFIED_NAME starts at the same place
(maximal munch); on a tie INT_LITERAL wins (§3.7.3 note). -/
def intLiteral : P String := fun s => do
  let s ← skipWS s
  let (i, r) ← scanInt s
  if qnameLength s ≤ i.length then pure (String.ofList i, r) else none

/-- Terminal [61] QUALIFIED_NAME_LITERAL ::= "'" QUALIFIED_NAME "'" -/
def qnameLiteral : P QName := fun s => do
  let s ← skipWS s
  match s with
  | '\'' :: r =>
      let (span, rest) := nameSpan r
      let (q, n) ← longestQName span span.length
      match span.drop n ++ rest with
      | '\'' :: r' => pure (q, r')
      | _ => none
  | _ => none

/-- [44] time ::= DATETIME -/
def time : P String := fun s => do
  let s ← skipWS s
  let (t, r) ← scanDateTime s
  pure (String.ofList t, r)

/-! ## Nonterminals -/

/-- Fuelled `*`-loop: as many `p` as possible (at most `n`). -/
def manyF {α : Type} (p : P α) : Nat → P (List α)
  | 0 => pure []
  | n + 1 => fun s =>
      match p s with
      | some (a, s') => (manyF p n s').map (fun (as, r) => (a :: as, r))
      | none => some ([], s)

/-- [40] literal ::= typedLiteral | convenienceNotation  ([41]-[43], [61]) -/
def literal : P Literal :=
  (do let s ← stringLiteral; tok "%%"; let dt ← qname; pure (Literal.typed s dt))
  <|> (do let s ← stringLiteral; let l ← optional langTag; pure (Literal.str s l))
  <|> (Literal.int <$> intLiteral)
  <|> (Literal.qnLit <$> qnameLiteral)

/-- [11] identifierOrMarker ::= ( identifier | "-" )  (and [33]-[37]) -/
def identifierOrMarker : P IdOrMarker :=
  (IdOrMarker.id <$> qname) <|> (tok "-" *> pure IdOrMarker.marker)

/-- [8] timeOrMarker ::= ( time | "-" ) -/
def timeOrMarker : P TimeOrMarker :=
  (TimeOrMarker.time <$> time) <|> (tok "-" *> pure TimeOrMarker.marker)

/-- [10] optionalIdentifier ::= ( identifierOrMarker ";" )? -/
def optionalIdentifier : P OptionalIdentifier :=
  optional (do let x ← identifierOrMarker; tok ";"; pure x)

/-- [6] attributeValuePair ::= attribute "=" literal -/
def attributeValuePair : P AttributeValuePair := do
  let a ← qname
  tok "="
  let v ← literal
  pure ⟨a, v⟩

/-- [5] attributeValuePairs ::= ( | attributeValuePair ( "," attributeValuePair )* ) -/
def attributeValuePairs (L : Nat) : P (List AttributeValuePair) :=
  (do let p ← attributeValuePair; let ps ← manyF (tok "," *> attributeValuePair) L; pure (p :: ps))
  <|> pure []

/-- [4] optionalAttributeValuePairs ::= ( "," "[" attributeValuePairs "]" )? -/
def optionalAttributeValuePairs (L : Nat) : P OptionalAttributeValuePairs :=
  optional (do tok ","; tok "["; let ps ← attributeValuePairs L; tok "]"; pure ps)

/-- [3] entityExpression -/
def entityExpression (L : Nat) : P Expression := do
  kw "entity"; tok "("
  let id ← qname
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.entity id a)

/-- [7] activityExpression -/
def activityExpression (L : Nat) : P Expression := do
  kw "activity"; tok "("
  let id ← qname
  let t ← optional (do tok ","; let t1 ← timeOrMarker; tok ","; let t2 ← timeOrMarker; pure (t1, t2))
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.activity id t a)

/-- The group `( "," xIdentifierOrMarker "," timeOrMarker )?` of [9], [12], [16]. -/
def idTimeGroup : P (Option (IdOrMarker × TimeOrMarker)) :=
  optional (do tok ","; let x ← identifierOrMarker; tok ","; let t ← timeOrMarker; pure (x, t))

/-- [9] generationExpression -/
def generationExpression (L : Nat) : P Expression := do
  kw "wasGeneratedBy"; tok "("
  let oid ← optionalIdentifier
  let e ← qname
  let r ← idTimeGroup
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.generation oid e r a)

/-- [12] usageExpression -/
def usageExpression (L : Nat) : P Expression := do
  kw "used"; tok "("
  let oid ← optionalIdentifier
  let x ← qname
  let r ← idTimeGroup
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.usage oid x r a)

/-- The group `( "," eIdentifierOrMarker "," aIdentifierOrMarker "," timeOrMarker )?` of
[14], [15]. -/
def triggerGroup : P (Option (IdOrMarker × IdOrMarker × TimeOrMarker)) :=
  optional (do
    tok ","; let e ← identifierOrMarker
    tok ","; let a ← identifierOrMarker
    tok ","; let t ← timeOrMarker
    pure (e, a, t))

/-- [14] startExpression -/
def startExpression (L : Nat) : P Expression := do
  kw "wasStartedBy"; tok "("
  let oid ← optionalIdentifier
  let x ← qname
  let r ← triggerGroup
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.start oid x r a)

/-- [15] endExpression -/
def endExpression (L : Nat) : P Expression := do
  kw "wasEndedBy"; tok "("
  let oid ← optionalIdentifier
  let x ← qname
  let r ← triggerGroup
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.end oid x r a)

/-- [16] invalidationExpression -/
def invalidationExpression (L : Nat) : P Expression := do
  kw "wasInvalidatedBy"; tok "("
  let oid ← optionalIdentifier
  let e ← qname
  let r ← idTimeGroup
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.invalidation oid e r a)

/-- [13] communicationExpression -/
def communicationExpression (L : Nat) : P Expression := do
  kw "wasInformedBy"; tok "("
  let oid ← optionalIdentifier
  let a2 ← qname; tok ","; let a1 ← qname
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.communication oid a2 a1 a)

/-- [18] agentExpression -/
def agentExpression (L : Nat) : P Expression := do
  kw "agent"; tok "("
  let id ← qname
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.agent id a)

/-- [20] associationExpression -/
def associationExpression (L : Nat) : P Expression := do
  kw "wasAssociatedWith"; tok "("
  let oid ← optionalIdentifier
  let x ← qname
  let r ← optional (do tok ","; let ag ← identifierOrMarker; tok ","; let pl ← identifierOrMarker; pure (ag, pl))
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.association oid x r a)

/-- [19] attributionExpression -/
def attributionExpression (L : Nat) : P Expression := do
  kw "wasAttributedTo"; tok "("
  let oid ← optionalIdentifier
  let e ← qname; tok ","; let ag ← qname
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.attribution oid e ag a)

/-- [21] delegationExpression -/
def delegationExpression (L : Nat) : P Expression := do
  kw "actedOnBehalfOf"; tok "("
  let oid ← optionalIdentifier
  let ag2 ← qname; tok ","; let ag1 ← qname
  let r ← optional (do tok ","; identifierOrMarker)
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.delegation oid ag2 ag1 r a)

/-- [17] derivationExpression -/
def derivationExpression (L : Nat) : P Expression := do
  kw "wasDerivedFrom"; tok "("
  let oid ← optionalIdentifier
  let e2 ← qname; tok ","; let e1 ← qname
  let r ← optional (do
    tok ","; let x ← identifierOrMarker
    tok ","; let g ← identifierOrMarker
    tok ","; let u ← identifierOrMarker
    pure (x, g, u))
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.derivation oid e2 e1 r a)

/-- [22] influenceExpression -/
def influenceExpression (L : Nat) : P Expression := do
  kw "wasInfluencedBy"; tok "("
  let oid ← optionalIdentifier
  let e2 ← qname; tok ","; let e1 ← qname
  let a ← optionalAttributeValuePairs L
  tok ")"
  pure (.influence oid e2 e1 a)

/-- [24], [25], [26]: `"name" "(" identifier "," identifier ")"`. -/
def binaryExpression (name : String) (mk : QName → QName → Expression) : P Expression := do
  kw name; tok "("
  let x ← qname; tok ","; let y ← qname
  tok ")"
  pure (mk x y)

mutual
/-- [50] extensibilityArgument ::= ( identifierOrMarker | literal | time |
extensibilityExpression | extensibilityTuple ).  Tried in the order time, literal,
extensibilityExpression, identifierOrMarker, tuple (see the module note on ambiguity). -/
def extensibilityArgument (L : Nat) : Nat → P ExtArg
  | 0 => failure
  | n + 1 =>
      (ExtArg.time <$> time)
      <|> (ExtArg.lit <$> literal)
      <|> extensibilityExpressionArg L n
      <|> (ExtArg.idm <$> identifierOrMarker)
      <|> (do tok "{"; let a ← extensibilityArgument L n
              let as ← manyF (tok "," *> extensibilityArgument L n) L; tok "}"
              pure (ExtArg.braceTuple (a :: as)))
      <|> (do tok "("; let a ← extensibilityArgument L n
              let as ← manyF (tok "," *> extensibilityArgument L n) L; tok ")"
              pure (ExtArg.parenTuple (a :: as)))

/-- [49] extensibilityExpression ::= QUALIFIED_NAME "(" optionalIdentifier extensibilityArgument
( "," extensibilityArgument )* optionalAttributeValuePairs ")"  (as an argument). -/
def extensibilityExpressionArg (L : Nat) : Nat → P ExtArg
  | 0 => failure
  | n + 1 => do
      let q ← qname; tok "("
      let oid ← optionalIdentifier
      let a ← extensibilityArgument L n
      let as ← manyF (tok "," *> extensibilityArgument L n) L
      let ats ← optionalAttributeValuePairs L
      tok ")"
      pure (ExtArg.expr q oid (a :: as) ats)
end

/-- [49] extensibilityExpression (top level, as an expression). -/
def extensibilityExpression (L : Nat) : P Expression := do
  let q ← qname; tok "("
  let oid ← optionalIdentifier
  let a ← extensibilityArgument L L
  let as ← manyF (tok "," *> extensibilityArgument L L) L
  let ats ← optionalAttributeValuePairs L
  tok ")"
  pure (.extensibility ⟨q, oid, a :: as, ats⟩)

/-- [2] expression, alternatives in the order of the production. -/
def expression (L : Nat) : P Expression :=
  entityExpression L <|> activityExpression L <|> generationExpression L <|> usageExpression L
  <|> startExpression L <|> endExpression L <|> invalidationExpression L
  <|> communicationExpression L <|> agentExpression L <|> associationExpression L
  <|> attributionExpression L <|> delegationExpression L <|> derivationExpression L
  <|> influenceExpression L <|> binaryExpression "alternateOf" .alternate
  <|> binaryExpression "specializationOf" .specialization
  <|> binaryExpression "hadMember" .membership <|> extensibilityExpression L

/-- [46] namespaceDeclaration ::= "prefix" PN_PREFIX namespace -/
def namespaceDeclaration : P NamespaceDeclaration := do
  kw "prefix"
  let p ← pnPrefix
  let i ← iriRef
  pure (.pfx p i)

/-- [47] defaultNamespaceDeclaration ::= "default" IRI_REF -/
def defaultNamespaceDeclaration : P NamespaceDeclaration := do
  kw "default"
  let i ← iriRef
  pure (.default i)

/-- [45] namespaceDeclarations ::= ( defaultNamespaceDeclaration | namespaceDeclaration )
(namespaceDeclaration)* -/
def namespaceDeclarations (L : Nat) : P NamespaceDeclarations := do
  let d ← defaultNamespaceDeclaration <|> namespaceDeclaration
  let ds ← manyF namespaceDeclaration L
  pure (d :: ds)

/-- [23] bundle ::= "bundle" identifier (namespaceDeclarations)? (expression)* "endBundle" -/
def bundle (L : Nat) : P Bundle := do
  kw "bundle"
  let id ← qname
  let ns ← optional (namespaceDeclarations L)
  let es ← manyF (expression L) L
  kw "endBundle"
  pure ⟨id, ns, es⟩

/-- [1] document ::= "document" (namespaceDeclarations)? (expression)* (bundle)* "endDocument" -/
def document (L : Nat) : P Document := do
  kw "document"
  let ns ← optional (namespaceDeclarations L)
  let es ← manyF (expression L) L
  let bs ← manyF (bundle L) L
  kw "endDocument"
  pure ⟨ns, es, bs⟩

/-! ## Entry points -/

/-- Run a parser on the whole input (trailing white space and comments allowed). -/
def runAll {α : Type} (p : Nat → P α) (cs : List Char) : Option α :=
  match p (cs.length + 1) cs with
  | some (a, r) => if skipWS r == some [] then some a else none
  | none => none

/-- Parse a PROV-N document (production [1]), after decoding `\u`/`\U` escapes (§6). -/
def parseDocument (s : String) : Option Document :=
  (decodeUEscapes s.toList).bind (runAll document)

/-- Parse one expression (production [2]). -/
def parseExpression (s : String) : Option Expression :=
  (decodeUEscapes s.toList).bind (runAll expression)

/-- Parse a sequence of expressions (the form most examples of the document take). -/
def parseExpressions (s : String) : Option (List Expression) :=
  (decodeUEscapes s.toList).bind (runAll (fun L => manyF (expression L) L))

/-- Parse a bundle (production [23]). -/
def parseBundle (s : String) : Option Bundle :=
  (decodeUEscapes s.toList).bind (runAll bundle)

/-- Parse a literal (production [40]). -/
def parseLiteral (s : String) : Option Literal :=
  (decodeUEscapes s.toList).bind (runAll (fun _ => literal))

/-- Parse namespace declarations (production [45]). -/
def parseNamespaceDeclarations (s : String) : Option NamespaceDeclarations :=
  (decodeUEscapes s.toList).bind (runAll namespaceDeclarations)

/-- Grammar recogniser for documents. -/
def recogniseDocument (s : String) : Bool := (parseDocument s).isSome

/-- Grammar recogniser for expressions. -/
def recogniseExpression (s : String) : Bool := (parseExpression s).isSome

/-- Grammar recogniser for sequences of expressions. -/
def recogniseExpressions (s : String) : Bool := (parseExpressions s).isSome

/-! ## First smoke checks -/

theorem smoke_entity : recogniseExpression "entity(e1)" = true := by decide

theorem smoke_activity :
    recogniseExpression "activity(a2, 2011-11-16T16:00:00, 2011-11-16T16:00:01)" = true := by
  decide

end Owl2Verify.SemWeb.Full.ProvN
