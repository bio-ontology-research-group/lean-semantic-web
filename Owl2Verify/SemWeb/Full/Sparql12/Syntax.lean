import Owl2Verify.SemWeb.Full.Sparql12.Terms

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Syntax

  SPARQL 1.2 Query, new or changed syntax:
  * 4.3 nested triple patterns `<<( s p o )>>`, 4.3.1 reified triples `<< s p o ~ r >>`, 4.3.2
    annotation syntax `{| ... |}` and `~ r`, and their expansion into triple patterns;
  * 18.3.2.2 replacement of blank nodes (including those inside nested patterns) by fresh
    variables, collecting the set BV;
  * 4.4 / 4.4.1 the VERSION directive and version labels;
  * 19.1 SPARQL strings (no surrogates), 19.2 escape processing during parsing (numeric escapes
    must not produce surrogates), the LANG_DIR token [165];
  * 19.7 grammar notes: unique VALUES variables, the restriction of `*` projection, reifier and
    annotation only after a simple-path predicate.
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## 4.3 Surface syntax of triples (only the new productions are modelled) -/

/-- A node of the surface syntax: [113] GraphNode / [115] VarOrTerm restricted to variables and
directly written terms, plus the new forms [119] TripleTerm `<<( s p o )>>` and [116]
ReifiedTriple `<< s p o Reifier? >>`.  The reifier is `none` for an absent reifier or a bare
`~` ([70] `'~' VarOrReifierId?`), both of which give a fresh blank node.  Collections and
`[ ... ]` (unchanged from SPARQL 1.1) are not part of this type. -/
inductive SNode where
  | v (x : Var)
  | t (term : Term)
  | tripleTerm (s p o : SNode)
  | reified (s p o : SNode) (r : Option SNode)
  deriving Repr

/-- [111] Annotation ::= ( Reifier | AnnotationBlock )*, [112] AnnotationBlock ::= '{|'
PropertyListNotEmpty '|}'.  A property list is a list of (verb, objects), each object with its
own annotation ([86] Object ::= GraphNode Annotation). -/
inductive Ann where
  | reifier (id : Option SNode)
  | block (pl : List (SNode × List (SNode × List Ann)))
  deriving Repr

/-- [81] TriplesSameSubject restricted to `VarOrTerm PropertyListNotEmpty` and [58]
ReifiedTripleBlock (a reified triple as subject, with a possibly empty property list). -/
structure TriplesSameSubject where
  subj : SNode
  pl : List (SNode × List (SNode × List Ann))
  deriving Repr

/-- Fresh blank nodes created by the expansion: the label contains `#`, which BLANK_NODE_LABEL
[162] never contains, so these labels are "not used anywhere else in the query" (4.3.1). -/
def freshBnode (n : Nat) : Term := .bnode ("#" ++ toString n)

/-- Expansion of a node (4.3, 4.3.1): returns the pattern position, the generated triple
patterns and the next fresh-node counter.  `fuel` bounds the nesting depth (modelling note). -/
def exNode : Nat → SNode → Nat → PNode × List TriplePattern × Nat
  | 0, _, n => (.term (freshBnode n), [], n + 1)
  | _ + 1, .v x, n => (.var x, [], n)
  | _ + 1, .t a, n => (.term a, [], n)
  | f + 1, .tripleTerm s p o, n =>
      let (s', ts, n1) := exNode f s n
      let (p', tp, n2) := exNode f p n1
      let (o', to, n3) := exNode f o n2
      (.tp s' p' o', ts ++ tp ++ to, n3)
  | f + 1, .reified s p o r, n =>
      let (s', ts, n1) := exNode f s n
      let (p', tp, n2) := exNode f p n1
      let (o', to, n3) := exNode f o n2
      let (r', tr, n4) := match r with
        | some x => exNode f x n3
        | none => (.term (freshBnode n3), [], n3 + 1)
      -- "_:id rdf:reifies <<( s p o )>>"
      (r', ts ++ tp ++ to ++ tr ++ [⟨r', .term (.iri rdfReifies), .tp s' p' o'⟩], n4)

/-- Expansion of a property list with subject `subj` (4.2.1, 4.2.2 unchanged; annotations of
each object per 4.3.2). -/
def exPL : Nat → PNode → List (SNode × List (SNode × List Ann)) → Nat → List TriplePattern × Nat
  | 0, _, _, n => ([], n)
  | _ + 1, _, [], n => ([], n)
  | f + 1, subj, (verb, objs) :: rest, n =>
      let (v', tv, n1) := exNode f verb n
      let (t1, n2) := exObjs f subj v' objs n1
      let (t2, n3) := exPL f subj rest n2
      (tv ++ t1 ++ t2, n3)
where
  /-- each object of an object list -/
  exObjs : Nat → PNode → PNode → List (SNode × List Ann) → Nat → List TriplePattern × Nat
  | 0, _, _, _, n => ([], n)
  | _ + 1, _, _, [], n => ([], n)
  | f + 1, s, v, (o, anns) :: rest, n =>
      let (o', to, n1) := exNode f o n
      -- the asserted triple "?person :name "Alice" ."
      let (ta, n2) := exAnns f ⟨s, v, o'⟩ none anns n1
      let (tr, n3) := exObjs f s v rest n2
      (to ++ [⟨s, v, o'⟩] ++ ta ++ tr, n3)
  /-- 4.3.2: a reifier `~ r` produces a reifying triple; an annotation block uses the reifier
  that immediately precedes it, otherwise a fresh blank node "is allocated". -/
  exAnns : Nat → TriplePattern → Option PNode → List Ann → Nat → List TriplePattern × Nat
  | 0, _, _, _, n => ([], n)
  | _ + 1, _, _, [], n => ([], n)
  | f + 1, tp, _, .reifier id :: rest, n =>
      let (r', tr, n1) := match id with
        | some x => exNode f x n
        | none => (.term (freshBnode n), [], n + 1)
      let reif : TriplePattern := ⟨r', .term (.iri rdfReifies), .tp tp.s tp.p tp.o⟩
      let (t2, n2) := exAnns f tp (some r') rest n1
      (tr ++ [reif] ++ t2, n2)
  | f + 1, tp, prev, .block pl :: rest, n =>
      let (r', reif, n1) := match prev with
        | some r => (r, [], n)
        | none =>
            let b : PNode := .term (freshBnode n)
            (b, [(⟨b, .term (.iri rdfReifies), .tp tp.s tp.p tp.o⟩ : TriplePattern)], n + 1)
      let (tb, n2) := exPL f r' pl n1
      let (t2, n3) := exAnns f tp none rest n2
      (reif ++ tb ++ t2, n3)

/-- Expansion of a TriplesSameSubject (with a reified triple as subject this is [58]). -/
def exTSS (fuel : Nat) (x : TriplesSameSubject) (n : Nat) : List TriplePattern × Nat :=
  let (s', ts, n1) := exNode fuel x.subj n
  let (tp, n2) := exPL fuel s' x.pl n1
  (ts ++ tp, n2)

/-- Expansion of a triples block (a sequence of TriplesSameSubject separated by '.'), threading
the fresh-node counter so that "every such expansion has to use a different fresh blank
node". -/
def exBlock (fuel : Nat) : List TriplesSameSubject → Nat → List TriplePattern × Nat
  | [], n => ([], n)
  | x :: r, n =>
      let (t1, n1) := exTSS fuel x n
      let (t2, n2) := exBlock fuel r n1
      (t1 ++ t2, n2)

def expand (xs : List TriplesSameSubject) : BGP := (exBlock 64 xs 0).1

/-- Two pattern lists denote the same basic graph pattern (a set). -/
def sameSet (A B : BGP) : Bool := A.all (B.contains ·) && B.all (A.contains ·)

/-! ## 18.3.2.2 Replace blank nodes by fresh variables -/

/-- 18.3.2.2: "every such mention with the same blank node identifier is replaced by the same
fresh variable, whereas for different blank node identifiers, different fresh variables need to
be used."  The fresh variable for label `l` is named `_:l`; VARNAME [187] cannot contain ':',
so it is "not already used anywhere else within the whole query". -/
def bnodeVar (l : String) : Var := ⟨"_:" ++ l⟩

/-- Replacement inside a pattern position, including inside nested triple patterns and inside
written triple terms (a triple term `<<( _:b :p :o )>>` written in a pattern is a nested
pattern after replacement). -/
def Term.replB : Term → PNode
  | .bnode l => .var (bnodeVar l)
  | .tt s p o => if (Term.tt s p o).hasBnode then .tp s.replB p.replB o.replB else .term (.tt s p o)
  | a => .term a

def PNode.replB : PNode → PNode
  | .term a => a.replB
  | .var x => .var x
  | .tp s p o => .tp s.replB p.replB o.replB

def TriplePattern.replB (t : TriplePattern) : TriplePattern := ⟨t.s.replB, t.p.replB, t.o.replB⟩

def BGP.replB (B : BGP) : BGP := B.map TriplePattern.replB

/-- 18.3.2.2 "All the fresh variables introduced in this translation step are collected in a
set BV". -/
def Term.bnodes : Term → List String
  | .bnode l => [l]
  | .tt s p o => s.bnodes ++ p.bnodes ++ o.bnodes
  | _ => []
def PNode.bnodes : PNode → List String
  | .term a => a.bnodes
  | .var _ => []
  | .tp s p o => s.bnodes ++ p.bnodes ++ o.bnodes
def BGP.BV (B : BGP) : List Var :=
  B.flatMap (fun t => (t.s.bnodes ++ t.p.bnodes ++ t.o.bnodes).map bnodeVar)

theorem Term.replB_noBnode : ∀ a : Term, a.replB.hasBnode = false
  | .bnode _ => rfl
  | .iri _ => rfl
  | .lit _ => rfl
  | .tt s p o => by
      unfold Term.replB
      split
      · simp only [PNode.hasBnode, Term.replB_noBnode s, Term.replB_noBnode p,
          Term.replB_noBnode o, Bool.or_false]
      · rename_i h
        simp only [PNode.hasBnode]
        simpa using h

theorem PNode.replB_noBnode : ∀ a : PNode, a.replB.hasBnode = false
  | .term a => Term.replB_noBnode a
  | .var _ => rfl
  | .tp s p o => by
      simp [PNode.replB, PNode.hasBnode, PNode.replB_noBnode s, PNode.replB_noBnode p,
        PNode.replB_noBnode o]

/-- 18.3.2.6 "any adjacent triple patterns are collected together to form a basic graph pattern
BGP(triples), which will be free of blank nodes": after replacement, no blank node remains
anywhere (deep), hence in particular the top-level condition of 18.1.3 holds. -/
theorem replB_deepFree (B : BGP) : ∀ t ∈ B.replB, t.deepFree = true := by
  intro t ht
  simp only [BGP.replB, List.mem_map] at ht
  obtain ⟨u, _, rfl⟩ := ht
  simp [TriplePattern.deepFree, TriplePattern.replB, PNode.replB_noBnode]

theorem PNode.top_of_noBnode (x : PNode) (h : x.hasBnode = false) : x.notBnode = true := by
  cases x with
  | term a =>
    cases a with
    | bnode b => exact absurd h (by show ¬ (true = false); decide)
    | _ => rfl
  | var _ => rfl
  | tp _ _ _ => rfl

theorem deepFree_free (t : TriplePattern) (h : t.deepFree = true) : t.freeOfBnodes = true := by
  obtain ⟨s, p, o⟩ := t
  simp only [TriplePattern.deepFree, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  obtain ⟨⟨hs, _⟩, ho⟩ := h
  simp only [TriplePattern.freeOfBnodes, PNode.top_of_noBnode s hs, PNode.top_of_noBnode o ho,
    Bool.and_self]

/-! ## 4.4 / 4.4.1 Version announcement and version labels -/

/-- [7] VersionDecl ::= 'VERSION' VersionSpecifier; [8] VersionSpecifier ::= STRING_LITERAL1 |
STRING_LITERAL2 (the string value after escape processing). -/
structure VersionDecl where
  label : String
  deriving DecidableEq, Repr

/-- [4] Prologue ::= ( BaseDecl | PrefixDecl | VersionDecl )*. -/
inductive PrologueItem where
  | base (iri : String)
  | pfx (ns : String) (iri : String)
  | version (d : VersionDecl)
  deriving DecidableEq, Repr

/-- 4.4.1 table "SPARQL Version Labels": "1.2", "1.2-basic", "1.1". -/
inductive VersionLabel | v12 | v12basic | v11
  deriving DecidableEq, Repr

def VersionLabel.ofString? : String → Option VersionLabel
  | "1.2" => some .v12
  | "1.2-basic" => some .v12basic
  | "1.1" => some .v11
  | _ => none

/-- 4.4: "Processors may treat unrecognized labels as an error or as a warning." -/
inductive UnknownLabelPolicy | error | warning
  deriving DecidableEq, Repr

/-- Syntactic features of a query or update string relevant to the version table. -/
structure Features where
  /-- [119] TripleTerm, [122] TripleTermData or [137] ExprTripleTerm occurs -/
  tripleTermSyntax : Bool
  /-- a triple pattern with a triple pattern in subject or object position occurs (including
  after expanding [116] ReifiedTriple and annotation syntax, 4.3.1/4.3.2) -/
  nestedPattern : Bool
  /-- the TRIPLE/SUBJECT/PREDICATE/OBJECT/isTRIPLE functions are called -/
  tripleFunctions : Bool
  /-- any other SPARQL 1.2 syntax: LANG_DIR with a direction, LANGDIR, hasLANG, hasLANGDIR,
  STRLANGDIR -/
  other12 : Bool
  /-- a VERSION directive occurs -/
  versionDirective : Bool
  deriving DecidableEq, Repr

/-- 4.4.1 table, column "Syntax".  "1.2-basic": "without triple terms and without triple
patterns that have a triple pattern in their subject or object position".  Whether calls of
the triple-term functions count as "triple terms" is not said (Observation 9); the parameter
`fnsAreTripleTerms` makes the choice explicit.  "1.1": "SPARQL 1.1 query or update syntax,
except for use of a version directive" -- read as: SPARQL 1.1 syntax, plus possibly a VERSION
directive. -/
def ConformsTo (fnsAreTripleTerms : Bool) : VersionLabel → Features → Bool
  | .v12, _ => true
  | .v12basic, f => !f.tripleTermSyntax && !f.nestedPattern &&
      !(fnsAreTripleTerms && f.tripleFunctions)
  | .v11, f => !f.tripleTermSyntax && !f.nestedPattern && !f.tripleFunctions && !f.other12

/-- 4.4.1 "If a query conforms to version "1.1", it also conforms to version "1.2-basic", and if
a query conforms to version "1.2-basic", it also conforms to version "1.2"." -/
theorem conforms_chain (b : Bool) (f : Features) :
    (ConformsTo b .v11 f = true → ConformsTo b .v12basic f = true) ∧
    (ConformsTo b .v12basic f = true → ConformsTo b .v12 f = true) := by
  cases b <;> cases f <;> simp_all [ConformsTo]

/-! ## 19.1 SPARQL strings, 19.2 escape sequences -/

/-- 19.1 "An RDF string is a sequence of Unicode code points which are Unicode scalar values.
Unicode scalar values do not include the surrogate code points."  Lean `Char` is exactly a
Unicode scalar value, so every `List Char` is an RDF string (checked below). -/
def isScalarValue (n : Nat) : Bool := n < 0xD800 || (0xDFFF < n && n ≤ 0x10FFFF)

theorem char_isScalar (c : Char) : isScalarValue c.toNat = true := by
  have h : Nat.isValidChar c.val.toNat := c.valid
  have e : c.toNat = c.val.toNat := rfl
  simp only [isScalarValue, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, e]
  unfold Nat.isValidChar at h
  omega

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def hexNum : List Char → Option Nat
  | [] => some 0
  | c :: r => do
      let d ← hexVal c
      let rest ← hexNum r
      pure (d * 16 ^ r.length + rest)

/-- 19.2 numeric escapes: "A numeric escape sequence MUST NOT produce a code point value in the
range U+D800 to U+DFFF"; '\u' covers U+0000..U+D7FF and U+E000..U+FFFF, '\U' also up to
U+10FFFF.  Returns `none` for an excluded value. -/
def numericEscape (digits : List Char) : Option Char := do
  let n ← hexNum digits
  if isScalarValue n then pure (Char.ofNat n) else none

/-- 19.2 table "Escape sequences may be used in the following places". -/
inductive EscCtx | iri | localName | string
  deriving DecidableEq, Repr

/-- 19.2 string escapes "\t \n \r \b \f \" \' \\". -/
def stringEscape : Char → Option Char
  | 't' => some '\t'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | '"' => some '"'
  | '\'' => some '\''
  | '\\' => some '\\'
  | _ => none

/-- 19.2 "a \ followed by one of these characters ~.-!$&'()*+,;=/?#@%_". -/
def reservedChars : List Char := "~.-!$&'()*+,;=/?#@%_".toList

def numericAllowed : EscCtx → Bool | .iri => true | .string => true | .localName => false
def stringAllowed : EscCtx → Bool | .string => true | _ => false
def reservedAllowed : EscCtx → Bool | .localName => true | _ => false

/-- 19.2 escape processing: "The sequence of Unicode code points is scanned left-to-right for
the first matching escape sequence.  When an escape sequence is found, the code point(s)
corresponding to that escape sequence are substituted ... Scanning ... continues from the code
point immediately following the substituted escape sequence."  An excluded (surrogate)
numeric escape is an error (`none`).  A backslash that starts no escape allowed in the context
is copied (the grammar rejects such input before this point). -/
def processEscapes (ctx : EscCtx) : List Char → Option (List Char)
  | [] => some []
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
      if numericAllowed ctx ∧ [a, b, c, d].all (fun x => (hexVal x).isSome) then do
        let ch ← numericEscape [a, b, c, d]
        let rest ← processEscapes ctx r
        pure (ch :: rest)
      else (fun rest => '\\' :: rest) <$> processEscapes ctx ('u' :: a :: b :: c :: d :: r)
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: r =>
      if numericAllowed ctx ∧ [a, b, c, d, e, f, g, h].all (fun x => (hexVal x).isSome) then do
        let ch ← numericEscape [a, b, c, d, e, f, g, h]
        let rest ← processEscapes ctx r
        pure (ch :: rest)
      else (fun rest => '\\' :: rest) <$>
        processEscapes ctx ('U' :: a :: b :: c :: d :: e :: f :: g :: h :: r)
  | '\\' :: x :: r =>
      match (if stringAllowed ctx then stringEscape x else none) with
      | some ch => (fun rest => ch :: rest) <$> processEscapes ctx r
      | none =>
          if reservedAllowed ctx ∧ x ∈ reservedChars then
            (fun rest => x :: rest) <$> processEscapes ctx r
          else (fun rest => '\\' :: rest) <$> processEscapes ctx (x :: r)
  | x :: r => (fun rest => x :: rest) <$> processEscapes ctx r

/-- The table "Examples of processed escape sequences" (19.2), in string context. -/
example : processEscapes .string "abc\\u005Cdef".toList = some "abc\\def".toList := by decide
example : processEscapes .string "abc\\u005Ctuv".toList = some "abc\\tuv".toList := by decide
example : processEscapes .string "\\u005CA".toList = some "\\A".toList := by decide
example : processEscapes .string "\\\\u005C".toList = some "\\u005C".toList := by decide
example : processEscapes .string "\\u005C\\u005C".toList = some "\\\\".toList := by decide
example : processEscapes .string "\\\\\\u005C".toList = some "\\\\".toList := by decide
example : processEscapes .string "\\\\\\\\".toList = some "\\\\".toList := by decide
example : processEscapes .string "\\u005Cn".toList = some "\\n".toList := by decide
/-- "Number of codepoints" column: 7, 7, 2, 6, 2, 2, 2, 2. -/
example : ((processEscapes .string "abc\\u005Cdef".toList).map List.length) = some 7 := by decide
example : ((processEscapes .string "\\\\u005C".toList).map List.length) = some 6 := by decide
/-- Surrogates are excluded (Appendix A "Exclude Unicode surrogates from Unicode escape
sequences"). -/
example : processEscapes .string "\\uD800".toList = none := by decide
example : processEscapes .string "\\U0010FFFF".toList = some [Char.ofNat 0x10FFFF] := by decide
example : processEscapes .string "\\U00110000".toList = none := by decide
/-- 19.2 table: string escapes are not allowed in IRIs, reserved escapes only in local names. -/
example : processEscapes .iri "a\\tb".toList = some "a\\tb".toList := by decide
example : processEscapes .localName "a\\~b".toList = some "a~b".toList := by decide
example : processEscapes .localName "a\\u0041".toList = some "a\\u0041".toList := by decide

/-! ## [165] LANG_DIR and literals with base direction -/

def isAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def isAlnum (c : Char) : Bool := isAlpha c || ('0' ≤ c && c ≤ '9')

/-- [165] LANG_DIR ::= '@' [a-zA-Z]+ ('-' [a-zA-Z0-9]+)* ('--' [a-zA-Z]+)?, as a recogniser
returning (language tag, direction text).  The fuel (input length) bounds the number of
subtags. -/
def langDirSubtags : Nat → List Char → List Char → Option (List Char × Option (List Char))
  | _, acc, [] => some (acc, none)
  | 0, _, _ :: _ => none
  | _ + 1, acc, '-' :: '-' :: r =>
      if !r.isEmpty && r.all isAlpha then some (acc, some r) else none
  | f + 1, acc, '-' :: r =>
      let sub := r.takeWhile isAlnum
      if sub.isEmpty then none
      else langDirSubtags f (acc ++ '-' :: sub) (r.drop sub.length)
  | _ + 1, _, _ :: _ => none

def langDir : List Char → Option (List Char × Option (List Char))
  | '@' :: r =>
      let pri := r.takeWhile isAlpha
      if pri.isEmpty then none else langDirSubtags r.length pri (r.drop pri.length)
  | _ => none

/-- [149] RDFLiteral ::= String ( LANG_DIR | '^^' iri )?: the literal of a string with a
LANG_DIR token.  The grammar admits any letters after '--', but RDF 1.2 and 2.3.1 restrict the
direction to "ltr" or "rtl" (lower case); other directions give no literal (Observation 8). -/
def literalOfLangDir (lex : String) (tok : List Char) : Option Literal := do
  let (tag, d?) ← langDir tok
  match d? with
  | none => pure (.langStr lex (String.ofList tag))
  | some d => do
      let bd ← BaseDir.ofText? (String.ofList d)
      pure (.dirLangStr lex (String.ofList tag) bd)

example : langDir "@en--ltr".toList = some ("en".toList, some "ltr".toList) := by decide
example : langDir "@en-GB".toList = some ("en-GB".toList, none) := by decide
example : literalOfLangDir "abc" "@en--ltr".toList = some (.dirLangStr "abc" "en" .ltr) := by
  decide
example : literalOfLangDir "abc" "@en".toList = some (.langStr "abc" "en") := by decide
/-- The token grammar accepts `@en--LTR` and `@en--foo` ... -/
example : (langDir "@en--LTR".toList).isSome = true := by decide
example : (langDir "@en--foo".toList).isSome = true := by decide
/-- ... but no RDF 1.2 literal corresponds to them. -/
example : literalOfLangDir "abc" "@en--LTR".toList = none := by decide

/-! ## 19.7 Grammar notes (new or changed constraints) -/

/-- 19.7 (new): "Variables in the variable list of a VALUES clause must be unique within that
list" (Appendix A "Forbid duplicated variables in VALUES"); and the (unchanged) arity
condition. -/
def valuesOk (vars : List Var) (rows : List (List (Option Term))) : Bool :=
  decide vars.Nodup && rows.all (·.length == vars.length)

example : valuesOk [⟨"x"⟩, ⟨"x"⟩] [[none, none]] = false := by decide
example : valuesOk [⟨"x"⟩, ⟨"y"⟩] [[some (.iri ⟨"u"⟩), none]] = true := by decide

/-- [69] DataBlockValue now includes [122] TripleTermData: subject an IRI, predicate an IRI or
`a`, object an IRI, literal or nested TripleTermData (no variables, no blank nodes). -/
def isTripleTermData : Term → Bool
  | .tt (.iri _) (.iri _) o => match o with
      | .iri _ | .lit _ => true
      | .tt .. => isTripleTermData o
      | .bnode _ => false
  | _ => false

/-- 19.7 note (changed, Appendix A "Expand the restriction on the use of * projection on
queries that have implicit grouping"): "The use of * in a SELECT clause is not allowed in a
query containing a GROUP BY clause or when aggregates appear in either HAVING or ORDER BY
clauses."  (11.4 additionally covers aggregates in the projection, which `*` cannot contain.) -/
def starAllowed (hasGroupBy aggInHaving aggInOrderBy : Bool) : Bool :=
  !(hasGroupBy || aggInHaving || aggInOrderBy)

/-- [89]/[93] PropertyListPathNotEmpty and ObjectPath: "A reifier or annotation syntax is only
permitted after a triple when the property position is a simple path (an IRI, the keyword a, or
a variable), and not for other path expressions." -/
inductive VerbPathForm | iri (i : Iri) | a | var (x : Var) | complex
  deriving DecidableEq, Repr

def VerbPathForm.simple : VerbPathForm → Bool
  | .complex => false
  | _ => true

def annotationAllowed (verb : VerbPathForm) (hasAnnotation : Bool) : Bool :=
  !hasAnnotation || verb.simple

/-- [116] ReifiedTriple, [117]/[118]: the reified triple's subject and object may be variables,
IRIs, literals, blank nodes, reified triples or triple terms (no collections, no `[ ]`).  The
modelled `SNode` has exactly these forms. -/
def SNode.isReifiedTripleEnd : SNode → Bool
  | .v _ | .t _ | .reified .. | .tripleTerm .. => true

/-- [137]-[139] ExprTripleTerm: "the syntax of the subject and predicate positions is limited to
an IRI or a variable" (17.4.6.1) and the object to IRI, literal, variable or nested
ExprTripleTerm (no blank nodes). -/
def SNode.isExprTripleTerm : SNode → Bool
  | .tripleTerm s p o =>
      (match s with | .v _ | .t (.iri _) => true | _ => false) &&
      (match p with | .v _ | .t (.iri _) => true | _ => false) &&
      (match o with
        | .v _ | .t (.iri _) | .t (.lit _) => true
        | .tripleTerm .. => o.isExprTripleTerm
        | _ => false)
  | _ => false

end Owl2Verify.SemWeb.Full.Sparql12
