import Owl2Verify.SemWeb.Full.Dol.Examples
/-!
  Owl2Verify.SemWeb.Full.Dol.Text

  DOL 1.0, clause 9 concrete syntax ("text serialisation", 9.3.2, 9.5.2, 9.7.2, 9.8): a printer
  for structured OMS that inserts the grouping braces required by the precedence rules of 9.5.2,
  a tokenizer, and a parser for OMS expressions, OMS definitions, qualifications, library
  imports and prefix maps. Networks are printed (and parsed after `combine`); network
  definitions, mapping definitions and alignments are neither printed nor parsed.

  Choices (the concrete grammar leaves them open):
  * an unbraced basic OMS is a run of tokens up to `end` or `then` (the grammar says only
    "<language and serialization specific>"); a single non-keyword word followed by a keyword or
    the end of the input is an OMS reference instead;
  * `{ ... }` is first read as a group OMS (`GroupOMS ::= '{' OMS '}'`); if its content is not an
    OMS it is a braced basic OMS (`ClosableOMS ::= '{' BasicOMS '}'`);
  * `keep X` without a second `keep` is an approximation with interface signature `X` (the
    alternative `'keep' LogicRef` cannot be told apart syntactically);
  * `closed-world` is read as `minimize` (annex K).
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-! ## Printing -/

/-- 9.7.2 `IRI ::= '<' FullIRI '>' | CURIE`. -/
def IRI.print : IRI → String
  | .full s => "<" ++ s ++ ">"
  | .curie none r => r
  | .curie (some p) r => p ++ ":" ++ r

/-- Comma-separated lists. -/
def commaSep (l : List String) : String := ", ".intercalate l

def ClosureType.print : ClosureType → String
  | .minimize => "minimize" | .maximize => "maximize" | .free => "free" | .cofree => "cofree"

def ConservativityStrength.print : ConservativityStrength → String
  | .consequenceConservative => "%ccons" | .modelConservative => "%mcons"
  | .notConsequenceConservative => "%notccons" | .notModelConservative => "%notmcons"
  | .implied => "%implied" | .monomorphic => "%mono" | .weakDefinitional => "%wdef"
  | .definitional => "%def"

def LangTrans.print : LangTrans → String
  | .named r => r.print
  | .default_ t => "-> " ++ t.print

def GSymMapItem.print : GSymMapItem → String
  | .sym s => s.print
  | .map s t => s.print ++ " |-> " ++ t.print

def Qualification.print : Qualification → String
  | .language r => "language " ++ r.print
  | .logic r => "logic " ++ r.print
  | .serialization r => "serialization " ++ r.print

def ClosableOMS.print : ClosableOMS → String
  | .basic b => if b.braced then "{ " ++ b.text ++ " }" else b.text
  | .ref r none => r.print
  | .ref r (some n) => r.print ++ " %(" ++ n.print ++ ")%"

def ExtendingOMS.print : ExtendingOMS → String
  | .closable c => c.print
  | .relClosure t c => t.print ++ " { " ++ c.print ++ " }"

def NetworkElement.print (e : NetworkElement) : String :=
  match e.id with
  | some i => i ++ " : " ++ e.ref.print
  | none => e.ref.print

def ExcludedElement.print : ExcludedElement → String
  | .path a b => a.print ++ " -> " ++ b.print
  | .ref r => r.print

def Network.print (n : Network) : String :=
  commaSep (n.elements.map NetworkElement.print) ++
    (if n.excluded.isEmpty then "" else " excluding " ++ commaSep (n.excluded.map ExcludedElement.print))

/-- 9.5.2 precedence levels: 4 group/extending OMS, 3 closures, 2 `extract forget hide keep
    reject remove reveal select with`, 1 `and`, 0 `then`, qualified OMS and `combine`. -/
def OMS.level : OMS → Nat
  | .extending _ => 4
  | .closure .. => 3
  | .translation .. | .reduction .. | .extraction .. | .approximation .. | .filtering .. => 2
  | .union .. => 1
  | .extension .. | .qualified .. | .combination _ => 0

/-- The operator of a postfix OMS (for "multiple occurrences of the same operator are grouped
    in a left associative manner"). -/
def OMS.opName : OMS → String
  | .closure _ t _ _ => t.print
  | .translation .. => "with"
  | .reduction _ .remove .. => "hide"
  | .reduction _ .keep .. => "reveal"
  | .extraction _ .keep _ => "extract"
  | .extraction _ .remove _ => "remove"
  | .approximation _ .remove _ _ => "forget"
  | .approximation _ .keep _ _ => "keep"
  | .filtering _ .remove _ => "reject"
  | .filtering _ .keep _ => "select"
  | .union .. => "and"
  | .extension .. => "then"
  | _ => ""

/-- The left operand of an operator at level `k`, already printed as `s`: braces unless it binds
    tighter or is the same operator (left associativity). -/
def OMS.wrapL (o : OMS) (s : String) (k : Nat) (op : String) : String :=
  if o.level > k || (o.opName == op && o.level == k) then s else "{ " ++ s ++ " }"

/-- The right operand of `and`: braces unless it binds tighter. -/
def OMS.wrapR (o : OMS) (s : String) (k : Nat) : String :=
  if o.level > k then s else "{ " ++ s ++ " }"

/-- 9.5.2 printing with braces wherever the precedence rules would otherwise group differently
    or report a parse error. -/
def OMS.print : OMS → String
  | .extending e => e.print
  | .closure o t circ vars =>
    o.wrapL o.print 3 t.print ++ " " ++ t.print ++ " " ++ " ".intercalate (circ.map IRI.print) ++
      (if vars.isEmpty then "" else " vars " ++ " ".intercalate (vars.map IRI.print))
  | .translation o trans smap =>
    o.wrapL o.print 2 "with" ++ " with" ++ String.join (trans.map fun t => " translation " ++ t.print) ++
      (if smap.isEmpty then "" else " " ++ commaSep (smap.map GSymMapItem.print))
  | .reduction o .remove trans syms =>
    o.wrapL o.print 2 "hide" ++ " hide" ++ String.join (trans.map fun t => " along " ++ t.print) ++
      (if syms.isEmpty then "" else " " ++ commaSep (syms.map IRI.print))
  | .reduction o .keep _ syms => o.wrapL o.print 2 "reveal" ++ " reveal " ++ commaSep (syms.map IRI.print)
  | .extraction o k iface =>
    let kw := if k == .keep then "extract" else "remove"
    o.wrapL o.print 2 kw ++ " " ++ kw ++ " " ++ commaSep (iface.map IRI.print)
  | .approximation o k iface lg =>
    let kw := if k == .keep then "keep" else "forget"
    o.wrapL o.print 2 kw ++ " " ++
      (match iface with
       | some is => kw ++ " " ++ commaSep (is.map IRI.print) ++
           (match lg with | some l => " keep " ++ l.print | none => "")
       | none => "keep " ++ ((lg.map IRI.print).getD ""))
  | .filtering o k arg =>
    let kw := if k == .keep then "select" else "reject"
    o.wrapL o.print 2 kw ++ " " ++ kw ++ " " ++
      (match arg with
       | .basic b => "{ " ++ b.text ++ " }"
       | .syms is => commaSep (is.map IRI.print))
  | .union o1 cs o2 =>
    o1.wrapL o1.print 1 "and" ++ " and " ++ ((cs.map fun c => c.print ++ " ").getD "") ++
      o2.wrapR o2.print 1
  | .extension o cs nm e =>
    o.wrapL o.print 0 "then" ++ " then " ++ ((cs.map fun c => c.print ++ " ").getD "") ++
      ((nm.map fun n => "%(" ++ n.print ++ ")% ").getD "") ++ e.print
  | .qualified qs o => " ".intercalate (qs.map Qualification.print) ++ " : { " ++ o.print ++ " }"
  | .combination n => "combine " ++ n.print

/-! ## Tokens -/

/-- Tokens of the DOL text serialisation. -/
inductive Tok where
  | word (s : String)
  | iri (s : String)
  | comma
  | brace (raw : List Char)
  | annot (s : String)
  | prefixOpen
  | prefixClose
  deriving DecidableEq, Repr

/-- The text of a token (for re-assembling unbraced basic OMS). -/
def Tok.raw : Tok → String
  | .word s => s
  | .iri s => "<" ++ s ++ ">"
  | .comma => ","
  | .brace r => "{" ++ String.ofList r ++ "}"
  | .annot s => "%(" ++ s ++ ")%"
  | .prefixOpen => "%prefix("
  | .prefixClose => ")%"

def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- A character that ends a word. -/
def isWordStop (c : Char) : Bool := isWs c || c == ',' || c == '{' || c == '}'

/-- Collect the content of a brace block up to the matching `}` (depth `d`). -/
def braceBlock : Nat → Nat → List Char → List Char → Option (List Char × List Char)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | n + 1, d, acc, c :: cs =>
    if c == '}' then
      if d == 0 then some (acc.reverse, cs) else braceBlock n (d - 1) (c :: acc) cs
    else if c == '{' then braceBlock n (d + 1) (c :: acc) cs
    else braceBlock n d (c :: acc) cs

/-- The text up to `)%`. -/
def untilAnnotEnd : Nat → List Char → List Char → Option (List Char × List Char)
  | 0, _, _ => none
  | _, _, [] => none
  | _ + 1, acc, ')' :: '%' :: cs => some (acc.reverse, cs)
  | n + 1, acc, c :: cs => untilAnnotEnd n (c :: acc) cs

/-- 9.8 tokenizer: whitespace, `%%` line comments, `%(...)%` annotations, `%prefix(` / `)%`,
    braces (kept as raw blocks), full IRIs in `<...>`, commas, and words (keywords, CURIEs,
    `->`, `|->`, `<->`, `%cons`, ...). -/
def tokenize : Nat → List Char → Option (List Tok)
  | 0, _ => none
  | _, [] => some []
  | n + 1, c :: cs =>
    if isWs c then tokenize n cs
    else match c, cs with
    | '%', '%' :: rest => tokenize n (rest.dropWhile (· != '\n'))
    | '%', '(' :: rest => do
      let (a, rest') ← untilAnnotEnd rest.length [] rest
      let ts ← tokenize n rest'
      pure (.annot (String.ofList a) :: ts)
    | '%', 'p' :: 'r' :: 'e' :: 'f' :: 'i' :: 'x' :: '(' :: rest =>
      (tokenize n rest).map (.prefixOpen :: ·)
    | ')', '%' :: rest => (tokenize n rest).map (.prefixClose :: ·)
    | '{', rest => do
      let (b, rest') ← braceBlock rest.length 0 [] rest
      let ts ← tokenize n rest'
      pure (.brace b :: ts)
    | ',', rest => (tokenize n rest).map (.comma :: ·)
    | '<', '-' :: '>' :: rest => (tokenize n rest).map (.word "<->" :: ·)
    | '<', rest =>
      let (i, rest') := rest.span (fun d => d != '>' && !isWs d)
      match rest' with
      | '>' :: rest'' => (tokenize n rest'').map (.iri (String.ofList i) :: ·)
      | _ => (tokenize n rest).map (.word "<" :: ·)
    | _, _ =>
      let (w, rest) := (c :: cs).span (fun d => !isWordStop d)
      (tokenize n rest).map (.word (String.ofList w) :: ·)

/-- Tokenize a string. -/
def tokenizeStr (s : String) : Option (List Tok) := tokenize (s.length + 1) s.toList

/-! ## Parsing -/

/-- 9.7.2 a CURIE or bare word as an IRI (`pfx:ref`, or no prefix). Key signs and keywords are
    not identifiers (9.8.1). -/
def wordIRI (w : String) : Option IRI :=
  if isKeyword w || isKeySign w || w.toList.isEmpty then none else
  match w.toList.span (· != ':') with
  | (r, []) => some (.curie none (String.ofList r))
  | (p, _ :: r) => some (.curie (some (String.ofList p)) (String.ofList r))

/-- An IRI token. -/
def pIRI : List Tok → Option (IRI × List Tok)
  | .iri s :: r => some (.full s, r)
  | .word w :: r => (wordIRI w).map (·, r)
  | _ => none

/-- `Symbol (',' Symbol)*`. -/
def pSymList : Nat → List Tok → Option (List IRI × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (i, r) ← pIRI ts
    match r with
    | .comma :: r' => do let (is, r'') ← pSymList n r'; pure (i :: is, r'')
    | _ => pure ([i], r)

/-- `Symbol Symbol*` (closures). -/
def pSymSeq : Nat → List Tok → List IRI × List Tok
  | 0, ts => ([], ts)
  | n + 1, ts =>
    match pIRI ts with
    | some (i, r) => let (is, r') := pSymSeq n r; (i :: is, r')
    | none => ([], ts)

/-- `GeneralSymbolMapItem (',' GeneralSymbolMapItem)*`. -/
def pSymMap : Nat → List Tok → Option (List GSymMapItem × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (i, r) ← pIRI ts
    let (item, r) ← (match r with
      | .word "|->" :: r' | .word "↦" :: r' => do let (t, r'') ← pIRI r'; pure (GSymMapItem.map i t, r'')
      | _ => pure (GSymMapItem.sym i, r) : Option (GSymMapItem × List Tok))
    match r with
    | .comma :: r' => do let (is, r'') ← pSymMap n r'; pure (item :: is, r'')
    | _ => pure ([item], r)

/-- `OMSLanguageTranslation ::= OMSLanguageTranslationRef | '->' LoLaRef`. -/
def pLangTrans : List Tok → Option (LangTrans × List Tok)
  | .word "->" :: r | .word "→" :: r => (pIRI r).map fun (i, r') => (.default_ i, r')
  | ts => (pIRI ts).map fun (i, r') => (.named i, r')

/-- Repeated `kw OMSLanguageTranslation`. -/
def pLangTransSeq (kw : String) : Nat → List Tok → List LangTrans × List Tok
  | 0, ts => ([], ts)
  | n + 1, .word w :: r =>
    if w == kw then
      match pLangTrans r with
      | some (t, r') => let (ts, r'') := pLangTransSeq kw n r'; (t :: ts, r'')
      | none => ([], .word w :: r)
    else ([], .word w :: r)
  | _ + 1, ts => ([], ts)

/-- A conservativity annotation word (9.5.2), as its abstract value. -/
def consOfWord (w : String) : Option ConservativityStrength :=
  ([ConsAnnot.cons, .ccons, .mcons, .notccons, .notmcons, .consistent, .inconsistent,
    .satisfiable, .unsatisfiable, .mono, .wdef, .def_, .implied].find? (·.keyword == w)).map
    ConsAnnot.toAbstract

def closureOfWord : String → Option ClosureType
  | "minimize" | "closed-world" => some .minimize
  | "maximize" => some .maximize
  | "free" => some .free
  | "cofree" => some .cofree
  | _ => none

/-- The postfix operators of precedence level 2. -/
def postfixOps : List String :=
  ["with", "hide", "reveal", "extract", "remove", "forget", "keep", "reject", "select"]

/-- Tokens that end an unbraced basic OMS. -/
def basicStop (t : Tok) : Bool :=
  match t with
  | .word w => w == "end" || w == "then"
  | _ => false

/-- An optional import name `%(IRI)%`. -/
def pAnnotIRI : List Tok → Option IRI × List Tok
  | .annot a :: r => (wordIRI a, r)
  | ts => (none, ts)

/-- `NetworkElement ::= [Id ':'] ElementRef` lists. -/
def pNetElems : Nat → List Tok → Option (List NetworkElement × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (e, r) ← (match ts with
      | .word i :: .word ":" :: r => do let (x, r') ← pIRI r; pure (⟨some i, x⟩, r')
      | _ => do let (x, r') ← pIRI ts; pure (⟨none, x⟩, r') : Option (NetworkElement × List Tok))
    match r with
    | .comma :: r' => do let (es, r'') ← pNetElems n r'; pure (e :: es, r'')
    | _ => pure ([e], r)

/-- `ClosableOMS` (inside a relative closure or after `then`): braced basic OMS, reference,
    or unbraced basic OMS up to `end`/`then`. -/
def pClosable : List Tok → Option (ClosableOMS × List Tok)
  | .brace b :: r => some (.basic ⟨String.ofList b, true⟩, r)
  | ts =>
    match ts with
    | t :: r =>
      let single := match r with
        | [] => true
        | .annot _ :: _ => true
        | .word w :: _ => isKeyword w
        | _ => false
      match pIRI ts, single with
      | some (i, r'), true => let (nm, r'') := pAnnotIRI r'; some (.ref i nm, r'')
      | _, _ =>
        let (b, rest) := ts.span (fun t => !basicStop t)
        if b.isEmpty then none else
        let _ := t
        some (.basic ⟨" ".intercalate (b.map Tok.raw), false⟩, rest)
    | [] => none

/-- `ExtendingOMS ::= ClosableOMS | ClosureType '{' ClosableOMS '}'`. -/
def pExtending : List Tok → Option (ExtendingOMS × List Tok)
  | .word w :: .brace b :: r =>
    match closureOfWord w with
    | some t => do
      let inner ← tokenizeStr (String.ofList b)
      let (c, rest) ← pClosable inner
      if rest.isEmpty then some (.relClosure t c, r) else none
    | none => (pClosable (.word w :: .brace b :: r)).map fun (c, r') => (.closable c, r')
  | ts => (pClosable ts).map fun (c, r') => (.closable c, r')

/-- 9.5.2 OMS parser with the precedence of 9.5.2 (fuel-bounded). Levels: `then` (lowest), `and`,
    postfix operators, closures, atoms. -/
def pOMS : Nat → List Tok → Option (OMS × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (o, r) ← pAnd n ts
    pThenRest n o r
where
  pThenRest : Nat → OMS → List Tok → Option (OMS × List Tok)
    | 0, _, _ => none
    | n + 1, o, .word "then" :: r => do
      let (cs, r) := match r with
        | .word w :: r' => match consOfWord w with
          | some c => (some c, r')
          | none => (none, r)
        | _ => (none, r)
      let (nm, r) := pAnnotIRI r
      let (e, r') ← pExtending r
      pThenRest n (.extension o cs nm e) r'
    | _ + 1, o, r => some (o, r)
  pAnd : Nat → List Tok → Option (OMS × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (o, r) ← pPost n ts
      pAndRest n o r
  pAndRest : Nat → OMS → List Tok → Option (OMS × List Tok)
    | 0, _, _ => none
    | n + 1, o, .word "and" :: r => do
      let (cs, r) := match r with
        | .word w :: r' => match consOfWord w with
          | some c => (some c, r')
          | none => (none, r)
        | _ => (none, r)
      let (o2, r') ← pPost n r
      pAndRest n (.union o cs o2) r'
    | _ + 1, o, r => some (o, r)
  pPost : Nat → List Tok → Option (OMS × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (o, r) ← pClos n ts
      pPostRest n none o r
  /-- postfix operators; `last` is the operator seen so far (mixing is a parse error) -/
  pPostRest : Nat → Option String → OMS → List Tok → Option (OMS × List Tok)
    | 0, _, _, _ => none
    | n + 1, last, o, .word w :: r =>
      if postfixOps.contains w then
        if last.isSome && last != some w then none else do
        let (o', r') ← pOne n w o r
        pPostRest n (some w) o' r'
      else some (o, .word w :: r)
    | _ + 1, _, o, r => some (o, r)
  pOne : Nat → String → OMS → List Tok → Option (OMS × List Tok)
    | 0, _, _, _ => none
    | n + 1, w, o, r =>
      if w == "with" then
        let (trans, r1) := pLangTransSeq "translation" n r
        match pSymMap n r1 with
        | some (sm, r2) => some (.translation o trans sm, r2)
        | none => if trans.isEmpty then none else some (.translation o trans [], r1)
      else if w == "hide" then
        let (trans, r1) := pLangTransSeq "along" n r
        match pSymList n r1 with
        | some (sl, r2) => some (.reduction o .remove trans sl, r2)
        | none => if trans.isEmpty then none else some (.reduction o .remove trans [], r1)
      else if w == "reveal" then
        (pSymList n r).map fun (sl, r') => (.reduction o .keep [] sl, r')
      else if w == "extract" then
        (pSymList n r).map fun (sl, r') => (.extraction o .keep sl, r')
      else if w == "remove" then
        (pSymList n r).map fun (sl, r') => (.extraction o .remove sl, r')
      else if w == "forget" || w == "keep" then do
        let k := if w == "keep" then RemovalKind.keep else .remove
        let (sl, r') ← pSymList n r
        match r' with
        | .word "keep" :: r'' => do
          let (lg, r3) ← pIRI r''
          pure (.approximation o k (some sl) (some lg), r3)
        | _ => pure (.approximation o k (some sl) none, r')
      else if w == "reject" || w == "select" then
        let k := if w == "select" then RemovalKind.keep else .remove
        match r with
        | .brace b :: r' => some (.filtering o k (.basic ⟨String.ofList b, true⟩), r')
        | _ => (pSymList n r).map fun (sl, r') => (.filtering o k (.syms sl), r')
      else none
  pClos : Nat → List Tok → Option (OMS × List Tok)
    | 0, _ => none
    | n + 1, ts => do
      let (o, r) ← pAtom n ts
      pClosRest n o r
  pClosRest : Nat → OMS → List Tok → Option (OMS × List Tok)
    | 0, _, _ => none
    | n + 1, o, .word w :: r =>
      match closureOfWord w, r with
      | some _, .brace _ :: _ => some (o, .word w :: r)
      | some t, _ =>
        let (circ, r1) := pSymSeq n r
        if circ.isEmpty then none else
        let (vars, r2) := match r1 with
          | .word "vars" :: r' => pSymSeq n r'
          | _ => ([], r1)
        pClosRest n (.closure o t circ vars) r2
      | none, _ => some (o, .word w :: r)
    | _ + 1, o, r => some (o, r)
  pAtom : Nat → List Tok → Option (OMS × List Tok)
    | 0, _ => none
    | n + 1, .brace b :: r =>
      let inner := tokenizeStr (String.ofList b)
      match inner.bind (fun ts => pOMS n ts) with
      | some (o, []) =>
        -- a group OMS; a group of a single reference or basic OMS is that OMS
        some (o, r)
      | _ => some (.extending (.closable (.basic ⟨String.ofList b, true⟩)), r)
    | n + 1, .word "combine" :: r => do
      let (es, r') ← pNetElems n r
      let (ex, r'') := match r' with
        | .word "excluding" :: r2 =>
          match pSymList n r2 with
          | some (xs, r3) => (xs.map ExcludedElement.ref, r3)
          | none => ([], r')
        | _ => ([], r')
      pure (.combination ⟨es, ex⟩, r'')
    | n + 1, .word w :: r =>
      if w == "logic" || w == "language" || w == "serialization" then do
        let (qs, r') ← pQuals n (.word w :: r)
        match r' with
        | .word ":" :: r'' => do
          let (o, r3) ← pGroup n r''
          pure (.qualified qs o, r3)
        | _ => none
      else (pExtending (.word w :: r)).map fun (e, r') => (.extending e, r')
    | _ + 1, ts => (pExtending ts).map fun (e, r') => (.extending e, r')
  pGroup : Nat → List Tok → Option (OMS × List Tok)
    | 0, _ => none
    | n + 1, .brace b :: r => do
      let inner ← tokenizeStr (String.ofList b)
      let (o, rest) ← pOMS n inner
      if rest.isEmpty then pure (o, r) else none
    | _ + 1, ts => (pIRI ts).map fun (i, r) => (.extending (.closable (.ref i none)), r)
  pQuals : Nat → List Tok → Option (List Qualification × List Tok)
    | 0, _ => none
    | n + 1, .word w :: r =>
      if w == "logic" || w == "language" || w == "serialization" then do
        let (i, r') ← pIRI r
        let q := if w == "logic" then Qualification.logic i
          else if w == "language" then .language i else .serialization i
        let (qs, r'') ← pQuals n r'
        pure (q :: qs, r'')
      else some ([], .word w :: r)
    | _ + 1, ts => some ([], ts)

/-- `OMSkeyword`. -/
def omsKeywordOf : String → Option OMSKeyword
  | "ontology" => some .ontology | "onto" => some .onto | "specification" => some .specification
  | "spec" => some .spec | "model" => some .model | "oms" => some .oms
  | _ => none

/-- `OMSDefinition ::= OMSkeyword OMSName '=' [ConservativityStrength] OMS 'end'`. -/
def pOMSDef (n : Nat) : List Tok → Option (OMSDefinition × List Tok)
  | .word kw :: rest => do
    let k ← omsKeywordOf kw
    let (name, r) ← pIRI rest
    match r with
    | .word "=" :: r1 => do
      let (cs, r2) := match r1 with
        | .word w :: r' => match consOfWord w with
          | some c => (some c, r')
          | none => (none, r1)
        | _ => (none, r1)
      let (o, r3) ← pOMS n r2
      match r3 with
      | .word "end" :: r4 => pure (⟨k, name, cs, o⟩, r4)
      | _ => none
    | _ => none
  | _ => none

/-- `PrefixBinding*` up to `)%`. -/
def pBindings : Nat → List Tok → Option (List PrefixBinding × List Tok)
  | 0, _ => none
  | _ + 1, .prefixClose :: r => some ([], r)
  | n + 1, .word p :: .iri i :: r => do
    let pfx := if p == ":" then none else some (String.ofList p.toList.dropLast)
    let (bs, r') ← pBindings n r
    pure (⟨pfx, i, none⟩ :: bs, r')
  | _, _ => none

/-- Library items: imports, qualifications, OMS definitions (other definitions are not
    parsed). -/
def pItems : Nat → List Tok → Option (List LibraryItem)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, .word "import" :: r => do
    let (i, r') ← pIRI r
    let is ← pItems n r'
    pure (.import_ i :: is)
  | n + 1, .word w :: r =>
    if w == "logic" || w == "language" || w == "serialization" then do
      let (i, r') ← pIRI r
      let q := if w == "logic" then Qualification.logic i
        else if w == "language" then .language i else .serialization i
      let is ← pItems n r'
      pure (.qualification q :: is)
    else do
      let (d, r') ← pOMSDef n (.word w :: r)
      let is ← pItems n r'
      pure (.definition (.oms d) :: is)
  | _, _ => none

/-- 9.3.2 `DOLLibrary ::= [PrefixMap] 'library' LibraryName Qualification LibraryItem*`: the first
    qualification of the items is the library's qualification. -/
def parseLibrary (s : String) : Option DOLLibrary := do
  let ts ← tokenizeStr s
  let fuel := 4 * ts.length + 8
  let (pm, r) ← (match ts with
    | .prefixOpen :: r => do let (bs, r') ← pBindings fuel r; pure (some bs, r')
    | _ => pure (none, ts) : Option (Option PrefixMap × List Tok))
  match r with
  | .word "library" :: r1 => do
    let (name, r2) ← pIRI r1
    let items ← pItems fuel r2
    match items with
    | .qualification q :: rest => pure ⟨pm, name, q, rest⟩
    | _ => none
  | _ => none

/-- Parse an OMS expression (all input consumed). -/
def parseOMS (s : String) : Option OMS := do
  let ts ← tokenizeStr s
  let (o, r) ← pOMS (4 * ts.length + 8) ts
  if r.isEmpty then pure o else none

/-! ## Checks -/

deriving instance DecidableEq for OMS


/-- `MyRepair = MyObservedSymptoms and EngineRepair` (M.3). -/
theorem parse_and : parseOMS "MyObservedSymptoms and EngineRepair" =
    some (.union (.extending (.closable (.ref (.curie none "MyObservedSymptoms") none))) none
      (.extending (.closable (.ref (.curie none "EngineRepair") none)))) := by
  decide +kernel

/-- `then` binds weaker than `and`: `A and B then C` is `(A and B) then C`. -/
theorem parse_and_then : parseOMS "A and B then C" =
    some (.extension (.union (.extending (.closable (.ref (.curie none "A") none))) none
        (.extending (.closable (.ref (.curie none "B") none)))) none none
      (.closable (.ref (.curie none "C") none))) := by
  decide +kernel

/-- Mixing two operators of the same precedence level without braces is a parse error. -/
theorem parse_mixed_error : parseOMS "A hide b with c |-> d" = none := by
  decide +kernel

/-- Repeating the same operator groups to the left. -/
theorem parse_hide_hide : parseOMS "A hide b hide c" =
    some (.reduction (.reduction (.extending (.closable (.ref (.curie none "A") none))) .remove [] [.curie none "b"])
      .remove [] [.curie none "c"]) := by
  decide +kernel

/-- With braces the mixed form parses. -/
theorem parse_mixed_braced : parseOMS "{ A hide b } with c |-> d" =
    some (.translation (.reduction (.extending (.closable (.ref (.curie none "A") none))) .remove [] [.curie none "b"])
      [] [.map (.curie none "c") (.curie none "d")]) := by
  decide +kernel

/-- The printer inserts the braces needed for re-parsing. -/
def mixedOMS : OMS :=
  .translation (.reduction (.extending (.closable (.ref (.curie none "A") none))) .remove [] [.curie none "b"])
      [] [.map (.curie none "c") (.curie none "d")]

theorem print_mixed : mixedOMS.print = "{ A hide b } with c |-> d" := by decide +kernel

theorem roundtrip_mixed : parseOMS mixedOMS.print = some mixedOMS := by decide +kernel

/-- `A and { B and C }`: the right operand of `and` is grouped. -/
def andRight : OMS :=
  .union (.extending (.closable (.ref (.curie none "A") none))) none
    (.union (.extending (.closable (.ref (.curie none "B") none))) none
      (.extending (.closable (.ref (.curie none "C") none))))

theorem roundtrip_andRight : parseOMS andRight.print = some andRight := by decide +kernel

/-- An M.3-style library: prefix map, logic, an OMS definition with `then %mcons` and an
    unbraced basic OMS (the propositional text is kept for `semBasic`). -/
theorem parse_engine_fragment :
    (parseLibrary "%prefix( log: <http://purl.net/DOL/logics/> )%\nlibrary Engine\nlogic log:Propositional\nspec EngineDiagnosis = EngineSymptoms\nthen %mcons\n  props worn_rings\n  . low_compression <=> worn_rings %(diagnosis6)%\nend").map
      (fun l => (l.prefixMap, l.qualification, l.items.length)) =
    some (some [⟨some "log", "http://purl.net/DOL/logics/", none⟩],
      .logic (.curie (some "log") "Propositional"), 1) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Dol
