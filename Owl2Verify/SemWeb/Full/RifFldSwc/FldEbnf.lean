import Owl2Verify.SemWeb.Full.RifFldSwc.FldSyntax

/-!
# RIF-FLD §2.10: EBNF grammar of the presentation syntax

Lean translation of Section 2.10 ("EBNF Grammar for the Presentation Syntax of
RIF-FLD") of <https://www.w3.org/TR/rif-fld/>, together with the shortcut expansion
of §2.3 / §3 ("we assume that all shortcuts have already been expanded, as defined in
[RIF-DTB]").

* Terminals are tokens (`Tok`). The text says "The EBNF syntax is not a concrete
  syntax: it does not address the details of how constants ... and variables are
  represented"; UNICODESTRING, ANGLEBRACKIRI, CURIE, NCName and the CONSTSHORT
  shortcuts of [RIF-DTB] are therefore single tokens.
* Every production is transcribed as a constructor of the concrete-syntax-tree types
  below (`Formula`, `Implies`, `Form`, `Atomic`, `Uniterm`, `FrameP`, `Termula`,
  `TermN`, `Expric`, `ListT`, `Aggregate`, `ModRef`, `Meta`, `Group`, `Document`, ...),
  one constructor per alternative, so a tree of these types *is* a derivation; its
  `yield` is the derived token string. A token string is in the language of the
  grammar iff it is the yield of some `Document` (or `Formula`, ...).
* `parseDocument` / `parseTermula` are an executable recursive-descent recogniser
  (fuel-bounded). It resolves the grammar's ambiguities (left recursion of `TERMULA
  '@' MODULEREF`, infix `=`, `#`, `##`, `:-`) by a fixed precedence; whenever it
  succeeds the tree it returns is a derivation whose yield is checked to be the input
  (`recognises`). Completeness of the parser for the (ambiguous) grammar is not proved.
* The extension points NEWCONNECTIVE, NEWQUANTIFIER, NEWAGGRFUNC and NEWTERM are
  actualised to nothing (the standard alphabet `StdAlph` has none).
* `Termula.toTerm` etc. map a derivation to the abstract syntax of §2.4 (`Fld.Term`),
  expanding the [RIF-DTB] shortcuts: prefix names via the Prefix directives, relative
  IRIs via the Base directive (IRI resolution, RFC 3986, is the parameter `resolve`).
-/

namespace Owl2Verify.SemWeb.Full.RifFldSwc.Fld.Ebnf

open Fld

/-! ## Terminals -/

/-- Keyword and punctuation terminals of the grammar. -/
inductive Kw where
  | document | dialect | base | prefix | import_ | module | group
  | and_ | or_ | neg | naf | exists_ | forall_ | external | list
  | lpar | rpar | lbrack | rbrack | lbrace | rbrace
  | imp | eq | hash | hash2 | arrow | at | bar | annOpen | annClose
  | aMin | aMax | aSum | aProd | aAvg | aCount | aSet | aBag
  deriving DecidableEq, Repr

/-- `Name ::= NCName | '"' UNICODESTRING '"'`. -/
inductive Name where
  | nc (s : String)
  | quoted (s : String)
  deriving DecidableEq, Repr

/-- `SYMSPACE ::= ANGLEBRACKIRI | CURIE`. -/
inductive SymSpace where
  | angle (iri : String)
  | curie (p l : String)
  deriving DecidableEq, Repr

/-- Tokens. `lit s sp` is `'"' s '"^^' SYMSPACE`; `angle`, `curie`, `str`, `int`,
`loc` are ANGLEBRACKIRI / CURIE and the CONSTSHORT forms of [RIF-DTB] (`<iri>`,
`p:l`, `"s"`, integers, `_s`); `ncname` an NCName; `var n` is `'?' Name`. A quoted
Name and a string shortcut are the same text, hence the same token `str`. -/
inductive Tok where
  | k (k : Kw)
  | lit (s : String) (sp : SymSpace)
  | angle (iri : String)
  | curie (p l : String)
  | str (s : String)
  | int (s : String)
  | loc (s : String)
  | ncname (s : String)
  | var (n : Name)
  deriving DecidableEq, Repr

def Name.tok : Name → Tok
  | .nc s => .ncname s
  | .quoted s => .str s

/-- `Const ::= '"' UNICODESTRING '"^^' SYMSPACE | CONSTSHORT`. -/
inductive Const where
  | full (s : String) (sp : SymSpace)
  | angle (iri : String)
  | curie (p l : String)
  | str (s : String)
  | int (s : String)
  | loc (s : String)
  deriving DecidableEq, Repr

def Const.tok : Const → Tok
  | .full s sp => .lit s sp
  | .angle i => .angle i
  | .curie p l => .curie p l
  | .str s => .str s
  | .int s => .int s
  | .loc s => .loc s

def Tok.toConst : Tok → Option Const
  | .lit s sp => some (.full s sp)
  | .angle i => some (.angle i)
  | .curie p l => some (.curie p l)
  | .str s => some (.str s)
  | .int s => some (.int s)
  | .loc s => some (.loc s)
  | _ => none

/-- `CONNECTIVE ::= 'And' | 'Or' | NEWCONNECTIVE` (no new connectives). -/
inductive Conn where
  | and_ | or_
  deriving DecidableEq, Repr

/-- `QUANTIFIER ::= ('Exists' | 'Forall' | NEWQUANTIFIER) Var*` (the symbol part). -/
inductive Quant where
  | exists_ | forall_
  deriving DecidableEq, Repr

/-- `AGGRFUNC ::= 'Min' | 'Max' | 'Sum' | 'Prod' | 'Avg' | 'Count' | 'Set' | 'Bag' | NEWAGGRFUNC`. -/
inductive AggrFn where
  | min | max | sum | prod | avg | count | set | bag
  deriving DecidableEq, Repr

def Conn.tok : Conn → Tok
  | .and_ => .k .and_
  | .or_ => .k .or_

def Quant.tok : Quant → Tok
  | .exists_ => .k .exists_
  | .forall_ => .k .forall_

def AggrFn.tok : AggrFn → Tok
  | .min => .k .aMin | .max => .k .aMax | .sum => .k .aSum | .prod => .k .aProd
  | .avg => .k .aAvg | .count => .k .aCount | .set => .k .aSet | .bag => .k .aBag

def AggrFn.ofTok : Tok → Option AggrFn
  | .k .aMin => some .min | .k .aMax => some .max | .k .aSum => some .sum
  | .k .aProd => some .prod | .k .aAvg => some .avg | .k .aCount => some .count
  | .k .aSet => some .set | .k .aBag => some .bag
  | _ => none

/-! ## Productions (derivation trees) -/

mutual
/-- `IRIMETA ::= '(*' Const? (Frame | 'And' '(' Frame* ')')? '*)'` -/
inductive Meta where
  | mk (id : Option Const) (body : Option MetaBody)
/-- the optional metadata part of IRIMETA -/
inductive MetaBody where
  | frame (f : FrameP)
  | and_ (fs : List FrameP)
/-- `FORMULA ::= Implies | IRIMETA? CONNECTIVE '(' FORMULA* ')' | IRIMETA? QUANTIFIER
'(' FORMULA ')' | IRIMETA? 'Neg' FORMULA | IRIMETA? 'Naf' FORMULA | IRIMETA? FORMULA
'@' MODULEREF | FORM` -/
inductive Formula where
  | implies (i : Implies)
  | conn (m : Option Meta) (c : Conn) (args : List Formula)
  | quant (m : Option Meta) (q : Quant) (vs : List Name) (body : Formula)
  | neg (m : Option Meta) (f : Formula)
  | naf (m : Option Meta) (f : Formula)
  | remote (m : Option Meta) (f : Formula) (r : ModRef)
  | form (f : Form)
/-- `Implies ::= IRIMETA? FORMULA ':-' FORMULA` -/
inductive Implies where
  | mk (m : Option Meta) (head body : Formula)
/-- `FORM ::= IRIMETA? (Var | ATOMIC | 'External' '(' ATOMIC LOCATOR? ')')`
(LOCATOR: the basic form `<IRI>`). -/
inductive Form where
  | var (m : Option Meta) (v : Name)
  | atomic (m : Option Meta) (a : Atomic)
  | external (m : Option Meta) (a : Atomic) (loc : Option String)
/-- `ATOMIC ::= Const | Atom | Equal | Member | Subclass | Frame`, with `Atom ::=
UNITERM`, `Equal ::= TERMULA '=' TERMULA`, `Member ::= TERMULA '#' TERMULA`,
`Subclass ::= TERMULA '##' TERMULA`. -/
inductive Atomic where
  | const (c : Const)
  | atom (u : Uniterm)
  | equal (l r : Termula)
  | member (l r : Termula)
  | subclass (l r : Termula)
  | frame (f : FrameP)
/-- `UNITERM ::= TERMULA '(' (TERMULA* | (Name '->' TERMULA)*) ')'` -/
inductive Uniterm where
  | pos (op : Termula) (args : List Termula)
  | named (op : Termula) (args : List (Name × Termula))
/-- `Frame ::= TERMULA '[' (TERMULA '->' TERMULA)* ']'` -/
inductive FrameP where
  | mk (obj : Termula) (slots : List (Termula × Termula))
/-- `TERMULA ::= Implies | IRIMETA? CONNECTIVE '(' TERMULA* ')' | IRIMETA? QUANTIFIER
'(' TERMULA ')' | IRIMETA? 'Neg' TERMULA | IRIMETA? 'Naf' TERMULA | IRIMETA? TERMULA
'@' MODULEREF | TERM` -/
inductive Termula where
  | implies (i : Implies)
  | conn (m : Option Meta) (c : Conn) (args : List Termula)
  | quant (m : Option Meta) (q : Quant) (vs : List Name) (body : Termula)
  | neg (m : Option Meta) (t : Termula)
  | naf (m : Option Meta) (t : Termula)
  | remote (m : Option Meta) (t : Termula) (r : ModRef)
  | term (t : TermN)
/-- `TERM ::= IRIMETA? (Var | EXPRIC | List | 'External' '(' EXPRIC LOCATOR? ')' |
AGGREGATE | NEWTERM)` (no NEWTERM kinds). -/
inductive TermN where
  | var (m : Option Meta) (v : Name)
  | expric (m : Option Meta) (e : Expric)
  | list (m : Option Meta) (l : ListT)
  | external (m : Option Meta) (e : Expric) (loc : Option String)
  | aggregate (m : Option Meta) (a : Aggregate)
/-- `EXPRIC ::= Const | Expr | Equal | Member | Subclass | Frame`, `Expr ::= UNITERM`. -/
inductive Expric where
  | const (c : Const)
  | expr (u : Uniterm)
  | equal (l r : Termula)
  | member (l r : Termula)
  | subclass (l r : Termula)
  | frame (f : FrameP)
/-- `List ::= 'List' '(' TERM* ')' | 'List' '(' TERM+ '|' TERM ')'` (TERM+ as a first
element and the rest). -/
inductive ListT where
  | closed (ts : List TermN)
  | open_ (t : TermN) (ts : List TermN) (rest : TermN)
/-- `AGGREGATE ::= AGGRFUNC '{' Var ('[' Var+ ']')? '|' FORMULA '}'` -/
inductive Aggregate where
  | mk (f : AggrFn) (v : Name) (grp : Option (Name × List Name)) (body : Formula)
/-- `MODULEREF ::= Var | Const | Expr` -/
inductive ModRef where
  | var (v : Name)
  | const (c : Const)
  | expr (u : Uniterm)
end

/-- `Group ::= IRIMETA? 'Group' '(' (FORMULA | Group)* ')'` -/
inductive Group where
  | mk (m : Option Meta) (items : List (Sum Formula Group))

/-- `Dialect ::= 'Dialect' '(' Name ')'`, `Base ::= 'Base' '(' ANGLEBRACKIRI ')'`,
`Prefix ::= 'Prefix' '(' NCName ANGLEBRACKIRI ')'`, `Import ::= IRIMETA? 'Import' '('
LOCATOR PROFILE? ')'` (`PROFILE ::= ANGLEBRACKIRI`), `Module ::= IRIMETA? 'Module' '('
(Const | Expr) LOCATOR ')'`. -/
structure ImportD where
  m : Option Meta
  loc : String
  profile : Option String

inductive ModName where
  | const (c : Const)
  | expr (u : Uniterm)

structure ModuleD where
  m : Option Meta
  name : ModName
  loc : String

/-- `Document ::= IRIMETA? 'Document' '(' Dialect? Base? Prefix* Import* Module* Group? ')'` -/
structure Document where
  m : Option Meta
  dialect : Option Name
  base : Option String
  prefixes : List (String × String)
  imports : List ImportD
  modules : List ModuleD
  group : Option Group

/-! ## Yield of a derivation -/

def Name.y (n : Name) : List Tok := [n.tok]
def varsY (vs : List Name) : List Tok := vs.map (fun v => Tok.var v)
def locY : Option String → List Tok
  | none => []
  | some l => [.angle l]

mutual
def Meta.y : Meta → List Tok
  | .mk id b => [.k .annOpen] ++ (match id with | some c => [c.tok] | none => []) ++
      (match b with | some b => MetaBody.y b | none => []) ++ [.k .annClose]
def MetaBody.y : MetaBody → List Tok
  | .frame f => FrameP.y f
  | .and_ fs => [.k .and_, .k .lpar] ++ framesY fs ++ [.k .rpar]
def framesY : List FrameP → List Tok
  | [] => []
  | f :: fs => FrameP.y f ++ framesY fs
def metaY : Option Meta → List Tok
  | none => []
  | some m => Meta.y m
def Formula.y : Formula → List Tok
  | .implies i => Implies.y i
  | .conn m c args => metaY m ++ [c.tok, .k .lpar] ++ formulasY args ++ [.k .rpar]
  | .quant m q vs b => metaY m ++ [q.tok] ++ varsY vs ++ [.k .lpar] ++ Formula.y b ++ [.k .rpar]
  | .neg m f => metaY m ++ [.k .neg] ++ Formula.y f
  | .naf m f => metaY m ++ [.k .naf] ++ Formula.y f
  | .remote m f r => metaY m ++ Formula.y f ++ [.k .at] ++ ModRef.y r
  | .form f => Form.y f
def formulasY : List Formula → List Tok
  | [] => []
  | f :: fs => Formula.y f ++ formulasY fs
def Implies.y : Implies → List Tok
  | .mk m h b => metaY m ++ Formula.y h ++ [.k .imp] ++ Formula.y b
def Form.y : Form → List Tok
  | .var m v => metaY m ++ [.var v]
  | .atomic m a => metaY m ++ Atomic.y a
  | .external m a l => metaY m ++ [.k .external, .k .lpar] ++ Atomic.y a ++ locY l ++ [.k .rpar]
def Atomic.y : Atomic → List Tok
  | .const c => [c.tok]
  | .atom u => Uniterm.y u
  | .equal l r => Termula.y l ++ [.k .eq] ++ Termula.y r
  | .member l r => Termula.y l ++ [.k .hash] ++ Termula.y r
  | .subclass l r => Termula.y l ++ [.k .hash2] ++ Termula.y r
  | .frame f => FrameP.y f
def Uniterm.y : Uniterm → List Tok
  | .pos op args => Termula.y op ++ [.k .lpar] ++ termulasY args ++ [.k .rpar]
  | .named op args => Termula.y op ++ [.k .lpar] ++ namedY args ++ [.k .rpar]
def namedY : List (Name × Termula) → List Tok
  | [] => []
  | (n, t) :: rest => [n.tok, .k .arrow] ++ Termula.y t ++ namedY rest
def FrameP.y : FrameP → List Tok
  | .mk o sl => Termula.y o ++ [.k .lbrack] ++ slotsY sl ++ [.k .rbrack]
def slotsY : List (Termula × Termula) → List Tok
  | [] => []
  | (a, b) :: rest => Termula.y a ++ [.k .arrow] ++ Termula.y b ++ slotsY rest
def Termula.y : Termula → List Tok
  | .implies i => Implies.y i
  | .conn m c args => metaY m ++ [c.tok, .k .lpar] ++ termulasY args ++ [.k .rpar]
  | .quant m q vs b => metaY m ++ [q.tok] ++ varsY vs ++ [.k .lpar] ++ Termula.y b ++ [.k .rpar]
  | .neg m t => metaY m ++ [.k .neg] ++ Termula.y t
  | .naf m t => metaY m ++ [.k .naf] ++ Termula.y t
  | .remote m t r => metaY m ++ Termula.y t ++ [.k .at] ++ ModRef.y r
  | .term t => TermN.y t
def termulasY : List Termula → List Tok
  | [] => []
  | t :: ts => Termula.y t ++ termulasY ts
def TermN.y : TermN → List Tok
  | .var m v => metaY m ++ [.var v]
  | .expric m e => metaY m ++ Expric.y e
  | .list m l => metaY m ++ ListT.y l
  | .external m e l => metaY m ++ [.k .external, .k .lpar] ++ Expric.y e ++ locY l ++ [.k .rpar]
  | .aggregate m a => metaY m ++ Aggregate.y a
def termsY : List TermN → List Tok
  | [] => []
  | t :: ts => TermN.y t ++ termsY ts
def Expric.y : Expric → List Tok
  | .const c => [c.tok]
  | .expr u => Uniterm.y u
  | .equal l r => Termula.y l ++ [.k .eq] ++ Termula.y r
  | .member l r => Termula.y l ++ [.k .hash] ++ Termula.y r
  | .subclass l r => Termula.y l ++ [.k .hash2] ++ Termula.y r
  | .frame f => FrameP.y f
def ListT.y : ListT → List Tok
  | .closed ts => [.k .list, .k .lpar] ++ termsY ts ++ [.k .rpar]
  | .open_ t ts r => [.k .list, .k .lpar] ++ TermN.y t ++ termsY ts ++ [.k .bar] ++ TermN.y r ++ [.k .rpar]
def Aggregate.y : Aggregate → List Tok
  | .mk f v g b => [f.tok, .k .lbrace, .var v] ++
      (match g with | some (g1, gs) => [.k .lbrack] ++ varsY (g1 :: gs) ++ [.k .rbrack] | none => []) ++
      [.k .bar] ++ Formula.y b ++ [.k .rbrace]
def ModRef.y : ModRef → List Tok
  | .var v => [.var v]
  | .const c => [c.tok]
  | .expr u => Uniterm.y u
end

mutual
def Group.y : Group → List Tok
  | .mk m items => metaY m ++ [.k .group, .k .lpar] ++ itemsY items ++ [.k .rpar]
def itemsY : List (Sum Formula Group) → List Tok
  | [] => []
  | .inl f :: rest => Formula.y f ++ itemsY rest
  | .inr g :: rest => Group.y g ++ itemsY rest
end

def ModName.y : ModName → List Tok
  | .const c => [c.tok]
  | .expr u => Uniterm.y u

def ImportD.y (i : ImportD) : List Tok :=
  metaY i.m ++ [.k .import_, .k .lpar, .angle i.loc] ++ locY i.profile ++ [.k .rpar]

def ModuleD.y (d : ModuleD) : List Tok :=
  metaY d.m ++ [.k .module, .k .lpar] ++ d.name.y ++ [.angle d.loc, .k .rpar]

def Document.y (d : Document) : List Tok :=
  metaY d.m ++ [.k .document, .k .lpar] ++
  (match d.dialect with | some n => [.k .dialect, .k .lpar, n.tok, .k .rpar] | none => []) ++
  (match d.base with | some b => [.k .base, .k .lpar, .angle b, .k .rpar] | none => []) ++
  d.prefixes.flatMap (fun p => [.k .prefix, .k .lpar, .ncname p.1, .angle p.2, .k .rpar]) ++
  d.imports.flatMap ImportD.y ++ d.modules.flatMap ModuleD.y ++
  (match d.group with | some g => g.y | none => []) ++ [.k .rpar]

/-! ## FORMULA as a sub-language of TERMULA

FORMULA and TERMULA have the same alternatives except that FORMULA ends in FORM (Var,
ATOMIC, External of an ATOMIC) where TERMULA ends in TERM (which adds lists,
aggregates and NEWTERM). `Termula.toFormula` re-reads a TERMULA derivation as a
FORMULA derivation with the same yield, when there is one. -/

def Expric.toAtomic : Expric → Atomic
  | .const c => .const c
  | .expr u => .atom u
  | .equal l r => .equal l r
  | .member l r => .member l r
  | .subclass l r => .subclass l r
  | .frame f => .frame f

mutual
def Termula.toFormula : Termula → Option Formula
  | .implies i => some (.implies i)
  | .conn m c args => (Termula.toFormulas args).map (Formula.conn m c)
  | .quant m q vs b => (Termula.toFormula b).map (Formula.quant m q vs)
  | .neg m t => (Termula.toFormula t).map (Formula.neg m)
  | .naf m t => (Termula.toFormula t).map (Formula.naf m)
  | .remote m t r => (Termula.toFormula t).map (fun f => Formula.remote m f r)
  | .term (.var m v) => some (.form (.var m v))
  | .term (.expric m e) => some (.form (.atomic m e.toAtomic))
  | .term (.external m e l) => some (.form (.external m e.toAtomic l))
  | .term _ => none
def Termula.toFormulas : List Termula → Option (List Formula)
  | [] => some []
  | t :: ts => match Termula.toFormula t, Termula.toFormulas ts with
    | some f, some fs => some (f :: fs)
    | _, _ => none
end

/-! ## Recursive-descent recogniser

`n` is fuel (depth bound; modelling device). Precedence (tightest first): postfix
`( ... )` and `[ ... ]`; infix `=`, `#`, `##`; postfix `@ MODULEREF`; infix `:-`;
an IRIMETA prefix applies to the whole expression that follows it. -/

def setMeta (m : Option Meta) (t : Termula) : Termula :=
  match m with
  | none => t
  | some _ => match t with
    | .implies (.mk _ h b) => .implies (.mk m h b)
    | .conn _ c a => .conn m c a
    | .quant _ q vs b => .quant m q vs b
    | .neg _ x => .neg m x
    | .naf _ x => .naf m x
    | .remote _ x r => .remote m x r
    | .term (.var _ v) => .term (.var m v)
    | .term (.expric _ e) => .term (.expric m e)
    | .term (.list _ l) => .term (.list m l)
    | .term (.external _ e l) => .term (.external m e l)
    | .term (.aggregate _ a) => .term (.aggregate m a)

def expect (k : Kw) : List Tok → Option (List Tok)
  | .k k' :: rest => if k = k' then some rest else none
  | _ => none

/-- Variables `?V1 ... ?Vn` (Var*). -/
def pVars : List Tok → List Name × List Tok
  | .var v :: rest => let (vs, r) := pVars rest; (v :: vs, r)
  | ts => ([], ts)

mutual
/-- IRIMETA (after `(*`). -/
def pMeta : Nat → List Tok → Option (Meta × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match expect .annOpen ts with
    | none => none
    | some ts =>
      -- optional identifier: a constant not immediately followed by `[`
      let (id, ts) := match ts with
        | t :: t2 :: rest => match t.toConst, t2 with
          | some _, .k .lbrack => (none, t :: t2 :: rest)
          | some c, _ => (some c, t2 :: rest)
          | none, _ => (none, t :: t2 :: rest)
        | ts => (none, ts)
      match ts with
      | .k .annClose :: rest => some (.mk id none, rest)
      | .k .and_ :: .k .lpar :: rest =>
        match pFrames n rest with
        | some (fs, .k .rpar :: .k .annClose :: rest) => some (.mk id (some (.and_ fs)), rest)
        | _ => none
      | ts =>
        match pFrame n ts with
        | some (f, .k .annClose :: rest) => some (.mk id (some (.frame f)), rest)
        | _ => none
def pFrame : Nat → List Tok → Option (FrameP × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pPost n ts with
    | some (.term (.expric none (.frame f)), rest) => some (f, rest)
    | _ => none
def pFrames : Nat → List Tok → Option (List FrameP × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .k .rpar :: _ => some ([], ts)
    | _ => match pFrame n ts with
      | some (f, rest) => (pFrames n rest).map (fun (fs, r) => (f :: fs, r))
      | none => none
/-- TERMULA (lowest precedence: `:-`), with an optional IRIMETA prefix. -/
def pTermula : Nat → List Tok → Option (Termula × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    let (m, ts) := match ts with
      | .k .annOpen :: _ => match pMeta n ts with
        | some (m, r) => (some m, r)
        | none => (none, ts)
      | _ => (none, ts)
    match pRemote n ts with
    | none => none
    | some (a, .k .imp :: rest) =>
      match pRemote n rest with
      | some (b, rest) =>
        match a.toFormula, b.toFormula with
        | some fa, some fb => some (.implies (.mk m fa fb), rest)
        | _, _ => none
      | none => none
    | some (a, rest) => some (setMeta m a, rest)
/-- `TERMULA '@' MODULEREF` (left-recursive, iterated). -/
def pRemote : Nat → List Tok → Option (Termula × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pBin n ts with
    | some (a, rest) => pAtLoop n a rest
    | none => none
def pAtLoop : Nat → Termula → List Tok → Option (Termula × List Tok)
  | 0, _, _ => none
  | n + 1, a, ts =>
    match ts with
    | .k .at :: rest =>
      match pModRef n rest with
      | some (r, rest) => pAtLoop n (.remote none a r) rest
      | none => none
    | _ => some (a, ts)
/-- MODULEREF ::= Var | Const | Expr -/
def pModRef : Nat → List Tok → Option (ModRef × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .var v :: rest => some (.var v, rest)
    | t :: .k .lpar :: rest =>
      match t.toConst with
      | some c => (pArgs n rest).map (fun (u, r) => (.expr (u (.term (.expric none (.const c)))), r))
      | none => none
    | t :: rest => t.toConst.map (fun c => (.const c, rest))
    | [] => none
/-- infix `=`, `#`, `##` -/
def pBin : Nat → List Tok → Option (Termula × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pPost n ts with
    | some (a, .k .eq :: rest) => (pPost n rest).map (fun (b, r) => (.term (.expric none (.equal a b)), r))
    | some (a, .k .hash :: rest) => (pPost n rest).map (fun (b, r) => (.term (.expric none (.member a b)), r))
    | some (a, .k .hash2 :: rest) => (pPost n rest).map (fun (b, r) => (.term (.expric none (.subclass a b)), r))
    | r => r
/-- primary followed by `( ... )` / `[ ... ]` postfixes -/
def pPost : Nat → List Tok → Option (Termula × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match pPrim n ts with
    | some (a, rest) => pPostLoop n a rest
    | none => none
def pPostLoop : Nat → Termula → List Tok → Option (Termula × List Tok)
  | 0, _, _ => none
  | n + 1, a, ts =>
    match ts with
    | .k .lpar :: rest =>
      match pArgs n rest with
      | some (u, rest) => pPostLoop n (.term (.expric none (.expr (u a)))) rest
      | none => none
    | .k .lbrack :: rest =>
      match pSlots n rest with
      | some (sl, .k .rbrack :: rest) => pPostLoop n (.term (.expric none (.frame (.mk a sl)))) rest
      | _ => none
    | _ => some (a, ts)
/-- the argument part of UNITERM after `(`: positional or named, up to `)` -/
def pArgs : Nat → List Tok → Option ((Termula → Uniterm) × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .ncname _ :: .k .arrow :: _ | .str _ :: .k .arrow :: _ =>
      match pNamed n ts with
      | some (as, .k .rpar :: rest) => some ((fun op => .named op as), rest)
      | _ => none
    | _ =>
      match pTermulas n ts with
      | some (as, .k .rpar :: rest) => some ((fun op => .pos op as), rest)
      | _ => none
def pNamed : Nat → List Tok → Option (List (Name × Termula) × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .ncname s :: .k .arrow :: rest =>
      match pTermula n rest with
      | some (t, rest) => (pNamed n rest).map (fun (as, r) => ((.nc s, t) :: as, r))
      | none => none
    | .str s :: .k .arrow :: rest =>
      match pTermula n rest with
      | some (t, rest) => (pNamed n rest).map (fun (as, r) => ((.quoted s, t) :: as, r))
      | none => none
    | _ => some ([], ts)
/-- TERMULA* up to a closing `)` -/
def pTermulas : Nat → List Tok → Option (List Termula × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .k .rpar :: _ => some ([], ts)
    | _ => match pTermula n ts with
      | some (t, rest) => (pTermulas n rest).map (fun (as, r) => (t :: as, r))
      | none => none
/-- frame slots `(TERMULA '->' TERMULA)*` up to `]` -/
def pSlots : Nat → List Tok → Option (List (Termula × Termula) × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .k .rbrack :: _ => some ([], ts)
    | _ => match pTermula n ts with
      | some (a, .k .arrow :: rest) =>
        match pTermula n rest with
        | some (b, rest) => (pSlots n rest).map (fun (sl, r) => ((a, b) :: sl, r))
        | none => none
      | _ => none
/-- TERM* (list elements) up to `)` or `|` -/
def pTerms : Nat → List Tok → Option (List TermN × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .k .rpar :: _ | .k .bar :: _ => some ([], ts)
    | _ => match pBin n ts with
      | some (.term t, rest) => (pTerms n rest).map (fun (as, r) => (t :: as, r))
      | _ => none
/-- primaries: Var, Const, connectives, quantifiers, Neg, Naf, External, List, aggregates -/
def pPrim : Nat → List Tok → Option (Termula × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .var v :: rest => some (.term (.var none v), rest)
    | .k .and_ :: .k .lpar :: rest =>
      match pTermulas n rest with
      | some (as, .k .rpar :: rest) => some (.conn none .and_ as, rest)
      | _ => none
    | .k .or_ :: .k .lpar :: rest =>
      match pTermulas n rest with
      | some (as, .k .rpar :: rest) => some (.conn none .or_ as, rest)
      | _ => none
    | .k .exists_ :: rest =>
      let (vs, rest) := pVars rest
      match rest with
      | .k .lpar :: rest => match pTermula n rest with
        | some (b, .k .rpar :: rest) => some (.quant none .exists_ vs b, rest)
        | _ => none
      | _ => none
    | .k .forall_ :: rest =>
      let (vs, rest) := pVars rest
      match rest with
      | .k .lpar :: rest => match pTermula n rest with
        | some (b, .k .rpar :: rest) => some (.quant none .forall_ vs b, rest)
        | _ => none
      | _ => none
    | .k .neg :: rest => (pBin n rest).map (fun (a, r) => (.neg none a, r))
    | .k .naf :: rest => (pBin n rest).map (fun (a, r) => (.naf none a, r))
    | .k .external :: .k .lpar :: rest =>
      match pBin n rest with
      | some (.term (.expric none e), .angle l :: .k .rpar :: rest) => some (.term (.external none e (some l)), rest)
      | some (.term (.expric none e), .k .rpar :: rest) => some (.term (.external none e none), rest)
      | _ => none
    | .k .list :: .k .lpar :: rest =>
      match pTerms n rest with
      | some (as, .k .rpar :: rest) => some (.term (.list none (.closed as)), rest)
      | some (a :: as, .k .bar :: rest) =>
        match pBin n rest with
        | some (.term r, .k .rpar :: rest) => some (.term (.list none (.open_ a as r)), rest)
        | _ => none
      | _ => none
    | t :: .k .lbrace :: .var v :: rest =>
      match AggrFn.ofTok t with
      | none => none
      | some f =>
        let (g, rest) : Option (Name × List Name) × List Tok := match rest with
          | .k .lbrack :: rest => match pVars rest with
            | (g1 :: gs, .k .rbrack :: rest) => (some (g1, gs), rest)
            | _ => (none, .k .lbrack :: rest)
          | _ => (none, rest)
        match rest with
        | .k .bar :: rest =>
          match pTermula n rest with
          | some (b, .k .rbrace :: rest) =>
            (b.toFormula).map (fun fb => (.term (.aggregate none (.mk f v g fb)), rest))
          | _ => none
        | _ => none
    | t :: rest => t.toConst.map (fun c => (.term (.expric none (.const c)), rest))
    | [] => none
end

mutual
/-- `Group ::= IRIMETA? 'Group' '(' (FORMULA | Group)* ')'` -/
def pGroup : Nat → List Tok → Option (Group × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    let (m, ts) := match ts with
      | .k .annOpen :: _ => match pMeta (8 * ts.length + 8) ts with
        | some (m, r) => (some m, r)
        | none => (none, ts)
      | _ => (none, ts)
    match ts with
    | .k .group :: .k .lpar :: rest =>
      match pItems n rest with
      | some (items, .k .rpar :: rest) => some (.mk m items, rest)
      | _ => none
    | _ => none
def pItems : Nat → List Tok → Option (List (Sum Formula Group) × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    match ts with
    | .k .rpar :: _ => some ([], ts)
    | _ =>
      match pGroup n ts with
      | some (g, rest) => (pItems n rest).map (fun (is, r) => (.inr g :: is, r))
      | none =>
        match pTermula (8 * ts.length + 8) ts with
        | some (t, rest) =>
          match t.toFormula with
          | some f => (pItems n rest).map (fun (is, r) => (.inl f :: is, r))
          | none => none
        | none => none
end

/-- Fuel used by the recogniser: a bound on the nesting depth. -/
def fuel (ts : List Tok) : Nat := 8 * ts.length + 8

def pPrefixes : List Tok → List (String × String) × List Tok
  | .k .prefix :: .k .lpar :: .ncname p :: .angle i :: .k .rpar :: rest =>
    let (ps, r) := pPrefixes rest; ((p, i) :: ps, r)
  | ts => ([], ts)

def pImports : Nat → List Tok → List ImportD × List Tok
  | 0, ts => ([], ts)
  | n + 1, ts =>
    let (m, ts') := match ts with
      | .k .annOpen :: _ => match pMeta (fuel ts) ts with
        | some (m, r) => (some m, r)
        | none => (none, ts)
      | _ => (none, ts)
    match ts' with
    | .k .import_ :: .k .lpar :: .angle l :: .k .rpar :: rest =>
      let (is, r) := pImports n rest; (⟨m, l, none⟩ :: is, r)
    | .k .import_ :: .k .lpar :: .angle l :: .angle p :: .k .rpar :: rest =>
      let (is, r) := pImports n rest; (⟨m, l, some p⟩ :: is, r)
    | _ => ([], ts)

def pModules : Nat → List Tok → List ModuleD × List Tok
  | 0, ts => ([], ts)
  | n + 1, ts =>
    let (m, ts') := match ts with
      | .k .annOpen :: _ => match pMeta (fuel ts) ts with
        | some (m, r) => (some m, r)
        | none => (none, ts)
      | _ => (none, ts)
    match ts' with
    | .k .module :: .k .lpar :: rest =>
      match pModRef (fuel rest) rest with
      | some (.const c, .angle l :: .k .rpar :: rest) =>
        let (ms, r) := pModules n rest; (⟨m, .const c, l⟩ :: ms, r)
      | some (.expr u, .angle l :: .k .rpar :: rest) =>
        let (ms, r) := pModules n rest; (⟨m, .expr u, l⟩ :: ms, r)
      | _ => ([], ts)
    | _ => ([], ts)

/-- Document recogniser. -/
def parseDocument (ts : List Tok) : Option Document :=
  let (m, ts) := match ts with
    | .k .annOpen :: _ => match pMeta (fuel ts) ts with
      | some (m, r) => (some m, r)
      | none => (none, ts)
    | _ => (none, ts)
  match ts with
  | .k .document :: .k .lpar :: ts =>
    let (dia, ts) := match ts with
      | .k .dialect :: .k .lpar :: t :: .k .rpar :: rest => match t with
        | .ncname s => (some (Name.nc s), rest)
        | .str s => (some (Name.quoted s), rest)
        | _ => (none, ts)
      | _ => (none, ts)
    let (b, ts) := match ts with
      | .k .base :: .k .lpar :: .angle i :: .k .rpar :: rest => (some i, rest)
      | _ => (none, ts)
    let (ps, ts) := pPrefixes ts
    let (is, ts) := pImports ts.length ts
    let (ms, ts) := pModules ts.length ts
    match ts with
    | [.k .rpar] => some ⟨m, dia, b, ps, is, ms, none⟩
    | _ => match pGroup (fuel ts) ts with
      | some (g, [.k .rpar]) => some ⟨m, dia, b, ps, is, ms, some g⟩
      | _ => none
  | _ => none

/-- `ts` is recognised as a Document, and the derivation found yields exactly `ts`. -/
def recognisesDocument (ts : List Tok) : Bool :=
  match parseDocument ts with
  | some d => d.y == ts
  | none => false

/-- `ts` is recognised as a FORMULA. -/
def recognisesFormula (ts : List Tok) : Bool :=
  match pTermula (fuel ts) ts with
  | some (t, []) => match t.toFormula with
    | some f => f.y == ts
    | none => false
  | _ => false

/-- `ts` is recognised as a TERMULA. -/
def recognisesTermula (ts : List Tok) : Bool :=
  match pTermula (fuel ts) ts with
  | some (t, []) => t.y == ts
  | _ => false

/-- Soundness of the recogniser, by construction: success exhibits a derivation tree
whose yield is the input. -/
theorem recognisesDocument_sound (ts : List Tok) (h : recognisesDocument ts = true) :
    ∃ d : Document, d.y = ts := by
  unfold recognisesDocument at h
  split at h
  · next d _ => exact ⟨d, by simpa using h⟩
  · cases h

theorem recognisesFormula_sound (ts : List Tok) (h : recognisesFormula ts = true) :
    ∃ f : Formula, f.y = ts := by
  unfold recognisesFormula at h
  split at h
  · next t _ =>
    split at h
    · next f _ => exact ⟨f, by simpa using h⟩
    · cases h
  · cases h

theorem recognisesTermula_sound (ts : List Tok) (h : recognisesTermula ts = true) :
    ∃ t : Termula, t.y = ts := by
  unfold recognisesTermula at h
  split at h
  · next t _ => exact ⟨t, by simpa using h⟩
  · cases h

/-! ## From derivations to abstract syntax (§2.3 shortcut expansion, §2.4 terms)

`Env`: the Prefix directives in force, the Base IRI, and the IRI-resolution parameter
(RFC 3986, delegated). The [RIF-DTB] shortcuts: `<iri>` is `"iri"^^rif:iri` (resolved
against the base), `p:l` is `"exp(p)l"^^rif:iri`, `"s"` is `"s"^^xs:string`, an integer
`n` is `"n"^^xs:integer`, `_s` is `"s"^^rif:local`; in `"s"^^p:l` the symbol space
CURIE is expanded likewise. -/

structure Env where
  prefixes : List (String × String)
  base : Option String
  resolve : String → String → String

def rifNS : String := "http://www.w3.org/2007/rif#"
def xsNS : String := "http://www.w3.org/2001/XMLSchema#"

/-- Prefixes predefined in the examples of the specification (`rif`, `xs`, `rdf`,
`rdfs`, `pred`, `func`), used when a document does not declare them. -/
def stdPrefixes : List (String × String) :=
  [("rif", rifNS), ("xs", xsNS), ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
   ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("pred", "http://www.w3.org/2007/rif-builtin-predicate#"),
   ("func", "http://www.w3.org/2007/rif-builtin-function#")]

def Env.expand (E : Env) (p l : String) : String :=
  match (E.prefixes ++ stdPrefixes).find? (fun q => q.1 == p) with
  | some q => q.2 ++ l
  | none => p ++ ":" ++ l

def Env.iri (E : Env) (i : String) : String :=
  match E.base with
  | some b => E.resolve b i
  | none => i

/-- A simple resolver used in the examples: an IRI containing `:` is absolute,
otherwise it is appended to the base (enough for the specification's examples; not
RFC 3986). -/
def simpleResolve (b r : String) : String := if r.toList.contains ':' then r else b ++ r

def Env.space (E : Env) : SymSpace → String
  | .angle i => E.iri i
  | .curie p l => E.expand p l

def Const.expand (E : Env) : Const → RConst
  | .full s sp => ⟨s, E.space sp⟩
  | .angle i => ⟨E.iri i, rifNS ++ "iri"⟩
  | .curie p l => ⟨E.expand p l, rifNS ++ "iri"⟩
  | .str s => ⟨s, xsNS ++ "string"⟩
  | .int s => ⟨s, xsNS ++ "integer"⟩
  | .loc s => ⟨s, rifNS ++ "local"⟩

def Name.str : Name → String
  | .nc s => s
  | .quoted s => s

def AggrFn.toFld : AggrFn → Fld.AggrFunc StdAlph
  | .min => .min | .max => .max | .sum => .sum | .prod => .prod
  | .avg => .avg | .count => .count | .set => .set | .bag => .bag

abbrev FTerm := Fld.Term StdAlph

mutual
def Meta.toAnnot (E : Env) : Meta → Option RConst × Option FTerm
  | .mk id b => (id.map (Const.expand E), match b with
      | some b => some (MetaBody.toTerm E b)
      | none => none)
def MetaBody.toTerm (E : Env) : MetaBody → FTerm
  | .frame f => FrameP.toTerm E f
  | .and_ fs => Term.And (framesToTerm E fs)
def framesToTerm (E : Env) : List FrameP → List FTerm
  | [] => []
  | f :: fs => FrameP.toTerm E f :: framesToTerm E fs
def annotate (E : Env) : Option Meta → FTerm → FTerm
  | none, t => t
  | some m, t => let a := Meta.toAnnot E m; .annot a.1 a.2 t
def Formula.toTerm (E : Env) : Formula → FTerm
  | .implies i => Implies.toTerm E i
  | .conn m c args => annotate E m (.fml (.conn (match c with | .and_ => .and_ | .or_ => .or_))
      (formulasToTerm E args))
  | .quant m q vs b => annotate E m (.fml (.quant (match q with
      | .exists_ => .exists_ (vs.map Name.str) | .forall_ => .forall_ (vs.map Name.str))) [Formula.toTerm E b])
  | .neg m f => annotate E m (Term.Neg (Formula.toTerm E f))
  | .naf m f => annotate E m (Term.Naf (Formula.toTerm E f))
  | .remote m f r => annotate E m (.remote (Formula.toTerm E f) (ModRef.toTerm E r))
  | .form f => Form.toTerm E f
def formulasToTerm (E : Env) : List Formula → List FTerm
  | [] => []
  | f :: fs => Formula.toTerm E f :: formulasToTerm E fs
def Implies.toTerm (E : Env) : Implies → FTerm
  | .mk m h b => annotate E m (Term.Imp (Formula.toTerm E h) (Formula.toTerm E b))
def Form.toTerm (E : Env) : Form → FTerm
  | .var m v => annotate E m (.var v.str)
  | .atomic m a => annotate E m (Atomic.toTerm E a)
  | .external m a l => annotate E m (.ext (Atomic.toTerm E a) (l.map E.iri))
def Atomic.toTerm (E : Env) : Atomic → FTerm
  | .const c => .const (c.expand E)
  | .atom u => Uniterm.toTerm E u
  | .equal l r => .eq (Termula.toTerm E l) (Termula.toTerm E r)
  | .member l r => .mem (Termula.toTerm E l) (Termula.toTerm E r)
  | .subclass l r => .sub (Termula.toTerm E l) (Termula.toTerm E r)
  | .frame f => FrameP.toTerm E f
def Uniterm.toTerm (E : Env) : Uniterm → FTerm
  | .pos op args => .pos (Termula.toTerm E op) (termulasToTerm E args)
  | .named op args => .named (Termula.toTerm E op) (namedToTerm E args)
def namedToTerm (E : Env) : List (Name × Termula) → List (String × FTerm)
  | [] => []
  | (n, t) :: rest => (n.str, Termula.toTerm E t) :: namedToTerm E rest
def FrameP.toTerm (E : Env) : FrameP → FTerm
  | .mk o sl => .frame (Termula.toTerm E o) (slotsToTerm E sl)
def slotsToTerm (E : Env) : List (Termula × Termula) → List (FTerm × FTerm)
  | [] => []
  | (a, b) :: rest => (Termula.toTerm E a, Termula.toTerm E b) :: slotsToTerm E rest
def Termula.toTerm (E : Env) : Termula → FTerm
  | .implies i => Implies.toTerm E i
  | .conn m c args => annotate E m (.fml (.conn (match c with | .and_ => .and_ | .or_ => .or_))
      (termulasToTerm E args))
  | .quant m q vs b => annotate E m (.fml (.quant (match q with
      | .exists_ => .exists_ (vs.map Name.str) | .forall_ => .forall_ (vs.map Name.str))) [Termula.toTerm E b])
  | .neg m t => annotate E m (Term.Neg (Termula.toTerm E t))
  | .naf m t => annotate E m (Term.Naf (Termula.toTerm E t))
  | .remote m t r => annotate E m (.remote (Termula.toTerm E t) (ModRef.toTerm E r))
  | .term t => TermN.toTerm E t
def termulasToTerm (E : Env) : List Termula → List FTerm
  | [] => []
  | t :: ts => Termula.toTerm E t :: termulasToTerm E ts
def TermN.toTerm (E : Env) : TermN → FTerm
  | .var m v => annotate E m (.var v.str)
  | .expric m e => annotate E m (Expric.toTerm E e)
  | .list m l => annotate E m (ListT.toTerm E l)
  | .external m e l => annotate E m (.ext (Expric.toTerm E e) (l.map E.iri))
  | .aggregate m a => annotate E m (Aggregate.toTerm E a)
def termsToTerm (E : Env) : List TermN → List FTerm
  | [] => []
  | t :: ts => TermN.toTerm E t :: termsToTerm E ts
def Expric.toTerm (E : Env) : Expric → FTerm
  | .const c => .const (c.expand E)
  | .expr u => Uniterm.toTerm E u
  | .equal l r => .eq (Termula.toTerm E l) (Termula.toTerm E r)
  | .member l r => .mem (Termula.toTerm E l) (Termula.toTerm E r)
  | .subclass l r => .sub (Termula.toTerm E l) (Termula.toTerm E r)
  | .frame f => FrameP.toTerm E f
def ListT.toTerm (E : Env) : ListT → FTerm
  | .closed ts => .list (termsToTerm E ts)
  | .open_ t ts r => .openList (TermN.toTerm E t :: termsToTerm E ts) (TermN.toTerm E r)
def Aggregate.toTerm (E : Env) : Aggregate → FTerm
  | .mk f v g b => .aggr ⟨f.toFld, v.str, match g with
      | some (g1, gs) => (g1 :: gs).map Name.str
      | none => []⟩ (Formula.toTerm E b)
def ModRef.toTerm (E : Env) : ModRef → FTerm
  | .var v => .var v.str
  | .const c => .const (c.expand E)
  | .expr u => Uniterm.toTerm E u
end

mutual
def Group.toFld (E : Env) : Group → Fld.Group StdAlph
  | .mk m items => .mk (m.map (fun m => Meta.toAnnot E m)) (itemsToFld E items)
def itemsToFld (E : Env) : List (Sum Formula Group) → List (Sum FTerm (Fld.Group StdAlph))
  | [] => []
  | .inl f :: rest => .inl (Formula.toTerm E f) :: itemsToFld E rest
  | .inr g :: rest => .inr (Group.toFld E g) :: itemsToFld E rest
end

/-- A Document derivation as an abstract document (§2.8), shortcuts expanded with the
document's own Prefix and Base directives. Annotations of Import and Module
directives are kept. -/
def Document.toFld (resolve : String → String → String) (d : Document) : Fld.Document StdAlph :=
  let E : Env := ⟨d.prefixes, d.base, resolve⟩
  { ann := d.m.map (Meta.toAnnot E)
    directives :=
      (match d.dialect with | some n => [Directive.dialect n.str] | none => []) ++
      (match d.base with | some b => [Directive.base b] | none => []) ++
      d.prefixes.map (fun p => Directive.prefix p.1 p.2) ++
      d.imports.map (fun i => Directive.import (i.m.map (Meta.toAnnot E)) (E.iri i.loc) (i.profile.map E.iri)) ++
      d.modules.map (fun md => Directive.module (md.m.map (Meta.toAnnot E))
        (match md.name with | .const c => .const (c.expand E) | .expr u => Uniterm.toTerm E u) (E.iri md.loc))
    group := d.group.map (Group.toFld E) }

/-! ## Validation: the examples of §2.4 and §2.8 -/

section Examples

/-- `"http://...ex"^^rif:iri` -/
def ri (s : String) : Tok := .lit s (.curie "rif" "iri")
def rl (s : String) : Tok := .lit s (.curie "rif" "local")
def xstr (s : String) : Tok := .lit s (.curie "xs" "string")
def K (k : Kw) : Tok := .k k
def V (s : String) : Tok := .var (.nc s)

def envStd : Env := ⟨[], none, simpleResolve⟩

/-- Example 1, positional term
`"http://example.com/ex1"^^rif:iri(1 "http://example.com/ex2"^^rif:iri(?X 5) "abc")`. -/
def ex1PosToks : List Tok :=
  [ri "http://example.com/ex1", K .lpar, .int "1", ri "http://example.com/ex2", K .lpar, V "X",
   .int "5", K .rpar, .str "abc", K .rpar]

theorem ex1_pos_recognised : recognisesTermula ex1PosToks = true := by decide

/-- The derivation of Example 1's positional term denotes the abstract term
`ex1_positional` of §2.4 (shortcuts `1`, `5`, `"abc"` expanded). -/
theorem ex1_pos_abstract :
    (pTermula (fuel ex1PosToks) ex1PosToks).map (fun p => Termula.toTerm envStd p.1) = some ex1_positional := by
  rfl

/-- Example 1, named arguments
`"http://example.com/Person"^^rif:iri(id->"http://example.com/John"^^rif:iri
"http://example.com/age"^^rif:iri->?X "http://example.com/spouse"^^rif:iri->?Y)`:
the grammar's named arguments are `Name '->' TERMULA` with `Name ::= NCName | '"'
UNICODESTRING '"'`, so the second and third argument names (constants `"..."^^rif:iri`)
are not derivable as written (see Observations); the first argument alone is. The
recogniser is sound but only checked, not proved, complete, so a `false` below records
that it rejects the text, not a proof of non-derivability. -/
theorem ex1_named_first_arg :
    recognisesTermula [ri "http://example.com/Person", K .lpar, .ncname "id", K .arrow,
      ri "http://example.com/John", K .rpar] = true := by decide

theorem ex1_named_as_printed_not_recognised :
    recognisesTermula [ri "http://example.com/Person", K .lpar, .ncname "id", K .arrow,
      ri "http://example.com/John", ri "http://example.com/age", K .arrow, V "X", K .rpar] = false := by
  decide

/-- Example 1, frame `"http://example.com/John"^^rif:iri[age->?X spouse->?Y]`: frame
keys are TERMULAs, and bare `age`, `spouse` are NCNames, not constants, so as printed
the frame is not derivable either; with CURIE-free constant keys it is. -/
theorem ex1_frame_recognised :
    recognisesTermula [ri "http://example.com/John", K .lbrack, rl "age", K .arrow, V "X",
      rl "spouse", K .arrow, V "Y", K .rbrack] = true := by decide

/-- Example 1, lists: `List()`, `List("a"^^rif:local ?Y "c"^^rif:local)`, the open list
`List("a"^^rif:local ?Y "c"^^xs:string | ?Z)`, the equality
`List(?Head | ?Tail) = List("a"^^rif:local ?Y "c"^^xs:string)` and the nested list. -/
theorem ex1_lists_recognised :
    recognisesTermula [K .list, K .lpar, K .rpar] = true ∧
    recognisesTermula [K .list, K .lpar, rl "a", V "Y", rl "c", K .rpar] = true ∧
    recognisesTermula [K .list, K .lpar, rl "a", V "Y", xstr "c", K .bar, V "Z", K .rpar] = true ∧
    recognisesFormula [K .list, K .lpar, V "Head", K .bar, V "Tail", K .rpar, K .eq,
      K .list, K .lpar, rl "a", V "Y", xstr "c", K .rpar] = true ∧
    recognisesTermula [K .list, K .lpar, rl "a", K .list, K .lpar, V "X", rl "b", K .rpar,
      xstr "c", K .rpar] = true := by decide

/-- The open list of Example 1 denotes `ex1_openList`. -/
theorem ex1_openList_abstract :
    let ts := [K .list, K .lpar, rl "a", V "Y", xstr "c", K .bar, V "Z", K .rpar]
    (pTermula (fuel ts) ts).map (fun p => Termula.toTerm envStd p.1) = some ex1_openList := by
  rfl

/-- A list is a TERM but not a FORMULA (FORM has no List alternative): the formula
recogniser rejects it. -/
theorem list_not_formula : recognisesFormula [K .list, K .lpar, K .rpar] = false := by decide

/-- Example 1, classification terms `?X # ?Y`, `?X ## "http://example.com/ex1"^^rif:iri(?Y)`. -/
theorem ex1_classification_recognised :
    recognisesFormula [V "X", K .hash, V "Y"] = true ∧
    recognisesFormula [V "X", K .hash2, ri "http://example.com/ex1", K .lpar, V "Y", K .rpar] = true := by
  decide

/-- Example 1, external term `External(pred:numeric-greater-than(?diffdays 10))` (the
printed text has one `)` too many; the recogniser rejects it). -/
theorem ex1_external_recognised :
    recognisesFormula [K .external, K .lpar, .curie "pred" "numeric-greater-than", K .lpar, V "diffdays",
      .int "10", K .rpar, K .rpar] = true ∧
    recognisesFormula [K .external, K .lpar, .curie "pred" "numeric-greater-than", K .lpar, V "diffdays",
      .int "10", K .rpar, K .rpar, K .rpar] = false := by decide

/-- Example 1, formula terms in the "usually written" form:
`"p"^^rif:local(?X) :- ?X("q"^^xs:string)`,
`Forall ?X ?Y (Exists ?Z ("p"^^rif:local(?X ?Y ?Z)))`,
`Or("http://example.com/to-be"^^rif:iri(?X) Neg("http://example.com/to-be"^^rif:iri(?X)))`. -/
theorem ex1_formulas_recognised :
    recognisesFormula [rl "p", K .lpar, V "X", K .rpar, K .imp, V "X", K .lpar, xstr "q", K .rpar] = true ∧
    recognisesFormula [K .forall_, V "X", V "Y", K .lpar, K .exists_, V "Z", K .lpar, rl "p", K .lpar,
      V "X", V "Y", V "Z", K .rpar, K .rpar, K .rpar] = true ∧
    recognisesFormula [K .or_, K .lpar, ri "http://example.com/to-be", K .lpar, V "X", K .rpar,
      K .neg, ri "http://example.com/to-be", K .lpar, V "X", K .rpar, K .rpar] = true := by decide

/-- Example 1, aggregate (with the grammar's terminal `Avg`; the example writes `avg`):
`Avg{?Sal [?Dept]|Exists ?Empl "http://example.com/salary"^^rif:local(?Empl ?Dept ?Sal)}`. -/
def ex1AggrToks : List Tok :=
  [K .aAvg, K .lbrace, V "Sal", K .lbrack, V "Dept", K .rbrack, K .bar, K .exists_, V "Empl", K .lpar,
   rl "http://example.com/salary", K .lpar, V "Empl", V "Dept", V "Sal", K .rpar, K .rpar, K .rbrace]

theorem ex1_aggr_recognised : recognisesTermula ex1AggrToks = true := by decide

theorem ex1_aggr_abstract :
    (pTermula (fuel ex1AggrToks) ex1AggrToks).map (fun p => Termula.toTerm envStd p.1) = some ex1_aggr := by
  rfl

/-- Example 1, remote term
`?O[?N -> "John"^^rif:string "http://example.com/salary"^^rif:iri -> ?S]@"http://acme.foo"^^xs:anyURI`. -/
theorem ex1_remote_recognised :
    recognisesFormula [V "O", K .lbrack, V "N", K .arrow, .lit "John" (.curie "rif" "string"),
      ri "http://example.com/salary", K .arrow, V "S", K .rbrack, K .at,
      .lit "http://acme.foo" (.curie "xs" "anyURI")] = true := by decide

/-- Example 3 (A RIF-FLD document with nested groups and annotations), token by token. -/
def ex3Toks : List Tok :=
  [K .document, K .lpar,
   K .base, K .lpar, .angle "http://www.shakespeare-literature.com/Hamlet/", K .rpar,
   K .prefix, K .lpar, .ncname "dc", .angle "http://http://purl.org/dc/terms/", K .rpar,
   K .prefix, K .lpar, .ncname "ex", .angle "http://example.org/ontology#", K .rpar,
   K .annOpen, .angle "assertions", .angle "assertions", K .lbrack, .curie "dc" "title", K .arrow,
     .str "Hamlet", .curie "dc" "creator", K .arrow, .str "Shakespeare", K .rbrack, K .annClose,
   K .group, K .lpar,
     K .exists_, V "X", K .lpar, K .and_, K .lpar, V "X", K .hash, .curie "ex" "RottenThing",
       .curie "ex" "partof", K .lpar, V "X", .angle "http://www.denmark.dk", K .rpar, K .rpar, K .rpar,
     K .forall_, V "X", K .lpar, K .or_, K .lpar, .angle "tobe", K .lpar, V "X", K .rpar,
       K .naf, .angle "tobe", K .lpar, V "X", K .rpar, K .rpar, K .rpar,
     K .forall_, V "X", K .lpar,
       K .and_, K .lpar,
         K .exists_, V "B", K .lpar, K .and_, K .lpar, .curie "ex" "has", K .lpar, V "X", V "B", K .rpar,
           V "B", K .hash, .curie "ex" "business", K .rpar, K .rpar,
         K .exists_, V "D", K .lpar, K .and_, K .lpar, .curie "ex" "has", K .lpar, V "X", V "D", K .rpar,
           V "D", K .hash, .curie "ex" "desire", K .rpar, K .rpar,
       K .rpar, K .imp, V "X", K .hash, .curie "ex" "man", K .rpar,
     K .annOpen, .angle "facts", K .annClose,
     K .group, K .lpar,
       .angle "Yorick", K .hash, .curie "ex" "poor",
       .angle "Hamlet", K .hash, .curie "ex" "prince",
     K .rpar,
   K .rpar,
   K .rpar]

theorem ex3_recognised : recognisesDocument ex3Toks = true := by decide

/-- §2.3/Example 3: "with the Base directive, below, both <Yorick> and "Yorick"^^rif:iri
expand into the rif:iri constant
"http://www.shakespeare-literature.com/Hamlet/Yorick"^^rif:iri", and `ex:man` expands
into `"http://example.org/ontology#man"^^rif:iri`. -/
theorem ex3_shortcuts :
    let E : Env := ⟨[("dc", "http://http://purl.org/dc/terms/"), ("ex", "http://example.org/ontology#")],
      some "http://www.shakespeare-literature.com/Hamlet/", simpleResolve⟩
    (Const.angle "Yorick").expand E = ⟨"http://www.shakespeare-literature.com/Hamlet/Yorick", rifNS ++ "iri"⟩ ∧
    (Const.curie "ex" "man").expand E = ⟨"http://example.org/ontology#man", rifNS ++ "iri"⟩ := by
  decide

/-- The abstract document of Example 3 has its directives in the order §2.8 requires,
and its group has four items (three formulas and the nested `(* <facts> *)` group). -/
theorem ex3_abstract :
    (match parseDocument ex3Toks with
     | some d => let a := d.toFld simpleResolve
        (directivesOrderOK a.directives, a.directives.length,
          match a.group with | some (.mk _ items) => items.length | none => 0)
     | none => (false, 0, 0)) = (true, 3, 4) := by decide

/-- Example 4 (imports, remote module references, aggregation), main document, with
the grammar's terminal `Count` for the example's `count`. -/
def ex4Toks : List Tok :=
  [K .document, K .lpar,
   K .prefix, K .lpar, .ncname "u", .angle "http://example.org/universityontology#", K .rpar,
   K .prefix, K .lpar, .ncname "pred", .angle "http://www.w3.org/2007/rif-builtin-predicate#", K .rpar,
   K .import_, K .lpar, .angle "http://example.org/universityontology", K .rpar,
   K .module, K .lpar, .loc "univ", K .lpar, .int "1", K .rpar, .angle "http://example.org/university#1", K .rpar,
   K .module, K .lpar, .loc "univ", K .lpar, .int "2", K .rpar, .angle "http://example.org/university#2", K .rpar,
   K .group, K .lpar,
     K .forall_, V "Stud", V "Crs", V "Semester", V "U", K .lpar,
       .curie "u" "takes", K .lpar, V "Stud", V "Crs", V "Semester", K .rpar, K .imp,
       V "Stud", K .lbrack, .curie "u" "takes", K .lpar, V "Semester", K .rpar, K .arrow, V "Crs", K .rbrack,
         K .at, .loc "univ", K .lpar, V "U", K .rpar,
     K .rpar,
     K .forall_, V "Prof", V "Crs", V "Semester", V "U", K .lpar,
       .curie "u" "teaches", K .lpar, V "Prof", V "Crs", V "Semester", K .rpar, K .imp,
       .curie "u" "teaches", K .lpar, V "Prof", V "Crs", V "Semester", K .rpar,
         K .at, .loc "univ", K .lpar, V "U", K .rpar,
     K .rpar,
     K .forall_, V "Crs", K .lpar,
       .curie "u" "popular_course", K .lpar, V "Crs", K .rpar, K .imp,
       K .and_, K .lpar, V "Crs", K .hash, .curie "u" "Course",
         .curie "pred" "numeric-less-than", K .lpar, .int "500",
           K .aCount, K .lbrace, V "Stud", K .lbrack, V "Crs", K .rbrack, K .bar,
             K .exists_, V "Semester", K .lpar, .curie "u" "takes", K .lpar, V "Stud", V "Crs", V "Semester",
             K .rpar, K .rpar, K .rbrace,
         K .rpar,
       K .rpar,
     K .rpar,
   K .rpar,
   K .rpar]

theorem ex4_recognised : recognisesDocument ex4Toks = true := by decide

/-- Example 4: the abstract document has one import and two module directives, whose
names `_univ(1)`, `_univ(2)` are ground (§2.8 "Module(n loc). Here n is a variable-free
term"). -/
theorem ex4_abstract :
    (match parseDocument ex4Toks with
     | some d => let a := d.toFld simpleResolve
        (directivesOrderOK a.directives, a.directives.length,
          a.directives.all (fun x => match x with | .module _ n _ => n.allVars.isEmpty | _ => true))
     | none => (false, 0, false)) = (true, 5, true) := by decide

/-- The imported document of Example 4. -/
theorem ex4_imported_recognised :
    recognisesDocument [K .document, K .lpar, K .group, K .lpar,
      K .forall_, V "Stud", V "Prof", V "Sem", K .lpar,
        .curie "u" "studentOf", K .lpar, V "Stud", V "Prof", K .rpar, K .imp,
        K .and_, K .lpar, .curie "u" "takes", K .lpar, V "Stud", V "Crs", V "Sem", K .rpar,
          .curie "u" "teaches", K .lpar, V "Prof", V "Crs", V "Sem", K .rpar, K .rpar,
      K .rpar,
      K .rpar, K .rpar] = true := by decide

/-- Wrong directive order (Import before Prefix) is rejected by the recogniser, as
`Document ::= ... Prefix* Import* ...` requires. -/
theorem directive_order_not_derivable :
    recognisesDocument [K .document, K .lpar,
      K .import_, K .lpar, .angle "http://a", K .rpar,
      K .prefix, K .lpar, .ncname "p", .angle "http://b#", K .rpar, K .rpar] = false := by decide

end Examples

end Owl2Verify.SemWeb.Full.RifFldSwc.Fld.Ebnf
