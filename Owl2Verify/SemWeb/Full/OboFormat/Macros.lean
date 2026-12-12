import Owl2Verify.SemWeb.Full.OboFormat.Sublanguages

/-!
# OBO Flat File Format 1.4: OWL macros (§7, informative)

§7: "Macros are specified as the range of an AnnotationAssertion on a property.  They take the
form of a string encoding either an OWL axiom or OWL expression in an extension Manchester Syntax
format ... variable markers (written ?X or ?Y) ... When these variable markers are replaced by
actual OWL classes or expressions (again serialized in Manchester Syntax) as part of a Template
Substitution Operation Subst, the resulting string must be valid Manchester Syntax."

* `Subst` is text substitution of `?X` / `?Y` by the Manchester serialisation (`showMan`) of the
  arguments (parenthesised).
* Reading the substituted string back is Manchester syntax, another specification: a parameter
  (`ManReader`).  `miniMan` is a small instance for class expressions over full IRIs with
  `some`, `only`, `and`, `or`, `not`, parentheses, and axioms `C SubClassOf D` and
  `a Type: C` / `a Facts: p b` written `a p b`.
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

/-! ## Manchester serialisation of the arguments -/

mutual
/-- Manchester-syntax serialisation of a class expression (full IRIs in angle brackets). -/
def showMan : CE → Text
  | .cls i => [60] ++ i ++ [62]
  | .and l => [40] ++ showManSep (obo! " and ") l ++ [41]
  | .or l => [40] ++ showManSep (obo! " or ") l ++ [41]
  | .not x => obo! "(not " ++ showMan x ++ [41]
  | .some p x => [40, 60] ++ p ++ obo! "> some " ++ showMan x ++ [41]
  | .all p x => [40, 60] ++ p ++ obo! "> only " ++ showMan x ++ [41]
  | .hasValue p a => [40, 60] ++ p ++ obo! "> value <" ++ a ++ obo! ">)"
  | .exact n p x => [40, 60] ++ p ++ obo! "> exactly " ++ natText n ++ [cSpace] ++ showMan x ++ [41]
  | .min n p x => [40, 60] ++ p ++ obo! "> min " ++ natText n ++ [cSpace] ++ showMan x ++ [41]
  | .max n p x => [40, 60] ++ p ++ obo! "> max " ++ natText n ++ [cSpace] ++ showMan x ++ [41]
/-- Serialise a list with a separator. -/
def showManSep (sep : Text) : List CE → Text
  | [] => []
  | [x] => showMan x
  | x :: xs => showMan x ++ sep ++ showManSep sep xs
end

/-- Serialise an annotation subject or value as a Manchester argument (IRIs in angle brackets,
literals quoted). -/
def showManArg : AVal → Text
  | .iri i => [60] ++ i ++ [62]
  | .lit l => [cQuote] ++ escLit l.lex ++ [cQuote]

/-- Replace every occurrence of the variable marker `?v` by `r`. -/
def substVar (v : Nat) (r : Text) : Text → Text
  | [] => []
  | [c] => [c]
  | c :: d :: rest => if c == 63 && d == v then r ++ substVar v r rest else c :: substVar v r (d :: rest)

/-- §7 "Template Substitution Operation Subst": `Subst(Template)[CE]` binds `?Y` (§7.1 table:
`expand_expression_to` has the variable `?Y`). -/
def subst1 (tmpl : Text) (y : Text) : Text := substVar 89 y tmpl

/-- `Subst(Template)[A,B]` binds `?X` and `?Y` (§7.1: `expand_assertion_to` has `?X,?Y`). -/
def subst2 (tmpl : Text) (x y : Text) : Text := substVar 89 y (substVar 88 x tmpl)

/-! ## Reading Manchester syntax (parameter) -/

/-- A reader for Manchester-syntax class expressions and axioms (OWL 2 Manchester Syntax, another
specification). -/
structure ManReader where
  ce : Text → Option CE
  axioms : Text → Option (List Axiom)

/-- Manchester tokens of the small reader. -/
inductive MTok
  | iri (i : Text)
  | word (w : Text)
  | lp
  | rp
  deriving DecidableEq, Repr

/-- Tokenise (fuel: text length). -/
def mlex : Nat → Text → Option (List MTok)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, c :: r =>
    if isWhiteSpaceChar c || isNewlineChar c then mlex n r
    else if c == 40 then (mlex n r).map (MTok.lp :: ·)
    else if c == 41 then (mlex n r).map (MTok.rp :: ·)
    else if c == 60 then
      match splitAt1 62 r with
      | some (i, r') => (mlex n r').map (MTok.iri i :: ·)
      | none => none
    else
      let w := (c :: r).takeWhile fun d => !(isWhiteSpaceChar d || isNewlineChar d || d == 40 || d == 41 || d == 60)
      (mlex n ((c :: r).drop w.length)).map (MTok.word w :: ·)

mutual
/-- `expr := conj { 'or' conj }` (fuel). -/
def pOr : Nat → List MTok → Option (CE × List MTok)
  | 0, _ => none
  | n + 1, ts => (pAnd n ts).bind fun (a, r) => pOrRest n [a] r
/-- The rest of a disjunction. -/
def pOrRest : Nat → List CE → List MTok → Option (CE × List MTok)
  | 0, _, _ => none
  | n + 1, acc, MTok.word w :: r =>
    if w == obo! "or" then (pAnd n r).bind fun (b, r') => pOrRest n (acc ++ [b]) r'
    else some (if acc.length == 1 then acc.headD (.cls []) else .or acc, MTok.word w :: r)
  | _ + 1, acc, r => some (if acc.length == 1 then acc.headD (.cls []) else .or acc, r)
/-- `conj := prim { 'and' prim }`. -/
def pAnd : Nat → List MTok → Option (CE × List MTok)
  | 0, _ => none
  | n + 1, ts => (pPrim n ts).bind fun (a, r) => pAndRest n [a] r
/-- The rest of a conjunction. -/
def pAndRest : Nat → List CE → List MTok → Option (CE × List MTok)
  | 0, _, _ => none
  | n + 1, acc, MTok.word w :: r =>
    if w == obo! "and" then (pPrim n r).bind fun (b, r') => pAndRest n (acc ++ [b]) r'
    else some (if acc.length == 1 then acc.headD (.cls []) else .and acc, MTok.word w :: r)
  | _ + 1, acc, r => some (if acc.length == 1 then acc.headD (.cls []) else .and acc, r)
/-- `prim := 'not' prim | '(' expr ')' | IRI | IRI ('some'|'only') prim`. -/
def pPrim : Nat → List MTok → Option (CE × List MTok)
  | 0, _ => none
  | n + 1, MTok.word w :: r =>
    if w == obo! "not" then (pPrim n r).map fun (x, r') => (.not x, r') else none
  | n + 1, MTok.lp :: r =>
    (pOr n r).bind fun (x, r') => match r' with
      | MTok.rp :: r'' => some (x, r'')
      | _ => none
  | n + 1, MTok.iri i :: MTok.word w :: r =>
    if w == obo! "some" then (pPrim n r).map fun (x, r') => (.some i x, r')
    else if w == obo! "only" then (pPrim n r).map fun (x, r') => (.all i x, r')
    else some (.cls i, MTok.word w :: r)
  | _ + 1, MTok.iri i :: r => some (.cls i, r)
  | _, _ => none
end

/-- Read a whole class expression. -/
def miniCE (t : Text) : Option CE :=
  (mlex (t.length + 1) t).bind fun ts =>
    match pOr (ts.length + 2) ts with
    | some (x, []) => some x
    | _ => none

/-- Read axioms: `C SubClassOf D`, or `a <p> b` (an object property assertion). -/
def miniAxioms (t : Text) : Option (List Axiom) :=
  (mlex (t.length + 1) t).bind fun ts =>
    match ts with
    | [MTok.iri a, MTok.iri p, MTok.iri b] => some [.objPropAssertion [] p a b]
    | _ =>
      let (l, r) := ts.span fun tk => tk != MTok.word (obo! "SubClassOf")
      match r with
      | _ :: r' =>
        (pOr (l.length + 2) l).bind fun (a, rest1) => (pOr (r'.length + 2) r').bind fun (b, rest2) =>
          if rest1.isEmpty && rest2.isEmpty then some [.subClassOf [] a b] else none
      | [] => none

/-- The small reader. -/
def miniMan : ManReader := ⟨miniCE, miniAxioms⟩

/-! ## §7.1 Macro annotation assertions -/

/-- §7.1 table "Macros": `expand_expression_to` is `obo:IAO_0000424`. -/
def iaoExpr : IRI := oboNS ++ obo! "IAO_0000424"
/-- §7.1 table "Macros": `expand_assertion_to` is `obo:IAO_0000425`. -/
def iaoAssert : IRI := oboNS ++ obo! "IAO_0000425"

/-- The template of an annotation property `m` on property `p` in an ontology. -/
def templateOf (o : Ontology) (m p : IRI) : Option Text :=
  o.axioms.findSome? fun ax => match ax with
    | .annAssertion _ q s (.lit l) => if q == m && s == p then some l.lex else none
    | _ => none

/-! ## §7.2 Macro expansion and replacement -/

mutual
/-- §7.2 table "OWL Macro Expansion Rules", first two rows: `ObjectSomeValuesFrom(P CE)` and
`ObjectAllValuesFrom(P CE)` with `AnnotationAssertion(expand_expression_to P Template)` are
replaced by `Subst(Template)[CE]` (read back by the reader; arguments expanded first). -/
def expandCE (mr : ManReader) (o : Ontology) : CE → Option CE
  | .cls i => some (.cls i)
  | .and l => (expandCEs mr o l).map .and
  | .or l => (expandCEs mr o l).map .or
  | .not x => (expandCE mr o x).map .not
  | .some p x => (expandCE mr o x).bind fun y =>
      match templateOf o iaoExpr p with
      | some t => mr.ce (subst1 t (showMan y))
      | none => some (.some p y)
  | .all p x => (expandCE mr o x).bind fun y =>
      match templateOf o iaoExpr p with
      | some t => mr.ce (subst1 t (showMan y))
      | none => some (.all p y)
  | .hasValue p a => some (.hasValue p a)
  | .exact n p x => (expandCE mr o x).map (.exact n p)
  | .min n p x => (expandCE mr o x).map (.min n p)
  | .max n p x => (expandCE mr o x).map (.max n p)
/-- §7.2 on a list. -/
def expandCEs (mr : ManReader) (o : Ontology) : List CE → Option (List CE)
  | [] => some []
  | x :: xs => (expandCE mr o x).bind fun y => (expandCEs mr o xs).map (y :: ·)
end

/-- §7.2 on an axiom; third row: `AnnotationAssertion(P A B)` with
`AnnotationAssertion(expand_assertion_to P Template)` is replaced by `Subst(Template)[A,B]`. -/
def expandAxiom (mr : ManReader) (o : Ontology) : Axiom → Option (List Axiom)
  | .subClassOf as a b => (expandCE mr o a).bind fun a' => (expandCE mr o b).map fun b' => [.subClassOf as a' b']
  | .equivClasses as l => (expandCEs mr o l).map fun l' => [.equivClasses as l']
  | .disjointClasses as l => (expandCEs mr o l).map fun l' => [.disjointClasses as l']
  | .annAssertion as p s v =>
    match templateOf o iaoAssert p with
    | some t => mr.axioms (subst2 t ([60] ++ s ++ [62]) (showManArg v))
    | none => some [.annAssertion as p s v]
  | ax => some [ax]

/-- §7.2: the ontology with all macros replaced. -/
def expandMacros (mr : ManReader) (o : Ontology) : Option Ontology :=
  (o.axioms.mapM (expandAxiom mr o)).map fun l => { o with axioms := l.flatten }

/-! ## §7.3 Macro-based GCI enhancement -/

mutual
/-- The restrictions `ObjectSomeValuesFrom(P CE)` / `ObjectAllValuesFrom(P CE)` occurring in a class
expression whose property has an `expand_expression_to` template. -/
def macroSites (o : Ontology) : CE → List CE
  | .cls _ => []
  | .and l => macroSitesL o l
  | .or l => macroSitesL o l
  | .not x => macroSites o x
  | .some p x => (if (templateOf o iaoExpr p).isSome then [CE.some p x] else []) ++ macroSites o x
  | .all p x => (if (templateOf o iaoExpr p).isSome then [CE.all p x] else []) ++ macroSites o x
  | .hasValue _ _ => []
  | .exact _ _ x => macroSites o x
  | .min _ _ x => macroSites o x
  | .max _ _ x => macroSites o x
/-- On a list. -/
def macroSitesL (o : Ontology) : List CE → List CE
  | [] => []
  | x :: xs => macroSites o x ++ macroSitesL o xs
end

/-- The class expressions of an axiom. -/
def Axiom.ces : Axiom → List CE
  | .subClassOf _ a b => [a, b]
  | .equivClasses _ l => l
  | .disjointClasses _ l => l
  | .domain _ _ c => [c]
  | .range _ _ c => [c]
  | .classAssertion _ c _ => [c]
  | _ => []

/-- §7.3 table "GCI Addition Rules": for a matched `ObjectSomeValuesFrom(P CE)` add
`EquivalentClasses(ObjectSomeValuesFrom(P CE) Subst(Template)[CE])`; for a matched
`ObjectAllValuesFrom(P CE)` the printed row also adds `EquivalentClasses(ObjectSomeValuesFrom(P
CE) ...)` (Observation 28); the repaired reading uses the matched expression.  Third row: "use
previous table" (assertion macros give the axioms of §7.2). -/
def gciAxioms (rd : Reading) (mr : ManReader) (o : Ontology) : List Axiom :=
  let sites := dedup ((o.axioms.flatMap fun ax => (ax.ces.flatMap (macroSites o))).map showCE)
  let all := o.axioms.flatMap fun ax => ax.ces.flatMap (macroSites o)
  let pick := sites.filterMap fun s => all.find? fun x => showCE x == s
  (pick.filterMap fun x => match x with
    | .some p y => (templateOf o iaoExpr p).bind fun t => (mr.ce (subst1 t (showMan y))).map fun e =>
        Axiom.equivClasses [] [.some p y, e]
    | .all p y => (templateOf o iaoExpr p).bind fun t => (mr.ce (subst1 t (showMan y))).map fun e =>
        Axiom.equivClasses [] [match rd with | .printed => .some p y | .repaired => .all p y, e]
    | _ => none) ++
  (o.axioms.flatMap fun ax => match ax with
    | .annAssertion _ p s v =>
      match templateOf o iaoAssert p with
      | some t => (mr.axioms (subst2 t ([60] ++ s ++ [62]) (showManArg v))).getD []
      | none => []
    | _ => [])

/-- §7.4 recommended behaviour: "The 2nd (GCI) table should be used.  The source ontology should
be left unmodified.  GCIs ... should be placed in a separate ontology": the pair (source, new
ontology of generated axioms). -/
def macroRecommended (rd : Reading) (mr : ManReader) (o : Ontology) (newIri : Option IRI) : Ontology × Ontology :=
  (o, ⟨newIri, none, [], [], gciAxioms rd mr o⟩)

end Owl2Verify.SemWeb.Full.OboFormat
