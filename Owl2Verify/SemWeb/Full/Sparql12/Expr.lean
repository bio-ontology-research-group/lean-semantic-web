import Owl2Verify.SemWeb.Full.Sparql12.Terms

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Expr

  SPARQL 1.2 Query section 17, the new or changed functions and rules on RDF terms:
  17.2 error rules and the logical-or / logical-and truth table, 17.2.3 EBV (rewritten as a
  function returning a literal), 17.3 operator mapping (new rows for IRIs, blank nodes and
  triple terms; simple-literal rows removed; sameValue replaces RDFterm-equal), 17.4.2.1
  sameTerm, 17.4.2.2 sameValue, isIRI/isBLANK/isLITERAL on triple terms, STR, LANG, LANGDIR,
  hasLANG, hasLANGDIR, DATATYPE, STRDT, STRLANG, STRLANGDIR, the string-literal kinds and the
  argument-compatibility rules of 17.4.3 with base direction, SUBSTR/UCASE/LCASE/STRBEFORE/
  STRAFTER/CONCAT result kinds, 17.4.6 TRIPLE, SUBJECT, PREDICATE, OBJECT, isTRIPLE, and the
  15.1 ORDER BY ordering of kinds (triple terms last).

  XPath/XSD value spaces are PARAMETERS (`XsdOps`).  Errors are `none`.
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## Parameters delegated to XPath and XML Schema -/

/-- 17.1 / 17.3: everything the text takes from XPath and XQuery Functions and Operators 3.1 and
XSD 1.1 (value spaces, numeric promotion, dateTime comparison) is a parameter.  `valueEq`
returns `some b` when "the SPARQL processor can determine" equality (b = true) or inequality
(b = false) of the values, and `none` otherwise (17.4.2.2). -/
structure XsdOps where
  /-- datatypes "handled by the SPARQL processor" (recognised) -/
  supported : Iri → Bool
  /-- lexical form in the lexical space of the datatype (only meaningful when supported) -/
  validLex : Literal → Bool
  /-- numeric value is NaN or numerically equal to zero (valid numeric literals) -/
  numZeroOrNaN : Literal → Bool
  /-- the literal is "NaN"^^xsd:double or "NaN"^^xsd:float -/
  isNaN : Literal → Bool
  /-- op:numeric-equal and op:numeric-less-than (after promotion); `none` = error -/
  numEq : Literal → Literal → Option Bool
  numLt : Literal → Literal → Option Bool
  /-- op:dateTime-equal and op:dateTime-less-than -/
  dtEq : Literal → Literal → Option Bool
  dtLt : Literal → Literal → Option Bool
  /-- value equality of literals as far as the processor can determine -/
  valueEq : Literal → Literal → Option Bool

def isNumericDt (d : Iri) : Bool := numericDts.contains d

/-- 17.1 "numeric denotes literals with datatypes ..."; a valid lexical form is required for
the literal to be a valid numeric argument (17.4.2.6). -/
def XsdOps.isNumeric (X : XsdOps) (l : Literal) : Bool := isNumericDt l.dt && X.validLex l

/-- 17.4.2.2 Note: "A literal is ill-typed if its datatype is handled by the SPARQL processor
and its lexical form is not in the lexical space of the datatype." -/
def XsdOps.illTyped (X : XsdOps) (l : Literal) : Bool := X.supported l.dt && !X.validLex l

/-- xsd:boolean lexical space {true, false, 1, 0} (fixed by XSD; not a parameter). -/
def boolValue (l : Literal) : Option Bool :=
  if l.dt = xsdBoolean then
    match l.lex with
    | "true" | "1" => some true
    | "false" | "0" => some false
    | _ => none
  else none

def trueLit : Term := .lit (.typed "true" xsdBoolean)
def falseLit : Term := .lit (.typed "false" xsdBoolean)
def boolTerm (b : Bool) : Term := if b then trueLit else falseLit

/-! ## 17.2 Expression evaluation: logical-or and logical-and truth table -/

/-- 17.2 "A logical-or that encounters an error on only one branch will return TRUE if the other
branch is TRUE and an error if the other branch is FALSE ... errors on both branches will
produce either of the errors." -/
def logicalOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- 17.2 "A logical-and that encounters an error on only one branch will return an error if the
other branch is TRUE and FALSE if the other branch is FALSE." -/
def logicalAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- 17.4.1.7 logical-not (new name; was fn:not in the 1.1 operator table). -/
def logicalNot : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

/-- The truth table of 17.2 (rows T T, T F, F T, F F, T E, E T, F E, E F, E E). -/
theorem truth_table :
    logicalOr (some true) (some true) = some true ∧ logicalAnd (some true) (some true) = some true ∧
    logicalOr (some true) (some false) = some true ∧ logicalAnd (some true) (some false) = some false ∧
    logicalOr (some false) (some true) = some true ∧ logicalAnd (some false) (some true) = some false ∧
    logicalOr (some false) (some false) = some false ∧
      logicalAnd (some false) (some false) = some false ∧
    logicalOr (some true) none = some true ∧ logicalAnd (some true) none = none ∧
    logicalOr none (some true) = some true ∧ logicalAnd none (some true) = none ∧
    logicalOr (some false) none = none ∧ logicalAnd (some false) none = some false ∧
    logicalOr none (some false) = none ∧ logicalAnd none (some false) = some false ∧
    logicalOr none none = none ∧ logicalAnd none none = none := by decide

/-! ## 17.2.3 Effective Boolean Value (rewritten) -/

/-- 17.2.3 "xsd:boolean EBV (RDF term term)", literally:
1. boolean datatype and valid lexical form: "the EBV function returns that argument";
2. numeric datatype, valid lexical form: "false"^^xsd:boolean if NaN or zero, else "true";
3. datatype xsd:string: "false" if the value is the empty string, otherwise "true";
4. invalid lexical form: error; 5. any other datatype: error; 6. not a literal: error. -/
def EBV (X : XsdOps) : Term → Option Term
  | .lit l =>
      if l.dt = xsdBoolean then
        (if (boolValue l).isSome then some (.lit l) else none)
      else if isNumericDt l.dt then
        (if X.validLex l then some (boolTerm (!X.numZeroOrNaN l)) else none)
      else if l.dt = xsdString then some (boolTerm (l.lex != ""))
      else none
  | _ => none

/-- The value of an EBV as a Boolean, reading the returned literal by its value (the intended
reading of rule 1, Observation 4). -/
def ebvBool (X : XsdOps) (t : Term) : Option Bool := do
  match ← EBV X t with
  | .lit l => boolValue l
  | _ => none

/-- 18.6 Filter, literally: keep mu if "expr(mu, D, G) is an RDF term t such that EBV(t) is
"true"^^xsd:boolean" (an RDF term, compared as a term). -/
def filterAccepts (X : XsdOps) (t : Term) : Bool := EBV X t == some trueLit

/-- The SPARQL 1.1 rules (17.2.2 of 1.1), for comparison: invalid boolean or numeric lexical
forms give false (not an error); "plain literal or xsd:string" as now. -/
def EBV11 (X : XsdOps) : Term → Option Bool
  | .lit l =>
      if l.dt = xsdBoolean then some ((boolValue l).getD false)
      else if isNumericDt l.dt then
        (if X.validLex l then some (!X.numZeroOrNaN l) else some false)
      else if l.dt = xsdString then some (l.lex != "")
      else none
  | _ => none

/-! ## 17.4.2.1 sameTerm, 17.4.2.2 sameValue -/

/-- 17.4.2.1 sameTerm(term1, term2). -/
def sameTerm (a b : Term) : Bool := Term.same a b

/-- 17.4.2.2 sameValue, step by step:
1. equal RDF terms: TRUE; 2. either is an IRI or a blank node: FALSE; 3. exactly one is a triple
term: FALSE; 4. both triple terms: sameValue pair-wise, TRUE if all TRUE, error if any error,
otherwise FALSE; 5. a known ill-typed literal: error; 6. both NaN (double or float): TRUE;
7./8. processor can determine equal / not equal; 9. otherwise error. -/
def sameValue (X : XsdOps) : Term → Term → Option Bool
  | a, b =>
    if Term.same a b then some true else
    match a, b with
    | .iri _, _ | .bnode _, _ => some false
    | _, .iri _ | _, .bnode _ => some false
    | .tt s p o, .tt s' p' o' =>
        let r := [sameValue X s s', sameValue X p p', sameValue X o o']
        if r.all (· == some true) then some true
        else if r.any (· == none) then none
        else some false
    | .tt .., _ | _, .tt .. => some false
    | .lit l, .lit m =>
        if X.illTyped l || X.illTyped m then none
        else if X.isNaN l && X.isNaN m then some true
        else X.valueEq l m

/-! ## 17.3 Operator mapping for = and != (changed rows) -/

/-- Code-point comparison of strings (fn:compare with the codepoint collation). -/
def cpLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a.toNat < b.toNat then true else if a = b then cpLt r s else false

def isStr (l : Literal) : Bool := l.dt == xsdString

/-- 17.3 "A = B": the upper-most viable row of the table.  Rows: numeric, xsd:string,
xsd:boolean, xsd:dateTime (XPath tests), then the SPARQL tests "IRI = IRI: sameTerm", "Blank
Node = Blank Node: sameTerm", "Triple Term = Triple Term: ( A.subject = B.subject ) &&
( A.predicate = B.predicate ) && ( A.object = B.object )", and "RDF term = RDF term:
sameValue". -/
def opEq (X : XsdOps) : Term → Term → Option Bool
  | .lit l, .lit m =>
      if X.isNumeric l && X.isNumeric m then X.numEq l m
      else if isStr l && isStr m then some (l.lex.toList == m.lex.toList)
      else if (boolValue l).isSome && (boolValue m).isSome then some (boolValue l == boolValue m)
      else if l.dt == xsdDateTime && m.dt == xsdDateTime && X.validLex l && X.validLex m then
        X.dtEq l m
      else sameValue X (.lit l) (.lit m)
  | .iri a, .iri b => some (sameTerm (.iri a) (.iri b))
  | .bnode a, .bnode b => some (sameTerm (.bnode a) (.bnode b))
  | .tt s p o, .tt s' p' o' =>
      logicalAnd (logicalAnd (opEq X s s') (opEq X p p')) (opEq X o o')
  | a, b => sameValue X a b

/-- 17.3 "A != B" rows: numeric/string/boolean/dateTime negations, "IRI != IRI:
fn:not(sameTerm(A, B))", "Blank Node != Blank Node", "Triple Term != Triple Term:
( A.subject != B.subject ) || ( A.predicate != B.predicate ) || ( A.object != B.object )",
"RDF term != RDF term: fn:not(sameValue(A, B))". -/
def opNeq (X : XsdOps) : Term → Term → Option Bool
  | .lit l, .lit m =>
      if X.isNumeric l && X.isNumeric m then logicalNot (X.numEq l m)
      else if isStr l && isStr m then some (l.lex.toList != m.lex.toList)
      else if (boolValue l).isSome && (boolValue m).isSome then some (boolValue l != boolValue m)
      else if l.dt == xsdDateTime && m.dt == xsdDateTime && X.validLex l && X.validLex m then
        logicalNot (X.dtEq l m)
      else logicalNot (sameValue X (.lit l) (.lit m))
  | .iri a, .iri b => some (!sameTerm (.iri a) (.iri b))
  | .bnode a, .bnode b => some (!sameTerm (.bnode a) (.bnode b))
  | .tt s p o, .tt s' p' o' =>
      logicalOr (logicalOr (opNeq X s s') (opNeq X p p')) (opNeq X o o')
  | a, b => logicalNot (sameValue X a b)

/-- 17.3 "A < B" for the four XPath rows (numeric, xsd:string by code points, xsd:boolean,
xsd:dateTime); no row for other terms: error. -/
def opLt (X : XsdOps) : Term → Term → Option Bool
  | .lit l, .lit m =>
      if X.isNumeric l && X.isNumeric m then X.numLt l m
      else if isStr l && isStr m then some (cpLt l.lex.toList m.lex.toList)
      else if (boolValue l).isSome && (boolValue m).isSome then
        some (boolValue l == some false && boolValue m == some true)
      else if l.dt == xsdDateTime && m.dt == xsdDateTime && X.validLex l && X.validLex m then
        X.dtLt l m
      else none
  | _, _ => none

/-! ## 17.4.2 Functions on RDF terms (changed and new) -/

/-- 17.4.2.3 isIRI / isURI; 17.4.2.4 isBLANK; 17.4.2.5 isLITERAL: "Returns false otherwise",
in particular for triple terms. -/
def fIsIRI (t : Term) : Bool := t.isIri
def fIsBlank (t : Term) : Bool := t.isBnode
def fIsLiteral (t : Term) : Bool := t.isLit

/-- 17.4.2.6 isNUMERIC: appropriate datatype and valid lexical form. -/
def fIsNumeric (X : XsdOps) : Term → Bool
  | .lit l => X.isNumeric l
  | _ => false

/-- 17.4.2.7 STR(literal) = lexical form; STR(IRI) = code points; otherwise (blank node, triple
term) an error. -/
def fStr : Term → Option Term
  | .lit l => some (.lit (.str l.lex))
  | .iri i => some (.lit (.str i.val))
  | _ => none

/-- 17.4.2.8 LANG (literal ltrl): "Returns the language tag of ltrl, if it has one. It returns
an empty string if ltrl has no language tag."  Non-literals: error. -/
def fLang : Term → Option Term
  | .lit l => some (.lit (.str (l.lang.getD "")))
  | _ => none

/-- 17.4.2.9 LANGDIR (literal ltrl) (new): the base direction or "". -/
def fLangDir : Term → Option Term
  | .lit l => some (.lit (.str ((l.dir.map BaseDir.toText).getD "")))
  | _ => none

/-- 17.4.2.10 hasLANG (RDF term) (new): "true if the RDF term argument is a literal with a
language tag.  Otherwise, the function returns false." -/
def fHasLang : Term → Bool
  | .lit l => l.lang.isSome
  | _ => false

/-- 17.4.2.11 hasLANGDIR (RDF term) (new). -/
def fHasLangDir : Term → Bool
  | .lit l => l.dir.isSome
  | _ => false

/-- 17.4.2.12 DATATYPE (literal): the datatype IRI ("rdf:langString" without base direction,
"rdf:dirLangString" with). -/
def fDatatype : Term → Option Term
  | .lit l => some (.iri l.dt)
  | _ => none

/-- RDF 1.2 well-formedness of a literal with respect to the language datatypes. -/
def Literal.langWf (l : Literal) : Bool :=
  (if l.dt == rdfLangString then l.lang.isSome && l.lang != some "" && l.dir.isNone
   else if l.dt == rdfDirLangString then l.lang.isSome && l.lang != some "" && l.dir.isSome
   else l.lang.isNone && l.dir.isNone)

/-- 17.4.2.15 STRDT(xsd:string lexicalForm, IRI datatypeIRI) (argument now "xsd:string"
instead of "simple literal").  The Note "STRDT should not be called with datatypeIRI argument
rdf:langString or rdf:dirLangString" does not make such a call an error (Observation 10). -/
def fStrdt : Term → Term → Option Term
  | .lit l, .iri d => if isStr l then some (.lit (.typed l.lex d)) else none
  | _, _ => none

/-- 17.4.2.16 STRLANG: "The argument langTag MUST not be an empty string" (the examples make an
empty tag an error); arguments must be xsd:string literals. -/
def fStrlang : Term → Term → Option Term
  | .lit l, .lit t =>
      if isStr l && isStr t && t.lex != "" then some (.lit (.langStr l.lex t.lex)) else none
  | _, _ => none

/-- 17.4.2.17 STRLANGDIR (new): "The argument langTag MUST NOT be an empty string ... The
argument baseDirection MUST be either "ltr" or "rtl"" (violations are errors, per the
examples). -/
def fStrlangdir : Term → Term → Term → Option Term
  | .lit l, .lit t, .lit d =>
      if isStr l && isStr t && isStr d && t.lex != "" then
        (BaseDir.ofText? d.lex).map fun bd => .lit (.dirLangStr l.lex t.lex bd)
      else none
  | _, _, _ => none

/-! ## 17.4.6 Functions on triple terms (new) -/

/-- 17.4.6.1 TRIPLE(subj, pred, obj): "If the 3-tuple (subj, pred, obj) is an RDF triple ... the
function returns a triple term with these three elements.  Otherwise, the function raises an
error." -/
def fTriple (s p o : Term) : Option Term := if isRdfTriple s p o then some (.tt s p o) else none

/-- 17.4.6.2 SUBJECT, 17.4.6.3 PREDICATE, 17.4.6.4 OBJECT: the component, or an error "If the
argument is not a triple term". -/
def fSubject : Term → Option Term | .tt s _ _ => some s | _ => none
def fPredicate : Term → Option Term | .tt _ p _ => some p | _ => none
def fObject : Term → Option Term | .tt _ _ o => some o | _ => none

/-- 17.4.6.5 isTRIPLE. -/
def fIsTriple (t : Term) : Bool := t.isTT

theorem triple_components (s p o : Term) (h : isRdfTriple s p o = true) :
    (fTriple s p o >>= fSubject) = some s ∧ (fTriple s p o >>= fPredicate) = some p ∧
    (fTriple s p o >>= fObject) = some o := by
  simp [fTriple, h, fSubject, fPredicate, fObject]

/-! ## 17.4.3 Functions on strings: kinds and argument compatibility (changed) -/

/-- 17.4.3 "A string literal is one of the following: a literal with datatype xsd:string; a
literal with datatype rdf:langString and with language tag; a literal with datatype
rdf:dirLangString and with both a language tag and a base direction". -/
inductive StrKind where
  | plain
  | lang (tag : String)
  | dirLang (tag : String) (d : BaseDir)
  deriving DecidableEq, Repr

def strKind : Term → Option StrKind
  | .lit l =>
      if l.dt == xsdString && l.lang.isNone && l.dir.isNone then some .plain
      else if l.dt == rdfLangString && l.dir.isNone then l.lang.map StrKind.lang
      else if l.dt == rdfDirLangString then
        match l.lang, l.dir with
        | some t, some d => some (.dirLang t d)
        | _, _ => none
      else none
  | _ => none

/-- The literal of a given kind with a given lexical form ("a string literal of the same
kind"). -/
def StrKind.mk (k : StrKind) (s : String) : Term :=
  match k with
  | .plain => .lit (.str s)
  | .lang t => .lit (.langStr s t)
  | .dirLang t d => .lit (.dirLangStr s t d)

/-- 17.4.3 "Two string literal arguments are argument compatible if": both xsd:string; both
rdf:langString with the same language tag; both rdf:dirLangString with the same tag and the
same base direction; first rdf:langString and second xsd:string; first rdf:dirLangString and
second xsd:string.  (Tags compared exactly as written; Observation 1.) -/
def argCompatible : StrKind → StrKind → Bool
  | .plain, .plain => true
  | .lang a, .lang b => a == b
  | .dirLang a d, .dirLang b e => a == b && d == e
  | .lang _, .plain => true
  | .dirLang _ _, .plain => true
  | _, _ => false

/-- 17.4.3.1 STRLEN. -/
def fStrlen (t : Term) : Option Term := do
  let _ ← strKind t
  match t with
  | .lit l => pure (.lit (.typed (toString l.lex.length) xsdInteger))
  | _ => none

/-- 17.4.3.3 UCASE / 17.4.3.4 LCASE return a literal of the same kind (examples with
"foo"@en--ltr).  Case mapping is ASCII here (Unicode case mapping is a parameter of XPath;
simplified). -/
def fUcase (t : Term) : Option Term := do
  let k ← strKind t
  match t with
  | .lit l => pure (k.mk (String.ofList (l.lex.toList.map Char.toUpper)))
  | _ => none
def fLcase (t : Term) : Option Term := do
  let k ← strKind t
  match t with
  | .lit l => pure (k.mk (String.ofList (l.lex.toList.map Char.toLower)))
  | _ => none

/-- 17.4.3.2 SUBSTR(source, start[, length]): same kind as the source; 1-based code-point
indices (XPath fn:substring rounding of non-integer arguments not modelled). -/
def fSubstr (t : Term) (start : Nat) (len : Option Nat) : Option Term := do
  let k ← strKind t
  match t with
  | .lit l =>
      let cs := (l.lex.toList.drop (start - 1))
      let cs := match len with
        | some n => cs.take (if start = 0 then n - 1 else n)
        | none => cs
      pure (k.mk (String.ofList cs))
  | _ => none

def isPrefixL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => a == b && isPrefixL r s

/-- First occurrence of `pat` in `s`: (before, after). -/
def splitFirst (pat : List Char) : List Char → Option (List Char × List Char)
  | [] => if isPrefixL pat [] then some ([], []) else none
  | c :: r =>
    if isPrefixL pat (c :: r) then some ([], (c :: r).drop pat.length)
    else (splitFirst pat r).map fun (b, a) => (c :: b, a)

def lexOf : Term → String | .lit l => l.lex | _ => ""

/-- 17.4.3.8 STRBEFORE: argument compatible arguments; on a match "a literal of the same kind
as the first argument"; an empty second argument matches with empty result; "If there is no
such occurrence, an empty literal with datatype xsd:string is returned". -/
def fStrbefore (a b : Term) : Option Term := do
  let ka ← strKind a
  let kb ← strKind b
  if !argCompatible ka kb then none
  else match splitFirst (lexOf b).toList (lexOf a).toList with
    | some (before, _) => pure (ka.mk (String.ofList before))
    | none => pure (.lit (.str ""))

/-- 17.4.3.9 STRAFTER (same pattern). -/
def fStrafter (a b : Term) : Option Term := do
  let ka ← strKind a
  let kb ← strKind b
  if !argCompatible ka kb then none
  else match splitFirst (lexOf b).toList (lexOf a).toList with
    | some (_, after) => pure (ka.mk (String.ofList after))
    | none => pure (.lit (.str ""))

/-- 17.4.3.5-7 STRSTARTS, STRENDS, CONTAINS: argument compatible, else error. -/
def fContains (a b : Term) : Option Term := do
  let ka ← strKind a
  let kb ← strKind b
  if !argCompatible ka kb then none
  else pure (boolTerm (splitFirst (lexOf b).toList (lexOf a).toList).isSome)

/-- 17.4.3.10 CONCAT: zero arguments: ""; one argument: that argument; otherwise the
concatenation, with "rdf:dirLangString with the common language tag and base direction" if all
inputs have the same tag and direction, "rdf:langString with the common language tag" if all
have the same tag "and none of the arguments have a base direction", otherwise xsd:string. -/
def fConcat (args : List Term) : Option Term := do
  let ks ← args.mapM strKind
  match args, ks with
  | [], _ => pure (.lit (.str ""))
  | [a], _ => pure a
  | _, k :: rest =>
      let lex := String.join (args.map lexOf)
      let common : StrKind :=
        match k with
        | .plain => .plain
        | .lang t => if rest.all (· == .lang t) then .lang t else .plain
        | .dirLang t d => if rest.all (· == .dirLang t d) then .dirLang t d else .plain
      pure (common.mk lex)
  | _, [] => none

/-! ## 15.1 ORDER BY: order between kinds of terms (triple terms added) -/

/-- 15.1 "SPARQL also fixes an order between some kinds of RDF terms that would not otherwise be
ordered: (Lowest) no value assigned ..., Blank nodes, IRIs, RDF literals, Triple terms". -/
def kindRank : Option Term → Nat
  | none => 0
  | some (.bnode _) => 1
  | some (.iri _) => 2
  | some (.lit _) => 3
  | some (.tt ..) => 4

/-- 15.1 ascending order of two values: `some true` if a precedes b, `some false` if b precedes
a, `none` if "the relative order is undefined".  Same kind: IRIs "are ordered by comparing them
as literals with datatype xsd:string"; literals by the "<" operator; blank nodes and triple
terms have no relative order.  Extensions may refine `none` (operator extensibility). -/
def orderLt (X : XsdOps) (a b : Option Term) : Option Bool :=
  if kindRank a < kindRank b then some true
  else if kindRank b < kindRank a then some false
  else match a, b with
    | some (.iri i), some (.iri j) =>
        if i == j then none else some (cpLt i.val.toList j.val.toList)
    | some (.lit l), some (.lit m) =>
        match opLt X (.lit l) (.lit m), opLt X (.lit m) (.lit l) with
        | some true, _ => some true
        | _, some true => some false
        | _, _ => none
    | _, _ => none

end Owl2Verify.SemWeb.Full.Sparql12
