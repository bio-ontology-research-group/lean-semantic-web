import Owl2Verify.SemWeb.Full.RifBldCore.Syntax

/-!
# RIF-BLD (Second Edition)
## Part 3: the EBNF grammar of §2.6 (informative), at the level of abstract syntax

Each nonterminal of the grammar becomes a Boolean predicate on `Expr`. An optional `IRIMETA?`
is an optional `annot` wrapper. Lexical nonterminals (`Const`, `Var`, `Name`, `NCName`,
`ANGLEBRACKIRI`, `CURIE`, `CONSTSHORT`, `UNICODESTRING`, `SYMSPACE`) are defined in RIF-DTB and
RFC 3987; they are represented by the Lean types `Const`, `Var`, `ArgName`, `String` and are
not checked here. The grammar is context-free, so none of the prose conditions (distinct
variables, quantified variables, well-formedness) are part of these predicates.
-/

namespace Owl2Verify.SemWeb.Full.RifBldCore
namespace Ebnf

/-- `IRICONST` inside `IRIMETA`: "An IRICONST is rif:iri constant". -/
def iriConstOK : Option Const → Bool
  | none => true
  | some c => c.sym == rifIri

/-- Not itself annotated (each production allows one `IRIMETA?`). -/
def notAnnot : Expr → Bool
  | .annot _ _ _ => false
  | _ => true

mutual
/-- `TERM ::= IRIMETA? (Const | Var | Expr | List | 'External' '(' Expr ')')`,
`Expr ::= UNITERM`, `UNITERM ::= Const '(' (TERM* | (Name '->' TERM)*) ')'`,
`List ::= 'List' '(' TERM* ')' | 'List' '(' TERM+ '|' TERM ')'`, and
`IRIMETA ::= '(*' IRICONST? (Frame | 'And' '(' Frame* ')')? '*)'`. -/
def TERM : Expr → Bool
  | .const _ => true
  | .var _ => true
  | .pos _ as => TERMs as
  | .named _ ns vs => ns.length == vs.length && TERMs vs
  | .list as => TERMs as
  | .openList as t => !as.isEmpty && TERMs as && TERM t
  | .external (.pos _ as) => TERMs as
  | .external (.named _ ns vs) => ns.length == vs.length && TERMs vs
  | .annot i m e => iriConstOK i && META m && notAnnot e && TERM e
  | _ => false
/-- `TERM*`. -/
def TERMs : List Expr → Bool
  | [] => true
  | e :: es => TERM e && TERMs es
/-- The optional metadata of `IRIMETA`: `Frame | 'And' '(' Frame* ')'`, where
`Frame ::= TERM '[' (TERM '->' TERM)* ']'`. -/
def META : Option Expr → Bool
  | none => true
  | some (.frame o ks vs) => ks.length == vs.length && TERM o && TERMs ks && TERMs vs
  | some (.and fs) => Frames fs
  | some _ => false
/-- `Frame*`. -/
def Frames : List Expr → Bool
  | [] => true
  | .frame o ks vs :: fs => ks.length == vs.length && TERM o && TERMs ks && TERMs vs && Frames fs
  | _ => false
end

/-- `ATOMIC ::= IRIMETA? (Atom | Equal | Member | Subclass | Frame)` with `Atom ::= UNITERM`,
`Equal ::= TERM '=' TERM`, `Member ::= TERM '#' TERM`, `Subclass ::= TERM '##' TERM`,
`Frame ::= TERM '[' (TERM '->' TERM)* ']'`. -/
def ATOMIC : Expr → Bool
  | .pos _ as => TERMs as
  | .named _ ns vs => ns.length == vs.length && TERMs vs
  | .equal a b => TERM a && TERM b
  | .member a b => TERM a && TERM b
  | .subclass a b => TERM a && TERM b
  | .frame o ks vs => ks.length == vs.length && TERM o && TERMs ks && TERMs vs
  | .annot i m e => iriConstOK i && META m && notAnnot e &&
      (match e with
        | .pos _ as => TERMs as
        | .named _ ns vs => ns.length == vs.length && TERMs vs
        | .equal a b => TERM a && TERM b
        | .member a b => TERM a && TERM b
        | .subclass a b => TERM a && TERM b
        | .frame o ks vs => ks.length == vs.length && TERM o && TERMs ks && TERMs vs
        | _ => false)
  | _ => false

mutual
/-- `FORMULA ::= IRIMETA? 'And' '(' FORMULA* ')' | IRIMETA? 'Or' '(' FORMULA* ')' |
IRIMETA? 'Exists' Var+ '(' FORMULA ')' | ATOMIC | IRIMETA? 'External' '(' Atom ')'`. -/
def FORMULA : Expr → Bool
  | .and fs => FORMULAs fs
  | .or fs => FORMULAs fs
  | .exists vs f => !vs.isEmpty && FORMULA f
  | .external (.pos _ as) => TERMs as
  | .external (.named _ ns vs) => ns.length == vs.length && TERMs vs
  | .annot i m e => iriConstOK i && META m && notAnnot e && FORMULA e
  | e => ATOMIC e
/-- `FORMULA*`. -/
def FORMULAs : List Expr → Bool
  | [] => true
  | e :: es => FORMULA e && FORMULAs es
end

/-- `Implies ::= IRIMETA? (ATOMIC | 'And' '(' ATOMIC* ')') ':-' FORMULA`. -/
def Implies : Expr → Bool
  | .implies (.and hs) b => hs.all ATOMIC && FORMULA b
  | .implies h b => ATOMIC h && FORMULA b
  | .annot i m (.implies (.and hs) b) => iriConstOK i && META m && hs.all ATOMIC && FORMULA b
  | .annot i m (.implies h b) => iriConstOK i && META m && ATOMIC h && FORMULA b
  | _ => false

/-- `CLAUSE ::= Implies | ATOMIC`. -/
def CLAUSE (e : Expr) : Bool := Implies e || ATOMIC e

/-- `RULE ::= (IRIMETA? 'Forall' Var+ '(' CLAUSE ')') | CLAUSE`. -/
def RULE : Expr → Bool
  | .forall vs c => !vs.isEmpty && CLAUSE c
  | .annot i m (.forall vs c) => iriConstOK i && META m && !vs.isEmpty && CLAUSE c
  | e => CLAUSE e

mutual
/-- `Group ::= IRIMETA? 'Group' '(' (RULE | Group)* ')'`. -/
def Group : Expr → Bool
  | .group fs => Members fs
  | .annot i m (.group fs) => iriConstOK i && META m && Members fs
  | _ => false
/-- `(RULE | Group)*`. -/
def Members : List Expr → Bool
  | [] => true
  | e :: es => (RULE e || Group e) && Members es
end

/-- `Document ::= IRIMETA? 'Document' '(' Base? Prefix* Import* Group? ')'`,
`Base ::= 'Base' '(' ANGLEBRACKIRI ')'`, `Prefix ::= 'Prefix' '(' NCName ANGLEBRACKIRI ')'`,
`Import ::= IRIMETA? 'Import' '(' LOCATOR PROFILE? ')'`. -/
def Document (d : RifBldCore.Document) : Bool :=
  iriConstOK d.annId && META d.annMeta && directiveOrderOK 0 d.directives &&
  d.directives.all (fun
    | .imp i m _ _ => iriConstOK i && META m
    | _ => true) &&
  (match d.group with | none => true | some g => Group g)

end Ebnf
end Owl2Verify.SemWeb.Full.RifBldCore
