import Owl2Verify.SemWeb.Full.RifDtb.Builtins2

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Builtins3
  RIF-DTB Section 4.9 (rdf:XMLLiteral), 4.10 (rdf:PlainLiteral), 4.11 (RIF lists), and the
  complete catalogue of Section 4.

  Lists: `Dlist` is the set of `Obj.lst` objects; `Ilist(t0 ... tn) = Obj.lst [t0, ..., tn]`,
  `Ilist⁻¹` is the projection.  "Normal RIF equality" of list items is identity of objects
  (`Obj.beq`), see the modelling note in `Owl2Verify.SemWeb.Full.RifDtb.Values`.
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-! ### 4.9 rdf:XMLLiteral -/

def argXml (P : Params) (o : Obj) : Option String :=
  match argIn P .xmlLiteral o with | some (.xml s) => some s | _ => none

def predsXml : List PredSpec :=
  [ ⟨Dt.predNs ++ "XMLLiteral-equal", .exactly 2, fun P args =>
      match args with
      | [a, b] => do let x ← argXml P a; let y ← argXml P b; some (x == y)
      | _ => none⟩
  , ⟨Dt.predNs ++ "XMLLiteral-not-equal", .exactly 2, fun P args =>
      match args with
      | [a, b] => do let x ← argXml P a; let y ← argXml P b; some (x != y)
      | _ => none⟩ ]

/-! ### 4.10 rdf:PlainLiteral -/

/-- Decode a value of the value space of `rdf:PlainLiteral`: a string `s` (no language) or a pair. -/
def argPL (P : Params) (o : Obj) : Option (String × String) :=
  match argIn P .plainLiteral o with
  | some (.str s) => some (s, "")
  | some (.pl s l) => some (s, l)
  | _ => none

/-- `plfn:matches-language-range` (RDF-PLAINLITERAL 5.3.2): "$arg is an rdf:PlainLiteral data value
    of the form < s, l > with l a language tag that matches the extended language range $range as
    specified by the extended filtering algorithm" (RFC 4647 Section 3.3.2, `extendedFilter`);
    a plain string value (empty language) never matches.  (Corrected in the completion pass:
    the first version used basic filtering.) -/
def langRangeMatches (tag range : String) : Bool :=
  !tag.isEmpty && extendedFilter range tag

def funcsPlainLiteral : List FuncSpec :=
  [ ⟨Dt.funcNs ++ "PlainLiteral-from-string-lang", .exactly 2, fun P args =>
      match args with
      | [a, b] => do
        let s ← argStr a
        let l ← argStr b
        if !l.isEmpty && bcp47WF l then some (Obj.val (.pl s (lowerAscii l))) else none
      | _ => none⟩
  , ⟨Dt.funcNs ++ "string-from-PlainLiteral", .exactly 1, fun P args =>
      match args with
      | [a] => (argPL P a).map (fun p => Obj.str p.1)
      | _ => none⟩
  , ⟨Dt.funcNs ++ "lang-from-PlainLiteral", .exactly 1, fun P args =>
      match args with
      | [a] => (argPL P a).map (fun p => Obj.str p.2)
      | _ => none⟩
  , ⟨Dt.funcNs ++ "PlainLiteral-compare", .between 2 3, fun P args =>
      match args with
      | [a, b] => do
        let x ← argPL P a
        let y ← argPL P b
        if x.2 == y.2 then some (Obj.int (ordInt (cpCmp x.1.toList y.1.toList))) else none
      | _ => none⟩
  , ⟨Dt.funcNs ++ "PlainLiteral-length", .exactly 1, fun P args =>
      match args with
      | [a] => (argPL P a).map (fun p => Obj.int (p.1.toList.length : Nat))
      | _ => none⟩ ]

def predsPlainLiteral : List PredSpec :=
  [ ⟨Dt.predNs ++ "matches-language-range", .exactly 2, fun P args =>
      match args with
      | [a, b] => do
        let x ← argPL P a
        let r ← argStr b
        if !r.isEmpty && bcp47WF r then some (langRangeMatches x.2 r) else none
      | _ => none⟩ ]

/-! ### 4.11 RIF lists -/

/-- `Ilist⁻¹`: the items of an object of `Dlist`. -/
def Obj.items? : Obj → Option (List Obj)
  | .lst l => some l
  | _ => none

/-- 4.11.1 Position numbering: positions count from zero; a negative position has the length
    added to it.  `none`: not a position between `0` and `n` (`n + 1` is the length). -/
def normPos (len : Nat) (i : Int) : Option Nat :=
  let p : Int := if i < 0 then (len : Int) + i else i
  if 0 ≤ p && p < (len : Int) then some p.toNat else none

def argPosInt (P : Params) (o : Obj) : Option Int := argIntIn P .int o

/-- Remove duplicates, keeping the first occurrence. -/
def dedupObj (l : List Obj) : List Obj :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def listFunc (name : String) (ar : Arity) (f : Params → List Obj → Option Obj) : FuncSpec :=
  ⟨Dt.funcNs ++ name, ar, f⟩

def funcsList : List FuncSpec :=
  [ listFunc "make-list" (.atLeast 0) (fun _ args => some (.lst args))
  , listFunc "count" (.exactly 1) (fun _ args => match args with
      | [l] => l.items?.map (fun xs => Obj.int (xs.length : Nat))
      | _ => none)
  , listFunc "get" (.exactly 2) (fun P args => match args with
      | [l, i] => do
        let xs ← l.items?
        let k ← argPosInt P i
        let p ← normPos xs.length k
        xs[p]?
      | _ => none)
  , listFunc "sublist" (.between 2 3) (fun P args => match args with
      | [l, i] => do
        let xs ← l.items?
        let s ← normPos xs.length (← argPosInt P i)
        some (.lst (xs.drop s))
      | [l, i, j] => do
        let xs ← l.items?
        let s ← normPos xs.length (← argPosInt P i)
        let stop ← argPosInt P j
        let e : Int := if stop < 0 then (xs.length : Int) + stop else stop
        if e < 0 then none else
        let e' := Nat.min e.toNat xs.length
        if s ≤ e' then some (.lst ((xs.drop s).take (e' - s))) else none
      | _ => none)
  , listFunc "append" (.atLeast 1) (fun _ args => match args with
      | l :: items => l.items?.map (fun xs => Obj.lst (xs ++ items))
      | _ => none)
  , listFunc "concatenate" (.atLeast 1) (fun _ args => do
      let ls ← args.mapM Obj.items?
      some (.lst ls.flatten))
  , listFunc "insert-before" (.exactly 3) (fun P args => match args with
      | [l, i, s] => do
        let xs ← l.items?
        let p ← normPos xs.length (← argPosInt P i)
        some (.lst (xs.take p ++ s :: xs.drop p))
      | _ => none)
  , listFunc "remove" (.exactly 2) (fun P args => match args with
      | [l, i] => do
        let xs ← l.items?
        let p ← normPos xs.length (← argPosInt P i)
        some (.lst (xs.take p ++ xs.drop (p + 1)))
      | _ => none)
  , listFunc "reverse" (.exactly 1) (fun _ args => match args with
      | [l] => l.items?.map (fun xs => Obj.lst xs.reverse)
      | _ => none)
  , listFunc "index-of" (.exactly 2) (fun _ args => match args with
      | [l, v] => do
        let xs ← l.items?
        some (.lst (((xs.zip (List.range xs.length)).filter (fun p => p.1 == v)).map
          (fun p => Obj.int (p.2 : Nat))))
      | _ => none)
  , listFunc "union" (.atLeast 1) (fun _ args => do
      let ls ← args.mapM Obj.items?
      some (.lst (dedupObj ls.flatten)))
  , listFunc "distinct-values" (.exactly 1) (fun _ args => match args with
      | [l] => l.items?.map (fun xs => Obj.lst (dedupObj xs))
      | _ => none)
  , listFunc "intersect" (.atLeast 1) (fun _ args => do
      let ls ← args.mapM Obj.items?
      match ls with
      | [] => none
      | first :: rest => some (.lst (dedupObj (first.filter (fun x => rest.all (fun r => r.contains x))))))
  , listFunc "except" (.exactly 2) (fun _ args => match args with
      | [l1, l2] => do
        let xs ← l1.items?
        let ys ← l2.items?
        some (.lst (dedupObj (xs.filter (fun x => !ys.contains x))))
      | _ => none) ]

def predsList : List PredSpec :=
  [ ⟨Dt.predNs ++ "is-list", .exactly 1, fun _ args =>
      match args with
      | [.lst _] => some true
      | [.openl _ _] => some true
      | [_] => some false
      | _ => none⟩
  , ⟨Dt.predNs ++ "list-contains", .exactly 2, fun _ args =>
      match args with
      | [l, s] => l.items?.map (fun xs => xs.contains s)
      | _ => none⟩ ]

/-! ### The catalogue of Section 4 -/

/-- All built-in functions: casts (4.4), numeric (4.5.1), boolean (4.6.1), strings (4.7.1),
    dates/times/durations (4.8.1), PlainLiteral (4.10.1), lists (4.11.4). -/
def builtinFuncs : List FuncSpec :=
  Dt.all.map castFunc ++
  [ numericFunc "numeric-add" .add, numericFunc "numeric-subtract" .sub,
    numericFunc "numeric-multiply" .mul, numericFunc "numeric-divide" .div,
    numericFunc "numeric-integer-divide" .idiv, numericFunc "numeric-mod" .mod,
    funcNot,
    funcCompare, funcConcat, funcStringJoin, funcSubstring, funcStringLength, funcUpper,
    funcLower, funcEncodeForUri, funcIriToUri, funcEscapeHtmlUri, funcSubstringBefore,
    funcSubstringAfter, funcReplace ] ++
  funcsDateTime ++ funcsPlainLiteral ++ funcsList

/-- All built-in predicates: 4.1, guards 4.2, negative guards 4.3, `iri-string` 4.4.4, numeric
    4.5.2, boolean 4.6.2, strings 4.7.2, dates 4.8.2, XML 4.9, PlainLiteral 4.10.2, lists 4.11.3. -/
def builtinPreds : List PredSpec :=
  [predLiteralNotIdentical] ++ Dt.all.map guardPred ++ Dt.all.map negGuardPred ++
  [predIriString] ++
  [ numericPred "numeric-equal" (· == some .eq),
    numericPred "numeric-less-than" (· == some .lt),
    numericPred "numeric-greater-than" (· == some .gt),
    numericPred "numeric-not-equal" (· != some .eq),
    numericPred "numeric-less-than-or-equal" (fun o => o == some .eq || o == some .lt),
    numericPred "numeric-greater-than-or-equal" (fun o => o == some .eq || o == some .gt),
    boolPred "boolean-equal" (· == ·),
    boolPred "boolean-less-than" (fun a b => !a && b),
    boolPred "boolean-greater-than" (fun a b => a && !b),
    predContains, predStartsWith, predEndsWith, predMatches ] ++
  predsDateTime ++ predsXml ++ predsPlainLiteral ++ predsList

/-- The catalogue of RIF built-ins defined by this document. -/
def rifDtbCatalogue : Catalogue := ⟨builtinFuncs, builtinPreds⟩

def findFunc (iri : String) : Option FuncSpec := builtinFuncs.find? (·.iri == iri)
def findPred (iri : String) : Option PredSpec := builtinPreds.find? (·.iri == iri)

/-- `Iexternal` of a built-in function given by local name in the `func:` namespace (`none` if
    outside the domain or unknown). -/
def callFunc (P : Params) (name : String) (args : List Obj) : Option Obj :=
  match findFunc (Dt.funcNs ++ name) with
  | some f => if f.arity.ok args.length then f.eval P args else none
  | none => none
/-- `Itruth ∘ Iexternal` of a built-in predicate given by local name in the `pred:` namespace. -/
def callPred (P : Params) (name : String) (args : List Obj) : Option Bool :=
  match findPred (Dt.predNs ++ name) with
  | some f => if f.arity.ok args.length then f.eval P args else none
  | none => none
/-- A cast by datatype IRI. -/
def callCast (P : Params) (d : Dt) (args : List Obj) : Option Obj :=
  (castFunc d).eval P args

end Owl2Verify.SemWeb.Full.RifDtb
