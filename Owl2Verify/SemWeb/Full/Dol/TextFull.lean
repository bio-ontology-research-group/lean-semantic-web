import Owl2Verify.SemWeb.Full.Dol.Gaps
/-!
  Owl2Verify.SemWeb.Full.Dol.TextFull

  DOL 1.0, the rest of the concrete syntax: network definitions (9.4.2, with path exclusions),
  mapping definitions and alignments (9.6.2), separators in prefix bindings and all library items
  (9.3.2), with a printer and a parser for each, and round trips on examples. On top of them, the
  conformance notions of 2.5 (a document well-formed according to the grammar) and 2.6
  (conformant parsers and printers).

  Choices where the grammar is ambiguous (Observations 17 and 32):
  * a bare IRI where `GroupOMS` and `NetworkName` (or `Network`) are both possible is read as the
    OMS reference (refinements, entailments, equivalences); a comma-separated list is a network;
  * after `via`, a map with `translation` or `|->` is an `OMSRefinementMap`, otherwise a
    `NetworkRefinementMap`;
  * in `Symbol [Relation] [Confidence] GeneralizedTerm`, an IRI after the symbol is the relation
    reference exactly when a term still follows.
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-! ## Printing -/

def StdRelation.print : StdRelation → String
  | .subsumes => ">" | .isSubsumed => "<" | .equivalent => "=" | .incompatible => "%"
  | .hasInstance => "ni" | .instanceOf => "in"

def Relation.print : Relation → String
  | .std r => r.print
  | .ref i => i.print

/-- `Double` in `[0, 1]`, as the decimal `num / 10^scale`. -/
def Confidence.print (c : Confidence) : String :=
  if c.scale = 0 then toString c.num else
  let p := 10 ^ c.scale
  let f := toString (c.num % p)
  toString (c.num / p) ++ "." ++ String.ofList (List.replicate (c.scale - f.length) '0') ++ f

def AlignmentCardinality.print : AlignmentCardinality → String
  | .one => "1" | .opt => "?" | .plus => "+" | .star => "*"

def AlignmentSemantics.print : AlignmentSemantics → String
  | .singleDomain => "SingleDomain" | .globalDomain => "GlobalDomain"
  | .contextualizedDomain => "ContextualizedDomain"

def InterpKeyword.print : InterpKeyword → String
  | .interpretation => "interpretation" | .view => "view" | .refinement => "refinement"

def OMSKeyword.print : OMSKeyword → String
  | .ontology => "ontology" | .onto => "onto" | .specification => "specification"
  | .spec => "spec" | .model => "model" | .oms => "oms"

def optStr {α : Type} (f : α → String) : Option α → String
  | some a => f a ++ " "
  | none => ""

/-- `GroupOMS ::= '{' OMS '}' | OMSRef`. -/
def OMS.printGroup : OMS → String
  | .extending (.closable (.ref r none)) => r.print
  | o => "{ " ++ o.print ++ " }"

mutual
def Correspondence.print : Correspondence → String
  | .default_ => "*"
  | .block rel conf cs =>
    "relation " ++ optStr Relation.print rel ++ optStr Confidence.print conf ++ "{ " ++
      Correspondence.printList cs ++ " }"
  | .single s rel conf t id =>
    s.print ++ " " ++ optStr Relation.print rel ++ optStr Confidence.print conf ++ t.print ++
      (match id with | some i => " %(" ++ i.print ++ ")%" | none => "")
def Correspondence.printList : List Correspondence → String
  | [] => ""
  | [c] => c.print
  | c :: cs => c.print ++ ", " ++ Correspondence.printList cs
end

/-- `RefMap ::= 'via' (OMSRefinementMap | NetworkRefinementMap)`. -/
def omsRefMapPrint (t : Option LangTrans) (m : Option (List GSymMapItem)) : String :=
  match t, m with
  | none, none => ""
  | _, _ => " via" ++ ((t.map fun x => " translation " ++ x.print).getD "") ++
      ((m.map fun l => " " ++ commaSep (l.map GSymMapItem.print)).getD "")

mutual
/-- Refinements; the grammar has no brackets around a compound refinement, so a compound right
    operand is printed as is (and read back left-associated). -/
def Refinement.print : Refinement → String
  | .oms o => o.printGroup
  | .network n => n.print
  | .omsRefined r1 t m r2 => r1.print ++ " refined" ++ omsRefMapPrint t m ++ " to " ++ r2.print
  | .netRefined r1 ms r2 =>
    r1.print ++ " refined via " ++ Refinement.printList ms ++ " to " ++ r2.print
  | .interpreted r1 t m r2 => r1.print ++ " interpreted" ++ omsRefMapPrint t m ++ " by " ++ r2.print
termination_by structural r => r
def Refinement.printList : List Refinement → String
  | [] => ""
  | [r] => r.print
  | r :: rs => r.print ++ ", " ++ Refinement.printList rs
termination_by structural l => l
end

def InterpretationDefinition.print (d : InterpretationDefinition) : String :=
  d.keyword.print ++ " " ++ d.name.print ++ " " ++ optStr ConservativityStrength.print d.cs ++ ": " ++
    d.source.printGroup ++ " to " ++ d.target.printGroup ++
    (if d.trans.isEmpty && d.smap.isNone then "" else
      " =" ++ String.join (d.trans.map fun t => " translation " ++ t.print) ++
      ((d.smap.map fun l => " " ++ commaSep (l.map GSymMapItem.print)).getD "")) ++ " end"

def EntailmentType.print : EntailmentType → String
  | .omsOms p c => p.printGroup ++ " entails " ++ c.printGroup
  | .networkOms n net c => n.print ++ " in " ++ net.print ++ " entails " ++ c.printGroup
  | .networkNetwork a b => a.print ++ " entails " ++ b.print

def EquivalenceType.print : EquivalenceType → String
  | .oms a b m => a.printGroup ++ " <-> " ++ b.printGroup ++ ((m.map fun o => " = " ++ o.print).getD "")
  | .network a b m => a.print ++ " <-> " ++ b.print ++ ((m.map fun o => " = " ++ o.print).getD "")

def AlignmentDefinition.print (d : AlignmentDefinition) : String :=
  "alignment " ++ d.name.print ++ " " ++
    ((d.card.map fun (a, b) => a.print ++ " " ++ b.print ++ " ").getD "") ++ ": " ++
    d.source.printGroup ++ " to " ++ d.target.printGroup ++
    (if d.correspondences.isEmpty then "" else " = " ++ Correspondence.printList d.correspondences) ++
    ((d.semantics.map fun s => " assuming " ++ s.print).getD "") ++ " end"

def MappingDefinition.print : MappingDefinition → String
  | .interpretation d => d.print
  | .refinement k n r => k.print ++ " " ++ n.print ++ " = " ++ r.print ++ " end"
  | .entailment n t => "entailment " ++ n.print ++ " = " ++ t.print ++ " end"
  | .equivalence n t => "equivalence " ++ n.print ++ " : " ++ t.print ++ " end"
  | .consExt d =>
    "cons-ext " ++ d.name.print ++ " " ++ optStr ConservativityStrength.print d.cs ++ ": " ++
      d.module.printGroup ++ " of " ++ d.whole.printGroup ++ " for " ++ commaSep (d.iface.map IRI.print)
  | .alignment d => d.print

def NetworkDefinition.print (d : NetworkDefinition) : String :=
  "network " ++ d.name.print ++ " = " ++ optStr ConservativityStrength.print d.cs ++ d.network.print

def OMSDefinition.print (d : OMSDefinition) : String :=
  d.keyword.print ++ " " ++ d.name.print ++ " = " ++ optStr ConservativityStrength.print d.cs ++
    d.oms.print ++ " end"

def Definition.print : Definition → String
  | .oms d => d.print
  | .network d => d.print
  | .mapping d => d.print

def LibraryItem.print : LibraryItem → String
  | .import_ i => "import " ++ i.print
  | .definition d => d.print
  | .qualification q => q.print

def PrefixBinding.print (b : PrefixBinding) : String :=
  (match b.pfx with | none => ":" | some p => p ++ ":") ++ " <" ++ b.iri ++ ">" ++
    ((b.separators.map fun s => " separators " ++ s.libraryOMS ++ " " ++ s.omsSymbol).getD "")

def DOLLibrary.print (l : DOLLibrary) : String :=
  ((l.prefixMap.map fun pm => "%prefix( " ++ " ".intercalate (pm.map PrefixBinding.print) ++ " )%\n").getD "") ++
    "library " ++ l.name.print ++ "\n" ++ l.qualification.print ++ "\n" ++
    "\n".intercalate (l.items.map LibraryItem.print)

/-! ## Parsing -/

def stdRelOf : String → Option StdRelation
  | ">" => some .subsumes | "<" => some .isSubsumed | "=" => some .equivalent
  | "%" => some .incompatible | "ni" => some .hasInstance | "in" => some .instanceOf
  | _ => none

def cardOf : String → Option AlignmentCardinality
  | "1" => some .one | "?" => some .opt | "+" => some .plus | "*" => some .star
  | _ => none

def semOf : String → Option AlignmentSemantics
  | "SingleDomain" => some .singleDomain | "GlobalDomain" => some .globalDomain
  | "ContextualizedDomain" => some .contextualizedDomain
  | _ => none

def interpKwOf : String → Option InterpKeyword
  | "interpretation" => some .interpretation | "view" => some .view
  | "refinement" => some .refinement
  | _ => none

/-- `Double`: digits, optionally `.` and digits, as `num / 10^scale`; must lie in `[0, 1]`. -/
def confOf (w : String) : Option Confidence :=
  let cs := w.toList
  let (ip, rest) := cs.span Char.isDigit
  if ip.isEmpty then none else
  let toN (l : List Char) : Nat := l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
  match rest with
  | [] => let c : Confidence := ⟨toN ip, 0⟩; if c.inRange then some c else none
  | '.' :: fp =>
    if fp.isEmpty || !fp.all Char.isDigit then none else
    let c : Confidence := ⟨toN (ip ++ fp), fp.length⟩
    if c.inRange then some c else none
  | _ => none

/-- Tokens that end a single correspondence. -/
def corrEnd : List Tok → Bool
  | [] => true
  | .comma :: _ => true
  | .annot _ :: _ => true
  | .word "end" :: _ => true
  | .word "assuming" :: _ => true
  | _ => false

/-- An optional conservativity annotation. -/
def pCons : List Tok → Option ConservativityStrength × List Tok
  | .word w :: r => match consOfWord w with
    | some c => (some c, r)
    | none => (none, .word w :: r)
  | ts => (none, ts)

/-- A relation (standard or reference) if one is present before the confidence and the term. -/
def pRelation (ts : List Tok) : Option Relation × List Tok :=
  match ts with
  | .word w :: r =>
    match stdRelOf w with
    | some x => (some (.std x), r)
    | none =>
      if (confOf w).isSome then (none, ts) else
      match pIRI ts with
      | some (i, r') => if corrEnd r' then (none, ts) else (some (.ref i), r')
      | none => (none, ts)
  | .iri _ :: _ =>
    match pIRI ts with
    | some (i, r') => if corrEnd r' then (none, ts) else (some (.ref i), r')
    | none => (none, ts)
  | _ => (none, ts)

def pConfidence (ts : List Tok) : Option Confidence × List Tok :=
  match ts with
  | .word w :: r => match confOf w with
    | some c => if corrEnd r then (none, ts) else (some c, r)
    | none => (none, ts)
  | _ => (none, ts)

/-- `Correspondence (',' Correspondence)*`. -/
def pCorrs : Nat → List Tok → Option (List Correspondence × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (c, r) ← (match ts with
      | .word "*" :: r => some (Correspondence.default_, r)
      | .word "relation" :: r =>
        let (rel, r) := match r with
          | .brace _ :: _ => (none, r)
          | _ => pRelation r
        let (conf, r) := match r with
          | .word w :: r' => match confOf w with
            | some c => (some c, r')
            | none => (none, r)
          | _ => (none, r)
        match r with
        | .brace b :: r' => do
          let inner ← tokenizeStr (String.ofList b)
          let (cs, rest) ← pCorrs n inner
          if rest.isEmpty then some (.block rel conf cs, r') else none
        | _ => none
      | _ => do
        let (s, r) ← pIRI ts
        let (rel, r) := pRelation r
        let (conf, r) := pConfidence r
        let (t, r) ← pIRI r
        let (id, r) := pAnnotIRI r
        some (.single s rel conf t id, r) : Option (Correspondence × List Tok))
    match r with
    | .comma :: r' => do let (cs, r'') ← pCorrs n r'; pure (c :: cs, r'')
    | _ => pure ([c], r)

/-- `ExcludedElement (',' ExcludedElement)*`, `ExcludedElement ::= IRI '->' IRI | IRI`. -/
def pExcluded : Nat → List Tok → Option (List ExcludedElement × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (a, r) ← pIRI ts
    let (e, r) ← (match r with
      | .word "->" :: r' => do let (b, r'') ← pIRI r'; pure (ExcludedElement.path a b, r'')
      | _ => pure (ExcludedElement.ref a, r) : Option (ExcludedElement × List Tok))
    match r with
    | .comma :: r' => do let (es, r'') ← pExcluded n r'; pure (e :: es, r'')
    | _ => pure ([e], r)

/-- 9.4.2 `Network ::= NetworkElements [ExcludedElements]`. -/
def pNetwork (n : Nat) (ts : List Tok) : Option (Network × List Tok) := do
  let (es, r) ← pNetElems n ts
  match r with
  | .word "excluding" :: r' => do let (xs, r'') ← pExcluded n r'; pure (⟨es, xs⟩, r'')
  | _ => pure (⟨es, []⟩, r)

/-- `GroupOMS`. -/
def pGroupOMS (n : Nat) (ts : List Tok) : Option (OMS × List Tok) := pOMS.pGroup n ts

/-- Whether a network (more than one element, an `Id :` or an exclusion) is written: otherwise a
    single IRI is read as a group OMS. -/
def looksLikeNetwork (n : Nat) (ts : List Tok) : Bool :=
  match ts with
  | .brace _ :: _ => false
  | _ => match pNetwork n ts with
    | some (net, _) => net.elements.length > 1 || !net.excluded.isEmpty ||
        net.elements.any (·.id.isSome)
    | none => false

/-- `RefMap` after `via`. -/
def pRefMapOMS (n : Nat) (ts : List Tok) : Option (Option LangTrans × Option (List GSymMapItem) × List Tok) :=
  let (t, r) : Option LangTrans × List Tok := match ts with
    | .word "translation" :: r => match pLangTrans r with
      | some (x, r') => (some x, r')
      | none => (none, ts)
    | _ => (none, ts)
  match r with
  | .word "to" :: _ | .word "by" :: _ => if t.isSome then some (t, none, r) else none
  | _ => (pSymMap n r).map fun (m, r') => (t, some m, r')

def hasMapArrow : List Tok → Bool
  | [] => false
  | .word "|->" :: _ => true
  | .word "to" :: _ | .word "by" :: _ => false
  | _ :: r => hasMapArrow r

mutual
/-- `Refinement`: primaries (`GroupOMS`, `NetworkName`) combined left to right with
    `refined [RefMap] to` and `interpreted [RefMap] by`. -/
def pRefinement : Nat → List Tok → Option (Refinement × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (o, r) ← pGroupOMS n ts
    pRefRest n (.oms o) r
def pRefPrimary : Nat → List Tok → Option (Refinement × List Tok)
  | 0, _ => none
  | n + 1, ts => (pGroupOMS n ts).map fun (o, r) => (.oms o, r)
def pRefList : Nat → List Tok → Option (List Refinement × List Tok)
  | 0, _ => none
  | n + 1, ts => do
    let (x, r) ← pRefPrimary n ts
    match r with
    | .comma :: r' => do let (xs, r'') ← pRefList n r'; pure (x :: xs, r'')
    | _ => pure ([x], r)
def pRefRest : Nat → Refinement → List Tok → Option (Refinement × List Tok)
  | 0, _, _ => none
  | n + 1, r1, .word "refined" :: r => do
    match r with
    | .word "via" :: r' =>
      if (match r' with | .word "translation" :: _ => true | _ => false) || hasMapArrow r' then do
        let (t, m, r'') ← pRefMapOMS n r'
        match r'' with
        | .word "to" :: r3 => do
          let (r2, r4) ← pRefPrimary n r3
          pRefRest n (.omsRefined r1 t m r2) r4
        | _ => none
      else do
        let (ms, r'') ← pRefList n r'
        match r'' with
        | .word "to" :: r3 => do
          let (r2, r4) ← pRefPrimary n r3
          pRefRest n (.netRefined r1 ms r2) r4
        | _ => none
    | .word "to" :: r3 => do
      let (r2, r4) ← pRefPrimary n r3
      pRefRest n (.omsRefined r1 none none r2) r4
    | _ => none
  | n + 1, r1, .word "interpreted" :: r => do
    let (t, m, r') ← (match r with
      | .word "via" :: r' => pRefMapOMS n r'
      | _ => some (none, none, r) : Option (Option LangTrans × Option (List GSymMapItem) × List Tok))
    match r' with
    | .word "by" :: r3 => do
      let (r2, r4) ← pRefPrimary n r3
      pRefRest n (.interpreted r1 t m r2) r4
    | _ => none
  | _ + 1, r1, ts => some (r1, ts)
end

/-- `'end'`. -/
def pEnd {α : Type} (x : α) : List Tok → Option (α × List Tok)
  | .word "end" :: r => some (x, r)
  | _ => none

/-- 9.6.2 mapping definitions. -/
def pMappingDef (n : Nat) : List Tok → Option (MappingDefinition × List Tok)
  | .word "entailment" :: r => do
    let (nm, r) ← pIRI r
    match r with
    | .word "=" :: r =>
      if looksLikeNetwork n r then do
        let (a, r) ← pNetwork n r
        match r with
        | .word "entails" :: r => do
          let (b, r) ← pNetwork n r
          pEnd (.entailment nm (.networkNetwork a b)) r
        | _ => none
      else
        match r with
        | .word w :: .word "in" :: r' => do
          let (i, _) ← pIRI [.word w]
          let (net, r'') ← pNetwork n r'
          match r'' with
          | .word "entails" :: r3 => do
            let (c, r4) ← pGroupOMS n r3
            pEnd (.entailment nm (.networkOms i net c)) r4
          | _ => none
        | _ => do
          let (p, r) ← pGroupOMS n r
          match r with
          | .word "entails" :: r => do
            let (c, r) ← pGroupOMS n r
            pEnd (.entailment nm (.omsOms p c)) r
          | _ => none
    | _ => none
  | .word "equivalence" :: r => do
    let (nm, r) ← pIRI r
    match r with
    | .word ":" :: r =>
      if looksLikeNetwork n r then do
        let (a, r) ← pNetwork n r
        match r with
        | .word "<->" :: r => do
          let (b, r) ← pNetwork n r
          match r with
          | .word "=" :: r => do let (m, r) ← pNetwork n r; pEnd (.equivalence nm (.network a b (some m))) r
          | _ => pEnd (.equivalence nm (.network a b none)) r
        | _ => none
      else do
        let (a, r) ← pGroupOMS n r
        match r with
        | .word "<->" :: r => do
          let (b, r) ← pGroupOMS n r
          match r with
          | .word "=" :: r => do let (m, r) ← pOMS n r; pEnd (.equivalence nm (.oms a b (some m))) r
          | _ => pEnd (.equivalence nm (.oms a b none)) r
        | _ => none
    | _ => none
  | .word "cons-ext" :: r => do
    let (nm, r) ← pIRI r
    let (cs, r) := pCons r
    match r with
    | .word ":" :: r => do
      let (m, r) ← pGroupOMS n r
      match r with
      | .word "of" :: r => do
        let (w, r) ← pGroupOMS n r
        match r with
        | .word "for" :: r => do
          let (is, r) ← pSymList n r
          pure (.consExt ⟨nm, cs, m, w, is⟩, r)
        | _ => none
      | _ => none
    | _ => none
  | .word "alignment" :: r => do
    let (nm, r) ← pIRI r
    let (card, r) := match r with
      | .word a :: .word b :: r' => match cardOf a, cardOf b with
        | some x, some y => (some (x, y), r')
        | _, _ => (none, r)
      | _ => (none, r)
    match r with
    | .word ":" :: r => do
      let (s, r) ← pGroupOMS n r
      match r with
      | .word "to" :: r => do
        let (t, r) ← pGroupOMS n r
        let (cs, r) ← (match r with
          | .word "=" :: r' => pCorrs n r'
          | _ => some ([], r) : Option (List Correspondence × List Tok))
        let (sm, r) ← (match r with
          | .word "assuming" :: .word w :: r' => (semOf w).map fun x => (some x, r')
          | _ => some (none, r) : Option (Option AlignmentSemantics × List Tok))
        pEnd (.alignment ⟨nm, card, s, t, cs, sm⟩) r
      | _ => none
    | _ => none
  | .word kw :: r => do
    let k ← interpKwOf kw
    let (nm, r) ← pIRI r
    match r with
    | .word "=" :: r => do
      let (x, r) ← pRefinement n r
      pEnd (.refinement k nm x) r
    | _ =>
      let (cs, r) := pCons r
      match r with
      | .word ":" :: r => do
        let (s, r) ← pGroupOMS n r
        match r with
        | .word "to" :: r => do
          let (t, r) ← pGroupOMS n r
          match r with
          | .word "=" :: r => do
            let (trans, r) := pLangTransSeq "translation" n r
            let (sm, r) ← (match r with
              | .word "end" :: _ => some (none, r)
              | _ => (pSymMap n r).map fun (m, r') => (some m, r') :
                Option (Option (List GSymMapItem) × List Tok))
            pEnd (.interpretation ⟨k, nm, cs, s, t, trans, sm⟩) r
          | _ => pEnd (.interpretation ⟨k, nm, cs, s, t, [], none⟩) r
        | _ => none
      | _ => none
  | _ => none

/-- 9.4.2 `NetworkDefinition ::= 'network' NetworkName '=' [ConservativityStrength] Network`. -/
def pNetworkDef (n : Nat) : List Tok → Option (NetworkDefinition × List Tok)
  | .word "network" :: r => do
    let (nm, r) ← pIRI r
    match r with
    | .word "=" :: r => do
      let (cs, r) := pCons r
      let (net, r) ← pNetwork n r
      pure (⟨nm, cs, net⟩, r)
    | _ => none
  | _ => none

/-- 9.3.2.1 `PrefixBinding ::= BoundPrefix IRIBoundToPrefix [Separators]`,
    `Separators ::= 'separators' SeparatorString SeparatorString`. -/
def pBindingsFull : Nat → List Tok → Option (List PrefixBinding × List Tok)
  | 0, _ => none
  | _ + 1, .prefixClose :: r => some ([], r)
  | n + 1, .word p :: .iri i :: r => do
    let pfx := if p == ":" then none else some (String.ofList p.toList.dropLast)
    let (sep, r) := match r with
      | .word "separators" :: .word a :: .word b :: r' => (some (Separators.mk a b), r')
      | _ => (none, r)
    let (bs, r') ← pBindingsFull n r
    pure (⟨pfx, i, sep⟩ :: bs, r')
  | _, _ => none

/-- 9.3.2.1 library items: imports, qualifications, and every kind of definition. -/
def pItemsFull : Nat → List Tok → Option (List LibraryItem)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, .word "import" :: r => do
    let (i, r') ← pIRI r
    let is ← pItemsFull n r'
    pure (.import_ i :: is)
  | n + 1, .word w :: r =>
    if w == "logic" || w == "language" || w == "serialization" then do
      let (i, r') ← pIRI r
      let q := if w == "logic" then Qualification.logic i
        else if w == "language" then .language i else .serialization i
      let is ← pItemsFull n r'
      pure (.qualification q :: is)
    else if w == "network" then do
      let (d, r') ← pNetworkDef n (.word w :: r)
      let is ← pItemsFull n r'
      pure (.definition (.network d) :: is)
    else match omsKeywordOf w with
      | some _ => do
        let (d, r') ← pOMSDef n (.word w :: r)
        let is ← pItemsFull n r'
        pure (.definition (.oms d) :: is)
      | none => do
        let (d, r') ← pMappingDef n (.word w :: r)
        let is ← pItemsFull n r'
        pure (.definition (.mapping d) :: is)
  | _, _ => none

/-- 9.3.2.1 `DOLLibrary ::= [PrefixMap] 'library' LibraryName Qualification LibraryItem*`. -/
def parseLibraryFull (s : String) : Option DOLLibrary := do
  let ts ← tokenizeStr s
  let fuel := 4 * ts.length + 8
  let (pm, r) ← (match ts with
    | .prefixOpen :: r => do let (bs, r') ← pBindingsFull fuel r; pure (some bs, r')
    | _ => pure (none, ts) : Option (Option PrefixMap × List Tok))
  match r with
  | .word "library" :: r1 => do
    let (name, r2) ← pIRI r1
    let items ← pItemsFull fuel r2
    match items with
    | .qualification q :: rest => pure ⟨pm, name, q, rest⟩
    | _ => none
  | _ => none

/-- Parse a single mapping definition (all input consumed). -/
def parseMappingDef (s : String) : Option MappingDefinition := do
  let ts ← tokenizeStr s
  let (d, r) ← pMappingDef (4 * ts.length + 8) ts
  if r.isEmpty then pure d else none

/-! ## 2.5, 2.6 over the whole grammar -/

/-- 2.5 "A document conforms with DOL if it contains a DOL text that is well-formed according to
    the grammar": the text is a DOL library by the grammar of clause 9 (the parser above; an
    unbraced basic OMS is delimited as in Observation 21), the abstract syntax restrictions of
    9.5.1 and 9.6.1 hold, and the logic of each OMS is explicit. -/
def DOLLibrary.wfDefs (l : DOLLibrary) : Bool :=
  l.items.all fun
    | .definition (.oms d) => d.wf
    | .definition (.mapping (.interpretation d)) => d.wf
    | _ => true

def DocumentConformsText (s : String) : Bool :=
  match parseLibraryFull s with
  | some l => l.wfDefs && (Document.library l).logicExplicit
  | none => false

/-- 2.6 "In the following, 'DOL abstract syntax' means an XMI document that conforms to the DOL
    metamodel": the XMI mapping (OMG XMI, MOF) is the argument `X`. -/
structure XMIMapping where
  XMI : Type
  toXMI : DOLLibrary → XMI

/-- 2.6 "A parser is DOL-conformant if it can parse the DOL textual syntax and produce the
    corresponding DOL abstract syntax": for every text of the grammar it returns the XMI of the
    library the text denotes. -/
def ConformantParser (X : XMIMapping) (parse : String → Option X.XMI) : Prop :=
  ∀ s l, parseLibraryFull s = some l → parse s = some (X.toXMI l)

/-- 2.6 "A printer is DOL-conformant if it can read DOL abstract syntax and produce DOL textual
    syntax": the text it produces denotes the library it was given. -/
def ConformantPrinter (X : XMIMapping) (print : X.XMI → String) : Prop :=
  ∀ l, ((parseLibraryFull (print (X.toXMI l))).map X.toXMI) = some (X.toXMI l)

/-- With the abstract syntax itself as "XMI", `parseLibraryFull` is a conformant parser. -/
def idXMI : XMIMapping := ⟨DOLLibrary, id⟩

theorem parseLibraryFull_conformant : ConformantParser idXMI parseLibraryFull :=
  fun _ _ h => h

/-! ## Checks -/

/-- Annex M.7 style alignment with cardinalities, standard relations, a confidence, a reference
    relation, a block and an identifier. -/
def alignEx : MappingDefinition :=
  .alignment ⟨.curie none "Al", some (.one, .star), .extending (.closable (.ref (.curie none "O1") none)),
    .extending (.closable (.ref (.curie none "O2") none)),
    [.single (.curie none "Person") (some (.std .equivalent)) none (.curie none "Human") none,
     .single (.curie none "Woman") (some (.std .isSubsumed)) (some ⟨75, 2⟩) (.curie none "Human")
       (some (.curie none "c2")),
     .single (.curie none "a") (some (.ref (.curie (some "ex") "rel"))) none (.curie none "b") none,
     .block (some (.std .subsumes)) none [.single (.curie none "x") none none (.curie none "y") none],
     .default_],
    some .globalDomain⟩

theorem alignEx_print : alignEx.print =
    "alignment Al 1 * : O1 to O2 = Person = Human, Woman < 0.75 Human %(c2)%, a ex:rel b, relation > { x y }, * assuming GlobalDomain end" := by
  decide +kernel

theorem alignEx_roundtrip :
    (parseMappingDef alignEx.print).map MappingDefinition.print = some alignEx.print := by
  decide +kernel

def interpEx : MappingDefinition :=
  .interpretation ⟨.view, .curie none "V", some .consequenceConservative,
    .extending (.closable (.ref (.curie none "A") none)),
    .extending (.closable (.ref (.curie none "B") none)),
    [.named (.curie none "T")], some [.map (.curie none "p") (.curie none "q"), .sym (.curie none "r")]⟩

theorem interpEx_roundtrip :
    (parseMappingDef interpEx.print).map MappingDefinition.print = some interpEx.print := by
  decide +kernel

def refEx : MappingDefinition :=
  .refinement .refinement (.curie none "R")
    (.omsRefined (.oms (.extending (.closable (.ref (.curie none "A") none)))) none
      (some [.map (.curie none "p") (.curie none "q")])
      (.oms (.extending (.closable (.ref (.curie none "B") none)))))

theorem refEx_roundtrip :
    (parseMappingDef refEx.print).map MappingDefinition.print = some refEx.print := by
  decide +kernel

def entEx : MappingDefinition :=
  .entailment (.curie none "E")
    (.networkOms (.curie none "n1") ⟨[⟨none, .curie none "n1"⟩, ⟨some "x", .curie none "n2"⟩],
      [.path (.curie none "n1") (.curie none "n2")]⟩
      (.extending (.closable (.ref (.curie none "C") none))))

theorem entEx_roundtrip :
    (parseMappingDef entEx.print).map MappingDefinition.print = some entEx.print := by
  decide +kernel

def equivEx : MappingDefinition :=
  .equivalence (.curie none "Q")
    (.network ⟨[⟨none, .curie none "a"⟩, ⟨none, .curie none "b"⟩], []⟩
      ⟨[⟨none, .curie none "c"⟩, ⟨none, .curie none "d"⟩], []⟩ none)

theorem equivEx_roundtrip :
    (parseMappingDef equivEx.print).map MappingDefinition.print = some equivEx.print := by
  decide +kernel

def consExtEx : MappingDefinition :=
  .consExt ⟨.curie none "CE", some .modelConservative,
    .extending (.closable (.ref (.curie none "M") none)),
    .extending (.closable (.ref (.curie none "W") none)), [.curie none "p", .curie none "q"]⟩

theorem consExtEx_roundtrip :
    (parseMappingDef consExtEx.print).map MappingDefinition.print = some consExtEx.print := by
  decide +kernel

/-- Observation 32: `p, q to B` after `via` is read completely both as an `OMSRefinementMap`
    (the symbol map `p, q`) and as a `NetworkRefinementMap` (the refinements `p` and `q`). -/
theorem refmap_two_readings :
    ((tokenizeStr "p, q to B").bind fun ts => (pRefMapOMS 20 ts).map fun (t, m, r) =>
        (t.isNone, m.map List.length, r.length)) = some (true, some 2, 2) ∧
    ((tokenizeStr "p, q to B").bind fun ts => (pRefList 20 ts).map fun (xs, r) =>
        (xs.length, r.length)) = some (2, 2) := by
  decide +kernel

/-- A library with a separator declaration, a network definition with a path exclusion, and a
    mapping definition. -/
def libEx : String :=
  "%prefix( ex: <http://example.org/> separators // / )%\nlibrary ex:L\nlogic ex:PL\n" ++
  "oms A = { props p } end\nnetwork N = %ccons A, x : B excluding A -> B\n" ++
  "entailment E = A entails B end"

theorem libEx_parses :
    ((parseLibraryFull libEx).map fun l =>
      (l.prefixMap.map fun pm => pm.map (·.separators), l.items.length)) =
      some (some [some ⟨"//", "/"⟩], 3) ∧
    DocumentConformsText libEx = true := by
  decide +kernel

theorem libEx_network :
    ((parseLibraryFull libEx).bind fun l => match l.items with
      | [_, .definition (.network d), _] => some d
      | _ => none) =
      some ⟨.curie none "N", some .consequenceConservative,
        ⟨[⟨none, .curie none "A"⟩, ⟨some "x", .curie none "B"⟩],
         [.path (.curie none "A") (.curie none "B")]⟩⟩ := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Dol
