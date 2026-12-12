import Owl2Verify.SemWeb.Full.N3.Syntax
import Owl2Verify.SemWeb.Full.N3.Abstract

/-!
# Notation3: from concrete syntax to the abstract syntax

The Language report describes what each construct stands for (sections "Language", "IRI
resolution", "Resource path resolution", "Syntax shorthands"); the Semantics report fixes the
target (abstract graphs `(U, E, F)`) and states the quantification rules in "Motivation":
"When blank nodes are used in triples, they implicitly stand for existentially quantified
variables ... universals ... implicitly stand for universally quantified variables.  Implicit
universal quantification is always global ... Implicit existential quantification is always
local".  It announces "the mapping from explicit N3 Syntax to abstract syntax in an extra
document", which does not exist; `toAbstract` below is built from the stated rules and checked
against the six translation examples of the Semantics report.

Modelling notes:
* Blank node labels `_:l` become the variable `"_:l"`, quick variables `?v` the variable `"?v"`,
  blank nodes made by `[]`, property lists and paths the variables `"_:#n"` (`#` cannot occur
  in a label, so these never clash).
* IRI resolution (RFC 3986 section 5.2 with RFC 3987 section 6.5) and the initial base IRI are
  parameters (`MapParams`); `simpleResolve` is a naive stand-in for the examples only.
* Prefix and base directives inside formulas act from their position to the end of the document
  (the reports do not say whether they are local to the formula; Observation 6).
-/

namespace Owl2Verify.SemWeb.Full.N3

/-- What the Language report delegates: relative IRI resolution ("using the algorithm in
[RFC3986] Section 5.2 ... as supplemented by Section 6.5 of [RFC3987]") and the base IRI before
any `@base` ("Base URI Embedded in Content", RFC 3986 section 5.1.1 and following). -/
structure MapParams where
  resolve : Text → Text → Text
  initialBase : Text

/-- Errors of the mapping. -/
inductive MapErr where
  | undefinedPrefix (p : Text)
  | syntax (e : SynErr)
  deriving Repr

/-- Mapping state: prefix map, in-scope base IRI, blank node counter, universals seen so far
(global scope), existentials of the formula being built (local scope). -/
structure MState where
  prefixes : List (Text × Text)
  base : Text
  counter : Nat
  univ : List Var
  curE : List Var

abbrev MM := StateT MState (Except MapErr)

def freshVar (n : Nat) : Var := "_:#" ++ toString n

def fresh : MM Term := fun st =>
  .ok (.var (freshVar st.counter), { st with counter := st.counter + 1, curE := st.curE ++ [freshVar st.counter] })

def addE (v : Var) : MM Unit := fun st =>
  .ok ((), { st with curE := if st.curE.contains v then st.curE else st.curE ++ [v] })

def addU (v : Var) : MM Unit := fun st =>
  .ok ((), { st with univ := if st.univ.contains v then st.univ else st.univ ++ [v] })

/-- "A prefixed name is turned into an absolute IRI by concatenating the namespace IRI with the
local name"; "A relative IRI reference is resolved ... with the base IRI". -/
def evalIri (P : MapParams) : IriTok → MM String
  | .ref raw => fun st => .ok ((P.resolve st.base (unescapeIri raw)).str, st)
  | .pname p l => fun st =>
      match st.prefixes.lookup p with
      | some ns => .ok ((ns ++ unescapeLocal l).str, st)
      | none => .error (.undefinedPrefix p)

def i18nNS : String := "https://www.w3.org/ns/i18n#"

/-- Literals ("Literals"): numbers are `xsd:integer`, `xsd:decimal`, `xsd:double`, booleans
`xsd:boolean`; "If no datatype IRI or language tag is given, the datatype xsd:string will be
assumed. In case a language tag is given or a i18n "datatype" is used, the datatype
rdf:langString is inferred."  For an i18n datatype the local name (language and direction, as
in `ar-EG_rtl`) is kept as the tag (simplified). -/
def evalLit (P : MapParams) : LitTok → MM Literal
  | .rdf _ raw .none => pure ⟨(unescapeString raw).str, xsdString, none⟩
  | .rdf _ raw (.lang t) => pure ⟨(unescapeString raw).str, rdfLangString, some t.str⟩
  | .rdf _ raw (.dt i) => do
      let d ← evalIri P i
      if d.startsWith i18nNS then
        pure ⟨(unescapeString raw).str, rdfLangString, some (d.drop i18nNS.length).toString⟩
      else pure ⟨(unescapeString raw).str, d, none⟩
  | .integer l => pure ⟨l.str, xsdInteger, none⟩
  | .decimal l => pure ⟨l.str, xsdDecimal, none⟩
  | .double l => pure ⟨l.str, xsdDouble, none⟩
  | .boolean b => pure ⟨if b then "true" else "false", xsdBoolean, none⟩

/-! ## Resource path resolution -/

/-- One step of the Left to Right algorithm: "Increment n, set B[n] to a novel blank node ... If
dir[n] is "!", emit a new N3 triple (B[n-1] pred[n] B[n]). Otherwise, if dir[n] is "^", emit a
new N3 triple (B[n] pred[n] B[n-1])." -/
def lrStep (acc : Term × List Triple × Nat) (st : Bool × Term) : Term × List Triple × Nat :=
  let B : Term := .var (freshVar acc.2.2)
  (B, acc.2.1 ++ [if st.1 then (acc.1, st.2, B) else (B, st.2, acc.1)], acc.2.2 + 1)

/-- "Left to Right Algorithm": iterate over the directional indicators from the first; returns
the expression value, the emitted triples and the next counter value. -/
def pathLR (start : Term) (steps : List (Bool × Term)) (n : Nat) : Term × List Triple × Nat :=
  steps.foldl lrStep (start, [], n)

/-- "Right to Left Algorithm" on the steps in reverse order: "1. If p matches the pathItem
production ... return p. 2. Otherwise, separate p into p[n-1] and pred[n] on the last occurrence
of the directional indicator dir[n]. 3. Create obj[n] by invoking this algorithm recursively
using p[n-1]. 4. Create a novel blank node B[n]. 5. If dir[n] is "!", emit (obj[n] pred[n]
B[n]). 6. Otherwise ... emit (B[n] pred[n] obj[n]). 7. Return B[n]." -/
def rlRev (start : Term) : List (Bool × Term) → Nat → Term × List Triple × Nat
  | [], n => (start, [], n)
  | st :: rest, n => lrStep (rlRev start rest n) st

def pathRL (start : Term) (steps : List (Bool × Term)) (n : Nat) : Term × List Triple × Nat :=
  rlRev start steps.reverse n

theorem rlRev_eq_foldl (start : Term) (n : Nat) :
    ∀ l : List (Bool × Term), rlRev start l n = l.reverse.foldl lrStep (start, [], n)
  | [] => rfl
  | st :: rest => by
      simp only [rlRev, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [rlRev_eq_foldl start n rest]

/-- "This section describes two logically equivalent algorithms": with the same supply of novel
blank nodes, both algorithms give the same expression value and emit the same triples in the
same order. -/
theorem pathRL_eq_pathLR (start : Term) (steps : List (Bool × Term)) (n : Nat) :
    pathRL start steps n = pathLR start steps n := by
  simp [pathRL, pathLR, rlRev_eq_foldl]

/-- The walkthroughs: `:john!:father` emits `(:john :father B)`; `:john^:father!:mother` emits
`(B1 :father :john)` and `(B1 :mother B2)` and returns `B2`. -/
theorem path_walkthroughs :
    pathRL (ex "john") [(true, ex "father")] 0 =
      (.var (freshVar 0), [(ex "john", ex "father", .var (freshVar 0))], 1) ∧
    pathRL (ex "john") [(false, ex "father"), (true, ex "mother")] 0 =
      (.var (freshVar 1), [(.var (freshVar 0), ex "father", ex "john"),
                           (.var (freshVar 0), ex "mother", .var (freshVar 1))], 2) := by
  decide +kernel

def withPath (start : Term) (steps : List (Bool × Term)) : MM (Term × List Triple) := fun st =>
  let r := pathLR start steps st.counter
  let newE := (List.range steps.length).map fun k => freshVar (st.counter + k)
  let st' : MState := { st with counter := r.2.2, curE := st.curE ++ newE }
  .ok ((r.1, r.2.1), st')

/-! ## The mapping -/

/-- Triples for one `verb objectList` element, given the subject (section "Syntax shorthands":
`a` = `rdf:type`, `=` = `owl:sameAs`, `=>` = `log:implies`, `<=` = `log:impliedBy`; `has e` is
`e`; `is e of` and `<- e` invert subject and object). -/
def verbTriple (s o : Term) : (Term × Bool) → Triple
  | (p, false) => (s, p, o)
  | (p, true) => (o, p, s)

mutual
def evalItem (P : MapParams) : PathItem → MM (Term × List Triple)
  | .iri i => do let s ← evalIri P i; pure (.iri s, [])
  | .blank (.label l) => do let v := "_:" ++ l.str; addE v; pure (.var v, [])
  | .blank .anon => do let b ← fresh; pure (b, [])
  | .qvar n => do let v := "?" ++ n.str; addU v; pure (.var v, [])
  | .coll xs => do let (ts, tr) ← evalColl P xs; pure (.list ts, tr)
  | .bnpl pol => do
      let b ← fresh
      let tr ← evalPOL P b pol
      pure (b, tr)
  | .ipl i pol => do
      let s ← evalIri P i
      let tr ← evalPOL P (.iri s) pol
      pure (.iri s, tr)
  | .lit l => do let x ← evalLit P l; pure (.lit x, [])
  | .formula c => do
      let st ← get
      set { st with curE := [] }
      let F ← evalStmts P c
      let st' ← get
      set { st' with curE := st.curE }
      pure (.graph [] st'.curE F, [])
def evalPath (P : MapParams) : Path → MM (Term × List Triple)
  | .mk h steps => do
      let (t, tr) ← evalItem P h
      let (ps, tr') ← evalSteps P steps
      let (r, tr'') ← withPath t ps
      pure (r, tr ++ tr' ++ tr'')
def evalSteps (P : MapParams) : List PathStep → MM (List (Bool × Term) × List Triple)
  | [] => pure ([], [])
  | .mk d i :: rest => do
      let (t, tr) ← evalItem P i
      let (ps, tr') ← evalSteps P rest
      pure ((d, t) :: ps, tr ++ tr')
def evalColl (P : MapParams) : List Path → MM (List Term × List Triple)
  | [] => pure ([], [])
  | x :: xs => do
      let (t, tr) ← evalPath P x
      let (ts, tr') ← evalColl P xs
      pure (t :: ts, tr ++ tr')
def evalVerb (P : MapParams) : Verb → MM ((Term × Bool) × List Triple)
  | .pred e => do let (t, tr) ← evalPath P e; pure ((t, false), tr)
  | .inv e => do let (t, tr) ← evalPath P e; pure ((t, true), tr)
  | .a => pure ((rdfType, false), [])
  | .has e => do let (t, tr) ← evalPath P e; pure ((t, false), tr)
  | .isOf e => do let (t, tr) ← evalPath P e; pure ((t, true), tr)
  | .eq => pure ((owlSameAs, false), [])
  | .impliedBy => pure ((logImpliedBy, false), [])
  | .implies => pure ((logImplies, false), [])
def evalObjs (P : MapParams) (s : Term) (v : Term × Bool) : List Path → MM (List Triple)
  | [] => pure []
  | o :: os => do
      let (t, tr) ← evalPath P o
      let rest ← evalObjs P s v os
      pure (tr ++ [verbTriple s t v] ++ rest)
def evalPOL (P : MapParams) (s : Term) : List POItem → MM (List Triple)
  | [] => pure []
  | .mk v os :: rest => do
      let (vt, tr) ← evalVerb P v
      let tr' ← evalObjs P s vt os
      let tr'' ← evalPOL P s rest
      pure (tr ++ tr' ++ tr'')
def evalStmts (P : MapParams) : List Stmt → MM (List Triple)
  | [] => pure []
  | .prefixID _ p raw :: rest => do
      modify fun st => { st with prefixes := (p, P.resolve st.base (unescapeIri raw)) :: st.prefixes }
      evalStmts P rest
  | .base _ raw :: rest => do
      modify fun st => { st with base := P.resolve st.base (unescapeIri raw) }
      evalStmts P rest
  | .triples s pol :: rest => do
      let (t, tr) ← evalPath P s
      let tr' ← evalPOL P t pol
      let tr'' ← evalStmts P rest
      pure (tr ++ tr' ++ tr'')
end

/-- The abstract graph of a document: universals (global, from all `?v`), existentials of the
top level (blank nodes occurring directly in it), triples. -/
def docToGraph (P : MapParams) (d : N3Doc) : Except MapErr Graph :=
  match (evalStmts P d).run ⟨[], P.initialBase, 0, [], []⟩ with
  | .ok (F, st) => .ok ⟨st.univ, st.curE, F⟩
  | .error e => .error e

/-- Text to abstract graph. -/
def toAbstract (P : MapParams) (doc : Text) : Except MapErr Graph :=
  match parseSyntax doc with
  | .ok d => docToGraph P d
  | .error e => .error (.syntax e)

/-! ## Parameters for the examples -/

def schemeRest : Text → Bool
  | [] => false
  | c :: r =>
      if c = 0x3A then true
      else if (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨
          c = 0x2B ∨ c = 0x2D ∨ c = 0x2E then schemeRest r
      else false

def hasScheme : Text → Bool
  | [] => false
  | c :: r => if (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) then schemeRest r else false

/-- Naive stand-in for RFC 3986 section 5.2 (copied from the Turtle translation): absolute
references are kept, `#frag` replaces the fragment, anything else is appended to the base up to
its last `/`.  For the examples only. -/
def simpleResolve (base ref : Text) : Text :=
  if hasScheme ref then ref
  else match ref with
    | [] => base
    | 0x23 :: _ => base.takeWhile (fun c => c ≠ 0x23) ++ ref
    | _ => (base.reverse.dropWhile (fun c => c ≠ 0x2F)).reverse ++ ref

def testParams : MapParams := ⟨simpleResolve, []⟩

/-! ## Comparing graphs up to renaming of existential variables -/

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

def renameVar (f : List (Var × Var)) : Term → Term
  | .var v => .var ((f.lookup v).getD v)
  | t => t

def renameTriple (f : List (Var × Var)) (t : Triple) : Triple :=
  (renameVar f t.1, renameVar f t.2.1, renameVar f t.2.2)

def sameSetB {α : Type} [DecidableEq α] (a b : List α) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

/-- Two graphs without nested graph terms or lists, with the same universals, are equal up to a
bijective renaming of their existential variables (brute force; for the small examples). -/
def isoFlatB (G1 G2 : Graph) : Bool :=
  sameSetB G1.U G2.U && decide (G1.E.length = G2.E.length) &&
    (perms G2.E).any fun p => sameSetB (G1.F.map (renameTriple (G1.E.zip p))) G2.F

/-! ## Checks: the Semantics report's translation examples (concrete → abstract) -/

def pfx : String := "@prefix : <http://example.org/> . "

/-- `toAbstract` with the example prefix, as an `Option`. -/
def absOf (s : String) : Option Graph := (toAbstract testParams (cps (pfx ++ s))).toOption

/-- Example 1: `:socrates :knows _:x.` becomes `({},{x},{(:socrates, :knows, x)})`. -/
theorem translation_ex1 : absOf ":socrates :knows _:x." =
    some ⟨[], ["_:x"], [(ex "socrates", ex "knows", .var "_:x")]⟩ := by decide +kernel

/-- Example 2: `{?x a :Human} => {?x a :Mortal}.` -/
theorem translation_ex2 : absOf "{?x a :Human} => {?x a :Mortal}." =
    some ⟨["?x"], [], [(.graph [] [] [(.var "?x", rdfType, ex "Human")], logImplies,
                        .graph [] [] [(.var "?x", rdfType, ex "Mortal")])]⟩ := by decide +kernel

/-- Example 3: `:socrates :says {_:x a :Mortal}.` (the blank node is quantified in the graph
term, "the latest consensus of the community group"). -/
theorem translation_ex3 : absOf ":socrates :says {_:x a :Mortal}." =
    some ⟨[], [], [(ex "socrates", ex "says", .graph [] ["_:x"] [(.var "_:x", rdfType, ex "Mortal")])]⟩ := by
  decide +kernel

/-- Example 4. -/
theorem translation_ex4 : absOf ":socrates :says {_:x a :Mortal}. _:y :knows :socrates." =
    some ⟨[], ["_:y"], [(ex "socrates", ex "says", .graph [] ["_:x"] [(.var "_:x", rdfType, ex "Mortal")]),
                        (.var "_:y", ex "knows", ex "socrates")]⟩ := by decide +kernel

/-- Example 5: `{?x a :Human} => {?x :hasMother _:y}.` -/
theorem translation_ex5 : absOf "{?x a :Human} => {?x :hasMother _:y}." =
    some ⟨["?x"], [], [(.graph [] [] [(.var "?x", rdfType, ex "Human")], logImplies,
                        .graph [] ["_:y"] [(.var "?x", ex "hasMother", .var "_:y")])]⟩ := by decide +kernel

/-- Example 6: `_:y :says {?x a :Mortal}.` becomes `({x},{y},{(y, :says, <{},{},{(x, rdf:type,
:Mortal)}>)})`. -/
theorem translation_ex6 : absOf "_:y :says {?x a :Mortal}." =
    some ⟨["?x"], ["_:y"], [(.var "_:y", ex "says", .graph [] [] [(.var "?x", rdfType, ex "Mortal")])]⟩ := by
  decide +kernel

/-- Isomorphism example `G1`: `_:x :knows :p. :p :says {_:x a :Genius}.` -/
theorem translation_isoG1 : absOf "_:x :knows :p. :p :says {_:x a :Genius}." =
    some ⟨[], ["_:x"], [(.var "_:x", ex "knows", ex "p"),
      (ex "p", ex "says", .graph [] ["_:x"] [(.var "_:x", rdfType, ex "Genius")])]⟩ := by decide +kernel

/-- Every translation is closed ("An abstract N3 graph which is constructed from a graph in the
direct N3 syntax cannot contain free variables"), on these examples. -/
theorem translations_closed :
    ([":socrates :knows _:x.", "{?x a :Human} => {?x a :Mortal}.", ":socrates :says {_:x a :Mortal}.",
      "{?x a :Human} => {?x :hasMother _:y}.", "_:y :says {?x a :Mortal}.",
      "{ ?x :p { ?y :q _:z } } => { ?y :r [ :s ?x ] } ."].map
      fun s => (absOf s).map Graph.closed) = [some true, some true, some true, some true, some true, some true] := by
  decide +kernel

/-! ## Checks: Language report examples -/

/-- Resource paths: `:joe!:hasMother!:hasOffice!:hasAddress :hasCity "Metropolis" .` is
equivalent to the four triples with blank nodes `_:m`, `_:o`, `_:a`. -/
theorem path_example_1 :
    (do let g1 ← absOf ":joe!:hasMother!:hasOffice!:hasAddress :hasCity \"Metropolis\" ."
        let g2 ← absOf ":joe :hasMother _:m . _:m :hasOffice _:o . _:o :hasAddress _:a . _:a :hasCity \"Metropolis\" ."
        pure (isoFlatB g1 g2)) = some true := by decide +kernel

/-- `:joe!:hasMother^:hasMother a :Person .` "could equally well be represented by" the three
triples with `_:m` and `_:d`. -/
theorem path_example_2 :
    (do let g1 ← absOf ":joe!:hasMother^:hasMother a :Person ."
        let g2 ← absOf ":joe :hasMother _:m. _:d :hasMother _:m. _:d a :Person."
        pure (isoFlatB g1 g2)) = some true := by decide +kernel

/-- A path in predicate position: `:joe :hasAddress!:hasCity "Metropolis" .` "Would lead to the
following expansion: :joe _:bn_1 "Metropolis" . :hasAddress :hasCity _:bn_1 ." -/
theorem path_predicate_position :
    (do let g1 ← absOf ":joe :hasAddress!:hasCity \"Metropolis\" ."
        let g2 ← absOf ":joe _:bn_1 \"Metropolis\" . :hasAddress :hasCity _:bn_1 ."
        pure (isoFlatB g1 g2)) = some true := by decide +kernel

/-- IRI property lists: the "Using IRI property lists" example gives the same triples as the
"Using basic statements" example. -/
theorem ipl_example :
    (do let g1 ← absOf ":spiderman :enemyOf :green-goblin ; :portrayedBy :tobey-maguire . :green-goblin :portrayedBy :willem-dafoe . :tobey-maguire a :Actor . :willem-dafoe a :Actor ."
        let g2 ← absOf ":spiderman :enemyOf [ id :green-goblin :portrayedBy [ id :willem-dafoe a :Actor ] ] ; :portrayedBy [ id :tobey-maguire a :Actor ] ."
        pure (isoFlatB g1 g2)) = some true := by decide +kernel

/-- Blank node property lists: the address example with identifiers and with `[ ... ]`. -/
theorem bnpl_example :
    (do let g1 ← absOf ":john :address _:a . _:a :street \"Evergreen Terrace\" . _:a :number 742 . _:a :town _:t . _:t :name \"Springfield\" ."
        let g2 ← absOf ":john :address [ :street \"Evergreen Terrace\" ; :number 742 ; :town [ :name \"Springfield\" ] ] ."
        pure (isoFlatB g1 g2)) = some true := by decide +kernel

/-- Literals: the Helium example (integer, decimal, double, boolean, string), a typed literal
and language tags. -/
theorem literal_examples :
    absOf "<http://en.wikipedia.org/wiki/Helium> :atomicNumber 2 ; :atomicMass 4.002602 ; :specificGravity 1.663E-4 ; :isNobleGas true ; :label \"Helium\" ." =
      some ⟨[], [], [(.iri "http://en.wikipedia.org/wiki/Helium", ex "atomicNumber", .lit ⟨"2", xsdInteger, none⟩),
        (.iri "http://en.wikipedia.org/wiki/Helium", ex "atomicMass", .lit ⟨"4.002602", xsdDecimal, none⟩),
        (.iri "http://en.wikipedia.org/wiki/Helium", ex "specificGravity", .lit ⟨"1.663E-4", xsdDouble, none⟩),
        (.iri "http://en.wikipedia.org/wiki/Helium", ex "isNobleGas", .lit ⟨"true", xsdBoolean, none⟩),
        (.iri "http://en.wikipedia.org/wiki/Helium", ex "label", .lit ⟨"Helium", xsdString, none⟩)]⟩ ∧
    absOf "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> . :spiderman :birthDate \"2001-08-10\"^^xsd:date ." =
      some ⟨[], [], [(ex "spiderman", ex "birthDate", .lit ⟨"2001-08-10", xsdNS ++ "date", none⟩)]⟩ ∧
    absOf ":spiderman :name \"Spiderman\"@en ." =
      some ⟨[], [], [(ex "spiderman", ex "name", .lit ⟨"Spiderman", rdfLangString, some "en"⟩)]⟩ := by
  decide +kernel

/-- The three string delimiters of the "Bitten" example give the same lexical forms as the
escaped one. -/
theorem string_delimiters :
    absOf ":s :p '\"Bitten\" by a radioactive spider.' , \"\\\"Bitten\\\" by a radioactive spider.\" ." =
      some ⟨[], [], [(ex "s", ex "p", .lit ⟨"\"Bitten\" by a radioactive spider.", xsdString, none⟩),
                    (ex "s", ex "p", .lit ⟨"\"Bitten\" by a radioactive spider.", xsdString, none⟩)]⟩ := by
  decide +kernel

/-- Collections are first-class terms and may occur in any position. -/
theorem collection_examples :
    absOf "(:Fred :Wilma :Dino) (:read :liked :approved) (:resolution1 :resolution2 :resolution3) ." =
      some ⟨[], [], [(.list [ex "Fred", ex "Wilma", ex "Dino"], .list [ex "read", ex "liked", ex "approved"],
                      .list [ex "resolution1", ex "resolution2", ex "resolution3"])]⟩ := by
  decide +kernel

/-- Graph terms: `:LoisLane :believes { :Superman :can :fly } .` -/
theorem graph_term_example :
    absOf ":LoisLane :believes { :Superman :can :fly } ." =
      some ⟨[], [], [(ex "LoisLane", ex "believes", .graph [] [] [(ex "Superman", ex "can", ex "fly")])]⟩ := by
  decide +kernel

/-- Base IRIs and relative references: `@base <http://example.org/> . <spiderman> <enemyOf>
<green-goblin> .` equals the prefixed-name version. -/
theorem base_example :
    absOf "@base <http://example.org/> . <spiderman> <enemyOf> <green-goblin> ." =
      absOf ":spiderman :enemyOf :green-goblin ." := by
  decide +kernel

/-- `PREFIX` and `BASE` are case-insensitive and take no trailing `.`. -/
theorem sparql_directives :
    absOf "PREFIX e: <http://example.org/> e:a e:b e:c ." = absOf ":a :b :c ." ∧
    absOf "prefix e: <http://example.org/> e:a e:b e:c ." = absOf ":a :b :c ." := by
  decide +kernel

/-- Inverted predicates: `?x <- :hasFather ?y` is the same as `?x is :hasFather of ?y`. -/
theorem inverse_example :
    absOf "?x <- :hasFather ?y ." = absOf "?x is :hasFather of ?y ." ∧
    absOf "?x <- :hasFather ?y ." = some ⟨["?x", "?y"], [], [(.var "?y", ex "hasFather", .var "?x")]⟩ := by
  decide +kernel

/-- An undefined prefix is an error. -/
theorem undefined_prefix : (toAbstract testParams (cps! "foo:a foo:b foo:c .")).toOption = none := by
  decide +kernel

end Owl2Verify.SemWeb.Full.N3
