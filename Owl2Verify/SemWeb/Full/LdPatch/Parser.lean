import Owl2Verify.SemWeb.Full.LdPatch.Lexical

/-!
# LD Patch: the parser (Section 6 grammar, Section 4.1 argument graphs, 4.3.8 parse errors)

A deterministic recursive-descent parser for the non-terminal productions [1]-[16], [18],
[4t], [6t]-[15t], [128s], [133s], [135s]-[137s] of Section 6, on top of the terminals of
`Lexical.lean`. It produces the abstract `Patch` of `Syntax.lean`, applying on the way:

* Turtle semantics to `triples` and `collection` (4.1 "Turtle semantics must be applied to
  parse them as a set of triples that we call an argument graph"): `;`, `,`, `[ ... ]`,
  collections with `rdf:first`/`rdf:rest`/`rdf:nil`, `a` for `rdf:type`;
* IRI resolution against the target IRI (4.1 "The base IRI used to resolve relative IRIs is
  the target IRI"), with the resolution function a parameter (`Env.resolve`, RFC 3986 5.2);
* prefixed-name expansion with the prologue's `@prefix` declarations;
* blank nodes: "The scope of blank node identifiers is the whole LD Patch document" (4.1): one
  table from labels to fresh blank nodes for the whole document; every `[]`, `[ ... ]` and
  collection cell is a new fresh blank node;
* the parse-time errors of 4.3.8, all answered with 400 Bad Request: syntax errors,
  "indexes in a slice expression ... in the wrong order", "a prefix name (PNAME_NS) is used
  without being previously declared", "a variable is used without being previously bound".

Data mode. The same parser, with `prologue graph?` as start symbol and blank node labels read
as blank nodes *of the graph* (`BNode.orig`), reads the document's Turtle example graphs
(target and output graphs of Section 2); this mode is test equipment, not part of LD Patch.

White space: only `WS` [161s] is skipped between terminals (no comments; Observations).
Fuel: every recursive call consumes one unit of fuel; the parser is started with fuel
`4 * (length + 1)`, which is more than the number of calls on any input it accepts (each call
either consumes input or is one of at most three nested calls before input is consumed); this
bound is a modelling note, not a proved fact. Running out of fuel is a parse error.
-/

namespace Owl2Verify.SemWeb.Full.LdPatch

/-- Parameters delegated to other specifications. -/
structure Env where
  /-- RFC 3986 Section 5.2 reference resolution: `resolve base ref`. -/
  resolve : Text → Text → Text

/-- Parse errors (all are 400 Bad Request by 4.3.8). -/
inductive PErr where
  /-- Not in the language of the grammar; `rest` is the length of the unread input. -/
  | bad (rest : Nat)
  /-- 4.3.8 "If a prefix name (PNAME_NS) is used without being previously declared". -/
  | undeclaredPrefix (p : Text)
  /-- 4.3.8 "If a variable is used without being previously bound". -/
  | unboundVar (v : Text)
  /-- 4.3.8 "If the indexes in a slice expression are in the wrong order". -/
  | sliceOrder (imin imax : Int)
  /-- Fuel exhausted (see the module comment). -/
  | fuel
  deriving DecidableEq, Repr

/-- Parser state. -/
structure PSt where
  rest : Text
  base : Text
  prefixes : List (Text × Text) := []
  labels : List (Text × Nat) := []
  next : Nat := 0
  bound : List Text := []
  out : ArgGraph := []
  dataMode : Bool := false

abbrev P := StateT PSt (Except PErr)

section
variable (env : Env)

def fail {α : Type} : P α := do
  let st ← get
  throw (.bad st.rest.length)

/-- Skip white space. -/
def ws : P Unit := modify fun st => { st with rest := skipWS st.rest }

/-- Next code point after white space, without consuming it. -/
def peek : P (Option Nat) := do
  ws
  let st ← get
  return st.rest.head?

/-- Run a terminal recogniser after white space. -/
def lexP {α : Type} (f : Text → Option (α × Text)) : P (Option α) := do
  ws
  let st ← get
  match f st.rest with
  | some (v, r) => set { st with rest := r }; return some v
  | none => return none

/-- Consume a literal string after white space if present. -/
def tryKw (k : Text) : P Bool := do
  ws
  let st ← get
  match lexKw k st.rest with
  | some r => set { st with rest := r }; return true
  | none => return false

/-- Consume a literal string or fail. -/
def expectKw (k : Text) : P Unit := do
  if ← tryKw k then return () else fail

/-- A new blank node (`[]`, `[ ... ]`, collection cell). -/
def newBNode : P Term := do
  let st ← get
  set { st with next := st.next + 1 }
  return .bnode (if st.dataMode then .gen st.next else .fresh st.next)

/-- A labelled blank node `_:l`: the same node for every use in the document (4.1). -/
def labelBNode (l : Text) : P Term := do
  let st ← get
  if st.dataMode then return .bnode (.orig l) else
  match st.labels.lookup l with
  | some k => return .bnode (.fresh k)
  | none =>
      set { st with labels := (l, st.next) :: st.labels, next := st.next + 1 }
      return .bnode (.fresh st.next)

/-- Emit a triple of the argument graph. -/
def emit (t : ATriple) : P Unit := modify fun st => { st with out := st.out ++ [t] }

/-- [135s] `iri ::= IRIREF | PrefixedName`, resolved / expanded. -/
def pIriOpt : P (Option Text) := do
  match ← lexP lexIRIREF with
  | some r =>
      let st ← get
      return some (env.resolve st.base r)
  | none =>
      match ← lexP (fun cs => (lexPrefixedName cs).map fun (p, l, r) => ((p, l), r)) with
      | some (p, l) =>
          let st ← get
          match st.prefixes.lookup p with
          | some ns => return some (ns ++ l)
          | none => throw (.undeclaredPrefix p)
      | none => return none

def pIri : P Text := do
  match ← pIriOpt env with
  | some i => return i
  | none => fail

/-- [143s] `VAR1` used as a value: it must have been bound before (4.3.8). -/
def pVarUseOpt : P (Option PNode) := do
  match ← lexP lexVAR1 with
  | some v =>
      let st ← get
      if v ∈ st.bound then return some (.var v) else throw (.unboundVar v)
  | none => return none

/-- [128s] `RDFLiteral ::= String (LANGTAG | '^^' iri)?`; a datatype `xsd:string` is the simple
literal (RDF 1.1: simple literals are `xsd:string` literals). -/
def pRDFLiteralOpt : P (Option Term) := do
  match ← lexP lexString with
  | none => return none
  | some s =>
      match ← lexP lexLANGTAG with
      | some t => return some (.lit s (.lang t))
      | none =>
          if ← tryKw (txt "^^") then
            let d ← pIri env
            return some (.lit s (if d = xsdString then .none else .dt d))
          else return some (.lit s .none)

/-- [13t] `literal ::= RDFLiteral | NumericLiteral | BooleanLiteral`, [133s] `BooleanLiteral
::= 'true' | 'false'` (Turtle 7.2: `xsd:boolean`). -/
def pLiteralOpt : P (Option Term) := do
  match ← pRDFLiteralOpt env with
  | some l => return some l
  | none =>
      match ← lexP lexNumericLiteral with
      | some l => return some l
      | none =>
          if ← tryKw (txt "true") then return some (.lit (txt "true") (.dt xsdBoolean))
          else if ← tryKw (txt "false") then return some (.lit (txt "false") (.dt xsdBoolean))
          else return none

/-- [137s] `BlankNode ::= BLANK_NODE_LABEL | ANON` -/
def pBlankNodeOpt : P (Option Term) := do
  match ← lexP lexBLANK_NODE_LABEL with
  | some l => return some (← labelBNode l)
  | none =>
      match ← lexP (fun cs => (lexANON cs).map fun r => ((), r)) with
      | some () => return some (← newBNode)
      | none => return none

/-- [9t] `verb ::= predicate | 'a'`, [11t] `predicate ::= iri`. -/
def pVerbOpt : P (Option Term) := do
  match ← pIriOpt env with
  | some i => return some (.iri i)
  | none => if ← tryKw [cp 'a'] then return some rdfType else return none

/-- Emit the arcs of a collection with the given members; return its first node. -/
def mkCollection (elems : List PNode) : P (List Term) := do
  let cells ← elems.mapM fun _ => newBNode
  for t in collArcs cells elems do emit t
  return cells

mutual
/-- [12t*] `object ::= iri | BlankNode | collection | blankNodePropertyList | literal | VAR1`;
the triples of nested structures are emitted. -/
def pObjectOpt : Nat → P (Option PNode)
  | 0 => throw .fuel
  | n + 1 => do
      match ← pIriOpt env with
      | some i => return some (.term (.iri i))
      | none =>
      match ← pBlankNodeOpt with
      | some b => return some (.term b)
      | none =>
      match ← peek with
      | some 0x28 =>
          let els ← pCollection n
          let cells ← mkCollection els
          return some (.term (match cells with | c :: _ => c | [] => rdfNil))
      | some 0x5B => return some (.term (← pBNPL n))
      | _ =>
      match ← pLiteralOpt env with
      | some l => return some (.term l)
      | none => pVarUseOpt

/-- [15t] `collection ::= '(' object* ')'`: the members, in order. -/
def pCollection : Nat → P (List PNode)
  | 0 => throw .fuel
  | n + 1 => do
      expectKw [0x28]
      pObjects n

/-- `object* ')'`. -/
def pObjects : Nat → P (List PNode)
  | 0 => throw .fuel
  | n + 1 => do
      if ← tryKw [0x29] then return [] else
      match ← pObjectOpt n with
      | some o => return o :: (← pObjects n)
      | none => fail

/-- [14t] `blankNodePropertyList ::= '[' predicateObjectList ']'`: a new blank node, subject of
the enclosed triples. -/
def pBNPL : Nat → P Term
  | 0 => throw .fuel
  | n + 1 => do
      expectKw [0x5B]
      let b ← newBNode
      pPredObjList n (.term b)
      expectKw [0x5D]
      return b

/-- [7t] `predicateObjectList ::= verb objectList (';' (verb objectList)?)*` -/
def pPredObjList : Nat → PNode → P Unit
  | 0, _ => throw .fuel
  | n + 1, s => do
      match ← pVerbOpt env with
      | some v => pObjectList n s v; pPredObjRest n s
      | none => fail

/-- `(';' (verb objectList)?)*` -/
def pPredObjRest : Nat → PNode → P Unit
  | 0, _ => throw .fuel
  | n + 1, s => do
      if ← tryKw [cp ';'] then
        match ← pVerbOpt env with
        | some v => pObjectList n s v; pPredObjRest n s
        | none => pPredObjRest n s
      else return ()

/-- [8t] `objectList ::= object (',' object)*` -/
def pObjectList : Nat → PNode → Term → P Unit
  | 0, _, _ => throw .fuel
  | n + 1, s, v => do
      match ← pObjectOpt n with
      | some o =>
          emit ⟨s, v, o⟩
          if ← tryKw [cp ','] then pObjectList n s v else return ()
      | none => fail
end

/-- [10t*] `subject ::= iri | BlankNode | collection | VAR1` and [6t] `triples ::= subject
predicateObjectList | blankNodePropertyList predicateObjectList?` -/
def pTriples (n : Nat) : P Unit := do
  match ← pIriOpt env with
  | some i => pPredObjList env n (.term (.iri i))
  | none =>
  match ← pBlankNodeOpt with
  | some b => pPredObjList env n (.term b)
  | none =>
  match ← peek with
  | some 0x28 =>
      let els ← pCollection env n
      let cells ← mkCollection els
      pPredObjList env n (.term (match cells with | c :: _ => c | [] => rdfNil))
  | some 0x5B =>
      let b ← pBNPL env n
      match ← peek with
      | some 0x2E | some 0x7D | none => return ()
      | _ => pPredObjList env n (.term b)
  | _ =>
  match ← pVarUseOpt with
  | some v => pPredObjList env n v
  | none => fail

/-- `('.' triples)* '.'?` up to `}` or the end of the input. -/
def pGraphRest : Nat → P Unit
  | 0 => throw .fuel
  | n + 1 => do
      if ← tryKw [cp '.'] then
        match ← peek with
        | some 0x7D | none => return ()
        | _ => pTriples env n; pGraphRest n
      else return ()

/-- [18] `graph ::= triples ( '.' triples )* '.'?`: the argument graph. -/
def pGraph (n : Nat) : P ArgGraph := do
  modify fun st => { st with out := [] }
  pTriples env n
  pGraphRest env n
  let st ← get
  return st.out

/-- [4t] `prefixID ::= "@prefix" PNAME_NS IRIREF "."`; the IRI is resolved against the base. -/
def pPrefixIDOpt : P Bool := do
  if ← tryKw (txt "@prefix") then
    match ← lexP lexPNAME_NS with
    | some p =>
        match ← lexP lexIRIREF with
        | some r =>
            expectKw [cp '.']
            modify fun st => { st with prefixes := (p, env.resolve st.base r) :: st.prefixes }
            return true
        | none => fail
    | none => fail
  else return false

/-- [2] `prologue ::= prefixID*` -/
def pPrologue : Nat → P Unit
  | 0 => throw .fuel
  | n + 1 => do if ← pPrefixIDOpt env then pPrologue n else return ()

/-- [12] `value ::= iri | literal | VAR1` -/
def pValue : P PNode := do
  match ← pIriOpt env with
  | some i => return .term (.iri i)
  | none =>
  match ← pLiteralOpt env with
  | some l => return .term l
  | none =>
  match ← pVarUseOpt with
  | some v => return v
  | none => fail

/-- [14] `step ::= '^' iri | iri | INDEX` -/
def pStep : P Step := do
  if ← tryKw [cp '^'] then return .bwd (← pIri env) else
  match ← pIriOpt env with
  | some i => return .fwd i
  | none =>
  match ← lexP lexINDEX with
  | some k => return .at k
  | none => fail

mutual
/-- [13] `path ::= ( '/' step | constraint )*`: elements while the next code point is `/`,
`[` or `!`. -/
def pPath : Nat → P Path
  | 0 => throw .fuel
  | n + 1 => do
      match ← peek with
      | some 0x2F => expectKw [0x2F]; let s ← pStep env; return .cons (.step s) (← pPath n)
      | some 0x5B => let c ← pConstraint n; return .cons c (← pPath n)
      | some 0x21 => expectKw [0x21]; return .cons .unicity (← pPath n)
      | _ => return .nil
/-- [15] `constraint ::= '[' path ( '=' value )? ']' | '!'` (the `[` case). -/
def pConstraint : Nat → P PathElt
  | 0 => throw .fuel
  | n + 1 => do
      expectKw [0x5B]
      let p ← pPath n
      let eq ← if ← tryKw [cp '='] then pure (some (← pValue env)) else pure none
      expectKw [0x5D]
      return .filter p eq
end

/-- [16] `slice ::= INDEX? '..' INDEX?`, with the 400 check of 4.3.8 for "indexes in a slice
expression ... in the wrong order (e.g. 2868..42)". The order of two indexes of different
signs depends on the list length, so only two indexes of the same sign are compared here
(Observations); the rest is checked at execution (422). -/
def pSlice : P Slice := do
  let a ← lexP lexINDEX
  expectKw (txt "..")
  let b ← lexP lexINDEX
  match a, b with
  | some i, some j =>
      if decide ((0 ≤ i) = (0 ≤ j)) && decide (j < i) then throw (.sliceOrder i j) else pure ()
  | _, _ => pure ()
  return ⟨a, b⟩

/-- [11] `varOrIRI ::= iri | VAR1` -/
def pVarOrIRI : P PNode := do
  match ← pIriOpt env with
  | some i => return .term (.iri i)
  | none =>
  match ← pVarUseOpt with
  | some v => return v
  | none => fail

/-- `"{" graph "}" "."` -/
def pBraced (n : Nat) : P ArgGraph := do
  expectKw [cp '{']
  let g ← pGraph env n
  expectKw [cp '}']
  expectKw [cp '.']
  return g

/-- [3] `statement ::= bind | add | addNew | delete | deleteExisting | cut | updateList` with
[4]-[10]. Keywords are tried longest first ("AddNew" before "Add" before "AN" before "A"). -/
def pStatement (n : Nat) : P Stmt := do
  if ← tryKw (txt "UpdateList") <||> tryKw (txt "UL") then
    -- [10] updateList ::= ("UpdateList" | "UL") varOrIRI predicate slice collection "."
    let s ← pVarOrIRI env
    let p ← pIri env
    let sl ← pSlice
    modify fun st => { st with out := [] }
    let els ← pCollection env n
    let st ← get
    let extra := st.out
    let cells ← els.mapM fun _ => newBNode
    expectKw [cp '.']
    return .updateList s p sl ⟨cells, els, extra⟩
  else if ← tryKw (txt "Bind") <||> tryKw (txt "B") then
    -- [4] bind ::= ("Bind" | "B") VAR1 value path? "."
    match ← lexP lexVAR1 with
    | some v =>
        let val ← pValue env
        let p ← pPath env n
        expectKw [cp '.']
        modify fun st => { st with bound := v :: st.bound }
        return .bind v val p
    | none => fail
  else if ← tryKw (txt "AddNew") then return .addNew (← pBraced env n)
  else if ← tryKw (txt "Add") then return .add (← pBraced env n)
  else if ← tryKw (txt "AN") then return .addNew (← pBraced env n)
  else if ← tryKw (txt "A") then return .add (← pBraced env n)
  else if ← tryKw (txt "DeleteExisting") then return .deleteExisting (← pBraced env n)
  else if ← tryKw (txt "Delete") then return .delete (← pBraced env n)
  else if ← tryKw (txt "DE") then return .deleteExisting (← pBraced env n)
  else if ← tryKw (txt "D") then return .delete (← pBraced env n)
  else if ← tryKw (txt "Cut") <||> tryKw (txt "C") then
    -- [9] cut ::= ("Cut" | "C") VAR1 "."
    match ← pVarUseOpt with
    | some (.var v) => expectKw [cp '.']; return .cut v
    | _ => fail
  else fail

/-- `statement*` up to the end of the input. -/
def pStatements : Nat → P (List Stmt)
  | 0 => throw .fuel
  | n + 1 => do
      match ← peek with
      | none => return []
      | some _ =>
          let s ← pStatement env n
          return s :: (← pStatements n)

/-- [1] `ldpatch ::= prologue statement*` -/
def pLdPatch (n : Nat) : P Patch := do
  pPrologue env n
  let ss ← pStatements env n
  let st ← get
  return ⟨st.prefixes, ss⟩

end

/-- Parse an LD Patch document for a target IRI (Section 3, "A conforming LD Patch
parser"). -/
def parse (env : Env) (target : Text) (doc : Text) : Except PErr Patch :=
  (pLdPatch env (4 * (doc.length + 1))).run' { rest := doc, base := target }

/-- Section 3: "A conforming LD Patch document is a Unicode string that conforms to the
grammar defined in the Concrete Syntax section." Read here as: the parser accepts it
(including the parse-time checks of 4.3.8; see Observations). -/
def ConformingDocument (env : Env) (target doc : Text) : Prop :=
  ∃ p, parse env target doc = .ok p

/-! ## Data mode (test equipment): `prologue graph?` -/

/-- Read a Turtle graph written with `@prefix` lines and `triples` (the shape of the document's
Example 1, 3, 4, 6, ..., 18, 24), blank node labels kept as blank nodes of the graph. -/
def parseData (env : Env) (base : Text) (doc : Text) : Except PErr Graph :=
  let n := 4 * (doc.length + 1)
  let prog : P ArgGraph := do
    pPrologue env n
    match ← peek with
    | none => return []
    | some _ =>
        let g ← pGraph env n
        match ← peek with
        | none => return g
        | some _ => fail
  match prog.run' { rest := doc, base := base, dataMode := true } with
  | .ok g => .ok (g.filterMap fun t => match t.s, t.o with
      | .term s, .term o => some ⟨s, t.p, o⟩
      | _, _ => none)
  | .error e => .error e

/-! ## A sample resolver for the examples -/

/-- Strip the fragment of an IRI. -/
def stripFragment (b : Text) : Text := b.takeWhile (· != cp '#')

/-- A simplified RFC 3986 resolver, enough for the document's examples: absolute references
(with a scheme) are kept; `#f` replaces the fragment of the base; the empty reference is the
base without fragment; anything else is appended after the last `/` of the base. It is a
sample instance of `Env.resolve`, not a translation of RFC 3986. -/
def simpleResolve (base ref : Text) : Text :=
  let schemeChars := fun n => inR 0x41 0x5A n || inR 0x61 0x7A n || isDigit n ||
    n == cp '+' || n == cp '-' || n == cp '.'
  let sch := ref.takeWhile schemeChars
  if !sch.isEmpty && (ref.drop sch.length).head? == some (cp ':') then ref
  else match ref with
    | [] => stripFragment base
    | 0x23 :: _ => stripFragment base ++ ref
    | _ =>
        let b := stripFragment base
        let dir := (b.reverse.dropWhile (· != cp '/')).reverse
        dir ++ ref

def sampleEnv : Env := ⟨simpleResolve⟩

end Owl2Verify.SemWeb.Full.LdPatch
