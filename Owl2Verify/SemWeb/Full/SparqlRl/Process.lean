import Owl2Verify.SemWeb.Full.SparqlRl.Eval
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Process

  SPARQL 1.2 RL: Section 4.5 "Processing Imports" and Appendix B "Example Imports Algorithm";
  Section 6.2 "Preparation for Evaluation"; the operations infer and query (1, 4.1); the
  conformance requirement of Section 2 on evaluation ("requires that the rule set is
  well-formed and has a stratification").

  Reading a rule set from a URL (dereferencing and parsing) is a parameter (`ImportEnv.read`),
  as is the processor's import support (`ImportEnv.support`).
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl

/-- Errors a processor signals. -/
inductive RLError where
  | importsNotSupported
  | importNotSupported (url : String)
  | importUnresolvable (url : String)
  | notWellFormed
  | noStratification
  | fuelExhausted
  deriving DecidableEq, Repr

/-- 4.5: "Support for importing rule sets is optional ... implementations MAY provide partial
    support". -/
inductive ImportSupport where
  | none
  | partialSupport (supported : String → Bool)
  | full

/-- Parameters of import processing: the support level and reading a rule set from a URL
    (`none`: "cannot resolve the import document, or ... the document is not syntactically
    valid"). -/
structure ImportEnv where
  support : ImportSupport
  read : String → Option RuleSet

/-- RDF merge of data (delegated to RDF 1.2 Semantics): blank nodes of an imported document are
    kept apart by prefixing their labels with the document URL. -/
def Term.renameBnodes (x : String) : Term → Term
  | .bnode (.label s) => .bnode (.label (x ++ "#" ++ s))
  | .triple s p o => .triple (s.renameBnodes x) (p.renameBnodes x) (o.renameBnodes x)
  | t => t

def standardizeApart (x : String) (rs : RuleSet) : RuleSet :=
  { rs with dataBlocks := rs.dataBlocks.map (·.map fun t =>
      ⟨t.s.renameBnodes x, t.p.renameBnodes x, t.o.renameBnodes x⟩) }

/-- Appendix B `ruleSetMerge(RS1, RS2)`: rules united, data merged, no imports. -/
def ruleSetMerge (rs1 rs2 : RuleSet) : RuleSet :=
  { rules := rs1.rules ++ rs2.rules, dataBlocks := rs1.dataBlocks ++ rs2.dataBlocks,
    imports := [] }

/-- The checks of 4.5 for one import `x`. -/
def checkImport (ienv : ImportEnv) (x : String) : Except RLError RuleSet :=
  match ienv.support with
  | .none => .error .importsNotSupported
  | .partialSupport ok =>
      if ok x then (match ienv.read x with
        | some rs => .ok (standardizeApart x rs)
        | none => .error (.importUnresolvable x))
      else .error (.importNotSupported x)
  | .full => match ienv.read x with
      | some rs => .ok (standardizeApart x rs)
      | none => .error (.importUnresolvable x)

mutual
/-- Appendix B `imports(RS)`, with the visited set `V` threaded through, and with fuel for
    the recursion (an error if it runs out). -/
def importsAlg (ienv : ImportEnv) : Nat → RuleSet → List String → Except RLError (RuleSet × List String)
  | 0, _, _ => .error .fuelExhausted
  | f + 1, rs, V =>
      importsLoop ienv f rs.imports ({ rules := rs.rules, dataBlocks := rs.dataBlocks, imports := [] }, V)
/-- "foreach URL x in RS.imports: if x ∉ V: V = V ∪ {x}; read RS3 from x;
    RS2 = ruleSetMerge(RS2, imports(RS3))". -/
def importsLoop (ienv : ImportEnv) (f : Nat) : List String → RuleSet × List String →
    Except RLError (RuleSet × List String)
  | [], acc => .ok acc
  | x :: xs, acc =>
      if acc.2.contains x then importsLoop ienv f xs acc
      else match checkImport ienv x with
        | .error e => .error e
        | .ok rs3 => match importsAlg ienv f rs3 (acc.2 ++ [x]) with
          | .error e => .error e
          | .ok (rs3', V) => importsLoop ienv f xs (ruleSetMerge acc.1 rs3', V)
end

/-- 4.5 "A resolved rule set is produced from another rule set by recursively reading all rule
    sets mentioned in the imports"; Appendix B starts with `V = { location of RS }` when the
    rule set has a location. A processor without import support rejects any rule set with
    IMPORTS. -/
def resolveImports (ienv : ImportEnv) (fuel : Nat) (location : Option String) (rs : RuleSet) :
    Except RLError RuleSet :=
  match ienv.support, rs.imports with
  | _, [] => .ok rs
  | .none, _ :: _ => .error .importsNotSupported
  | _, _ => (importsAlg ienv fuel rs (location.toList)).map (·.1)

theorem ruleSetMerge_resolved (rs1 rs2 : RuleSet) : (ruleSetMerge rs1 rs2).imports = [] := rfl

/-- The loop of Appendix B keeps a rule set without imports. -/
theorem importsLoop_resolved (ienv : ImportEnv) (f : Nat) :
    ∀ (xs : List String) (acc r : RuleSet × List String),
      acc.1.imports = [] → importsLoop ienv f xs acc = .ok r → r.1.imports = [] := by
  intro xs
  induction xs with
  | nil => intro acc r h e; simp only [importsLoop, Except.ok.injEq] at e; subst e; exact h
  | cons x xs ih =>
      intro acc r h e
      simp only [importsLoop] at e
      split at e
      · exact ih acc r h e
      · split at e
        · cases e
        · split at e
          · cases e
          · exact ih _ r rfl e

/-- The result of Appendix B's algorithm is a resolved rule set. -/
theorem importsAlg_resolved (ienv : ImportEnv) (f : Nat) (rs : RuleSet) (V : List String)
    (r : RuleSet × List String) (h : importsAlg ienv f rs V = .ok r) : r.1.imports = [] := by
  cases f with
  | zero => simp [importsAlg] at h
  | succ f =>
      simp only [importsAlg] at h
      exact importsLoop_resolved ienv f _ _ r rfl h

/-- 4.5 "Processors MUST import a rule set only once": a URL already in the visited set `V` is
    not read again. -/
theorem importsLoop_skip (ienv : ImportEnv) (f : Nat) (x : String) (xs : List String)
    (acc : RuleSet × List String) (h : acc.2.contains x = true) :
    importsLoop ienv f (x :: xs) acc = importsLoop ienv f xs acc := by
  rw [importsLoop, if_pos h]

/-- 4.5 "Implementations that do not support importing rule sets MUST reject a rule set that
    contains IMPORTS statements and signal an error." -/
theorem no_support_rejects (ienv : ImportEnv) (hs : ienv.support = .none) (fuel : Nat)
    (loc : Option String) (rs : RuleSet) (h : rs.imports ≠ []) :
    resolveImports ienv fuel loc rs = .error .importsNotSupported := by
  unfold resolveImports
  cases hi : rs.imports with
  | nil => exact absurd hi h
  | cons x xs => rw [hs]

/-- 4.5 "An implementation that provides partial support MUST signal an error if it encounters
    an import that it does not support." -/
theorem partial_rejects (ok : String → Bool) (read : String → Option RuleSet) (x : String)
    (h : ok x = false) :
    checkImport ⟨.partialSupport ok, read⟩ x = .error (.importNotSupported x) := by
  simp [checkImport, h]

/-- 4.5 "An implementation MUST signal an error if it cannot resolve the import document, or if
    the document is not syntactically valid." -/
theorem unresolvable_rejects (ienv : ImportEnv) (x : String) (h : ienv.read x = none) :
    ∃ e, checkImport ienv x = .error e := by
  unfold checkImport
  cases ienv.support with
  | none => exact ⟨_, rfl⟩
  | partialSupport ok => by_cases hx : ok x = true <;> simp [hx, h]
  | full => simp [h]

/-! ## 6.2 Preparation and the operations infer and query -/

/-- 6.2 steps 1-3: check well-formedness, calculate the dependency graph and a stratification
    (here by the algorithm of 4.4.2). Section 2: evaluation "requires that the rule set is
    well-formed and has a stratification". -/
def prepare (rs : RuleSet) : Except RLError Stratification :=
  if rs.wellFormedB then
    match stratificationAlg rs with
    | some L => .ok L
    | none => .error .noStratification
  else .error .notWellFormed

/-- 4.1 "Infer": the full rule set evaluation, producing the inference graph. -/
def infer (env : Env) (ienv : ImportEnv) (fuel : Nat) (location : Option String) (G0 : Graph)
    (rs : RuleSet) : Except RLError Graph := do
  let rs ← resolveImports ienv fuel location rs
  let L ← prepare rs
  match evalRuleSet env G0 rs L fuel with
  | some GI => pure GI
  | none => throw .fuelExhausted

/-- 4.1 "Query": "the effect of performing an infer operation, followed by matching the goal
    pattern to the combined base graph and inference graph". The goal pattern is read as a
    sequence of triple patterns (Observation 8). -/
def query (env : Env) (ienv : ImportEnv) (fuel : Nat) (location : Option String) (G0 : Graph)
    (rs : RuleSet) (goal : List TriplePattern) : Except RLError (List Solution) := do
  let GI ← infer env ienv fuel location G0 rs
  pure (evalRuleElements env (goal.map RuleElement.tp) [[]] (G0 ++ GI) G0)

/-- Section 2: a rule set that is not well-formed is not evaluated. -/
theorem prepare_requires_wf (rs : RuleSet) (h : rs.wellFormedB = false) :
    prepare rs = .error .notWellFormed := by
  simp [prepare, h]

/-- The inference graph returned by `infer` has no triple of the base graph. -/
theorem infer_disjoint (env : Env) (ienv : ImportEnv) (fuel : Nat) (loc : Option String)
    (G0 : Graph) (rs : RuleSet) (GI : Graph) (h : infer env ienv fuel loc G0 rs = .ok GI) :
    ∀ t ∈ GI, t ∉ G0 := by
  simp only [infer, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i heq
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact evalRuleSet_disjoint env G0 _ _ fuel _ heq
      · cases h

end Owl2Verify.SemWeb.Full.SparqlRl
