import LeanSemanticWeb.Specs.SparqlRl.LdPatch.Examples
import LeanSemanticWeb.Specs.SparqlRl.LdPatch.GrammarChecks
/-!
  Defect statements for the SPARQL-RL / LD Patch module (batch d3).
-/
namespace LeanSemanticWeb.Specs.SparqlRl.DefectProofs
open LeanSemanticWeb.Specs.SparqlRl LeanSemanticWeb.Specs.SparqlRl.LdPatch
open LeanSemanticWeb.Specs.SparqlRl.LdPatch.Examples
open LeanSemanticWeb.Specs.SparqlRl.Ebnf

/-- SPARQL-RL-O13, LD Patch 4.3.8 / 4.3.7: the slice `4..-3` is accepted by the parse-time
    order check (`sliceOrderOK`, which, as the module's transcription reads the text, only
    covers indexes of equal sign), yet on the five-element list of Example 4 it normalises to
    the wrong order (4 > 2), so the patch fails with 422, not the 400 the text demands for
    "indexes in the wrong order"; on an eight-element list the same slice is valid (4..5).
    Whether a slice is in the wrong order depends on the data, not on the parse.
    Reading used: the module's `sliceOrderOK` and `normSlice` (no helper of mine). -/
theorem sparql_rl_o13_slice_order_not_static :
    let sl : Slice := ⟨some 4, some (-3)⟩
    let p : Patch := { stmts := [.updateList (.iri "me") "ex:preferredLanguages" sl [] []] }
    sliceOrderOK sl = true ∧ p.staticOK [] = true ∧
    normSlice 5 sl = none ∧ normSlice 8 sl = some (4, 5) ∧
    (serve ex4 p []).1 = 422 := by
  decide +kernel

/-! ## O14: keyword case and comments (LD Patch 6) -/

/-- Helper of mine: make every quoted keyword of a grammar expression case-insensitive, except
    the literal `@prefix` (Appendix B: "case sensitive"). -/
def ciKw : GE → GE
  | .lit s ci => if s == "@prefix" then .lit s ci else .lit s true
  | .seq a b => .seq (ciKw a) (ciKw b)
  | .alt a b => .alt (ciKw a) (ciKw b)
  | .opt a => .opt (ciKw a)
  | .star a => .star (ciKw a)
  | .plus a => .plus (ciKw a)
  | e => e

/-- Helper of mine: the second reading of Section 6, with the Turtle / SPARQL conventions the
    productions are borrowed from: keywords case-insensitive, `#` comments skipped like white
    space. The first reading is the module's `Grammar.grammar` (case-sensitive, no comments). -/
def grammarSparqlStyle : Grammar :=
  { LdPatch.Grammar.grammar with
    prods := LdPatch.Grammar.prods.map fun p => { p with rhs := ciKw p.rhs },
    skip := .alt LdPatch.Grammar.grammar.skip
      (.seq (.cls [ch '#']) (.star (.ncls [ch '\n']))) }

/-- SPARQL-RL-O14, LD Patch 6: the same text `cut ?x .` (lower-case keyword) and the text
    `# note` + newline + `Cut ?x .` (with a comment) are not sentences of the grammar as
    transcribed (case-sensitive keywords, no comments), but are sentences under the reading
    that follows Turtle and SPARQL; both readings accept `Cut ?x .` and both reject `@PREFIX`.
    Uses my helper `grammarSparqlStyle` for the second reading. -/
theorem sparql_rl_o14_case_and_comments :
    recognize LdPatch.Grammar.grammar 100 "Cut ?x ." = true ∧
    recognize grammarSparqlStyle 100 "Cut ?x ." = true ∧
    recognize LdPatch.Grammar.grammar 100 "cut ?x ." = false ∧
    recognize grammarSparqlStyle 100 "cut ?x ." = true ∧
    recognize LdPatch.Grammar.grammar 100 "# note\nCut ?x ." = false ∧
    recognize grammarSparqlStyle 100 "# note\nCut ?x ." = true ∧
    recognize LdPatch.Grammar.grammar 100 "@PREFIX ex: <http://example.org/> ." = false ∧
    recognize grammarSparqlStyle 100 "@PREFIX ex: <http://example.org/> ." = false := by
  decide +kernel

/-! ## O16: duplicate production labels (LD Patch 6) -/

/-- SPARQL-RL-O16, LD Patch 6: label `[17]` is printed for both `INDEX` and `String`, `[18]`
    for both `graph` and `IRIREF`, `[166s]` for both `VARNAME` and `PN_CHARS`; the list of
    printed labels is therefore not duplicate-free, and a lookup by label is ambiguous. -/
theorem sparql_rl_o16_duplicate_labels :
    ((LdPatch.Grammar.prods.filter (·.num == "17")).map (·.name) = ["INDEX", "String"]) ∧
    ((LdPatch.Grammar.prods.filter (·.num == "18")).map (·.name) = ["graph", "IRIREF"]) ∧
    ((LdPatch.Grammar.prods.filter (·.num == "166s")).map (·.name) = ["VARNAME", "PN_CHARS"]) ∧
    ¬ ((LdPatch.Grammar.prods.map (·.num)).Nodup) := by
  decide +kernel

/-! ## O18: "well-formed collection" is undefined (4.3.8) -/

/-- Helper of mine: a stricter reading of "well-formed collection" (as the RDF collection
    vocabulary of Turtle produces it): every cell is a blank node with exactly one `rdf:first`
    and one `rdf:rest` arc and no other outgoing arc. -/
def strictCollection (G : Graph) (x : Term) : Bool :=
  match listMembers G (fuelOf G) x with
  | none => false
  | some ms => ms.length == 0 ||
      (cells G (fuelOf G) x).all fun c =>
        (match c with | .bnode _ => true | _ => false) &&
        (G.filter (·.s == c)).all (fun t => t.p == rdfFirst || t.p == rdfRest)
where
  cells (G : Graph) : Nat → Term → List Term
    | 0, _ => []
    | f + 1, x => if x == rdfNil then [] else
        x :: (match stepFwd G rdfRest [x] with | [r] => cells G f r | _ => [])

/-- SPARQL-RL-O18, LD Patch 4.3.8: "if this object is not a well-formed collection" is not
    defined. Example 4's list with one extra arc `c2 rdf:type rdf:List` is a collection for the
    module's reading (`listMembers`: one `rdf:first`, one `rdf:rest` per cell), so UpdateList
    succeeds (200), but not for the stricter reading `strictCollection` (my helper), under
    which the text would demand a 422. Both readings accept the unmodified Example 4 list. -/
theorem sparql_rl_o18_well_formed_ambiguous :
    let G := ex4 ++ [t (Bn "c2") (I (rdfNs "type")) (I (rdfNs "List"))]
    let p : Patch := { stmts := [.updateList (.iri "me") "ex:preferredLanguages" ⟨some 1, some 2⟩ [] []] }
    (listMembers ex4 (fuelOf ex4) (Bn "c1")).isSome = true ∧
    strictCollection ex4 (Bn "c1") = true ∧
    (listMembers G (fuelOf G) (Bn "c1")).isSome = true ∧
    strictCollection G (Bn "c1") = false ∧
    (serve G p []).1 = 200 := by
  decide +kernel

end LeanSemanticWeb.Specs.SparqlRl.DefectProofs
