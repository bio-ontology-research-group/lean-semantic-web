import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation2
/-
  Validation, part 5 (completion pass): the notes of 19.5, 19.6 and 19.8 on concrete abstract
  syntax (the well-formedness predicates `Query.wf` and `UpdateUnit.wf`), the expansion of template
  triples, and the query forms of section 16 on the document's examples, using kernel evaluation
  (`decide +kernel`) because the predicates are fuel-bounded.
  The abstract syntax is built by hand (there is no parser to the syntax types: the recogniser of
  `Recogniser` decides the language of the grammar).
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Validation5
open Validation2

/-! ## Builders for the abstract syntax -/

def tok (k : TokenKind) (t : String) : Token k := ⟨t⟩
def iriRef (x : String) : Iri := .ref (tok .IRIREF ("<" ++ x ++ ">"))
def litS (x : String) : VarOrTerm := .graphTerm (.rdfLiteral (.plain (.short2 (tok .STRING_LITERAL2 ("\"" ++ x ++ "\"")))))

/-- A one-triple block `s ?p o` with a variable predicate. -/
def tb (s : VarOrTerm) (p : String) (o : VarOrTerm) : TriplesBlock :=
  .mk (.varOrTerm s (.mk (.verbSimple (v1 p)) (.mk (.mk (.varOrTerm o)) []) [])) none

def item (g : GraphPatternNotTriples) (t : Option TriplesBlock := none) : GGPItem := .mk g false t
def ggp (first : Option TriplesBlock) (items : List GGPItem := []) : GroupGraphPattern := .patterns (.mk first items)
def whereC (g : GroupGraphPattern) : WhereClause := .mk true g
def noMods : SolutionModifier := .mk none none none none
def selStar : SelectClause := .mk none .star
def selVars (vs : List String) : SelectClause :=
  match vs with
  | [] => .mk none .star
  | v :: r => .mk none (.items ⟨.var (v1 v), r.map (fun x => SelectItem.var (v1 x))⟩)
def selAs (e : Expression) (v : String) : SelectClause := .mk none (.items ⟨.expr e (v1 v), []⟩)
def query (body : QueryBody) : Query := ⟨⟨[]⟩, body, ⟨none⟩⟩
def selectQ (sel : SelectClause) (g : GroupGraphPattern) (m : SolutionModifier := noMods) : Query :=
  query (.select ⟨sel, [], whereC g, m⟩)
def isAbsTest (s : String) : Bool := s.toList.contains ':'

def limitMods (n : String) : SolutionModifier := .mk none none none (some (.limitFirst ⟨tok .INTEGER n⟩ none))
def orderMods : SolutionModifier := .mk none none (some (.mk ⟨.var (v1 "s"), []⟩)) none
def groupMods : SolutionModifier := .mk (some (.mk ⟨.var (v1 "s"), []⟩)) none none none

/-- `?s ?p ?o` -/
def spo : TriplesBlock := tb (vt "s") "p" (vt "o")

/-! ## 15.1, 16.1.1, 16.1.2: restrictions on SELECT and ASK -/

/-- `SELECT * { ?s ?p ?o }` is well-formed. -/
example : Query.wf isAbsTest (selectQ selStar (ggp (some spo))) = true := by decide +kernel
/-- `SELECT * { ?s ?p ?o } GROUP BY ?s`: "SELECT * is only permitted when the query does not have a GROUP BY". -/
example : Query.wf isAbsTest (selectQ selStar (ggp (some spo)) groupMods) = false := by decide +kernel
/-- `SELECT ?s { ?s ?p ?o } GROUP BY ?s` is fine. -/
example : Query.wf isAbsTest (selectQ (selVars ["s"]) (ggp (some spo)) groupMods) = true := by decide +kernel
/-- `ASK { ?s ?p ?o }` is well-formed; with ORDER BY or LIMIT it is not (15.1; Observation 3). -/
example : Query.wf isAbsTest (query (.ask ⟨[], whereC (ggp (some spo)), noMods⟩)) = true := by decide +kernel
example : Query.wf isAbsTest (query (.ask ⟨[], whereC (ggp (some spo)), orderMods⟩)) = false := by decide +kernel
example : Query.wf isAbsTest (query (.ask ⟨[], whereC (ggp (some spo)), limitMods "0"⟩)) = false := by decide +kernel
/-- DESCRIBE and CONSTRUCT carry modifiers freely. -/
example : Query.wf isAbsTest (query (.describe ⟨.star, [], some (whereC (ggp (some spo))), limitMods "1"⟩)) = true := by
  decide +kernel
example : Query.wf isAbsTest (query (.construct (.short [] none (limitMods "1")))) = true := by decide +kernel

/-- 16.1.2: `SELECT (?o AS ?s) { ?s ?p ?o }`: the variable of AS must not already be in scope. -/
def oneE (n : String) : Expression := mkEx (numE' (varP n)) none
example : Query.wf isAbsTest (selectQ (selAs (oneE "o") "s") (ggp (some spo))) = false := by decide +kernel
example : Query.wf isAbsTest (selectQ (selAs (oneE "o") "z") (ggp (some spo))) = true := by decide +kernel
/-- "may not be assigned again in the same SELECT clause". -/
example : Query.wf isAbsTest (selectQ (.mk none (.items ⟨.expr (oneE "o") (v1 "z"), [.expr (oneE "o") (v1 "z")]⟩))
    (ggp (some spo))) = false := by decide +kernel
/-- Scoping applies immediately: a later item may use an earlier AS variable. -/
example : Query.wf isAbsTest (selectQ (.mk none (.items ⟨.expr (oneE "o") (v1 "z"), [.expr (oneE "z") (v1 "y")]⟩))
    (ggp (some spo))) = true := by decide +kernel

/-! ## 19.8: BIND, VALUES, aggregates -/

def bindItem (e : Expression) (v : String) : GGPItem := item (.bind (.mk e (v1 v)))
/-- `{ ?s ?p ?o BIND(?o AS ?x) }` is fine; `{ ?s ?p ?o BIND(?o AS ?s) }` is not (in-scope). -/
example : Query.wf isAbsTest (selectQ selStar (ggp (some spo) [bindItem (oneE "o") "x"])) = true := by decide +kernel
example : Query.wf isAbsTest (selectQ selStar (ggp (some spo) [bindItem (oneE "o") "s"])) = false := by decide +kernel
/-- BIND of a variable assigned by an earlier BIND. -/
example : Query.wf isAbsTest (selectQ selStar (ggp (some spo) [bindItem (oneE "o") "x", bindItem (oneE "o") "x"])) = false := by
  decide +kernel
/-- VALUES with the wrong number of values in a row. -/
example : Query.wf isAbsTest ⟨⟨[]⟩, .select ⟨selStar, [], whereC (ggp (some spo)), noMods⟩,
    ⟨some (Validation2.valuesFull 2 1)⟩⟩ = false := by decide +kernel
example : Query.wf isAbsTest ⟨⟨[]⟩, .select ⟨selStar, [], whereC (ggp (some spo)), noMods⟩,
    ⟨some (Validation2.valuesFull 2 2)⟩⟩ = true := by decide +kernel

def countStar : Expression := mkEx (numE' (.builtInCall (.aggregate (.count false .star)))) none
/-- An aggregate in SELECT is allowed; in FILTER it is not ("only in SELECT, HAVING and ORDER BY"). -/
example : Query.wf isAbsTest (selectQ (selAs countStar "n") (ggp (some spo))) = true := by decide +kernel
example : Query.wf isAbsTest (selectQ selStar (ggp (some spo)
    [item (.filter (.mk (.bracketted (.mk countStar))))])) = false := by decide +kernel
/-- Nested aggregates (errata-query-5): `COUNT(COUNT(*))`. -/
def nestedAgg : Expression := mkEx (numE' (.builtInCall (.aggregate (.count false (.expr countStar))))) none
example : Query.wf isAbsTest (selectQ (selAs nestedAgg "n") (ggp (some spo))) = false := by decide +kernel

/-! ## 19.5 and 19.6: prologue and blank node labels -/

def prefixDecl (p : String) (i : String) : PrologueDecl := .prefix ⟨tok .PNAME_NS (p ++ ":"), tok .IRIREF ("<" ++ i ++ ">")⟩
def baseDecl (i : String) : PrologueDecl := .base ⟨tok .IRIREF ("<" ++ i ++ ">")⟩
def withPrologue (ds : List PrologueDecl) (q : Query) : Query := { q with prologue := ⟨ds⟩ }
def q0 : Query := selectQ selStar (ggp (some spo))
example : Query.wf isAbsTest (withPrologue [prefixDecl "a" "http://a/", prefixDecl "b" "http://b/"] q0) = true := by decide +kernel
/-- "A prefix declared with the PREFIX keyword may not be re-declared in the same query." -/
example : Query.wf isAbsTest (withPrologue [prefixDecl "a" "http://a/", prefixDecl "a" "http://b/"] q0) = false := by decide +kernel
/-- "Base IRIs declared with the BASE keyword must be absolute IRIs." -/
example : Query.wf isAbsTest (withPrologue [baseDecl "http://a/"] q0) = true := by decide +kernel
example : Query.wf isAbsTest (withPrologue [baseDecl "relative/path"] q0) = false := by decide +kernel
/-- "<abc#def> may occur but <abc##def> must not": the wf test of the token only checks the lexical
shape (RFC 3987 is a parameter), so both are accepted here. -/
example : (tok .IRIREF "<abc#def>").wf = true ∧ (tok .IRIREF "<abc##def>").wf = true := by decide +kernel

/-- "The same blank node label can not be used in two basic graph patterns in a SPARQL Query." -/
def bn (l : String) : VarOrTerm := lbl l
example : Query.wf isAbsTest (selectQ selStar (ggp (some (tb (bn "a") "p" (vt "o"))) [item (.optional (.mk (ggp (some (tb (bn "b") "p" (vt "o"))))))])) = true := by
  decide +kernel
example : Query.wf isAbsTest (selectQ selStar (ggp (some (tb (bn "a") "p" (vt "o"))) [item (.optional (.mk (ggp (some (tb (bn "a") "p" (vt "o"))))))])) = false := by
  decide +kernel
/-- The same label twice inside one basic graph pattern is fine. -/
example : Query.wf isAbsTest (selectQ selStar (ggp (some
    (.mk (.varOrTerm (bn "a") (.mk (.verbSimple (v1 "p")) (.mk (.mk (.varOrTerm (bn "a"))) []) [])) none))) ) = true := by
  decide +kernel

/-! ## 19.6 and 19.8: SPARQL Update -/

def quadsOf (ts : List (VarOrTerm × VarOrTerm × VarOrTerm)) : Quads :=
  let one (t : VarOrTerm × VarOrTerm × VarOrTerm) : TriplesSameSubject :=
    .varOrTerm t.1 (.mk (.varOrIri (match t.2.1 with | .var v => .var v | .graphTerm (.iri i) => .iri i | _ => .iri (iriRef "x")))
      (.mk (.mk (.varOrTerm t.2.2)) []) [])
  match ts with
  | [] => ⟨none, []⟩
  | t :: _ => ⟨some (.mk (one t) none), []⟩
def pIri : VarOrTerm := tIri (iriRef "p")
def upd1 (u : Update1) : UpdateUnit := ⟨.mk ⟨[]⟩ (some (.mk u none))⟩
def insData (q : Quads) : Update1 := .insertData ⟨⟨q⟩⟩
def delData (q : Quads) : Update1 := .deleteData ⟨⟨q⟩⟩
def delWhere (q : Quads) : Update1 := .deleteWhere ⟨⟨q⟩⟩
/-- INSERT DATA with a variable is not allowed ("QuadData must not allow variables"). -/
example : UpdateUnit.wf isAbsTest (upd1 (insData (quadsOf [(vt "s", pIri, litS "o")]))) = false := by decide +kernel
example : UpdateUnit.wf isAbsTest (upd1 (insData (quadsOf [(tIri (iriRef "s"), pIri, litS "o")]))) = true := by decide +kernel
/-- Blank nodes: allowed in INSERT DATA, not in DELETE DATA or DELETE WHERE. -/
example : UpdateUnit.wf isAbsTest (upd1 (insData (quadsOf [(bn "a", pIri, litS "o")]))) = true := by decide +kernel
example : UpdateUnit.wf isAbsTest (upd1 (delData (quadsOf [(bn "a", pIri, litS "o")]))) = false := by decide +kernel
example : UpdateUnit.wf isAbsTest (upd1 (delWhere (quadsOf [(vt "s", pIri, bn "o")]))) = false := by decide +kernel
example : UpdateUnit.wf isAbsTest (upd1 (delWhere (quadsOf [(vt "s", pIri, litS "o")]))) = true := by decide +kernel
/-- "The same blank node label can not be used in two INSERT DATA operations within a single update". -/
def twoOps (a b : Update1) : UpdateUnit := ⟨.mk ⟨[]⟩ (some (.mk a (some (.mk ⟨[]⟩ (some (.mk b none))))))⟩
example : UpdateUnit.wf isAbsTest (twoOps (insData (quadsOf [(bn "a", pIri, litS "o")])) (insData (quadsOf [(bn "b", pIri, litS "o")]))) = true := by
  decide +kernel
example : UpdateUnit.wf isAbsTest (twoOps (insData (quadsOf [(bn "a", pIri, litS "o")])) (insData (quadsOf [(bn "a", pIri, litS "o")]))) = false := by
  decide +kernel

/-! ## 16.2: template expansion of the triple syntax -/

def resId : Iri → String := resEx
def pn1 (x : String) : Iri := pn "ex" x
/-- `?s a ex:C` expands to one triple with rdf:type. -/
def tssA : TriplesSameSubject :=
  .varOrTerm (vt "s") (.mk .a (.mk (.mk (.varOrTerm (tIri (pn1 "C")))) []) [])
example : ConstructTemplate.triples' resId ⟨some (.mk tssA none)⟩ =
    [(.var "s", .term (.iri rdfType), .term (.iri "ex:C"))] := by decide +kernel
/-- `?s ex:p ?a, ?b ; ex:q ?c` expands to three triples with the same subject. -/
def tssMany : TriplesSameSubject :=
  .varOrTerm (vt "s") (.mk (.varOrIri (.iri (pn1 "p"))) (.mk (.mk (.varOrTerm (vt "a"))) [.mk (.varOrTerm (vt "b"))])
    [some (.varOrIri (.iri (pn1 "q")), .mk (.mk (.varOrTerm (vt "c"))) [])])
example : ConstructTemplate.triples' resId ⟨some (.mk tssMany none)⟩ =
    [ (.var "s", .term (.iri "ex:p"), .var "a"), (.var "s", .term (.iri "ex:p"), .var "b"),
      (.var "s", .term (.iri "ex:q"), .var "c") ] := by decide +kernel
/-- `[] ex:p ?o` (the template of 16.2.3) gives a fresh blank node subject. -/
def tssAnon : TriplesSameSubject :=
  .varOrTerm (.graphTerm (.blankNode (.anon (tok .ANON "[]")))) (.mk (.varOrIri (.iri (pn1 "p")))
    (.mk (.mk (.varOrTerm (vt "o"))) []) [])
example : ConstructTemplate.triples' resId ⟨some (.mk tssAnon none)⟩ =
    [(.bnode "~b0", .term (.iri "ex:p"), .var "o")] := by decide +kernel
/-- `ex:s ex:p (?a ?b)` expands a collection to rdf:first / rdf:rest triples. -/
def tssColl : TriplesSameSubject :=
  .varOrTerm (tIri (pn1 "s")) (.mk (.varOrIri (.iri (pn1 "p")))
    (.mk (.mk (.triplesNode (.collection (.mk ⟨.varOrTerm (vt "a"), [.varOrTerm (vt "b")]⟩)))) []) [])
example : (ConstructTemplate.triples' resId ⟨some (.mk tssColl none)⟩).length = 5 := by decide +kernel
/-- `ex:s ex:p [ ex:q ?o ]`: a blank node property list. -/
def tssBnpl : TriplesSameSubject :=
  .varOrTerm (tIri (pn1 "s")) (.mk (.varOrIri (.iri (pn1 "p")))
    (.mk (.mk (.triplesNode (.blankNodePropertyList (.mk (.mk (.varOrIri (.iri (pn1 "q")))
      (.mk (.mk (.varOrTerm (vt "o"))) []) []))))) []) [])
example : ConstructTemplate.triples' resId ⟨some (.mk tssBnpl none)⟩ =
    [ (.term (.iri "ex:s"), .term (.iri "ex:p"), .bnode "~b0"), (.bnode "~b0", .term (.iri "ex:q"), .var "o") ] := by
  decide +kernel
/-- The short form `CONSTRUCT WHERE { ?s a ex:C }` of 16.2.4 uses the same expansion. -/
example : shortTemplate resId (some (.mk tssA none)) = [(.var "s", .term (.iri rdfType), .term (.iri "ex:C"))] := by
  decide +kernel
/-- Two triples separated by a dot. -/
example : (ConstructTemplate.triples' resId ⟨some (.mk tssA (some (some (.mk tssA none))))⟩).length = 2 := by decide +kernel

end Validation5
end Owl2Verify.SemWeb.Full.SparqlExpressions
