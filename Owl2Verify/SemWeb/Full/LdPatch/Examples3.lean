import Owl2Verify.SemWeb.Full.LdPatch.Examples1
import Owl2Verify.SemWeb.Full.LdPatch.Examples2

/-!
# LD Patch: error handling (4.3.8), blank node scope (4.1), paths (4.2), Example 24 (4.3.9),
# terminals (Section 6)

Every error condition listed in 4.3.8 is triggered by a small document and answered with the
status code the document requires; the expected codes are those of 4.3.8.
-/

namespace Owl2Verify.SemWeb.Full.LdPatch.Examples3
open Owl2Verify.SemWeb.Full.LdPatch
open Owl2Verify.SemWeb.Full.LdPatch.Examples1 (G1 runOn)
open Owl2Verify.SemWeb.Full.LdPatch.Examples2 (G4 langs str)

/-- Run statements (with the prologue of Example 2) on Example 4's graph. -/
def on4 (stmts : Text) : Response := runOn G4 stmts

/-! ## 4.3.8: each listed condition -/

/-- "If a Bind statement fails to match exactly one node, then a HTTP 422 ... MUST be returned"
(no node, and two nodes). -/
theorem err_bind :
    (on4 (cps! "Bind ?x <#> / ex:nothing .")).code = 422 ∧
    (runOn G1 (cps! "Bind ?x <#> / schema:performerIn .")).code = 422 := by decide +kernel

/-- "If a Unicity constraint is violated, then a HTTP 422". -/
theorem err_unicity :
    (runOn G1 (cps! "Bind ?x <#> / schema:performerIn ! / schema:name .")).code = 422 ∧
    (runOn G1 (cps! "Bind ?x <#> / schema:performerIn [ / schema:name ! ] .")).code = 422 := by
  decide +kernel

/-- "If a Cut operation fails to remove any triple, then a HTTP 422" (the second Cut of the
same node). -/
theorem err_cut_nothing :
    (runOn G1 (cps! "Bind ?w <#> / schema:workLocation .\nCut ?w .\nCut ?w .")).code = 422 := by
  decide +kernel

/-- "If a Cut operation is called on a variable not bound to a blank node, then a HTTP 422". -/
theorem err_cut_not_bnode : (on4 (cps! "Bind ?x <#> .\nCut ?x .")).code = 422 := by decide +kernel

/-- "If the subject and predicate provided to an UpdateList do not have a unique object, or if
this object is not a well-formed collection, then a HTTP 422" (two objects; none; a literal). -/
theorem err_updateList_object :
    (runOn G1 (cps! "UpdateList <#> schema:performerIn 0.. ( ) .")).code = 422 ∧
    (runOn G1 (cps! "UpdateList <#> schema:nothing .. ( ) .")).code = 422 ∧
    (runOn G1 (cps! "UpdateList <#> schema:alternateName 0.. ( ) .")).code = 422 := by
  decide +kernel

/-- "If the indexes in a slice expression are in the wrong order (e.g. 2868..42), then the
parsing fails and a 400 (Bad Request)". Mixed signs are checked after reading the list (422;
Observations). -/
theorem err_slice_order :
    (on4 (cps! "UpdateList <#> ex:preferredLanguages 2868..42 ( ) .")).code = 400 ∧
    (on4 (cps! "UpdateList <#> ex:preferredLanguages -1..-3 ( ) .")).code = 400 ∧
    (on4 (cps! "UpdateList <#> ex:preferredLanguages 3..-4 ( ) .")).code = 422 := by
  decide +kernel

/-- "If an index in a slice expression is greater than the length of the rdf:List, then a 422". -/
theorem err_slice_length :
    (on4 (cps! "UpdateList <#> ex:preferredLanguages 6.. ( ) .")).code = 422 ∧
    (on4 (cps! "UpdateList <#> ex:preferredLanguages 2..6 ( ) .")).code = 422 ∧
    (on4 (cps! "UpdateList <#> ex:preferredLanguages 5.. ( ) .")).code = 200 := by
  decide +kernel

/-- "If a prefix name (PNAME_NS) is used without being previously declared, then the parsing
fails and a 400". -/
theorem err_prefix : (on4 (cps! "Add { <#> foaf:name \"x\" } .")).code = 400 := by decide +kernel

/-- "If a variable is used without being previously bound, then the parsing fails and a 400"
(in Add, in Cut, before its own Bind, in a filter value). -/
theorem err_unbound :
    (on4 (cps! "Add { ?x ex:p \"1\" } .")).code = 400 ∧
    (on4 (cps! "Cut ?y .")).code = 400 ∧
    (on4 (cps! "Add { ?x ex:p \"1\" } .\nBind ?x <#> .")).code = 400 ∧
    (on4 (cps! "Bind ?x <#> [ / ex:p = ?x ] .")).code = 400 := by decide +kernel

/-- Syntax errors are parse failures (400): a misspelt keyword, a missing object, a missing
final dot. -/
theorem err_syntax :
    (on4 (cps! "Ad { <#> ex:p \"1\" } .")).code = 400 ∧
    (on4 (cps! "Add { <#> ex:p } .")).code = 400 ∧
    (on4 (cps! "Add { <#> ex:p \"1\" }")).code = 400 := by decide +kernel

/-- Atomicity: "If the entire patch document cannot be successfully applied (e.g., one of the
instructions has failed), then the server MUST NOT apply any of the changes": an Add followed
by a failing Bind leaves the graph unchanged. -/
theorem atomic_example :
    let r := on4 (cps! "Add { <#> ex:p \"1\" } .\nBind ?x <#> / ex:nothing .")
    r.code = 422 ∧ r.graph = G4 := by decide +kernel

/-! ## 4.1: blank nodes and variables -/

/-- "The scope of blank node identifiers is the whole LD Patch document. That means that
argument graphs across statements can share blank nodes": a node added under `_:a` is deleted
by a later statement using `_:a`. -/
theorem bnode_scope :
    let r := on4 (cps! "Add { _:a ex:p \"1\" } .\nDelete { _:a ex:p \"1\" } .")
    r.code = 200 ∧ gEq r.graph G4 = true := by decide +kernel

/-- 4.3.4: blank node identifiers in Delete "can only match a blank node previously added by
the same LD Patch document": `_:b1` of the patch is not `_:b1` of Example 1. -/
theorem bnode_no_interference :
    let r := runOn G1 (cps! "Delete { _:b1 schema:name \"F2F5 - Linked Data Platform\" } .")
    r.code = 200 ∧ r.graph = G1 := by decide +kernel

/-- 4.3.4 with DeleteExisting: the same triple is "non-existing", so 422. -/
theorem bnode_no_interference' :
    (runOn G1 (cps! "DeleteExisting { _:b1 schema:name \"F2F5 - Linked Data Platform\" } .")).code = 422 := by
  decide +kernel

/-- 4.1 "The value of a variables is the last node to which it was bound"; 4.3.1 "Another Bind
can override the value of a previously bound variable". -/
theorem rebind :
    let r := on4 (cps! "Bind ?x <#> / ex:preferredLanguages / 0 .\nBind ?x <#> / ex:preferredLanguages / 1 .\nAdd { <#> ex:sel ?x } .")
    r.code = 200 ∧
    (⟨Examples2.tim, .iri (cps! "http://example.org/vocab#sel"), str (cps! "ipsum")⟩ : Triple) ∈ r.graph := by
  decide +kernel

/-! ## 4.2: steps -/

def sel (stmts : Text) : Option Term := Examples1.bindingAfter G4 stmts (cps! "x")

/-- StepAt with positive and negative indexes ("A negative index n denotes the n-th element from
the end of the list counting backwards"); an index past the end matches nothing. -/
theorem stepAt_examples :
    sel (cps! "Bind ?x <#> / ex:preferredLanguages / 1 .") = some (str (cps! "ipsum")) ∧
    sel (cps! "Bind ?x <#> / ex:preferredLanguages / -1 .") = some (str (cps! "amet")) ∧
    sel (cps! "Bind ?x <#> / ex:preferredLanguages / -5 .") = some (str (cps! "lorem")) ∧
    sel (cps! "Bind ?x <#> / ex:preferredLanguages / 5 .") = none ∧
    sel (cps! "Bind ?x <#> / ex:preferredLanguages / -6 .") = none := by decide +kernel

/-- StepAt n "is equivalent to a sequence of n+1 StepForwards with the corresponding IRIs". -/
theorem stepAt_forwards :
    sel (cps! "Bind ?x <#> / ex:preferredLanguages / 2 .") =
    sel (cps! "Bind ?x <#> / ex:preferredLanguages / rdf:rest / rdf:rest / rdf:first .") := by
  decide +kernel

/-- StepBackward (Example 2, `^schema:url`) and a filter without `=` value. -/
theorem stepBwd_filter :
    Examples1.bindingAfter G1 (cps! "Bind ?x <http://conferences.ted.com/TED2009/> / ^schema:url ! .") (cps! "x")
      = some (.bnode (.orig (cps! "b2"))) ∧
    Examples1.bindingAfter G1 (cps! "Bind ?x <#> / schema:performerIn [ / schema:startDate ] .") (cps! "x")
      = some (.bnode (.orig (cps! "b2"))) := by decide +kernel

/-- The short keywords of [4]-[10] (`B`, `A`, `AN`, `D`, `DE`, `C`, `UL`). -/
theorem short_keywords :
    (on4 (cps! "A { <#> ex:p \"1\" } .\nAN { <#> ex:p \"2\" } .\nD { <#> ex:p \"1\" } .\nDE { <#> ex:p \"2\" } .\nUL <#> ex:preferredLanguages 0..1 ( [ ex:q \"3\" ] ) .\nB ?x <#> / ex:preferredLanguages / 0 .\nC ?x .")).code = 200 := by
  decide +kernel

/-! ## 4.3.9, Example 24 -/

/-- Example 24 (the document uses `foaf:` and `schema:` without declaring them; the prefix
lines are added here). -/
def G24 : Graph := Examples1.dataG (cps! "@prefix foaf: <http://xmlns.com/foaf/0.1/> .\n@prefix schema: <http://schema.org/> .\n<#> foaf:name \"Alice\" ; foaf:knows _:b1, _:b2 .\n_:b1 a foaf:Person .\n_:b2 a foaf:Person ; schema:workLocation _:b3 .\n_:b3 schema:name \"W3C/MIT\" .")

def b (l : String) : Term := .bnode (.orig (txt l))
def schemaName : Term := .iri (cps! "http://schema.org/name")

/-- Paths of Example 24 (no variables). -/
def pBack1 : Path := .ofList [.step (.bwd (cps! "http://schema.org/name"))]
def pBack2 : Path := .ofList [.step (.bwd (cps! "http://schema.org/name")),
  .step (.bwd (cps! "http://schema.org/workLocation"))]

/-- "The blank nodes _:b2 and _:b3 are unambiguous as they can be reached unambiguoulsy from
the literal "W3C/MIT"." -/
theorem example24_b3 : Unambiguous G24 (b "b3") :=
  ⟨.lit (cps! "W3C/MIT") .none, pBack1, rfl, by decide +kernel⟩

theorem example24_b2 : Unambiguous G24 (b "b2") :=
  ⟨.lit (cps! "W3C/MIT") .none, pBack2, rfl, by decide +kernel⟩

/-- "The blank node _:b1, on the other hand, is ambigious as all path expressions that can
match it would also match _:b2": checked on sample paths from `<#>`, `foaf:Person` and
`"Alice"` (the general claim is not proved; coverage file). -/
def samplePaths : List (Term × Path) :=
  let tim : Term := .iri (cps! "http://example.org/timbl#")
  let knows := cps! "http://xmlns.com/foaf/0.1/knows"
  let person : Term := .iri (cps! "http://xmlns.com/foaf/0.1/Person")
  let ty := rdfNs ++ txt "type"
  [(tim, .ofList [.step (.fwd knows)]),
   (tim, .ofList [.step (.fwd knows), .filter (.ofList [.step (.fwd ty)]) (some (.term person))]),
   (person, .ofList [.step (.bwd ty)]),
   (.lit (cps! "Alice") .none, .ofList [.step (.bwd (cps! "http://xmlns.com/foaf/0.1/name")), .step (.fwd knows)])]

theorem example24_b1_samples :
    samplePaths.all (fun (n, p) => match evalPath G24 constNode p [n] with
      | .ok N => decide (b "b1" ∈ N) && decide (b "b2" ∈ N) && N.length != 1
      | .error _ => false) = true := by decide +kernel

/-! ### "if we remove _:b2 and all its triples ... semantically equivalent"

Simple entailment is delegated to RDF 1.1 Semantics; it is used here through its
interpolation lemma ([rdf11-mt] 4.2: "G simply entails E if and only if a subgraph of G is an
instance of E"), with the instance mapping given explicitly. -/

def termInst (m : List (BNode × Term)) : Term → Term
  | .bnode b => (m.lookup b).getD (.bnode b)
  | t => t

def tripleInst (m : List (BNode × Term)) (t : Triple) : Triple := ⟨termInst m t.s, termInst m t.p, termInst m t.o⟩

/-- `G` simply entails `H` (interpolation lemma, the mapping explicit). -/
def Entails (G H : Graph) : Prop := ∃ m : List (BNode × Term), H.all (fun t => decide (tripleInst m t ∈ G)) = true

/-- Remove a blank node "and all its triples". -/
def removeNode (G : Graph) (x : Term) : Graph := G.filter fun t => t.s != x && t.o != x

/-- Removing `_:b1` (the ambiguous node) gives an equivalent graph: map `_:b1` to `_:b2`. -/
theorem example24_remove_b1 :
    Entails G24 (removeNode G24 (b "b1")) ∧ Entails (removeNode G24 (b "b1")) G24 :=
  ⟨⟨[], by decide +kernel⟩, ⟨[(.orig (txt "b1"), b "b2")], by decide +kernel⟩⟩

/-- Removing `_:b2`, as the text says, does not: the result does not entail Example 24 (no
triple of it has the predicate `schema:workLocation`). Observations. -/
theorem example24_remove_b2_not_equivalent : ¬ Entails (removeNode G24 (b "b2")) G24 := by
  intro ⟨m, h⟩
  have hwl : (⟨b "b2", .iri (cps! "http://schema.org/workLocation"), b "b3"⟩ : Triple) ∈ G24 := by
    decide +kernel
  have h1 := List.all_eq_true.1 h _ hwl
  have hno : ∀ t ∈ removeNode G24 (b "b2"), t.p ≠ .iri (cps! "http://schema.org/workLocation") := by
    decide +kernel
  exact hno _ (of_decide_eq_true h1) rfl

/-! ## Terminals (Section 6) -/

theorem lex_string :
    lexString (cps! "\"a\\tb\\u0041\" rest") = some ([cp 'a', 9, cp 'b', 0x41], cps! " rest") ∧
    lexString (cps! "'''it's \"x\"'''") = some (cps! "it's \"x\"", []) ∧
    lexString (cps! "\"line\nbreak\"") = none := by decide +kernel

theorem lex_names :
    lexPrefixedName (cps! "ex:a.b. ") = some (cps! "ex", cps! "a.b", cps! ". ") ∧
    lexPrefixedName (cps! "ex:a\\~b%20") = some (cps! "ex", cps! "a~b%20", []) ∧
    lexPrefixedName (cps! ":x") = some ([], cps! "x", []) ∧
    lexBLANK_NODE_LABEL (cps! "_:b1.") = some (cps! "b1", cps! ".") ∧
    lexVAR1 (cps! "?x-y") = some (cps! "x", cps! "-y") ∧
    lexLANGTAG (cps! "@en-US x") = some (cps! "en-US", cps! " x") := by decide +kernel

theorem lex_numbers :
    lexNumericLiteral (cps! "1.5e3") = some (.lit (cps! "1.5e3") (.dt xsdDouble), []) ∧
    lexNumericLiteral (cps! "-.5") = some (.lit (cps! "-.5") (.dt xsdDecimal), []) ∧
    lexNumericLiteral (cps! "+7.") = some (.lit (cps! "+7") (.dt xsdInteger), cps! ".") ∧
    lexINDEX (cps! "-3..") = some (-3, cps! "..") ∧
    lexIRIREF (cps! "<a b>") = none ∧
    lexIRIREF (cps! "<\\u0041>") = some ([0x41], []) := by decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch.Examples3
