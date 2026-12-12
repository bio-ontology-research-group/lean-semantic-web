import Owl2Verify.SemWeb.Full.LdPatch.Exec

/-!
# LD Patch: rdf:List manipulation (Section 2.2, Examples 4-18), slices (4.3.7), Appendix A

Every UpdateList example of Section 2.2 is run on the target graph of Example 4 (target IRI
`http://example.org/timbl`) and compared with the output graph printed after it, up to a
renaming of blank nodes, and at list level with the members printed in the output graph. The
slice examples of 4.3.7 are checked on the list `( "lorem" "ipsum" "dolor" "sit" "amet" )`.
Expected values come from the document's text.
-/

namespace Owl2Verify.SemWeb.Full.LdPatch.Examples2
open Owl2Verify.SemWeb.Full.LdPatch

def target : Text := cps! "http://example.org/timbl"

def dataG (doc : Text) : Graph := match parseData sampleEnv target doc with
  | .ok g => g
  | .error _ => []

/-- Example 4, the target graph of all examples of Section 2.2. -/
def G4 : Graph := dataG (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .")

def tim : Term := .iri (cps! "http://example.org/timbl#")
def prefLang : Term := .iri (cps! "http://example.org/vocab#preferredLanguages")

/-- The members of the list that is the object of `<#> ex:preferredLanguages` (`none` if it
is not a unique object or not a well-formed collection). -/
def langs (G : Graph) : Option (List Term) :=
  match objects G tim prefLang with
  | [o] => listMembers G (fuelOf G) o
  | _ => none

def str (s : Text) : Term := .lit s .none

/-- Example 4's list. -/
theorem example4 : langs G4 = some [str (cps! "lorem"), str (cps! "ipsum"), str (cps! "dolor"),
    str (cps! "sit"), str (cps! "amet")] := by decide +kernel

/-- Example 5 ("This example shows how to replace one element (here the second one)"). -/
def ex5Text : Text := cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..2 ( \"fr\" ) ."
/-- Example 6, its output graph. -/
def G6 : Graph := dataG (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"fr\" \"dolor\" \"sit\" \"amet\" ) .")
def resp5 : Response := serve sampleEnv target G4 ex5Text

/-- Example 5 gives the list of Example 6. -/
theorem example5_list : resp5.code = 200 ∧ langs resp5.graph = some [str (cps! "lorem"), str (cps! "fr"), str (cps! "dolor"), str (cps! "sit"), str (cps! "amet")] ∧ langs G6 = langs resp5.graph := by
  decide +kernel

/-- Example 7 ("This example shows how to insert new elements at a specific index (here 2)"). -/
def ex7Text : Text := cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 2..2 ( \"en\" \"fr\" ) ."
/-- Example 8, its output graph. -/
def G8 : Graph := dataG (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"en\" \"fr\" \"dolor\" \"sit\" \"amet\" ) .")
def resp7 : Response := serve sampleEnv target G4 ex7Text

/-- Example 7 gives the list of Example 8. -/
theorem example7_list : resp7.code = 200 ∧ langs resp7.graph = some [str (cps! "lorem"), str (cps! "ipsum"), str (cps! "en"), str (cps! "fr"), str (cps! "dolor"), str (cps! "sit"), str (cps! "amet")] ∧ langs G8 = langs resp7.graph := by
  decide +kernel

/-- Example 9 ("This example shows how to append elements at the end of a collection"). -/
def ex9Text : Text := cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> .. ( \"en\" \"fr\" ) ."
/-- Example 10, its output graph. -/
def G10 : Graph := dataG (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" \"en\" \"fr\" ) .")
def resp9 : Response := serve sampleEnv target G4 ex9Text

/-- Example 9 gives the list of Example 10. -/
theorem example9_list : resp9.code = 200 ∧ langs resp9.graph = some [str (cps! "lorem"), str (cps! "ipsum"), str (cps! "dolor"), str (cps! "sit"), str (cps! "amet"), str (cps! "en"), str (cps! "fr")] ∧ langs G10 = langs resp9.graph := by
  decide +kernel

/-- Example 11 ("This example shows how to replace all the elements after the index 2"). -/
def ex11Text : Text := cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 2.. ( \"en\" \"fr\" ) ."
/-- Example 12, its output graph. -/
def G12 : Graph := dataG (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"en\" \"fr\" ) .")
def resp11 : Response := serve sampleEnv target G4 ex11Text

/-- Example 11 gives the list of Example 12. -/
theorem example11_list : resp11.code = 200 ∧ langs resp11.graph = some [str (cps! "lorem"), str (cps! "ipsum"), str (cps! "en"), str (cps! "fr")] ∧ langs G12 = langs resp11.graph := by
  decide +kernel

/-- Example 13 ("This example shows how to replace the last 3 elements"). -/
def ex13Text : Text := cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> -3.. ( \"en\" \"fr\" ) ."
/-- Example 14, its output graph. -/
def G14 : Graph := dataG (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"ipsum\" \"en\" \"fr\" ) .")
def resp13 : Response := serve sampleEnv target G4 ex13Text

/-- Example 13 gives the list of Example 14. -/
theorem example13_list : resp13.code = 200 ∧ langs resp13.graph = some [str (cps! "lorem"), str (cps! "ipsum"), str (cps! "en"), str (cps! "fr")] ∧ langs G14 = langs resp13.graph := by
  decide +kernel

/-- Example 15 ("This example shows how to remove elements (here the second and the third)"). -/
def ex15Text : Text := cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 1..3 ( ) ."
/-- Example 16, its output graph. -/
def G16 : Graph := dataG (cps! "<#> <http://example.org/vocab#preferredLanguages> ( \"lorem\" \"sit\" \"amet\" ) .")
def resp15 : Response := serve sampleEnv target G4 ex15Text

/-- Example 15 gives the list of Example 16. -/
theorem example15_list : resp15.code = 200 ∧ langs resp15.graph = some [str (cps! "lorem"), str (cps! "sit"), str (cps! "amet")] ∧ langs G16 = langs resp15.graph := by
  decide +kernel

/-- Example 17 ("This example shows how to empty a collection"). -/
def ex17Text : Text := cps! "UpdateList <#> <http://example.org/vocab#preferredLanguages> 0.. ( ) ."
/-- Example 18, its output graph. -/
def G18 : Graph := dataG (cps! "<#> <http://example.org/vocab#preferredLanguages> ( ) .")
def resp17 : Response := serve sampleEnv target G4 ex17Text

/-- Example 17 gives the list of Example 18. -/
theorem example17_list : resp17.code = 200 ∧ langs resp17.graph = some [] ∧ langs G18 = langs resp17.graph := by
  decide +kernel

/-! ## Graph level: each result is the printed output graph up to blank node names

So the cells of the removed slice keep no arc (Appendix A removes their `rdf:first` and
`rdf:rest` arcs), and no other triple changes. -/

theorem example5_graph : isoBy [(.gen 0, .gen 0), (.gen 2, .gen 2), (.gen 3, .gen 3), (.gen 4, .gen 4), (.fresh 0, .gen 1)] resp5.graph G6 = true := by decide +kernel

theorem example7_graph : isoBy [(.gen 0, .gen 0), (.gen 1, .gen 1), (.gen 2, .gen 4), (.gen 3, .gen 5), (.gen 4, .gen 6), (.fresh 0, .gen 2), (.fresh 1, .gen 3)] resp7.graph G8 = true := by decide +kernel

theorem example9_graph : isoBy [(.gen 0, .gen 0), (.gen 1, .gen 1), (.gen 2, .gen 2), (.gen 3, .gen 3), (.gen 4, .gen 4), (.fresh 0, .gen 5), (.fresh 1, .gen 6)] resp9.graph G10 = true := by decide +kernel

theorem example11_graph : isoBy [(.gen 0, .gen 0), (.gen 1, .gen 1), (.fresh 0, .gen 2), (.fresh 1, .gen 3)] resp11.graph G12 = true := by decide +kernel

theorem example13_graph : isoBy [(.gen 0, .gen 0), (.gen 1, .gen 1), (.fresh 0, .gen 2), (.fresh 1, .gen 3)] resp13.graph G14 = true := by decide +kernel

theorem example15_graph : isoBy [(.gen 0, .gen 0), (.gen 3, .gen 1), (.gen 4, .gen 2)] resp15.graph G16 = true := by decide +kernel

theorem example17_graph : isoBy [] resp17.graph G18 = true := by decide +kernel

/-! ## The slice examples of 4.3.7

"here are some Slice expressions for the list ( "lorem" "ipsum" "dolor" "sit" "amet" )". -/

def L5 : List Text := [cps! "lorem", cps! "ipsum", cps! "dolor", cps! "sit", cps! "amet"]

/-- The slice an expression denotes, if it is in range. -/
def slice? (sl : Slice) : Option (Nat × Nat × List Text) :=
  (normSlice L5.length sl).map fun (a, b) => (a, b, sliceOf L5 a b)

/-- "2..4 denotes the slice ( "dolor" "sit" )". -/
theorem slice_2_4 : slice? ⟨some 2, some 4⟩ = some (2, 4, [cps! "dolor", cps! "sit"]) := by decide +kernel
/-- "0.. denotes the slice ( "lorem" "ipsum" "dolor" "sit" "amet" ), i.e. the whole list". -/
theorem slice_0_ : slice? ⟨some 0, none⟩ = some (0, 5, L5) := by decide +kernel
/-- "3.. denotes the slice ( "sit" "amet" )". -/
theorem slice_3_ : slice? ⟨some 3, none⟩ = some (3, 5, [cps! "sit", cps! "amet"]) := by decide +kernel
/-- "-2.. denotes the slice ( "sit" "amet" ), i.e. the last 2 elements". -/
theorem slice_m2_ : slice? ⟨some (-2), none⟩ = some (3, 5, [cps! "sit", cps! "amet"]) := by decide +kernel
/-- "2..2 denotes the empty slice located between "ipsum" and "dolor"". -/
theorem slice_2_2 : slice? ⟨some 2, some 2⟩ = some (2, 2, []) ∧
    L5.take 2 = [cps! "lorem", cps! "ipsum"] ∧ L5.drop 2 = [cps! "dolor", cps! "sit", cps! "amet"] := by
  decide +kernel
/-- ".. denotes the empty slice located at the end of the list". -/
theorem slice__ : slice? ⟨none, none⟩ = some (5, 5, []) := by decide +kernel
/-- "the last element of any non-empty list always has the index -1". -/
theorem slice_last (xs : List Nat) (h : xs ≠ []) :
    normSlice xs.length ⟨some (-1), none⟩ = some (xs.length - 1, xs.length) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs =>
      simp only [normSlice, normIdx, List.length_cons]
      simp
      have h1 : (xs.length : Int) + 1 + -1 = (xs.length : Int) := by omega
      have h2 : (0 : Int) ≤ (xs.length : Int) := by omega
      have h3 : (xs.length : Int) ≤ (xs.length : Int) + 1 := by omega
      rw [h1]; simp only [h2, h3, and_self, ite_true]
      simp
/-- 4.3.8 "If an index in a slice expression is greater than the length of the rdf:List": out
of range. -/
theorem slice_too_long : slice? ⟨some 6, none⟩ = none ∧ slice? ⟨some 2, some 6⟩ = none := by
  decide +kernel

/-! ## Fig. 1 and Fig. 2 (Appendix A): `UpdateList :s :p 2..4 ("foo" "bar" "baz")`

Fig. 1 shows `:s :p ( "lorem" "ipsum" "dolor" "sit" "amet" )`; Fig. 2 the result, with the
cells of "dolor" and "sit" cut off and the new cells for "foo" "bar" "baz" linked between
`s_pre` (the cell of "ipsum") and `o_post` (the cell of "amet"). -/

def figPrologue : Text := cps! "@prefix : <http://example.org/> .\n"
def Gfig1 : Graph := dataG (figPrologue ++ cps! ":s :p ( \"lorem\" \"ipsum\" \"dolor\" \"sit\" \"amet\" ) .")
def respFig : Response := serve sampleEnv target Gfig1
  (figPrologue ++ cps! "UpdateList :s :p 2..4 (\"foo\" \"bar\" \"baz\") .")
def Gfig2 : Graph := dataG (figPrologue ++ cps! ":s :p ( \"lorem\" \"ipsum\" \"foo\" \"bar\" \"baz\" \"amet\" ) .")

theorem fig2 : respFig.code = 200 ∧
    isoBy [(.gen 0, .gen 0), (.gen 1, .gen 1), (.gen 4, .gen 5), (.fresh 0, .gen 2),
      (.fresh 1, .gen 3), (.fresh 2, .gen 4)] respFig.graph Gfig2 = true := by decide +kernel

/-! ## Appendix A agrees with the list-level meaning of 4.3.7 on these examples

For each example, the members of the list after the Appendix A algorithm are
`sliceReplace members imin imax col` (checked, not proved in general: see the coverage file). -/

/-- Run UpdateList on Example 4 and compare the members with `sliceReplace`. -/
def agrees (sl : Slice) (col : List Text) : Bool :=
  match langs G4, normSlice 5 sl with
  | some ms, some (a, b) =>
      let cells := (List.range col.length).map fun k => Term.bnode (.fresh k)
      let elems := col.map fun c => PNode.term (str c)
      let stmt := Stmt.updateList (.term tim) (cps! "http://example.org/vocab#preferredLanguages")
        sl ⟨cells, elems, []⟩
      match applyPatch G4 ⟨[], [stmt]⟩ with
      | .ok G' => langs G' == some (sliceReplace ms a b (col.map str))
      | .error _ => false
  | _, _ => false

theorem appendixA_agrees :
    (agrees ⟨some 1, some 2⟩ [cps! "fr"] && agrees ⟨some 2, some 2⟩ [cps! "en", cps! "fr"] &&
     agrees ⟨none, none⟩ [cps! "en", cps! "fr"] && agrees ⟨some 2, none⟩ [cps! "en", cps! "fr"] &&
     agrees ⟨some (-3), none⟩ [cps! "en", cps! "fr"] && agrees ⟨some 1, some 3⟩ [] &&
     agrees ⟨some 0, none⟩ [] && agrees ⟨some 0, some 0⟩ [cps! "x"] &&
     agrees ⟨some 4, some 5⟩ [cps! "x", cps! "y", cps! "z"] && agrees ⟨some (-5), some (-4)⟩ []) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch.Examples2
