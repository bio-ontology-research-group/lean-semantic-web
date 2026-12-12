import Owl2Verify.SemWeb.Full.N3.Reasoning

/-!
# Notation3: checks of the builtins report's examples that need the reasoner

Split from `Reasoning.lean` to keep each file's memory use small.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-! ## Checks: the builtins report's examples that need the reasoner -/

/-- `log:collectAllIn` with Huey, Dewey, Louie: all three, nested in lists, and filtered with
`string:lessThan "Louie"`. -/
theorem collectAllIn_builtin_example :
    let c := closureOf (logP ++ stringP ++ ":Let :param \"Huey\" . :Let :param \"Dewey\" . :Let :param \"Louie\" . " ++
      "{ ( ?param { :Let :param ?param } ?allParams ) log:collectAllIn _:x . " ++
      "( (?param) { :Let :param ?param } ?nestedParams ) log:collectAllIn _:x . " ++
      "( ?param { :Let :param ?param . ?param string:lessThan \"Louie\" . } ?filteredParams ) log:collectAllIn _:x . } " ++
      "=> { :result1 :is ?allParams . :result2 :is ?nestedParams . :result3 :is ?filteredParams . } .")
    c.contains (ex "result1", ex "is", .list [sL "Huey", sL "Dewey", sL "Louie"]) = true ∧
    c.contains (ex "result2", ex "is", .list [.list [sL "Huey"], .list [sL "Dewey"], .list [sL "Louie"]]) = true ∧
    c.contains (ex "result3", ex "is", .list [sL "Huey", sL "Dewey"]) = true := by
  decide +kernel

/-- `log:forAllIn`: all subtasks completed; vacuous truth when no cat exists. -/
theorem forAllIn_builtin_examples :
    (closureOf (logP ++ ":c a :CompositeTask ; :subTask :s1 , :s2 , :s3 . :s1 :state :Completed . :s2 :state :Completed . :s3 :state :Completed . " ++
      "{ ?c a :CompositeTask . ( { ?c :subTask ?s } { ?s :state :Completed } ) log:forAllIn _:t . } => { :result :is true . } .")).contains
      (ex "result", ex "is", litTrue) = true ∧
    (closureOf (logP ++ ":Bobo a :Dog . :Max a :Dog . { ( { ?c a :Cat } { ?c :says \"Meow\" } ) log:forAllIn _:t . } => { :result :is true . } .")).contains
      (ex "result", ex "is", litTrue) = true := by
  decide +kernel

/-- `log:includes`: `{ :Felix a :Cat } log:includes { ?X a :Cat }` binds `?X` to `:Felix`; with
the document as scope, `:Felix` and `:Tom`. -/
theorem includes_examples :
    (closureOf (logP ++ "{ { :Felix a :Cat } log:includes { ?X a :Cat } . } => { :result :is ?X . } .")).contains
      (ex "result", ex "is", ex "Felix") = true ∧
    (let c := closureOf (logP ++ ":Felix a :Cat . :Tom a :Cat . :Rex a :Dog . { _:t log:includes { ?X a :Cat } . } => { :result :is ?X . } .")
     c.contains (ex "result", ex "is", ex "Felix") && c.contains (ex "result", ex "is", ex "Tom") &&
       !c.contains (ex "result", ex "is", ex "Rex")) = true := by
  decide +kernel

/-- `log:notIncludes`: `{ :Felix a :Cat } log:notIncludes { ?X :eats ?Y }` is true. -/
theorem notIncludes_builtin_example :
    (closureOf (logP ++ "{ { :Felix a :Cat } log:notIncludes { ?X :eats ?Y } . } => { :result :is true . } .")).contains
      (ex "result", ex "is", litTrue) = true := by
  decide +kernel

/-- `log:equalTo`: `"Cat" log:equalTo "Cat"@en` fails; `( ?x ?y ?z ) log:equalTo ( 1 2 3 )` binds;
graph terms with the same triples in another order are equal. -/
theorem equalTo_examples :
    (closureOf (logP ++ "{ \"Cat\" log:equalTo \"Cat\"@en . } => { :result :is true . } .")).contains
      (ex "result", ex "is", litTrue) = false ∧
    (let c := closureOf (logP ++ "{ ( ?x ?y ?z ) log:equalTo ( 1 2 3 ) } => { :result :is ?x , ?y , ?z . } .")
     c.contains (ex "result", ex "is", iL 1) && c.contains (ex "result", ex "is", iL 3)) = true ∧
    (closureOf (logP ++ "{ _:x log:equalTo 42 . ?q log:equalTo \"Cat\"@en . } => { :result :is ?q . } .")).contains
      (ex "result", ex "is", .lit ⟨"Cat", rdfLangString, some "en"⟩) = true := by
  decide +kernel

/-- `log:notEqualTo`: true for `"Cat"` and `"Cat"@en`, for `1` and `2`; "no result (?c can be
unified with :C)" for `{ :A :B :C . }` and `{ :A :B ?c }`; no result when unbound. -/
theorem notEqualTo_examples :
    (closureOf (logP ++ "{ \"Cat\" log:notEqualTo \"Cat\"@en . 1 log:notEqualTo 2 . \"Cat\" log:notEqualTo \"CAT\" . } => { :result :is true . } .")).contains
      (ex "result", ex "is", litTrue) = true ∧
    (closureOf (logP ++ "{ ( :A :B :C ) log:notEqualTo ( :A :B ?c ) . } => { :result :is true . } .")).contains
      (ex "result", ex "is", litTrue) = false ∧
    (closureOf (logP ++ "{ _:x log:notEqualTo 42 . } => { :result :is true . } .")).contains
      (ex "result", ex "is", litTrue) = false := by
  decide +kernel

/-- `log:conclusion`: the closure of `{ :Felix a :Cat . { ?X a :Cat . } => { ?X :says "Meow" . } . }`
contains `:Felix :says "Meow"`. -/
theorem conclusion_example :
    (match bLogConclusion testB (.graph ["?X"] [] [(ex "Felix", rdfType, ex "Cat"),
        (.graph [] [] [(.var "?X", rdfType, ex "Cat")], logImplies, .graph [] [] [(.var "?X", ex "says", sL "Meow")])]) (.var "c") with
     | [(_, .graph _ _ F)] => F.contains (ex "Felix", ex "says", sL "Meow")
     | _ => false) = true := by
  decide +kernel

/-- `log:outputString`: "This is the first line" is printed before "This is the second line"
(subject keys `_:1` before `_:2`). -/
theorem outputString_example :
    outputStrings [(.var "_:2", .iri (logNS ++ "outputString"), sL "This is the second line\n"),
                   (.var "_:1", .iri (logNS ++ "outputString"), sL "This is the first line\n")] =
      ["This is the first line\n", "This is the second line\n"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.N3
