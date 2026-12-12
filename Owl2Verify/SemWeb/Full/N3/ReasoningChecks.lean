import Owl2Verify.SemWeb.Full.N3.Reasoning

/-!
# Notation3: checks of the Language report's builtin and scoped-negation rule examples

Split from `Reasoning.lean` to keep each file's memory use small.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-- "Builtins with Multiple Results": the report lists the bindings `( ?i = 1, ?finalist =
:flash )` ... and the entries `"1. :flash"` ...; with the builtins report's `list:iterate`
("index starts at 0") and string casting of IRIs, the entries are `"0. http://example.org/flash"`,
`"1. http://example.org/superman"`, `"2. http://example.org/spiderman"` (Observation 10). -/
theorem iterate_rule_example :
    let c := closureOf (listP ++ stringP ++ ":race :finalists ( :flash :superman :spiderman ) . " ++
      "{ :race :finalists ?finalists . ?finalists list:iterate ( ?i ?finalist ) . ( ?i \". \" ?finalist ) string:concatenation ?entry } => { :race :entries ?entry } .")
    c.contains (ex "race", ex "entries", sL "0. http://example.org/flash") = true ∧
    c.contains (ex "race", ex "entries", sL "2. http://example.org/spiderman") = true ∧
    c.contains (ex "race", ex "entries", sL "1. :flash") = false := by
  decide +kernel

/-- SNAF, `log:collectAllIn`: ":spiderman :defeatedEnemies ( :green-goblin :doctor-octopus )". -/
theorem collectAllIn_example :
    (closureOf (logP ++ ":spiderman a :SuperHero . " ++
      ":green-goblin :enemyOf :spiderman ; :defeated true . :doctor-octopus :enemyOf :spiderman ; :defeated true . " ++
      ":sandman :enemyOf :spiderman ; :defeated false . " ++
      "{ ?hero a :SuperHero . (?enemy { ?enemy :enemyOf ?hero ; :defeated true . } ?enemies) log:collectAllIn _:t . } => { ?hero :defeatedEnemies ?enemies } .")).contains
      (ex "spiderman", ex "defeatedEnemies", .list [ex "green-goblin", ex "doctor-octopus"]) = true := by
  decide +kernel

/-- SNAF, `log:forAllIn`: "the rule will fire, as both mary-jane-watson and aunt-may can keep
secrets". -/
theorem forAllIn_example :
    (closureOf (logP ++ ":spiderman a :SuperHero . :mary-jane :knowsIdentityOf :spiderman ; :keepsSecrets true . " ++
      ":aunt-may :knowsIdentityOf :spiderman ; :keepsSecrets true . " ++
      "{ ?hero a :SuperHero . ( { ?person :knowsIdentityOf ?hero } { ?person :keepsSecrets true } ) log:forAllIn _:t . } => { ?hero :secretIdentitySafe true } .")).contains
      (ex "spiderman", ex "secretIdentitySafe", litTrue) = true := by
  decide +kernel

/-- SNAF, `log:notIncludes`: "we infer that this enemy is undefeated, in this case, :sandman". -/
theorem notIncludes_example :
    let c := closureOf (logP ++ ":spiderman :hasEnemy :green-goblin , :doctor-octopus, :sandman . " ++
      "{ :green-goblin :defeatedBy :spiderman . :doctor-octopus :defeatedBy :spiderman . } :reportedBy :daily_bugle . " ++
      "{ :spiderman :hasEnemy ?enemy . ?graph :reportedBy :daily_bugle . ?graph log:notIncludes { ?enemy :defeatedBy ?hero } . } => { ?enemy a :Undefeated } .")
    c.contains (ex "sandman", rdfType, ex "Undefeated") = true ∧
    c.contains (ex "green-goblin", rdfType, ex "Undefeated") = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.N3
