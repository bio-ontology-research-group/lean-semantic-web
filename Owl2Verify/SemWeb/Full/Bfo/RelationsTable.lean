/-!
  Owl2Verify.SemWeb.Full.Bfo.RelationsTable

  The table `bfo-2020-relations-table.csv` of the temporalized-relations profile
  (`owl/profiles/temporal extensions/temporalized relations/documentation/`) transcribed as
  data: one row per relation with its at-all-times, at-some-time, inverse, reverse-at-all-times
  and inverse-at-some-time names, exactly as in the file (including the trailing blanks of some
  names and the header text of the last column).  Checks on the table: 45 rows, the relation
  names are pairwise distinct, the inverse of an inverse is the relation itself, and the
  time-indexed names of a row are the relation name followed by "at all times" and "at some
  time".  The table is data and has no formal content beyond this.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

/-- A row of the relations table. -/
structure RelRow where
  relation : String
  atAllTimes : String
  atSomeTime : String
  inverse : String
  reverseAtAllTimes : String
  inverseAtSomeTime : String
  deriving DecidableEq, Repr

/-- The header line of the file (the last column header is `inverse at some timea` in the file). -/
def relationsHeader : RelRow :=
  ⟨"relation", "at all times", "at some time", "inverse", "reverse at all times", "inverse at some timea"⟩

/-- The 45 rows of the file. -/
def relationsTable : List RelRow := [
  ⟨"bearer of", "n/a", "n/a", "inheres in", "n/a", "n/a"⟩,
  ⟨"concretizes ", "concretizes at all times", "concretizes at some time", "is concretized by ", "is concretized by at all times", "is concretized by at some time"⟩,
  ⟨"continuant part of ", "continuant part of at all times", "continuant part of at some time", "has continuant part ", "has continuant part at all times", "has continuant part at some time"⟩,
  ⟨"environs", "n/a", "n/a", "occurs in", "n/a", "n/a"⟩,
  ⟨"first instant of", "n/a", "n/a", "has first instant", "n/a", "n/a"⟩,
  ⟨"generically depends on ", "generically depends on at all times", "generically depends on at some time", "is carrier of ", "is carrier of at all times", "is carrier of at some time"⟩,
  ⟨"has continuant part ", "has continuant part at all times", "has continuant part at some time", "continuant part of ", "continuant part of at all times", "continuant part of at some time"⟩,
  ⟨"has first instant", "n/a", "n/a", "first instant of", "n/a", "n/a"⟩,
  ⟨"has history", "n/a", "n/a", "history of", "n/a", "n/a"⟩,
  ⟨"has last instant", "n/a", "n/a", "last instant of", "n/a", "n/a"⟩,
  ⟨"has location ", "has location at all times", "has location at some time", "located in ", "located in at all times", "located in at some time"⟩,
  ⟨"has material basis ", "has material basis at all times", "has material basis at some time", "material basis of ", "material basis of at all times", "material basis of at some time"⟩,
  ⟨"has member part ", "has member part at all times", "has member part at some time", "member part of ", "member part of at all times", "member part of at some time"⟩,
  ⟨"has occurrent part", "n/a", "n/a", "occurrent part of", "n/a", "n/a"⟩,
  ⟨"has participant ", "has participant at all times", "has participant at some time", "participates in ", "participates in at all times", "participates in at some time"⟩,
  ⟨"has proper continuant part ", "has proper continuant part at all times", "has proper continuant part at some time", "proper continuant part of ", "proper continuant part of at all times", "proper continuant part of at some time"⟩,
  ⟨"has proper occurrent part", "n/a", "n/a", "proper occurrent part of", "n/a", "n/a"⟩,
  ⟨"has proper temporal part", "n/a", "n/a", "proper temporal part of", "n/a", "n/a"⟩,
  ⟨"has realization ", "", "", "realizes", "n/a", "n/a"⟩,
  ⟨"has temporal part", "n/a", "n/a", "temporal part of", "n/a", "n/a"⟩,
  ⟨"history of", "n/a", "n/a", "has history", "n/a", "n/a"⟩,
  ⟨"inheres in", "n/a", "n/a", "bearer of", "n/a", "n/a"⟩,
  ⟨"is carrier of ", "is carrier of at all times", "is carrier of at some time", "generically depends on ", "generically depends on at all times", "generically depends on at some time"⟩,
  ⟨"is concretized by ", "is concretized by at all times", "is concretized by at some time", "concretizes ", "concretizes at all times", "concretizes at some time"⟩,
  ⟨"last instant of", "n/a", "n/a", "has last instant", "n/a", "n/a"⟩,
  ⟨"located in ", "located in at all times", "located in at some time", "has location ", "has location at all times", "has location at some time"⟩,
  ⟨"material basis of ", "material basis of at all times", "material basis of at some time", "has material basis ", "has material basis at all times", "has material basis at some time"⟩,
  ⟨"member part of ", "member part of at all times", "member part of at some time", "has member part ", "has member part at all times", "has member part at some time"⟩,
  ⟨"occupies spatial region ", "occupies spatial region at all times", "occupies spatial region at some time", "n/a", "n/a", "n/a"⟩,
  ⟨"occupies spatiotemporal region", "n/a", "n/a", "n/a", "n/a", "n/a"⟩,
  ⟨"occupies temporal region", "n/a", "n/a", "n/a", "n/a", "n/a"⟩,
  ⟨"occurrent part of", "n/a", "n/a", "has occurrent part", "n/a", "n/a"⟩,
  ⟨"occurs in", "n/a", "n/a", "environs", "n/a", "n/a"⟩,
  ⟨"participates in ", "participates in at all times", "participates in at some time", "has participant ", "has participant at all times", "has participant at some time"⟩,
  ⟨"preceded by", "n/a", "n/a", "precedes", "n/a", "n/a"⟩,
  ⟨"precedes", "n/a", "n/a", "preceded by", "n/a", "n/a"⟩,
  ⟨"proper continuant part of ", "proper continuant part of at all times", "proper continuant part of at some time", "has proper continuant part ", "has proper continuant part at all times", "has proper continuant part at some time"⟩,
  ⟨"proper occurrent part of", "n/a", "n/a", "has proper occurrent part", "n/a", "n/a"⟩,
  ⟨"proper temporal part of", "n/a", "n/a", "has proper temporal part", "n/a", "n/a"⟩,
  ⟨"realizes", "n/a", "n/a", "has realization", "n/a", "n/a"⟩,
  ⟨"spatially projects onto ", "spatially projects onto at all times", "spatially projects onto at some time", "n/a", "n/a", "n/a"⟩,
  ⟨"specifically-depended on by", "n/a", "n/a", "specifically-depends on", "n/a", "n/a"⟩,
  ⟨"specifically-depends on", "n/a", "n/a", "specifically-depended on by", "n/a", "n/a"⟩,
  ⟨"temporal part of", "n/a", "n/a", "has temporal part", "n/a", "n/a"⟩,
  ⟨"temporally projects onto", "n/a", "n/a", "n/a", "n/a", "n/a"⟩ ]

/-- The name of a table cell without surrounding blanks. -/
def trimEnd (s : String) : String := String.ofList (s.toList.reverse.dropWhile (· == ' ')).reverse
def RelRow.rel (r : RelRow) : String := trimEnd r.relation
def RelRow.inv (r : RelRow) : String := trimEnd r.inverse

theorem relationsTable_length : relationsTable.length = 45 := by decide

/-- The relation names are pairwise distinct. -/
theorem relationsTable_names_nodup : (relationsTable.map RelRow.rel).Nodup := by decide +kernel

/-- Inverses are involutive: every named inverse is a row of the table whose inverse is the
relation. -/
theorem relationsTable_inverse_involutive :
    relationsTable.all (fun r => r.inv == "n/a" ||
      relationsTable.any (fun s => s.rel == r.inv && s.inv == r.rel)) = true := by
  decide +kernel

/-- Eighteen relations have at-all-times and at-some-time versions, named by appending
"at all times" and "at some time" to the relation name. -/
theorem relationsTable_times :
    (relationsTable.filter (fun r => trimEnd r.atAllTimes != "n/a" &&
        r.atAllTimes != "")).length = 18 ∧
    relationsTable.all (fun r => trimEnd r.atAllTimes == "n/a" || r.atAllTimes == "" ||
      (r.atAllTimes == r.rel ++ " at all times" && r.atSomeTime == r.rel ++ " at some time")) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Bfo
