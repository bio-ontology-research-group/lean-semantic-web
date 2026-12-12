import Owl2Verify.SemWeb.Full.OboFormat.ExamplesMore

/-!
# OBO Flat File Format 1.4: semantics of synonyms (§5.8.1, informative)

§5.8.1 "This section provides semantics external to OWL": "If an ontology contains two classes
which share either primary label (name) or exact synonym, then these classes are equivalent."
The other sentences of the section (BROAD, NARROW, RELATED, "some user or user community")
describe intended usage and have no formal content.
-/

namespace Owl2Verify.SemWeb.Full.OboFormat

/-- The primary label and exact synonyms of a frame. -/
def exactLabels (f : Frame) : List Text :=
  ((f.withTag (obo! "name")).filterMap Clause.text1) ++
  ((f.withTag (obo! "synonym")).filterMap fun c => match c.vals with
    | .str s :: .str sc :: _ => if sc == obo! "EXACT" then some s else none
    | _ => none)

/-- §5.8.1: pairs of distinct classes (Term frames) that share a primary label or an exact
synonym; "these classes are equivalent".  A name of one that is an exact synonym of the other
counts as shared (the sentence does not say; Observation 40). -/
def impliedEquivalences (d : Doc) : List (Text × Text) :=
  let ts := d.frames.filter (·.kind == .term)
  ts.flatMap fun a => (ts.filter fun b => textLt a.id b.id &&
    (exactLabels a).any fun l => (exactLabels b).contains l).map fun b => (a.id, b.id)

/-- The implied equivalences as OWL axioms (outside the §5 translation, which maps synonyms to
annotations "without any semantics in OWL"). -/
def synonymAxioms (c : Ctx) (d : Doc) : List Axiom :=
  (impliedEquivalences d).map fun (a, b) => .equivClasses [] [.cls (tId c a), .cls (tId c b)]

/-- Two classes sharing an exact synonym, and a class whose name is another's exact synonym, are
equivalent; a shared RELATED synonym implies nothing. -/
theorem synonym_semantics :
    ((parse (obo! "ontology: x

[Term]
id: X:1
name: cell
synonym: \"cellula\" EXACT []

[Term]
id: X:2
synonym: \"cellula\" EXACT []
synonym: \"thing\" RELATED []

[Term]
id: X:3
name: cellula

[Term]
id: X:4
synonym: \"thing\" RELATED []
")).map impliedEquivalences) =
      some [(obo! "X:1", obo! "X:2"), (obo! "X:1", obo! "X:3"), (obo! "X:2", obo! "X:3")] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OboFormat
